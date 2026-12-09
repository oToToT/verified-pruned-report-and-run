#include "reference/prr_engine.hpp"

#include <stdexcept>
#include <tuple>

#include "reference/bellman_ford.hpp"

namespace prr::reference::detail {

namespace {

void count(OperationCounts* c, std::uint64_t OperationCounts::*field) {
  if (c != nullptr) ++(c->*field);
}

// a < b for keys whose first component is a finite distance, compared lexicographically
// as std::tuple does: a.d < b.d decides with one distance comparison, otherwise b.d < a.d
// is a second one (equal distances fall through to the next components).
template <class Key>
bool lex_less(const Key& a, const Key& b, OperationCounts* c) {
  count(c, &OperationCounts::comparisons);
  if (std::get<0>(a) < std::get<0>(b)) return true;
  count(c, &OperationCounts::comparisons);
  if (std::get<0>(b) < std::get<0>(a)) return false;
  return a < b;
}

}  // namespace

template <Mode kMode>
PrrEngine<kMode>::PrrEngine(vertex_t n, std::span<const Edge> edges, OperationCounts* counts)
    : n_(n), adj_(n, edges), counts_(counts) {
  for (const Edge& e : edges)
    if (e.weight < 0) throw std::invalid_argument("negative weight");
  const auto nn = static_cast<std::size_t>(n) * static_cast<std::size_t>(n);
  const auto un = static_cast<std::size_t>(n);
  dist_.assign(nn, 0);
  hops_.assign(nn, kNone);
  pred_.assign(nn, kNone);
  first_.assign(nn, kNone);
  settled_.assign(nn, 0);
  order_.assign(nn, 0);
  order_len_.assign(un, 0);
  h_top_.assign(un, kNone);
  h_below_.assign(nn, kNone);
  h_above_.assign(nn, kNone);
  in_h_.assign(nn, 0);
  key_dist_.assign(nn, 0);
  key_hops_.assign(nn, 0);
  c_head_.assign(nn, kNone);
  c_next_.assign(nn, kNone);
  ptr_.assign(adj_.edges.size(), 0);
  in_q_.assign(un, 0);
  if constexpr (kDoublePruned) {
    pred_edge_.assign(nn, kNoEdge);
    key_pred_.assign(nn, 0);
    cache_.assign(adj_.edges.size(), {kNone, kNone});
  }
}

// Keys are (D[s,t], t) in PR&R, where D is the (distance, hops) pair, and (D[s,t], t, P[s,t])
// in the Double-Pruned variation. Only the distance comparisons are counted.
template <Mode kMode>
bool PrrEngine<kMode>::less_key(std::int64_t s, std::int64_t t, std::int64_t top) const {
  if constexpr (kDoublePruned)
    return lex_less(std::tuple(dist_[at(s, t)], hops_[at(s, t)], t, pred_[at(s, t)]),
                    std::tuple(key_dist_[at(s, top)], key_hops_[at(s, top)], top, key_pred_[at(s, top)]), counts_);
  else
    return lex_less(std::tuple(dist_[at(s, t)], hops_[at(s, t)], t),
                    std::tuple(key_dist_[at(s, top)], key_hops_[at(s, top)], top), counts_);
}

template <Mode kMode>
void PrrEngine<kMode>::h_remove(std::int64_t s, std::int64_t v) {
  const std::int64_t a = h_above_[at(s, v)], b = h_below_[at(s, v)];
  if (a == kNone)
    h_top_[static_cast<std::size_t>(s)] = b;
  else
    h_below_[at(s, a)] = b;
  if (b != kNone) h_above_[at(s, b)] = a;
  in_h_[at(s, v)] = 0;
}

template <Mode kMode>
void PrrEngine<kMode>::h_push(std::int64_t s, std::int64_t v) {
  const std::int64_t b = h_top_[static_cast<std::size_t>(s)];
  h_below_[at(s, v)] = b;
  h_above_[at(s, v)] = kNone;
  if (b != kNone) h_above_[at(s, b)] = v;
  h_top_[static_cast<std::size_t>(s)] = v;
  in_h_[at(s, v)] = 1;
  key_dist_[at(s, v)] = dist_[at(s, v)];
  key_hops_[at(s, v)] = hops_[at(s, v)];
  if constexpr (kDoublePruned) key_pred_[at(s, v)] = pred_[at(s, v)];
}

// Relax(s, x, t) along the edge (x, t): candidate D[s,x] + (w, 1), ties broken by the
// smaller predecessor.
template <Mode kMode>
void PrrEngine<kMode>::relax(std::int64_t s, std::int64_t x, std::size_t edge) {
  const Edge& e = adj_.edges[edge];
  const std::int64_t t = e.to;
  if (settled_[at(s, t)]) return;
  count(counts_, &OperationCounts::additions);
  const auto cand = std::tuple(dist_[at(s, x)] + e.weight, hops_[at(s, x)] + 1, x);
  bool better = hops_[at(s, t)] == kNone;
  if (!better) better = lex_less(cand, std::tuple(dist_[at(s, t)], hops_[at(s, t)], pred_[at(s, t)]), counts_);
  if (better) {
    dist_[at(s, t)] = std::get<0>(cand);
    hops_[at(s, t)] = std::get<1>(cand);
    pred_[at(s, t)] = x;
    if constexpr (kDoublePruned) pred_edge_[at(s, t)] = edge;
    first_[at(s, t)] = s == x ? t : first_[at(s, x)];
  }
}

template <Mode kMode>
void PrrEngine<kMode>::settle(std::int64_t s, std::int64_t x) {
  settled_[at(s, x)] = 1;
  order_[at(s, static_cast<std::int64_t>(order_len_[static_cast<std::size_t>(s)]++))] = x;
  if (s != x) {
    const std::size_t list = at(x, first_[at(s, x)]);
    c_next_[at(x, s)] = c_head_[list];
    c_head_[list] = static_cast<std::int64_t>(at(x, s));
  }
  if constexpr (!kDoublePruned)
    for (std::size_t e = adj_.start[static_cast<std::size_t>(x)]; e < adj_.start[static_cast<std::size_t>(x) + 1]; ++e)
      relax(s, x, e);
  std::int64_t& top = h_top_[static_cast<std::size_t>(s)];
  while (top != kNone && settled_[at(s, top)]) h_remove(s, top);
}

template <Mode kMode>
void PrrEngine<kMode>::offer(std::int64_t s, std::int64_t t) {
  if (settled_[at(s, t)] || hops_[at(s, t)] == kNone) return;
  const std::int64_t top = h_top_[static_cast<std::size_t>(s)];
  if (top != kNone && !less_key(s, t, top)) return;
  if (in_h_[at(s, t)]) h_remove(s, t);
  h_push(s, t);
  if (!in_q_[static_cast<std::size_t>(s)]) {
    in_q_[static_cast<std::size_t>(s)] = 1;
    queue_.push_back(s);
  }
}

// Try[Q](s, x, t, e) of Algorithm 5: relax the reported edge (x, t) if x is settled from s
// and t is not, skipping the relaxation if cache[e] shows it was already done; then Offer.
template <Mode kMode>
void PrrEngine<kMode>::try_relax(std::int64_t s, std::int64_t x, std::size_t edge, std::size_t cache_edge) {
  const std::int64_t t = adj_.edges[edge].to;
  if (!settled_[at(s, x)] || settled_[at(s, t)]) return;
  if (cache_edge == kNoEdge || cache_[cache_edge] != std::pair(x, t)) {
    relax(s, x, edge);
    if (cache_edge != kNoEdge) cache_[cache_edge] = {x, t};
  }
  offer(s, t);
}

// Initial Report has found candidate t for source s through its out-edge e = (s, u).
template <Mode kMode>
void PrrEngine<kMode>::deliver(std::int64_t s, std::int64_t u, std::int64_t t, std::size_t e) {
  if constexpr (!kDoublePruned)
    offer(s, t);
  else if (t == u)
    try_relax(s, s, e, e);
  else
    try_relax(s, pred_[at(u, t)], pred_edge_[at(u, t)], e);
}

// Advances ptr[e] for e = (s, u) to the first vertex of L[u] not settled from s.
// Returns that vertex, or kNone if L[u] has none.
template <Mode kMode>
std::int64_t PrrEngine<kMode>::advance(std::int64_t s, std::size_t e) {
  const std::int64_t u = adj_.edges[e].to;
  const std::size_t len = order_len_[static_cast<std::size_t>(u)];
  while (ptr_[e] < len && settled_[at(s, order_[at(u, static_cast<std::int64_t>(ptr_[e]))])]) ++ptr_[e];
  return ptr_[e] < len ? order_[at(u, static_cast<std::int64_t>(ptr_[e]))] : kNone;
}

template <Mode kMode>
void PrrEngine<kMode>::settle_sources() {
  for (std::int64_t s = 0; s < n_; ++s) {
    dist_[at(s, s)] = 0;
    hops_[at(s, s)] = 0;
    settle(s, s);
  }
}

template <Mode kMode>
void PrrEngine<kMode>::report(const std::vector<char>* only) {
  auto included = [only](std::int64_t s) { return only == nullptr || (*only)[static_cast<std::size_t>(s)]; };
  // Initial Report.
  for (std::int64_t s = 0; s < n_; ++s) {
    if (!included(s)) continue;
    for (std::size_t e = adj_.start[static_cast<std::size_t>(s)]; e < adj_.start[static_cast<std::size_t>(s) + 1]; ++e) {
      const std::int64_t u = adj_.edges[e].to;
      std::int64_t t = advance(s, e);
      if (t == kNone) t = h_top_[static_cast<std::size_t>(u)];
      if (t != kNone) deliver(s, u, t, e);
    }
  }
  // Additional Report.
  while (!queue_.empty()) {
    const std::int64_t u = queue_.back();
    queue_.pop_back();
    in_q_[static_cast<std::size_t>(u)] = 0;
    const std::int64_t t = h_top_[static_cast<std::size_t>(u)];
    if (t == kNone) continue;
    const std::int64_t x = pred_[at(u, t)];
    for (std::int64_t c = c_head_[at(x, u)]; c != kNone; c = c_next_[static_cast<std::size_t>(c)]) {
      const std::int64_t s = c - x * n_;
      if (!included(s)) continue;
      if constexpr (!kDoublePruned)
        offer(s, t);
      else
        try_relax(s, x, pred_edge_[at(u, t)], kNoEdge);
    }
  }
}

template <Mode kMode>
bool PrrEngine<kMode>::settle_top(std::int64_t s) {
  const std::int64_t top = h_top_[static_cast<std::size_t>(s)];
  if (top == kNone) return false;
  settle(s, top);
  return true;
}

// Each out-edge e = (s, u) is Found (L[u] has a vertex v not settled from s), Done (it has
// none and u is finished) or NotFound (it has none and u is unfinished). A self-loop is
// never on a shortest path, so it counts as Done.
template <Mode kMode>
Step PrrEngine<kMode>::bulldoze_step(std::int64_t s, const std::vector<char>& finished) {
  std::int64_t best = kNone;
  bool found = false;
  for (std::size_t e = adj_.start[static_cast<std::size_t>(s)]; e < adj_.start[static_cast<std::size_t>(s) + 1]; ++e) {
    const std::int64_t u = adj_.edges[e].to;
    if (u == s) continue;
    const std::int64_t v = advance(s, e);
    if (v == kNone) {
      if (!finished[static_cast<std::size_t>(u)]) return Step::kBlocked;
      continue;
    }
    found = true;
    if constexpr (kDoublePruned) {  // the guarded relaxation of Try, without Offer
      const std::int64_t x = v == u ? s : pred_[at(u, v)];
      const std::size_t edge = v == u ? e : pred_edge_[at(u, v)];
      if (settled_[at(s, x)] && cache_[e] != std::pair(x, v)) {
        relax(s, x, edge);
        cache_[e] = {x, v};
      }
    }
    if (hops_[at(s, v)] == kNone) continue;
    if (best == kNone) {
      best = v;
    } else if (lex_less(std::tuple(dist_[at(s, v)], hops_[at(s, v)], v),
                        std::tuple(dist_[at(s, best)], hops_[at(s, best)], best), counts_)) {
      best = v;
    }
  }
  if (!found) return Step::kFinished;
  if (best == kNone) throw std::logic_error("bulldoze: no finite candidate");
  settle(s, best);
  return Step::kSettled;
}

template <Mode kMode>
Matrix PrrEngine<kMode>::result() const {
  Matrix m(n_);
  for (std::int64_t s = 0; s < n_; ++s)
    for (std::int64_t t = 0; t < n_; ++t)
      if (hops_[at(s, t)] != kNone) m(s, t) = DistancePair{dist_[at(s, t)], hops_[at(s, t)]};
  return m;
}

template class PrrEngine<Mode::kEager>;
template class PrrEngine<Mode::kDoublePruned>;

std::optional<Matrix> with_reweighting(vertex_t n, std::span<const Edge> edges, NonNegativeApsp apsp,
                                       OperationCounts* counts) {
  const auto p = potential(n, edges);
  if (!p) return std::nullopt;
  auto pot = [&](vertex_t v) { return (*p)[v]; };
  std::vector<Edge> reweighted(edges.begin(), edges.end());
  for (Edge& e : reweighted) e.weight += pot(e.from) - pot(e.to);
  Matrix d = apsp(n, reweighted, counts);
  for (vertex_t s = 0; s < n; ++s)
    for (vertex_t t = 0; t < n; ++t)
      if (d(s, t)) d(s, t)->distance += pot(t) - pot(s);
  return d;
}

}  // namespace prr::reference::detail
