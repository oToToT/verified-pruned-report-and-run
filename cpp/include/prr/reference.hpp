// Unverified C++20 reference implementations, used by the tests and the benchmark.
//
//   pruned_report_and_run  PR&R (Algorithms 3 and 4 of arXiv:2612.10885), straight from
//                          the paper, with the same data structures as the verified code
//   dijkstra_apsp          n runs of Dijkstra on (distance, edges) pairs
//   negative_cycle         Bellman-Ford from a virtual source
//   floyd_warshall         Floyd-Warshall on (distance, edges) pairs
//   johnson                Bellman-Ford potential, then pruned_report_and_run
//
// All of them take the edge list as it is: parallel edges and self-loops are allowed.
// They compute the same function as the verified code: for every pair (s, t), the
// lexicographically least (distance, number of edges) over all walks from s to t.
#pragma once

#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <queue>
#include <span>
#include <stdexcept>
#include <tuple>
#include <vector>

#include "prr/prr.hpp"

namespace prr::ref {

// The n x n matrix of distance pairs; nullopt for unreachable pairs.
class Matrix {
 public:
  explicit Matrix(vertex_t n) : n_(n), cells_(static_cast<std::size_t>(n * n)) {}
  vertex_t size() const noexcept { return n_; }
  std::optional<DistancePair>& operator()(vertex_t s, vertex_t t) {
    return cells_[static_cast<std::size_t>(s * n_ + t)];
  }
  const std::optional<DistancePair>& operator()(vertex_t s, vertex_t t) const {
    return cells_[static_cast<std::size_t>(s * n_ + t)];
  }
  friend bool operator==(const Matrix&, const Matrix&) = default;

 private:
  vertex_t n_;
  std::vector<std::optional<DistancePair>> cells_;
};

namespace detail {

// Out-edges grouped by source, in input order within a source.
struct Adjacency {
  std::vector<std::size_t> start;  // out-edges of x: edges[start[x] ..< start[x+1]]
  std::vector<Edge> edges;

  Adjacency(vertex_t n, std::span<const Edge> es)
      : start(static_cast<std::size_t>(n) + 1, 0), edges(es.size()) {
    for (const Edge& e : es) {
      if (e.from < 0 || e.from >= n || e.to < 0 || e.to >= n)
        throw std::invalid_argument("edge endpoint out of range");
      ++start[static_cast<std::size_t>(e.from) + 1];
    }
    for (std::size_t x = 0; x + 1 < start.size(); ++x) start[x + 1] += start[x];
    std::vector<std::size_t> next(start.begin(), start.end() - 1);
    for (const Edge& e : es) edges[next[static_cast<std::size_t>(e.from)]++] = e;
  }
  std::span<const Edge> out(std::size_t x) const {
    return std::span(edges).subspan(start[x], start[x + 1] - start[x]);
  }
};

}  // namespace detail

// Pruned Report-and-Run for non-negative weights, O(n(n+m)) time and O(n^2 + m) space.
// The state is the one of the paper (and of thys/PRR_State.thy):
//   D[s][t], P[s][t], S[s][t]  tentative distance pair, predecessor and first vertex after s
//   settled[s][t], L[s]        settled flags and the settled vertices of s in order
//   H[s]                       deletable stack of (key, vertex), keys decreasing towards the top
//   C[x][u]                    the sources s with x settled from s and S[s][x] = u
//   ptr[e]                     per edge (s, u): how far into L[u] Initial Report has looked
inline Matrix pruned_report_and_run(vertex_t n, std::span<const Edge> edges) {
  for (const Edge& e : edges)
    if (e.weight < 0) throw std::invalid_argument("negative weight");
  const detail::Adjacency adj(n, edges);
  const auto N = static_cast<std::size_t>(n);
  constexpr std::int64_t kNone = -1;

  // D[s][t] = (dist, hops); hops = kNone is infinity.
  std::vector<weight_t> dist(N * N, 0);
  std::vector<std::int64_t> hops(N * N, kNone), pred(N * N, kNone), first(N * N, kNone);
  std::vector<char> settled(N * N, 0);
  std::vector<std::int64_t> order(N * N);  // L[s] = order[s*N ..< s*N + order_len[s]]
  std::vector<std::size_t> order_len(N, 0);
  // H[s]: doubly linked list, top first; the key of t is (key_dist, key_hops, t).
  std::vector<std::int64_t> h_top(N, kNone), h_below(N * N, kNone), h_above(N * N, kNone);
  std::vector<char> in_h(N * N, 0);
  std::vector<weight_t> key_dist(N * N, 0);
  std::vector<std::int64_t> key_hops(N * N, 0);
  // C[x][u]: singly linked list of the entries x*N + s, head c_head[x*N + u].
  std::vector<std::int64_t> c_head(N * N, kNone), c_next(N * N, kNone);
  std::vector<std::size_t> ptr(adj.edges.size(), 0);
  std::vector<std::int64_t> queue;  // Q
  std::vector<char> in_q(N, 0);

  auto at = [N](std::int64_t s, std::int64_t v) { return static_cast<std::size_t>(s) * N + static_cast<std::size_t>(v); };

  auto h_remove = [&](std::int64_t s, std::int64_t v) {
    const std::int64_t a = h_above[at(s, v)], b = h_below[at(s, v)];
    if (a == kNone) h_top[s] = b; else h_below[at(s, a)] = b;
    if (b != kNone) h_above[at(s, b)] = a;
    in_h[at(s, v)] = 0;
  };
  auto h_push = [&](std::int64_t s, std::int64_t v) {
    const std::int64_t b = h_top[s];
    h_below[at(s, v)] = b;
    h_above[at(s, v)] = kNone;
    if (b != kNone) h_above[at(s, b)] = v;
    h_top[s] = v;
    in_h[at(s, v)] = 1;
    key_dist[at(s, v)] = dist[at(s, v)];
    key_hops[at(s, v)] = hops[at(s, v)];
  };

  auto relax = [&](std::int64_t s, std::int64_t x, std::int64_t t, weight_t w) {
    if (settled[at(s, t)]) return;
    const auto cand = std::tuple(dist[at(s, x)] + w, hops[at(s, x)] + 1, x);
    if (hops[at(s, t)] == kNone || cand < std::tuple(dist[at(s, t)], hops[at(s, t)], pred[at(s, t)])) {
      dist[at(s, t)] = std::get<0>(cand);
      hops[at(s, t)] = std::get<1>(cand);
      pred[at(s, t)] = x;
      first[at(s, t)] = s == x ? t : first[at(s, x)];
    }
  };

  auto settle = [&](std::int64_t s, std::int64_t x) {
    settled[at(s, x)] = 1;
    order[at(s, static_cast<std::int64_t>(order_len[s]++))] = x;
    if (s != x) {
      const std::size_t list = at(x, first[at(s, x)]);
      c_next[at(x, s)] = c_head[list];
      c_head[list] = static_cast<std::int64_t>(at(x, s));
    }
    for (const Edge& e : adj.out(static_cast<std::size_t>(x))) relax(s, x, e.to, e.weight);
    while (h_top[s] != kNone && settled[at(s, h_top[s])]) h_remove(s, h_top[s]);
  };

  auto offer = [&](std::int64_t s, std::int64_t t) {
    if (settled[at(s, t)] || hops[at(s, t)] == kNone) return;
    const std::int64_t top = h_top[s];
    if (top != kNone && !(std::tuple(dist[at(s, t)], hops[at(s, t)], t) <
                          std::tuple(key_dist[at(s, top)], key_hops[at(s, top)], top)))
      return;
    if (in_h[at(s, t)]) h_remove(s, t);
    h_push(s, t);
    if (!in_q[s]) {
      in_q[s] = 1;
      queue.push_back(s);
    }
  };

  for (std::int64_t s = 0; s < n; ++s) {
    dist[at(s, s)] = 0;
    hops[at(s, s)] = 0;
    settle(s, s);
  }
  for (std::int64_t round = 1; round < n; ++round) {
    // Initial Report.
    for (std::int64_t s = 0; s < n; ++s) {
      for (std::size_t e = adj.start[s]; e < adj.start[s + 1]; ++e) {
        const std::int64_t u = adj.edges[e].to;
        while (ptr[e] < order_len[u] && settled[at(s, order[at(u, static_cast<std::int64_t>(ptr[e]))])]) ++ptr[e];
        if (ptr[e] < order_len[u]) offer(s, order[at(u, static_cast<std::int64_t>(ptr[e]))]);
        else if (h_top[u] != kNone) offer(s, h_top[u]);
      }
    }
    // Additional Report.
    while (!queue.empty()) {
      const std::int64_t u = queue.back();
      queue.pop_back();
      in_q[u] = 0;
      const std::int64_t t = h_top[u];
      if (t == kNone) continue;
      const std::int64_t x = pred[at(u, t)];
      for (std::int64_t c = c_head[at(x, u)]; c != kNone; c = c_next[static_cast<std::size_t>(c)])
        offer(c - x * n, t);
    }
    // Run.
    for (std::int64_t s = 0; s < n; ++s)
      if (h_top[s] != kNone) settle(s, h_top[s]);
  }

  Matrix result(n);
  for (std::int64_t s = 0; s < n; ++s)
    for (std::int64_t t = 0; t < n; ++t)
      if (hops[at(s, t)] != kNone) result(s, t) = DistancePair{dist[at(s, t)], hops[at(s, t)]};
  return result;
}

// n runs of Dijkstra with a binary heap on (distance, edges), O(n m log m).
inline Matrix dijkstra_apsp(vertex_t n, std::span<const Edge> edges) {
  for (const Edge& e : edges)
    if (e.weight < 0) throw std::invalid_argument("negative weight");
  const detail::Adjacency adj(n, edges);
  Matrix result(n);
  using Item = std::tuple<weight_t, std::int64_t, vertex_t>;
  std::priority_queue<Item, std::vector<Item>, std::greater<>> heap;
  for (vertex_t s = 0; s < n; ++s) {
    result(s, s) = DistancePair{0, 0};
    heap.emplace(0, 0, s);
    while (!heap.empty()) {
      const auto [d, h, x] = heap.top();
      heap.pop();
      if (result(s, x) != DistancePair{d, h}) continue;
      for (const Edge& e : adj.out(static_cast<std::size_t>(x))) {
        const DistancePair cand{d + e.weight, h + 1};
        auto& cell = result(s, e.to);
        if (!cell || cand < *cell) {
          cell = cand;
          heap.emplace(cand.distance, cand.edges, e.to);
        }
      }
    }
  }
  return result;
}

// Bellman-Ford from a virtual source joined to every vertex with weight 0.
// Returns a potential p with p[u] + w >= p[v] for every edge (u, v, w),
// or nullopt if the graph has a cycle of negative length.
inline std::optional<std::vector<weight_t>> potential(vertex_t n, std::span<const Edge> edges) {
  std::vector<weight_t> p(static_cast<std::size_t>(n), 0);
  // With the virtual source there are n + 1 vertices, so n rounds settle every distance.
  for (vertex_t round = 0; round <= n; ++round) {
    bool changed = false;
    for (const Edge& e : edges) {
      if (e.from < 0 || e.from >= n || e.to < 0 || e.to >= n)
        throw std::invalid_argument("edge endpoint out of range");
      if (p[static_cast<std::size_t>(e.from)] + e.weight < p[static_cast<std::size_t>(e.to)]) {
        p[static_cast<std::size_t>(e.to)] = p[static_cast<std::size_t>(e.from)] + e.weight;
        changed = true;
      }
    }
    if (!changed) return p;
  }
  return std::nullopt;
}

inline bool negative_cycle(vertex_t n, std::span<const Edge> edges) { return !potential(n, edges); }

// Floyd-Warshall on (distance, edges) pairs, O(n^3). Requires that there is no
// negative cycle (otherwise the numbers can grow exponentially).
inline Matrix floyd_warshall(vertex_t n, std::span<const Edge> edges) {
  Matrix d(n);
  for (vertex_t v = 0; v < n; ++v) d(v, v) = DistancePair{0, 0};
  for (const Edge& e : edges) {
    if (e.from < 0 || e.from >= n || e.to < 0 || e.to >= n)
      throw std::invalid_argument("edge endpoint out of range");
    const DistancePair one{e.weight, 1};
    if (!d(e.from, e.to) || one < *d(e.from, e.to)) d(e.from, e.to) = one;
  }
  for (vertex_t k = 0; k < n; ++k)
    for (vertex_t i = 0; i < n; ++i) {
      if (!d(i, k)) continue;
      const DistancePair ik = *d(i, k);
      for (vertex_t j = 0; j < n; ++j) {
        if (!d(k, j)) continue;
        const DistancePair cand{ik.distance + d(k, j)->distance, ik.edges + d(k, j)->edges};
        if (!d(i, j) || cand < *d(i, j)) d(i, j) = cand;
      }
    }
  return d;
}

// Johnson's reweighting: w'(u,v) = w(u,v) + p[u] - p[v] >= 0 shifts every u-v walk by
// p[u] - p[v], so the least (distance, edges) pairs are the same walks.
// nullopt iff there is a negative cycle.
inline std::optional<Matrix> johnson(vertex_t n, std::span<const Edge> edges) {
  const auto p = potential(n, edges);
  if (!p) return std::nullopt;
  auto pot = [&](vertex_t v) { return (*p)[static_cast<std::size_t>(v)]; };
  std::vector<Edge> reweighted(edges.begin(), edges.end());
  for (Edge& e : reweighted) e.weight += pot(e.from) - pot(e.to);
  Matrix d = pruned_report_and_run(n, reweighted);
  for (vertex_t s = 0; s < n; ++s)
    for (vertex_t t = 0; t < n; ++t)
      if (d(s, t)) d(s, t)->distance += pot(t) - pot(s);
  return d;
}

}  // namespace prr::ref
