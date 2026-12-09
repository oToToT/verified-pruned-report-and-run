// The state and the primitives of Pruned Report-and-Run, shared by the reference
// implementations of PR&R and of its variations (Section 6 of arXiv:2612.10885):
//
//   pruned_report_and_run.hpp        PR&R (Algorithms 3 and 4)
//   prr_bulldoze.hpp                 the Bulldoze variation (Section 6.2)
//   prr_double_pruned.hpp            the Double-Pruned variation (Section 6.3)
//   prr_bulldoze_double_pruned.hpp   both combined (end of Section 6.3)
//
// Each of those files holds the top-level loop of its algorithm; this engine holds what
// they have in common. Unverified.
#pragma once

#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <utility>
#include <vector>

#include "reference/adjacency.hpp"
#include "reference/matrix.hpp"

namespace prr::reference {

// Operation counts as in Section 7 of the paper: comparisons between two finite
// distances, and additions of a distance and an edge weight. Comparisons of vertex IDs,
// hop counts or against infinity are not counted. A lexicographic key comparison costs
// one distance comparison if the first distance is smaller and two otherwise (a < b,
// then b < a). Only the PR&R part is counted, not the Bellman-Ford potential.
struct OperationCounts {
  std::uint64_t comparisons = 0;
  std::uint64_t additions = 0;
};

namespace detail {

// Eager: Settle relaxes all out-edges of the settled vertex (PR&R).
// DoublePruned: Settle relaxes nothing; Report relaxes only the reported edges, through
// Try (Algorithm 5), and the stack keys include the predecessor.
enum class Mode { kEager, kDoublePruned };

// The outcome of one step of the Bulldoze Phase.
enum class Step { kSettled, kBlocked, kFinished };

// The mode is a template parameter: each algorithm fixes it, and the engine keeps only
// the state its mode needs.
template <Mode kMode>
class PrrEngine {
 public:
  // Non-negative weights. Throws std::invalid_argument otherwise.
  PrrEngine(vertex_t n, std::span<const Edge> edges, OperationCounts* counts);

  std::int64_t size() const noexcept { return n_; }

  // D[s, s] = (0, 0) and Settle(s, s), for every source s.
  void settle_sources();

  // Report(): Initial Report and Additional Report. If `only` is given, both are
  // restricted to the sources s with only[s] (the set A of the Bulldoze variation).
  void report(const std::vector<char>* only = nullptr);

  // Run for one source: Settle(s, H[s].top().vertex). False if H[s] is empty.
  bool settle_top(std::int64_t s);

  // One step of the Bulldoze Phase for source s (Section 6.2). `finished` marks the
  // finished sources.
  Step bulldoze_step(std::int64_t s, const std::vector<char>& finished);

  // |L[s]|: the number of vertices settled from s.
  std::size_t settled_count(std::int64_t s) const { return order_len_[static_cast<std::size_t>(s)]; }

  // The distance pairs computed so far.
  Matrix result() const;

 private:
  static constexpr bool kDoublePruned = kMode == Mode::kDoublePruned;
  static constexpr std::int64_t kNone = -1;
  static constexpr std::size_t kNoEdge = static_cast<std::size_t>(-1);

  std::size_t at(std::int64_t s, std::int64_t v) const {
    return static_cast<std::size_t>(s) * static_cast<std::size_t>(n_) + static_cast<std::size_t>(v);
  }
  bool less_key(std::int64_t s, std::int64_t t, std::int64_t top) const;  // key of t < stored key of top
  void h_remove(std::int64_t s, std::int64_t v);
  void h_push(std::int64_t s, std::int64_t v);
  void relax(std::int64_t s, std::int64_t x, std::size_t edge);
  void settle(std::int64_t s, std::int64_t x);
  void offer(std::int64_t s, std::int64_t t);
  void try_relax(std::int64_t s, std::int64_t x, std::size_t edge, std::size_t cache_edge);
  void deliver(std::int64_t s, std::int64_t u, std::int64_t t, std::size_t e);
  std::int64_t advance(std::int64_t s, std::size_t e);

  std::int64_t n_;
  Adjacency adj_;
  OperationCounts* counts_;

  // D[s][t] = (dist, hops), hops = kNone for infinity; P[s][t] = pred, S[s][t] = first.
  // pred_edge[s][t] is the edge (P[s][t], t) that gave D[s][t] (Double-Pruned only).
  std::vector<weight_t> dist_;
  std::vector<std::int64_t> hops_, pred_, first_;
  std::vector<std::size_t> pred_edge_;
  std::vector<char> settled_;
  std::vector<std::int64_t> order_;  // L[s] = order[s*n ..< s*n + order_len[s]]
  std::vector<std::size_t> order_len_;
  // H[s]: deletable stack as a doubly linked list, top first, with the stored keys.
  std::vector<std::int64_t> h_top_, h_below_, h_above_;
  std::vector<char> in_h_;
  std::vector<weight_t> key_dist_;
  std::vector<std::int64_t> key_hops_, key_pred_;  // key_pred: Double-Pruned only
  // C[x][u]: singly linked list of the entries x*n + s, head c_head[x*n + u].
  std::vector<std::int64_t> c_head_, c_next_;
  std::vector<std::size_t> ptr_;                              // ptr[e]
  std::vector<std::pair<std::int64_t, std::int64_t>> cache_;  // cache[e] (Double-Pruned only)
  std::vector<std::int64_t> queue_;                           // Q
  std::vector<char> in_q_;
};

extern template class PrrEngine<Mode::kEager>;
extern template class PrrEngine<Mode::kDoublePruned>;

// A PR&R variant for non-negative weights.
using NonNegativeApsp = Matrix (*)(vertex_t n, std::span<const Edge> edges, OperationCounts* counts);

// Signed weights: a Bellman-Ford potential p, the variant on the reweighted graph
// w(u, v) + p[u] - p[v] >= 0, and the distances shifted back. Reweighting shifts every
// u-v walk by p[u] - p[v], so the least (distance, edges) pairs are the same walks.
// nullopt iff there is a negative cycle.
std::optional<Matrix> with_reweighting(vertex_t n, std::span<const Edge> edges, NonNegativeApsp apsp,
                                       OperationCounts* counts);

}  // namespace detail
}  // namespace prr::reference
