// C++20 binding for the verified LLVM code (build/generated/prr.ll, made by `make proof`).
//
// The two exported functions are proved correct in Isabelle/LLVM with Time:
//
//   prr_apsp     theorem prr_impl_correct      (thys/impl/main/PRR_Main.thy)
//   prr_johnson  theorem johnson_impl_correct  (thys/impl/johnson/PRR_Johnson_Impl.thy)
//
// The binding is not verified. It does three things:
//   * it turns an edge list into the CSR form the theorems assume (no repeated
//     (from, to) pairs; of parallel edges only the lightest is kept, which does not
//     change any distance pair);
//   * it checks the size and weight bounds of the theorems exactly and throws
//     prr::precondition_error if one fails, instead of calling the verified code;
//   * it owns the arrays returned by the verified code and decodes them.
#pragma once

#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <memory>
#include <optional>
#include <span>
#include <stdexcept>
#include <vector>

namespace prr {

using vertex_t = std::int64_t;
using weight_t = std::int64_t;

struct Edge {
  vertex_t from;
  vertex_t to;
  weight_t weight;
};

// The lexicographically least (distance, number of edges) over all walks.
struct DistancePair {
  weight_t distance;
  std::int64_t edges;
  friend auto operator<=>(const DistancePair&, const DistancePair&) = default;
};

// A precondition of the verified code does not hold for this input.
class precondition_error : public std::invalid_argument {
 public:
  using std::invalid_argument::invalid_argument;
};

// A graph in compressed sparse row form: the out-edges of x are the indices
// offsets()[x] ..< offsets()[x+1] of targets() and weights().
class CsrGraph {
 public:
  // Vertices are 0 ..< n. Self-loops are kept (a negative one is a negative cycle).
  // Runs in O(n + m). Throws precondition_error for vertices out of range.
  static CsrGraph from_edges(vertex_t n, std::span<const Edge> edges);

  vertex_t num_vertices() const noexcept { return n_; }
  std::int64_t num_edges() const noexcept { return static_cast<std::int64_t>(targets_.size()); }
  std::span<const std::int64_t> offsets() const noexcept { return offsets_; }
  std::span<const std::int64_t> targets() const noexcept { return targets_; }
  std::span<const weight_t> weights() const noexcept { return weights_; }

 private:
  vertex_t n_ = 0;
  std::vector<std::int64_t> offsets_{0};
  std::vector<std::int64_t> targets_;
  std::vector<weight_t> weights_;
};

// The n x n matrix of distance pairs, backed by the array the verified code returned.
class DistanceMatrix {
 public:
  vertex_t size() const noexcept { return n_; }
  // nullopt if t is unreachable from s. Requires s, t < size().
  std::optional<DistancePair> operator()(vertex_t s, vertex_t t) const noexcept;

 private:
  struct Free {
    void operator()(std::int64_t* p) const noexcept { std::free(p); }
  };
  DistanceMatrix(vertex_t n, std::int64_t* data, std::size_t distance_base) noexcept;

  vertex_t n_;
  std::unique_ptr<std::int64_t, Free> data_;
  std::size_t distance_base_;  // distance of (s,t) at distance_base_ + s*n + t
  std::size_t edges_base_;     // number of edges plus one (0: unreachable) at edges_base_ + s*n + t

  friend DistanceMatrix apsp(const CsrGraph&);
  friend std::optional<DistanceMatrix> johnson(const CsrGraph&);
};

// Non-negative weights: Pruned Report-and-Run, O(n(n+m)).
// Requires 24 + 13n^2 + 5n + 3m < 2^62 and (n+1) * max weight < 2^62.
DistanceMatrix apsp(const CsrGraph& g);

// Signed weights: Johnson's reweighting with Bellman-Ford, then PR&R, O(n(n+m)).
// nullopt iff the graph has a cycle of negative length.
// Requires 24 + 13n^2 + 5n + 3m < 2^62 and (n+1) * (n*m + n + 1) * max|weight| < 2^62.
std::optional<DistanceMatrix> johnson(const CsrGraph& g);

}  // namespace prr
