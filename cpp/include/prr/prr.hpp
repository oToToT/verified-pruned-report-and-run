// C++20 binding for the verified LLVM code (build/generated/prr.ll, made by `make proof`).
//
// The exported functions are proved correct in Isabelle/LLVM with Time: prr_apsp by
// theorem apsp_impl_correct in thys/impl/apsp/PRR_APSP.thy, and the variations by the
// theorems in thys/impl/export/PRR_Export.thy. All have the same specification.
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

using vertex_t = std::size_t;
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

// The core algorithm: PR&R, or one of its variations from Section 6 of the paper. All
// compute the same matrix.
enum class Algorithm {
  standard,       // Pruned Report-and-Run
  bulldoze,       // its Bulldoze variation
  double_pruned,  // its Double-Pruned variation
  bulldoze_double_pruned,  // the two combined (Bull+DP)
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
  // Runs in O(n + m). Throws precondition_error for vertices out of range and for
  // n >= 2^62.
  static CsrGraph from_edges(vertex_t n, std::span<const Edge> edges);

  vertex_t num_vertices() const noexcept { return n_; }
  std::size_t num_edges() const noexcept { return targets_.size(); }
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
  DistanceMatrix(vertex_t n, std::int64_t* data) noexcept : n_(n), data_(data) {}

  // The array of apsp_result: entry 0 is the negative-cycle flag, the distance of
  // (s,t) is at 1 + s*n + t and the number of edges plus one (0: unreachable) at
  // 1 + n*n + s*n + t.
  vertex_t n_;
  std::unique_ptr<std::int64_t, Free> data_;

  friend std::optional<DistanceMatrix> apsp(const CsrGraph&, Algorithm);
};

// All-pairs shortest paths with signed weights, in O(n(n+m)): Bellman-Ford (stopping
// after the first pass that changes nothing, so a single pass for non-negative weights),
// Johnson's reweighting, then Pruned Report-and-Run (or the variation chosen).
// nullopt iff the graph has a cycle of negative length.
// Requires 24 + 13n^2 + 5n + 3m < 2^62 and (n+1) * (P + n*N) < 2^62, where P is the
// largest positive weight and N the magnitude of the most negative one (each 0 if there
// is none). For non-negative weights this is (n+1) * max weight < 2^62.
std::optional<DistanceMatrix> apsp(const CsrGraph& g, Algorithm algorithm = Algorithm::standard);

}  // namespace prr
