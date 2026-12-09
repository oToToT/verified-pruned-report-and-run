// Unverified reference implementations, used by the tests and the benchmark.
//
//   pruned_report_and_run  PR&R (Algorithms 3 and 4 of arXiv:2612.10885), straight from
//                          the paper, with the same data structures as the verified code
//   dijkstra_apsp          n runs of Dijkstra on (distance, edges) pairs
//   potential              Bellman-Ford from a virtual source
//   negative_cycle         whether potential fails
//   floyd_warshall         Floyd-Warshall on (distance, edges) pairs
//   johnson                Bellman-Ford potential, then pruned_report_and_run
//
// All of them take the edge list as it is: parallel edges and self-loops are allowed.
// They compute the same function as the verified code: for every pair (s, t), the
// lexicographically least (distance, number of edges) over all walks from s to t.
// They throw std::invalid_argument for endpoints out of range, and the APSP functions
// for non-negative weights also for a negative weight.
#pragma once

#include <cstddef>
#include <optional>
#include <span>
#include <vector>

#include "prr/prr.hpp"

namespace prr::reference {

// The n x n matrix of distance pairs; nullopt for unreachable pairs.
class Matrix {
 public:
  explicit Matrix(vertex_t n);
  vertex_t size() const noexcept { return n_; }
  std::optional<DistancePair>& operator()(vertex_t s, vertex_t t);
  const std::optional<DistancePair>& operator()(vertex_t s, vertex_t t) const;
  friend bool operator==(const Matrix&, const Matrix&) = default;

 private:
  vertex_t n_;
  std::vector<std::optional<DistancePair>> cells_;
};

// Pruned Report-and-Run for non-negative weights, O(n(n+m)) time and O(n^2 + m) space.
Matrix pruned_report_and_run(vertex_t n, std::span<const Edge> edges);

// n runs of Dijkstra with a binary heap, O(n m log m). Non-negative weights.
Matrix dijkstra_apsp(vertex_t n, std::span<const Edge> edges);

// A potential p with p[u] + w >= p[v] for every edge (u, v, w), or nullopt if the graph
// has a cycle of negative length.
std::optional<std::vector<weight_t>> potential(vertex_t n, std::span<const Edge> edges);

bool negative_cycle(vertex_t n, std::span<const Edge> edges);

// O(n^3). Requires that there is no negative cycle (otherwise the numbers can grow
// exponentially).
Matrix floyd_warshall(vertex_t n, std::span<const Edge> edges);

// nullopt iff there is a negative cycle.
std::optional<Matrix> johnson(vertex_t n, std::span<const Edge> edges);

// Whether the result of the verified code equals a reference result.
bool agrees(const DistanceMatrix& verified, const Matrix& expected);

}  // namespace prr::reference
