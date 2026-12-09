// The result type of the reference implementations, and the comparison with the
// verified code.
//
// Every reference implementation takes the edge list as it is: parallel edges and
// self-loops are allowed. They compute the same function as the verified code: for every
// pair (s, t), the lexicographically least (distance, number of edges) over all walks
// from s to t. They throw std::invalid_argument for endpoints out of range, and the ones
// for non-negative weights also for a negative weight.
#pragma once

#include <optional>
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

// Whether the result of the verified code equals a reference result.
bool agrees(const DistanceMatrix& verified, const Matrix& expected);

}  // namespace prr::reference
