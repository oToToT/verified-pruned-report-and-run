#include "reference/matrix.hpp"

#include <cstddef>

namespace prr::reference {

Matrix::Matrix(vertex_t n) : n_(n), cells_(static_cast<std::size_t>(n * n)) {}

std::optional<DistancePair>& Matrix::operator()(vertex_t s, vertex_t t) {
  return cells_[static_cast<std::size_t>(s * n_ + t)];
}

const std::optional<DistancePair>& Matrix::operator()(vertex_t s, vertex_t t) const {
  return cells_[static_cast<std::size_t>(s * n_ + t)];
}

bool agrees(const DistanceMatrix& verified, const Matrix& expected) {
  if (verified.size() != expected.size()) return false;
  for (vertex_t s = 0; s < verified.size(); ++s)
    for (vertex_t t = 0; t < verified.size(); ++t)
      if (verified(s, t) != expected(s, t)) return false;
  return true;
}

}  // namespace prr::reference
