// Out-edges grouped by source, shared by the reference implementations.
#pragma once

#include <cstddef>
#include <span>
#include <vector>

#include "prr/prr.hpp"

namespace prr::reference {

// The edges grouped by source, in input order within a source. Throws
// std::invalid_argument for endpoints out of range.
struct Adjacency {
  Adjacency(vertex_t n, std::span<const Edge> es);

  // The out-edges of x.
  std::span<const Edge> out(std::size_t x) const {
    return std::span(edges).subspan(start[x], start[x + 1] - start[x]);
  }

  std::vector<std::size_t> start;  // out-edges of x: edges[start[x] ..< start[x+1]]
  std::vector<Edge> edges;
};

}  // namespace prr::reference
