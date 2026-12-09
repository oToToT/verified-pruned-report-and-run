#include "reference/adjacency.hpp"

#include <stdexcept>

namespace prr::reference {

Adjacency::Adjacency(vertex_t n, std::span<const Edge> es)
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

}  // namespace prr::reference
