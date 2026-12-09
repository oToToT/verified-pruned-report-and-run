#include "reference/bellman_ford.hpp"

#include <cstddef>
#include <stdexcept>

namespace prr::reference {

// Bellman-Ford from a virtual source joined to every vertex with weight 0.
// Returns a potential p with p[u] + w >= p[v] for every edge (u, v, w),
// or nullopt if the graph has a cycle of negative length.
std::optional<std::vector<weight_t>> potential(vertex_t n, std::span<const Edge> edges) {
  std::vector<weight_t> p(n, 0);
  // With the virtual source there are n + 1 vertices, so n rounds settle every distance.
  for (vertex_t round = 0; round <= n; ++round) {
    bool changed = false;
    for (const Edge& e : edges) {
      if (e.from >= n || e.to >= n)
        throw std::invalid_argument("edge endpoint out of range");
      if (p[e.from] + e.weight < p[e.to]) {
        p[e.to] = p[e.from] + e.weight;
        changed = true;
      }
    }
    if (!changed) return p;
  }
  return std::nullopt;
}

bool negative_cycle(vertex_t n, std::span<const Edge> edges) { return !potential(n, edges); }

}  // namespace prr::reference
