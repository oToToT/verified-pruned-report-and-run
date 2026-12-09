#include "reference/floyd_warshall.hpp"

#include <stdexcept>

namespace prr::reference {

// Floyd-Warshall on (distance, edges) pairs, O(n^3). Requires that there is no
// negative cycle (otherwise the numbers can grow exponentially).
Matrix floyd_warshall(vertex_t n, std::span<const Edge> edges) {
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

}  // namespace prr::reference
