#include "reference/dijkstra.hpp"

#include <functional>
#include <queue>
#include <stdexcept>
#include <tuple>
#include <vector>

#include "reference/adjacency.hpp"

namespace prr::reference {

// n runs of Dijkstra with a binary heap on (distance, edges), O(n m log m).
Matrix dijkstra_apsp(vertex_t n, std::span<const Edge> edges) {
  for (const Edge& e : edges)
    if (e.weight < 0) throw std::invalid_argument("negative weight");
  const Adjacency adj(n, edges);
  Matrix result(n);
  using Item = std::tuple<weight_t, std::int64_t, vertex_t>;
  std::priority_queue<Item, std::vector<Item>, std::greater<>> heap;
  for (vertex_t s = 0; s < n; ++s) {
    result(s, s) = DistancePair{0, 0};
    heap.emplace(0, 0, s);
    while (!heap.empty()) {
      const auto [d, h, x] = heap.top();
      heap.pop();
      if (result(s, x) != DistancePair{d, h}) continue;
      for (const Edge& e : adj.out(static_cast<std::size_t>(x))) {
        const DistancePair cand{d + e.weight, h + 1};
        auto& cell = result(s, e.to);
        if (!cell || cand < *cell) {
          cell = cand;
          heap.emplace(cand.distance, cand.edges, e.to);
        }
      }
    }
  }
  return result;
}

}  // namespace prr::reference
