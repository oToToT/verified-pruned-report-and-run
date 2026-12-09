#include "reference/johnson.hpp"

#include <cstddef>
#include <vector>

#include "reference/bellman_ford.hpp"
#include "reference/pruned_report_and_run.hpp"

namespace prr::reference {

// Johnson's reweighting: w'(u,v) = w(u,v) + p[u] - p[v] >= 0 shifts every u-v walk by
// p[u] - p[v], so the least (distance, edges) pairs are the same walks.
// nullopt iff there is a negative cycle.
std::optional<Matrix> johnson(vertex_t n, std::span<const Edge> edges) {
  const auto p = potential(n, edges);
  if (!p) return std::nullopt;
  auto pot = [&](vertex_t v) { return (*p)[static_cast<std::size_t>(v)]; };
  std::vector<Edge> reweighted(edges.begin(), edges.end());
  for (Edge& e : reweighted) e.weight += pot(e.from) - pot(e.to);
  Matrix d = pruned_report_and_run(n, reweighted);
  for (vertex_t s = 0; s < n; ++s)
    for (vertex_t t = 0; t < n; ++t)
      if (d(s, t)) d(s, t)->distance += pot(t) - pot(s);
  return d;
}

}  // namespace prr::reference
