// Pruned Report-and-Run (Algorithms 3 and 4 of arXiv:2612.10885), straight from the
// paper, with the same data structures as the verified code, and with Johnson's
// reweighting for signed weights, as in the verified code. Unverified.
#pragma once

#include <optional>
#include <span>

#include "reference/matrix.hpp"

namespace prr::reference {

// Signed weights: a Bellman-Ford potential, O(nm), then PR&R on the reweighted graph,
// O(n(n+m)) time and O(n^2 + m) space. nullopt iff there is a negative cycle.
std::optional<Matrix> pruned_report_and_run(vertex_t n, std::span<const Edge> edges);

}  // namespace prr::reference
