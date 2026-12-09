// Johnson's reweighting: a Bellman-Ford potential, then pruned_report_and_run on the
// reweighted graph. Unverified.
#pragma once

#include <optional>
#include <span>

#include "reference/matrix.hpp"

namespace prr::reference {

// Signed weights, O(n(n+m)) after O(nm) for the potential. nullopt iff there is a
// negative cycle.
std::optional<Matrix> johnson(vertex_t n, std::span<const Edge> edges);

}  // namespace prr::reference
