// Pruned Report-and-Run (Algorithms 3 and 4 of arXiv:2612.10885), straight from the
// paper, with the same data structures as the verified code. Unverified.
#pragma once

#include <span>

#include "reference/matrix.hpp"

namespace prr::reference {

// Non-negative weights, O(n(n+m)) time and O(n^2 + m) space.
Matrix pruned_report_and_run(vertex_t n, std::span<const Edge> edges);

}  // namespace prr::reference
