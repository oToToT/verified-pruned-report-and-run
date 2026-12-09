// Floyd-Warshall on (distance, edges) pairs. Unverified.
#pragma once

#include <span>

#include "reference/matrix.hpp"

namespace prr::reference {

// Signed weights, O(n^3). Requires that there is no negative cycle (otherwise the
// numbers can grow exponentially).
Matrix floyd_warshall(vertex_t n, std::span<const Edge> edges);

}  // namespace prr::reference
