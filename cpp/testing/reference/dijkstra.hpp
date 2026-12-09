// n runs of Dijkstra on (distance, edges) pairs. Unverified.
#pragma once

#include <span>

#include "reference/matrix.hpp"

namespace prr::reference {

// Non-negative weights, O(n m log m) with a binary heap.
Matrix dijkstra_apsp(vertex_t n, std::span<const Edge> edges);

}  // namespace prr::reference
