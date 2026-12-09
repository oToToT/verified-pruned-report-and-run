// Bellman-Ford from a virtual source joined to every vertex with weight 0. Unverified.
#pragma once

#include <optional>
#include <span>
#include <vector>

#include "prr/prr.hpp"

namespace prr::reference {

// A potential p with p[u] + w >= p[v] for every edge (u, v, w), or nullopt if the graph
// has a cycle of negative length. O(nm).
std::optional<std::vector<weight_t>> potential(vertex_t n, std::span<const Edge> edges);

bool negative_cycle(vertex_t n, std::span<const Edge> edges);

}  // namespace prr::reference
