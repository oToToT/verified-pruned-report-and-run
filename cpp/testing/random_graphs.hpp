// Random graphs for the tests and the benchmark (deterministic for a given seed).
#pragma once

#include <cstdint>
#include <vector>

#include "prr/prr.hpp"

namespace prr::testing {

// m random edges (u, v, w) with u, v uniform in 0 ..< n (so self-loops and parallel
// edges occur) and w uniform in lo ..= hi. Requires n >= 1.
std::vector<Edge> random_edges(vertex_t n, std::int64_t m, weight_t lo, weight_t hi,
                               std::uint64_t seed);

// The random graphs of Section 7 of arXiv:2612.10885: m distinct ordered pairs (u, v) with
// u != v, sampled uniformly without replacement, and w uniform in lo ..= hi.
// Requires m <= n (n - 1).
std::vector<Edge> random_simple_edges(vertex_t n, std::int64_t m, weight_t lo, weight_t hi,
                                      std::uint64_t seed);

// Signed weights without a negative cycle: w = b + p(u) - p(v) with b in 0 ..= hi and a
// random potential p in -spread ..= spread (every cycle has the length of its b-sum).
std::vector<Edge> random_potential_edges(vertex_t n, std::int64_t m, weight_t hi, weight_t spread,
                                         std::uint64_t seed);

}  // namespace prr::testing
