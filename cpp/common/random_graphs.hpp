// Random graphs for the tests and the benchmark (deterministic for a given seed).
#pragma once

#include <cstdint>
#include <random>
#include <vector>

#include "prr/prr.hpp"

namespace prr::testing {

// m random edges (u, v, w) with u, v uniform in 0 ..< n (so self-loops and parallel
// edges occur) and w uniform in lo ..= hi.
inline std::vector<Edge> random_edges(vertex_t n, std::int64_t m, weight_t lo, weight_t hi,
                                      std::uint64_t seed) {
  std::mt19937_64 rng(seed);
  std::uniform_int_distribution<vertex_t> vertex(0, n - 1);
  std::uniform_int_distribution<weight_t> weight(lo, hi);
  std::vector<Edge> edges;
  edges.reserve(static_cast<std::size_t>(m));
  for (std::int64_t i = 0; i < m; ++i) {
    const vertex_t u = vertex(rng), v = vertex(rng);
    edges.push_back({u, v, weight(rng)});
  }
  return edges;
}

// Signed weights without a negative cycle: w = b + p(u) - p(v) with b in 0 ..= hi and a
// random potential p in -spread ..= spread (every cycle has the length of its b-sum).
inline std::vector<Edge> random_potential_edges(vertex_t n, std::int64_t m, weight_t hi,
                                                weight_t spread, std::uint64_t seed) {
  std::vector<Edge> edges = random_edges(n, m, 0, hi, seed);
  std::mt19937_64 rng(seed ^ 0x9E3779B97F4A7C15ULL);
  std::uniform_int_distribution<weight_t> pot(-spread, spread);
  std::vector<weight_t> p(static_cast<std::size_t>(n));
  for (auto& x : p) x = pot(rng);
  for (Edge& e : edges) e.weight += p[static_cast<std::size_t>(e.from)] - p[static_cast<std::size_t>(e.to)];
  return edges;
}

}  // namespace prr::testing
