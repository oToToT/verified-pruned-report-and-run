#include "random_graphs.hpp"

#include <random>
#include <stdexcept>
#include <unordered_set>

namespace prr::testing {

std::vector<Edge> random_edges(vertex_t n, std::int64_t m, weight_t lo, weight_t hi,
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

std::vector<Edge> random_simple_edges(vertex_t n, std::int64_t m, weight_t lo, weight_t hi,
                                      std::uint64_t seed) {
  if (m > n * (n - 1)) throw std::invalid_argument("too many edges for a simple graph");
  std::mt19937_64 rng(seed);
  std::uniform_int_distribution<vertex_t> vertex(0, n - 1);
  std::uniform_int_distribution<weight_t> weight(lo, hi);
  std::unordered_set<std::int64_t> used;
  std::vector<Edge> edges;
  edges.reserve(static_cast<std::size_t>(m));
  while (static_cast<std::int64_t>(edges.size()) < m) {
    const vertex_t u = vertex(rng), v = vertex(rng);
    if (u == v || !used.insert(u * n + v).second) continue;
    edges.push_back({u, v, weight(rng)});
  }
  return edges;
}

std::vector<Edge> random_potential_edges(vertex_t n, std::int64_t m, weight_t hi, weight_t spread,
                                         std::uint64_t seed) {
  std::vector<Edge> edges = random_edges(n, m, 0, hi, seed);
  std::mt19937_64 rng(seed ^ 0x9E3779B97F4A7C15ULL);
  std::uniform_int_distribution<weight_t> pot(-spread, spread);
  std::vector<weight_t> p(static_cast<std::size_t>(n));
  for (auto& x : p) x = pot(rng);
  for (Edge& e : edges)
    e.weight += p[static_cast<std::size_t>(e.from)] - p[static_cast<std::size_t>(e.to)];
  return edges;
}

}  // namespace prr::testing
