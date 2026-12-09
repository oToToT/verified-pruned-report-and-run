// Standalone tests of the C++20 binding (no test framework needed).
//
//   * hand-written edge cases: empty graph, self-loops, parallel edges, ties,
//     unreachable vertices, negative cycles;
//   * the preconditions of the theorem are checked by the binding;
//   * random graphs: the verified code agrees with the references in cpp/testing.
//
// Exit status 0 iff every check passed.
#include "prr/prr.hpp"

#include <cstdint>
#include <iostream>
#include <limits>
#include <optional>
#include <span>
#include <type_traits>
#include <vector>

#include "random_graphs.hpp"
#include "reference/bellman_ford.hpp"
#include "reference/dijkstra.hpp"
#include "reference/floyd_warshall.hpp"
#include "reference/matrix.hpp"
#include "reference/prr_bulldoze.hpp"
#include "reference/prr_bulldoze_double_pruned.hpp"
#include "reference/prr_double_pruned.hpp"
#include "reference/pruned_report_and_run.hpp"

namespace {

int failures = 0;
int checks = 0;

#define CHECK(cond)                                                                 \
  do {                                                                              \
    ++checks;                                                                       \
    if (!(cond)) {                                                                  \
      ++failures;                                                                   \
      std::cerr << __FILE__ << ':' << __LINE__ << ": check failed: " #cond << '\n'; \
    }                                                                               \
  } while (false)

#define CHECK_THROWS(expr)                     \
  do {                                         \
    bool thrown_ = false;                      \
    try {                                      \
      (void)(expr);                            \
    } catch (const prr::precondition_error&) { \
      thrown_ = true;                          \
    }                                          \
    CHECK(thrown_ && "throws: " #expr);        \
  } while (false)

using prr::DistancePair;
using prr::Edge;
using prr::vertex_t;
using prr::weight_t;

constexpr weight_t kLimit = weight_t{1} << 62;

std::optional<prr::DistanceMatrix> apsp(vertex_t n, const std::vector<Edge>& edges) {
  return prr::apsp(prr::CsrGraph::from_edges(n, edges));
}

// For graphs without a negative cycle.
prr::DistanceMatrix distances(vertex_t n, const std::vector<Edge>& edges) {
  return apsp(n, edges).value();
}

// The result type owns the array of the verified code.
static_assert(!std::is_copy_constructible_v<prr::DistanceMatrix>);
static_assert(std::is_nothrow_move_constructible_v<prr::DistanceMatrix>);

void test_csr() {
  // Rows in input order, the lightest of parallel edges kept, self-loops kept.
  const std::vector<Edge> edges{{2, 0, 4}, {0, 1, 7}, {0, 2, 1}, {0, 1, 3}, {2, 2, 5}, {0, 1, 9}};
  const auto g = prr::CsrGraph::from_edges(3, edges);
  CHECK(g.num_vertices() == 3);
  CHECK(g.num_edges() == 4);
  CHECK((std::vector(g.offsets().begin(), g.offsets().end()) ==
         std::vector<std::int64_t>{0, 2, 2, 4}));
  CHECK((std::vector(g.targets().begin(), g.targets().end()) ==
         std::vector<std::int64_t>{1, 2, 0, 2}));
  CHECK((std::vector(g.weights().begin(), g.weights().end()) == std::vector<weight_t>{3, 1, 4, 5}));

  const auto empty = prr::CsrGraph::from_edges(0, {});
  CHECK(empty.num_vertices() == 0 && empty.num_edges() == 0 && empty.offsets().size() == 1);
}

void test_small_graphs() {
  {  // No vertices.
    const auto d = apsp(0, {});
    CHECK(d && d->size() == 0);
  }
  {  // One vertex, with and without self-loops.
    CHECK(distances(1, {})(0, 0) == (DistancePair{0, 0}));
    CHECK(distances(1, {{0, 0, 5}})(0, 0) == (DistancePair{0, 0}));
    CHECK(distances(1, {{0, 0, 0}})(0, 0) == (DistancePair{0, 0}));
    CHECK(!apsp(1, {{0, 0, -1}}));
  }
  {  // Unreachable vertices.
    const auto d = distances(3, {{0, 1, 2}});
    CHECK(d(0, 1) == (DistancePair{2, 1}));
    CHECK(!d(1, 0) && !d(0, 2) && !d(2, 0));
    CHECK(d(2, 2) == (DistancePair{0, 0}));
  }
  {  // Parallel edges: only the lightest matters.
    const auto d = distances(2, {{0, 1, 5}, {0, 1, 3}, {0, 1, 3}, {0, 1, 8}});
    CHECK(d(0, 1) == (DistancePair{3, 1}));
  }
  {  // Ties in distance are broken by the number of edges.
    const auto d = distances(3, {{0, 2, 1}, {2, 1, 1}, {0, 1, 2}});
    CHECK(d(0, 1) == (DistancePair{2, 1}));
    const auto z = distances(4, {{0, 1, 0}, {1, 2, 0}, {2, 3, 0}, {0, 3, 0}, {0, 2, 0}});
    CHECK(z(0, 3) == (DistancePair{0, 1}));
    CHECK(z(1, 3) == (DistancePair{0, 2}));
  }
  {  // A longer path that is shorter.
    const auto d = distances(4, {{0, 3, 10}, {0, 1, 1}, {1, 2, 1}, {2, 3, 1}});
    CHECK(d(0, 3) == (DistancePair{3, 3}));
  }
  {  // Signed weights without a negative cycle (examples/negative.txt).
    const std::vector<Edge> edges{{0, 1, 4},  {0, 2, 2}, {2, 1, -3}, {1, 3, 2},
                                  {3, 4, -1}, {2, 4, 5}, {4, 0, 3},  {1, 4, 6}};
    const auto d = apsp(5, edges);
    CHECK(d.has_value());
    CHECK(d && (*d)(0, 1) == (DistancePair{-1, 2}));
    CHECK(d && (*d)(0, 4) == (DistancePair{0, 4}));
    CHECK(d && prr::reference::agrees(*d, prr::reference::floyd_warshall(5, edges)));
  }
  {  // Negative cycles, also ones not reachable from vertex 0.
    CHECK(!apsp(4, {{0, 1, 1}, {1, 2, -2}, {2, 1, 1}, {2, 3, 1}, {3, 0, 1}}));
    CHECK(!apsp(4, {{0, 1, 1}, {2, 3, -1}, {3, 2, 0}}));
    CHECK(!apsp(3, {{0, 1, 1}, {2, 2, -7}}));
  }
  {  // A zero cycle is fine, and is never part of a least pair.
    const auto d = apsp(3, {{0, 1, -2}, {1, 0, 2}, {1, 2, 1}});
    CHECK(d && (*d)(0, 0) == (DistancePair{0, 0}) && (*d)(1, 1) == (DistancePair{0, 0}));
    CHECK(d && (*d)(1, 2) == (DistancePair{1, 1}) && (*d)(0, 2) == (DistancePair{-1, 2}));
  }
}

void test_preconditions() {
  constexpr vertex_t kHuge = std::numeric_limits<vertex_t>::max();
  CHECK_THROWS(prr::CsrGraph::from_edges(kHuge, {}));
  CHECK_THROWS(prr::CsrGraph::from_edges(2, std::vector<Edge>{{0, 2, 1}}));
  CHECK_THROWS(prr::CsrGraph::from_edges(2, std::vector<Edge>{{kHuge, 0, 1}}));

  // (n+1) * (P + n*N) < 2^62. Without negative weights: (n+1) * max weight < 2^62,
  // so with n = 3 the largest weight is (2^62 - 1) / 4.
  const weight_t wmax = (kLimit - 1) / 4;
  CHECK_THROWS(apsp(3, {{0, 1, wmax + 1}}));
  {
    const auto d = distances(3, {{0, 1, wmax}, {1, 2, wmax}, {0, 2, wmax}});
    CHECK(d(0, 2) == (DistancePair{wmax, 1}));
  }
  {  // Two heavy edges in a row, distance 2 * wmax.
    const auto d = distances(3, {{0, 1, wmax}, {1, 2, wmax}});
    CHECK(d(0, 2) == (DistancePair{2 * wmax, 2}));
  }

  // Only negative weights, n = 2: 3 * 2N < 2^62.
  const weight_t nmax = (kLimit - 1) / 6;
  CHECK_THROWS(apsp(2, {{0, 1, -nmax - 1}}));
  CHECK_THROWS(apsp(2, {{0, 1, std::numeric_limits<weight_t>::min()}}));
  CHECK(distances(2, {{0, 1, -nmax}})(0, 1) == (DistancePair{-nmax, 1}));

  // Both signs, n = 2: 3 * (P + 2N) < 2^62, on a cycle of length P - N >= 0.
  const weight_t sum = (kLimit - 1) / 3, neg = sum / 4, pos = sum - 2 * neg;
  CHECK_THROWS(apsp(2, {{0, 1, pos + 1}, {1, 0, -neg}}));
  CHECK_THROWS(apsp(2, {{0, 1, pos}, {1, 0, -neg - 1}}));
  {
    const auto d = distances(2, {{0, 1, pos}, {1, 0, -neg}});
    CHECK(d(0, 1) == (DistancePair{pos, 1}) && d(1, 0) == (DistancePair{-neg, 1}));
    CHECK(d(0, 0) == (DistancePair{0, 0}) && d(1, 1) == (DistancePair{0, 0}));
  }

  // A heavy negative cycle on every pair: Bellman-Ford relaxes along walks of up to 27
  // edges, which would leave the 64 bit range without the floor at -2^62.
  {
    const weight_t w = (kLimit - 1) / 12;  // 4 * (0 + 3w) < 2^62
    std::vector<Edge> edges;
    for (vertex_t x = 0; x < 3; ++x)
      for (vertex_t t = 0; t < 3; ++t) edges.push_back({x, t, -w});
    CHECK(!apsp(3, edges));
  }
}

// The verified variations and every reference variant (PR&R, Bulldoze, Double-Pruned,
// Bull+DP) agree with the verified PR&R, including on whether there is a negative cycle.
void check_variants(vertex_t n, const std::vector<Edge>& edges) {
  using Variant = std::optional<prr::reference::Matrix> (*)(vertex_t, std::span<const Edge>,
                                                            prr::reference::OperationCounts*);
  const auto d = apsp(n, edges);
  const auto g = prr::CsrGraph::from_edges(n, edges);
  for (const prr::Algorithm a : {prr::Algorithm::bulldoze, prr::Algorithm::double_pruned,
                                 prr::Algorithm::bulldoze_double_pruned}) {
    const auto v = prr::apsp(g, a);
    CHECK(d.has_value() == v.has_value());
    if (d && v)
      for (vertex_t s = 0; s < n; ++s)
        for (vertex_t t = 0; t < n; ++t) CHECK((*d)(s, t) == (*v)(s, t));
  }
  for (const Variant variant :
       {Variant{&prr::reference::pruned_report_and_run}, Variant{&prr::reference::prr_bulldoze},
        Variant{&prr::reference::prr_double_pruned},
        Variant{&prr::reference::prr_bulldoze_double_pruned}}) {
    const auto r = variant(n, edges, nullptr);
    CHECK(d.has_value() == r.has_value());
    if (d && r) CHECK(prr::reference::agrees(*d, *r));
  }
}

// Small dense graphs with weights in 0 ..= 2: many equal distance pairs, so the
// tie-breaking of every variant is exercised.
void test_variants_with_ties() {
  int graphs = 0;
  for (vertex_t n = 1; n <= 12; ++n)
    for (std::uint64_t seed = 1; seed <= 40; ++seed) {
      const std::int64_t m = static_cast<std::int64_t>(seed % 4 + 1) * n * n / 2;
      const auto edges = prr::testing::random_edges(n, m, 0, 2, seed * 7919 + static_cast<std::uint64_t>(n));
      check_variants(n, edges);
      CHECK(prr::reference::agrees(distances(n, edges), prr::reference::floyd_warshall(n, edges)));
      ++graphs;
    }
  std::cout << "variants with ties: " << graphs << " graphs\n";
}

void test_random() {
  struct Case {
    vertex_t n;
    std::int64_t m;
  };
  const std::vector<Case> cases{{1, 0},    {1, 3},      {2, 3},      {3, 9},
                                {5, 4},    {10, 30},    {12, 140},   {40, 200},
                                {80, 160}, {100, 1000}, {150, 3000}, {200, 400}};
  int graphs = 0;
  for (const auto& [n, m] : cases) {
    for (std::uint64_t seed = 1; seed <= 6; ++seed) {
      const std::uint64_t s = seed * 1000003 + static_cast<std::uint64_t>(n * 31 + m);
      const bool small = n <= 100;

      // Non-negative weights; a small range gives many ties.
      for (const weight_t hi : {weight_t{0}, weight_t{3}, weight_t{1000}}) {
        const auto edges =
            prr::testing::random_edges(n, m, 0, hi, s + static_cast<std::uint64_t>(hi));
        const auto d = distances(n, edges);
        const auto dij = prr::reference::dijkstra_apsp(n, edges);
        CHECK(prr::reference::agrees(d, dij));
        CHECK(prr::reference::pruned_report_and_run(n, edges) == dij);
        if (small) CHECK(prr::reference::floyd_warshall(n, edges) == dij);
        check_variants(n, edges);
        ++graphs;
      }

      // Negative weights, no negative cycle.
      {
        const auto edges = prr::testing::random_potential_edges(n, m, 5, 10, s);
        const auto d = apsp(n, edges);
        const auto r = prr::reference::pruned_report_and_run(n, edges);
        CHECK(d && r && prr::reference::agrees(*d, *r));
        if (small && d) CHECK(prr::reference::agrees(*d, prr::reference::floyd_warshall(n, edges)));
        check_variants(n, edges);
        ++graphs;
      }

      // Arbitrary small signed weights: negative cycles are likely on dense graphs.
      {
        const std::int64_t sparse = n <= 3 ? m : n * 3 / 4;
        for (const std::int64_t mm : {sparse, m}) {
          const auto edges =
              prr::testing::random_edges(n, mm, -3, 9, s + 17 + static_cast<std::uint64_t>(mm));
          const auto d = apsp(n, edges);
          const bool negative = prr::reference::negative_cycle(n, edges);
          CHECK(d.has_value() == !negative);
          if (d && !negative) {
            CHECK(prr::reference::agrees(*d, *prr::reference::pruned_report_and_run(n, edges)));
            if (small) CHECK(prr::reference::agrees(*d, prr::reference::floyd_warshall(n, edges)));
          }
          check_variants(n, edges);
          ++graphs;
        }
      }
    }
  }
  std::cout << "random: " << graphs << " graphs\n";
}

}  // namespace

int main() {
  test_csr();
  test_small_graphs();
  test_preconditions();
  test_random();
  test_variants_with_ties();
  std::cout << checks - failures << " of " << checks << " checks passed\n";
  return failures == 0 ? 0 : 1;
}
