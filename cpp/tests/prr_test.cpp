// Standalone tests of the C++20 binding (no test framework needed).
//
//   * hand-written edge cases: empty graph, self-loops, parallel edges, ties,
//     unreachable vertices, negative cycles;
//   * the preconditions of the theorems are checked by the binding;
//   * random graphs: the verified code agrees with the references in prr/reference.hpp.
//
// Exit status 0 iff every check passed.
#include <cstdint>
#include <iostream>
#include <limits>
#include <optional>
#include <type_traits>
#include <vector>

#include "prr/prr.hpp"
#include "prr/reference.hpp"
#include "random_graphs.hpp"

namespace {

int failures = 0;
int checks = 0;

#define CHECK(cond)                                                                   \
  do {                                                                                \
    ++checks;                                                                         \
    if (!(cond)) {                                                                    \
      ++failures;                                                                     \
      std::cerr << __FILE__ << ':' << __LINE__ << ": check failed: " #cond << '\n'; \
    }                                                                                 \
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

bool same(const prr::DistanceMatrix& a, const prr::ref::Matrix& b) {
  if (a.size() != b.size()) return false;
  for (vertex_t s = 0; s < a.size(); ++s)
    for (vertex_t t = 0; t < a.size(); ++t)
      if (a(s, t) != b(s, t)) return false;
  return true;
}

prr::DistanceMatrix apsp(vertex_t n, const std::vector<Edge>& edges) {
  return prr::apsp(prr::CsrGraph::from_edges(n, edges));
}

std::optional<prr::DistanceMatrix> johnson(vertex_t n, const std::vector<Edge>& edges) {
  return prr::johnson(prr::CsrGraph::from_edges(n, edges));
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
  CHECK((std::vector(g.offsets().begin(), g.offsets().end()) == std::vector<std::int64_t>{0, 2, 2, 4}));
  CHECK((std::vector(g.targets().begin(), g.targets().end()) == std::vector<std::int64_t>{1, 2, 0, 2}));
  CHECK((std::vector(g.weights().begin(), g.weights().end()) == std::vector<weight_t>{3, 1, 4, 5}));

  const auto empty = prr::CsrGraph::from_edges(0, {});
  CHECK(empty.num_vertices() == 0 && empty.num_edges() == 0 && empty.offsets().size() == 1);
}

void test_small_graphs() {
  {  // No vertices.
    CHECK(apsp(0, {}).size() == 0);
    const auto j = johnson(0, {});
    CHECK(j && j->size() == 0);
  }
  {  // One vertex, with and without self-loops.
    CHECK(apsp(1, {})(0, 0) == (DistancePair{0, 0}));
    CHECK(apsp(1, {{0, 0, 5}})(0, 0) == (DistancePair{0, 0}));
    CHECK(apsp(1, {{0, 0, 0}})(0, 0) == (DistancePair{0, 0}));
    CHECK(johnson(1, {{0, 0, 0}}).value()(0, 0) == (DistancePair{0, 0}));
    CHECK(!johnson(1, {{0, 0, -1}}));
  }
  {  // Unreachable vertices.
    const auto d = apsp(3, {{0, 1, 2}});
    CHECK(d(0, 1) == (DistancePair{2, 1}));
    CHECK(!d(1, 0) && !d(0, 2) && !d(2, 0));
    CHECK(d(2, 2) == (DistancePair{0, 0}));
  }
  {  // Parallel edges: only the lightest matters.
    const auto d = apsp(2, {{0, 1, 5}, {0, 1, 3}, {0, 1, 3}, {0, 1, 8}});
    CHECK(d(0, 1) == (DistancePair{3, 1}));
  }
  {  // Ties in distance are broken by the number of edges.
    const auto d = apsp(3, {{0, 2, 1}, {2, 1, 1}, {0, 1, 2}});
    CHECK(d(0, 1) == (DistancePair{2, 1}));
    const auto z = apsp(4, {{0, 1, 0}, {1, 2, 0}, {2, 3, 0}, {0, 3, 0}, {0, 2, 0}});
    CHECK(z(0, 3) == (DistancePair{0, 1}));
    CHECK(z(1, 3) == (DistancePair{0, 2}));
  }
  {  // A longer path that is shorter.
    const auto d = apsp(4, {{0, 3, 10}, {0, 1, 1}, {1, 2, 1}, {2, 3, 1}});
    CHECK(d(0, 3) == (DistancePair{3, 3}));
  }
  {  // Signed weights without a negative cycle (examples/negative.txt).
    const std::vector<Edge> edges{{0, 1, 4}, {0, 2, 2}, {2, 1, -3}, {1, 3, 2},
                                  {3, 4, -1}, {2, 4, 5}, {4, 0, 3}, {1, 4, 6}};
    const auto d = johnson(5, edges);
    CHECK(d.has_value());
    CHECK(d && (*d)(0, 1) == (DistancePair{-1, 2}));
    CHECK(d && (*d)(0, 4) == (DistancePair{0, 4}));
    CHECK(d && same(*d, prr::ref::floyd_warshall(5, edges)));
  }
  {  // Negative cycles, also ones not reachable from vertex 0.
    CHECK(!johnson(4, {{0, 1, 1}, {1, 2, -2}, {2, 1, 1}, {2, 3, 1}, {3, 0, 1}}));
    CHECK(!johnson(4, {{0, 1, 1}, {2, 3, -1}, {3, 2, 0}}));
    CHECK(!johnson(3, {{0, 1, 1}, {2, 2, -7}}));
  }
  {  // A zero cycle is fine, and is never part of a least pair.
    const auto d = johnson(3, {{0, 1, -2}, {1, 0, 2}, {1, 2, 1}});
    CHECK(d && (*d)(0, 0) == (DistancePair{0, 0}) && (*d)(1, 1) == (DistancePair{0, 0}));
    CHECK(d && (*d)(1, 2) == (DistancePair{1, 1}) && (*d)(0, 2) == (DistancePair{-1, 2}));
  }
}

void test_preconditions() {
  CHECK_THROWS(prr::CsrGraph::from_edges(-1, {}));
  CHECK_THROWS(prr::CsrGraph::from_edges(2, std::vector<Edge>{{0, 2, 1}}));
  CHECK_THROWS(prr::CsrGraph::from_edges(2, std::vector<Edge>{{-1, 0, 1}}));
  CHECK_THROWS(apsp(2, {{0, 1, -1}}));

  // apsp: (n+1) * max weight < 2^62. With n = 3: max weight (2^62 - 1) / 4.
  const weight_t wmax = (kLimit - 1) / 4;
  CHECK_THROWS(apsp(3, {{0, 1, wmax + 1}}));
  {
    const auto d = apsp(3, {{0, 1, wmax}, {1, 2, wmax}, {0, 2, wmax}});
    CHECK(d(0, 2) == (DistancePair{wmax, 1}));
  }
  {  // Two heavy edges in a row, distance 2 * wmax.
    const auto d = apsp(3, {{0, 1, wmax}, {1, 2, wmax}});
    CHECK(d(0, 2) == (DistancePair{2 * wmax, 2}));
  }

  // johnson: (n+1) * (n*m + n + 1) * max|w| < 2^62. With n = 2, m = 1: 3 * 5 = 15.
  const weight_t jmax = (kLimit - 1) / 15;
  CHECK_THROWS(johnson(2, {{0, 1, jmax + 1}}));
  CHECK_THROWS(johnson(2, {{0, 1, -jmax - 1}}));
  CHECK_THROWS(johnson(2, {{0, 1, std::numeric_limits<weight_t>::min()}}));
  CHECK(johnson(2, {{0, 1, -jmax}}).value()(0, 1) == (DistancePair{-jmax, 1}));
  CHECK(johnson(2, {{0, 1, jmax}}).value()(0, 1) == (DistancePair{jmax, 1}));
}

void test_random() {
  struct Case {
    vertex_t n;
    std::int64_t m;
  };
  const std::vector<Case> cases{{1, 0},   {1, 3},   {2, 3},    {3, 9},    {5, 4},    {10, 30},
                                {12, 140}, {40, 200}, {80, 160}, {100, 1000}, {150, 3000}, {200, 400}};
  int graphs = 0;
  for (const auto& [n, m] : cases) {
    for (std::uint64_t seed = 1; seed <= 6; ++seed) {
      const std::uint64_t s = seed * 1000003 + static_cast<std::uint64_t>(n * 31 + m);
      const bool small = n <= 100;

      // Non-negative weights; a small range gives many ties.
      for (const weight_t hi : {weight_t{0}, weight_t{3}, weight_t{1000}}) {
        const auto edges = prr::testing::random_edges(n, m, 0, hi, s + static_cast<std::uint64_t>(hi));
        const auto d = apsp(n, edges);
        const auto dij = prr::ref::dijkstra_apsp(n, edges);
        CHECK(same(d, dij));
        CHECK(prr::ref::pruned_report_and_run(n, edges) == dij);
        if (small) CHECK(prr::ref::floyd_warshall(n, edges) == dij);
        ++graphs;
      }

      // Negative weights, no negative cycle.
      {
        const auto edges = prr::testing::random_potential_edges(n, m, 5, 10, s);
        const auto d = johnson(n, edges);
        const auto r = prr::ref::johnson(n, edges);
        CHECK(d && r && same(*d, *r));
        if (small && d) CHECK(same(*d, prr::ref::floyd_warshall(n, edges)));
        ++graphs;
      }

      // Arbitrary small signed weights: negative cycles are likely on dense graphs.
      {
        const std::int64_t sparse = n <= 3 ? m : n * 3 / 4;
        for (const std::int64_t mm : {sparse, m}) {
          const auto edges = prr::testing::random_edges(n, mm, -3, 9, s + 17 + static_cast<std::uint64_t>(mm));
          const auto d = johnson(n, edges);
          const bool negative = prr::ref::negative_cycle(n, edges);
          CHECK(d.has_value() == !negative);
          if (d && !negative) {
            CHECK(same(*d, *prr::ref::johnson(n, edges)));
            if (small) CHECK(same(*d, prr::ref::floyd_warshall(n, edges)));
          }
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
  std::cout << checks - failures << " of " << checks << " checks passed\n";
  return failures == 0 ? 0 : 1;
}
