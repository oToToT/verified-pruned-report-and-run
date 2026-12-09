// Pruned Report-and-Run (Algorithms 3 and 4 of arXiv:2612.10885), the algorithm the
// verified code implements, written straight from the paper. Signed weights are handled
// as in the verified code: a Bellman-Ford potential and Johnson's reweighting first.
// Unverified.
#pragma once

#include <optional>
#include <span>

#include "reference/matrix.hpp"
#include "reference/prr_engine.hpp"

namespace prr::reference {

// Signed weights: O(nm) for the potential, then O(n(n+m)) time and O(n^2 + m) space.
// nullopt iff there is a negative cycle. If `counts` is given, the comparisons and
// additions of PR&R are added to it.
std::optional<Matrix> pruned_report_and_run(vertex_t n, std::span<const Edge> edges,
                                            OperationCounts* counts = nullptr);

namespace detail {
// The n - 1 rounds of Report and Run, on an engine whose sources are settled.
template <Mode kMode>
void report_and_run_rounds(PrrEngine<kMode>& engine);
}  // namespace detail

}  // namespace prr::reference
