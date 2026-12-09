// The Bulldoze and Double-Pruned variations combined ("Bull+DP", end of Section 6.3 of
// arXiv:2612.10885): the phases of prr_bulldoze, with the deferred relaxations of
// prr_double_pruned, also for the candidates of the Bulldoze Phase. Signed weights are
// handled by Johnson's reweighting, as in pruned_report_and_run. Unverified.
#pragma once

#include <optional>
#include <span>

#include "reference/matrix.hpp"
#include "reference/prr_engine.hpp"

namespace prr::reference {

// Signed weights; same bounds as pruned_report_and_run. nullopt iff there is a negative
// cycle.
std::optional<Matrix> prr_bulldoze_double_pruned(vertex_t n, std::span<const Edge> edges,
                                                 OperationCounts* counts = nullptr);

}  // namespace prr::reference
