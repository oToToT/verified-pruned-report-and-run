// The Double-Pruned variation of PR&R (Section 6.3 of arXiv:2612.10885): Settle relaxes no
// edges; Report relaxes only the edges it reports, through Try (Algorithm 5), with a
// per-edge cache, and the stack keys include the predecessor. The rounds are those of
// PR&R. Signed weights are handled by Johnson's reweighting, as in pruned_report_and_run.
// Unverified.
#pragma once

#include <optional>
#include <span>

#include "reference/matrix.hpp"
#include "reference/prr_engine.hpp"

namespace prr::reference {

// Signed weights; same bounds as pruned_report_and_run. nullopt iff there is a negative
// cycle.
std::optional<Matrix> prr_double_pruned(vertex_t n, std::span<const Edge> edges,
                                        OperationCounts* counts = nullptr);

}  // namespace prr::reference
