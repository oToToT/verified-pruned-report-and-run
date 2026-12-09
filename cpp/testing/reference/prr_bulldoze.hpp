// The Bulldoze variation of PR&R (Section 6.2 of arXiv:2612.10885): each source settles
// vertices for as long as the next one can be read off the settled lists L of its
// out-neighbours (Bulldoze Phase), and Report runs only for the sources that are furthest
// behind (Report-and-Run Phase). Signed weights are handled by Johnson's reweighting, as
// in pruned_report_and_run. Unverified.
#pragma once

#include <optional>
#include <span>

#include "reference/matrix.hpp"
#include "reference/prr_engine.hpp"

namespace prr::reference {

// Signed weights; same bounds as pruned_report_and_run. nullopt iff there is a negative
// cycle.
std::optional<Matrix> prr_bulldoze(vertex_t n, std::span<const Edge> edges,
                                   OperationCounts* counts = nullptr);

namespace detail {
// Alternates the two phases until every source is finished, on an engine whose sources
// are settled.
template <Mode kMode>
void bulldoze_phases(PrrEngine<kMode>& engine);
}  // namespace detail

}  // namespace prr::reference
