#include "reference/prr_bulldoze_double_pruned.hpp"

#include "reference/prr_bulldoze.hpp"

namespace prr::reference {
namespace {

Matrix non_negative(vertex_t n, std::span<const Edge> edges, OperationCounts* counts) {
  detail::PrrEngine engine(n, edges, detail::PrrEngine::Mode::kDoublePruned, counts);
  engine.settle_sources();
  detail::bulldoze_phases(engine);
  return engine.result();
}

}  // namespace

std::optional<Matrix> prr_bulldoze_double_pruned(vertex_t n, std::span<const Edge> edges,
                                                 OperationCounts* counts) {
  return detail::with_reweighting(n, edges, &non_negative, counts);
}

}  // namespace prr::reference
