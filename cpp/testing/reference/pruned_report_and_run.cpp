#include "reference/pruned_report_and_run.hpp"

namespace prr::reference {

namespace detail {

// for r = 1, ..., n - 1: Report(), then Run: every source settles the top of its stack.
template <Mode kMode>
void report_and_run_rounds(PrrEngine<kMode>& engine) {
  for (std::int64_t round = 1; round < engine.size(); ++round) {
    engine.report();
    for (std::int64_t s = 0; s < engine.size(); ++s) engine.settle_top(s);
  }
}

template void report_and_run_rounds(PrrEngine<Mode::kEager>&);
template void report_and_run_rounds(PrrEngine<Mode::kDoublePruned>&);

}  // namespace detail

namespace {

Matrix non_negative(vertex_t n, std::span<const Edge> edges, OperationCounts* counts) {
  detail::PrrEngine<detail::Mode::kEager> engine(n, edges, counts);
  engine.settle_sources();
  detail::report_and_run_rounds(engine);
  return engine.result();
}

}  // namespace

std::optional<Matrix> pruned_report_and_run(vertex_t n, std::span<const Edge> edges,
                                            OperationCounts* counts) {
  return detail::with_reweighting(n, edges, &non_negative, counts);
}

}  // namespace prr::reference
