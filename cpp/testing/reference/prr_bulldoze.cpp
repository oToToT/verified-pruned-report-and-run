#include "reference/prr_bulldoze.hpp"

#include <cstddef>
#include <limits>
#include <vector>

namespace prr::reference {

namespace detail {

template <Mode kMode>
void bulldoze_phases(PrrEngine<kMode>& engine) {
  const auto n = static_cast<std::size_t>(engine.size());
  std::vector<char> finished(n, 0), in_a(n, 0);
  while (true) {
    // Bulldoze Phase: each unfinished source in turn settles while it can.
    for (std::size_t s = 0; s < n; ++s) {
      if (finished[s]) continue;
      Step step;
      do step = engine.bulldoze_step(static_cast<std::int64_t>(s), finished);
      while (step == Step::kSettled);
      if (step == Step::kFinished) finished[s] = 1;
    }

    // Report-and-Run Phase for A, the unfinished sources with the fewest settled vertices.
    std::size_t r = std::numeric_limits<std::size_t>::max();
    for (std::size_t s = 0; s < n; ++s)
      if (!finished[s] && engine.settled_count(static_cast<std::int64_t>(s)) < r)
        r = engine.settled_count(static_cast<std::int64_t>(s));
    if (r == std::numeric_limits<std::size_t>::max()) return;  // all finished
    for (std::size_t s = 0; s < n; ++s)
      in_a[s] = !finished[s] && engine.settled_count(static_cast<std::int64_t>(s)) == r;
    engine.report(&in_a);
    for (std::size_t s = 0; s < n; ++s)
      if (in_a[s] && !engine.settle_top(static_cast<std::int64_t>(s))) finished[s] = 1;
  }
}

template void bulldoze_phases(PrrEngine<Mode::kEager>&);
template void bulldoze_phases(PrrEngine<Mode::kDoublePruned>&);

}  // namespace detail

namespace {

Matrix non_negative(vertex_t n, std::span<const Edge> edges, OperationCounts* counts) {
  detail::PrrEngine<detail::Mode::kEager> engine(n, edges, counts);
  engine.settle_sources();
  detail::bulldoze_phases(engine);
  return engine.result();
}

}  // namespace

std::optional<Matrix> prr_bulldoze(vertex_t n, std::span<const Edge> edges, OperationCounts* counts) {
  return detail::with_reweighting(n, edges, &non_negative, counts);
}

}  // namespace prr::reference
