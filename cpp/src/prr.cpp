#include "prr/prr.hpp"

#include <stdint.h>  // the generated header uses int64_t unqualified

#include <algorithm>
#include <cstdio>
#include <limits>
#include <new>

extern "C" {
// The entry points, generated together with prr.ll by the export_llvm command at the end
// of thys/impl/export/PRR_Export.thy.
#include "prr.h"

// Runtime support required by code generated with Isabelle/LLVM.
[[noreturn]] void isabelle_llvm_abort() {
  std::fputs("Isabelle-LLVM (abort): Dynamic check failed.\n", stderr);
  std::abort();
}
[[noreturn]] void isabelle_llvm_abort_msg(const char* msg) {
  std::fprintf(stderr, "Isabelle-LLVM (abort): %s\n", msg);
  std::abort();
}
char* isabelle_llvm_calloc(std::size_t n, std::size_t size) {
  auto* p = static_cast<char*>(std::calloc(n, size));
  if (p == nullptr) isabelle_llvm_abort_msg("Out of memory");
  return p;
}
void isabelle_llvm_free(char* p) { std::free(p); }
}

namespace prr {
namespace {

// The bounds are compared exactly in 128 bits. Every operand is a 64-bit value, and n is
// checked to be below 2^31 first, so no product exceeds 2^127.
__extension__ using i128 = __int128;
constexpr i128 kLimit = i128{1} << 62;

void check_size(const CsrGraph& g) {
  const std::size_t n = g.num_vertices(), m = g.num_edges();
  if (n >= std::size_t{1} << 31 || !(24 + 13 * i128(n) * n + 5 * i128(n) + 3 * i128(m) < kLimit))
    throw precondition_error("graph too large: 24 + 13n^2 + 5n + 3m must be below 2^62");
}

using InputBlock = std::unique_ptr<std::int64_t, decltype(&std::free)>;

// Isabelle's array assertion uses null for [] and a whole allocation of the
// logical length otherwise. A vector can have spare capacity after deduplication.
InputBlock copy_input(std::span<const std::int64_t> values) {
  InputBlock block(nullptr, &std::free);
  if (values.empty()) return block;
  block.reset(static_cast<std::int64_t*>(std::malloc(values.size_bytes())));
  if (!block) throw std::bad_alloc();
  std::copy(values.begin(), values.end(), block.get());
  return block;
}

}  // namespace

CsrGraph CsrGraph::from_edges(vertex_t n, std::span<const Edge> edges) {
  // The offsets are int64_t, as the verified code takes them.
  if (n >= std::size_t{1} << 62) throw precondition_error("too many vertices");
  for (const Edge& e : edges)
    if (e.from >= n || e.to >= n) throw precondition_error("edge endpoint out of range");

  // Counting sort by source; stable, so each row keeps the input order.
  std::vector<std::size_t> start(n + 1, 0);
  for (const Edge& e : edges) ++start[e.from + 1];
  for (std::size_t x = 0; x < n; ++x) start[x + 1] += start[x];
  std::vector<const Edge*> sorted(edges.size());
  {
    std::vector<std::size_t> next(start.begin(), start.end() - 1);
    for (const Edge& e : edges) sorted[next[e.from]++] = &e;
  }

  // Per row, keep one edge per target with the least weight.
  CsrGraph g;
  g.n_ = n;
  g.offsets_.assign(n + 1, 0);
  g.targets_.reserve(edges.size());
  g.weights_.reserve(edges.size());
  constexpr std::size_t kNone = std::numeric_limits<std::size_t>::max();
  std::vector<std::size_t> slot(n, kNone);  // slot[t]: index of edge (x,t) in the current row
  for (std::size_t x = 0; x < n; ++x) {
    const std::size_t row = g.targets_.size();
    for (std::size_t i = start[x]; i < start[x + 1]; ++i) {
      const Edge& e = *sorted[i];
      const std::size_t t = e.to;
      if (slot[t] != kNone && slot[t] >= row) {
        g.weights_[slot[t]] = std::min(g.weights_[slot[t]], e.weight);
      } else {
        slot[t] = g.targets_.size();
        g.targets_.push_back(static_cast<std::int64_t>(e.to));
        g.weights_.push_back(e.weight);
      }
    }
    g.offsets_[x + 1] = static_cast<std::int64_t>(g.targets_.size());
  }
  return g;
}

std::optional<DistancePair> DistanceMatrix::operator()(vertex_t s, vertex_t t) const noexcept {
  const std::size_t nn = n_ * n_, i = 1 + s * n_ + t;
  const std::int64_t e = data_.get()[nn + i];
  if (e == 0) return std::nullopt;
  return DistancePair{data_.get()[i], e - 1};
}

std::optional<DistanceMatrix> apsp(const CsrGraph& g, Algorithm algorithm) {
  check_size(g);
  std::uint64_t pos = 0, neg = 0;  // P and N of the precondition
  for (weight_t w : g.weights()) {
    if (w >= 0)
      pos = std::max(pos, static_cast<std::uint64_t>(w));
    else  // -w without overflow, also for the least int64_t
      neg = std::max(neg, static_cast<std::uint64_t>(-(w + 1)) + 1);
  }
  const std::size_t n = g.num_vertices();
  if (g.offsets().size() != n + 1 || g.weights().size() != g.num_edges())
    throw precondition_error("inconsistent CSR array lengths");
  if (!(i128(n + 1) * (i128(pos) + i128(n) * neg) < kLimit))
    throw precondition_error(
        "weights too large: (n+1) * (P + n*N) must be below 2^62, where P is the largest "
        "positive weight and N the magnitude of the most negative one");
  // check_size bounds n and m below 2^62, so they fit the int64_t parameters.
  const auto entry = algorithm == Algorithm::bulldoze        ? prr_bulldoze_apsp
                     : algorithm == Algorithm::double_pruned ? prr_double_pruned_apsp
                     : algorithm == Algorithm::bulldoze_double_pruned ? prr_bulldoze_double_pruned_apsp
                                                             : prr_apsp;
  const auto offsets = copy_input(g.offsets());
  const auto targets = copy_input(g.targets());
  const auto weights = copy_input(g.weights());
  std::int64_t* out = entry(static_cast<std::int64_t>(n), static_cast<std::int64_t>(g.num_edges()),
                            offsets.get(), targets.get(), weights.get());
  DistanceMatrix result(g.num_vertices(), out);
  if (out[0] == 1) return std::nullopt;  // negative cycle
  return result;
}

}  // namespace prr
