#include "prr/prr.hpp"

#include <algorithm>
#include <cstdio>
#include <initializer_list>
#include <limits>
#include <string>

// The verified code (code/prr.ll). Its theorems state that the input arrays are
// left unchanged, so passing pointers into const vectors is safe.
extern "C" {
std::int64_t* prr_apsp(std::int64_t, std::int64_t, std::int64_t*, std::int64_t*, std::int64_t*);
std::int64_t* prr_johnson(std::int64_t, std::int64_t, std::int64_t*, std::int64_t*, std::int64_t*);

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

// Exact arithmetic for the bound checks: all inputs are below 2^63, and every
// product below is checked against 2^62 before the next multiplication.
__extension__ using u128 = unsigned __int128;
constexpr u128 kLimit = u128{1} << 62;

bool below_limit(std::initializer_list<u128> factors) {
  u128 acc = 1;
  for (u128 f : factors) {
    if (f == 0) return true;
    if (acc > (kLimit - 1) / f) return false;
    acc *= f;
  }
  return acc < kLimit;
}

void check_size(const CsrGraph& g) {
  const u128 n = static_cast<u128>(g.num_vertices()), m = static_cast<u128>(g.num_edges());
  // n < 2^31 first, so that 13 n^2 cannot overflow 128 bits.
  if (n >= (u128{1} << 31) || m >= kLimit || !(24 + 13 * n * n + 5 * n + 3 * m < kLimit))
    throw precondition_error("graph too large: 24 + 13n^2 + 5n + 3m must be below 2^62");
}

std::int64_t* mut(std::span<const std::int64_t> s) { return const_cast<std::int64_t*>(s.data()); }

}  // namespace

CsrGraph CsrGraph::from_edges(vertex_t n, std::span<const Edge> edges) {
  if (n < 0) throw precondition_error("negative number of vertices");
  for (const Edge& e : edges)
    if (e.from < 0 || e.from >= n || e.to < 0 || e.to >= n)
      throw precondition_error("edge endpoint out of range");

  const auto un = static_cast<std::size_t>(n);
  // Counting sort by source; stable, so each row keeps the input order.
  std::vector<std::size_t> start(un + 1, 0);
  for (const Edge& e : edges) ++start[static_cast<std::size_t>(e.from) + 1];
  for (std::size_t x = 0; x < un; ++x) start[x + 1] += start[x];
  std::vector<const Edge*> sorted(edges.size());
  {
    std::vector<std::size_t> next(start.begin(), start.end() - 1);
    for (const Edge& e : edges) sorted[next[static_cast<std::size_t>(e.from)]++] = &e;
  }

  // Per row, keep one edge per target with the least weight.
  CsrGraph g;
  g.n_ = n;
  g.offsets_.assign(un + 1, 0);
  g.targets_.reserve(edges.size());
  g.weights_.reserve(edges.size());
  constexpr std::size_t kNone = std::numeric_limits<std::size_t>::max();
  std::vector<std::size_t> slot(un, kNone);  // slot[t]: index of edge (x,t) in the current row
  for (std::size_t x = 0; x < un; ++x) {
    const std::size_t row = g.targets_.size();
    for (std::size_t i = start[x]; i < start[x + 1]; ++i) {
      const Edge& e = *sorted[i];
      const auto t = static_cast<std::size_t>(e.to);
      if (slot[t] != kNone && slot[t] >= row) {
        g.weights_[slot[t]] = std::min(g.weights_[slot[t]], e.weight);
      } else {
        slot[t] = g.targets_.size();
        g.targets_.push_back(e.to);
        g.weights_.push_back(e.weight);
      }
    }
    g.offsets_[x + 1] = static_cast<std::int64_t>(g.targets_.size());
  }
  return g;
}

DistanceMatrix::DistanceMatrix(vertex_t n, std::int64_t* data, std::size_t distance_base) noexcept
    : n_(n),
      data_(data),
      distance_base_(distance_base),
      edges_base_(distance_base + static_cast<std::size_t>(n) * static_cast<std::size_t>(n)) {}

std::optional<DistancePair> DistanceMatrix::operator()(vertex_t s, vertex_t t) const noexcept {
  const auto i = static_cast<std::size_t>(s * n_ + t);
  const std::int64_t e = data_.get()[edges_base_ + i];
  if (e == 0) return std::nullopt;
  return DistancePair{data_.get()[distance_base_ + i], e - 1};
}

DistanceMatrix apsp(const CsrGraph& g) {
  check_size(g);
  weight_t wmax = 0;
  for (weight_t w : g.weights()) {
    if (w < 0) throw precondition_error("negative weight: use prr::johnson");
    wmax = std::max(wmax, w);
  }
  if (!below_limit({static_cast<u128>(g.num_vertices()) + 1, static_cast<u128>(wmax)}))
    throw precondition_error("weights too large: (n+1) * max weight must be below 2^62");
  std::int64_t* mem = prr_apsp(g.num_vertices(), g.num_edges(), mut(g.offsets()), mut(g.targets()),
                               mut(g.weights()));
  // apsp_out: the distance of (s,t) at 22 + s*n + t, edges + 1 at 22 + n*n + s*n + t.
  return DistanceMatrix(g.num_vertices(), mem, 22);
}

std::optional<DistanceMatrix> johnson(const CsrGraph& g) {
  check_size(g);
  u128 wabs = 0;
  for (weight_t w : g.weights())
    // |w| without overflow, also for the least int64_t.
    wabs = std::max(wabs, w < 0 ? static_cast<u128>(-(w + 1)) + 1 : static_cast<u128>(w));
  const u128 n = static_cast<u128>(g.num_vertices()), m = static_cast<u128>(g.num_edges());
  if (!below_limit({n + 1, n * m + n + 1, wabs}))
    throw precondition_error("weights too large: (n+1) * (n*m + n + 1) * max|weight| must be below 2^62");
  std::int64_t* out = prr_johnson(g.num_vertices(), g.num_edges(), mut(g.offsets()), mut(g.targets()),
                                  mut(g.weights()));
  // jout: out[0] = 1 for a negative cycle; the distance of (s,t) at 1 + s*n + t,
  // edges + 1 at 1 + n*n + s*n + t.
  DistanceMatrix result(g.num_vertices(), out, 1);
  if (out[0] == 1) return std::nullopt;
  return result;
}

}  // namespace prr
