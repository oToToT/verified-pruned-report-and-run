// Benchmark of the verified code against the unverified references.
//
//   prr_bench [--reps R] [N:M ...]
//
// For each size, a random graph with N vertices and M edges is generated, and the
// median wall-clock time over R runs is printed for
//   non-negative weights:  CSR construction, verified prr::apsp,
//                          reference PR&R, reference Dijkstra (binary heap)
//   signed weights:        verified prr::apsp, reference Johnson
//                          (Bellman-Ford + reference PR&R)
// All results are compared with each other. The verified apsp uses about 13 n^2 words
// of memory, so n = 4000 already needs 1.7 GB.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <string>
#include <string_view>
#include <vector>

#include "prr/prr.hpp"
#include "random_graphs.hpp"
#include "reference/dijkstra.hpp"
#include "reference/johnson.hpp"
#include "reference/matrix.hpp"
#include "reference/pruned_report_and_run.hpp"

namespace {

using Clock = std::chrono::steady_clock;

// Median time of `reps` runs of f, in milliseconds.
double time_ms(int reps, const std::function<void()>& f) {
  std::vector<double> ts;
  for (int i = 0; i < reps; ++i) {
    const auto start = Clock::now();
    f();
    ts.push_back(std::chrono::duration<double, std::milli>(Clock::now() - start).count());
  }
  std::sort(ts.begin(), ts.end());
  return ts[ts.size() / 2];
}

[[noreturn]] void usage() {
  std::cerr << "usage: prr_bench [--reps R] [N:M ...]\n";
  std::exit(2);
}

}  // namespace

int main(int argc, char** argv) {
  int reps = 3;
  std::vector<std::pair<prr::vertex_t, std::int64_t>> sizes;
  for (int i = 1; i < argc; ++i) {
    const std::string_view arg = argv[i];
    if (arg == "--reps") {
      if (++i == argc) usage();
      reps = std::atoi(argv[i]);
      if (reps < 1) usage();
    } else if (const auto colon = arg.find(':'); colon != std::string_view::npos) {
      sizes.emplace_back(std::stoll(std::string(arg.substr(0, colon))),
                         std::stoll(std::string(arg.substr(colon + 1))));
      if (sizes.back().first < 1 || sizes.back().second < 0) usage();
    } else {
      usage();
    }
  }
  if (sizes.empty())
    sizes = {{250, 2500}, {500, 5000}, {500, 50000}, {1000, 10000}, {1000, 100000}};

  std::printf("median of %d runs, milliseconds\n\n", reps);
  std::printf("%6s %8s | %8s %10s %10s %10s | %10s %10s\n", "", "", "", "w >= 0", "", "", "signed w",
              "");
  std::printf("%6s %8s | %8s %10s %10s %10s | %10s %10s\n", "n", "m", "csr", "apsp", "ref PR&R",
              "Dijkstra", "apsp", "ref John.");
  bool ok = true;
  for (const auto& [n, m] : sizes) {
    const auto seed = static_cast<std::uint64_t>(n * 7919 + m);
    const auto edges = prr::testing::random_edges(n, m, 0, 1000, seed);
    const auto signed_edges = prr::testing::random_potential_edges(n, m, 1000, 1000, seed);

    const double t_csr = time_ms(reps, [&] { (void)prr::CsrGraph::from_edges(n, edges); });
    const auto g = prr::CsrGraph::from_edges(n, edges);
    const auto gs = prr::CsrGraph::from_edges(n, signed_edges);

    const double t_apsp = time_ms(reps, [&] { (void)prr::apsp(g); });
    const double t_ref =
        time_ms(reps, [&] { (void)prr::reference::pruned_report_and_run(n, edges); });
    const double t_dij = time_ms(reps, [&] { (void)prr::reference::dijkstra_apsp(n, edges); });
    const double t_signed = time_ms(reps, [&] { (void)prr::apsp(gs); });
    const double t_rjohn = time_ms(reps, [&] { (void)prr::reference::johnson(n, signed_edges); });

    const auto dij = prr::reference::dijkstra_apsp(n, edges);
    const auto d = prr::apsp(g);
    const auto j = prr::apsp(gs);
    const auto rj = prr::reference::johnson(n, signed_edges);
    const bool agree = d && prr::reference::agrees(*d, dij) &&
                       prr::reference::pruned_report_and_run(n, edges) == dij && j && rj &&
                       prr::reference::agrees(*j, *rj);
    ok = ok && agree;
    std::printf("%6lld %8lld | %8.2f %10.2f %10.2f %10.2f | %10.2f %10.2f%s\n",
                static_cast<long long>(n), static_cast<long long>(m), t_csr, t_apsp, t_ref, t_dij,
                t_signed, t_rjohn, agree ? "" : "  MISMATCH");
    std::fflush(stdout);
  }
  return ok ? 0 : 1;
}
