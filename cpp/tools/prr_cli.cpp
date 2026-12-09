// prr [--algorithm=standard|bulldoze|double-pruned|bull-dp] [FILE]
//
// Reads a graph ("n m", then m lines "u v w" with 0-based vertices and signed weights)
// from FILE or stdin and prints either "negative cycle" or the distance matrix computed
// by the verified code, one row per source ("inf" for unreachable). The algorithm is
// PR&R (default) or one of its verified variations; the output is the same.
#include <cstdio>
#include <exception>
#include <fstream>
#include <iostream>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

#include "prr/prr.hpp"

namespace {

struct Input {
  prr::vertex_t n;
  std::vector<prr::Edge> edges;
};

Input read_graph(std::istream& in) {
  // Read as signed numbers, so that a negative count or vertex is an error rather than
  // a huge unsigned value.
  Input g{};
  std::int64_t n = 0, m = 0;
  if (!(in >> n >> m) || n < 0 || m < 0) throw std::runtime_error("bad header, expected \"n m\"");
  g.n = static_cast<prr::vertex_t>(n);
  g.edges.resize(static_cast<std::size_t>(m));
  for (prr::Edge& e : g.edges) {
    std::int64_t u = 0, v = 0;
    if (!(in >> u >> v >> e.weight) || u < 0 || v < 0)
      throw std::runtime_error("bad edge line, expected \"u v w\" with u, v >= 0");
    e.from = static_cast<prr::vertex_t>(u);
    e.to = static_cast<prr::vertex_t>(v);
  }
  return g;
}

void print(const prr::DistanceMatrix& d) {
  for (prr::vertex_t s = 0; s < d.size(); ++s) {
    for (prr::vertex_t t = 0; t < d.size(); ++t) {
      if (t > 0) std::cout << ' ';
      if (const auto p = d(s, t))
        std::cout << p->distance;
      else
        std::cout << "inf";
    }
    std::cout << '\n';
  }
}

}  // namespace

int main(int argc, char** argv) {
  const char* file = nullptr;
  prr::Algorithm algorithm = prr::Algorithm::standard;
  for (int i = 1; i < argc; ++i) {
    const std::string_view arg = argv[i];
    if (arg == "--algorithm=standard") {
      algorithm = prr::Algorithm::standard;
    } else if (arg == "--algorithm=bulldoze") {
      algorithm = prr::Algorithm::bulldoze;
    } else if (arg == "--algorithm=double-pruned") {
      algorithm = prr::Algorithm::double_pruned;
    } else if (arg == "--algorithm=bull-dp") {
      algorithm = prr::Algorithm::bulldoze_double_pruned;
    } else if (file == nullptr && !arg.starts_with("-")) {
      file = argv[i];
    } else {
      std::cerr << "usage: prr [--algorithm=standard|bulldoze|double-pruned|bull-dp] [FILE]\n";
      return 2;
    }
  }
  try {
    Input in;
    if (file != nullptr) {
      std::ifstream f(file);
      if (!f) throw std::runtime_error(std::string("cannot open ") + file);
      in = read_graph(f);
    } else {
      in = read_graph(std::cin);
    }
    const auto g = prr::CsrGraph::from_edges(in.n, in.edges);
    if (const auto d = prr::apsp(g, algorithm)) {
      print(*d);
    } else {
      std::cout << "negative cycle\n";
    }
  } catch (const std::exception& e) {
    std::cerr << "prr: " << e.what() << '\n';
    return 2;
  }
  return 0;
}
