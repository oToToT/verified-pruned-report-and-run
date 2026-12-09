// prr [--johnson] [FILE]
//
// Reads a graph ("n m", then m lines "u v w" with 0-based vertices) from FILE or stdin
// and prints the distance matrix computed by the verified code, one row per source
// ("inf" for unreachable). With --johnson the weights may be negative; then the output
// is either "negative cycle" or the distance matrix.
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
  Input g{};
  std::int64_t m = 0;
  if (!(in >> g.n >> m) || g.n < 0 || m < 0)
    throw std::runtime_error("bad header, expected \"n m\"");
  g.edges.resize(static_cast<std::size_t>(m));
  for (prr::Edge& e : g.edges)
    if (!(in >> e.from >> e.to >> e.weight))
      throw std::runtime_error("bad edge line, expected \"u v w\"");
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
  bool johnson = false;
  const char* file = nullptr;
  for (int i = 1; i < argc; ++i) {
    const std::string_view arg = argv[i];
    if (arg == "--johnson")
      johnson = true;
    else if (file == nullptr && !arg.starts_with("--"))
      file = argv[i];
    else {
      std::cerr << "usage: prr [--johnson] [FILE]\n";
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
    if (!johnson) {
      print(prr::apsp(g));
    } else if (const auto d = prr::johnson(g)) {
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
