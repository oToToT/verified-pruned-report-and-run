# Verified Pruned Report-and-Run

This repository contains an end-to-end verified LLVM implementation of all-pairs shortest paths based on
**Pruned Report-and-Run** (PR&R), the algorithm of Kawarabayashi, Kohara and Masuda
([arXiv:2612.10885](https://arxiv.org/abs/2612.10885)). There is one exported function, `prr_apsp`. It takes
a directed graph with **signed** 64-bit weights and returns either "negative cycle" or the matrix of
distance pairs, in `O(n(n+m))` time.

* Negative weights are handled by Johnson's reweighting (Section 4.2 of the paper). Bellman–Ford computes a
  potential, PR&R runs on the reweighted graph, and the distances are shifted back.
* Bellman–Ford stops after the first pass that changes nothing. With non-negative weights that is the first
  pass, so such graphs pay only `O(m)` on top of PR&R and keep PR&R's weight bound.
* PR&R itself is verified for an arbitrary ordered weight type (naturals, integers, rationals, reals, …).
  The generated LLVM code is the 64-bit integer instance of it.

The proof is checked in Isabelle2026 with
[Isabelle/LLVM with Time](https://github.com/oToToT/isabelle_llvm_time). The final theorem is a Hoare triple
about the generated LLVM code. It covers both the result and an explicit bound on the running time
(`thys/impl/apsp/PRR_APSP.thy`):

```isabelle
theorem (in apsp_csr) apsp_impl_correct:
  "llvm_htriple
     ($each_operation (3100 * ((n + 1) * (n + mm + 1)))
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn mm mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt int64_array_assn wt wti)
     (apsp_impl ni mi offi dsti wti)
     (λr. (EXS out. ↑(apsp_result out) ** int64_array_assn out r)
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn mm mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt int64_array_assn wt wti)"

lemma (in apsp_csr) apsp_result_iff:
  "apsp_result out ⟷ length out = 1 + 2 * (n * n) ∧
     (out ! 0 = 1 ⟷ (∃v d. weighted_graph.has_walk (set ees) ww v v d ∧ fst d < 0)) ∧
     ((∄v d. weighted_graph.has_walk (set ees) ww v v d ∧ fst d < 0) ⟶
       (∀s<n. ∀t<n. apsp_entry n out s t = weighted_graph.delta n (set ees) ww s t))"
```

`apsp_impl` is exported as `int64_t *prr_apsp(n, m, off, dst, wt)`. Reading the theorem:

* **Input.** The graph is given in CSR form: `off` has length `n+1`, and the out-edges of `x` are
  `dst[off[x] ..< off[x+1]]` with signed weights `wt[...]`. There are `mm = length dst` edges.
  * The locale `apsp_csr` states the input conditions: `off` is monotone, targets are `< n`, and there are no
    repeated (source, target) pairs. Self-loops are allowed.
  * Two size bounds: the memory size of PR&R, `24 + 13n² + 5n + 3m`, is below `2^62`, and
    `(n+1)·(P + n·N) < 2^62`. Here `P` is the largest positive weight and `N` the magnitude of the most
    negative one (each 0 if there is none). With non-negative weights this is `(n+1)·P < 2^62`, the bound of
    PR&R itself.
* **Result.** `out` is an array of `1 + 2n²` signed words.
  * `out[0]` is 1 exactly when the graph has a closed walk of negative length.
  * Otherwise `apsp_entry` reads `δ s t` for every pair. This is the lexicographically smallest pair
    (distance, number of edges) over all walks from `s` to `t`, or `None` if `t` is unreachable
    (`thys/generic/PRR_Graph.thy`). Without a negative cycle, walks of at most `n` edges suffice, so these
    are shortest paths.
  * The encoding: `out[1 + s·n + t]` is the distance and `out[1 + n² + s·n + t]` is the number of edges plus
    one, with `0` meaning unreachable.
* **Time.** `$each_operation k` is `k` units of each elementary LLVM operation (load, store, add, compare,
  branch, call, …, malloc per word). So the program executes at most `3100·(n+1)·(n+m+1)` operations of
  each kind. This is the `O(n(n+m))` bound of the paper, with an explicit constant, and it includes
  Bellman–Ford in the worst case.
* The input arrays are left unchanged (`hn_ctxt ...` appears in both pre- and postcondition).

There is no `sorry` and no `quick_and_dirty` anywhere.

## Running it

Requirements:

* Isabelle2026, with the AFP (2026) registered as a component.
* A checkout of [isabelle_llvm_time](https://github.com/oToToT/isabelle_llvm_time).
* `clang` for the generated LLVM code, and a C++20 compiler (`clang++` by default, `make CXX=g++` also
  works).

```sh
make LLVM_TIME=/path/to/isabelle_llvm_time   # check the proofs, generate the code, test, run the examples
make proof                                     # check the proofs; writes build/generated/prr.ll and prr.h
make generic                                   # only the weight-generic theories (needs only Isabelle/HOL)
make build                                     # compile the generated code, binding, CLI, tests and benchmark
make run                                       # the CLI on the examples
make test                                      # the standalone tests
make bench                                     # the benchmark (BENCH_ARGS="--reps 5 2000:20000" for other sizes)
make bench-variants                            # PR&R against its Section 6 variations: time and operation counts
make clean                                     # remove the compiled C++ (keeps the generated code)
```

The LLVM code is not stored in the repository: it is generated from the proof. `make proof` checks the
sessions up to `PRR_APSP`, whose last command, `export_llvm`, writes `build/generated/prr.ll` and the
C header `prr.h`. The code is therefore always the one the checked theorems are about. The first run
also builds the needed part of Isabelle/LLVM with Time (session `PRR_LLVM_Base`): about 8 minutes on 4
cores, plus the AFP sessions it depends on if they are not built yet. Later runs check only the sessions
whose theories changed, and rerun the last one (about a minute) to write the code. `LLVM_TIME` is needed once, to link the checkout as
`thys/llvm_base/thys`. If `isabelle` is not on your `PATH`, pass `ISABELLE=/path/to/bin/isabelle`.

### The C++20 binding

`cpp/include/prr/prr.hpp` and `cpp/src/prr.cpp` wrap the verified function:

```cpp
#include "prr/prr.hpp"

std::vector<prr::Edge> edges{{0, 1, 4}, {0, 2, 2}, {2, 1, -3}};   // {from, to, weight}
auto g = prr::CsrGraph::from_edges(3, edges);                       // O(n + m)

std::optional<prr::DistanceMatrix> d = prr::apsp(g);                // nullopt = negative cycle
if (d) if (std::optional<prr::DistancePair> p = (*d)(0, 1)) std::cout << p->distance << ' ' << p->edges;
```

`(*d)(s, t)` is the least (distance, number of edges) pair, or `nullopt` if `t` is unreachable from `s`.
The binding is not verified, and it is kept small:

* `CsrGraph::from_edges` sorts the edges by source with a counting sort and keeps the lightest of parallel
  edges, which does not change any distance pair. The theorem needs distinct (source, target) pairs.
  Self-loops are kept: the theorem allows them, and a negative one is a negative cycle.
* `apsp` checks the size and weight bounds of the theorem exactly, with 128-bit arithmetic. If one fails,
  it throws `prr::precondition_error` instead of calling the verified code.
* `DistanceMatrix` owns the array returned by the verified code and decodes it (`apsp_entry`). The input
  arrays are passed without copies: the theorem states that they are not changed.
* The runtime functions that the generated code calls (`isabelle_llvm_calloc`, …) are defined in
  `cpp/src/prr.cpp`.

The CLI `build/prr [FILE]` reads a graph from `FILE` or stdin. The format is `n m` followed by `m` lines
`u v w`, with 0-based vertices and signed weights. It prints `negative cycle` or the distance matrix, with
`inf` for unreachable.

### Tests and benchmark

`cpp/testing/reference/` holds unverified C++20 reference implementations of all-pairs shortest paths, one
algorithm per file (`.hpp` and `.cpp`), all returning a `Matrix` of distance pairs (`matrix.hpp`):

| File | Algorithm | Weights | Time |
|---|---|---|---|
| `pruned_report_and_run` | The same steps as the verified code, written directly from the paper: a Bellman–Ford potential and Johnson's reweighting, then PR&R (Algorithms 3 and 4) | signed; `nullopt` for a negative cycle | `O(n(n+m))` after `O(nm)` for the potential |
| `dijkstra` | `n` runs of Dijkstra with a binary heap | non-negative | `O(nm log m)` |
| `floyd_warshall` | Floyd–Warshall | signed, no negative cycle | `O(n³)` |

All three work on (distance, number of edges) pairs, as the verified code does. Two helpers support them:
`bellman_ford` computes the potential (the tests also use it to decide whether a graph has a negative
cycle), and `adjacency` groups the edges by source for PR&R and Dijkstra. The variations of PR&R from
Section 6 of the paper are references too; see [Variations of PR&R](#variations-of-prr-section-6).

`cpp/tests/prr_test.cpp` is a standalone test program with no framework. It covers:

* Hand-written cases: the empty graph, self-loops, parallel edges, ties broken by the number of edges,
  unreachable vertices, zero cycles, and negative cycles, including ones not reachable from vertex 0.
* Every precondition check of the binding, including weights exactly at the bound, with positive, negative
  and mixed weights.
* A dense graph of heavy negative weights, on which Bellman–Ford would leave the 64-bit range without
  stopping at the floor (see [Signed weights](#signed-weights)).
* 912 random graphs, on each of which every variation of PR&R must agree with the verified code as well.
  432 of them are these: These include non-negative weights with many ties, signed weights shifted by a
  random potential, and arbitrary small signed weights where negative cycles are common. On each graph the
  verified code must agree with every reference that accepts its weights, and must report a negative cycle
  exactly when there is one. The other 480 are small dense graphs with weights in `0..2`, where many
  distance pairs tie, to exercise the tie-breaking of the variations.

The test also passes under ASan/UBSan and valgrind.

`cpp/bench/prr_bench.cpp` times every implementation on two random graphs per size: one with non-negative
weights in `0..1000`, and one with signed weights (non-negative weights shifted by a random potential, so
there is no negative cycle). Dijkstra appears only for non-negative weights. The verified time includes
converting the edge list to the CSR arrays and checking the bounds. Median wall-clock time of 5 runs, in
milliseconds, on one core of the build container:

|    n |      m | verified, w ≥ 0 (ms) | reference PR&R, w ≥ 0 (ms) | Dijkstra, w ≥ 0 (ms) | Floyd–Warshall, w ≥ 0 (ms) | verified, signed (ms) | reference PR&R, signed (ms) | Floyd–Warshall, signed (ms) |
|-----:|-------:|---------------------:|---------------------------:|---------------------:|---------------------------:|----------------------:|----------------------------:|----------------------------:|
|  250 |   2500 |                   17 |                         16 |                   11 |                         53 |                    16 |                          16 |                          52 |
|  500 |   5000 |                  102 |                         87 |                   46 |                        414 |                   143 |                         123 |                         472 |
|  500 |  50000 |                  464 |                        506 |                  145 |                        564 |                   650 |                         599 |                         563 |
| 1000 |  10000 |                  947 |                        844 |                  214 |                       3682 |                   652 |                         539 |                        3512 |
| 1000 | 100000 |                 3068 |                       2939 |                  669 |                       4502 |                  3345 |                        3010 |                        4540 |

The verified code is within about 20% of the reference PR&R, and the timings vary by about as much between
runs (for example, the signed graph at `n = 1000, m = 10000` ran faster than the non-negative one). Signed
weights cost about the same as non-negative ones: Bellman–Ford is `O(nm)` in the worst case, but it stops at
the first pass that changes nothing (on non-negative weights, the first pass), and it is a small part of the
time here. Floyd–Warshall is 3–5× slower than either PR&R on the sparser graphs (`m = 10n`). On the denser
ones (`m = 100n`) the gap shrinks to at most 1.5×, and on the signed graph with `n = 500, m = 50000`
Floyd–Warshall is slightly faster.

Dijkstra is still 1.5–4.6× faster on these graphs. PR&R is optimal in the *path-comparison* model: it uses
`O(n(n+m))` additions and comparisons, against `O(nm + n² log n)` for Dijkstra. On random graphs, however,
Dijkstra's heap holds few entries and stays in cache. PR&R works on several `n × n` matrices: the verified
layout uses `13n²` words, which is 104 MB at `n = 1000`, and its accesses jump between rows. The guarantee
here is the operation count, not the wall-clock time on a particular machine.

## Variations of PR&R (Section 6)

Section 6 of the paper describes variations that keep the `O(n(n+m))` bound but improve the constant. All
three full-APSP ones are implemented as unverified references next to `pruned_report_and_run`, sharing its
state and primitives (`cpp/testing/reference/prr_engine.hpp`), with one file per algorithm:

| File | Variation | What changes |
|---|---|---|
| `prr_bulldoze` | Bulldoze (6.2) | Each source settles vertices for as long as the next one can be read off the settled lists `L` of its out-neighbours, without Report. Report then runs only for the sources with the fewest settled vertices. |
| `prr_double_pruned` | Double-Pruned (6.3) | Settle relaxes no edges. Report relaxes only the edges it reports (`Try`, with a per-edge cache), and the stack keys include the predecessor. |
| `prr_bulldoze_double_pruned` | Bull+DP (end of 6.3) | Both: the phases of Bulldoze, with the deferred relaxations of Double-Pruned. |

Like the reference PR&R, each takes signed weights through Bellman–Ford and Johnson's reweighting.
`make bench-variants` times them on the graphs of the paper's Section 7: random simple digraphs
`G(n, ρn)` with weights uniform in `1..10^9`. It also counts their operations as that section does:
comparisons of two finite distances, and additions of a distance and an edge weight. A lexicographic key
comparison costs one distance comparison if the first distance is smaller, and two otherwise. Median time
of 4 graphs, at `n = 2048`, on one core of the build container:

|   ρ | verified PR&R (ms) | PR&R (ms) | Bulldoze (ms) | Double-Pruned (ms) | Bull+DP (ms) |
|----:|-------------------:|----------:|--------------:|-------------------:|-------------:|
| 1.5 |                824 |       884 |           491 |               1021 |          505 |
|   2 |               1554 |      1559 |           779 |               1860 |          808 |
|   4 |               3127 |      3645 |          1555 |               4693 |         1427 |
|   8 |               4716 |      4457 |          1725 |               5528 |         1933 |

Mean operations per `n²` on the same graphs. The paper's Tables 1 and 2 (`n = 2048`, averaged over 16
graphs) are in parentheses:

|   ρ | PR&R comparisons | Bulldoze comparisons | Double-Pruned comparisons | Bull+DP comparisons | PR&R and Bulldoze additions | Double-Pruned additions | Bull+DP additions |
|----:|-----------------:|---------------------:|--------------------------:|--------------------:|----------------------------:|------------------------:|------------------:|
| 1.5 |   0.925 (0.891) |        0.334 (0.327) |             1.317 (1.273) |       0.302 (0.301) |               0.378 (0.365) |           0.571 (0.552) |     0.358 (0.348) |
|   2 |   2.423 (2.439) |        1.293 (1.281) |             2.906 (2.935) |       1.092 (1.082) |               0.754 (0.758) |           0.978 (0.987) |     0.634 (0.637) |
|   4 |   9.238 (9.223) |        6.630 (6.697) |             8.632 (8.611) |       4.971 (5.037) |               1.968 (1.968) |           1.536 (1.532) |     0.984 (0.984) |
|   8 | 21.207 (21.197) |      17.995 (17.702) |           17.239 (17.233) |     12.912 (12.621) |               3.992 (3.989) |           1.653 (1.654) |     1.056 (1.056) |

The counts agree with the paper's to within a few percent, so the implementations follow the paper.
What the times show:

* **Bulldoze is the one that pays off: 1.8–2.6× faster than PR&R.** It does the same additions and
  somewhat fewer comparisons, so the gain presumably comes from elsewhere. Settlements in the Bulldoze Phase
  skip Report, which saves the per-round scans over all sources and their out-edges (Initial Report, the
  Run loop).
* **Double-Pruned is 15–30% slower than PR&R**, even where it does fewer operations (`ρ ≥ 4`). The
  relaxations it saves are cheap sequential scans of an out-edge list. In exchange, every report pays for
  `Try`: a lookup of `P[u, t]` and of the edge behind it, the cache check, and a wider stack key.
* **Bull+DP does the fewest operations, but it is not faster than Bulldoze.** It is faster only at
  `ρ = 4`, so the operation count, which the paper optimises, is not what decides the wall-clock time here.

The verified code implements plain PR&R, and its time is that of the reference PR&R. A verified Bulldoze
would be the variation worth proving next. It changes only the order in which vertices are settled, so the
paper's once-only argument for the running time still applies, but the invariants of the state machine in `PRR_Abstract.thy` would need
a new case for settling without Report.

## Repository layout

```
thys/                     Isabelle theories (sessions in thys/ROOT, thys/generic/ROOT, thys/llvm_base/ROOT)
  generic/                PRR_Generic: the weight-generic algorithm, invariants, potential, Johnson
  impl/memory/            PRR_Memory: the memory layout of the implementation
  impl/base/              PRR_Impl_Base: costs, memory access, reading and writing the state
  impl/core/              PRR_Core: the phases of the algorithm as NREST programs, refined to LLVM
  impl/main/              PRR: the complete PR&R program for non-negative weights, prr_impl_correct
  impl/apsp/              PRR_APSP: Bellman–Ford and reweighting around it, apsp_impl_correct, export_llvm
  llvm_base/              PRR_LLVM_Base: the needed part of Isabelle/LLVM with Time (linked as thys/)
cpp/
  include/prr/prr.hpp     the C++20 binding (public header)
  src/prr.cpp             its implementation, and the runtime functions the generated code calls
  tools/prr_cli.cpp       the command-line tool build/prr
  testing/reference/      unverified reference implementations, one algorithm per file, including the
                          Section 6 variations of PR&R and their shared engine (prr_engine)
  testing/                random graphs, for the tests and the benchmark
  tests/prr_test.cpp      the standalone tests
  bench/prr_bench.cpp     the benchmark
docs/proof-design.md      how the proof is organised, and where it departs from the paper
examples/                 example graphs for make run
build/                    generated: build/generated/prr.ll and prr.h, objects, binaries
```

## Structure of the proof

| File | Contents |
|---|---|
| `thys/generic/PRR_Graph.thy` | The class `weight`; distance pairs `δ`, the selected shortest-path tree (`tree_parent`, `tree_first_hop`), suffix and pruning lemmas |
| `thys/generic/PRR_Abstract.thy` | PR&R as a state machine on an abstract state, its invariants (correctness), the potential `Φ` (running time), `final_correct` |
| `thys/generic/PRR_Algorithm.thy` | The whole algorithm as one function counting its weight operations; `prr_correct`, `prr_weight_ops` for every weight type |
| `thys/generic/PRR_Johnson.thy` | Johnson's reweighting for every ordered group: negative cycles, potentials, Bellman–Ford, `johnson_None`, `johnson_Some` |
| `thys/impl/memory/PRR_Memory.thy` | The memory layout: one array of 64-bit words, the abstraction `alpha` and the well-formedness `well_formed_memory` |
| `thys/impl/base/PRR_Impl_Base.thy` | Cost bundle `each_operation`, memory access, linked lists (stack `H`, lists `C`), reading and writing the abstract fields |
| `thys/impl/base/PRR_Impl_Steps.thy` | The elementary steps (`relax`, `offer`, …) as NREST programs and their LLVM refinement |
| `thys/impl/core/PRR_Impl.thy` | Specifications of the elementary steps |
| `thys/impl/core/PRR_Setup.thy` | Allocating and initialising the memory from the CSR input |
| `thys/impl/core/PRR_Loops.thy` | Settle and Relax loops, potential bookkeeping |
| `thys/impl/core/PRR_Rounds.thy` | Initial Report, Additional Report, Run, the round loop, initialisation |
| `thys/impl/main/PRR_Main.thy` | The complete PR&R program on non-negative weights and its Hoare triple `prr_impl_correct` |
| `thys/impl/apsp/PRR_APSP.thy` | Signed 64-bit Bellman–Ford with early exits, check, reweighting, call of PR&R, output; the final triple `apsp_impl_correct` and the LLVM export |

Each phase of the algorithm is specified with the cost `K + ψ(before) − ψ(after)`, where `ψ` is a weighted
sum of the potential functions in `thys/generic/PRR_Abstract.thy`. The costs telescope over the run, so the
total is bounded by the initial potential plus `O(n + m)` per round. `ψ` is at most `700·n² + 1150·n·m`
initially. [`docs/proof-design.md`](docs/proof-design.md) explains the invariants, the potential that
replaces the paper's Lemma 9, the memory layout, and the early exits of Bellman–Ford.

### Names in the theories

The theories use descriptive names; the paper's one-letter names appear only in comments. The abstract
state (`record prr_state`) has these fields:

| Paper | Isabelle | Meaning |
|---|---|---|
| `D[s,t]` | `distance st s t` | tentative distance pair (`None` = ∞) |
| `P[s,t]` | `parent st s t` | predecessor of `t` on the tentative path from `s` |
| `S[s,t]` | `first_hop st s t` | first vertex after `s` on that path |
| settled | `settled st s t` | `t` is settled from `s` |
| `L[s]` | `settled_order st s` | the vertices settled from `s`, in order |
| `H[s]`, its keys | `stack st s`, `stack_key st s t` | the deletable stack and the key recorded at each push |
| `C[x,u]` | `sources_via st x u` | the sources `s` with `x` settled from `s` and first hop `u` |
| `ptr[e]` | `edge_pointer st e` | how far Initial Report has scanned `L[u]` for the edge `e = (s,u)` |
| `Q` | `queue st` | sources whose stack top changed and has not been reported yet |

The ground truth is `δ` (`delta`) with the shortest-path tree `tree_parent`, `tree_first_hop` and
`edge_count`. In the implementation theories, `alpha_distance`, `alpha_parent`, … read these fields out
of the memory array, and `well_formed_memory` states its invariants. Suffixes: `foo_prog` is a program in
the NREST monad with costs, `foo_impl` is the LLVM code that sepref generates from it, and `foo_prog_spec`
is its specification. `$each_operation k` is a cost budget of `k` of each elementary LLVM operation.
Variables keep the paper's names (`n`, `m`, `s`, `t`, `x`, `u`, `w`, `E`).

## Weight types

The theories in `thys/generic` (session `PRR_Generic`, which needs only Isabelle/HOL) are parametric in
the weight type `'w`. It belongs to the class

```isabelle
class weight = linordered_cancel_ab_semigroup_add + comm_monoid_add
```

which means a linear order with `0` and an addition that is associative, commutative, cancellative and
monotone. The edge weights must be non-negative. `nat`, `int`, `rat` and `real` are instances.

* **No hidden machine assumptions.** In the generic theories a weight is a value of a type variable, so the
  proof can use only `0`, `+`, `≤`, `<` and `=` on weights, plus the class laws. It cannot use bit tricks,
  bounded magnitude, integrality or word-RAM operations such as indexing by a weight. HOL's type system
  checks this, not inspection.
* **Whole-algorithm theorem.** `PRR_Algorithm.thy` defines the complete algorithm `prr` as a function.
  It is instrumented with two counters, one for weight additions and one for key comparisons (a key
  comparison uses at most two weight comparisons). For every weight type:

  ```isabelle
  theorem (in prr_algorithm) prr_correct:
    "v < n ⟹ distance (fst prr) v z = δ v z"
    "v < n ⟹ reachable v z ⟹ z ≠ v ⟹ parent (fst prr) v z = tree_parent v z"
  theorem (in prr_algorithm) prr_weight_ops:
    "fst (snd prr) ≤ n * (n + m)"                      (* weight additions *)
    "snd (snd prr) ≤ 2 * n * (n + m) + 2 * n * m"      (* key comparisons *)
  ```

  So PR&R is an `O(n(n+m))` algorithm in the comparison-addition model, for example with real weights
  on a real RAM. `corollary prr_real` states the real instance explicitly.
* **The compiled code.** The LLVM program implements the same elementary steps (`relax`, `offer`,
  `settle`, …). Its proof (sessions `PRR_Memory` … `PRR`) uses the `nat` instance of the generic theory, with
  weights stored as 64-bit words. The bounds in `prr_csr` make sure that no sum overflows. Its triple
  `prr_impl_correct` is therefore the generic correctness theorem specialised to 64-bit integers, and
  `apsp_impl_correct` builds on it for signed weights. The cost bounds count every LLVM instruction,
  including address arithmetic.
* **Other machine types.** Another exact type would be a new instance of the same generic theory, for
  example 32-bit integers, fixed-point numbers, or exact rationals (with a big-number library). Getting
  code for it means changing the layout in `PRR_Memory.thy` to store weights of that type. The algorithmic
  proof does not change.
* **Floating point is not an instance.** IEEE addition rounds, so it is not associative and not
  cancellative. The proof of PR&R depends on the suffix property of shortest paths (a sub-path of a
  selected shortest path is itself selected), and the proof uses cancellation and associativity to compare
  sums formed in different orders. With rounding, the computed length of a path depends on the order of
  the additions, so the suffix property, and with it the justification for pruning, no longer holds.
  The theorem says nothing about such inputs. Doubles that hold integers below `2^53` are exact, so that
  case is the integer instance.

## Signed weights

The generic theory `thys/generic/PRR_Johnson.thy` works for any `linordered_ab_group_add` (integers,
rationals, reals). For a potential `h`, the reweighted graph has weights `w x t + h x - h t`. A potential
is *feasible* if all reweighted weights are non-negative. The theory proves:

* Every walk changes its length by exactly `h s - h t` under reweighting, so the distance pairs of the
  original graph are those of the reweighted graph shifted back (`delta_reweight`). The number of edges, and with
  it the tie-breaking, is unchanged.
* A feasible potential exists if and only if there is no cycle of negative length.
* `n` rounds of Bellman–Ford from the zero potential (a virtual source with 0-edges to every vertex) give
  a feasible potential exactly when there is no negative cycle (`bellman_ford_ok_iff`).
* For the whole algorithm `johnson`, `johnson = None ⟷ negative_cycle`. Otherwise it returns the distance pairs
  `δ` of the original graph (`johnson_None`, `johnson_Some`).

The LLVM function `prr_apsp` runs these steps:

1. Compute the source vertex of every edge.
2. Run Bellman–Ford from the zero potential, relaxing the edges in CSR order, with two early exits:
   * **No change.** After a pass that changes nothing, stop. The potential is a fixpoint, so it equals the
     one after `n` passes. With non-negative weights this happens after the first pass.
   * **Floor.** If a relaxation would set a value below `-2^62`, stop and report a negative cycle. Every
     value is the length of some walk. Without a negative cycle, a walk with at most `n` edges is no longer,
     and its length is at least `-n·N`, which the precondition keeps above `-2^62`.
3. Check whether any edge can still be relaxed. If one can, report a negative cycle.
4. Otherwise reweight the edges to natural numbers, run the verified PR&R program (`prr_impl_correct`) on
   them, and shift the result back.

Because of the floor, the stored values always stay in `[-2^62, 0]`, and no signed operation can overflow.
Without a negative cycle the potential is at least `-n·N`, so the reweighted weights are at most `P + n·N`.
The precondition `(n+1)·(P + n·N) < 2^62` is exactly what PR&R needs for them. All of this is proved, not
assumed. Bellman–Ford costs `O(nm)` in the worst case and fits in the `3100·(n+1)·(n+m+1)` bound.

## Scope

* A negative cycle anywhere in the graph is reported as such; per-pair distances `-∞` are not computed.
* The result is the matrix of distance pairs. Internally the algorithm also maintains the predecessor
  matrix `P`; its correctness is proved in `final_correct` but not stated in the final triple.
* Only `prr_apsp` is exported. Non-negative inputs go through the same function; its first Bellman–Ford
  pass changes nothing, and the bound reduces to PR&R's own.
* The trusted base is the Isabelle kernel, the Isabelle/LLVM code generator (shallow embedding to LLVM
  text), the LLVM compiler, and the C++ binding (CSR construction, bound checks, decoding of the
  result), which is tested but not verified.
