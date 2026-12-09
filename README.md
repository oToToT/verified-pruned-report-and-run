# Verified Pruned Report-and-Run

This repository contains an end-to-end verified LLVM implementation of **Pruned Report-and-Run** (PR&R), the
all-pairs shortest paths algorithm of Kawarabayashi, Kohara and Masuda
([arXiv:2612.10885](https://arxiv.org/abs/2612.10885)). It runs in `O(n(n+m))` time on a directed graph with
non-negative weights. The algorithm is verified for an arbitrary ordered weight type (naturals, integers,
rationals, reals, …). The generated LLVM code is the 64-bit integer instance of it.

Negative weights are handled by Johnson's reweighting (Section 4.2 of the paper), also verified down to
LLVM: Bellman–Ford computes a potential or detects a negative cycle, PR&R runs on the reweighted graph,
and the distances are shifted back. See [Negative weights](#negative-weights-johnsons-reweighting).

The proof is checked in Isabelle2026 with
[Isabelle/LLVM with Time](https://github.com/oToToT/isabelle_llvm_time). The final theorem is a Hoare triple
about the generated LLVM code. It covers both the result and an explicit bound on the running time:

```isabelle
theorem (in prr_csr) prr_impl_correct:
  "llvm_htriple
     ($each_operation (3000 * ((n + 1) * (n + m' + 1)))
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn m' mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt nat64_array_assn wt wti)
     (prr_impl ni mi offi dsti wti)
     (λr. (EXS mem. ↑((∀s<n. ∀t<n. apsp_out n mem s t = δ s t) ∧ length mem = memory_size n m') ** nat64_array_assn mem r)
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn m' mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt nat64_array_assn wt wti)"
```

(`thys/impl/main/PRR_Main.thy`). Reading it:

* **Input.** The graph is given in CSR form: `off` has length `n+1`, and the out-edges of `x` are
  `dst[off[x] ..< off[x+1]]` with weights `wt[...]`. There are `m' = length dst` edges.
  * The locale `prr_csr` (`thys/impl/memory/PRR_Memory.thy`) states the input conditions: `off` is monotone, targets are
    `< n`, there are no repeated edges, and the sizes are bounded.
  * The size bounds are that the memory size `24 + 13n² + 5n + 3m` and `(n+1) · max weight` are both below
    `2^62`.
* **Result.** `δ s t` is the lexicographically smallest pair (distance, number of edges) over all paths from
  `s` to `t`, or `None` if `t` is unreachable (`thys/generic/PRR_Graph.thy`).
  * The returned array `mem` stores it as follows: `mem[22 + s·n + t]` is the distance and
    `mem[22 + n² + s·n + t]` is the number of edges plus one, with `0` meaning unreachable. This is the
    definition `apsp_out`.
* **Time.** `$each_operation k` is `k` units of each elementary LLVM operation (load, store, add, compare, branch,
  call, …, malloc per word), so the program executes at most `3000·(n+1)·(n+m+1)` operations of each kind.
  This is the `O(n(n+m))` bound of the paper, with an explicit constant.
* The input arrays are left unchanged (`hn_ctxt ... ` appears in both pre- and postcondition).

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
make clean                                     # remove the compiled C++ (keeps the generated code)
```

The LLVM code is not stored in the repository: it is generated from the proof. `make proof` checks the
sessions up to `PRR_Johnson`, whose last command, `export_llvm`, writes `build/generated/prr.ll` and the
C header `prr.h`. The code is therefore always the one the checked theorems are about. The first run
also builds the needed part of Isabelle/LLVM with Time (session `PRR_LLVM_Base`): about 8 minutes on 4
cores, plus the AFP sessions it depends on if they are not built yet. Later runs check only the sessions
whose theories changed, and rerun the last one (about a minute) to write the code. `LLVM_TIME` is needed once, to link the checkout as
`thys/llvm_base/thys`. If `isabelle` is not on your `PATH`, pass `ISABELLE=/path/to/bin/isabelle`.

### The C++20 binding

`cpp/include/prr/prr.hpp` and `cpp/src/prr.cpp` wrap the two verified functions:

```cpp
#include "prr/prr.hpp"

std::vector<prr::Edge> edges{{0, 1, 4}, {0, 2, 2}, {2, 1, -3}};   // {from, to, weight}
auto g = prr::CsrGraph::from_edges(3, edges);                       // O(n + m)

prr::DistanceMatrix d = prr::apsp(g);                    // weights >= 0, otherwise throws
std::optional<prr::DistanceMatrix> j = prr::johnson(g);  // signed weights; nullopt = negative cycle
if (j) if (std::optional<prr::DistancePair> p = (*j)(0, 1)) std::cout << p->distance << ' ' << p->edges;
```

`(*j)(s, t)` is the least (distance, number of edges) pair, or `nullopt` if `t` is unreachable from `s`.
The binding is not verified, and it is kept small:

* `CsrGraph::from_edges` sorts the edges by source with a counting sort and keeps the lightest of parallel
  edges, which does not change any distance pair. The theorems need distinct (source, target) pairs.
  Self-loops are kept: the theorems allow them, and a negative one is a negative cycle.
* `apsp` and `johnson` check the size and weight bounds of the theorems exactly, with 128-bit arithmetic,
  and throw `prr::precondition_error` instead of calling the verified code when one fails.
* `DistanceMatrix` owns the array returned by the verified code and decodes it (`apsp_out`, `johnson_out`). The
  input arrays are passed without copies: the theorems state that they are not changed.
* The runtime functions that the generated code calls (`isabelle_llvm_calloc`, …) are defined in
  `cpp/src/prr.cpp`.

The CLI `build/prr [--johnson] [FILE]` reads a graph from `FILE` or stdin and prints the distance matrix
(`inf` for unreachable). The format is `n m` followed by `m` lines `u v w`, with 0-based vertices. With
`--johnson` the weights may be negative, and the output is `negative cycle` or the matrix.

### Tests and benchmark

`cpp/testing/reference.hpp` declares unverified C++20 reference implementations (in `reference.cpp`):

* PR&R written directly from Algorithms 3 and 4 of the paper.
* Dijkstra on (distance, edges) pairs.
* Bellman–Ford, Floyd–Warshall on pairs, and Johnson (Bellman–Ford, then the reference PR&R).

`cpp/tests/prr_test.cpp` is a standalone test program with no framework. It covers:

* Hand-written cases: the empty graph, self-loops, parallel edges, ties broken by the number of edges,
  unreachable vertices, zero cycles, and negative cycles, including ones not reachable from vertex 0.
* Every precondition check of the binding, including weights exactly at the bound.
* 432 random graphs. These include non-negative weights with many ties, signed weights shifted by a
  random potential, and arbitrary small signed weights where negative cycles are common. On each graph the
  verified code must agree with Dijkstra, the reference PR&R, Floyd–Warshall and the reference Johnson.

The test also passes under ASan/UBSan and valgrind.

`cpp/bench/prr_bench.cpp` prints the median time over 3 runs, in ms, on random graphs with weights in
`0..1000`. On one core of the build container:

|    n |      m | CSR  | verified `apsp` | reference PR&R | Dijkstra | verified `johnson` | reference Johnson |
|-----:|-------:|-----:|----------------:|---------------:|---------:|-------------------:|------------------:|
|  250 |   2500 | 0.01 |              22 |             19 |       11 |                 21 |                18 |
|  500 |   5000 | 0.03 |             165 |            130 |       57 |                151 |               147 |
|  500 |  50000 | 0.45 |             706 |            664 |      142 |                599 |               519 |
| 1000 |  10000 | 0.06 |            1015 |            935 |      214 |               1011 |               829 |
| 1000 | 100000 | 1.27 |            3665 |           3399 |      649 |               3832 |              3428 |

The verified code is within about 10% of the hand-written reference PR&R. The binding's own work (CSR
construction and checks) is negligible.

Dijkstra is still 3–6× faster on these graphs. PR&R is optimal in the *path-comparison* model: it uses
`O(n(n+m))` additions and comparisons, against `O(nm + n² log n)` for Dijkstra. On random graphs, however,
Dijkstra's heap holds few entries and stays in cache. PR&R works on several `n × n` matrices: the verified
layout uses `13n²` words, which is 104 MB at `n = 1000`, and its accesses jump between rows. The guarantee
here is the operation count, not the wall-clock time on a particular machine.

### Why CSR?

The input format was chosen to match the algorithm, and it also costs nothing in speed:

* **Modelling.** CSR is three flat arrays of 64-bit words, which Isabelle/LLVM supports directly. The out-edges
  of `x` are an index range, so "iterate over the out-edges of `x`" is a simple counted loop, and its
  relation to the abstract edge set is one lemma (`out_neighbors_csr`). Edges are numbered `0 ..< m`, and PR&R keeps a
  pointer `ptr[e]` per edge, which becomes a plain array indexed by the edge number. Adjacency lists of
  pointers would need a heap-allocated linked structure in separation logic, for no gain.
* **Speed.** CSR is also the standard format for static graphs in high-performance code. The out-edges of a
  vertex are contiguous, so the scans in Settle and Initial Report read memory sequentially. The running
  time is dominated by the `n × n` matrices anyway.
* **Conversion.** CSR is cheap to build: `CsrGraph::from_edges` converts an edge list in `O(n + m)`, which
  is under 1.3 ms for `m = 100000` in the benchmark above.

## Repository layout

```
thys/                     Isabelle theories (sessions in thys/ROOT, thys/generic/ROOT, thys/llvm_base/ROOT)
  generic/                PRR_Generic: the weight-generic algorithm, invariants, potential, Johnson
  impl/memory/            PRR_Memory: the memory layout of the implementation
  impl/base/              PRR_Impl_Base: costs, memory access, reading and writing the state
  impl/core/              PRR_Core: the phases of the algorithm as NREST programs, refined to LLVM
  impl/main/              PRR: the complete program and the final triple prr_impl_correct
  impl/johnson/           PRR_Johnson: Bellman–Ford and reweighting, johnson_impl_correct, export_llvm
  llvm_base/              PRR_LLVM_Base: the needed part of Isabelle/LLVM with Time (linked as thys/)
cpp/
  include/prr/prr.hpp     the C++20 binding (public header)
  src/prr.cpp             its implementation, and the runtime functions the generated code calls
  tools/prr_cli.cpp       the command-line tool build/prr
  testing/                unverified references and random graphs, for the tests and the benchmark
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
| `thys/impl/main/PRR_Main.thy` | The complete program, its specification and the final Hoare triple |
| `thys/impl/johnson/PRR_Johnson_Impl.thy` | Signed 64-bit Bellman–Ford, check, reweighting, call of PR&R, output; the triple `johnson_impl_correct` and the LLVM export of both functions |

Each phase of the algorithm is specified with the cost `K + ψ(before) − ψ(after)`, where `ψ` is a weighted
sum of the potential functions in `thys/generic/PRR_Abstract.thy`. The costs telescope over the run, so the
total is bounded by the initial potential plus `O(n + m)` per round. `ψ` is at most `700·n² + 1150·n·m`
initially. [`docs/proof-design.md`](docs/proof-design.md) explains the invariants, the potential that
replaces the paper's Lemma 9, and the memory layout.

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
  weights stored as 64-bit words. The bounds in `prr_csr` make sure that no sum overflows. The final
  triple `prr_impl_correct` is therefore the generic correctness theorem specialised to 64-bit integers.
  Its cost bound counts every LLVM instruction, including address arithmetic.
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

## Negative weights: Johnson's reweighting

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

Without a negative cycle, `δ` is still the least (distance, edges) pair over all walks, and walks of at most
`n` edges suffice.

The LLVM function `prr_johnson` (`thys/impl/johnson/PRR_Johnson_Impl.thy`) takes the CSR graph with
**signed** 64-bit weights. It runs these steps:

1. Compute the source vertex of every edge.
2. Run `n` rounds of Bellman–Ford, relaxing the edges in CSR order.
3. Check whether any edge can still be relaxed.
4. If one can, return with a negative-cycle flag.
5. Otherwise reweight the edges to natural numbers, call the verified `prr_apsp` code on them and shift the
   result back.

```isabelle
theorem (in johnson_csr) johnson_impl_correct:
  "llvm_htriple
     ($each_operation (3100 * ((n + 1) * (n + mm + 1)))
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn mm mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt int64_array_assn wt wti)
     (johnson_impl ni mi offi dsti wti)
     (λr. (EXS out. ↑(johnson_result out) ** int64_array_assn out r)
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn mm mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt int64_array_assn wt wti)"

lemma (in johnson_csr) johnson_result_iff:
  "johnson_result out ⟷ length out = 1 + 2 * (n * n) ∧
     (out ! 0 = 1 ⟷ (∃v d. weighted_graph.has_walk (set ees) ww v v d ∧ fst d < 0)) ∧
     ((∄v d. weighted_graph.has_walk (set ees) ww v v d ∧ fst d < 0) ⟶
       (∀s<n. ∀t<n. johnson_out n out s t = weighted_graph.delta n (set ees) ww s t))"
```

* **Output.** `int64_array_assn` is an array of signed 64-bit words.
  * `out[0]` is 1 exactly when the graph has a closed walk of negative length.
  * Otherwise `out[1 + s·n + t]` is the distance and `out[1 + n² + s·n + t]` is the number of edges plus one,
    with 0 meaning unreachable. This is `johnson_out`.
* **Input conditions.** The locale `johnson_csr` has the same CSR conditions as `prr_csr` (self-loops are
  allowed).
  * The memory size of PR&R must be below `2^62`.
  * The weights must satisfy `(n+1)·(n·m + n + 1)·max|w| < 2^62`.
  * With these bounds no signed operation overflows: every intermediate Bellman–Ford value stays within
    `n·m·max|w|`. Without a negative cycle the potential is at least `-n·max|w|`, so the reweighted
    weights fit the bound of `prr_csr`. All of this is proved, not assumed.
* **Time.** At most `3100·(n+1)·(n+m+1)` of each elementary operation, so `O(n(n+m))`. Bellman–Ford itself
  costs `O(nm)` and fits in the same bound.

## Scope

* Negative weights are covered by Johnson's reweighting (above). For the matrix of distance pairs, a
  negative cycle anywhere in the graph is reported as such; per-pair distances `-∞` are not computed.
* The result is the matrix of distance pairs. Internally the algorithm also maintains the predecessor
  matrix `P`; its correctness is proved in `final_correct` but not stated in the final triple.
* The trusted base is the Isabelle kernel, the Isabelle/LLVM code generator (shallow embedding to LLVM
  text), the LLVM compiler, and the C++ binding (CSR construction, bound checks, decoding of the
  result), which is tested but not verified.
