# Verified Pruned Report-and-Run

An all-pairs shortest-path (APSP) solver, verified end to end in Isabelle2026, from the algorithm down to
the generated LLVM code. It is built on **Pruned Report-and-Run** (PR&R) by Kawarabayashi, Kohara and
Masuda ([arXiv:2612.10885](https://arxiv.org/abs/2612.10885)).

* **One function, `prr_apsp`.** It takes a directed graph with signed 64-bit weights. It returns either
  "negative cycle" or every distance, in `O(n(n+m))` operations.
* **Fully verified.** The proof covers the result and an explicit bound on the running time. It contains
  no `sorry` and no `quick_and_dirty`.
* **The paper's Section 6 variants, verified too.** Bulldoze, Double-Pruned and Bull+DP each have their
  own verified LLVM function with the same specification and an `O(n(n+m))` bound.

---

## 1. What is proved

### The verified function

```c
int64_t *prr_apsp(int64_t n, int64_t m, int64_t *off, int64_t *dst, int64_t *wt);
// The Section 6 variants, with the same specification:
int64_t *prr_bulldoze_apsp(/* same parameters */);
int64_t *prr_double_pruned_apsp(/* same parameters */);
int64_t *prr_bulldoze_double_pruned_apsp(/* same parameters */);   // time bound 3600·… instead of 3100·…
```

| | |
|---|---|
| **Input** | A CSR graph: the out-edges of `x` are `dst[off[x] ..< off[x+1]]`, with weights `wt[…]`. Each (source, target) pair appears at most once; self-loops are allowed. |
| **Size bounds** | `24 + 13n² + 5n + 3m < 2^62` and `(n+1)·(P + n·N) < 2^62`, where `P` is the largest positive weight and `N` the magnitude of the most negative one. |
| **Output** | `out[0] = 1` exactly when there is a negative cycle. Otherwise `out[1+s·n+t]` is the distance from `s` to `t`, and `out[1+n²+s·n+t]` is 1 + its number of edges (0 = unreachable). |
| **Time** | At most `3100·(n+1)·(n+m+1)` of *each* kind of LLVM operation (load, store, add, compare, branch, call, …). |
| **Memory safety** | The input arrays are left unchanged; the output array is freshly allocated. |

The theorem behind this table is a Hoare triple about the generated LLVM code, in
`thys/impl/apsp/PRR_APSP.thy` (abridged):

```isabelle
theorem (in apsp_csr) apsp_impl_correct:
  "llvm_htriple ($each_operation (3100 * ((n + 1) * (n + mm + 1))) ** ‹inputs›)
                (apsp_impl ni mi offi dsti wti)
                (λr. (EXS out. ↑(apsp_result out) ** int64_array_assn out r) ** ‹inputs›)"

lemma apsp_result_iff:
  "apsp_result out ⟷ length out = 1 + 2·n² ∧
     (out ! 0 = 1 ⟷ (∃v d. has_walk v v d ∧ fst d < 0)) ∧
     (no negative cycle ⟶ (∀s<n. ∀t<n. apsp_entry n out s t = δ s t))"
```

`δ s t` is the lexicographically least pair (length, number of edges) over all walks from `s` to `t`.

For direct C calls, the input array assertions require separate whole allocations of
`n + 1`, `m`, and `m` initialized 64-bit elements. Pass null for each zero-length array.
The C++ binding copies the finalized CSR data into blocks of these exact lengths before
each call, taking `O(n + m)` additional time and space.

### All the theorems

| Theorem | Level | Says |
|---|---|---|
| `apsp_impl_correct` | LLVM code | `prr_apsp` is correct and runs in `O(n(n+m))`, for signed 64-bit weights |
| `bull_apsp_impl_correct`, `dp_apsp_impl_correct`, `bdp_apsp_impl_correct` | LLVM code | The three variant functions: the same specification, with the variant as the core (Bull+DP within `3600·(n+1)·(n+m+1)`) |
| `prr_impl_correct`, `bull_impl_correct`, `dp_impl_correct`, `bdp_impl_correct` | LLVM code | The PR&R core and the three variant cores, for non-negative 64-bit weights |
| `prr_correct`, `prr_weight_ops` | algorithm | PR&R computes `δ` and the shortest-path tree for **any** ordered weight type, using at most `n(n+m)` additions and `2n(n+m)+2nm` key comparisons |
| `johnson_None`, `johnson_Some` | algorithm | Bellman–Ford + reweighting + PR&R detects negative cycles exactly, and otherwise returns `δ` |
| `prr_bulldoze_correct` | algorithm | The Bulldoze variant (§6.2) computes `δ` and the tree |
| `prr_double_pruned_correct` | algorithm | The Double-Pruned variant (§6.3) computes `δ` and the tree |
| `prr_bulldoze_double_pruned_correct` | algorithm | Bull+DP (end of §6.3) computes `δ` and the tree |

"Any ordered weight type" means the class `weight`: a linear order with `0` and a cancellative, monotone
`+`. Examples are `nat`, `int`, `rat` and `real`. Because a weight is only a type variable, the proof
cannot use bit tricks or integrality. So `prr_weight_ops` holds in the comparison-addition model, for
example on a real RAM.

---

## 2. How to run it

**Requirements:**

* Isabelle2026 with the AFP;
* a checkout of [isabelle_llvm_time](https://github.com/oToToT/isabelle_llvm_time);
* `clang`;
* a C++20 compiler.

```sh
make LLVM_TIME=/path/to/isabelle_llvm_time   # everything: proofs, code generation, tests, examples
make proof            # check all proofs; writes build/generated/prr.ll and prr.h
make generic          # only the algorithm-level theories (needs only Isabelle/HOL)
make test             # tests: hand-written cases + 912 random graphs against 6 references
make bench            # benchmark against Dijkstra and Floyd–Warshall
make bench-variants   # the Section 6 variants: time and operation counts
```

* **Code is generated, not stored.** The LLVM code comes out of the proof itself: `export_llvm` in
  `PRR_Export.thy`.
* **First build.** It also builds the needed part of Isabelle/LLVM, which takes about 8 minutes on 4 cores.

**C++20 binding** (`cpp/include/prr/prr.hpp`, unverified but small):

```cpp
std::vector<prr::Edge> edges{{0, 1, 4}, {0, 2, 2}, {2, 1, -3}};   // {from, to, weight}
auto g = prr::CsrGraph::from_edges(3, edges);   // sorts by source, keeps the lightest parallel edge
std::optional<prr::DistanceMatrix> d = prr::apsp(g);   // nullopt = negative cycle
// prr::apsp(g, prr::Algorithm::bulldoze) (or ::double_pruned, ::bulldoze_double_pruned) runs a verified variant
if (d) if (auto p = (*d)(0, 1)) std::cout << p->distance << ' ' << p->edges;   // -1 2
```

`apsp` checks the theorem's size bounds exactly, using 128-bit arithmetic. If a bound fails, it throws
`prr::precondition_error` instead of calling the verified code.

**CLI:** `build/prr [--algorithm=bulldoze|double-pruned|bull-dp] graph.txt`. The input is `n m` followed by `m` lines `u v w`.
The CLI prints the distance matrix, or `negative cycle`.

---

## 3. Benchmark

### Against other APSP algorithms

Random graphs with weights in `0..1000`. Each figure is the median of 5 runs, in milliseconds, on one core.
"Signed" means the same graphs shifted by a random potential.

|    n |      m | **verified** | reference PR&R | Dijkstra ×n | Floyd–Warshall | **verified**, signed |
|-----:|-------:|-------------:|---------------:|------------:|---------------:|---------------------:|
|  250 |   2500 |           17 |             16 |          11 |             53 |                   16 |
|  500 |   5000 |          102 |             87 |          46 |            414 |                  143 |
|  500 |  50000 |          464 |            506 |         145 |            564 |                  650 |
| 1000 |  10000 |          947 |            844 |         214 |           3682 |                  652 |
| 1000 | 100000 |         3068 |           2939 |         669 |           4502 |                 3345 |

* **Verified vs. reference PR&R.** The verified code is within the run-to-run noise (about 20%) of an
  unverified C++ PR&R.
* **Signed weights cost the same.** Bellman–Ford stops after its first pass that changes nothing.
* **Dijkstra is faster in wall-clock time, by 1.5–4.6×.** PR&R is optimal in operation count, but it scans
  several `n × n` matrices (104 MB at `n = 1000`), while Dijkstra's heap stays in cache.

### The Section 6 variants

The setup follows the paper's Section 7: `G(n, ρn)` with `n = 2048` and weights in `1..10^9`. Each figure
is the mean of two runs, each the median of 4 graphs. Between the runs, single cells moved by up to 28%.

```mermaid
xychart-beta
  title "Verified code, n = 2048, ρ = 4 (ms, lower is better)"
  x-axis ["PR&R", "Bulldoze", "Double-Pruned", "Bull+DP"]
  y-axis "ms" 0 --> 5000
  bar [3690, 1338, 4528, 1439]
```

Each cell is **verified** / reference C++ (ms).

|   ρ | PR&R | Bulldoze | Double-Pruned | Bull+DP | comparisons / n²: PR&R → Bull+DP (paper) |
|----:|-----:|---------:|--------------:|--------:|------------------------------------------|
| 1.5 |  **935** / 913 | **450** / 489 | **1135** / 1149 | **472** / 496 | 0.93 → 0.30 (0.89 → 0.30) |
|   2 | **1687** / 1714 | **735** / 796 | **2277** / 2178 | **905** / 910 | 2.42 → 1.09 (2.44 → 1.08) |
|   4 | **3690** / 3315 | **1338** / 1326 | **4528** / 4530 | **1439** / 1311 | 9.24 → 4.97 (9.22 → 5.04) |
|   8 | **5375** / 4297 | **1880** / 1830 | **5901** / 6331 | **1950** / 1933 | 21.2 → 12.9 (21.2 → 12.6) |

* **The operation counts match the paper's Tables 1–2 within a few percent.**
* **The verified code runs within about 10% of the reference C++.** The one larger gap, PR&R at ρ = 8 (25%),
  is noise: that code did not change, and its reference cell moved by 28% between the two runs.
* **Bulldoze gives the real speed-up, 2.1–2.9×** over PR&R. It skips Report for most settlements, which
  saves the per-round scans.
* **Double-Pruned is not faster** (up to 35% slower) despite doing fewer operations. Every report pays for `Try`: a
  lookup, a cache check, and a wider key.
* **Bull+DP does the fewest operations but is only about as fast as Bulldoze** (4–23% slower). The operation
  count is not what decides the wall-clock time. Its step used to make three passes over the out-edges and
  was up to 34% slower than Bulldoze. It now makes one pass, like the reference.

---

## 4. Proof overview

```mermaid
flowchart LR
  subgraph G["PRR_Generic: any weight type"]
    Graph[PRR_Graph<br/>δ, shortest-path tree] --> Abstract[PRR_Abstract<br/>state machine, invariants, potential]
    Abstract --> Algorithm[PRR_Algorithm<br/>prr_correct, op counts]
    Algorithm --> Johnson[PRR_Johnson<br/>signed weights]
  end
  subgraph V["PRR_Variants"]
    Bulldoze[PRR_Bulldoze] --> DP[PRR_Double_Pruned] --> BDP[PRR_Bulldoze_Double_Pruned]
  end
  subgraph I["Implementation: Isabelle/LLVM with Time"]
    Memory[PRR_Memory<br/>array layout, α] --> Base[PRR_Impl_Base] --> Core[PRR_Core<br/>phases as NREST programs] --> Main[PRR<br/>prr_impl_correct] --> APSP[PRR_APSP<br/>apsp_impl_correct]
    APSP --> BImpl[PRR_Bulldoze_Impl<br/>bull_impl_correct] --> DImpl[PRR_Double_Pruned_Impl<br/>dp_impl_correct] --> BDImpl[PRR_BDP_Impl<br/>bdp_impl_correct] --> Export[PRR_Export<br/>*_apsp_impl_correct, export]
  end
  Abstract --> Bulldoze
  Abstract --> Memory
  Johnson --> APSP
  Bulldoze --> BImpl
  DP --> DImpl
  BDP --> BDImpl
```

**Correctness.**

* PR&R is modelled as a state machine on an abstract state (`record prr_state`).
* Its invariants say that each settled list `L[s]` is a prefix of the vertices sorted by `κ s v = (δ s v, v)`.
  They also say that tentative distances are relaxations from settled vertices, and that the stacks and
  the queue are consistent.
* Every step preserves them. At the end, `L[s]` is all reachable vertices.

**Running time.**

* A potential `ψ` (a weighted sum of four counters, at most `700n² + 1150nm`) replaces the paper's
  counting argument.
* Each phase is specified with cost `K + ψ(before) − ψ(after)`. The costs telescope.

**Refinement.**

* The state is stored in one array of 64-bit words.
* `well_formed_memory` and the abstraction `α` connect the array to `prr_state`.
* `sepref` turns each NREST program into LLVM code, and every instruction is counted.

**Variants.**

* The three variants reuse the abstract state.
* The Bulldoze Phase is proved once, generically in the step function. Bulldoze and Bull+DP instantiate it.
* The LLVM Bulldoze keeps the memory array of PR&R and adds one array of finished flags. Its rounds are
  bounded by the shortest settled list, which grows every round. The potential gains a term
  `Σ_s (n − |L[s]|)·deg(s)` that pays for the edges a Bulldoze step re-examines.
* The LLVM Double-Pruned adds an `n×n` array for the stored predecessors and an `m` array for the edge
  caches. Bull+DP reuses both implementations; its step makes one pass over the out-edges.

[`docs/proof-design.md`](docs/proof-design.md) has the details.

### Findings the paper leaves implicit

Formalizing the variants surfaced these points. None of them breaks the algorithms, but each one is a
condition the proof needs:

| # | Where | Finding |
|---|---|---|
| 1 | Bulldoze | **Self-loops must never block.** An out-edge `(s,u)` blocks while `L[u]` is exhausted and `u` is not finished. For a self-loop `u = s`, `s` waits for itself forever, so self-loops have to be excluded (`edge_blocked`). |
| 2 | Bulldoze | **"Finished" must be an invariant.** Blocking is decided by `u`'s finished flag. The proof needs that a finished source has no unsettled vertex left (`fin_sound`). |
| 3 | Bulldoze | **Report restricted to `A` needs a closure condition.** The paper says the propagation is "self-contained within `A`". The precise condition (`report_set`) is that every unfinished source has settled at least as many vertices as those in `A`, and ties are in `A`. |
| 4 | Bulldoze | **Settling below the stack top is safe.** The Bulldoze Phase settles vertices that may still be deep in the stack `H[s]`. So the stack invariant has to allow settled entries, which are popped lazily. |
| 5 | Double-Pruned | **The predecessor must be part of the stack key `(D, t, P)`.** A queued source's stack top must carry its current `D` *and* `P`. Otherwise an equally short path through a smaller predecessor is never re-offered, and the reported tree is wrong. |
| 6 | Double-Pruned | **The per-edge cache relies on monotonicity.** A cached relaxation stays valid only because tentative entries `(D, P)` never increase. |
| 7 | Bull+DP | **Relaxing without `Offer` is sound only between Reports.** The Bulldoze Phase relaxes edges but offers nothing. That is safe only because the queue is empty there, so no queued stack top can be invalidated. |

---

## 5. Scope and limitations

* **The reference implementations are unverified.** The C++ variants in `cpp/testing/reference/` (used
  for testing and for the operation counts) are not covered by any theorem.
* **Negative cycles are reported globally.** One anywhere in the graph makes the whole result "negative
  cycle". Per-pair `-∞` distances are not computed.
* **The final triple states distances only.** Parents are proved correct at the algorithm level
  (`prr_correct`) but are not exported.
* **No floating point.** IEEE addition is not associative, so it is not an instance of `weight`. Doubles
  holding integers below `2^53` are exact and fall under the integer case.
* **Trusted base:**
  * the Isabelle kernel;
  * the Isabelle/LLVM code generator;
  * `clang`;
  * the C++ binding (CSR construction, bound checks, decoding), which is tested but not verified.

### Layout

```
thys/generic/      algorithm-level theories (PRR_Generic): graph, PR&R, Johnson
thys/variants/     Bulldoze, Double-Pruned, Bull+DP (PRR_Variants)
thys/impl/         the LLVM refinement: memory → base → core → main → apsp → variants → bdp → export
thys/llvm_base/    the used part of Isabelle/LLVM with Time (linked)
cpp/               C++20 binding, CLI, reference implementations, tests, benchmark
docs/              proof design notes
```
