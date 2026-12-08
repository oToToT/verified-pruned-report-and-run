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
     ($Uc (3000 * ((n + 1) * (n + m' + 1)))
      ** hn_ctxt sa n ni ** hn_ctxt sa m' mi ** hn_ctxt ma off offi ** hn_ctxt ma dst dsti ** hn_ctxt ma wt wti)
     (prr_impl ni mi offi dsti wti)
     (λr. (EXS mem. ↑((∀s<n. ∀t<n. apsp_out n mem s t = δ s t) ∧ length mem = msize n m') ** ma mem r)
      ** hn_ctxt sa n ni ** hn_ctxt sa m' mi ** hn_ctxt ma off offi ** hn_ctxt ma dst dsti ** hn_ctxt ma wt wti)"
```

(`thys/impl/main/PRR_Main.thy`). Reading it:

* **Input.** The graph is given in CSR form: `off` has length `n+1`, and the out-edges of `x` are
  `dst[off[x] ..< off[x+1]]` with weights `wt[...]`. There are `m' = length dst` edges.
  * The locale `prr_csr` (`thys/PRR_State.thy`) states the input conditions: `off` is monotone, targets are
    `< n`, there are no repeated edges, and the sizes are bounded.
  * The size bounds are that the memory size `24 + 13n² + 5n + 3m` and `(n+1) · max weight` are both below
    `2^62`.
* **Result.** `δ s t` is the lexicographically smallest pair (distance, number of edges) over all paths from
  `s` to `t`, or `None` if `t` is unreachable (`thys/generic/PRR_Graph.thy`).
  * The returned array `mem` stores it as follows: `mem[22 + s·n + t]` is the distance and
    `mem[22 + n² + s·n + t]` is the number of edges plus one, with `0` meaning unreachable. This is the
    definition `apsp_out`.
* **Time.** `$Uc k` is `k` units of each elementary LLVM operation (load, store, add, compare, branch,
  call, …, malloc per word), so the program executes at most `3000·(n+1)·(n+m+1)` operations of each kind.
  This is the `O(n(n+m))` bound of the paper, with an explicit constant.
* The input arrays are left unchanged (`hn_ctxt ... ` appears in both pre- and postcondition).

There is no `sorry` and no `quick_and_dirty` anywhere.

## Running it

Requirements:

* Isabelle2026, with the AFP (2026) registered as a component.
* A checkout of [isabelle_llvm_time](https://github.com/oToToT/isabelle_llvm_time).
* `clang`.

```sh
make LLVM_TIME=/path/to/isabelle_llvm_time   # check all proofs, regenerate code/prr.ll, compile, run
make proof                                     # only check the proofs (regenerates code/prr.ll)
make generic                                   # only the weight-generic theories (needs only Isabelle/HOL)
make run                                       # compile code/prr.ll with the C driver and run the example
make test                                      # random graphs, compared with reference implementations
```

`make proof` builds the session `PRR_Johnson`, which includes `PRR`. The first build also builds the needed part of Isabelle/LLVM with
Time and the AFP prerequisites, which takes a while. The LLVM code `code/prr.ll` is written by the
`export_llvm` command at the end of the proof and is also committed, so `make run` works without
Isabelle.

The driver `code/prr` accepts these inputs:

* A graph in the format `n m` followed by `m` lines `u v w` (0-based vertices). With this input it prints
  the distance matrix (`inf` for unreachable).
* `--check FILE`, which compares the result with Dijkstra.
* `--random N M SEED`, which does the same comparison on a random graph.
* `--johnson [--check] FILE` for signed weights. It calls `prr_johnson` and prints `negative cycle` or the
  distance matrix. With `--check` it compares with Bellman–Ford (negative cycles) and Floyd–Warshall on
  (distance, edges) pairs.
* `--jrandom N M SEED`: random graph with negative weights but no negative cycle (the weights are shifted
  by a random potential). `--jrandom-any N M SEED`: random small signed weights, where negative cycles
  are likely. Both are checked against the same references.

The driver itself is not verified. It sorts the edges into CSR form, drops self-loops and keeps only the
lightest of parallel edges (neither changes any distance pair), checks the size bounds of the theorem,
calls `prr_apsp` and prints the result. In the signed modes it keeps self-loops, because a negative
self-loop is a negative cycle.

## Structure of the proof

| File | Contents |
|---|---|
| `thys/generic/PRR_Graph.thy` | The class `weight`; distance pairs `δ`, the selected shortest-path tree (`pred`, `succ`), suffix and pruning lemmas |
| `thys/generic/PRR_Abstract.thy` | PR&R as a state machine on an abstract state, its invariants (correctness), the potential `Φ` (running time), `final_correct` |
| `thys/generic/PRR_Algorithm.thy` | The whole algorithm as one function counting its weight operations; `prr_correct`, `prr_weight_ops` for every weight type |
| `thys/PRR_State.thy` | The memory layout: one array of 64-bit words, the abstraction `alpha` and the well-formedness `wf` |
| `thys/impl/base/PRR_Impl_Base.thy` | Cost bundle `Uc`, memory access, linked lists (stack `H`, lists `C`), reading and writing the abstract fields |
| `thys/impl/base/PRR_Impl_Steps.thy` | The elementary steps (`relax`, `offer`, …) as NREST programs and their LLVM refinement; a while rule with a potential |
| `thys/impl/PRR_Impl.thy` | Specifications of the elementary steps |
| `thys/impl/PRR_Setup.thy` | Allocating and initialising the memory from the CSR input |
| `thys/impl/PRR_Loops.thy` | Settle and Relax loops, potential bookkeeping |
| `thys/impl/PRR_Rounds.thy` | Initial Report, Additional Report, Run, the round loop, initialisation |
| `thys/impl/main/PRR_Main.thy` | The complete program, its specification and the final Hoare triple |
| `thys/generic/PRR_Johnson.thy` | Johnson's reweighting for every ordered group: negative cycles, potentials, Bellman–Ford, `johnson_None`, `johnson_Some` |
| `thys/impl/johnson/PRR_Johnson_Impl.thy` | Signed 64-bit Bellman–Ford, check, reweighting, call of PR&R, output; the LLVM export of both functions and the triple `johnson_impl_correct` |
| `llvm_base/ROOT` | The session of the unmodified Isabelle/LLVM with Time theories that the proof needs |
| `model/prr_model.py` | Executable model used to test the invariants and the potential before the proof |

Each phase of the algorithm is specified with the cost `K + ψ(before) − ψ(after)`, where `ψ` is a weighted
sum of the potential functions in `thys/generic/PRR_Abstract.thy`. The costs telescope over the run, so the total is
bounded by the initial potential plus `O(n(n+m))` per-round overhead. `ψ` is at most
`700·n² + 1150·n·m` initially.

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
  theorem (in prr_algo) prr_correct:
    "v < n ⟹ sD (fst prr) v z = δ v z"
    "v < n ⟹ reachable v z ⟹ z ≠ v ⟹ sP (fst prr) v z = pred v z"
  theorem (in prr_algo) prr_weight_ops:
    "fst (snd prr) ≤ n * (n + m)"                      (* weight additions *)
    "snd (snd prr) ≤ 2 * n * (n + m) + 2 * n * m"      (* key comparisons *)
  ```

  So PR&R is an `O(n(n+m))` algorithm in the comparison-addition model, for example with real weights
  on a real RAM. `corollary prr_real` states the real instance explicitly.
* **The compiled code.** The LLVM program implements the same elementary steps (`relax`, `offer`,
  `settle`, …). Its proof (sessions `PRR_Math` … `PRR`) uses the `nat` instance of the generic theory, with
  weights stored as 64-bit words. The bounds in `prr_csr` make sure that no sum overflows. The final
  triple `prr_impl_correct` is therefore the generic correctness theorem specialised to 64-bit integers.
  Its cost bound counts every LLVM instruction, including address arithmetic.
* **Other machine types.** Another exact type would be a new instance of the same generic theory, for
  example 32-bit integers, fixed-point numbers, or exact rationals (with a big-number library). Getting
  code for it means changing the layout in `PRR_State.thy` to store weights of that type. The algorithmic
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
  original graph are those of the reweighted graph shifted back (`delta_rw`). The number of edges, and with
  it the tie-breaking, is unchanged.
* A feasible potential exists if and only if there is no cycle of negative length.
* `n` rounds of Bellman–Ford from the zero potential (a virtual source with 0-edges to every vertex) give
  a feasible potential exactly when there is no negative cycle (`bf_ok_iff`).
* For the whole algorithm `johnson`, `johnson = None ⟷ negcycle`. Otherwise it returns the distance pairs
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
     ($Uc (3100 * ((n + 1) * (n + mm + 1)))
      ** hn_ctxt sa n ni ** hn_ctxt sa mm mi ** hn_ctxt ma off offi ** hn_ctxt ma dst dsti ** hn_ctxt ia wt wti)
     (johnson_impl ni mi offi dsti wti)
     (λr. (EXS out. ↑(jres out) ** ia out r)
      ** hn_ctxt sa n ni ** hn_ctxt sa mm mi ** hn_ctxt ma off offi ** hn_ctxt ma dst dsti ** hn_ctxt ia wt wti)"

lemma (in johnson_csr) jres_iff:
  "jres out ⟷ length out = 1 + 2 * (n * n) ∧
     (out ! 0 = 1 ⟷ (∃v d. wgraph.reach (set ees) ww v v d ∧ fst d < 0)) ∧
     ((∄v d. wgraph.reach (set ees) ww v v d ∧ fst d < 0) ⟶
       (∀s<n. ∀t<n. jout n out s t = wgraph.delta n (set ees) ww s t))"
```

* **Output.** `ia` is an array of signed 64-bit words.
  * `out[0]` is 1 exactly when the graph has a closed walk of negative length.
  * Otherwise `out[1 + s·n + t]` is the distance and `out[1 + n² + s·n + t]` is the number of edges plus one,
    with 0 meaning unreachable. This is `jout`.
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
  text), the LLVM compiler, and the C driver.
