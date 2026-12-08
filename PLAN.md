# Verified Pruned Report-and-Run in Isabelle/LLVM with Time — plan

Target: an end-to-end verified LLVM implementation of PR&R
(Kawarabayashi, Kohara, Masuda, arXiv:2612.10885, Algorithms 3–4), built with
Isabelle2026 + AFP 2026 on top of
[isabelle_llvm_time](https://github.com/oToToT/isabelle_llvm_time).

The final theorem has the same shape as `Sorting_Results.thy`:

```
llvm_htriple ($prr_cost n m ** graph_assn G gi ** \<up>(wf_input G))
             (prr_impl gi)
             (\<lambda>r. EXS D P. matrices_assn (D,P) r ** graph_assn G gi
                         ** \<up>(D = dist-matrix G \<and> P = min-ID predecessor matrix G))

(\<lambda>(n,m). real (project_all (prr_cost n m))) \<in> O\<^sub>2(\<lambda>(n,m). real n * (real n + real m))
```

## Scope (what is and is not modelled)

| Paper | Formalization |
|---|---|
| Real weights, path-comparison oracle | Non-negative integer weights `nat`, stored as 64-bit; precondition `2 * (sum of weights) < 2^63` rules out overflow |
| Negative weights via reverse Johnson/Bellman–Ford (Sec. 4.2) | Johnson reweighting with Bellman–Ford potentials, signed 64-bit weights (`generic/PRR_Johnson.thy`, `impl/johnson/PRR_Johnson_Impl.thy`) |
| Simple graph | Input precondition: no parallel edges, no self-loops |
| Variants (k-nearest, Bulldoze, Double-Pruned) | Out of scope |

## Abstract mathematics (`PRR_Graph.thy`)

* Distance pairs `δ(s,v) = (dist, hop)` and keys `κ(s,v) = (δ(s,v), v)`,
  lexicographic, with `None` = ∞.
* The shortest-path tree is defined **by recursion on δ** instead of via
  "lexicographically minimal reversed vertex sequence":
  `pred s v = min { p | (p,v)∈E, δ(s,p) + (w(p,v),1) = δ(s,v) }`,
  `succ s v = (if pred s v = s then v else succ s (pred s v))`.
  This is exactly the path the paper's tie-breaking selects, and well-founded
  because every edge adds 1 hop.
* Key lemma (suffix property): `succ s v = u ⟹ v ≠ u ⟹`
  `pred u v = pred s v ∧ δ(s,v) = (w(s,u),1) + δ(u,v)`.
* Lemma 3 (prefix property) in the form: `t` on `π(s,·)`, `κ(v,z) < κ(v,t)`
  ⟹ `κ(s,z) < κ(s,t)`.

## Correctness invariants (`PRR_Abstract.thy`, NREST level)

At every round boundary `r` and for all sources `v`:

1. `L[v]` = the first `min(r, |reach v|)` reachable vertices sorted by `κ(v,·)`;
   `settled[v,w] ⟷ w ∈ set L[v]`.
2. Settled `w`: `D[v,w] = δ(v,w)`, `P[v,w] = pred v w`, `S[v,w] = succ v w`.
3. Unsettled `w`: `(D[v,w],P[v,w]) = min {(δ(v,x)+(w(x,w),1), x) | x settled, (x,w)∈E}`
   (or ∞), and `S[v,w] = (if P[v,w]=v then w else succ v (P[v,w]))`.
4. `C[x,u]` (as a set, distinct list) `= {s | s≠x, settled[s,x], succ s x = u}`.
5. `H[v]` keys strictly decrease bottom→top, distinct vertices, the top is
   unsettled, every recorded key is `≥` the current `(D[v,t],t)`.
6. `ptr[(s,u)] ≤ |L[u]|` and `∀j < ptr. settled[s, L[u]!j]`.

During Report additionally: `D,P,S,L,settled` are frozen, `Q` is distinct,
`u ∈ Q ⟹ H[u]` top key equals the current `(D[u,top],top)`.
Lemmas 2, 3, 5, 6, 7 of the paper then go through as in the paper; Lemma 7
uses invariant 4 plus the suffix property.

## Complexity: ghost-free potential (replaces Lemma 9)

Define the derived "last pushed key"
`lp(u,t) = -∞ if settled[u,t]; key of t in H[u] if present; +∞ otherwise`,
and for `(x,t) ∈ E` the static key `k(u,x,t) = (δ(u,x)+(w(x,t),1), t)`.

`avail(u,x,t) ⟷ k(u,x,t) < lp(u,t) ∨ (lp(u,t) = k(u,x,t) ∧ u ∈ Q ∧ top H[u] = t)`

Facts (all checked empirically by an executable Python model during development; the model has
since been replaced by the C++20 reference in `cpp/include/prr/reference.hpp`):

* `avail` only shrinks: pushes lower `lp`, settling sets it to `-∞`, and a
  `Q`-pop of `u` falsifies the second disjunct.
* When `u` is popped with top `t`, `x = P[u,t]`, the pair `(u,x,t)` is
  available, and becomes unavailable — this is Lemma 9 without ghost state.

Potential (with suitable constants `c`):

```
Φ =  c · Σ_s Σ_{x unsettled from s} (1 + deg⁺ x)        -- Settle + Relax, C growth
   + Σ_u Σ_{(x,t)∈E, avail(u,x,t)} (1 + |C[x,u]|)       -- Additional Report scans
   + c · Σ_{e=(s,u)} (n - ptr[e])                        -- pointer advances
   + c · (remaining rounds) · (1 + n + m)                -- per-round scans
   + c · Σ_s |H[s]|                                      -- future pops/removals
```

`Φ_init ≤ c'·n(n+m)`; every loop body's cost is paid by the drop of `Φ`
(`Settle(s,x)` appending `s` to `C[x,u]` raises the second sum by at most
`deg⁺ x`, which is prepaid by the first). This plugs directly into the
`monadic_WHILEIET` rules of NREST, where the potential is the `E` argument.

## Refinement to LLVM (`PRR_Impl.thy`)

All structures are flat arrays, so the space bound O(n²+m) is also evident:

* `D` as two `n·n` arrays (dist: 64-bit, hop: 64-bit; ∞ = hop sentinel),
  `P`, `S`, `settled` as `n·n` arrays.
* `L[s]`: `n·n` array + length array.
* `H[s]` (deletable stack): per-source doubly linked list in `n·n` arrays
  `next/prev/in`, plus recorded keys `n·n`, plus top array `n`.
* `C[x,u]`: since each `(x,s)` is appended at most once, store
  `head[x,u]` (`n·n`) and `nextC[x,s]` (`n·n`) — an intrusive linked list.
* `Q`: array stack of size `n` + `inQ` bitmap.
* Graph: edge arrays `src, dst, w` (length `m`) and CSR out-adjacency.

Sepref with the IICF array/time setup generates LLVM; `export_llvm` writes
`code/prr.ll` and a C header; the C++20 binding in `cpp/` wraps it, and `make run`
runs a small CLI that reads a graph and prints the matrices.

## Status

* [x] Paper read; proof gaps identified and closed on paper (above).
* [x] Executable model of Algorithms 3–4 checking every invariant above, Lemma 8,
      Lemma 9 and the potential on random graphs (Python, used before the proof;
      removed once the proof was done).
* [x] Isabelle2026 + AFP 2026 installed, the needed part of Isabelle/LLVM with Time
      built as session `PRR_LLVM_Base`.
* [x] `generic/PRR_Graph.thy`, `generic/PRR_Abstract.thy`, `PRR_State.thy`, `impl/` — all checked,
      no `sorry`; final triple `prr_impl_correct` in `impl/main/PRR_Main.thy`.
* [x] LLVM export (`code/prr.ll`) + C++20 binding, CLI, standalone tests against C++20
      references, and benchmark (`make run` / `make test` / `make bench`).
* [x] Weight type generalised: `generic/PRR_Graph.thy` and `generic/PRR_Abstract.thy` are
      parametric in `'w::weight` (δ defined by a minimum over simple walks instead of
      `LEAST`); `generic/PRR_Algorithm.thy` gives the whole algorithm with weight-operation
      counters (`prr_correct`, `prr_weight_ops`); the implementation is the `nat` instance.
* [x] Negative weights (Johnson reweighting, Section 4.2): `generic/PRR_Johnson.thy` (Bellman–Ford
      potentials from a virtual source, negative-cycle detection, distance pairs under
      reweighting, `johnson_None`/`johnson_Some` for every ordered group) and
      `impl/johnson/PRR_Johnson_Impl.thy` (LLVM function `prr_johnson`, final triple
      `johnson_impl_correct`, cost `3100·(n+1)·(n+m+1)`).

Deviations from the plan above: the implementation uses one flat memory array with a
header of region base addresses (`PRR_State.thy`) instead of separate arrays, and the
final triple states the distance matrix; the predecessor matrix is proved correct
(`final_correct`) but not exported in the triple.
