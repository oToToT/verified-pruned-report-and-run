# Design of the proof

This note explains how the formalization departs from the paper's presentation
(Kawarabayashi, Kohara, Masuda, arXiv:2612.10885, Algorithms 3–4) and how the pieces fit
together. The README states the theorems; the names below are those of the theories.

## The shortest-path tree (`thys/generic/PRR_Graph.thy`)

The paper selects, among the shortest paths, the one whose reversed vertex sequence is
lexicographically least. The theory instead defines the selected tree by recursion on the
distance pairs `δ s v` (distance, number of edges):

* `parent_candidate s v x`: `(x,v)` is an edge with `δ s v = δ s x ⊕ (w x v, 1)`;
* `tree_parent s v` is the least such `x`;
* `tree_first_hop s v` follows `tree_parent` back towards `s`, which terminates because
  every edge adds one to the number of edges.

This is the path the paper's tie-breaking selects. The two properties the paper's lemmas
use are proved for it:

* the suffix property: if the first hop from `s` to `v` is `u ≠ v`, then the tree path from
  `u` to `v` is the rest of the tree path from `s`, and `δ s v = (w s u, 1) ⊕ δ u v`;
* the prefix property (Lemma 3 of the paper), stated with the keys `κ s v = (δ s v, v)`.

`δ` is a minimum over simple walks, so it exists for every weight type of the class
`weight`, without `LEAST` on the weights.

## The state and its invariants (`thys/generic/PRR_Abstract.thy`)

The record `prr_state` holds the paper's arrays: `distance` (`D`), `parent` (`P`),
`first_hop` (`S`), `settled`, `settled_order` (`L`), `stack` and `stack_key` (`H` with the
key recorded at each push), `sources_via` (`C`), `edge_pointer` (`ptr`) and `queue` (`Q`).
`C[x,u]` is a list to which new sources are added at the front; the paper appends, and the
scan order of `C[x,u]` does not matter.

At the boundary of round `k`, `inv_round k` holds. For every source `v`:

* `inv_settled_order`: `L[v]` is the list of the first `min k |reachable from v|` vertices,
  sorted by `κ v`;
* `inv_distance`: settled vertices have their final `D`, `P`, `S` (`δ`, `tree_parent`,
  `tree_first_hop`); for unsettled ones, `(D, P)` is the least relaxation over the settled
  vertices (`relax_min`);
* `inv_stack`: `H[v]` has distinct vertices with keys strictly decreasing towards the top;

and globally `inv_sources_via` (`C[x,u]` is exactly the set of sources `s ≠ x` that have
settled `x` with first hop `u`), `inv_edge_pointer` (all vertices of `L[u]` before
`ptr[(s,u)]` are settled from `s`) and `inv_outside` (sources `≥ n` keep an empty state).
During the Report phase, `inv_report` adds `inv_queue` and `inv_initial_report`. With
`top_le_target` (the top key of `H[v]` is at most the key of `next_target`, the next vertex
to settle) and `obligation`, they show that after Report the top of every stack is exactly
`next_target` (Lemma 8 of the paper), so Run settles the right vertex. The initialization
gives `inv_round 1` and each round raises `k` by one; `final_correct` concludes from
`inv_round k` with `k ≥ n` that every source has settled exactly its reachable vertices,
with the correct `D` and `P`.

## Running time without ghost state (replaces Lemma 9)

Lemma 9 of the paper charges each scan of `C[x,u]` in Additional Report to a pair
`(u, e)` that is used at most once. The theory makes this a potential on the state alone.
`available st u (x,t)` holds for an edge `(x,t)` while a scan of `C[x,u]` for the target
`t` can still happen: `t` is unsettled from `u`, and either `t` is not on `H[u]`, or the key
of `(x,t)` is below the one recorded for `t`, or it equals it while `u` is in `Q` with `t` on
top. This set only shrinks, and every scan removes the pair it uses.

The potentials are

* `Phi_settle`: `1 + outdeg x` for every unsettled pair `(s, x)` (Settle and Relax, and the
  growth of `C`);
* `Phi_scan`: `1 + |C[x,u]|` for every available `(u, (x,t))` (the scans of Additional
  Report);
* `Phi_stack`: the total size of the stacks (future pops and removals);
* `Phi_pointer`: `n - ptr[e]` for every edge (pointer advances in Initial Report).

The implementation uses `psi = 700·Phi_settle + 400·Phi_scan + 100·Phi_stack +
50·Phi_pointer` (`thys/impl/core/PRR_Loops.thy`). Each phase is specified with the cost
`K + psi(before) − psi(after)`, so the costs telescope over the run, and each round adds
`round_cost = 600·m + 400·n + 100`. `psi` is at most `700·n² + 1150·n·m` initially.
`thys/generic/PRR_Algorithm.thy` makes the same argument for the number of weight
additions and comparisons, for every weight type.

## Memory layout (`thys/impl/memory/PRR_Memory.thy`)

The LLVM code keeps the whole state in one array of 64-bit words. A header of 22 words holds
the base address of each region; `region_get k i mem` reads entry `i` of region `k`.

| Region | Size | Contents |
|---|---|---|
| 0, 1 | `n²` | `D`: distance, number of edges + 1 (0 means ∞) |
| 2, 3, 4 | `n²` | `P`, `S`, settled flag |
| 5 | `n²` | `L[s]` as a row; its length is in region 13 |
| 6, 7, 8 | `n²` | `H[s]` as a doubly linked list: next, previous, membership flag |
| 9, 10 | `n²` | recorded keys of `H`: distance, number of edges + 1 |
| 11, 12 | `n²` | `C[x,u]` as an intrusive linked list: head `[x,u]`, next `[x,s]` |
| 13, 14 | `n` | length of `L[s]`, top of `H[s]` |
| 15, 16, 17 | `n`, `n`, 1 | `Q` as an array stack, membership flag, its length |
| 18, 19, 20 | `n+1`, `m`, `m` | the CSR input: offsets, targets, weights |
| 21 | `m` | `ptr` |

`alpha` reads a `prr_state` out of the array, and `well_formed_memory` states the
invariants of the encoding (linked lists well formed, indices in range, header intact).
Every elementary step on the array is proved to act on `alpha mem` as the corresponding
abstract step, so the invariants above transfer to the LLVM code. The array has
`memory_size n m = 24 + 13n² + 5n + 3m` words, so the space is `O(n² + m)`, and the
result is read directly from regions 0 and 1 (`apsp_out`).

## Signed weights (`thys/impl/apsp/PRR_APSP.thy`)

The exported function `prr_apsp` wraps the PR&R program in Johnson's reweighting:
Bellman–Ford computes a potential `h`, a check decides whether `h` is feasible, and if
it is, PR&R runs on the weights `w x t + h x - h t` and the distances are shifted back.
The algorithmic facts (reweighting preserves distance pairs, `n` rounds of Bellman–Ford
give a feasible potential iff there is no negative cycle) are proved once for every
ordered group in `thys/generic/PRR_Johnson.thy`. The implementation adds two early
exits to Bellman–Ford, and both are proved not to change the result.

* **A pass that changes nothing.** The pass loop records whether some relaxation
  succeeded. If none did, the potential after `r` passes equals the one after `r + 1`
  passes, so it is a fixpoint and equals the potential after `n` passes
  (`rounds_fixpoint`). The loop then jumps to `r = n`. With non-negative weights the zero
  potential is already a fixpoint, so Bellman–Ford costs one pass, `O(m)`.
* **A value below the floor `-2^62`.** Every value Bellman–Ford computes is the length of
  some walk (`bellman_ford_partial_walk`). Without a negative cycle, that walk can be
  replaced by one with at most `n` edges that is no longer (`has_walk_short'`), whose
  length is at least `-n·N` for `N` the magnitude of the most negative weight. The
  precondition makes `n·N < 2^62`, so a candidate below `-2^62` proves a negative cycle
  (`floor_negative_cycle`). The program then stops and reports one, without storing
  the value.

The invariant of a pass (`pass_invariant`) is therefore: the stored potential stays in
`[-2^62, 0]`; if the floor was hit, there is a negative cycle; otherwise the stored
potential is exactly Bellman–Ford's after `r` full passes and `j` relaxations, and it
equals the potential at the start of the pass unless a relaxation succeeded.

Because the stored values never leave `[-2^62, 0]`, no relaxation, check or reweighting
can overflow a signed 64-bit word, whatever the number of passes. The precondition only
has to cover the reweighted graph that PR&R sees. Its weights are at most `P + n·N`,
where `P` is the largest positive weight, so the bound is `(n+1)·(P + n·N) < 2^62`.
Without negative weights this is `(n+1)·P < 2^62`, the precondition of PR&R itself.

## The Section 6 variants (`thys/variants`)

All three variants run on the abstract state of `PRR_Abstract.thy`, with the
invariant of PR&R checked row by row (`inv_row`), because sources now settle at
different speeds.

* **Bulldoze** (`PRR_Bulldoze.thy`). A step advances the pointers of the out-edges of
  `s`. If an edge is NotFound (`edge_blocked`) the source stops. Otherwise it settles the
  Found candidate with the least `(D, v)`. `bulldoze_choice_next_target` is the paper's
  argument that this is the target. The phase and the outer loop are stated for any step
  that meets `step_spec`, with termination measured by `remaining`. Report runs for the
  sources `A` with the fewest settled vertices, and its proof needs only `report_set A`.
* **Double-Pruned** (`PRR_Double_Pruned.thy`). Settle relaxes nothing (`settle_dp`).
  Report relaxes the edge it reports (`try_dp`, `deliver_dp`), with a cache per edge. A
  tentative entry need not be the best relaxation from the settled vertices any more, only
  some relaxation from one (`inv_distance_dp`). This is still an upper bound on the exact
  key (`distance_dp_lower`). Queued sources keep their stack top equal to `(D, P)`
  (`inv_queue_dp`), which is why the key includes the predecessor.
* **Bull+DP** (`PRR_Bulldoze_Double_Pruned.thy`). The Bulldoze step first relaxes the
  edge behind each Found candidate (`guarded_relax_dp`), without Offer. The edge to the
  first hop of the target makes the target exact (`guarded_relax_target`), and later
  relaxations keep it exact (`relax_keeps_exact`). The step then meets the same
  `step_spec`, so the Bulldoze Phase and the loop are reused unchanged.

## Bulldoze in LLVM (`thys/impl/variants/PRR_Bulldoze_Impl.thy`)

The LLVM Bulldoze reuses the memory array and the elementary steps of PR&R unchanged.
The finished flags are a second array of `n` words, and a step returns Settled, Blocked
or Finished as 0, 1 or 2.

* **Which sources report.** The set `A` of the abstract proof (unfinished sources with
  the fewest settled vertices) is not stored. Each round computes the minimum length
  `mu` of the settled lists of the unfinished sources, and `s ∈ A` is checked on the fly
  as `fin[s] = 0 ∧ |L[s]| = mu`. Initial Report checks this once per source and skips the
  out-edges of an inactive source (`initial_report_on_row`).
* **How many rounds.** `mu` grows by at least one every round
  (`bulldoze_round_progress`), so there are at most `n` rounds. Each costs
  `O(n + m)` besides what the potential pays for.
* **The potential.** A Bulldoze step re-reads the pointers of all out-edges of `s`, and a
  blocked step settles nothing. The potential of PR&R is extended by
  `Phi_bull = Σ_s (n − |L[s]|)·deg(s)`, which drops by `deg(s)` whenever `s` settles a
  vertex. A blocked step costs `O(deg(s))` and happens at most once per source per
  round, so the round cost covers it.

The final bound is the one of PR&R, `3000·(n+1)·(n+m+1)` for the core and
`3100·(n+1)·(n+m+1)` with the signed-weight wrapper (`bull_apsp_impl_correct` in
`thys/impl/export/PRR_Export.thy`).

## Double-Pruned in LLVM (`thys/impl/variants/PRR_Double_Pruned_Impl.thy`)

The memory array of PR&R is kept. The extra state is two arrays: the predecessor `P`
stored with each stack entry (`n²` words) and the cache of each edge (`m` words, `x·n+t+1`
for `(x,t)`, 0 for none). `beta` maps the three arrays to the abstract `dp_state`.

* **Edge weights in Report.** Try relaxes the edge `(x,t)` behind a candidate, but Report
  only knows the vertices. The weight is recovered as `D[u,t] − D[u,x]`, which the
  invariants make exact (`deliver_weight`).
* **Report for any source set.** The Report programs take a flag (all sources) or the
  finished flags and a length (the active sources of Bulldoze), so Bull+DP can reuse them.
  As in Bulldoze, Initial Report checks a source once and skips its out-edges if it is
  inactive.
* **The potential.** `psiD = 800·Φ_settle + 650·Φ_scan + 100·Φ_stack + 40·Φ_pointer`, with
  the Double-Pruned `Φ_scan` (its availability includes the predecessor). Settling without
  relaxations still pays for the new scans it makes possible (`Phi_scan_dp_settle_dp`).

The bound is the same as for PR&R (`dp_impl_correct`, `dp_apsp_impl_correct`).

## Bull+DP in LLVM (`thys/impl/bdp/PRR_Bulldoze_Double_Pruned_Impl.thy`)

Bull+DP combines the two implementations above: the arrays of Double-Pruned, the finished
flags of Bulldoze, the Bulldoze Phase with deferred relaxations, and the Double-Pruned
Report for the active sources.

* **One pass per step.** The abstract step advances all pointers, then relaxes the edge
  behind every Found candidate (`guarded_relax_dp`), then compares the candidates on the
  relaxed distances. The code does all three for one edge before it moves on to the next.
  The result is the same for two reasons:
  * The relaxation of an edge reads only that edge's pointer, so the later edges may still
    have their old pointers (`guarded_relax_with_ptr`).
  * A relaxation lowers only the entry of its own candidate (`guarded_relax_entry`), and
    that candidate is compared right after it. The running minimum therefore stays the
    minimum over the relaxed distances (`acc_ok_step`).
* **The Run invariant and the progress of a round** were lifted out of the abstract proof
  (`run_inv_bdp`, `report_run_dp_progress`), as they had been for Bulldoze.
* **The potential.** `psiBD = psiD + 460·Phi_bull`. The pass costs at most 433 per out-edge,
  which `Phi_bull` pays for when a step settles a vertex.

The constant is larger: `3500·(n+1)·(n+m+1)` for the core and `3600·(n+1)·(n+m+1)` with the
signed-weight wrapper (`bdp_impl_correct`, `bdp_apsp_impl_correct`). It cannot reach 3000
with these weights: the `n·m` terms add up to about 3220 (1950 from the initial potential,
1270 per round).
