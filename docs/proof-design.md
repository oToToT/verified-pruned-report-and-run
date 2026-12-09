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
