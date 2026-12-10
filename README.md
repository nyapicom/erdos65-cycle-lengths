# The reciprocal sum of cycle lengths is ≫ log k (Erdős Problem 65, part i)

[![CI](https://github.com/nyapicom/erdos65-cycle-lengths/actions/workflows/ci.yml/badge.svg)](https://github.com/nyapicom/erdos65-cycle-lengths/actions/workflows/ci.yml)

A Lean 4 + Mathlib proof of the theorem of Gyárfás, Komlós and Szemerédi (*On the distribution of
cycle lengths in graphs*, J. Graph Theory 8 (1984), 441–462, Theorem 4′): there is `c > 0` such
that, for all large `k`, every graph with `n > 0` vertices and `kn` edges satisfies

```text
∑ 1/a ≥ c · log k,
```

the sum taken over the distinct lengths `a` of its cycles.

| Lean | Statement | Source |
|---|---|---|
| `Erdos65GKS.erdos_65_parts_i` | the bound above | Gyárfás, Komlós, Szemerédi (1984), Theorem 4′ |

The statement is `erdos_65.parts.i` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/65.lean),
with that repository's `SimpleGraph.cycleLengths` repeated in `Challenge.lean` so that the
statement depends on Mathlib only.

## Files

- `Challenge.lean`: the definition (`SimpleGraph.cycleLengths`) and the statement, with `sorry`.
- `Solution.lean`: the same statement, proved (reduction from edge density to minimum degree).
- `Erdos65GKS/Basic.lean`: the definition, repeated for the proof development.
- `Erdos65GKS/Lemmas.lean`: the minimum-degree core of a graph with many edges, cycles of
  subgraphs, paths and BFS layers, estimates for reciprocal sums over intervals, GKS Lemmas 1
  and 3, Proposition 1 (`AlmostAllEven`), and the strong induction on a finite support used for
  Theorem 4 (`weight_ge_of_finset_descent`).
- `Erdos65GKS/GKS.lean`: the paper's Sections 2–5 (rooted trees, maximal binary ¾-trees and
  Theorem 1, Corollary 1, Lemmas 2 and 4, Theorem 2 (using Lemmas 1 and 3 and Proposition 1 from
  `Lemmas.lean`), Corollaries 3 and 4, Theorem 3, and Theorem 4).
- `comparator.json`: the declarations that `lake comparator` checks between Challenge and Solution.
- `formalization.yaml`: provenance, sources, automation and fidelity notes.

## Proof outline

The argument follows Sections 2–5 of the paper; numbers below are its theorem numbers. `δ(G)` is
the minimum degree and `p(G, ε)` the least order of a longest path over nonempty subgraphs `H` of
`G` with `δ(H) ≥ ε δ(G)` (`gksPathOrder`).

1. **Reduction.** A nonempty vertex set `S` maximizing `e(S) − k|S|` exists (there are finitely
   many sets). Its value is `≥ 0` because the whole vertex set's is, so deleting a vertex of degree
   `< k` would give a nonempty set of larger value. Hence `G[S]` has minimum degree `≥ k` (`density_to_minDegree`); its cycle lengths are cycle lengths
   of `G` (`reciprocal_cycleLengths_induce_le`).
2. **Theorem 1 and Corollary 1.** There is a threshold `M` such that for every graph `G` with
   `δ(G) ≥ 148`, every `ε ≤ 1/82944` and every `m ≥ M` with `2^m + 2 ≤ p(G, ε)`, some `n ≥ m` has at least `n/8` distinct cycle
   lengths of `G`, all at most `4n + 2`; they come from a crown on a binary maximal three-quarter
   tree (`theorem1`, `theorem1_graph`). If a subgraph `H` has `16(|V(H)| + 1) ≤ n`, every cycle
   length of `H` is at most `|V(H)|`, and discarding the lengths at most `|V(H)|` loses at most
   `|V(H)| + 1 ≤ n/16` of the `n/8`. The at least `n/16` remaining lengths are cycle lengths of
   `G` but not of `H`, each with reciprocal at least `1/(4n + 2)`, so they contribute at least `1/96`
   (`reciprocal_ge_of_many_lengths`, `corollary1_subgraph`).
3. **Theorem 2, Proposition 1, Corollary 3; Lemma 4, Corollary 4.** For `ε₂ = 1/373248` and
   `δ(G) ≥ 1500000`, some `h` with `(3/2)^h ≤ |V|` has the cycle lengths containing almost all even
   numbers of `[2h + 2, (p(G, ε₂) − 1)/3]` (`gks_theorem2`); with Proposition 1 this gives
   `∑ 1/a ≥ (1/32) log δ(G)` when `δ(G)` is large and `p(G, ε₂) ≥ 9 log² |V|` (`gks_corollary3`).
   Lemma 4 and Lemma 1 give every graph with `δ ≥ 1` a nonempty subgraph with minimum degree
   `≥ δ/8` and at most twice the order of a longest path (`gks_lemma4`, `gks_corollary4`).
4. **Theorem 3.** For every `M` and large `δ(G)`: either `∑ 1/a ≥ a₃ log δ(G)`, or a subgraph `H`
   has `δ(H) ≥ ε₃ δ(G)` and `2^(16(|V(H)| + 1) + M) + 2 ≤ p(G, 1/82944)` (`theorem3`). The proof
   takes the subgraph attaining `p(G, ε)` with `ε = min(ε₂, 1/82944)` (and `ε₃ = (ε/8)³`) and
   shrinks it by Corollary 4, then twice applies
   Corollary 3 or else Corollary 4 to a graph with fewer than `18 log²` of the previous order
   (`exists_small_dense_graph`, `theorem3_step`); the final order is small against
   `p(G, ε) ≤ p(G, 1/82944)` by `theorem3_margin` and `gksPathOrder_mono`.
5. **Theorem 4.** Applying step 2 with `m = 16(|V(H)| + 1) + M` to the `H` of step 4 gives, for
   `δ(G)` large, either `∑ 1/a ≥ c log δ(G)` or a subgraph `H` with `δ(H) ≥ ε₃ δ(G)` whose cycle
   lengths miss lengths of `G` of reciprocal mass `≥ 1/96` (`gks_descent_step`). The cycle-length
   set of `H` is a subset of that of `G` (an injective homomorphism preserves cycles), and a strict
   subset because the missed mass is positive. So strong induction on the number of distinct cycle
   lengths applies (`Lemmas.weight_ge_of_finset_descent`, `reciprocal_cycleLengths_of_descent`):
   each step lowers `log δ` by at most `log(1/ε₃)` and pays for it with `1/96` on lengths not
   counted later, which gives `∑ 1/a ≥ c' log δ(G)` (`reciprocal_cycleLengths_lower_bound`).

Deviations from the paper's write-up (all internal to the proof): explicit constants are chosen
generously (for instance `ε₁ = 1/82944`), maximal choices are replaced by inductions or by
minimizers and maximizers over finite sets, "almost all even numbers" allows one shifted residue
class to be missed (`AlmostAllEven`), and the iteration of Theorem 4 is a strong induction on the
number of distinct cycle lengths.

## Contributions and provenance

- **nyapicom** (human; author and maintainer) designed and directs Aquifer, the tool the agents
  used (a store of Lean-verified results for AI provers, with search, elaboration feedback and an
  axiom audit), and designed and directed the working method under which this proof was produced:
  the rule for choosing the target statement, the loop of planning, delegating sections to
  subagents and checking, and the verification and review steps before submission. nyapicom
  decided to submit this result. nyapicom did not plan the proof or write the Lean code.
- **Agents**, using Aquifer, chose the target by that rule, read the paper, planned the proof,
  wrote all Lean code and checked it: Claude Opus 5.5 (Anthropic) in Claude Code did most of the
  work and assembled the final proof; GPT-6.2-sol (OpenAI) in Codex CLI did part of it on
  2026-12-06 and 2026-12-07 (the first plan, the reduction to minimum degree, the rooted trees,
  three-quarter trees and crowns of Section 2, and the crown joins, cone bounds and binary
  maximal three-quarter trees of Section 3).

See `formalization.yaml` for details. No human has reviewed the proof mathematically; Lean's
kernel checks it, and Comparator checks that the solution proves exactly the statement of
`Challenge.lean` with the standard axioms only.

## Building

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh   # Linux with bubblewrap
```

Lean `v4.36.0`, Mathlib `v4.36.0`. The layout and checks come from
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate). Submission form:
https://submit.palomar-registry.org/

## License

Apache-2.0 (see `LICENSE`).
