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
  subgraphs, paths and BFS layers, and estimates for reciprocal sums over intervals.
- `Erdos65GKS/GKS.lean`: the paper's Sections 2–5 (rooted trees, maximal binary ¾-trees and
  Theorem 1, Corollary 1, Lemmas 1–4, Proposition 1, Theorem 2, Corollaries 3 and 4, Theorem 3,
  and the iteration of Theorem 4).
- `comparator.json`: the declarations that `lake comparator` checks between Challenge and Solution.
- `formalization.yaml`: provenance, sources, automation and fidelity notes.

## Proof outline

The argument follows the paper; numbers below are its theorem numbers. `δ(G)` is the minimum
degree and `p(G, ε)` the least order of a longest path over nonempty subgraphs of `G` with minimum
degree at least `ε δ(G)` (`gksPathOrder`).

1. **Reduction.** Deleting vertices of degree `< k` one at a time from a graph with `kn` edges
   leaves a nonempty induced subgraph of minimum degree `≥ k` (`density_to_minDegree`); its cycle
   lengths are cycle lengths of the whole graph.
2. **§2, Theorem 1 and Corollary 1.** In a graph of large minimum degree, a maximal binary
   ¾-tree grown by BFS layers gives cycles of all even lengths in a long interval above the order
   of a subgraph, hence a fixed reciprocal contribution `≥ 1/96` above that order
   (`theorem1`, `corollary1_subgraph`).
3. **§3–§4, Lemmas 3–4, Proposition 1, Theorem 2, Corollaries 3–4.** If longest paths are long
   compared with `log² |V|`, crowns and alternating paths give `≥ a₂ log δ(G)`
   (`gks_theorem2`, `gks_corollary3`); otherwise Lemma 4 gives a dense subgraph on few vertices
   (`gks_lemma4`, `gks_corollary4`).
4. **Theorem 3.** Either `∑ 1/a ≥ a₃ log δ(G)`, or there is a subgraph `H` with
   `δ(H) ≥ ε₃ δ(G)` whose order is logarithmically small against `p(G, ε₁)` (`theorem3`).
5. **Theorem 4.** Combining 2 and 4 (`gks_descent_step`) and iterating on subgraphs, the
   contributions on disjoint length bands add up to `c log δ(G)`
   (`reciprocal_cycleLengths_lower_bound`).

Deviations from the paper's write-up (all internal to the proof): explicit constants are chosen
generously (for instance `ε₁ = 1/82944`), maximal choices are replaced by inductions or by
minimizers over finite sets, and the iteration of Theorem 4 is an induction on the number of
vertices.

## Provenance

Written by Claude Opus 5.5 (Anthropic), as an agent in Claude Code, while dogfooding Aquifer,
a store of Lean-verified results for AI provers; the repository is maintained by nyapicom.
See `formalization.yaml` for details. No human has reviewed the proof mathematically; Lean's kernel
checks it, and Comparator checks that the solution proves exactly the statement of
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
