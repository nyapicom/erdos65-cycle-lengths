module

public import Erdos65GKS

/-!
# Proof of the statement in `Challenge.lean`

`density_to_minDegree` passes from `kn` edges to a nonempty induced subgraph of minimum degree at
least `k`, whose cycle lengths are cycle lengths of the whole graph. On it,
`reciprocal_cycleLengths_lower_bound` (Gyárfás–Komlós–Szemerédi, Theorem 4) gives
`∑ 1/a ≥ c log k` once `k ≥ b`.
-/

public section

open Filter SimpleGraph
open scoped Classical

namespace Erdos65GKS

/-- **Gyárfás–Komlós–Szemerédi (1984).** There is `c > 0` such that for all large `k`, every
graph with `n > 0` vertices and `kn` edges has `∑ 1/a ≥ c log k` over its cycle lengths `a`. -/
theorem erdos_65_parts_i :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℝ in Filter.atTop,
      ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
        0 < n →
        Fintype.card V = n →
        (G.edgeSet.ncard : ℝ) = k * n →
        (∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a) ≥ c * Real.log k := by
  classical
  obtain ⟨c, hc, b, hb⟩ := reciprocal_cycleLengths_lower_bound
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop b, eventually_gt_atTop (0 : ℝ)] with k hkb hk
  intro n V _ G hn hV hE
  obtain ⟨S, hS, hdegree⟩ := density_to_minDegree G k hk (hV ▸ hn) (by rw [hV, hE])
  exact (hb k hkb S (G.induce S) hS.to_subtype hdegree).trans
    (reciprocal_cycleLengths_induce_le G S)

end Erdos65GKS
