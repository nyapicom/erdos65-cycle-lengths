module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős Problem 65 (i): the reciprocal sum of cycle lengths is `≫ log k`

Gyárfás, Komlós and Szemerédi (*On the distribution of cycle lengths in graphs*, J. Graph Theory 8
(1984), 441–462, Theorem 4′) proved that there are constants `c > 0` and `b` such that every graph
with `n > 0` vertices and `kn` edges, `k ≥ b`, satisfies `∑ 1/a ≥ c log k`, the sum taken over the
distinct lengths `a` of its cycles (erdosproblems.com/65).

The statement is `Erdos65.erdos_65.parts.i` of google-deepmind/formal-conjectures, with that
repository's `SimpleGraph.cycleLengths` repeated below so that it depends on Mathlib only.
-/

@[expose] public section

namespace SimpleGraph

/-- `G.cycleLengths` is the set of lengths of the cycles in `G`. -/
def cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

end SimpleGraph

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
  sorry

end Erdos65GKS
