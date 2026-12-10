module

public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Cycle lengths

The definition used by the advertised statement in `Challenge.lean`, repeated here so that the
proof development can use it. It agrees verbatim with the one in `Challenge.lean` (Comparator
checks this) and with `SimpleGraph.cycleLengths` of google-deepmind/formal-conjectures
(`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Circumference.lean`).
-/

@[expose] public section

namespace SimpleGraph

/-- `G.cycleLengths` is the set of lengths of the cycles in `G`. -/
def cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

end SimpleGraph
