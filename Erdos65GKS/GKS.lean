module

public import Erdos65GKS.Lemmas
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# A logarithmic lower bound for the reciprocal sum of distinct cycle lengths

Proof following Gyárfás–Komlós–Szemerédi (1984), §§2–5, Theorem 4′.

`Solution.lean` first passes to a nonempty induced subgraph of minimum degree at least the
edge density (`density_to_minDegree`, a vertex set maximizing `e(S) - k |S|`).
For a graph `G` of large minimum degree `d`, with the longest-path parameter `p(G, ε)`
(`gksPathOrder`):

* Theorem 1 (`theorem1_graph`): past a fixed threshold `M`, a binary maximal three-quarter tree
  and its crown give, whenever `δ(G) ≥ 148`, `m ≥ M` and `2 ^ m + 2 ≤ p(G, 1/82944)`, for some
  `n ≥ m` at least `n / 8` distinct cycle lengths, all at
  most `4 n + 2`.
* Corollary 1 (`corollary1_subgraph`): if a subgraph `H` has `16 (|V(H)| + 1) ≤ n`, the lengths
  above `|V(H)|` (at least `n / 16` of them) are not cycle lengths of `H` and have reciprocal sum
  at least `1 / 96`.
* Theorem 3 (`theorem3`, via Theorem 2, Proposition 1, Corollary 3, Lemma 4 and Corollary 4):
  either the reciprocal sum is at least `a₃ log d`, or a subgraph `H` has minimum degree at least
  `ε₃ d` and `2 ^ (16 (|V(H)| + 1) + M) + 2 ≤ p(G, 1/82944)`.
* `gks_descent_step` combines the two: either `c log d`, or a subgraph `H` keeping `ε₃ d` of the
  degree whose missed cycle lengths carry mass at least `1 / 96`.
* Theorem 4 (`reciprocal_cycleLengths_lower_bound`): strong induction on the number of distinct
  cycle lengths (`reciprocal_cycleLengths_of_descent`, `Lemmas.weight_ge_of_finset_descent`).
  The cycle lengths of `H` are a subset of those of `G` (injective homomorphism), and a strict
  subset since the missed mass is positive. Each step loses at most `log (1 / ε₃)` of `log d` and
  gains `1 / 96` on lengths disjoint from all later ones, which yields `Ω(log d)`.
-/

@[expose] public section

open Filter SimpleGraph
open scoped Classical

namespace Erdos65GKS

/-- Pruning vertices of degree below the edge density leaves a nonempty induced core. -/
lemma density_to_minDegree {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℝ) (_hk : 0 < k) (hV : 0 < Fintype.card V)
    (hE : k * Fintype.card V ≤ (G.edgeSet.ncard : ℝ)) :
    ∃ S : Set V, S.Nonempty ∧ k ≤ ((G.induce S).minDegree : ℝ) := by
  exact Lemmas.density_to_minDegree G k hV hE

/-- An induced subgraph realizes only cycle lengths already realized in the original graph. -/
lemma cycleLengths_induce_subset {V : Type} (G : SimpleGraph V) (S : Set V) :
    (G.induce S).cycleLengths ⊆ G.cycleLengths := by
  exact Lemmas.cycleLengths_induce_subset G S

/-- The number of vertices in a longest simple path, with value zero for an empty graph. -/
noncomputable def longestPathOrder {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ p.length + 1 = n}

/-- The GKS parameter: minimize longest-path order over nonempty subgraphs of the given
relative minimum degree. This uses arbitrary subgraphs, since edges may be discarded. -/
noncomputable def gksPathOrder {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) : ℕ :=
  sInf {n | ∃ H : G.Subgraph, H.verts.Nonempty ∧
    ε * (G.minDegree : ℝ) ≤ (H.coe.minDegree : ℝ) ∧ longestPathOrder H.coe = n}

/-- Every simple path has at most as many vertices as the longest simple path. -/
lemma path_order_le_longestPathOrder {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.length + 1 ≤ longestPathOrder G := by
  unfold longestPathOrder
  apply le_csSup
  · refine ⟨Nat.card V, ?_⟩
    rintro _ ⟨x, y, q, hq, rfl⟩
    exact hq.length_lt_natCard
  · exact ⟨u, v, p, hp, rfl⟩

/-- A finite nonempty graph has a simple path attaining its longest-path order. -/
lemma longestPathOrder_attained {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ p.length + 1 = longestPathOrder G := by
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  refine ⟨u, v, p, hp, le_antisymm (path_order_le_longestPathOrder hp) ?_⟩
  unfold longestPathOrder
  apply csSup_le
  · exact ⟨p.length + 1, u, v, p, hp, rfl⟩
  · rintro _ ⟨x, y, q, hq, rfl⟩
    exact Nat.succ_le_succ (hmax x y q hq)

/-- Any eligible subgraph bounds the relative longest-path parameter from above. -/
lemma gksPathOrder_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ε : ℝ} (H : G.Subgraph) (hH : H.verts.Nonempty)
    (hdeg : ε * (G.minDegree : ℝ) ≤ (H.coe.minDegree : ℝ)) :
    gksPathOrder G ε ≤ longestPathOrder H.coe := by
  exact Nat.sInf_le ⟨H, hH, hdeg, rfl⟩

/-- If an eligible subgraph exists, the minimum in the GKS path parameter is attained. -/
lemma gksPathOrder_attained {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ε : ℝ} (H : G.Subgraph) (hH : H.verts.Nonempty)
    (hdeg : ε * (G.minDegree : ℝ) ≤ (H.coe.minDegree : ℝ)) :
    ∃ K : G.Subgraph, K.verts.Nonempty ∧
      ε * (G.minDegree : ℝ) ≤ (K.coe.minDegree : ℝ) ∧
      longestPathOrder K.coe = gksPathOrder G ε := by
  change _ ∈ {n | ∃ K : G.Subgraph, K.verts.Nonempty ∧
    ε * (G.minDegree : ℝ) ≤ (K.coe.minDegree : ℝ) ∧ longestPathOrder K.coe = n}
  apply Nat.sInf_mem
  exact ⟨longestPathOrder H.coe, H, hH, hdeg, rfl⟩

/-- A rooted tree contained in the ambient graph. The tree need not be induced. -/
structure GksRootedTree {V : Type*} (G : SimpleGraph V) where
  graph : G.Subgraph
  isTree : graph.coe.IsTree
  root : graph.verts

namespace GksRootedTree

variable {V : Type*} {G : SimpleGraph V} (T : GksRootedTree G)

/-- Depth is measured in the tree, even when the ambient graph has shortcuts. -/
noncomputable def depth (v : T.graph.verts) : ℕ :=
  T.graph.coe.dist T.root v

/-- The vertices at a given distance from the root. -/
def level (i : ℕ) : Set T.graph.verts := {v | T.depth v = i}

/-- The greatest depth attained by a vertex of the tree. -/
noncomputable def height : ℕ := sSup (Set.range T.depth)

/-- The last level of the tree, as a set of ambient vertices. -/
noncomputable def top : Set V := Subtype.val '' T.level T.height

/-- The children of a vertex are its tree neighbors at the next level. -/
def children (v : T.graph.verts) : Set T.graph.verts :=
  {w | T.graph.coe.Adj v w ∧ T.depth w = T.depth v + 1}

/-- The cone of a vertex consists of descendants, including the vertex itself. -/
def cone (v : T.graph.verts) : Set T.graph.verts :=
  {w | ∃ p : T.graph.coe.Walk T.root w, p.IsPath ∧ v ∈ p.support}

/-- Cone height is measured relative to the cone's own root. -/
noncomputable def coneHeight (v : T.graph.verts) : ℕ :=
  sSup {n | ∃ w ∈ T.cone v, T.depth w - T.depth v = n}

/-- Section 2 measures cone distance by the least height of a common cone. -/
noncomputable def coneDistance (v w : T.graph.verts) : ℕ :=
  sInf {n | ∃ u : T.graph.verts, v ∈ T.cone u ∧ w ∈ T.cone u ∧ T.coneHeight u = n}

/-- A crown join is a crown edge or a two-edge path through a vertex outside the tree. -/
def IsJoin (F : G.Subgraph) (x t : T.graph.verts) : Prop :=
  x ≠ t ∧ (F.Adj x.val t.val ∨
    ∃ y ∉ T.graph.verts, F.Adj x.val y ∧ F.Adj y t.val)

/-- The marked top vertices admitting a join of the specified cone distance. -/
def topWithNeighbor (F : G.Subgraph) (n : ℕ) : Set V :=
  {x | x ∈ F.verts ∧ x ∈ T.top ∧
    ∃ v t : T.graph.verts, v.val = x ∧ T.IsJoin F v t ∧ T.coneDistance v t = n}

/-- Reversing the edges of a crown join gives a join in the other direction. -/
lemma isJoin_symm {F : G.Subgraph} {x t : T.graph.verts}
    (h : T.IsJoin F x t) : T.IsJoin F t x := by
  obtain ⟨hne, hedge | ⟨y, hy, hxy, hyt⟩⟩ := h
  · exact ⟨hne.symm, Or.inl hedge.symm⟩
  · exact ⟨hne.symm, Or.inr ⟨y, hy, hyt.symm, hxy.symm⟩⟩

/-- An out-of-tree join in a crown can only terminate at the top level. -/
lemma mem_top_of_outside_adj {F : G.Subgraph}
    (hF : ∀ v w, F.Adj v w → v ∈ T.top ∨ w ∈ T.top)
    {y t : V} (hy : y ∉ T.graph.verts) (hyt : F.Adj y t) : t ∈ T.top := by
  rcases hF y t hyt with hyTop | ht
  · obtain ⟨v, _, rfl⟩ := hyTop
    exact (hy v.property).elim
  · exact ht

/-- The height of any common cone bounds the cone distance of the two vertices. -/
lemma coneDistance_le_coneHeight {u v w : T.graph.verts}
    (hv : v ∈ T.cone u) (hw : w ∈ T.cone u) :
    T.coneDistance v w ≤ T.coneHeight u := by
  unfold coneDistance
  exact csInf_le (OrderBot.bddBelow _) ⟨u, hv, hw, rfl⟩

/-- Cone distance is symmetric because the same cones contain both vertices. -/
lemma coneDistance_comm (v w : T.graph.verts) :
    T.coneDistance v w = T.coneDistance w v := by
  unfold coneDistance
  congr 1
  ext n
  exact ⟨fun ⟨u, hv, hw, hn⟩ => ⟨u, hw, hv, hn⟩,
    fun ⟨u, hw, hv, hn⟩ => ⟨u, hv, hw, hn⟩⟩

/-- In a three-quarter tree, at least three quarters of the vertices on every nonterminal level branch. -/
def IsThreeQuarterTree : Prop :=
  0 < T.height ∧ ∀ i < T.height,
    3 * (T.level i).ncard ≤ 4 * {v ∈ T.level i | 2 ≤ (T.children v).ncard}.ncard

/-- In a binary tree, a vertex has at most two children. -/
def IsBinary : Prop := ∀ v, (T.children v).ncard ≤ 2

/-- A saturated tree contains all ambient vertices out to its height, with the same levels.
Reachability excludes vertices in other connected components from the zero level. -/
def IsSaturated : Prop :=
  ∀ i ≤ T.height, Subtype.val '' T.level i =
    {v | G.Reachable T.root.val v ∧ G.dist T.root.val v = i}

/-- An extension by one level keeps the root and all old edges and adds edges only
between the old top and new vertices. -/
def ExtendsOneLevel (U : GksRootedTree G) : Prop :=
  T.root.val = U.root.val ∧ T.graph ≤ U.graph ∧ U.height = T.height + 1 ∧
    ∀ v w, U.graph.Adj v w → ¬T.graph.Adj v w →
      (v ∈ T.top ∧ w ∉ T.graph.verts) ∨ (w ∈ T.top ∧ v ∉ T.graph.verts)

/-- Maximality in Section 2 forbids a one-level extension that is again a three-quarter tree. -/
def IsMaximalThreeQuarterTree : Prop :=
  T.IsThreeQuarterTree ∧ ∀ U, T.ExtendsOneLevel U → ¬U.IsThreeQuarterTree

/-- The root is the sole vertex at level zero. -/
lemma level_zero : T.level 0 = {T.root} := by
  ext v
  exact T.isTree.connected.dist_eq_zero_iff.trans eq_comm

/-- The cone rooted at the root contains the entire tree. -/
lemma cone_root : T.cone T.root = Set.univ := by
  ext v
  obtain ⟨p, hp, _⟩ := T.isTree.existsUnique_path T.root v
  exact iff_true_intro ⟨p, hp, p.start_mem_support⟩

/-- A vertex of a finite tree cannot lie above its height. -/
lemma depth_le_height [Finite V] (v : T.graph.verts) :
    T.depth v ≤ T.height := by
  exact le_csSup (Finite.bddAbove_range T.depth) ⟨v, rfl⟩

/-- Every cone has height at most the remaining depth above its root. -/
lemma coneHeight_le [Finite V] (u : T.graph.verts) :
    T.coneHeight u ≤ T.height - T.depth u := by
  unfold coneHeight
  apply csSup_le
  · obtain ⟨p, hp, _⟩ := T.isTree.existsUnique_path T.root u
    exact ⟨0, u, ⟨p, hp, p.end_mem_support⟩, Nat.sub_self _⟩
  · rintro _ ⟨v, _, rfl⟩
    exact Nat.sub_le_sub_right (T.depth_le_height v) _

/-- Some common cone realizes the cone distance, since the root cone contains both vertices. -/
lemma exists_coneHeight_eq_coneDistance (v w : T.graph.verts) :
    ∃ u, v ∈ T.cone u ∧ w ∈ T.cone u ∧ T.coneHeight u = T.coneDistance v w := by
  let heights : Set ℕ := {n | ∃ u, v ∈ T.cone u ∧ w ∈ T.cone u ∧ T.coneHeight u = n}
  have hn : heights.Nonempty :=
    ⟨T.coneHeight T.root, T.root, by simp [T.cone_root], by simp [T.cone_root], rfl⟩
  exact Nat.sInf_mem hn

/-- The top level of a finite rooted tree contains a vertex. -/
lemma top_nonempty [Finite V] : T.top.Nonempty := by
  have h : (Set.range T.depth).Nonempty := ⟨T.depth T.root, T.root, rfl⟩
  obtain ⟨v, hv⟩ := Nat.sSup_mem h (Finite.bddAbove_range T.depth)
  exact ⟨v.val, v, hv, rfl⟩

/-- A vertex of a rooted tree has at most one neighbor at the previous level. -/
lemma eq_of_mem_children {u v w : T.graph.verts}
    (hu : w ∈ T.children u) (hv : w ∈ T.children v) : u = v := by
  change T.graph.coe.Adj u w ∧ T.depth w = T.depth u + 1 at hu
  change T.graph.coe.Adj v w ∧ T.depth w = T.depth v + 1 at hv
  obtain ⟨p, hp⟩ := T.isTree.connected.exists_walk_length_eq_dist u T.root
  obtain ⟨q, hq⟩ := T.isTree.connected.exists_walk_length_eq_dist v T.root
  have hpu : (Walk.cons hu.1.symm p).IsPath := by
    apply Walk.isPath_of_length_eq_dist
    rw [Walk.length_cons, hp, SimpleGraph.dist_comm (u := u),
      SimpleGraph.dist_comm (u := w)]
    exact hu.2.symm
  have hqv : (Walk.cons hv.1.symm q).IsPath := by
    apply Walk.isPath_of_length_eq_dist
    rw [Walk.length_cons, hq, SimpleGraph.dist_comm (u := v),
      SimpleGraph.dist_comm (u := w)]
    exact hv.2.symm
  obtain ⟨r, _, hr⟩ := T.isTree.existsUnique_path w T.root
  simpa only [Walk.snd_cons] using congrArg Walk.snd ((hr _ hpu).trans (hr _ hqv).symm)

/-- Every path from the root in a tree is a shortest walk. -/
lemma path_length_eq_depth {v : T.graph.verts} {p : T.graph.coe.Walk T.root v}
    (hp : p.IsPath) : p.length = T.depth v := by
  obtain ⟨q, hq⟩ := T.isTree.connected.exists_walk_length_eq_dist T.root v
  obtain ⟨r, _, hr⟩ := T.isTree.existsUnique_path T.root v
  exact congrArg Walk.length ((hr p hp).trans (hr q (q.isPath_of_length_eq_dist hq)).symm)
    |>.trans hq

/-- The index of a vertex on a root path is its depth. -/
lemma depth_getVert {v : T.graph.verts} {p : T.graph.coe.Walk T.root v}
    (hp : p.IsPath) {i : ℕ} (hi : i ≤ p.length) : T.depth (p.getVert i) = i := by
  rw [← T.path_length_eq_depth (hp.take i), Walk.take_length, min_eq_left hi]

/-- A vertex on a root path occurs at exactly its tree depth. -/
lemma mem_support_iff_depth_getVert {u v : T.graph.verts}
    {p : T.graph.coe.Walk T.root v} (hp : p.IsPath) :
    u ∈ p.support ↔ T.depth u ≤ p.length ∧ p.getVert (T.depth u) = u := by
  constructor
  · intro hu
    obtain ⟨i, hi, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hu
    have hd := T.depth_getVert hp hle
    rw [hi] at hd
    exact ⟨hd.trans_le hle, hd ▸ hi⟩
  · rintro ⟨_, hu⟩
    rw [← hu]
    exact p.getVert_mem_support _

/-- A cone at depth at least that of another cone with a common vertex lies inside it. -/
lemma cone_subset_of_common {u v w : T.graph.verts} (hu : w ∈ T.cone u)
    (hv : w ∈ T.cone v) (hd : T.depth u ≤ T.depth v) : T.cone v ⊆ T.cone u := by
  classical
  obtain ⟨p, hp, hup⟩ := hu
  obtain ⟨p', hp', hvp'⟩ := hv
  obtain ⟨r, _, hr⟩ := T.isTree.existsUnique_path T.root w
  have heq := (hr p' hp').trans (hr p hp).symm
  subst p'
  intro x hx
  obtain ⟨q, hq, hvq⟩ := hx
  obtain ⟨t, _, ht⟩ := T.isTree.existsUnique_path T.root v
  have hprefix := (ht _ (hp.takeUntil hvp')).trans (ht _ (hq.takeUntil hvq)).symm
  have hindex : T.depth u ≤ (p.takeUntil v hvp').length := by
    rw [T.path_length_eq_depth (hp.takeUntil hvp')]
    exact hd
  have hget : (p.takeUntil v hvp').getVert (T.depth u) = u :=
    (Walk.getVert_takeUntil hvp' hindex).trans ((T.mem_support_iff_depth_getVert hp).mp hup).2
  rw [hprefix] at hget hindex
  refine ⟨q, hq, ?_⟩
  have huq := (Walk.getVert_takeUntil hvq hindex).symm.trans hget
  exact huq ▸ q.getVert_mem_support (T.depth u)

/-- In a binary tree each level of a cone has at most two to the power of its relative depth
vertices. This bounds the marked vertices that can be confined to a small cone. -/
lemma cone_level_ncard_le [Finite V] (hT : T.IsBinary) (u : T.graph.verts) (i : ℕ) :
    (T.cone u ∩ T.level (T.depth u + i)).ncard ≤ 2 ^ i := by
  classical
  let layer (j : ℕ) := (T.cone u ∩ T.level (T.depth u + j)).toFinite.toFinset
  let kids (v : T.graph.verts) := (T.children v).toFinite.toFinset
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  change (layer i).card ≤ 2 ^ i
  induction i with
  | zero =>
      have hsubset : layer 0 ⊆ {u} := by
        intro w hw
        have hw' : w ∈ T.cone u ∩ T.level (T.depth u + 0) := by simpa [layer] using hw
        obtain ⟨p, hp, hu⟩ := hw'.1
        have hd : T.depth w = T.depth u := by simpa [level] using hw'.2
        have hget := ((T.mem_support_iff_depth_getVert hp).mp hu).2
        rw [← hd, ← T.path_length_eq_depth hp, Walk.getVert_length] at hget
        simpa using hget
      simpa using Finset.card_le_card hsubset
  | succ i ih =>
      have hsubset : layer (i + 1) ⊆ (layer i).biUnion kids := by
        intro w hw
        have hw' : w ∈ T.cone u ∩ T.level (T.depth u + (i + 1)) := by
          simpa [layer] using hw
        obtain ⟨p, hp, hu⟩ := hw'.1
        have hlen : p.length = T.depth u + (i + 1) :=
          (T.path_length_eq_depth hp).trans hw'.2
        let j := T.depth u + i
        have hj : j + 1 = p.length := by dsimp [j]; omega
        have hjlt : j < p.length := by omega
        let v := p.getVert j
        have hv : T.depth v = j := T.depth_getVert hp hjlt.le
        have huv : v ∈ T.cone u := by
          refine ⟨p.take j, hp.take j, ?_⟩
          have hle : T.depth u ≤ j := Nat.le_add_right _ _
          have hget := ((T.mem_support_iff_depth_getVert hp).mp hu).2
          have hget' : (p.take j).getVert (T.depth u) = u := by
            rw [Walk.take_getVert, min_eq_right hle, hget]
          exact hget' ▸ (p.take j).getVert_mem_support (T.depth u)
        have hchild : w ∈ T.children v := by
          refine ⟨?_, ?_⟩
          · have h := p.adj_getVert_succ hjlt
            rwa [hj, Walk.getVert_length] at h
          · exact (T.path_length_eq_depth hp).symm.trans (hj.symm.trans (congrArg (· + 1) hv.symm))
        exact Finset.mem_biUnion.mpr ⟨v, by simpa [layer] using
          (show v ∈ T.cone u ∩ T.level (T.depth u + i) from ⟨huv, hv⟩),
          by simpa [kids] using hchild⟩
      calc
        (layer (i + 1)).card ≤ ((layer i).biUnion kids).card := Finset.card_le_card hsubset
        _ ≤ (layer i).card * 2 := Finset.card_biUnion_le_card_mul _ _ _ (fun v _ => by
          simpa only [kids, ← Set.ncard_eq_toFinset_card] using hT v)
        _ ≤ 2 ^ i * 2 := Nat.mul_le_mul_right _ ih
        _ = 2 ^ (i + 1) := (pow_succ _ _).symm

/-- At the last level of the tree a cone has at most two to the power of its height vertices. -/
lemma cone_top_ncard_le [Finite V] (hT : T.IsBinary) (u : T.graph.verts) :
    (Subtype.val '' (T.cone u ∩ T.level T.height)).ncard ≤ 2 ^ T.coneHeight u := by
  rw [Set.ncard_image_of_injective _ Subtype.val_injective]
  by_cases h : (T.cone u ∩ T.level T.height).Nonempty
  · obtain ⟨w, hw⟩ := h
    let k := T.height - T.depth u
    have hk : T.depth u + k = T.height := Nat.add_sub_of_le (T.depth_le_height u)
    have hkHeight : k ≤ T.coneHeight u := by
      unfold coneHeight
      apply le_csSup
      · refine ⟨T.height, ?_⟩
        rintro _ ⟨v, _, rfl⟩
        exact (Nat.sub_le _ _).trans (T.depth_le_height v)
      · exact ⟨w, hw.1, congrArg (· - T.depth u) hw.2⟩
    rw [← hk]
    exact (T.cone_level_ncard_le hT u k).trans (pow_le_pow_right₀ (by decide) hkHeight)
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

/-- The number of vertices on successive levels grows by a factor at least (3/2). -/
lemma level_growth [Finite V] (hT : T.IsThreeQuarterTree) {i : ℕ} (hi : i < T.height) :
    3 * (T.level i).ncard ≤ 2 * (T.level (i + 1)).ncard := by
  classical
  let B : Set T.graph.verts := {v ∈ T.level i | 2 ≤ (T.children v).ncard}
  let b := B.toFinite.toFinset
  let kids (v : T.graph.verts) := (T.children v).toFinite.toFinset
  have hdisjoint : (b : Set T.graph.verts).PairwiseDisjoint kids := by
    intro u _ v _ huv
    refine Finset.disjoint_left.mpr fun w hw hw' => huv ?_
    exact T.eq_of_mem_children (by simpa [kids] using hw) (by simpa [kids] using hw')
  have hsubset : b.biUnion kids ⊆ (T.level (i + 1)).toFinite.toFinset := by
    intro w hw
    obtain ⟨v, hv, hchild⟩ := Finset.mem_biUnion.mp hw
    have hv' : v ∈ B := by simpa [b] using hv
    have hchild' : w ∈ T.children v := by simpa [kids] using hchild
    simpa only [Set.Finite.mem_toFinset] using
      (show w ∈ T.level (i + 1) from hchild'.2.trans (congrArg (· + 1) hv'.1))
  have hsum : 2 * B.ncard ≤ (T.level (i + 1)).ncard := by
    calc
      2 * B.ncard = ∑ v ∈ b, 2 := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm, Set.ncard_eq_toFinset_card B B.toFinite]
      _ ≤ ∑ v ∈ b, (kids v).card := by
        apply Finset.sum_le_sum
        intro v hv
        have hv' : v ∈ B := by simpa [b] using hv
        rw [← Set.ncard_eq_toFinset_card (T.children v) (T.children v).toFinite]
        exact hv'.2
      _ = (b.biUnion kids).card := (Finset.card_biUnion hdisjoint).symm
      _ ≤ (T.level (i + 1)).ncard := by
        rw [Set.ncard_eq_toFinset_card (T.level (i + 1)) (T.level (i + 1)).toFinite]
        exact Finset.card_le_card hsubset
  have hbranch := hT.2 i hi
  change 3 * (T.level i).ncard ≤ 4 * B.ncard at hbranch
  omega

/-- The exponential level bound, with denominators cleared as in Section 2. -/
lemma level_growth_exp [Finite V] (hT : T.IsThreeQuarterTree) {i : ℕ} (hi : i ≤ T.height) :
    3 ^ i ≤ 2 ^ i * (T.level i).ncard := by
  induction i with
  | zero => simp [T.level_zero]
  | succ i ih =>
      calc
        3 ^ (i + 1) = 3 ^ i * 3 := pow_succ _ _
        _ ≤ (2 ^ i * (T.level i).ncard) * 3 :=
          Nat.mul_le_mul_right 3 (ih (Nat.le_of_succ_le hi))
        _ ≤ 2 ^ (i + 1) * (T.level (i + 1)).ncard := by
          rw [pow_succ]
          calc
            _ = 2 ^ i * (3 * (T.level i).ncard) := by ring
            _ ≤ 2 ^ i * (2 * (T.level (i + 1)).ncard) :=
              Nat.mul_le_mul_left _ (T.level_growth hT hi)
            _ = _ := by ring

/-- At any level of a three-quarter tree, the preceding levels together have at
most twice as many vertices as that level. -/
lemma below_level_ncard_le [Finite V] (hT : T.IsThreeQuarterTree) {i : ℕ}
    (hi : i ≤ T.height) :
    {v | T.depth v < i}.ncard ≤ 2 * (T.level i).ncard := by
  induction i with
  | zero => simp
  | succ i ih =>
      have hunion : {v | T.depth v < i + 1} = {v | T.depth v < i} ∪ T.level i := by
        ext v
        change T.depth v < i + 1 ↔ T.depth v < i ∨ T.depth v = i
        omega
      have hbelow := ih (Nat.le_of_succ_le hi)
      have hgrowth := T.level_growth hT hi
      rw [hunion]
      exact (Set.ncard_union_le _ _).trans (by omega)

/-- The top level accounts for at least one third of the vertices of a
three-quarter tree (GKS §2, (4)). -/
lemma verts_ncard_le_top [Finite V] (hT : T.IsThreeQuarterTree) :
    T.graph.verts.ncard ≤ 3 * T.top.ncard := by
  have htop : T.top.ncard = (T.level T.height).ncard :=
    Set.ncard_image_of_injective _ Subtype.val_injective
  have hunion : (Set.univ : Set T.graph.verts) =
      {v | T.depth v < T.height} ∪ T.level T.height := by
    ext v
    change True ↔ T.depth v < T.height ∨ T.depth v = T.height
    exact (iff_true_intro (lt_or_eq_of_le (T.depth_le_height v))).symm
  change Nat.card T.graph.verts ≤ _
  rw [htop, ← Set.ncard_univ, hunion]
  have hbelow := T.below_level_ncard_le hT le_rfl
  exact (Set.ncard_union_le _ _).trans (by omega)

/-- The height of a rooted tree is strictly smaller than the ambient vertex count. -/
lemma height_lt_natCard [Finite V] : T.height < Nat.card V := by
  obtain ⟨_, v, hv, _⟩ := T.top_nonempty
  obtain ⟨p, hp⟩ := T.isTree.connected.exists_walk_length_eq_dist T.root v
  have hpath := (p.isPath_of_length_eq_dist hp).length_lt_natCard
  have hle := Nat.card_le_card_of_injective (f := (Subtype.val : T.graph.verts → V))
    Subtype.val_injective
  change Nat.card T.graph.verts ≤ Nat.card V at hle
  change T.depth v = T.height at hv
  change p.length = T.depth v at hp
  omega

/-- Starting from any three-quarter tree, a highest three-quarter tree at the
same root is maximal under one-level extensions. -/
lemma exists_maximal_same_root [Finite V] (hT : T.IsThreeQuarterTree) :
    ∃ U : GksRootedTree G, U.root.val = T.root.val ∧ T.height ≤ U.height ∧
      U.IsMaximalThreeQuarterTree := by
  let heights : Set ℕ :=
    {h | ∃ U : GksRootedTree G, U.root.val = T.root.val ∧ U.IsThreeQuarterTree ∧ U.height = h}
  have hnonempty : heights.Nonempty := ⟨T.height, T, rfl, hT, rfl⟩
  have hbdd : BddAbove heights := by
    refine ⟨Nat.card V, ?_⟩
    rintro _ ⟨U, _, _, rfl⟩
    exact U.height_lt_natCard.le
  obtain ⟨U, hroot, hthree, hheight⟩ := Nat.sSup_mem hnonempty hbdd
  refine ⟨U, hroot, ?_, hthree, ?_⟩
  · rw [hheight]
    exact le_csSup hbdd ⟨T, rfl, hT, rfl⟩
  · intro W hExt hW
    have hle : W.height ≤ sSup heights :=
      le_csSup hbdd ⟨W, hExt.1.symm.trans hroot, hW, rfl⟩
    rw [← hheight, hExt.2.2.1] at hle
    omega

/-- Add one edge from each fresh vertex to its assigned parent on the top level. -/
def attachGraph (L : Set V) (parent : L → T.top)
    (hadj : ∀ x, G.Adj (parent x).val x.val) : G.Subgraph where
  verts := T.graph.verts ∪ L
  Adj v w := T.graph.Adj v w ∨
    (∃ x : L, (parent x).val = v ∧ x.val = w) ∨
    (∃ x : L, (parent x).val = w ∧ x.val = v)
  adj_sub := by
    rintro v w (h | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · exact T.graph.adj_sub h
    · exact hadj x
    · exact (hadj x).symm
  edge_vert := by
    rintro v w (h | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · exact Or.inl (T.graph.edge_vert h)
    · obtain ⟨y, _, hy⟩ := (parent x).property
      exact Or.inl (hy ▸ y.property)
    · exact Or.inr x.property
  symm := ⟨by
    rintro v w (h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩

/-- The extension contains the old subgraph. -/
lemma le_attachGraph (L : Set V) (parent : L → T.top)
    (hadj : ∀ x, G.Adj (parent x).val x.val) :
    T.graph ≤ T.attachGraph L parent hadj :=
  ⟨Set.subset_union_left, fun _ _ h => Or.inl h⟩

/-- Every edge incident to a fresh vertex leads to its assigned parent. -/
lemma attachGraph_leaf_adj_iff (L : Set V) (parent : L → T.top)
    (hadj : ∀ x, G.Adj (parent x).val x.val)
    (hdisj : Disjoint T.graph.verts L) (x : L) (v : V) :
    (T.attachGraph L parent hadj).Adj x.val v ↔ (parent x).val = v := by
  constructor
  · rintro (h | ⟨y, hy, _⟩ | ⟨y, hy, hxy⟩)
    · exact (Set.disjoint_left.mp hdisj (T.graph.edge_vert h) x.property).elim
    · obtain ⟨z, _, hz⟩ := (parent y).property
      exact (Set.disjoint_left.mp hdisj ((hz.trans hy) ▸ z.property) x.property).elim
    · exact (Subtype.ext hxy : y = x) ▸ hy
  · intro h
    exact Or.inr (Or.inr ⟨x, h, rfl⟩)

/-- Adding a set of fresh leaves with one parent each preserves the tree property. -/
lemma attachGraph_isTree [Finite V] (L : Set V) (parent : L → T.top)
    (hadj : ∀ x, G.Adj (parent x).val x.val)
    (hdisj : Disjoint T.graph.verts L) : (T.attachGraph L parent hadj).coe.IsTree := by
  let U := T.attachGraph L parent hadj
  let includeOld := Subgraph.inclusion (T.le_attachGraph L parent hadj)
  have parentOld (x : L) : (parent x).val ∈ T.graph.verts := by
    obtain ⟨v, _, hv⟩ := (parent x).property
    exact hv ▸ v.property
  have reach (v : U.verts) : U.coe.Reachable (includeOld T.root) v := by
    rcases v.property with hv | hv
    · exact (T.isTree.connected T.root ⟨v.val, hv⟩).map includeOld
    · let x : L := ⟨v.val, hv⟩
      let u : T.graph.verts := ⟨(parent x).val, parentOld x⟩
      have h : U.coe.Adj (includeOld u) v := Or.inr (Or.inl ⟨x, rfl, rfl⟩)
      exact ((T.isTree.connected T.root u).map includeOld).trans h.reachable
  let : Nonempty U.verts := ⟨includeOld T.root⟩
  apply isTree_iff_connected_and_card.mpr
  refine ⟨⟨fun u v => (reach u).symm.trans (reach v)⟩, ?_⟩
  let f (x : L) : Sym2 V := s((parent x).val, x.val)
  have hinj : Function.Injective f := by
    intro x y h
    rcases Sym2.eq_iff.mp h with ⟨_, hxy⟩ | ⟨hxy, _⟩
    · exact Subtype.ext hxy
    · exact (Set.disjoint_left.mp hdisj (hxy ▸ parentOld x) y.property).elim
  have he : U.edgeSet = T.graph.edgeSet ∪ Set.range f := by
    ext e
    induction e using Sym2.ind with
    | h v w =>
      change _ ↔ s(v, w) ∈ T.graph.edgeSet ∨ s(v, w) ∈ Set.range f
      rw [Subgraph.mem_edgeSet, Subgraph.mem_edgeSet]
      change _ ↔ _ ∨ ∃ x : L, s((parent x).val, x.val) = s(v, w)
      simp only [Sym2.eq_iff, exists_or]
      rfl
  have hd : Disjoint T.graph.edgeSet (Set.range f) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨x, rfl⟩
    exact Set.disjoint_left.mp hdisj
      (T.graph.edge_vert (Subgraph.mem_edgeSet.mp h).symm) x.property
  have coeCard (H : G.Subgraph) : H.coe.edgeSet.ncard = H.edgeSet.ncard := by
    rw [← H.image_coe_edgeSet_coe,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hOld := T.isTree.ncard_edgeSet_add_one
  change U.coe.edgeSet.ncard + 1 = U.verts.ncard
  rw [coeCard, he, Set.ncard_union_eq hd, Set.ncard_range_of_injective hinj]
  change _ = (T.graph.verts ∪ L).ncard
  rw [Set.ncard_union_eq hdisj]
  rw [coeCard] at hOld
  change T.graph.edgeSet.ncard + Nat.card L + 1 = T.graph.verts.ncard + Nat.card L
  change T.graph.edgeSet.ncard + 1 = T.graph.verts.ncard at hOld
  omega

/-- The rooted tree obtained by attaching fresh leaves to the top. -/
def attachLeaves [Finite V] (L : Set V) (parent : L → T.top)
    (hadj : ∀ x, G.Adj (parent x).val x.val)
    (hdisj : Disjoint T.graph.verts L) : GksRootedTree G :=
  ⟨T.attachGraph L parent hadj, T.attachGraph_isTree L parent hadj hdisj,
    ⟨T.root.val, Or.inl T.root.property⟩⟩

/-- A simple path in a tree has length equal to the distance between its endpoints. -/
lemma dist_eq_path_length {u v : T.graph.verts} {p : T.graph.coe.Walk u v}
    (hp : p.IsPath) : T.graph.coe.dist u v = p.length := by
  obtain ⟨q, hq⟩ := T.isTree.connected.exists_walk_length_eq_dist u v
  obtain ⟨r, _, hr⟩ := T.isTree.existsUnique_path u v
  have heq := (hr _ hp).trans (hr _ (q.isPath_of_length_eq_dist hq)).symm
  exact hq.symm.trans (congrArg Walk.length heq.symm)

/-- The depth of a vertex is the length of any simple path to it from the root. -/
lemma depth_eq_length {v : T.graph.verts} {p : T.graph.coe.Walk T.root v}
    (hp : p.IsPath) : T.depth v = p.length :=
  T.dist_eq_path_length hp

/-- Inclusion of rooted trees with a common root preserves all old depths. -/
lemma depth_inclusion {W : GksRootedTree G} (hsub : T.graph ≤ W.graph)
    (hroot : T.root.val = W.root.val) (v : T.graph.verts) :
    W.depth (Subgraph.inclusion hsub v) = T.depth v := by
  obtain ⟨p, hp⟩ := T.isTree.connected.exists_walk_length_eq_dist T.root v
  let f := Subgraph.inclusion hsub
  have hr : f T.root = W.root := Subtype.ext hroot
  have hpath := (p.isPath_of_length_eq_dist hp).map (Subgraph.inclusion.injective hsub)
  have hd : W.graph.coe.dist (f T.root) (f v) = T.depth v := by
    exact (W.dist_eq_path_length hpath).trans ((p.length_map f).trans hp)
  change W.graph.coe.dist W.root (f v) = T.depth v
  simpa only [hr] using hd

/-- Each old vertex retains its depth when leaves are attached to the top. -/
lemma depth_attachLeaves_old [Finite V] (L : Set V) (parent : L → T.top)
    (hadj : ∀ x, G.Adj (parent x).val x.val)
    (hdisj : Disjoint T.graph.verts L) (v : T.graph.verts) :
    (T.attachLeaves L parent hadj hdisj).depth
      ⟨v.val, Or.inl v.property⟩ = T.depth v := by
  exact T.depth_inclusion (W := T.attachLeaves L parent hadj hdisj)
    (T.le_attachGraph L parent hadj) rfl v

/-- Each attached leaf lies exactly one level above the old top. -/
lemma depth_attachLeaves_new [Finite V] (L : Set V) (parent : L → T.top)
    (hadj : ∀ x, G.Adj (parent x).val x.val)
    (hdisj : Disjoint T.graph.verts L) (x : L) :
    (T.attachLeaves L parent hadj hdisj).depth
      ⟨x.val, Or.inr x.property⟩ = T.height + 1 := by
  let U := T.attachLeaves L parent hadj hdisj
  obtain ⟨u, hu, huval⟩ := (parent x).property
  let v : U.graph.verts := ⟨x.val, Or.inr x.property⟩
  let f : T.graph.coe →g U.graph.coe := Subgraph.inclusion (T.le_attachGraph L parent hadj)
  have he : U.graph.coe.Adj (f u) v := Or.inr (Or.inl ⟨x, huval.symm, rfl⟩)
  obtain ⟨p, hp⟩ := T.isTree.connected.exists_walk_length_eq_dist T.root u
  have hpath := (p.isPath_of_length_eq_dist hp).map
    (Subgraph.inclusion.injective (T.le_attachGraph L parent hadj))
  have hv : v ∉ (p.map f).support := by
    rw [Walk.support_map]
    intro h
    obtain ⟨y, _, hy⟩ := List.mem_map.mp h
    have hval : y.val = x.val := congrArg Subtype.val hy
    exact Set.disjoint_left.mp hdisj (hval ▸ y.property) x.property
  calc
    U.depth v = ((p.map f).concat he).length := U.depth_eq_length (hpath.concat hv he)
    _ = T.height + 1 := by
      rw [Walk.length_concat, Walk.length_map, hp]
      exact congrArg (· + 1) hu

/-- Attaching a nonempty set of fresh leaves produces a one-level extension. -/
lemma extendsOneLevel_attachLeaves [Finite V] (L : Set V) (parent : L → T.top)
    (hadj : ∀ x, G.Adj (parent x).val x.val)
    (hdisj : Disjoint T.graph.verts L) (hL : L.Nonempty) :
    T.ExtendsOneLevel (T.attachLeaves L parent hadj hdisj) := by
  let U := T.attachLeaves L parent hadj hdisj
  refine ⟨rfl, T.le_attachGraph L parent hadj, ?_, ?_⟩
  · apply le_antisymm
    · apply csSup_le (show (Set.range U.depth).Nonempty from ⟨U.depth U.root, U.root, rfl⟩)
      rintro _ ⟨v, rfl⟩
      rcases v.property with hv | hv
      · rw [T.depth_attachLeaves_old L parent hadj hdisj ⟨v.val, hv⟩]
        exact (T.depth_le_height ⟨v.val, hv⟩).trans (Nat.le_succ _)
      · exact (T.depth_attachLeaves_new L parent hadj hdisj ⟨v.val, hv⟩).le
    · obtain ⟨v, hv⟩ := hL
      rw [← T.depth_attachLeaves_new L parent hadj hdisj ⟨v, hv⟩]
      exact U.depth_le_height _
  · intro v w h hOld
    rcases h with h | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
    · exact (hOld h).elim
    · exact Or.inl ⟨(parent x).property, fun hx => Set.disjoint_left.mp hdisj hx x.property⟩
    · exact Or.inr ⟨(parent x).property, fun hx => Set.disjoint_left.mp hdisj hx x.property⟩

/-- Old vertices retain their parent-child relations after leaves are attached. -/
lemma attachLeaves_old_child_iff [Finite V] (L : Set V) (parent : L → T.top)
    (hadj : ∀ x, G.Adj (parent x).val x.val)
    (hdisj : Disjoint T.graph.verts L) (v w : T.graph.verts) :
    (⟨w.val, Or.inl w.property⟩ : (T.attachLeaves L parent hadj hdisj).graph.verts) ∈
      (T.attachLeaves L parent hadj hdisj).children ⟨v.val, Or.inl v.property⟩ ↔
      w ∈ T.children v := by
  let U := T.attachLeaves L parent hadj hdisj
  change U.graph.Adj v.val w.val ∧ U.depth _ = U.depth _ + 1 ↔
    T.graph.Adj v.val w.val ∧ T.depth w = T.depth v + 1
  rw [T.depth_attachLeaves_old L parent hadj hdisj w,
    T.depth_attachLeaves_old L parent hadj hdisj v]
  apply and_congr_left
  intro _
  constructor
  · rintro (h | ⟨x, _, hx⟩ | ⟨x, _, hx⟩)
    · exact h
    · exact (Set.disjoint_left.mp hdisj w.property (hx ▸ x.property)).elim
    · exact (Set.disjoint_left.mp hdisj v.property (hx ▸ x.property)).elim
  · exact Or.inl

/-- A newly attached leaf is a child of precisely its assigned parent. -/
lemma attachLeaves_new_child_iff [Finite V] (L : Set V) (parent : L → T.top)
    (hadj : ∀ x, G.Adj (parent x).val x.val)
    (hdisj : Disjoint T.graph.verts L) (v : T.graph.verts) (x : L) :
    (⟨x.val, Or.inr x.property⟩ : (T.attachLeaves L parent hadj hdisj).graph.verts) ∈
      (T.attachLeaves L parent hadj hdisj).children ⟨v.val, Or.inl v.property⟩ ↔
      (parent x).val = v.val := by
  let U := T.attachLeaves L parent hadj hdisj
  change U.graph.Adj v.val x.val ∧ U.depth _ = U.depth _ + 1 ↔ _
  rw [T.depth_attachLeaves_new L parent hadj hdisj x,
    T.depth_attachLeaves_old L parent hadj hdisj v]
  have h := T.attachGraph_leaf_adj_iff L parent hadj hdisj x v.val
  constructor
  · exact fun hx => h.mp hx.1.symm
  · intro hx
    obtain ⟨u, hu, hval⟩ := (parent x).property
    have huv : u = v := Subtype.ext (hval.trans hx)
    exact ⟨(h.mpr hx).symm, congrArg (· + 1) (huv ▸ hu).symm⟩

section AttachLeavesCounts

variable [Finite V] (L : Set V) (parent : L → T.top)
  (hadj : ∀ x, G.Adj (parent x).val x.val) (hdisj : Disjoint T.graph.verts L)

local notation "U" => T.attachLeaves L parent hadj hdisj

/-- At every old depth, the inclusion identifies the old and extended levels. -/
lemma level_attachLeaves_eq_image {i : ℕ} (hi : i ≤ T.height) :
    (U).level i = (fun v : T.graph.verts =>
      (⟨v.val, Or.inl v.property⟩ : (U).graph.verts)) '' T.level i := by
  ext v
  constructor
  · intro hv
    rcases v.property with hold | hnew
    · let w : T.graph.verts := ⟨v.val, hold⟩
      refine ⟨w, ?_, rfl⟩
      exact (T.depth_attachLeaves_old L parent hadj hdisj w).symm.trans hv
    · have hdepth := T.depth_attachLeaves_new L parent hadj hdisj ⟨v.val, hnew⟩
      change (U).depth v = i at hv
      change (U).depth v = T.height + 1 at hdepth
      omega
  · rintro ⟨w, hw, rfl⟩
    exact (T.depth_attachLeaves_old L parent hadj hdisj w).trans hw

/-- A vertex below the top has exactly its old children after attaching leaves. -/
lemma children_attachLeaves_eq_image {v : T.graph.verts} (hv : T.depth v < T.height) :
    (U).children ⟨v.val, Or.inl v.property⟩ = (fun w : T.graph.verts =>
      (⟨w.val, Or.inl w.property⟩ : (U).graph.verts)) '' T.children v := by
  ext w
  constructor
  · intro hw
    rcases w.property with hold | hnew
    · exact ⟨⟨w.val, hold⟩, (T.attachLeaves_old_child_iff L parent hadj hdisj v _).mp hw, rfl⟩
    · have hdepth := T.depth_attachLeaves_new L parent hadj hdisj ⟨w.val, hnew⟩
      change (U).depth w = T.height + 1 at hdepth
      have hchild : (U).depth w = (U).depth ⟨v.val, Or.inl v.property⟩ + 1 := hw.2
      rw [T.depth_attachLeaves_old L parent hadj hdisj v] at hchild
      omega
  · rintro ⟨w, hw, rfl⟩
    exact (T.attachLeaves_old_child_iff L parent hadj hdisj v w).mpr hw

/-- Adding leaves preserves binary branching if each old top vertex receives at most two. -/
lemma binary_attachLeaves (hT : T.IsBinary)
    (hfiber : ∀ v : T.top, {x : L | parent x = v}.ncard ≤ 2) :
    (U).IsBinary := by
  intro v
  let old (w : T.graph.verts) : (U).graph.verts := ⟨w.val, Or.inl w.property⟩
  let fresh (x : L) : (U).graph.verts := ⟨x.val, Or.inr x.property⟩
  have hold : Function.Injective old := fun _ _ h =>
    Subtype.ext (congrArg (fun x : (U).graph.verts => x.val) h)
  rcases v.property with hv | hv
  · let w : T.graph.verts := ⟨v.val, hv⟩
    change ((U).children (old w)).ncard ≤ 2
    by_cases hbelow : T.depth w < T.height
    · rw [T.children_attachLeaves_eq_image L parent hadj hdisj hbelow,
        Set.ncard_image_of_injective _ hold]
      exact hT w
    · have htop : T.depth w = T.height := le_antisymm (T.depth_le_height w) (by omega)
      let t : T.top := ⟨w.val, w, htop, rfl⟩
      have hsubset : (U).children (old w) ⊆ fresh '' {x : L | parent x = t} := by
        intro y hy
        rcases y.property with hyOld | hyNew
        · have hyChild : (⟨y.val, hyOld⟩ : T.graph.verts) ∈ T.children w :=
            (T.attachLeaves_old_child_iff L parent hadj hdisj w _).mp hy
          have hyDepth := T.depth_le_height ⟨y.val, hyOld⟩
          have hstep : T.depth ⟨y.val, hyOld⟩ = T.depth w + 1 := hyChild.2
          omega
        · exact ⟨⟨y.val, hyNew⟩,
            Subtype.ext ((T.attachLeaves_new_child_iff L parent hadj hdisj w _).mp hy),
            rfl⟩
      exact (Set.ncard_le_ncard hsubset).trans
        ((Set.ncard_image_le (Set.toFinite _)).trans (hfiber t))
  · have hdepth : (U).depth v = T.height + 1 :=
      T.depth_attachLeaves_new L parent hadj hdisj ⟨v.val, hv⟩
    have hempty : (U).children v = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hstep : (U).depth y = (U).depth v + 1 := hy.2
      have hle := (U).depth_le_height y
      have hheight := (T.extendsOneLevel_attachLeaves L parent hadj hdisj ⟨v.val, hv⟩).2.2.1
      change (U).height = T.height + 1 at hheight
      omega
    simp [hempty]

/-- The inclusion preserves the count of branching vertices at levels below the old top. -/
lemma branching_attachLeaves_ncard {i : ℕ} (hi : i < T.height) :
    {v ∈ (U).level i | 2 ≤ ((U).children v).ncard}.ncard =
      {v ∈ T.level i | 2 ≤ (T.children v).ncard}.ncard := by
  let f (v : T.graph.verts) : (U).graph.verts := ⟨v.val, Or.inl v.property⟩
  have hinj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun v : (U).graph.verts => v.val) h)
  have hchildren (v : T.graph.verts) (hv : v ∈ T.level i) :
      ((U).children (f v)).ncard = (T.children v).ncard := by
    rw [show (U).children (f v) = f '' T.children v from
      T.children_attachLeaves_eq_image L parent hadj hdisj (show T.depth v < T.height from
        (show T.depth v = i from hv) ▸ hi)]
    exact Set.ncard_image_of_injective _ hinj
  have himage : {v ∈ (U).level i | 2 ≤ ((U).children v).ncard} =
      f '' {v ∈ T.level i | 2 ≤ (T.children v).ncard} := by
    ext v
    constructor
    · intro hv
      obtain ⟨w, hw, rfl⟩ := T.level_attachLeaves_eq_image L parent hadj hdisj hi.le ▸ hv.1
      exact ⟨w, ⟨hw, (hchildren w hw) ▸ hv.2⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(T.depth_attachLeaves_old L parent hadj hdisj w).trans hw.1,
        (hchildren w hw.1).symm ▸ hw.2⟩
  rw [himage, Set.ncard_image_of_injective _ hinj]

/-- A top vertex with two assigned leaves branches in the extended tree. -/
lemma two_leaves_branch_attachLeaves (v : T.graph.verts) {x y : L} (hxy : x ≠ y)
    (hx : (parent x).val = v.val) (hy : (parent y).val = v.val) :
    2 ≤ ((U).children ⟨v.val, Or.inl v.property⟩).ncard := by
  let a : (U).graph.verts := ⟨x.val, Or.inr x.property⟩
  let b : (U).graph.verts := ⟨y.val, Or.inr y.property⟩
  have hab : a ≠ b := fun h => hxy (Subtype.ext (congrArg (fun v : (U).graph.verts => v.val) h))
  have ha : a ∈ (U).children ⟨v.val, Or.inl v.property⟩ :=
    (T.attachLeaves_new_child_iff L parent hadj hdisj v x).mpr hx
  have hb : b ∈ (U).children ⟨v.val, Or.inl v.property⟩ :=
    (T.attachLeaves_new_child_iff L parent hadj hdisj v y).mpr hy
  exact (Set.one_lt_ncard_iff (Set.toFinite _)).mpr ⟨a, b, ha, hb, hab⟩

/-- Assigning disjoint pairs of fresh leaves to enough top vertices extends a three-quarter tree. -/
lemma threeQuarter_attachLeaves_of_branching (hT : ∀ i < T.height,
      3 * (T.level i).ncard ≤ 4 * {v ∈ T.level i | 2 ≤ (T.children v).ncard}.ncard)
    (hL : L.Nonempty)
    (B : Set T.graph.verts) (hB : B ⊆ T.level T.height)
    (hcount : 3 * (T.level T.height).ncard ≤ 4 * B.ncard)
    (hpairs : ∀ v ∈ B, ∃ x y : L, x ≠ y ∧ (parent x).val = v.val ∧
      (parent y).val = v.val) :
    (U).IsThreeQuarterTree := by
  have hheight : (U).height = T.height + 1 :=
    (T.extendsOneLevel_attachLeaves L parent hadj hdisj hL).2.2.1
  refine ⟨by omega, ?_⟩
  intro i hi
  have hle : i ≤ T.height := by omega
  let f (v : T.graph.verts) : (U).graph.verts := ⟨v.val, Or.inl v.property⟩
  have hinj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun v : (U).graph.verts => v.val) h)
  have hlevel : ((U).level i).ncard = (T.level i).ncard := by
    rw [T.level_attachLeaves_eq_image L parent hadj hdisj hle,
      Set.ncard_image_of_injective _ hinj]
  by_cases hbelow : i < T.height
  · rw [hlevel, T.branching_attachLeaves_ncard L parent hadj hdisj hbelow]
    exact hT i hbelow
  · have hieq : i = T.height := by omega
    have hsubset : f '' B ⊆ {v ∈ (U).level i | 2 ≤ ((U).children v).ncard} := by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨x, y, hxy, hx, hy⟩ := hpairs v hv
      exact ⟨(T.depth_attachLeaves_old L parent hadj hdisj v).trans
        ((show T.depth v = T.height from hB hv).trans hieq.symm),
        T.two_leaves_branch_attachLeaves L parent hadj hdisj v hxy hx hy⟩
    have hcard := Set.ncard_le_ncard hsubset
    rw [Set.ncard_image_of_injective _ hinj] at hcard
    rw [hieq] at hcard
    rw [hlevel, hieq]
    exact hcount.trans (Nat.mul_le_mul_left 4 hcard)

/-- An extension of a three-quarter tree by sufficiently many pairs is a three-quarter tree. -/
lemma threeQuarter_attachLeaves (hT : T.IsThreeQuarterTree) (hL : L.Nonempty)
    (B : Set T.graph.verts) (hB : B ⊆ T.level T.height)
    (hcount : 3 * (T.level T.height).ncard ≤ 4 * B.ncard)
    (hpairs : ∀ v ∈ B, ∃ x y : L, x ≠ y ∧ (parent x).val = v.val ∧
      (parent y).val = v.val) :
    (U).IsThreeQuarterTree :=
  T.threeQuarter_attachLeaves_of_branching L parent hadj hdisj hT.2 hL B hB hcount hpairs

end AttachLeavesCounts

/-- An injective allocation of two fresh neighbors to each of enough top vertices
produces a one-level extension that remains a three-quarter tree. -/
lemma exists_pair_extension [Finite V]
    (hT : ∀ i < T.height,
      3 * (T.level i).ncard ≤ 4 * {v ∈ T.level i | 2 ≤ (T.children v).ncard}.ncard)
    (B : Set T.graph.verts) (hB : B ⊆ T.level T.height)
    (hcount : 3 * (T.level T.height).ncard ≤ 4 * B.ncard)
    (pair : (B × Bool) ↪ {v : V // v ∉ T.graph.verts})
    (hp : ∀ p : B × Bool, G.Adj p.1.val.val (pair p).val) :
    ∃ U : GksRootedTree G, T.ExtendsOneLevel U ∧ U.IsThreeQuarterTree ∧ (T.IsBinary → U.IsBinary) := by
  let f (p : B × Bool) : V := (pair p).val
  have hinj : Function.Injective f := fun _ _ h => pair.injective (Subtype.ext h)
  let L : Set V := Set.range f
  have hdisj : Disjoint T.graph.verts L := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hv ⟨p, rfl⟩
    exact (pair p).property hv
  let origin (x : L) : B × Bool := x.property.choose
  have horigin (x : L) : f (origin x) = x.val := x.property.choose_spec
  let parent (x : L) : T.top :=
    ⟨(origin x).1.val.val, (origin x).1.val, hB (origin x).1.property, rfl⟩
  have hadj (x : L) : G.Adj (parent x).val x.val := by
    change G.Adj (origin x).1.val.val x.val
    rw [← horigin x]
    exact hp (origin x)
  have htop : 0 < (T.level T.height).ncard := by
    obtain ⟨_, v, hv, _⟩ := T.top_nonempty
    exact Set.Nonempty.ncard_pos (Set.toFinite _) ⟨v, hv⟩
  have hBpos : 0 < B.ncard := by omega
  obtain ⟨v, hv⟩ := (Set.ncard_pos B.toFinite).mp hBpos
  let leaf (p : B × Bool) : L := ⟨f p, p, rfl⟩
  have hL : L.Nonempty := ⟨(leaf (⟨v, hv⟩, false)).val, (leaf (⟨v, hv⟩, false)).property⟩
  have horigin_leaf (p : B × Bool) : origin (leaf p) = p := hinj (horigin (leaf p))
  refine ⟨T.attachLeaves L parent hadj hdisj,
    T.extendsOneLevel_attachLeaves L parent hadj hdisj hL,
    T.threeQuarter_attachLeaves_of_branching L parent hadj hdisj hT hL B hB hcount ?_, ?_⟩
  · intro w hw
    refine ⟨leaf (⟨w, hw⟩, false), leaf (⟨w, hw⟩, true), ?_, ?_, ?_⟩
    · intro h
      have heq := congrArg origin h
      simp only [horigin_leaf, Prod.mk.injEq, Bool.false_eq_true, and_false] at heq
    · change (origin (leaf (⟨w, hw⟩, false))).1.val.val = w.val
      rw [horigin_leaf]
    · change (origin (leaf (⟨w, hw⟩, true))).1.val.val = w.val
      rw [horigin_leaf]
  · intro hbin
    apply T.binary_attachLeaves L parent hadj hdisj hbin
    intro t
    let fiber : Set L := {x | parent x = t}
    by_cases h : fiber.Nonempty
    · obtain ⟨x₀, hx₀⟩ := h
      let branch := (origin x₀).1
      have hsubset : fiber ⊆ Set.range (fun b : Bool => leaf (branch, b)) := by
        intro x hx
        have heq : (origin x).1 = branch := by
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun w : T.top => w.val) ((show parent x = t from hx).trans
            (show parent x₀ = t from hx₀).symm)
        refine ⟨(origin x).2, Subtype.ext ?_⟩
        change f (branch, (origin x).2) = x.val
        rw [← heq]
        exact horigin x
      refine (Set.ncard_le_ncard hsubset).trans ?_
      rw [← Set.image_univ]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool])
    · have hempty : fiber = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      change fiber.ncard ≤ 2
      simp [hempty]

/-- An injective allocation of fresh neighbor pairs extends a three-quarter tree. -/
lemma exists_threeQuarter_extension_of_pairs [Finite V] (hT : T.IsThreeQuarterTree)
    (B : Set T.graph.verts) (hB : B ⊆ T.level T.height)
    (hcount : 3 * (T.level T.height).ncard ≤ 4 * B.ncard)
    (pair : (B × Bool) ↪ {v : V // v ∉ T.graph.verts})
    (hp : ∀ p : B × Bool, G.Adj p.1.val.val (pair p).val) :
    ∃ U : GksRootedTree G, T.ExtendsOneLevel U ∧ U.IsThreeQuarterTree := by
  obtain ⟨U, hExt, hU, _⟩ := T.exists_pair_extension hT.2 B hB hcount pair hp
  exact ⟨U, hExt, hU⟩

/-- In a one-level extension, every fresh vertex lies one level above the old top. -/
lemma depth_fresh_of_extendsOneLevel {W : GksRootedTree G} (h : T.ExtendsOneLevel W)
    {v : W.graph.verts} (hv : v.val ∉ T.graph.verts) :
    W.depth v = T.height + 1 := by
  obtain ⟨p, hp⟩ := W.isTree.connected.exists_walk_length_eq_dist W.root v
  have hroot : W.root.val ∈ T.graph.verts := h.1 ▸ T.root.property
  have hne : W.root ≠ v := fun e => hv (e ▸ hroot)
  have hpos : 0 < p.length := by
    rw [hp]
    exact Nat.pos_of_ne_zero (fun hz => hne (W.isTree.connected.dist_eq_zero_iff.mp hz))
  have hlast : p.length - 1 + 1 = p.length := by omega
  have hget : p.getVert (p.length - 1 + 1) = v := by rw [hlast, Walk.getVert_length]
  have he := p.adj_getVert_succ (i := p.length - 1) (by omega)
  rw [hget] at he
  have he' : W.graph.Adj (p.getVert (p.length - 1)).val v.val := he
  have ht : (p.getVert (p.length - 1)).val ∈ T.top :=
    ((h.2.2.2 _ _ he' (fun he₀ => hv (T.graph.edge_vert he₀.symm))).resolve_right
      (fun hh => by
        obtain ⟨u, _, hu⟩ := hh.1
        exact hv (hu ▸ u.property))).1
  obtain ⟨u, hu, heq⟩ := ht
  have hu' : Subgraph.inclusion h.2.1 u = p.getVert (p.length - 1) := Subtype.ext heq
  have hd := T.depth_inclusion h.2.1 h.1 u
  rw [hu'] at hd
  have hpred := W.depth_getVert (p.isPath_of_length_eq_dist hp)
    (i := p.length - 1) (by omega)
  change T.depth u = T.height at hu
  change p.length = W.depth v at hp
  omega

/-- From any three-quarter extension, keep two children of each branching old top vertex. -/
lemma exists_pairs_of_threeQuarter_extension [Finite V] {W : GksRootedTree G}
    (h : T.ExtendsOneLevel W) (hW : W.IsThreeQuarterTree) :
    ∃ (B : Set T.graph.verts) (pair : (B × Bool) ↪ {v : V // v ∉ T.graph.verts}),
      B ⊆ T.level T.height ∧ 3 * (T.level T.height).ncard ≤ 4 * B.ncard ∧
        ∀ p, G.Adj p.1.val.val (pair p).val := by
  let f := Subgraph.inclusion h.2.1
  let B : Set T.graph.verts := {v ∈ T.level T.height | 2 ≤ (W.children (f v)).ncard}
  have hlevels : W.level T.height = f '' T.level T.height := by
    ext v
    constructor
    · intro hv
      have hold : v.val ∈ T.graph.verts := by
        by_contra hn
        have hd := T.depth_fresh_of_extendsOneLevel h hn
        change W.depth v = T.height at hv
        omega
      exact ⟨⟨v.val, hold⟩, (T.depth_inclusion h.2.1 h.1 ⟨v.val, hold⟩).symm.trans hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact (T.depth_inclusion h.2.1 h.1 v).trans hv
  have hbranches :
      {v ∈ W.level T.height | 2 ≤ (W.children v).ncard} = f '' B := by
    ext v
    constructor
    · intro hv
      obtain ⟨u, hu, rfl⟩ := hlevels ▸ hv.1
      exact ⟨u, ⟨hu, hv.2⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hlevels.symm ▸ Set.mem_image_of_mem f hu.1, hu.2⟩
  have hcount := hW.2 T.height (by rw [h.2.2.1]; omega)
  rw [hbranches, hlevels, Set.ncard_image_of_injective _ (Subgraph.inclusion.injective _),
    Set.ncard_image_of_injective _ (Subgraph.inclusion.injective _)] at hcount
  have htwo (v : B) : ∃ x y : W.graph.verts,
      x ∈ W.children (f v.val) ∧ y ∈ W.children (f v.val) ∧ x ≠ y :=
    (Set.one_lt_ncard_iff (Set.toFinite _)).mp v.property.2
  choose x y hx hy hne using htwo
  let child (p : B × Bool) := if p.2 then y p.1 else x p.1
  have hchild (p : B × Bool) : child p ∈ W.children (f p.1.val) := by
    rcases p with ⟨v, b⟩
    cases b
    · exact hx v
    · exact hy v
  have hfresh (p : B × Bool) : (child p).val ∉ T.graph.verts := by
    intro hold
    have hle := T.depth_le_height ⟨(child p).val, hold⟩
    have hd := T.depth_inclusion h.2.1 h.1 ⟨(child p).val, hold⟩
    have hparent := T.depth_inclusion h.2.1 h.1 p.1.val
    have htop : T.depth p.1.val = T.height := p.1.property.1
    have hc : W.depth (child p) = W.depth (f p.1.val) + 1 := (hchild p).2
    change W.depth (child p) = T.depth ⟨(child p).val, hold⟩ at hd
    change W.depth (f p.1.val) = T.depth p.1.val at hparent
    omega
  let pair (p : B × Bool) : {v : V // v ∉ T.graph.verts} := ⟨(child p).val, hfresh p⟩
  have hinj : Function.Injective pair := by
    intro p q hpq
    have he : child p = child q := Subtype.ext (congrArg (fun w => w.val) hpq)
    have hpar := W.eq_of_mem_children (hchild p) (he.symm ▸ hchild q)
    have hfst : p.1 = q.1 := Subtype.ext (Subgraph.inclusion.injective h.2.1 hpar)
    rcases p with ⟨a, b⟩
    rcases q with ⟨c, d⟩
    change a = c at hfst
    subst c
    cases b <;> cases d
    · rfl
    · exact (hne a he).elim
    · exact (hne a he.symm).elim
    · rfl
  refine ⟨B, ⟨pair, hinj⟩, fun _ hv => hv.1, hcount, ?_⟩
  intro p
  exact W.graph.adj_sub (hchild p).1

/-- A maximum-height binary three-quarter tree at a fixed root is maximal
even among one-level extensions which are allowed to have more than two children. -/
lemma exists_binary_maximal_same_root [Finite V] (hT : T.IsThreeQuarterTree) (hB : T.IsBinary) :
    ∃ U : GksRootedTree G, U.root.val = T.root.val ∧ T.height ≤ U.height ∧
      U.IsMaximalThreeQuarterTree ∧ U.IsBinary := by
  let heights : Set ℕ := {h | ∃ U : GksRootedTree G, U.root.val = T.root.val ∧
    U.IsThreeQuarterTree ∧ U.IsBinary ∧ U.height = h}
  have hnonempty : heights.Nonempty := ⟨T.height, T, rfl, hT, hB, rfl⟩
  have hbdd : BddAbove heights := by
    refine ⟨Nat.card V, ?_⟩
    rintro _ ⟨U, _, _, _, rfl⟩
    exact U.height_lt_natCard.le
  obtain ⟨U, hroot, hthree, hbin, hheight⟩ := Nat.sSup_mem hnonempty hbdd
  refine ⟨U, hroot, ?_, ⟨hthree, ?_⟩, hbin⟩
  · rw [hheight]
    exact le_csSup hbdd ⟨T, rfl, hT, hB, rfl⟩
  · intro W hExt hW
    obtain ⟨B, pair, hBtop, hcount, hadj⟩ := U.exists_pairs_of_threeQuarter_extension hExt hW
    obtain ⟨U', hExt', hU', hbin'⟩ := U.exists_pair_extension hthree.2 B hBtop hcount pair hadj
    have hle : U'.height ≤ sSup heights :=
      le_csSup hbdd ⟨U', hExt'.1.symm.trans hroot, hU', hbin' hbin, rfl⟩
    rw [← hheight, hExt'.2.2.1] at hle
    omega

/-- Two distinct neighbors at the root suffice to start a binary three-quarter
tree and hence to construct a maximal one. -/
lemma exists_binary_maximal_of_neighbors [Finite V] {r x y : V}
    (hx : G.Adj r x) (hy : G.Adj r y) (hxy : x ≠ y) :
    ∃ U : GksRootedTree G, U.root.val = r ∧ U.IsMaximalThreeQuarterTree ∧ U.IsBinary := by
  let S : G.Subgraph :=
    { verts := {r}
      Adj := fun _ _ => False
      adj_sub := False.elim
      edge_vert := False.elim
      symm := ⟨by intro _ _ h; exact h⟩ }
  let root : S.verts := ⟨r, Set.mem_singleton r⟩
  have hnonempty : Nonempty S.verts := ⟨root⟩
  have hsub : Subsingleton S.verts := ⟨fun a b =>
    Subtype.ext ((Set.mem_singleton_iff.mp a.property).trans
      (Set.mem_singleton_iff.mp b.property).symm)⟩
  let T : GksRootedTree G := ⟨S, @SimpleGraph.IsTree.of_subsingleton _ hnonempty hsub _, root⟩
  have hzero : T.height = 0 := by
    have hr : Set.range T.depth = {0} := by
      ext n
      constructor
      · rintro ⟨v, rfl⟩
        rw [hsub.allEq v T.root]
        exact Set.mem_singleton_iff.mpr SimpleGraph.dist_self
      · intro hn
        rw [Set.mem_singleton_iff.mp hn]
        exact ⟨T.root, SimpleGraph.dist_self⟩
    rw [height, hr]
    exact Nat.eq_zero_of_le_zero (csSup_le ⟨0, Set.mem_singleton 0⟩ fun _ hn =>
      (Set.mem_singleton_iff.mp hn).le)
  have hbin : T.IsBinary := by
    intro v
    have hempty : T.children v = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun _ h => h.1)
    simp [hempty]
  let B := T.level T.height
  let leaves (b : Bool) : {v : V // v ∉ T.graph.verts} :=
    if b then ⟨y, fun h => hy.ne (Set.mem_singleton_iff.mp h).symm⟩
    else ⟨x, fun h => hx.ne (Set.mem_singleton_iff.mp h).symm⟩
  let pair : (B × Bool) ↪ {v : V // v ∉ T.graph.verts} := by
    refine ⟨fun p => leaves p.2, ?_⟩
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have hc : a = c := Subtype.ext (hsub.allEq _ _)
    subst c
    cases b <;> cases d <;> simp_all [leaves, Subtype.ext_iff]
  have hadj (p : B × Bool) : G.Adj p.1.val.val (pair p).val := by
    have hr : p.1.val.val = r := Set.mem_singleton_iff.mp p.1.val.property
    rw [hr]
    rcases p with ⟨v, b⟩
    cases b
    · exact hx
    · exact hy
  obtain ⟨W, hExt, hthree, hbinary⟩ :=
    T.exists_pair_extension (fun i hi => by omega) B (subset_rfl) (by
      change 3 * B.ncard ≤ 4 * B.ncard
      omega) pair hadj
  obtain ⟨U, hroot, _, hmax, hU⟩ := W.exists_binary_maximal_same_root hthree (hbinary hbin)
  exact ⟨U, hroot.trans hExt.1.symm, hmax, hU⟩

/-- A maximal three-quarter tree admits a largest allocation of fresh neighbor
pairs, covering fewer than three quarters of its top. Each omitted top vertex
has at most one neighbor outside the old tree and the allocated leaves. -/
lemma exists_maximal_top_pairs [Finite V] (hT : T.IsMaximalThreeQuarterTree) :
    ∃ (B : Set T.graph.verts) (pair : (B × Bool) ↪ {v : V // v ∉ T.graph.verts}),
      B ⊆ T.level T.height ∧ (∀ p : B × Bool, G.Adj p.1.val.val (pair p).val) ∧
      4 * B.ncard < 3 * (T.level T.height).ncard ∧
      ∀ v ∈ T.level T.height, v ∉ B →
        ({w | G.Adj v.val w} \ (T.graph.verts ∪
          Set.range fun p => (pair p).val)).ncard ≤ 1 := by
  let sizes : Set ℕ := {n | ∃ (B : Set T.graph.verts)
      (pair : (B × Bool) ↪ {v : V // v ∉ T.graph.verts}),
      B ⊆ T.level T.height ∧ (∀ p, G.Adj p.1.val.val (pair p).val) ∧ B.ncard = n}
  have hnonempty : sizes.Nonempty := by
    let pair : ((∅ : Set T.graph.verts) × Bool) ↪ {v : V // v ∉ T.graph.verts} :=
      ⟨fun p => False.elim p.1.property, fun p => False.elim p.1.property⟩
    exact ⟨0, ∅, pair, Set.empty_subset _, fun p => False.elim p.1.property, Set.ncard_empty _⟩
  have hbdd : BddAbove sizes := by
    refine ⟨(T.level T.height).ncard, ?_⟩
    rintro _ ⟨B, _, hB, _, rfl⟩
    exact Set.ncard_le_ncard hB
  obtain ⟨B, pair, hB, hadj, hsize⟩ := Nat.sSup_mem hnonempty hbdd
  refine ⟨B, pair, hB, hadj, ?_, ?_⟩
  · by_contra! hcount
    obtain ⟨U, hExt, hU⟩ :=
      T.exists_threeQuarter_extension_of_pairs hT.1 B hB hcount pair hadj
    exact hT.2 U hExt hU
  · intro v hv hvB
    by_contra! htwo
    obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp htwo
    have hxFresh : x ∉ T.graph.verts := fun h => hx.2 (Or.inl h)
    have hyFresh : y ∉ T.graph.verts := fun h => hy.2 (Or.inl h)
    let leaf (b : Bool) : {w : V // w ∉ T.graph.verts} :=
      if b then ⟨y, hyFresh⟩ else ⟨x, hxFresh⟩
    have hleaf : Function.Injective leaf := by
      intro a b hab
      cases a <;> cases b <;> simp_all [leaf, Subtype.ext_iff]
    have hleaf_adj (b : Bool) : G.Adj v.val (leaf b).val := by
      cases b
      · exact hx.1
      · exact hy.1
    have hleaf_unused (b : Bool) (p : B × Bool) : leaf b ≠ pair p := by
      intro h
      have hp : (leaf b).val ∈ Set.range (fun p => (pair p).val) :=
        ⟨p, congrArg Subtype.val h.symm⟩
      cases b
      · exact hx.2 (Or.inr hp)
      · exact hy.2 (Or.inr hp)
    let old (p : ↑(insert v B : Set T.graph.verts) × Bool) (h : p.1.val ≠ v) : B × Bool :=
      (⟨p.1.val, (Set.mem_insert_iff.mp p.1.property).resolve_left h⟩, p.2)
    let f (p : ↑(insert v B : Set T.graph.verts) × Bool) : {w : V // w ∉ T.graph.verts} :=
      if h : p.1.val = v then leaf p.2 else pair (old p h)
    have hf : Function.Injective f := by
      intro p q heq
      by_cases hp : p.1.val = v <;> by_cases hq : q.1.val = v
      · simp only [f, dite_eq_left hp, dite_eq_left hq] at heq
        exact Prod.ext (Subtype.ext (hp.trans hq.symm)) (hleaf heq)
      · simp only [f, dite_eq_left hp, dite_eq_right hq] at heq
        exact (hleaf_unused _ _ heq).elim
      · simp only [f, dite_eq_right hp, dite_eq_left hq] at heq
        exact (hleaf_unused _ _ heq.symm).elim
      · simp only [f, dite_eq_right hp, dite_eq_right hq] at heq
        have hold := pair.injective heq
        exact Prod.ext (Subtype.ext (congrArg (fun p : B × Bool => p.1.val) hold))
          (congrArg (fun p : B × Bool => p.2) hold)
    have hinsert : (insert v B).ncard ≤ sSup sizes := by
      apply le_csSup hbdd
      refine ⟨insert v B, ⟨f, hf⟩, Set.insert_subset hv hB, ?_, rfl⟩
      intro p
      change G.Adj p.1.val.val (f p).val
      by_cases hp : p.1.val = v
      · simp only [f, dite_eq_left hp, hp]
        exact hleaf_adj p.2
      · simpa only [f, dite_eq_right hp] using hadj (old p hp)
    rw [Set.ncard_insert_of_notMem hvB, hsize] at hinsert
    omega

/-- A top vertex has at most one tree neighbor: any neighbor must be its parent. -/
lemma top_neighborSet_ncard_le_one [Finite V] {v : V} (hv : v ∈ T.top) :
    (T.graph.neighborSet v).ncard ≤ 1 := by
  obtain ⟨x, hx, rfl⟩ := hv
  apply (not_lt.mp ?_)
  intro h
  obtain ⟨y, z, hy, hz, hyz⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp h
  change T.graph.Adj x.val y at hy
  change T.graph.Adj x.val z at hz
  let y' : T.graph.verts := ⟨y, T.graph.edge_vert hy.symm⟩
  let z' : T.graph.verts := ⟨z, T.graph.edge_vert hz.symm⟩
  have parent {w : T.graph.verts} (hw : T.graph.coe.Adj x w) : x ∈ T.children w := by
    refine ⟨hw.symm, ?_⟩
    rcases T.isTree.dist_eq_dist_add_one_of_adj T.root hw with h | h
    · exact h
    · have hw' := T.depth_le_height w
      change T.depth x = T.height at hx
      change T.depth w = T.depth x + 1 at h
      omega
  exact hyz (congrArg Subtype.val (T.eq_of_mem_children
    (parent (w := y') hy) (parent (w := z') hz)))

/-- Retain the non-tree edges on the old vertices and the assigned leaves that meet
an unassigned top vertex. Isolated vertices are retained for the vertex count. -/
def crownPrecursor (S X : Set V) : G.Subgraph where
  verts := S
  Adj v w := G.Adj v w ∧ ¬ T.graph.Adj v w ∧ v ∈ S ∧ w ∈ S ∧ (v ∈ X ∨ w ∈ X)
  adj_sub := fun h => h.1
  edge_vert := fun h => h.2.2.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hT => h.2.1 hT.symm,
    h.2.2.2.1, h.2.2.1, h.2.2.2.2.symm⟩⟩

/-- The graph before pruning in GKS Lemma 2. Its marked top vertices retain all
but at most two ambient neighbors and account for more than one eighteenth of
its vertices. -/
lemma exists_crownPrecursor [Finite V] (hT : T.IsMaximalThreeQuarterTree) :
    ∃ (F : G.Subgraph) (X : Set V), X ⊆ F.verts ∧ X ⊆ T.top ∧
      (∀ v w, F.Adj v w → ¬ T.graph.Adj v w ∧ (v ∈ X ∨ w ∈ X)) ∧
      (∀ v ∈ X, (G.neighborSet v).ncard ≤ (F.neighborSet v).ncard + 2) ∧
      T.top.ncard < 4 * X.ncard ∧ F.verts.ncard < 18 * X.ncard := by
  obtain ⟨B, pair, hB, _, hBsize, hmax⟩ := T.exists_maximal_top_pairs hT
  let X := Subtype.val '' (T.level T.height \ B)
  let S := T.graph.verts ∪ Set.range (fun p => (pair p).val)
  let F := T.crownPrecursor S X
  have hXS : X ⊆ S := by
    rintro _ ⟨v, _, rfl⟩
    exact Or.inl v.property
  have hXT : X ⊆ T.top := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hv.1, rfl⟩
  have hsplit : (T.level T.height).ncard = B.ncard + X.ncard := by
    have hdiff := Set.ncard_sdiff hB (Set.toFinite _)
    have himage : X.ncard = (T.level T.height \ B).ncard :=
      Set.ncard_image_of_injective _ Subtype.val_injective
    have hle := Set.ncard_le_ncard hB
    omega
  have htop : T.top.ncard = (T.level T.height).ncard :=
    Set.ncard_image_of_injective _ Subtype.val_injective
  have hleaf : (Set.range fun p => (pair p).val).ncard = 2 * B.ncard := by
    have hinj : Function.Injective (fun p => (pair p).val) :=
      Subtype.val_injective.comp pair.injective
    rw [Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.mul_comm]
    rfl
  refine ⟨F, X, hXS, hXT, fun v w h => ⟨h.2.1, h.2.2.2.2⟩, ?_, ?_, ?_⟩
  · intro v hv
    have hcut : (G.neighborSet v \ S).ncard ≤ 1 := by
      obtain ⟨x, hx, rfl⟩ := hv
      exact hmax x hx.1 hx.2
    have htree := T.top_neighborSet_ncard_le_one (hXT hv)
    have hcover : G.neighborSet v ⊆
        (F.neighborSet v ∪ T.graph.neighborSet v) ∪ (G.neighborSet v \ S) := by
      intro w hw
      by_cases hs : w ∈ S
      · by_cases ht : T.graph.Adj v w
        · exact Or.inl (Or.inr ht)
        · exact Or.inl (Or.inl ⟨hw, ht, hXS hv, hs, Or.inl hv⟩)
      · exact Or.inr ⟨hw, hs⟩
    have hcard := (Set.ncard_le_ncard hcover).trans (Set.ncard_union_le _ _)
    have hsum := Set.ncard_union_le (F.neighborSet v) (T.graph.neighborSet v)
    omega
  · omega
  · change S.ncard < 18 * X.ncard
    have hs := Set.ncard_union_le T.graph.verts (Set.range fun p => (pair p).val)
    change S.ncard ≤ _ at hs
    have hverts := T.verts_ncard_le_top hT.1
    omega

/-- A vertex lies in its own cone. -/
lemma mem_cone_self (v : T.graph.verts) : v ∈ T.cone v := by
  obtain ⟨p, hp, _⟩ := T.isTree.existsUnique_path T.root v
  exact ⟨p, hp, p.end_mem_support⟩

/-- The relative depth of any vertex of a cone is at most the cone's height. -/
lemma depth_sub_le_coneHeight [Finite V] {u w : T.graph.verts} (hw : w ∈ T.cone u) :
    T.depth w - T.depth u ≤ T.coneHeight u := by
  unfold coneHeight
  apply le_csSup
  · refine ⟨T.height, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    exact (Nat.sub_le _ _).trans (T.depth_le_height v)
  · exact ⟨w, hw, rfl⟩

/-- Every vertex has an ancestor at each smaller depth: a cone rooted at that depth
contains it. -/
lemma exists_cone_at_depth {w : T.graph.verts} {d : ℕ} (hd : d ≤ T.depth w) :
    ∃ a, T.depth a = d ∧ w ∈ T.cone a := by
  obtain ⟨p, hp, _⟩ := T.isTree.existsUnique_path T.root w
  have hlen : d ≤ p.length := (T.path_length_eq_depth hp).symm ▸ hd
  exact ⟨p.getVert d, T.depth_getVert hp hlen, p, hp, p.getVert_mem_support d⟩

/-- A top vertex and a vertex at cone distance below `m` lie in the same cones rooted at
depth at most `height + 1 - m`: membership of either one in such a cone implies the other. -/
lemma mem_cone_iff_of_coneDistance_lt [Finite V] {x t a : T.graph.verts} {m : ℕ}
    (hx : T.depth x = T.height) (hxt : T.coneDistance x t < m)
    (ha : T.depth a ≤ T.height + 1 - m) : x ∈ T.cone a ↔ t ∈ T.cone a := by
  obtain ⟨u, hxu, htu, hu⟩ := T.exists_coneHeight_eq_coneDistance x t
  have hrel := T.depth_sub_le_coneHeight hxu
  have hdu : T.depth a ≤ T.depth u := by omega
  exact ⟨fun hxa => T.cone_subset_of_common hxa hxu hdu htu,
    fun hta => T.cone_subset_of_common hta htu hdu hxu⟩

/-- A tree vertex lies in the image of a cone exactly when it lies in the cone. -/
lemma mem_image_cone_iff {x : V} (hx : x ∈ T.graph.verts) {a : T.graph.verts} :
    x ∈ Subtype.val '' T.cone a ↔ (⟨x, hx⟩ : T.graph.verts) ∈ T.cone a := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro h
    exact ⟨_, h, rfl⟩

/-- GKS §3 Claim 1: a join from a vertex of `A`, all of whose joins have cone distance
below `m`, does not leave a cone rooted at depth at most `height + 1 - m`. -/
lemma mem_cone_iff_of_join [Finite V] {F : G.Subgraph} {A : Set V} {m : ℕ}
    (hA : ∀ x ∈ A, x ∈ T.top ∧ ∀ v t : T.graph.verts, v.val = x → T.IsJoin F v t →
      T.coneDistance v t < m)
    {a x t : T.graph.verts} (ha : T.depth a ≤ T.height + 1 - m)
    (hxA : x.val ∈ A) (hxt : T.IsJoin F x t) : x ∈ T.cone a ↔ t ∈ T.cone a := by
  obtain ⟨⟨x', hx', hxx'⟩, hshort⟩ := hA x.val hxA
  have hx : T.depth x = T.height := by
    cases Subtype.ext hxx'
    exact hx'
  exact T.mem_cone_iff_of_coneDistance_lt hx (hshort x t rfl hxt) ha

/-- GKS §3 Claim 1, along a crown path: if every edge of the path `s 0, …, s L` is a crown
edge meeting `A`, and all joins at vertices of `A` are short, then any two tree vertices of
the path lie in the same cones rooted at depth at most `height + 1 - m`. -/
lemma image_cone_iff_along_path [Finite V] {F : G.Subgraph} {A : Set V} {m : ℕ}
    (hA : ∀ x ∈ A, x ∈ T.top ∧ ∀ v t : T.graph.verts, v.val = x → T.IsJoin F v t →
      T.coneDistance v t < m)
    {a : T.graph.verts} (ha : T.depth a ≤ T.height + 1 - m)
    (s : ℕ → V) (L : ℕ) (hs : ∀ i < L, F.Adj (s i) (s (i + 1)))
    (hne : ∀ i, i + 2 ≤ L → s i ≠ s (i + 2))
    (hcov : ∀ i < L, s i ∈ A ∨ s (i + 1) ∈ A) :
    ∀ n i, i + n ≤ L → s i ∈ T.graph.verts → s (i + n) ∈ T.graph.verts →
      (s i ∈ Subtype.val '' T.cone a ↔ s (i + n) ∈ Subtype.val '' T.cone a) := by
  have hAT : ∀ x ∈ A, x ∈ T.graph.verts := fun x hx => by
    obtain ⟨⟨x', _, rfl⟩, _⟩ := hA x hx
    exact x'.property
  have join : ∀ {x t : V} (hx : x ∈ T.graph.verts) (ht : t ∈ T.graph.verts),
      T.IsJoin F ⟨x, hx⟩ ⟨t, ht⟩ → x ∈ A ∨ t ∈ A →
      (x ∈ Subtype.val '' T.cone a ↔ t ∈ Subtype.val '' T.cone a) := by
    intro x t hx ht hj hxt
    rw [T.mem_image_cone_iff hx, T.mem_image_cone_iff ht]
    rcases hxt with h | h
    · exact T.mem_cone_iff_of_join hA ha h hj
    · exact (T.mem_cone_iff_of_join hA ha h (T.isJoin_symm hj)).symm
  have edge : ∀ i < L, ∀ (hi : s i ∈ T.graph.verts) (hj : s (i + 1) ∈ T.graph.verts),
      T.IsJoin F ⟨s i, hi⟩ ⟨s (i + 1), hj⟩ := fun i hiL hi hj =>
    ⟨fun h => (F.adj_sub (hs i hiL)).ne (congrArg Subtype.val h), Or.inl (hs i hiL)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn hi hj
    obtain rfl | rfl | h2 : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
    · rfl
    · exact join hi hj (edge i (by omega) hi hj) (hcov i (by omega))
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      by_cases h1 : s (i + 1) ∈ T.graph.verts
      · have e1 := join hi h1 (edge i (by omega) hi h1) (hcov i (by omega))
        have hidx : i + 1 + (k + 1) = i + (k + 2) := by omega
        have e2 := ih (k + 1) (by omega) (i + 1) (by omega) h1 (by rw [hidx]; exact hj)
        rw [hidx] at e2
        exact e1.trans e2
      · have hiA : s i ∈ A := (hcov i (by omega)).resolve_right (fun h => h1 (hAT _ h))
        have hi2A : s (i + 2) ∈ A :=
          (hcov (i + 1) (by omega)).resolve_left (fun h => h1 (hAT _ h))
        have hi2 := hAT _ hi2A
        have e1 := join hi hi2
          ⟨fun h => hne i (by omega) (congrArg Subtype.val h),
            Or.inr ⟨s (i + 1), h1, hs i (by omega), hs (i + 1) (by omega)⟩⟩ (Or.inl hiA)
        have hidx : i + 2 + k = i + (k + 2) := by omega
        have e2 := ih k (by omega) (i + 2) (by omega) hi2 (by rw [hidx]; exact hj)
        rw [hidx] at e2
        exact e1.trans e2

/-- GKS §3 Claim 1, the single small cone: on a crown path whose edges all meet `A`, where
every join at a vertex of `A` has cone distance below `m ≥ 1`, all vertices of `A` on the
path lie at the top of one cone of height below `m`. -/
lemma exists_small_cone_of_path [Finite V] {F : G.Subgraph} {A : Set V} {m : ℕ} (hm : 1 ≤ m)
    (hA : ∀ x ∈ A, x ∈ T.top ∧ ∀ v t : T.graph.verts, v.val = x → T.IsJoin F v t →
      T.coneDistance v t < m)
    (s : ℕ → V) (L : ℕ) (hs : ∀ i < L, F.Adj (s i) (s (i + 1)))
    (hne : ∀ i, i + 2 ≤ L → s i ≠ s (i + 2))
    (hcov : ∀ i < L, s i ∈ A ∨ s (i + 1) ∈ A) :
    ∃ a : T.graph.verts, T.coneHeight a < m ∧
      {x ∈ A | ∃ i ≤ L, s i = x} ⊆ Subtype.val '' (T.cone a ∩ T.level T.height) := by
  have anchor : ∀ x : T.graph.verts, T.depth x = T.height →
      ∃ a, T.depth a = T.height + 1 - m ∧ x ∈ T.cone a ∧ T.coneHeight a < m := by
    intro x hx
    obtain ⟨a, hda, hxa⟩ := T.exists_cone_at_depth (w := x) (d := T.height + 1 - m) (by omega)
    have := T.coneHeight_le a
    exact ⟨a, hda, hxa, by omega⟩
  by_cases hex : ∃ i ≤ L, s i ∈ A
  · obtain ⟨i0, hi0, hA0⟩ := hex
    obtain ⟨⟨x0, hx0, hxeq⟩, _⟩ := hA _ hA0
    obtain ⟨a, hda, hxa, hheight⟩ := anchor x0 hx0
    refine ⟨a, hheight, ?_⟩
    rintro x ⟨hxA, j, hj, rfl⟩
    obtain ⟨⟨w, hw, hweq⟩, _⟩ := hA _ hxA
    have hT0 : s i0 ∈ T.graph.verts := hxeq ▸ x0.property
    have hTj : s j ∈ T.graph.verts := hweq ▸ w.property
    have hmem0 : s i0 ∈ Subtype.val '' T.cone a := ⟨x0, hxa, hxeq⟩
    have key : s i0 ∈ Subtype.val '' T.cone a ↔ s j ∈ Subtype.val '' T.cone a := by
      have chain := T.image_cone_iff_along_path hA (le_of_eq hda) s L hs hne hcov
      rcases le_total i0 j with h | h
      · have hidx : i0 + (j - i0) = j := by omega
        have := chain (j - i0) i0 (by omega) hT0 (by rw [hidx]; exact hTj)
        rwa [hidx] at this
      · have hidx : j + (i0 - j) = i0 := by omega
        have := chain (i0 - j) j (by omega) hTj (by rw [hidx]; exact hT0)
        rw [hidx] at this
        exact this.symm
    obtain ⟨w', hw', hw'eq⟩ := key.mp hmem0
    have hww : w' = w := Subtype.ext (hw'eq.trans hweq.symm)
    exact ⟨w', ⟨hw', hww ▸ hw⟩, hw'eq⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩⟩ := T.top_nonempty
    obtain ⟨a, _, _, hheight⟩ := anchor x hx
    refine ⟨a, hheight, ?_⟩
    rintro _ ⟨hxA, j, hj, rfl⟩
    exact absurd ⟨j, hj, hxA⟩ hex

/-- GKS §3 Claim 1, upper bound: in a binary tree, a crown path as in
`exists_small_cone_of_path` meets `A` in at most `2 ^ (m - 1)` vertices. -/
lemma path_marked_ncard_le [Finite V] (hB : T.IsBinary) {F : G.Subgraph} {A : Set V} {m : ℕ}
    (hm : 1 ≤ m)
    (hA : ∀ x ∈ A, x ∈ T.top ∧ ∀ v t : T.graph.verts, v.val = x → T.IsJoin F v t →
      T.coneDistance v t < m)
    (s : ℕ → V) (L : ℕ) (hs : ∀ i < L, F.Adj (s i) (s (i + 1)))
    (hne : ∀ i, i + 2 ≤ L → s i ≠ s (i + 2))
    (hcov : ∀ i < L, s i ∈ A ∨ s (i + 1) ∈ A) :
    {x ∈ A | ∃ i ≤ L, s i = x}.ncard ≤ 2 ^ (m - 1) := by
  obtain ⟨a, ha, hsub⟩ := T.exists_small_cone_of_path hm hA s L hs hne hcov
  calc
    _ ≤ (Subtype.val '' (T.cone a ∩ T.level T.height)).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ 2 ^ T.coneHeight a := T.cone_top_ncard_le hB a
    _ ≤ 2 ^ (m - 1) := pow_le_pow_right₀ (by decide) (by omega)

/-- A vertex of a cone lies at least as deep as the cone's root. -/
lemma depth_le_of_mem_cone {u w : T.graph.verts} (hw : w ∈ T.cone u) :
    T.depth u ≤ T.depth w := by
  obtain ⟨p, hp, hu⟩ := hw
  have h := ((T.mem_support_iff_depth_getVert hp).mp hu).1
  rwa [T.path_length_eq_depth hp] at h

/-- Cone distance never exceeds the height of the tree. -/
lemma coneDistance_le_height [Finite V] (v t : T.graph.verts) :
    T.coneDistance v t ≤ T.height :=
  (T.coneDistance_le_coneHeight (by rw [T.cone_root]; trivial) (by rw [T.cone_root]; trivial)).trans
    ((T.coneHeight_le _).trans (Nat.sub_le _ _))

/-- GKS §3 Claim 2: the `n`-neighbors of a top vertex lie on the `n + 1` levels
`h - n, …, h`. -/
lemma depth_bounds_of_coneDistance [Finite V] {v t : T.graph.verts}
    (hv : T.depth v = T.height) :
    T.height ≤ T.depth t + T.coneDistance v t ∧ T.depth t ≤ T.height := by
  obtain ⟨u, hvu, htu, hu⟩ := T.exists_coneHeight_eq_coneDistance v t
  have h1 := T.depth_sub_le_coneHeight hvu
  have h2 := T.depth_le_of_mem_cone htu
  exact ⟨by omega, T.depth_le_height t⟩

/-- Successive levels of a three-quarter tree grow by a factor at least `3/2`, so `j`
levels higher there are at least `(3/2)^j` times as many vertices (GKS §2, (3)). -/
lemma level_growth_shift [Finite V] (hT : T.IsThreeQuarterTree) {i j : ℕ}
    (hij : i + j ≤ T.height) :
    3 ^ j * (T.level i).ncard ≤ 2 ^ j * (T.level (i + j)).ncard := by
  induction j with
  | zero => simp
  | succ j ih =>
      have h1 := ih (by omega)
      have h2 := T.level_growth hT (i := i + j) (by omega)
      calc 3 ^ (j + 1) * (T.level i).ncard = 3 * (3 ^ j * (T.level i).ncard) := by ring
        _ ≤ 3 * (2 ^ j * (T.level (i + j)).ncard) := Nat.mul_le_mul_left 3 h1
        _ = 2 ^ j * (3 * (T.level (i + j)).ncard) := by ring
        _ ≤ 2 ^ j * (2 * (T.level (i + j + 1)).ncard) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ (j + 1) * (T.level (i + (j + 1))).ncard := by rw [← add_assoc]; ring

/-- A vertex of a cone that is no deeper than the cone's root is the root. -/
lemma eq_of_mem_cone_of_depth_le {u v : T.graph.verts} (hv : v ∈ T.cone u)
    (hd : T.depth v ≤ T.depth u) : v = u := by
  have hle := T.depth_le_of_mem_cone hv
  obtain ⟨p, hp, hu⟩ := hv
  have hget := ((T.mem_support_iff_depth_getVert hp).mp hu).2
  have hlen := T.path_length_eq_depth hp
  rw [show T.depth u = p.length by omega, Walk.getVert_length] at hget
  exact hget

/-- Cones rooted at the same depth are disjoint: a vertex has one ancestor per depth. -/
lemma eq_of_mem_cone_of_depth_eq {u u' w : T.graph.verts} (hu : w ∈ T.cone u)
    (hu' : w ∈ T.cone u') (hd : T.depth u = T.depth u') : u = u' :=
  (T.eq_of_mem_cone_of_depth_le (T.cone_subset_of_common hu hu' hd.le (T.mem_cone_self u'))
    hd.ge).symm

/-- The cones rooted at one level partition the top level: for any set `Y` of tree vertices,
the top vertices of `Y` are counted once over the cones rooted at level `d ≤ height`. -/
lemma sum_cone_top_inter_ncard [Finite V] {d : ℕ} (hd : d ≤ T.height)
    (Y : Set T.graph.verts) :
    ∑ u ∈ (T.level d).toFinite.toFinset, (T.cone u ∩ T.level T.height ∩ Y).ncard =
      (T.level T.height ∩ Y).ncard := by
  classical
  let anc : T.graph.verts → T.graph.verts := fun w =>
    if h : d ≤ T.depth w then (T.exists_cone_at_depth h).choose else T.root
  have hanc : ∀ w, d ≤ T.depth w → T.depth (anc w) = d ∧ w ∈ T.cone (anc w) := by
    intro w h
    simp only [anc, h, ↓reduceDIte]
    exact (T.exists_cone_at_depth h).choose_spec
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _),
    Finset.card_eq_sum_card_fiberwise (f := anc) (t := (T.level d).toFinite.toFinset)]
  · apply Finset.sum_congr rfl
    intro u hu
    have hu' : T.depth u = d := by simpa [level] using hu
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1
    ext w
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨hwc, hwh⟩, hwy⟩
      have hwh' : T.depth w = T.height := hwh
      obtain ⟨h1, h2⟩ := hanc w (by omega)
      exact ⟨⟨hwh, hwy⟩, T.eq_of_mem_cone_of_depth_eq h2 hwc (h1.trans hu'.symm)⟩
    · rintro ⟨⟨hwh, hwy⟩, rfl⟩
      have hwh' : T.depth w = T.height := hwh
      exact ⟨⟨(hanc w (by omega)).2, hwh⟩, hwy⟩
  · intro w hw
    simp only [Set.mem_inter_iff, Set.Finite.coe_toFinset] at hw ⊢
    have hwh' : T.depth w = T.height := hw.1
    exact (hanc w (by omega)).1

/-- GKS §3 before Claim 4: a vertex `x` is *branching* for a set `Z` of (top) vertices when
two distinct children of `x` both have a vertex of `Z` in their cones, i.e. neither the left
nor the right subtree above `x` misses `Z`. -/
def IsBranching (Z : Set V) (x : T.graph.verts) : Prop :=
  ∃ c₁ ∈ T.children x, ∃ c₂ ∈ T.children x, c₁ ≠ c₂ ∧
    (∃ z ∈ T.cone c₁, z.val ∈ Z) ∧ (∃ z ∈ T.cone c₂, z.val ∈ Z)

/-- A strictly deeper vertex of a cone lies in the cone of one of the cone root's children:
the first step of the root path below it. -/
lemma exists_child_of_mem_cone {x w : T.graph.verts} (hw : w ∈ T.cone x)
    (hd : T.depth x < T.depth w) : ∃ c ∈ T.children x, w ∈ T.cone c := by
  obtain ⟨c, hcd, hwc⟩ := T.exists_cone_at_depth (w := w) (d := T.depth x + 1) hd
  refine ⟨c, ⟨?_, hcd⟩, hwc⟩
  have hcx : c ∈ T.cone x := T.cone_subset_of_common hw hwc (by omega) (T.mem_cone_self c)
  obtain ⟨p, hp, hxp⟩ := hcx
  have hlen := T.path_length_eq_depth hp
  have hget := ((T.mem_support_iff_depth_getVert hp).mp hxp).2
  have hadj := p.adj_getVert_succ (i := T.depth x) (by omega)
  rw [hget, show T.depth x + 1 = p.length by omega, Walk.getVert_length] at hadj
  exact hadj

/-- GKS §3 Claim 4, the greedy path: in a binary tree, from a vertex `x` at `j` levels below
the top whose cone meets a set `Z` of top vertices, follow always the child whose cone holds
the most of `Z`. The `Z`-count at most halves at a branching vertex and stays the same
elsewhere, so `|cone x ∩ Z| ≤ 2 ^ t` with `t` the number of branching vertices on the path. -/
lemma exists_greedy_path [Finite V] (hB : T.IsBinary) (Z : Set V) (hZ : Z ⊆ T.top) :
    ∀ j (x : T.graph.verts), T.depth x + j = T.height →
      0 < (T.cone x ∩ Subtype.val ⁻¹' Z).ncard →
      ∃ y : ℕ → T.graph.verts, y 0 = x ∧ (∀ r < j, y (r + 1) ∈ T.children (y r)) ∧
        (∀ r ≤ j, T.depth (y r) = T.depth x + r) ∧
        (T.cone x ∩ Subtype.val ⁻¹' Z).ncard ≤
          2 ^ ((Finset.range (j + 1)).filter (fun r => T.IsBranching Z (y r))).card := by
  classical
  set Zs : Set T.graph.verts := Subtype.val ⁻¹' Z with hZs
  have htopdepth : ∀ w ∈ Zs, T.depth w = T.height := by
    intro w hw
    obtain ⟨w', hw', hww⟩ := hZ hw
    rw [← Subtype.ext hww]
    exact hw'
  intro j
  induction j with
  | zero =>
    intro x hx _
    refine ⟨fun _ => x, rfl, fun r hr => absurd hr (Nat.not_lt_zero r),
      fun r hr => by simp [Nat.le_zero.mp hr], ?_⟩
    have hsub : T.cone x ∩ Zs ⊆ {x} := by
      rintro w ⟨hwx, hwZ⟩
      exact T.eq_of_mem_cone_of_depth_le hwx (by rw [htopdepth w hwZ]; omega)
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (by rw [Set.ncard_singleton]; exact Nat.one_le_two_pow)
  | succ j ih =>
    intro x hx hpos
    let f : T.graph.verts → ℕ := fun c => (T.cone c ∩ Zs).ncard
    let kids := (T.children x).toFinite.toFinset
    have hkids : ∀ c, c ∈ kids ↔ c ∈ T.children x := fun c => Set.Finite.mem_toFinset _
    obtain ⟨w0, hw0x, hw0Z⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
    have hcover : ∀ w ∈ T.cone x ∩ Zs, ∃ c ∈ T.children x, w ∈ T.cone c := by
      rintro w ⟨hwx, hwZ⟩
      exact T.exists_child_of_mem_cone hwx (by rw [htopdepth w hwZ]; omega)
    obtain ⟨c0, hc0, _⟩ := hcover w0 ⟨hw0x, hw0Z⟩
    obtain ⟨c, hc, hcmax⟩ := Finset.exists_max_image kids f ⟨c0, (hkids c0).mpr hc0⟩
    rw [hkids] at hc
    have hstep : f x ≤ (if T.IsBranching Z x then 2 else 1) * f c := by
      split_ifs with hbr
      · have hsub : T.cone x ∩ Zs ⊆ ⋃ c' ∈ kids, T.cone c' ∩ Zs := by
          intro w hw
          obtain ⟨c', hc', hwc'⟩ := hcover w hw
          exact Set.mem_iUnion₂.mpr ⟨c', (hkids c').mpr hc', hwc', hw.2⟩
        calc f x ≤ (⋃ c' ∈ kids, T.cone c' ∩ Zs).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ ∑ c' ∈ kids, f c' := Finset.set_ncard_biUnion_le _ _
          _ ≤ ∑ _c' ∈ kids, f c := Finset.sum_le_sum hcmax
          _ = kids.card * f c := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 2 * f c := by
            refine Nat.mul_le_mul_right _ ?_
            rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
            exact hB x
      · rw [one_mul]
        refine Set.ncard_le_ncard (fun w hw => ⟨?_, hw.2⟩) (Set.toFinite _)
        obtain ⟨c', hc', hwc'⟩ := hcover w hw
        by_contra hwc
        have hne : c' ≠ c := fun h => hwc (h ▸ hwc')
        have hfc' : 0 < f c' := (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hwc', hw.2⟩
        have hfc : 0 < f c := hfc'.trans_le (hcmax c' ((hkids c').mpr hc'))
        obtain ⟨z, hzc, hzZ⟩ := Set.nonempty_of_ncard_ne_zero hfc.ne'
        exact hbr ⟨c', hc', c, hc, hne, ⟨w, hwc', hw.2⟩, ⟨z, hzc, hzZ⟩⟩
    have hcpos : 0 < f c := by
      by_contra! h
      have : f c = 0 := by omega
      rw [this, mul_zero] at hstep
      have h0 : (T.cone x ∩ Zs).ncard ≤ 0 := hstep
      omega
    have hcd : T.depth c = T.depth x + 1 := hc.2
    obtain ⟨y', hy0, hychild, hydepth, hycount⟩ := ih c (by omega) hcpos
    refine ⟨fun r => match r with | 0 => x | r + 1 => y' r, rfl, ?_, ?_, ?_⟩
    · intro r hr
      cases r with
      | zero => simpa [hy0] using hc
      | succ r => exact hychild r (by omega)
    · intro r hr
      cases r with
      | zero => simp
      | succ r =>
        show T.depth (y' r) = _
        rw [hydepth r (by omega), hcd]
        ring
    · have hcount : ((Finset.range (j + 1 + 1)).filter (fun r => T.IsBranching Z
            (match r with | 0 => x | r + 1 => y' r))).card =
          ((Finset.range (j + 1)).filter (fun r => T.IsBranching Z (y' r))).card +
            (if T.IsBranching Z x then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
      rw [hcount, pow_add]
      calc f x ≤ (if T.IsBranching Z x then 2 else 1) * f c := hstep
        _ ≤ (if T.IsBranching Z x then 2 else 1) * 2 ^ ((Finset.range (j + 1)).filter
              (fun r => T.IsBranching Z (y' r))).card := Nat.mul_le_mul_left _ hycount
        _ = _ := by split_ifs <;> ring

end GksRootedTree

/-- GKS Lemma 2: prune the crown precursor while retaining enough marked top
vertices relative to both the top layer and the resulting crown. -/
lemma GksRootedTree.exists_crown {V : Type*} [Fintype V] {G : SimpleGraph V}
    (T : GksRootedTree G) (hT : T.IsMaximalThreeQuarterTree) (k : ℕ) (hk : 0 < k)
    (hG : k + 2 ≤ G.minDegree) :
    ∃ F : G.Subgraph, F.verts.Nonempty ∧
      (∀ v w, F.Adj v w → ¬ T.graph.Adj v w ∧ (v ∈ T.top ∨ w ∈ T.top)) ∧
      (k : ℝ) / 72 ≤ (F.coe.minDegree : ℝ) ∧
      T.top.ncard ≤ 16 * (F.verts ∩ T.top).ncard ∧
      F.verts.ncard ≤ 72 * (F.verts ∩ T.top).ncard := by
  obtain ⟨P, X, hXP, hXT, hedge, hdeg, htop, hP⟩ := T.exists_crownPrecursor hT
  have hXne : X.Nonempty := by
    by_contra! h
    rw [h, Set.ncard_empty] at hP
    omega
  have hbudget : 4 * ((k : ℝ) / 72) * (P.verts.ncard : ℝ) ≤ k * X.ncard := by
    have hP' : (P.verts.ncard : ℝ) ≤ 18 * (X.ncard : ℝ) := by exact_mod_cast hP.le
    nlinarith [mul_le_mul_of_nonneg_left hP' (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
  obtain ⟨F, hF, hne, hmin, hmark, _⟩ :=
    Lemmas.exists_marked_degree_core_with_edge_cover P X hXP hXne k hk ((k : ℝ) / 72) hbudget
      (fun v hv => by
        have hmin := hG.trans (G.minDegree_le_degree v)
        rw [← G.ncard_neighborSet] at hmin
        have hprecursor := hdeg v hv
        omega)
  refine ⟨F, hne, ?_, hmin, ?_, ?_⟩
  · intro v w hvw
    obtain ⟨hdisj, hmeet⟩ := hedge v w (hF.2 hvw)
    exact ⟨hdisj, hmeet.imp (fun hv => hXT hv) (fun hw => hXT hw)⟩
  · have hretain := Set.ncard_le_ncard (Set.inter_subset_inter_right F.verts hXT)
    omega
  · have hretain := Set.ncard_le_ncard (Set.inter_subset_inter_right F.verts hXT)
    have hverts := Set.ncard_le_ncard hF.1
    omega

/-- GKS §3 Claim 1. Let `T` be a binary rooted tree and `F` a subgraph whose marked top
vertices `X = V(F) ∩ top(T)` have `F`-degree at least `k` and make up at least `1/72` of
`V(F)` (as for a crown). If `2 ^ m + 2` is at most the GKS path parameter `p(G, ε)` with
`ε δ(G) ≤ k / 576` and `m ≥ 1`, then at least half of `X` has an `i`-neighbor for some
`i ≥ m`. Otherwise Lemma 1 gives a dense subgraph on the remaining marked vertices whose
longest path meets them in more vertices than the top of a cone of height below `m` holds. -/
lemma GksRootedTree.claim1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (T : GksRootedTree G) (hB : T.IsBinary) (F : G.Subgraph)
    (hFX : F.verts.ncard ≤ 72 * (F.verts ∩ T.top).ncard)
    (k : ℕ) (hk : 0 < k) (hdeg : ∀ v ∈ F.verts ∩ T.top, k ≤ (F.neighborSet v).ncard)
    (ε : ℝ) (hε : ε * (G.minDegree : ℝ) ≤ (k : ℝ) / 576)
    (m : ℕ) (hm : 1 ≤ m) (hmp : 2 ^ m + 2 ≤ gksPathOrder G ε) :
    (F.verts ∩ T.top).ncard ≤
      2 * (F.verts ∩ T.top ∩ ⋃ i ≥ m, T.topWithNeighbor F i).ncard := by
  set X := F.verts ∩ T.top with hX
  set X' := X ∩ ⋃ i ≥ m, T.topWithNeighbor F i with hX'
  set A := X \ X' with hAdef
  by_contra! hlt
  have hsplit : X.ncard = A.ncard + X'.ncard := by
    have := Set.ncard_sdiff_add_ncard_of_subset (s := X') (t := X) Set.inter_subset_left
    rw [← hAdef] at this
    omega
  have hAF : A ⊆ F.verts := fun x hx => hx.1.1
  have hAne : A.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hbudget : 4 * ((k : ℝ) / 576) * (F.verts.ncard : ℝ) ≤ k * A.ncard := by
    have h1 : (F.verts.ncard : ℝ) ≤ 144 * A.ncard := by
      exact_mod_cast (by omega : F.verts.ncard ≤ 144 * A.ncard)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_le_mul_of_nonneg_left h1 hk0]
  obtain ⟨H, hHF, hHne, hHdeg, _, hHcov⟩ :=
    Lemmas.exists_marked_degree_core_with_edge_cover F A hAF hAne k hk ((k : ℝ) / 576)
      hbudget (fun v hv => hdeg v hv.1)
  have hA : ∀ x ∈ A, x ∈ T.top ∧ ∀ v t : T.graph.verts, v.val = x → T.IsJoin F v t →
      T.coneDistance v t < m := by
    intro x hx
    refine ⟨hx.1.2, fun v t hv hj => ?_⟩
    by_contra! hge
    exact hx.2 ⟨hx.1, Set.mem_iUnion₂.mpr ⟨_, hge, hx.1.1, hx.1.2, v, t, hv, hj, rfl⟩⟩
  have hP := gksPathOrder_le H hHne (hε.trans hHdeg)
  have : Nonempty H.verts := hHne.to_subtype
  obtain ⟨u, w, p, hp, hplen⟩ := longestPathOrder_attained H.coe
  let s : ℕ → V := fun i => (p.getVert i).val
  have hs : ∀ i < p.length, F.Adj (s i) (s (i + 1)) := fun i hi =>
    hHF.2 (p.adj_getVert_succ hi)
  have hinj : ∀ i ≤ p.length, ∀ j ≤ p.length, s i = s j → i = j := fun i hi j hj h =>
    hp.getVert_injOn hi hj (Subtype.ext h)
  have hcov : ∀ i < p.length, s i ∈ A ∨ s (i + 1) ∈ A := fun i hi =>
    hHcov _ _ (p.adj_getVert_succ hi)
  have hupper := T.path_marked_ncard_le hB hm hA s p.length hs
    (fun i hi h => by have := hinj i (by omega) (i + 2) hi h; omega) hcov
  have hlower : p.length ≤ 2 * {x ∈ A | ∃ i ≤ p.length, s i = x}.ncard := by
    refine (Lemmas.le_two_mul_card_filter_of_cover A s p.length hcov).trans
      (Nat.mul_le_mul_left 2 ?_)
    rw [← Finset.card_image_of_injOn (f := s), ← Set.ncard_coe_finset]
    · apply Set.ncard_le_ncard _ (Set.toFinite _)
      intro x hx
      simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq,
        Finset.mem_range] at hx
      obtain ⟨i, ⟨hi, hiA⟩, rfl⟩ := hx
      exact ⟨hiA, i, by omega, rfl⟩
    · intro i hi j hj h
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
      exact hinj i (by omega) j (by omega) h
  have hpow : 2 * 2 ^ (m - 1) = 2 ^ m := by
    rw [← pow_succ']
    congr 1
    omega
  omega

/-- GKS Lemma 2 with a natural-number degree bound: every vertex of the crown has
`F`-degree at least `k / 72` (natural division), the form `claim1` takes. -/
lemma GksRootedTree.exists_crown_nat {V : Type*} [Fintype V] {G : SimpleGraph V}
    (T : GksRootedTree G) (hT : T.IsMaximalThreeQuarterTree) (k : ℕ) (hk : 0 < k)
    (hG : k + 2 ≤ G.minDegree) :
    ∃ F : G.Subgraph, F.verts.Nonempty ∧
      (∀ v w, F.Adj v w → ¬ T.graph.Adj v w ∧ (v ∈ T.top ∨ w ∈ T.top)) ∧
      (∀ v ∈ F.verts, k / 72 ≤ (F.neighborSet v).ncard) ∧
      T.top.ncard ≤ 16 * (F.verts ∩ T.top).ncard ∧
      F.verts.ncard ≤ 72 * (F.verts ∩ T.top).ncard := by
  obtain ⟨F, hne, hedge, hmin, htop, hverts⟩ := T.exists_crown hT k hk hG
  refine ⟨F, hne, hedge, fun v hv => ?_, htop, hverts⟩
  have hdeg : F.coe.minDegree ≤ (F.neighborSet v).ncard := by
    refine (F.coe.minDegree_le_degree ⟨v, hv⟩).trans_eq ?_
    rw [F.coe_degree, SimpleGraph.Subgraph.degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hk72 : (k : ℝ) ≤ 72 * ((F.neighborSet v).ncard : ℝ) := by
    have : (F.coe.minDegree : ℝ) ≤ (F.neighborSet v).ncard := by exact_mod_cast hdeg
    linarith
  exact Nat.div_le_of_le_mul (by exact_mod_cast hk72)

/-- GKS §3 Claim 2. Under the hypotheses of `claim1` (with `m ≥ 2` and a nonempty `F`),
there are `n ≥ m`, a level `ℓ ∈ [h - n, h]` and a set `Z` of marked top vertices with
`|X| ≤ 2 n² (n + 1) |Z|`, every vertex of which has an `n`-neighbor at level `ℓ`.
First `|X'| ≤ n² |X_n|` for some `n` since `∑_{i ≥ 2} 1 / i² ≤ 1`, then the `n`-neighbors
lie on `n + 1` levels. -/
lemma GksRootedTree.claim2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (T : GksRootedTree G) (hB : T.IsBinary) (F : G.Subgraph) (hF : F.verts.Nonempty)
    (hFX : F.verts.ncard ≤ 72 * (F.verts ∩ T.top).ncard)
    (k : ℕ) (hk : 0 < k) (hdeg : ∀ v ∈ F.verts ∩ T.top, k ≤ (F.neighborSet v).ncard)
    (ε : ℝ) (hε : ε * (G.minDegree : ℝ) ≤ (k : ℝ) / 576)
    (m : ℕ) (hm : 2 ≤ m) (hmp : 2 ^ m + 2 ≤ gksPathOrder G ε) :
    ∃ n ≥ m, n ≤ T.height ∧ ∃ ℓ : ℕ, ℓ ≤ T.height ∧ T.height ≤ ℓ + n ∧
      ∃ Z ⊆ F.verts ∩ T.top, (F.verts ∩ T.top).ncard ≤ 2 * n ^ 2 * (n + 1) * Z.ncard ∧
        ∀ x ∈ Z, ∃ v t : T.graph.verts, v.val = x ∧ T.IsJoin F v t ∧
          T.coneDistance v t = n ∧ T.depth t = ℓ := by
  have h1 := T.claim1 hB F hFX k hk hdeg ε hε m (by omega) hmp
  set X := F.verts ∩ T.top with hX
  set X' := X ∩ ⋃ i ≥ m, T.topWithNeighbor F i with hX'
  have hXne : X.Nonempty := Set.nonempty_of_ncard_ne_zero (by
    have := (Set.ncard_pos (Set.toFinite _)).mpr hF
    omega)
  have hX'ne : X'.Nonempty := Set.nonempty_of_ncard_ne_zero (by
    have := (Set.ncard_pos (Set.toFinite _)).mpr hXne
    omega)
  -- a top vertex with a join is the value of a vertex at the top depth
  have htopdepth : ∀ v : T.graph.verts, v.val ∈ T.top → T.depth v = T.height := by
    rintro v ⟨w, hw, hwv⟩
    rw [← Subtype.ext hwv]
    exact hw
  obtain ⟨n, hn, hXn⟩ := Lemmas.exists_le_sq_mul_ncard_inter_of_cover (Set.toFinite X')
    hX'ne (Finset.Icc m T.height) (T.topWithNeighbor F) (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx.2
      obtain ⟨_, _, v, t, _, _, hd⟩ := id hxi
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi, hd ▸ T.coneDistance_le_height v t⟩,
        hxi⟩)
    (fun i hi => hm.trans (Finset.mem_Icc.mp hi).1)
  rw [Finset.mem_Icc] at hn
  set A := X' ∩ T.topWithNeighbor F n with hA
  have hAne : A.Nonempty := Set.nonempty_of_ncard_ne_zero (by
    have := (Set.ncard_pos (Set.toFinite _)).mpr hX'ne
    intro h0
    rw [h0] at hXn
    omega)
  let B : ℕ → Set V := fun j => {x | ∃ v t : T.graph.verts, v.val = x ∧ T.IsJoin F v t ∧
    T.coneDistance v t = n ∧ T.depth t = T.height - j}
  obtain ⟨j, hj, hZ⟩ := Lemmas.exists_le_card_mul_ncard_inter_of_cover (Set.toFinite A)
    hAne (Finset.range (n + 1)) B (by
      intro x hx
      obtain ⟨_, hxtop, v, t, hv, hj, hd⟩ := hx.2
      have hb := T.depth_bounds_of_coneDistance (t := t) (htopdepth v (hv ▸ hxtop))
      refine Set.mem_iUnion₂.mpr ⟨T.height - T.depth t, Finset.mem_range.mpr (by omega),
        v, t, hv, hj, hd, by omega⟩)
  rw [Finset.card_range] at hZ
  rw [Finset.mem_range] at hj
  refine ⟨n, hn.1, hn.2, T.height - j, Nat.sub_le _ _, by omega, A ∩ B j,
    fun x hx => hx.1.1.1, ?_, fun x hx => hx.2⟩
  have hAX : (X' ∩ T.topWithNeighbor F n).ncard = A.ncard := rfl
  calc X.ncard ≤ 2 * X'.ncard := h1
    _ ≤ 2 * (n ^ 2 * A.ncard) := Nat.mul_le_mul_left 2 hXn
    _ ≤ 2 * (n ^ 2 * ((n + 1) * (A ∩ B j).ncard)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hZ)
    _ = 2 * n ^ 2 * (n + 1) * (A ∩ B j).ncard := by ring

/-- GKS §3 Claim 3, the threshold `n₀`: for large `n`,
`1056 n² (n + 1) (8/9)^(n-1) < 1`, i.e. `g(n) > 1 / (33 n² (n + 1))` in (7). -/
lemma claim3_threshold :
    ∃ n₀, ∀ n ≥ n₀, 1056 * n ^ 2 * (n + 1) * 8 ^ (n - 1) < 9 ^ (n - 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Lemmas.eventually_mul_pow_mul_pow_lt_pow (1056 * 16) 3 8 9
    (by norm_num))
  refine ⟨N + 2, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm := hN m (by omega)
  rw [Nat.add_sub_cancel]
  have hpoly : (m + 1) ^ 2 * (m + 1 + 1) ≤ 16 * m ^ 3 := by
    have h1 : 1 ≤ m := by omega
    nlinarith [h1, Nat.mul_le_mul h1 h1]
  calc 1056 * (m + 1) ^ 2 * (m + 1 + 1) * 8 ^ m
        = 1056 * ((m + 1) ^ 2 * (m + 1 + 1)) * 8 ^ m := by ring
    _ ≤ 1056 * (16 * m ^ 3) * 8 ^ m := by gcongr
    _ = 1056 * 16 * m ^ 3 * 8 ^ m := by ring
    _ < 9 ^ m := hm

/-- GKS §3 Claim 3. In a three-quarter tree, let `Z` be a set of top vertices with
`|top T| ≤ 32 n² (n + 1) |Z|` (from `claim2` and `|top T| ≤ 16 |X|`) and `n` past the
threshold `1056 n² (n + 1) 8^(n-1) < 9^(n-1)`. Then some cone `S` of height `n - 1`
(rooted at depth `height - (n - 1)`) has (a) `|top S| ≥ (4/3)^(n-1)` and
(b) `|top S| < 33 n² (n + 1) |top S ∩ Z|`. Small cones hold at most
`|L_{h-n+1}| (4/3)^(n-1) ≤ |top T| (8/9)^(n-1)` top vertices; averaging over the large ones. -/
lemma GksRootedTree.claim3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (T : GksRootedTree G) (hT : T.IsThreeQuarterTree) (Z : Set V) (hZ : Z ⊆ T.top)
    (n : ℕ) (hnh : n - 1 ≤ T.height)
    (hZn : T.top.ncard ≤ 32 * n ^ 2 * (n + 1) * Z.ncard)
    (hbig : 1056 * n ^ 2 * (n + 1) * 8 ^ (n - 1) < 9 ^ (n - 1)) :
    ∃ s : T.graph.verts, T.depth s + (n - 1) = T.height ∧
      4 ^ (n - 1) ≤ 3 ^ (n - 1) * (Subtype.val '' (T.cone s ∩ T.level T.height)).ncard ∧
      (Subtype.val '' (T.cone s ∩ T.level T.height)).ncard <
        33 * n ^ 2 * (n + 1) * (Subtype.val '' (T.cone s ∩ T.level T.height) ∩ Z).ncard := by
  classical
  set j := n - 1 with hj
  set N := n ^ 2 * (n + 1) with hN
  set H := T.height with hH
  set d := H - j with hd
  have hdj : d + j = H := by omega
  let L := (T.level d).toFinite.toFinset
  let Zs : Set T.graph.verts := Subtype.val ⁻¹' Z
  let a : T.graph.verts → ℕ := fun u => (T.cone u ∩ T.level H).ncard
  let z : T.graph.verts → ℕ := fun u => (T.cone u ∩ T.level H ∩ Zs).ncard
  have ha : ∀ u, (Subtype.val '' (T.cone u ∩ T.level H)).ncard = a u := fun u =>
    Set.ncard_image_of_injective _ Subtype.val_injective
  have hz : ∀ u, (Subtype.val '' (T.cone u ∩ T.level H) ∩ Z).ncard = z u := fun u => by
    rw [← Set.image_inter_preimage]
    exact Set.ncard_image_of_injective _ Subtype.val_injective
  have hza : ∀ u, z u ≤ a u := fun u => Set.ncard_le_ncard Set.inter_subset_left
  set t := (T.level H).ncard with ht
  have htop : T.top.ncard = t := Set.ncard_image_of_injective _ Subtype.val_injective
  have hZc : Z.ncard = (T.level H ∩ Zs).ncard := by
    have : Z = Subtype.val '' (T.level H ∩ Zs) := by
      rw [Set.image_inter_preimage]
      exact (Set.inter_eq_right.mpr hZ).symm
    rw [this]
    exact Set.ncard_image_of_injective _ Subtype.val_injective
  have hsumA : ∑ u ∈ L, a u = t := by
    have := T.sum_cone_top_inter_ncard (d := d) (by omega) Set.univ
    simpa only [Set.inter_univ] using this
  have hsumZ : ∑ u ∈ L, z u = Z.ncard := by
    rw [hZc]; exact T.sum_cone_top_inter_ncard (d := d) (by omega) Zs
  have htpos : 0 < t := by
    rw [← htop]; exact (Set.ncard_pos (Set.toFinite _)).mpr T.top_nonempty
  -- small and large cones
  let small : T.graph.verts → Prop := fun u => 3 ^ j * a u < 4 ^ j
  let Ls := L.filter small
  let Ll := L.filter (fun u => ¬ small u)
  have hsplitA : ∑ u ∈ Ls, a u + ∑ u ∈ Ll, a u = t :=
    (Finset.sum_filter_add_sum_filter_not L small a).trans hsumA
  have hsplitZ : ∑ u ∈ Ls, z u + ∑ u ∈ Ll, z u = Z.ncard :=
    (Finset.sum_filter_add_sum_filter_not L small z).trans hsumZ
  have hLsZ : ∑ u ∈ Ls, z u ≤ ∑ u ∈ Ls, a u := Finset.sum_le_sum fun u _ => hza u
  have hLcard : L.card = (T.level d).ncard := (Set.ncard_eq_toFinset_card _ _).symm
  have hsmall : 3 ^ j * ∑ u ∈ Ls, a u ≤ L.card * 4 ^ j := by
    rw [Finset.mul_sum]
    calc ∑ u ∈ Ls, 3 ^ j * a u ≤ ∑ _u ∈ Ls, 4 ^ j :=
          Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2.le
      _ = Ls.card * 4 ^ j := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L.card * 4 ^ j := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hgrow : 3 ^ j * L.card ≤ 2 ^ j * t := by
    rw [hLcard, ht, ← hdj]; exact T.level_growth_shift hT (by omega)
  have h98 : 9 ^ j * ∑ u ∈ Ls, a u ≤ 8 ^ j * t := by
    calc 9 ^ j * ∑ u ∈ Ls, a u = 3 ^ j * (3 ^ j * ∑ u ∈ Ls, a u) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ 3 ^ j * (L.card * 4 ^ j) := Nat.mul_le_mul_left _ hsmall
      _ = (3 ^ j * L.card) * 4 ^ j := by ring
      _ ≤ (2 ^ j * t) * 4 ^ j := Nat.mul_le_mul_right _ hgrow
      _ = 8 ^ j * t := by rw [show (8 : ℕ) = 2 * 4 by norm_num, mul_pow]; ring
  have hlost : 1056 * N * ∑ u ∈ Ls, a u < t := by
    have hpos : 0 < 9 ^ j := by positivity
    refine Nat.lt_of_mul_lt_mul_left (a := 9 ^ j) ?_
    calc 9 ^ j * (1056 * N * ∑ u ∈ Ls, a u) = 1056 * N * (9 ^ j * ∑ u ∈ Ls, a u) := by ring
      _ ≤ 1056 * N * (8 ^ j * t) := Nat.mul_le_mul_left _ h98
      _ = (1056 * N * 8 ^ j) * t := by ring
      _ < 9 ^ j * t := Nat.mul_lt_mul_of_pos_right (by simpa only [hN, mul_assoc] using hbig) htpos
  have hZn' : t ≤ 32 * N * Z.ncard := by rw [← htop]; simpa only [hN, mul_assoc] using hZn
  have hkey : ∑ u ∈ Ll, a u < ∑ u ∈ Ll, 33 * N * z u := by
    rw [← Finset.mul_sum]
    have e1 : 33 * N * ∑ u ∈ Ll, z u + 33 * N * ∑ u ∈ Ls, z u = 33 * N * Z.ncard := by
      rw [← hsplitZ]; ring
    have e2 : N * ∑ u ∈ Ls, z u ≤ N * ∑ u ∈ Ls, a u := Nat.mul_le_mul_left _ hLsZ
    have e3 : 1056 * N * ∑ u ∈ Ls, a u = 1056 * (N * ∑ u ∈ Ls, a u) := by ring
    have e4 : 32 * N * Z.ncard = 32 * (N * Z.ncard) := by ring
    have e5 : 33 * N * Z.ncard = 33 * (N * Z.ncard) := by ring
    have e6 : 33 * N * ∑ u ∈ Ls, z u = 33 * (N * ∑ u ∈ Ls, z u) := by ring
    omega
  obtain ⟨u, hu, hlt⟩ := Finset.exists_lt_of_sum_lt hkey
  obtain ⟨huL, hularge⟩ := Finset.mem_filter.mp hu
  have hud : T.depth u = d := (Set.Finite.mem_toFinset _).mp huL
  refine ⟨u, by omega, ?_, ?_⟩
  · rw [ha]; exact not_lt.mp hularge
  · rw [ha, hz]; simpa only [hN, mul_assoc] using hlt

/-- GKS §3, Claims 1–3 chained. For a binary maximal three-quarter tree `T` and `k ≥ 72` with
`k + 2 ≤ δ(G)`, take the crown `F` of Lemma 2 (`exists_crown_nat`, degrees `≥ k / 72`), Claim 2's
`n ≥ m`, level `ℓ` and set `Z` of marked top vertices with `n`-neighbors at level `ℓ`; then
`|top T| ≤ 16 |X| ≤ 32 n² (n + 1) |Z|` and Claim 3 gives the cone `S` rooted at `s`, of height
`n - 1`, with `(4/3)^(n-1) ≤ |top S|` and `|top S| < 33 n² (n + 1) |top S ∩ Z|`. -/
lemma GksRootedTree.claims_one_to_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (T : GksRootedTree G) (hT : T.IsMaximalThreeQuarterTree) (hB : T.IsBinary)
    (k : ℕ) (hk : 72 ≤ k) (hG : k + 2 ≤ G.minDegree)
    (ε : ℝ) (hε : ε * (G.minDegree : ℝ) ≤ ((k / 72 : ℕ) : ℝ) / 576)
    (m : ℕ) (hm : 2 ≤ m) (hmp : 2 ^ m + 2 ≤ gksPathOrder G ε)
    (hbig : ∀ n ≥ m, 1056 * n ^ 2 * (n + 1) * 8 ^ (n - 1) < 9 ^ (n - 1)) :
    ∃ F : G.Subgraph, (∀ v w, F.Adj v w → ¬ T.graph.Adj v w ∧ (v ∈ T.top ∨ w ∈ T.top)) ∧
      ∃ n ≥ m, n ≤ T.height ∧ ∃ ℓ : ℕ, ℓ ≤ T.height ∧ T.height ≤ ℓ + n ∧
        ∃ Z ⊆ F.verts ∩ T.top,
          (∀ x ∈ Z, ∃ v t : T.graph.verts, v.val = x ∧ T.IsJoin F v t ∧
            T.coneDistance v t = n ∧ T.depth t = ℓ) ∧
          ∃ s : T.graph.verts, T.depth s + (n - 1) = T.height ∧
            4 ^ (n - 1) ≤ 3 ^ (n - 1) * (Subtype.val '' (T.cone s ∩ T.level T.height)).ncard ∧
            (Subtype.val '' (T.cone s ∩ T.level T.height)).ncard <
              33 * n ^ 2 * (n + 1) *
                (Subtype.val '' (T.cone s ∩ T.level T.height) ∩ Z).ncard := by
  obtain ⟨F, hFne, hedge, hdeg, htop, hFX⟩ := T.exists_crown_nat hT k (by omega) hG
  obtain ⟨n, hn, hnh, ℓ, hℓ, hℓn, Z, hZ, hXZ, hjoin⟩ :=
    T.claim2 hB F hFne hFX (k / 72) (Nat.div_pos hk (by norm_num))
      (fun v hv => hdeg v hv.1) ε hε m hm hmp
  have hZn : T.top.ncard ≤ 32 * n ^ 2 * (n + 1) * Z.ncard := by
    calc T.top.ncard ≤ 16 * (F.verts ∩ T.top).ncard := htop
      _ ≤ 16 * (2 * n ^ 2 * (n + 1) * Z.ncard) := Nat.mul_le_mul_left 16 hXZ
      _ = 32 * n ^ 2 * (n + 1) * Z.ncard := by ring
  obtain ⟨s, hs, ha, hb⟩ :=
    T.claim3 hT.1 Z (hZ.trans Set.inter_subset_right) n (by omega) hZn (hbig n hn)
  exact ⟨F, hedge, n, hn, hnh, ℓ, hℓ, hℓn, Z, hZ, hjoin, s, hs, ha, hb⟩

/-- GKS §3 Claim 4, the threshold `n₂`: for large `n`,
`(33 n² (n + 1))⁴ 162^(n-1) < 256^(n-1)`, i.e. `(4/3)^(n-1) > 33 n² (n + 1) 2^((n-1)/4)`. -/
lemma claim4_threshold :
    ∃ n₀, ∀ n ≥ n₀, (33 * n ^ 2 * (n + 1)) ^ 4 * 162 ^ (n - 1) < 256 ^ (n - 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Lemmas.eventually_mul_pow_mul_pow_lt_pow ((33 * 16) ^ 4) 12 162 256 (by norm_num))
  refine ⟨N + 2, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm := hN m (by omega)
  rw [Nat.add_sub_cancel]
  have hpoly : (m + 1) ^ 2 * (m + 1 + 1) ≤ 16 * m ^ 3 := by
    have h1 : 1 ≤ m := by omega
    nlinarith [h1, Nat.mul_le_mul h1 h1]
  calc (33 * (m + 1) ^ 2 * (m + 1 + 1)) ^ 4 * 162 ^ m
        = (33 * ((m + 1) ^ 2 * (m + 1 + 1))) ^ 4 * 162 ^ m := by ring
    _ ≤ (33 * (16 * m ^ 3)) ^ 4 * 162 ^ m := by gcongr
    _ = (33 * 16) ^ 4 * m ^ 12 * 162 ^ m := by ring
    _ < 256 ^ m := hm

/-- GKS §3 Claim 4. In a binary tree, let `Z` be a set of top vertices and `S` the cone of
height `n - 1` rooted at `s` from Claim 3: `(4/3)^(n-1) ≤ |top S|` and
`|top S| < 33 n² (n + 1) |top S ∩ Z|`. Past the threshold of `claim4_threshold`, there is a
path `s = x 0, x 1, …, x (n-1)` going down by children to the top of `S` that contains at
least `n / 4` branching vertices (`4 t ≥ n`). The greedy path gives
`|top S ∩ Z| ≤ 2 ^ t`, and `(4/3)^(n-1) < 33 n² (n + 1) 2^t` forces `4 t ≥ n`. -/
lemma GksRootedTree.claim4 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (T : GksRootedTree G) (hB : T.IsBinary) (Z : Set V) (hZ : Z ⊆ T.top)
    (n : ℕ) (hn : 1 ≤ n) (s : T.graph.verts) (hs : T.depth s + (n - 1) = T.height)
    (ha : 4 ^ (n - 1) ≤ 3 ^ (n - 1) * (Subtype.val '' (T.cone s ∩ T.level T.height)).ncard)
    (hb : (Subtype.val '' (T.cone s ∩ T.level T.height)).ncard <
      33 * n ^ 2 * (n + 1) * (Subtype.val '' (T.cone s ∩ T.level T.height) ∩ Z).ncard)
    (hbig : (33 * n ^ 2 * (n + 1)) ^ 4 * 162 ^ (n - 1) < 256 ^ (n - 1)) :
    ∃ x : ℕ → T.graph.verts, x 0 = s ∧ (∀ r < n - 1, x (r + 1) ∈ T.children (x r)) ∧
      T.depth (x (n - 1)) = T.height ∧
      n ≤ 4 * ((Finset.range n).filter (fun r => T.IsBranching Z (x r))).card := by
  classical
  set j := n - 1 with hj
  set M := 33 * n ^ 2 * (n + 1) with hM
  set Zs : Set T.graph.verts := Subtype.val ⁻¹' Z with hZs
  have hZimg : Subtype.val '' (T.cone s ∩ T.level T.height) ∩ Z = Subtype.val '' (T.cone s ∩ Zs) := by
    ext v
    constructor
    · rintro ⟨⟨w, ⟨hws, _⟩, rfl⟩, hvZ⟩
      exact ⟨w, ⟨hws, hvZ⟩, rfl⟩
    · rintro ⟨w, ⟨hws, hwZ⟩, rfl⟩
      refine ⟨⟨w, ⟨hws, ?_⟩, rfl⟩, hwZ⟩
      obtain ⟨w', hw', hww⟩ := hZ hwZ
      rw [← Subtype.ext hww]
      exact hw'
  have hzc : (Subtype.val '' (T.cone s ∩ T.level T.height) ∩ Z).ncard = (T.cone s ∩ Zs).ncard := by
    rw [hZimg]; exact Set.ncard_image_of_injective _ Subtype.val_injective
  rw [hzc] at hb
  have hpos : 0 < (T.cone s ∩ Zs).ncard := by
    by_contra! h
    have : (T.cone s ∩ Zs).ncard = 0 := by omega
    rw [this, mul_zero] at hb
    omega
  obtain ⟨x, hx0, hxchild, hxdepth, hxcount⟩ := T.exists_greedy_path hB Z hZ j s hs hpos
  have hjn : j + 1 = n := by omega
  rw [hjn] at hxcount
  refine ⟨x, hx0, hxchild, by rw [hxdepth j le_rfl, hs], ?_⟩
  set t := ((Finset.range n).filter (fun r => T.IsBranching Z (x r))).card with ht
  by_contra! hlt
  have h1 : 4 ^ j ≤ 3 ^ j * M * 2 ^ t := by
    calc 4 ^ j ≤ 3 ^ j * (Subtype.val '' (T.cone s ∩ T.level T.height)).ncard := ha
      _ ≤ 3 ^ j * (M * (T.cone s ∩ Zs).ncard) := Nat.mul_le_mul_left _ hb.le
      _ ≤ 3 ^ j * (M * 2 ^ t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hxcount)
      _ = 3 ^ j * M * 2 ^ t := by ring
  have h2 : (4 ^ j) ^ 4 ≤ (3 ^ j * M * 2 ^ t) ^ 4 := Nat.pow_le_pow_left h1 4
  have h3 : 2 ^ (4 * t) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e1 : (4 ^ j) ^ 4 = 256 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e2 : (3 ^ j * M * 2 ^ t) ^ 4 = M ^ 4 * 81 ^ j * 2 ^ (4 * t) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j 4, pow_mul, mul_comm t 4]
    norm_num
    ring
  have e3 : M ^ 4 * 81 ^ j * 2 ^ j = M ^ 4 * 162 ^ j := by
    rw [mul_assoc, ← mul_pow]; norm_num
  rw [e1, e2] at h2
  have h4 : M ^ 4 * 81 ^ j * 2 ^ (4 * t) ≤ M ^ 4 * 81 ^ j * 2 ^ j := Nat.mul_le_mul_left _ h3
  omega

namespace GksRootedTree

variable {V : Type*} {G : SimpleGraph V} (T : GksRootedTree G)

/-- A child lies in the cone of its parent. -/
lemma child_mem_cone {u c : T.graph.verts} (hc : c ∈ T.children u) : c ∈ T.cone u := by
  obtain ⟨p, hp, _⟩ := T.isTree.existsUnique_path T.root u
  refine ⟨p.concat hc.1, ?_, ?_⟩
  · apply Walk.isPath_of_length_eq_dist
    rw [Walk.length_concat, T.path_length_eq_depth hp]
    exact hc.2.symm
  · rw [Walk.support_concat]
    simp [p.end_mem_support]

/-- The tree path from the root `u` of a cone down to a vertex `w` of the cone: its length is
the depth difference, and every vertex `y` on it lies in the cone of `u` and below it lies `w`
(`w ∈ cone y`). -/
lemma exists_down_path {u w : T.graph.verts} (hw : w ∈ T.cone u) :
    ∃ q : T.graph.coe.Walk u w, q.IsPath ∧ q.length = T.depth w - T.depth u ∧
      ∀ y ∈ q.support, y ∈ T.cone u ∧ w ∈ T.cone y := by
  obtain ⟨p, hp, hu⟩ := hw
  refine ⟨p.dropUntil u hu, hp.dropUntil hu, ?_, ?_⟩
  · have h1 := congrArg Walk.length (p.take_spec hu)
    rw [Walk.length_append, T.path_length_eq_depth (hp.takeUntil hu),
      T.path_length_eq_depth hp] at h1
    omega
  · intro y hy
    refine ⟨?_, p, hp, (p.support_dropUntil_subset_support hu) hy⟩
    have hspec := p.take_spec hu
    have hq := (p.dropUntil u hu).take_spec hy
    refine ⟨(p.takeUntil u hu).append ((p.dropUntil u hu).takeUntil y hy), ?_, ?_⟩
    · have hpath : ((p.takeUntil u hu).append (((p.dropUntil u hu).takeUntil y hy).append
          ((p.dropUntil u hu).dropUntil y hy))).IsPath := by
        rw [hq, hspec]; exact hp
      rw [Walk.append_assoc] at hpath
      exact hpath.of_append_left
    · exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (p.takeUntil u hu).end_mem_support)

/-- The tree path between vertices `v`, `w` in the cones of two distinct children of `u`
(so `u` is their lowest common ancestor): it goes up from `v` to `u` and down to `w`, has
length `(depth v - depth u) + (depth w - depth u)`, stays in the cone of `u`, and each of its
vertices is an ancestor of `v` or of `w`. -/
lemma exists_path_through_children {u c₁ c₂ v w : T.graph.verts}
    (hc₁ : c₁ ∈ T.children u) (hc₂ : c₂ ∈ T.children u) (hne : c₁ ≠ c₂)
    (hv : v ∈ T.cone c₁) (hw : w ∈ T.cone c₂) :
    ∃ q : T.graph.coe.Walk v w, q.IsPath ∧
      q.length = (T.depth v - T.depth u) + (T.depth w - T.depth u) ∧
      ∀ y ∈ q.support, y ∈ T.cone u ∧ (v ∈ T.cone y ∨ w ∈ T.cone y) := by
  have hcu₁ := T.child_mem_cone hc₁
  have hcu₂ := T.child_mem_cone hc₂
  have hvu : v ∈ T.cone u := T.cone_subset_of_common hcu₁ (T.mem_cone_self c₁)
    (T.depth_le_of_mem_cone hcu₁) hv
  have hwu : w ∈ T.cone u := T.cone_subset_of_common hcu₂ (T.mem_cone_self c₂)
    (T.depth_le_of_mem_cone hcu₂) hw
  obtain ⟨q₁, hq₁, hl₁, hs₁⟩ := T.exists_down_path hvu
  obtain ⟨q₂, hq₂, hl₂, hs₂⟩ := T.exists_down_path hwu
  refine ⟨q₁.reverse.append q₂, ?_, ?_, ?_⟩
  · refine Lemmas.isPath_append_of_inter hq₁.reverse hq₂ fun y hy1 hy2 => ?_
    rw [Walk.support_reverse, List.mem_reverse] at hy1
    by_contra hyu
    obtain ⟨hyu', hvy⟩ := hs₁ y hy1
    obtain ⟨_, hwy⟩ := hs₂ y hy2
    have hd : T.depth u < T.depth y := by
      rcases (T.depth_le_of_mem_cone hyu').lt_or_eq with h | h
      · exact h
      · exact absurd (T.eq_of_mem_cone_of_depth_le hyu' h.ge) hyu
    obtain ⟨c, hc, hyc⟩ := T.exists_child_of_mem_cone hyu' hd
    have hsub : T.cone y ⊆ T.cone c :=
      T.cone_subset_of_common hyc (T.mem_cone_self y) (T.depth_le_of_mem_cone hyc)
    have hcd : T.depth c = T.depth u + 1 := hc.2
    have hcd₁ : T.depth c₁ = T.depth u + 1 := hc₁.2
    have hcd₂ : T.depth c₂ = T.depth u + 1 := hc₂.2
    have e1 := T.eq_of_mem_cone_of_depth_eq (hsub hvy) hv (hcd.trans hcd₁.symm)
    have e2 := T.eq_of_mem_cone_of_depth_eq (hsub hwy) hw (hcd.trans hcd₂.symm)
    exact hne (e1.symm.trans e2)
  · rw [Walk.length_append, Walk.length_reverse, hl₁, hl₂]
  · intro y hy
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hy
    rcases hy with hy | hy
    · exact ⟨(hs₁ y hy).1, Or.inl (hs₁ y hy).2⟩
    · exact ⟨(hs₂ y hy).1, Or.inr (hs₂ y hy).2⟩

/-- `exists_path_through_children` in the ambient graph `G`: a path of `G` between the
ambient vertices, each of whose vertices comes from a tree vertex in the cone of `u` that is an
ancestor of `v` or of `w`. -/
lemma exists_graph_path_through_children {u c₁ c₂ v w : T.graph.verts}
    (hc₁ : c₁ ∈ T.children u) (hc₂ : c₂ ∈ T.children u) (hne : c₁ ≠ c₂)
    (hv : v ∈ T.cone c₁) (hw : w ∈ T.cone c₂) :
    ∃ q : G.Walk v.val w.val, q.IsPath ∧
      q.length = (T.depth v - T.depth u) + (T.depth w - T.depth u) ∧
      ∀ y ∈ q.support, ∃ y' : T.graph.verts, y'.val = y ∧ y' ∈ T.cone u ∧
        (v ∈ T.cone y' ∨ w ∈ T.cone y') := by
  obtain ⟨q, hq, hl, hs⟩ := T.exists_path_through_children hc₁ hc₂ hne hv hw
  refine ⟨q.map T.graph.hom, hq.map Subtype.val_injective, (Walk.length_map _ _).trans hl, ?_⟩
  intro y hy
  have hy' : y ∈ (q.map T.graph.hom).support := hy
  rw [Walk.support_map, List.mem_map] at hy'
  obtain ⟨y', hy', rfl⟩ := hy'
  exact ⟨y', rfl, hs y' hy'⟩

/-- Cones are nested along ancestry: a vertex in the cone of a vertex of `cone u` is in
`cone u`. -/
lemma mem_cone_trans {u v w : T.graph.verts} (hvu : v ∈ T.cone u) (hwv : w ∈ T.cone v) :
    w ∈ T.cone u :=
  T.cone_subset_of_common hvu (T.mem_cone_self v) (T.depth_le_of_mem_cone hvu) hwv

/-- Two distinct vertices of the same depth have a lowest common ancestor `u`: they lie in the
cones of two distinct children of `u`. -/
lemma exists_lca_children {a b : T.graph.verts} (hab : a ≠ b) (hd : T.depth a = T.depth b) :
    ∃ u c₁ c₂, c₁ ∈ T.children u ∧ c₂ ∈ T.children u ∧ c₁ ≠ c₂ ∧
      a ∈ T.cone c₁ ∧ b ∈ T.cone c₂ := by
  classical
  let P : ℕ → Prop := fun d => ∃ u, T.depth u = d ∧ a ∈ T.cone u ∧ b ∈ T.cone u
  have hroot : T.root ∈ T.level 0 := by rw [T.level_zero]; rfl
  have hP0 : P 0 := ⟨T.root, hroot, by simp [T.cone_root], by simp [T.cone_root]⟩
  have hspec : P (Nat.findGreatest P (T.depth a)) :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  obtain ⟨u, hud, hau, hbu⟩ := hspec
  have hlt : T.depth u < T.depth a := by
    rcases (T.depth_le_of_mem_cone hau).lt_or_eq with h | h
    · exact h
    · exfalso
      have e1 := T.eq_of_mem_cone_of_depth_le hau h.ge
      have e2 := T.eq_of_mem_cone_of_depth_le hbu (by rw [← hd]; exact h.ge)
      exact hab (e1.trans e2.symm)
  obtain ⟨c₁, hc₁, hac⟩ := T.exists_child_of_mem_cone hau hlt
  obtain ⟨c₂, hc₂, hbc⟩ := T.exists_child_of_mem_cone hbu (hd ▸ hlt)
  refine ⟨u, c₁, c₂, hc₁, hc₂, ?_, hac, hbc⟩
  rintro rfl
  have hcd : T.depth c₁ = T.depth u + 1 := hc₁.2
  have hca := T.depth_le_of_mem_cone hac
  exact Nat.findGreatest_is_greatest (P := P) (n := T.depth a) (k := T.depth u + 1) (by omega) (by omega)
    ⟨c₁, hcd, hac, hbc⟩

/-- A GKS join from `x` to `t` (an edge of `F`, or two edges of `F` through a vertex `y`
outside the tree) as a path of `G`: of length `1` with support `[x, t]`, or of length `2`
with support `[x, y, t]`; it meets the tree only at its ends. -/
lemma exists_join_path (F : G.Subgraph) {x t : V} (hx : x ∈ T.graph.verts)
    (ht : t ∈ T.graph.verts) (hxt : x ≠ t)
    (h : F.Adj x t ∨ ∃ y ∉ T.graph.verts, F.Adj x y ∧ F.Adj y t) :
    ∃ J : G.Walk x t, J.IsPath ∧ (∀ w ∈ J.support, w ∈ T.graph.verts → w = x ∨ w = t) ∧
      (J.length = 1 ∧ J.support = [x, t] ∨
        ∃ y ∉ T.graph.verts, F.Adj x y ∧ F.Adj y t ∧ J.length = 2 ∧ J.support = [x, y, t]) := by
  rcases h with h | ⟨y, hy, h1, h2⟩
  · refine ⟨Walk.cons (F.adj_sub h) Walk.nil, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
    · simp [Walk.cons_isPath_iff, hxt]
    · intro w hw _
      simpa using hw
  · have hxy : x ≠ y := fun e => hy (e ▸ hx)
    have hyt : y ≠ t := fun e => hy (e ▸ ht)
    refine ⟨Walk.cons (F.adj_sub h1) (Walk.cons (F.adj_sub h2) Walk.nil), ?_, ?_,
      Or.inr ⟨y, hy, h1, h2, rfl, rfl⟩⟩
    · simp [Walk.cons_isPath_iff, hxt, hxy, hyt]
    · intro w hw hwT
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hwT hy
      · exact Or.inr rfl

/-- GKS §3, Procedure Cycles: the cycle formed by the tree path `U(z, z')` through a vertex `x`
(`z`, `z'` in the cones of two distinct children of `x`), a path `Q : b → a` of `G` made of
ancestors of `a` or `b` (the path `U'(a, b)`) with `a`, `b` outside the cone of `x`, and two
joins `J₁ : a → z`, `J₂ : z' → b` that meet the tree only at their ends and each other only in
the tree (not two out-of-tree joins with the same center). Its length is
`(depth z - depth x) + (depth z' - depth x) + |J₂| + |Q| + |J₁|`. -/
lemma cycle_of_tree_paths_and_joins {x c₁ c₂ z z' a b : T.graph.verts}
    (hc₁ : c₁ ∈ T.children x) (hc₂ : c₂ ∈ T.children x) (hne : c₁ ≠ c₂)
    (hz : z ∈ T.cone c₁) (hz' : z' ∈ T.cone c₂)
    (ha : a ∉ T.cone x) (hb : b ∉ T.cone x)
    {Q : G.Walk b.val a.val} (hQ : Q.IsPath)
    (hQs : ∀ y ∈ Q.support, ∃ y' : T.graph.verts, y'.val = y ∧
      (a ∈ T.cone y' ∨ b ∈ T.cone y'))
    {J₁ : G.Walk a.val z.val} {J₂ : G.Walk z'.val b.val} (hJ₁ : J₁.IsPath) (hJ₂ : J₂.IsPath)
    (hJ₁T : ∀ y ∈ J₁.support, y ∈ T.graph.verts → y = a.val ∨ y = z.val)
    (hJ₂T : ∀ y ∈ J₂.support, y ∈ T.graph.verts → y = z'.val ∨ y = b.val)
    (hJJ : ∀ y ∈ J₁.support, y ∈ J₂.support → y ∈ T.graph.verts) :
    (T.depth z - T.depth x) + (T.depth z' - T.depth x) + J₂.length + Q.length + J₁.length ∈
      G.cycleLengths := by
  obtain ⟨P, hP, hPl, hPs⟩ := T.exists_graph_path_through_children hc₁ hc₂ hne hz hz'
  have hzx : T.depth x + 1 ≤ T.depth z := by
    have h1 := T.depth_le_of_mem_cone hz
    have h2 : T.depth c₁ = T.depth x + 1 := hc₁.2
    omega
  have hz'x : T.depth x + 1 ≤ T.depth z' := by
    have h1 := T.depth_le_of_mem_cone hz'
    have h2 : T.depth c₂ = T.depth x + 1 := hc₂.2
    omega
  have hJ₂pos : 1 ≤ J₂.length := by
    by_contra h0
    have heq := Walk.eq_of_length_eq_zero (p := J₂) (by omega)
    have hz'b : z' = b := Subtype.ext heq
    exact hb (hz'b ▸ T.mem_cone_trans (T.child_mem_cone hc₂) hz')
  rw [← hPl]
  refine Lemmas.length_mem_cycleLengths_of_four_paths (S := T.graph.verts)
    hP hJ₂ hQ hJ₁ ?_ ?_ ?_ hJ₁T hJ₂T hJJ (by omega)
  · intro y hy
    obtain ⟨y', rfl, _⟩ := hPs y hy
    exact y'.property
  · intro y hy
    obtain ⟨y', rfl, _⟩ := hQs y hy
    exact y'.property
  · intro y hyP hyQ
    obtain ⟨y', rfl, hy'x, _⟩ := hPs y hyP
    obtain ⟨y'', hy'', hab⟩ := hQs _ hyQ
    obtain rfl : y'' = y' := Subtype.ext hy''
    rcases hab with h | h
    · exact ha (T.mem_cone_trans hy'x h)
    · exact hb (T.mem_cone_trans hy'x h)

/-- The tree path `U'(a, b)` of GKS between two vertices of the same depth, as a path
`b → a` of `G`: it has length `2 (depth a - depth u)` for a common ancestor `u` of `a` and `b`
(their lowest one), and each of its vertices is an ancestor of `a` or of `b`. -/
lemma exists_graph_path_same_depth {a b : T.graph.verts} (hd : T.depth a = T.depth b) :
    ∃ Q : G.Walk b.val a.val, Q.IsPath ∧
      (∃ u, a ∈ T.cone u ∧ b ∈ T.cone u ∧ Q.length = 2 * (T.depth a - T.depth u)) ∧
      ∀ y ∈ Q.support, ∃ y' : T.graph.verts, y'.val = y ∧ (a ∈ T.cone y' ∨ b ∈ T.cone y') := by
  by_cases hab : a = b
  · subst hab
    refine ⟨Walk.nil, Walk.IsPath.nil, ⟨a, T.mem_cone_self a, T.mem_cone_self a, by simp⟩, ?_⟩
    intro y hy
    simp only [Walk.support_nil, List.mem_singleton] at hy
    exact ⟨a, hy.symm, Or.inl (T.mem_cone_self a)⟩
  · obtain ⟨u, c₁, c₂, hc₁, hc₂, hne, hac, hbc⟩ := T.exists_lca_children hab hd
    obtain ⟨Q, hQ, hl, hs⟩ :=
      T.exists_graph_path_through_children hc₂ hc₁ (Ne.symm hne) hbc hac
    have hcu := T.child_mem_cone hc₁
    have hcu' := T.child_mem_cone hc₂
    refine ⟨Q, hQ, ⟨u, T.mem_cone_trans hcu hac, T.mem_cone_trans hcu' hbc, by omega⟩, ?_⟩
    intro y hy
    obtain ⟨y', hy', _, h⟩ := hs y hy
    exact ⟨y', hy', h.symm⟩

/-- GKS §3: an `n`-neighbor `a` of a vertex `z` in a cone rooted less than `n` levels below the
top lies outside that cone. So the path `U'(a, b)` between `n`-neighbors avoids the cone `S` of
Claim 3, which contains the tree `U`. -/
lemma not_mem_cone_of_coneDistance [Finite V] {y z a : T.graph.verts} {n : ℕ}
    (hz : z ∈ T.cone y) (hza : T.coneDistance z a = n) (hy : T.height < T.depth y + n) :
    a ∉ T.cone y := by
  intro ha
  have h1 := T.coneDistance_le_coneHeight hz ha
  have h2 := T.coneHeight_le y
  have h3 := T.depth_le_height y
  omega


/-- The depth of the lowest common ancestor of `a` and `b`: the greatest depth (at most that
of `a`) of a vertex whose cone contains both. The tree path `U'(a, b)` of GKS has length
`2 (depth a - lcaDepth a b)` when `a`, `b` have the same depth. -/
noncomputable def lcaDepth (a b : T.graph.verts) : ℕ :=
  Nat.findGreatest (fun d => ∃ u, T.depth u = d ∧ a ∈ T.cone u ∧ b ∈ T.cone u) (T.depth a)

/-- The lowest common ancestor exists: a vertex of depth `lcaDepth a b` whose cone holds both. -/
lemma exists_lca (a b : T.graph.verts) :
    ∃ u, T.depth u = T.lcaDepth a b ∧ a ∈ T.cone u ∧ b ∈ T.cone u := by
  have hroot : T.root ∈ T.level 0 := by rw [T.level_zero]; rfl
  exact Nat.findGreatest_spec (P := fun d => ∃ u, T.depth u = d ∧ a ∈ T.cone u ∧ b ∈ T.cone u)
    (Nat.zero_le _) ⟨T.root, hroot, by simp [T.cone_root], by simp [T.cone_root]⟩

/-- Every common ancestor of `a` and `b` is at most as deep as the lowest one. -/
lemma le_lcaDepth {a b u : T.graph.verts} (ha : a ∈ T.cone u) (hb : b ∈ T.cone u) :
    T.depth u ≤ T.lcaDepth a b :=
  Nat.le_findGreatest (T.depth_le_of_mem_cone ha) ⟨u, rfl, ha, hb⟩

/-- If `p` lies in the cone of `u` and `q` does not, their lowest common ancestor is strictly
above `u` (in either order of the arguments). -/
lemma lcaDepth_lt_of_mem_of_not_mem {p q u : T.graph.verts} (hp : p ∈ T.cone u)
    (hq : q ∉ T.cone u) : T.lcaDepth p q < T.depth u ∧ T.lcaDepth q p < T.depth u := by
  constructor
  · obtain ⟨u', hu', hp', hq'⟩ := T.exists_lca p q
    by_contra! h
    exact hq (T.cone_subset_of_common hp hp' (by omega) hq')
  · obtain ⟨u', hu', hq', hp'⟩ := T.exists_lca q p
    by_contra! h
    exact hq (T.cone_subset_of_common hp hp' (by omega) hq')

/-- `U'(a, b)` with its length: between two vertices of the same depth there is a path `b → a`
of `G` of length `2 (depth a - lcaDepth a b)`, each of whose vertices is an ancestor of `a` or
of `b`. -/
lemma exists_graph_path_lca {a b : T.graph.verts} (hd : T.depth a = T.depth b) :
    ∃ Q : G.Walk b.val a.val, Q.IsPath ∧ Q.length = 2 * (T.depth a - T.lcaDepth a b) ∧
      ∀ y ∈ Q.support, ∃ y' : T.graph.verts, y'.val = y ∧ (a ∈ T.cone y' ∨ b ∈ T.cone y') := by
  by_cases hab : a = b
  · subst hab
    have h : T.lcaDepth a a = T.depth a :=
      le_antisymm (Nat.findGreatest_le _) (T.le_lcaDepth (T.mem_cone_self a) (T.mem_cone_self a))
    refine ⟨Walk.nil, Walk.IsPath.nil, by simp [h], ?_⟩
    intro y hy
    simp only [Walk.support_nil, List.mem_singleton] at hy
    exact ⟨a, hy.symm, Or.inl (T.mem_cone_self a)⟩
  · obtain ⟨u, c₁, c₂, hc₁, hc₂, hne, hac, hbc⟩ := T.exists_lca_children hab hd
    obtain ⟨Q, hQ, hl, hs⟩ :=
      T.exists_graph_path_through_children hc₂ hc₁ (Ne.symm hne) hbc hac
    have hau := T.mem_cone_trans (T.child_mem_cone hc₁) hac
    have hbu := T.mem_cone_trans (T.child_mem_cone hc₂) hbc
    have hlca : T.lcaDepth a b = T.depth u := by
      refine le_antisymm ?_ (T.le_lcaDepth hau hbu)
      obtain ⟨u', hu', hau', hbu'⟩ := T.exists_lca a b
      by_contra! h
      have hd1 : T.depth c₁ = T.depth u + 1 := hc₁.2
      have hd2 : T.depth c₂ = T.depth u + 1 := hc₂.2
      have h1 : T.cone u' ⊆ T.cone c₁ := T.cone_subset_of_common hac hau' (by omega)
      have h2 : T.cone u' ⊆ T.cone c₂ := T.cone_subset_of_common hbc hbu' (by omega)
      exact hne (T.eq_of_mem_cone_of_depth_eq (h1 (T.mem_cone_self u'))
        (h2 (T.mem_cone_self u')) (by omega))
    refine ⟨Q, hQ, by rw [hl, hlca, ← hd]; omega, ?_⟩
    intro y hy
    obtain ⟨y', hy', _, h⟩ := hs y hy
    exact ⟨y', hy', h.symm⟩

/-- A join from `x` to `t` (a crown edge, or two crown edges through a center `y ∈ C` outside
the tree) as a path `x → t` of `G` of length `1` or `2` whose other vertex is such a center. -/
lemma exists_join_walk_mem (F : G.Subgraph) {x t : V} (hx : x ∈ T.graph.verts)
    (ht : t ∈ T.graph.verts) (hxt : x ≠ t) (C : Set V)
    (h : F.Adj x t ∨ ∃ y ∈ C, y ∉ T.graph.verts ∧ F.Adj x y ∧ F.Adj y t) :
    ∃ J : G.Walk x t, J.IsPath ∧ 1 ≤ J.length ∧ J.length ≤ 2 ∧
      ∀ y ∈ J.support, y = x ∨ y = t ∨ (y ∈ C ∧ y ∉ T.graph.verts) := by
  rcases h with h | ⟨y, hyC, hy, h1, h2⟩
  · refine ⟨Walk.cons (F.adj_sub h) Walk.nil, ?_, by simp, by simp, ?_⟩
    · simp [Walk.cons_isPath_iff, hxt]
    · intro w hw
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      tauto
  · have hxy : x ≠ y := fun e => hy (e ▸ hx)
    have hyt : y ≠ t := fun e => hy (e ▸ ht)
    refine ⟨Walk.cons (F.adj_sub h1) (Walk.cons (F.adj_sub h2) Walk.nil), ?_, by simp,
      by simp, ?_⟩
    · simp [Walk.cons_isPath_iff, hxt, hxy, hyt]
    · intro w hw
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hyC, hy⟩)
      · exact Or.inr (Or.inl rfl)

/-- GKS §3, Procedure Cycles: a `(z, a)`-join and a `(z', b)`-join that are not out-of-tree
joins with the same center (one is a crown edge, or their centers differ). These are the
joins `J₁`, `J₂` for which `U(z, z') ∪ U'(a, b) ∪ J₁ ∪ J₂` is a cycle. -/
def IsJoinPair (F : G.Subgraph) (z a z' b : T.graph.verts) : Prop :=
  T.IsJoin F z a ∧ T.IsJoin F z' b ∧
    (F.Adj z.val a.val ∨ F.Adj z'.val b.val ∨
      ∃ y ∉ T.graph.verts, ∃ y' ∉ T.graph.verts, y ≠ y' ∧
        F.Adj z.val y ∧ F.Adj y a.val ∧ F.Adj z'.val y' ∧ F.Adj y' b.val)

/-- The two joins of a join pair as paths `J₁ : a → z`, `J₂ : z' → b` of `G` that meet the tree
only at their ends and each other only in the tree, of total length between `2` and `4`. -/
lemma exists_join_walks {F : G.Subgraph} {z a z' b : T.graph.verts}
    (h : T.IsJoinPair F z a z' b) :
    ∃ (J₁ : G.Walk a.val z.val) (J₂ : G.Walk z'.val b.val), J₁.IsPath ∧ J₂.IsPath ∧
      (∀ y ∈ J₁.support, y ∈ T.graph.verts → y = a.val ∨ y = z.val) ∧
      (∀ y ∈ J₂.support, y ∈ T.graph.verts → y = z'.val ∨ y = b.val) ∧
      (∀ y ∈ J₁.support, y ∈ J₂.support → y ∈ T.graph.verts) ∧
      2 ≤ J₁.length + J₂.length ∧ J₁.length + J₂.length ≤ 4 := by
  obtain ⟨⟨hza, hza'⟩, ⟨hzb, hzb'⟩, hcase⟩ := h
  have haz : a.val ≠ z.val := fun e => hza (Subtype.ext e).symm
  have hzb'' : z'.val ≠ b.val := fun e => hzb (Subtype.ext e)
  have hsymm : ∀ C : Set V, (F.Adj z.val a.val ∨ ∃ y ∈ C, y ∉ T.graph.verts ∧
      F.Adj z.val y ∧ F.Adj y a.val) →
      (F.Adj a.val z.val ∨ ∃ y ∈ C, y ∉ T.graph.verts ∧ F.Adj a.val y ∧ F.Adj y z.val) := by
    rintro C (h | ⟨y, hyC, hy, h1, h2⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨y, hyC, hy, h2.symm, h1.symm⟩
  have key : ∀ C₁ C₂ : Set V, Disjoint C₁ C₂ →
      (F.Adj z.val a.val ∨ ∃ y ∈ C₁, y ∉ T.graph.verts ∧ F.Adj z.val y ∧ F.Adj y a.val) →
      (F.Adj z'.val b.val ∨ ∃ y ∈ C₂, y ∉ T.graph.verts ∧ F.Adj z'.val y ∧ F.Adj y b.val) →
      ∃ (J₁ : G.Walk a.val z.val) (J₂ : G.Walk z'.val b.val), J₁.IsPath ∧ J₂.IsPath ∧
        (∀ y ∈ J₁.support, y ∈ T.graph.verts → y = a.val ∨ y = z.val) ∧
        (∀ y ∈ J₂.support, y ∈ T.graph.verts → y = z'.val ∨ y = b.val) ∧
        (∀ y ∈ J₁.support, y ∈ J₂.support → y ∈ T.graph.verts) ∧
        2 ≤ J₁.length + J₂.length ∧ J₁.length + J₂.length ≤ 4 := by
    intro C₁ C₂ hC h1 h2
    obtain ⟨J₁, hJ₁, hl₁, hu₁, hs₁⟩ :=
      T.exists_join_walk_mem F a.property z.property haz C₁ (hsymm C₁ h1)
    obtain ⟨J₂, hJ₂, hl₂, hu₂, hs₂⟩ :=
      T.exists_join_walk_mem F z'.property b.property hzb'' C₂ h2
    refine ⟨J₁, J₂, hJ₁, hJ₂, ?_, ?_, ?_, by omega, by omega⟩
    · intro y hy hyT
      rcases hs₁ y hy with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hyT h.2
    · intro y hy hyT
      rcases hs₂ y hy with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hyT h.2
    · intro y hy1 hy2
      rcases hs₁ y hy1 with h | h | h
      · exact h ▸ a.property
      · exact h ▸ z.property
      rcases hs₂ y hy2 with h' | h' | h'
      · exact h' ▸ z'.property
      · exact h' ▸ b.property
      exact absurd h'.1 (Set.disjoint_left.mp hC h.1)
  rcases hcase with h | h | ⟨y, hy, y', hy', hne, h1, h2, h3, h4⟩
  · exact key ∅ Set.univ (Set.empty_disjoint _) (Or.inl h)
      (hzb'.imp_right fun ⟨y, hy, h⟩ => ⟨y, trivial, hy, h⟩)
  · obtain h1 | ⟨y, hy, h1, h2⟩ := hza'
    · exact key Set.univ ∅ (Set.disjoint_empty _) (Or.inl h1) (Or.inl h)
    · exact key Set.univ ∅ (Set.disjoint_empty _) (Or.inr ⟨y, trivial, hy, h1, h2⟩)
        (Or.inl h)
  · exact key {y} {y'} (Set.disjoint_singleton.mpr hne) (Or.inr ⟨y, rfl, hy, h1, h2⟩)
      (Or.inr ⟨y', rfl, hy', h3, h4⟩)

/-- GKS §3, C1 and C3: the cycle `H(i)` of a join pair. With `z`, `z'` in the cones of two
distinct children of `x`, `a`, `b` of the same depth outside the cone of `x`, and a join pair
`(z, a)`, `(z', b)`, the length `(depth z - depth x) + (depth z' - depth x) +
2 (depth a - lcaDepth a b) + e` is a cycle length for some `e ∈ [2, 4]` (the two joins). -/
lemma cycle_of_joinPair {F : G.Subgraph} {x c₁ c₂ z z' a b : T.graph.verts}
    (hc₁ : c₁ ∈ T.children x) (hc₂ : c₂ ∈ T.children x) (hne : c₁ ≠ c₂)
    (hz : z ∈ T.cone c₁) (hz' : z' ∈ T.cone c₂)
    (ha : a ∉ T.cone x) (hb : b ∉ T.cone x) (hd : T.depth a = T.depth b)
    (h : T.IsJoinPair F z a z' b) :
    ∃ e, 2 ≤ e ∧ e ≤ 4 ∧ (T.depth z - T.depth x) + (T.depth z' - T.depth x) +
      2 * (T.depth a - T.lcaDepth a b) + e ∈ G.cycleLengths := by
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hJ₁T, hJ₂T, hJJ, hl1, hl2⟩ := T.exists_join_walks h
  obtain ⟨Q, hQ, hQl, hQs⟩ := T.exists_graph_path_lca hd
  refine ⟨J₁.length + J₂.length, hl1, hl2, ?_⟩
  have hc := T.cycle_of_tree_paths_and_joins hc₁ hc₂ hne hz hz' ha hb hQ hQs hJ₁ hJ₂ hJ₁T hJ₂T hJJ
  rw [hQl] at hc
  convert hc using 1
  ring

/-- GKS §3, C2: if `z`, `z'` in the cones of two distinct children of `x` have a common
`F`-neighbor `v` outside the tree, the tree path `U(z, z')` and `z' v z` close a cycle of
length `(depth z - depth x) + (depth z' - depth x) + 2`. -/
lemma cycle_of_common_center {F : G.Subgraph} {x c₁ c₂ z z' : T.graph.verts} {v : V}
    (hc₁ : c₁ ∈ T.children x) (hc₂ : c₂ ∈ T.children x) (hne : c₁ ≠ c₂)
    (hz : z ∈ T.cone c₁) (hz' : z' ∈ T.cone c₂) (hv : v ∉ T.graph.verts)
    (hzv : F.Adj z.val v) (hz'v : F.Adj z'.val v) :
    (T.depth z - T.depth x) + (T.depth z' - T.depth x) + 2 ∈ G.cycleLengths := by
  obtain ⟨P, hP, hPl, hPs⟩ := T.exists_graph_path_through_children hc₁ hc₂ hne hz hz'
  have hzz : z.val ≠ z'.val := by
    intro e
    have e' : z = z' := Subtype.ext e
    subst e'
    exact hne (T.eq_of_mem_cone_of_depth_eq hz hz' (by rw [hc₁.2, hc₂.2]))
  have hzv' : z.val ≠ v := fun e => hv (e ▸ z.property)
  have hz'v' : z'.val ≠ v := fun e => hv (e ▸ z'.property)
  let q : G.Walk z'.val z.val :=
    Walk.cons (F.adj_sub hz'v) (Walk.cons (F.adj_sub hzv.symm) Walk.nil)
  have hq : q.IsPath := by
    simp [q, Walk.cons_isPath_iff, hz'v', Ne.symm hzz, Ne.symm hzv']
  have hzx : T.depth x + 1 ≤ T.depth z := by
    have h1 := T.depth_le_of_mem_cone hz
    have h2 : T.depth c₁ = T.depth x + 1 := hc₁.2
    omega
  have hz'x : T.depth x + 1 ≤ T.depth z' := by
    have h1 := T.depth_le_of_mem_cone hz'
    have h2 : T.depth c₂ = T.depth x + 1 := hc₂.2
    omega
  have hql : q.length = 2 := rfl
  have hc := Lemmas.length_add_mem_cycleLengths_of_paths hP hq ?_ (by omega)
  · rwa [hql, hPl] at hc
  · intro y hyP hyq
    obtain ⟨y', rfl, _⟩ := hPs y hyP
    simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hyq
    rcases hyq with h | h | h
    · exact Or.inr h
    · exact absurd (h ▸ y'.property) hv
    · exact Or.inl h

/-- GKS §3: `a` is an `R`-neighbor of `z`: a vertex at level `ℓ` (the level `R` of `U'`) in the
cone of `w` but not in the cone of `s`, joined to `z`. With `s` the Claim 3 cone root and `w`
its parent, these are the `n`-neighbors at level `ℓ` of a top vertex `z` in the cone of `s`. -/
def IsRNbr (F : G.Subgraph) (w s : T.graph.verts) (ℓ : ℕ) (z a : T.graph.verts) : Prop :=
  T.depth a = ℓ ∧ a ∈ T.cone w ∧ a ∉ T.cone s ∧ T.IsJoin F z a

/-- GKS §3, Procedure Cycles C1: a triple `(k, a, b)` for the index `i`: an index `k > i` of
`J`, an `R`-neighbor `a` of `z i` and an `R`-neighbor `b` of `z k`, with a join pair. -/
def IsTriple (F : G.Subgraph) (w s : T.graph.verts) (ℓ : ℕ) (J : Set ℕ)
    (zf : ℕ → T.graph.verts) (i k : ℕ) (a b : T.graph.verts) : Prop :=
  i < k ∧ k ∈ J ∧ T.IsRNbr F w s ℓ (zf i) a ∧ T.IsRNbr F w s ℓ (zf k) b ∧
    T.IsJoinPair F (zf i) a (zf k) b

/-- GKS §3 Claim 5: if the triple `(k, a, b)` of the index `i` has the lowest common ancestor
of `a`, `b` highest (`U'(a, b)` longest, C3), then every triple of a later index `i' ∈ J` has its
lowest common ancestor at least as deep: `r(i') ≤ r(i)`. A neighbor `c` of a later `z` outside
the cone of that ancestor would give a triple `(k, a, c)` or, if its join shares the center `v`
of the join `(z i, a)`, the triple `(k, c, b)` through `z i — v — c`, with a longer `U'`. -/
lemma claim5 {F : G.Subgraph} {w s : T.graph.verts} {ℓ : ℕ} {J : Set ℕ}
    {zf : ℕ → T.graph.verts} {i i' k k' : ℕ} {a b a' b' : T.graph.verts}
    (hzi : zf i ∈ T.cone s) (hi' : i < i') (hi'J : i' ∈ J)
    (h : T.IsTriple F w s ℓ J zf i k a b)
    (hmax : ∀ k₀ a₀ b₀, T.IsTriple F w s ℓ J zf i k₀ a₀ b₀ → T.lcaDepth a b ≤ T.lcaDepth a₀ b₀)
    (h' : T.IsTriple F w s ℓ J zf i' k' a' b') :
    T.lcaDepth a b ≤ T.lcaDepth a' b' := by
  obtain ⟨u, hu, hau, hbu⟩ := T.exists_lca a b
  obtain ⟨hik, hk, hRa, hRb, hpair⟩ := h
  have key : ∀ m c, i < m → m ∈ J → T.IsRNbr F w s ℓ (zf m) c → c ∈ T.cone u := by
    intro m c hm hmJ hcR
    by_contra hc
    have h1 := (T.lcaDepth_lt_of_mem_of_not_mem hau hc).1
    have h2 := (T.lcaDepth_lt_of_mem_of_not_mem hbu hc).2
    by_cases hp : T.IsJoinPair F (zf i) a (zf m) c
    · have := hmax m a c ⟨hm, hmJ, hRa, hcR, hp⟩
      omega
    · obtain ⟨hne_mc, hmc⟩ := hcR.2.2.2
      have hia := hRa.2.2.2
      have hn : ¬F.Adj (zf i).val a.val ∧ ¬F.Adj (zf m).val c.val ∧
          ¬∃ y ∉ T.graph.verts, ∃ y' ∉ T.graph.verts, y ≠ y' ∧ F.Adj (zf i).val y ∧
            F.Adj y a.val ∧ F.Adj (zf m).val y' ∧ F.Adj y' c.val := by
        refine ⟨fun h => hp ⟨hia, ⟨hne_mc, hmc⟩, Or.inl h⟩,
          fun h => hp ⟨hia, ⟨hne_mc, hmc⟩, Or.inr (Or.inl h)⟩,
          fun h => hp ⟨hia, ⟨hne_mc, hmc⟩, Or.inr (Or.inr h)⟩⟩
      obtain ⟨hn1, hn2, hn3⟩ := hn
      obtain ⟨v, hv, hmv, hvc⟩ := hmc.resolve_left hn2
      have hcen : ∀ y ∉ T.graph.verts, F.Adj (zf i).val y → F.Adj y a.val → y = v := by
        intro y hy h1 h2
        by_contra hyv
        exact hn3 ⟨y, hy, v, hv, hyv, h1, h2, hmv, hvc⟩
      have hic : zf i ≠ c := fun e => hcR.2.2.1 (e ▸ hzi)
      obtain ⟨y0, hy0, hiy0, hy0a⟩ := hia.2.resolve_left hn1
      have hiv : F.Adj (zf i).val v := by rw [← hcen y0 hy0 hiy0 hy0a]; exact hiy0
      have hnew : T.IsJoinPair F (zf i) c (zf k) b := by
        refine ⟨⟨hic, Or.inr ⟨v, hv, hiv, hvc⟩⟩, hRb.2.2.2, ?_⟩
        rcases hpair.2.2 with h | h | ⟨y, hy, y', hy', hyy, h1, h2, h3, h4⟩
        · exact absurd h hn1
        · exact Or.inr (Or.inl h)
        · have hyv := hcen y hy h1 h2
          refine Or.inr (Or.inr ⟨v, hv, y', hy', ?_, hiv, hvc, h3, h4⟩)
          rw [← hyv]
          exact hyy
      have := hmax k c b ⟨hik, hk, ⟨hcR.1, hcR.2.1, hcR.2.2.1, hnew.1⟩, hRb, hnew⟩
      omega
  obtain ⟨hik', hk', hRa', hRb', _⟩ := h'
  have ha' := key i' a' hi' hi'J hRa'
  have hb' := key k' b' (by omega) hk' hRb'
  rw [← hu]
  exact T.le_lcaDepth ha' hb'

/-- GKS §3, Procedure Cycles C2: if an index `i₀ ∈ J` has no triple although some later index
exists, all joins in question are out-of-tree joins with one center `v`: every `z k` with
`k ≥ i₀` in `J` is an `F`-neighbor of the same vertex `v` outside the tree. -/
lemma exists_common_center {F : G.Subgraph} {w s : T.graph.verts} {ℓ : ℕ} {J : Set ℕ}
    {zf : ℕ → T.graph.verts} {i₀ : ℕ}
    (hR : ∀ k ∈ J, ∃ a, T.IsRNbr F w s ℓ (zf k) a) (hi₀ : i₀ ∈ J)
    (htop : ∃ k ∈ J, i₀ < k)
    (hno : ∀ k a b, ¬T.IsTriple F w s ℓ J zf i₀ k a b) :
    ∃ v ∉ T.graph.verts, ∀ k ∈ J, i₀ ≤ k → F.Adj (zf k).val v := by
  obtain ⟨a, hRa⟩ := hR i₀ hi₀
  have hnp : ∀ k ∈ J, i₀ < k → ∀ b, T.IsRNbr F w s ℓ (zf k) b →
      ¬F.Adj (zf i₀).val a.val ∧ ¬F.Adj (zf k).val b.val ∧
        ∀ y ∉ T.graph.verts, ∀ y' ∉ T.graph.verts, F.Adj (zf i₀).val y → F.Adj y a.val →
          F.Adj (zf k).val y' → F.Adj y' b.val → y = y' := by
    intro k hk hik b hRb
    have hp : ¬T.IsJoinPair F (zf i₀) a (zf k) b := fun hp => hno k a b ⟨hik, hk, hRa, hRb, hp⟩
    refine ⟨fun h => hp ⟨hRa.2.2.2, hRb.2.2.2, Or.inl h⟩,
      fun h => hp ⟨hRa.2.2.2, hRb.2.2.2, Or.inr (Or.inl h)⟩, ?_⟩
    intro y hy y' hy' h1 h2 h3 h4
    by_contra hne
    exact hp ⟨hRa.2.2.2, hRb.2.2.2, Or.inr (Or.inr ⟨y, hy, y', hy', hne, h1, h2, h3, h4⟩)⟩
  obtain ⟨t, ht, hit⟩ := htop
  obtain ⟨bt, hRbt⟩ := hR t ht
  obtain ⟨hn1, -, -⟩ := hnp t ht hit bt hRbt
  obtain ⟨y0, hy0, h1, h2⟩ := hRa.2.2.2.2.resolve_left hn1
  refine ⟨y0, hy0, fun k hk hik => ?_⟩
  rcases hik.lt_or_eq with hik | rfl
  · obtain ⟨b, hRb⟩ := hR k hk
    obtain ⟨-, hn2, hn3⟩ := hnp k hk hik b hRb
    obtain ⟨y, hy, h3, h4⟩ := hRb.2.2.2.2.resolve_left hn2
    rw [hn3 y0 hy0 y hy h1 h2 h3 h4]
    exact h3
  · exact h1

/-- GKS §3, Procedure Cycles (C0–C3) with Claim 5. Data: the path `x` of Claim 4 below the
Claim 3 cone root `s` (`x i` at depth `depth s + i`), the index set `I` of its branching
vertices, and top vertices `z i` (`i ∈ I`) in the cone of a child of `x i` off the path, plus
`z top` for an index `top` above `I`, such that the `z k` with `k > i` lie in the cone of the
other child of `x i`; every `z k` has an `R`-neighbor at level `ℓ` in the cone of `w`
(`depth w + n ≥ height`) outside the cone of `s`. Then each `i ∈ I` gets a cycle length
`L i ≤ 4 n + 2` (`2 (n - i) + r(i) + e(i)` in GKS), and `L i' < L i` whenever `i + 2 ≤ i'`. -/
lemma exists_cycle_lengths_of_branching [Finite V] {F : G.Subgraph} {w s : T.graph.verts}
    {ℓ n : ℕ} (x zf : ℕ → T.graph.verts) (I : Finset ℕ) (top : ℕ)
    (hs : T.depth s + (n - 1) = T.height) (hwd : T.height ≤ T.depth w + n)
    (hℓ : ℓ ≤ T.height)
    (hxs : ∀ i ∈ I, x i ∈ T.cone s) (hxd : ∀ i ∈ I, T.depth (x i) = T.depth s + i)
    (hIt : ∀ i ∈ I, i < top)
    (hoff : ∀ i ∈ I, ∃ c₁ ∈ T.children (x i), ∃ c₂ ∈ T.children (x i), c₁ ≠ c₂ ∧
      zf i ∈ T.cone c₁ ∧ ∀ k ∈ insert top (I : Set ℕ), i < k → zf k ∈ T.cone c₂)
    (hzd : ∀ k ∈ insert top (I : Set ℕ), T.depth (zf k) = T.height)
    (hzs : ∀ k ∈ insert top (I : Set ℕ), zf k ∈ T.cone s)
    (hR : ∀ k ∈ insert top (I : Set ℕ), ∃ a, T.IsRNbr F w s ℓ (zf k) a) :
    ∃ L : ℕ → ℕ, (∀ i ∈ I, L i ∈ G.cycleLengths ∧ L i ≤ 4 * n + 2) ∧
      ∀ i ∈ I, ∀ i' ∈ I, i + 2 ≤ i' → L i' < L i := by
  classical
  set J : Set ℕ := insert top (I : Set ℕ) with hJ
  have hIJ : ∀ i ∈ I, i ∈ J := fun i hi => Set.mem_insert_of_mem _ hi
  have htopJ : top ∈ J := Set.mem_insert _ _
  let Tr := T.IsTriple F w s ℓ J zf
  let C2 : ℕ → Prop := fun i => ∃ i₀ ∈ I, i₀ ≤ i ∧ ∀ k a b, ¬Tr i₀ k a b
  have hxlt : ∀ i ∈ I, T.depth (x i) < T.height := by
    intro i hi
    obtain ⟨c₁, hc₁, -, -, -, hz, -⟩ := hoff i hi
    have h1 := T.depth_le_of_mem_cone hz
    have h2 := hzd i (hIJ i hi)
    have h3 : T.depth c₁ = T.depth (x i) + 1 := hc₁.2
    omega
  have hmin : ∀ i, (∃ k a b, Tr i k a b) → ∃ k a b, Tr i k a b ∧
      ∀ k₀ a₀ b₀, Tr i k₀ a₀ b₀ → T.lcaDepth a b ≤ T.lcaDepth a₀ b₀ := by
    intro i hex
    have hP : ∃ d, ∃ k a b, Tr i k a b ∧ T.lcaDepth a b = d := by
      obtain ⟨k, a, b, h⟩ := hex
      exact ⟨_, k, a, b, h, rfl⟩
    obtain ⟨k, a, b, h, hd⟩ := Nat.find_spec hP
    refine ⟨k, a, b, h, fun k₀ a₀ b₀ h₀ => ?_⟩
    rw [hd]
    exact Nat.find_min' hP ⟨k₀, a₀, b₀, h₀, rfl⟩
  have hL : ∀ i ∈ I, ∃ l, l ∈ G.cycleLengths ∧ l ≤ 4 * n + 2 ∧
      (C2 i → l = 2 * (T.height - T.depth (x i)) + 2) ∧
      (¬C2 i → ∃ k a b e, Tr i k a b ∧
        (∀ k₀ a₀ b₀, Tr i k₀ a₀ b₀ → T.lcaDepth a b ≤ T.lcaDepth a₀ b₀) ∧ 2 ≤ e ∧ e ≤ 4 ∧
        l = 2 * (T.height - T.depth (x i)) + 2 * (ℓ - T.lcaDepth a b) + e) := by
    intro i hi
    obtain ⟨c₁, hc₁, c₂, hc₂, hne, hz, hz'⟩ := hoff i hi
    have hxi := hxd i hi
    by_cases hC : C2 i
    · obtain ⟨i₀, hi₀, hi₀i, hno⟩ := hC
      obtain ⟨v, hv, hadj⟩ :=
        T.exists_common_center hR (hIJ i₀ hi₀) ⟨top, htopJ, hIt i₀ hi₀⟩ hno
      have hcyc := T.cycle_of_common_center hc₁ hc₂ hne hz (hz' top htopJ (hIt i hi)) hv
        (hadj i (hIJ i hi) hi₀i) (hadj top htopJ (by have := hIt i₀ hi₀; omega))
      rw [hzd i (hIJ i hi), hzd top htopJ] at hcyc
      exact ⟨_, hcyc, by omega, fun _ => by ring, fun h => absurd ⟨i₀, hi₀, hi₀i, hno⟩ h⟩
    · have hex : ∃ k a b, Tr i k a b := by
        by_contra hno
        push Not at hno
        exact hC ⟨i, hi, le_rfl, hno⟩
      obtain ⟨k, a, b, htr, hmx⟩ := hmin i hex
      obtain ⟨hik, hkJ, hRa, hRb, hpair⟩ := htr
      have hnx : ∀ c, c ∉ T.cone s → c ∉ T.cone (x i) := fun c hc hcx =>
        hc (T.mem_cone_trans (hxs i hi) hcx)
      obtain ⟨e, he2, he4, hcyc⟩ := T.cycle_of_joinPair hc₁ hc₂ hne hz (hz' k hkJ hik)
        (hnx a hRa.2.2.1) (hnx b hRb.2.2.1) (hRa.1.trans hRb.1.symm) hpair
      rw [hzd i (hIJ i hi), hzd k hkJ, hRa.1] at hcyc
      have hlw := T.le_lcaDepth hRa.2.1 hRb.2.1
      have hb1 : ℓ - T.lcaDepth a b ≤ n := by omega
      have hb2 : T.height - T.depth (x i) ≤ n - 1 := by omega
      have hb3 := hxlt i hi
      have hcyc' : 2 * (T.height - T.depth (x i)) + 2 * (ℓ - T.lcaDepth a b) + e ∈
          G.cycleLengths := by
        convert hcyc using 1
        ring
      exact ⟨_, hcyc', by omega, fun h => absurd h hC,
        fun _ => ⟨k, a, b, e, ⟨hik, hkJ, hRa, hRb, hpair⟩, hmx, he2, he4, rfl⟩⟩
  choose! L hLc hLb hL2 hL3 using hL
  refine ⟨L, fun i hi => ⟨hLc i hi, hLb i hi⟩, ?_⟩
  intro i hi i' hi' hii'
  have hd1 := hxd i hi
  have hd2 := hxd i' hi'
  have hlt' := hxlt i' hi'
  by_cases hC' : C2 i'
  · rw [hL2 i' hi' hC']
    by_cases hC : C2 i
    · rw [hL2 i hi hC]
      omega
    · obtain ⟨k, a, b, e, -, -, he2, -, hl⟩ := hL3 i hi hC
      rw [hl]
      omega
  · have hC : ¬C2 i := fun ⟨i₀, h0, h1, h2⟩ => hC' ⟨i₀, h0, by omega, h2⟩
    obtain ⟨k, a, b, e, htr, hmx, he2, he4, hl⟩ := hL3 i hi hC
    obtain ⟨k', a', b', e', htr', hmx', he2', he4', hl'⟩ := hL3 i' hi' hC'
    have h5 := T.claim5 (hzs i (hIJ i hi)) (by omega) (hIJ i' hi') htr hmx htr'
    rw [hl, hl']
    omega

/-- GKS §3, end of the proof of Theorem 1: under the hypotheses of
`exists_cycle_lengths_of_branching`, `G` has at least `|I| / 2` distinct cycle lengths, all at
most `4 n + 2`. -/
lemma exists_distinct_cycle_lengths_of_branching [Finite V] {F : G.Subgraph}
    {w s : T.graph.verts} {ℓ n : ℕ} (x zf : ℕ → T.graph.verts) (I : Finset ℕ) (top : ℕ)
    (hs : T.depth s + (n - 1) = T.height) (hwd : T.height ≤ T.depth w + n)
    (hℓ : ℓ ≤ T.height)
    (hxs : ∀ i ∈ I, x i ∈ T.cone s) (hxd : ∀ i ∈ I, T.depth (x i) = T.depth s + i)
    (hIt : ∀ i ∈ I, i < top)
    (hoff : ∀ i ∈ I, ∃ c₁ ∈ T.children (x i), ∃ c₂ ∈ T.children (x i), c₁ ≠ c₂ ∧
      zf i ∈ T.cone c₁ ∧ ∀ k ∈ insert top (I : Set ℕ), i < k → zf k ∈ T.cone c₂)
    (hzd : ∀ k ∈ insert top (I : Set ℕ), T.depth (zf k) = T.height)
    (hzs : ∀ k ∈ insert top (I : Set ℕ), zf k ∈ T.cone s)
    (hR : ∀ k ∈ insert top (I : Set ℕ), ∃ a, T.IsRNbr F w s ℓ (zf k) a) :
    ∃ Ls : Finset ℕ, (↑Ls : Set ℕ) ⊆ G.cycleLengths ∧ (∀ l ∈ Ls, l ≤ 4 * n + 2) ∧
      I.card ≤ 2 * Ls.card := by
  classical
  obtain ⟨L, hL, hdec⟩ :=
    T.exists_cycle_lengths_of_branching x zf I top hs hwd hℓ hxs hxd hIt hoff hzd hzs hR
  refine ⟨I.image L, ?_, ?_,
    Lemmas.card_le_two_mul_card_image_of_step I L (fun i hi j hj h => (hdec i hi j hj h).ne')⟩
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
    exact (hL i hi).1
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
    exact (hL i hi).2

/-- GKS §3: an `n`-neighbor `t` at level `ℓ` of a top vertex `v` in the cone of `s`
(`depth s + (n - 1) = height`, `1 ≤ n ≤ height`) is an `R`-neighbor for the parent `w` of `s`:
it lies in the cone of `w` (the common cone of height `n` is rooted at the ancestor of `v` at
depth `height - n`) but not in the cone of `s`. -/
lemma isRNbr_of_coneDistance [Finite V] {F : G.Subgraph} {s w v t : T.graph.verts} {n ℓ : ℕ}
    (hn : 1 ≤ n) (hnh : n ≤ T.height) (hs : T.depth s + (n - 1) = T.height)
    (hw : T.depth w = T.depth s - 1) (hsw : s ∈ T.cone w)
    (hv : T.depth v = T.height) (hvs : v ∈ T.cone s)
    (hj : T.IsJoin F v t) (hcd : T.coneDistance v t = n) (htd : T.depth t = ℓ) :
    T.IsRNbr F w s ℓ v t := by
  obtain ⟨u, hvu, htu, hu⟩ := T.exists_coneHeight_eq_coneDistance v t
  have h1 := T.depth_sub_le_coneHeight hvu
  have h2 := T.coneHeight_le u
  have h3 := T.depth_le_of_mem_cone hvu
  have hvw := T.mem_cone_trans hsw hvs
  have huw : u = w := T.eq_of_mem_cone_of_depth_eq hvu hvw (by omega)
  subst huw
  exact ⟨htd, htu, T.not_mem_cone_of_coneDistance hvs hcd (by omega), hj⟩

/-- GKS §3 after Claim 4: from the path `s = x 0, …, x (n - 1)` of Claim 4 in a binary tree, a
set `Z ⊆ top` of vertices with `n`-neighbors at level `ℓ`, the branching vertices of the path give
at least half as many distinct cycle lengths at most `4 n + 2`: the `z_i` are taken in the cone
of the child off the path, `z_top` in the cone of the path child of the last branching vertex. -/
lemma exists_distinct_cycle_lengths_of_path [Finite V] (hB : T.IsBinary) {F : G.Subgraph}
    {Z : Set V} {n ℓ : ℕ} (hn : 1 ≤ n) (hnh : n ≤ T.height) (hℓ : ℓ ≤ T.height)
    (hZ : Z ⊆ T.top)
    (hjoin : ∀ z ∈ Z, ∃ v t : T.graph.verts, v.val = z ∧ T.IsJoin F v t ∧
      T.coneDistance v t = n ∧ T.depth t = ℓ)
    (s : T.graph.verts) (hs : T.depth s + (n - 1) = T.height)
    (x : ℕ → T.graph.verts) (hx0 : x 0 = s) (hxc : ∀ r < n - 1, x (r + 1) ∈ T.children (x r)) :
    ∃ Ls : Finset ℕ, (↑Ls : Set ℕ) ⊆ G.cycleLengths ∧ (∀ l ∈ Ls, l ≤ 4 * n + 2) ∧
      ((Finset.range n).filter (fun r => T.IsBranching Z (x r))).card ≤ 2 * Ls.card := by
  classical
  set I := (Finset.range n).filter (fun r => T.IsBranching Z (x r)) with hIdef
  have hpath : ∀ d r, r + d ≤ n - 1 →
      x (r + d) ∈ T.cone (x r) ∧ T.depth (x (r + d)) = T.depth (x r) + d := by
    intro d
    induction d with
    | zero => intro r _; exact ⟨T.mem_cone_self _, rfl⟩
    | succ d ih =>
      intro r hr
      obtain ⟨h1, h2⟩ := ih r (by omega)
      have hc := hxc (r + d) (by omega)
      have e : r + (d + 1) = r + d + 1 := by omega
      rw [e]
      refine ⟨T.mem_cone_trans h1 (T.child_mem_cone hc), ?_⟩
      rw [hc.2, h2]
      omega
  have hmono : ∀ r r', r ≤ r' → r' ≤ n - 1 → x r' ∈ T.cone (x r) := by
    intro r r' h h'
    have := (hpath (r' - r) r (by omega)).1
    rwa [Nat.add_sub_cancel' h] at this
  have hxd : ∀ r ≤ n - 1, T.depth (x r) = T.depth s + r := by
    intro r hr
    have := (hpath r 0 (by omega)).2
    rwa [Nat.zero_add, hx0] at this
  have hxs : ∀ r ≤ n - 1, x r ∈ T.cone s := fun r hr => hx0 ▸ hmono 0 r (Nat.zero_le _) hr
  have hZd : ∀ z : T.graph.verts, z.val ∈ Z → T.depth z = T.height := by
    intro z hz
    obtain ⟨z', hz', hzz⟩ := hZ hz
    rw [← Subtype.ext hzz]
    exact hz'
  obtain ⟨w, hwd, hsw⟩ := T.exists_cone_at_depth (w := s) (d := T.depth s - 1) (Nat.sub_le _ _)
  have hR : ∀ v : T.graph.verts, v.val ∈ Z → v ∈ T.cone s → ∃ a, T.IsRNbr F w s ℓ v a := by
    intro v hvZ hvs
    obtain ⟨v', t, hv', hj, hcd, htd⟩ := hjoin v.val hvZ
    obtain rfl : v' = v := Subtype.ext hv'
    exact ⟨t, T.isRNbr_of_coneDistance hn hnh hs hwd hsw (hZd v' hvZ) hvs hj hcd htd⟩
  by_cases hI : I.Nonempty
  swap
  · refine ⟨∅, by simp, by simp, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hI]
    simp
  have hbr : ∀ i ∈ I, ∃ c z : T.graph.verts, i < n - 1 ∧ c ∈ T.children (x i) ∧
      c ≠ x (i + 1) ∧ z ∈ T.cone c ∧ z.val ∈ Z ∧ ∃ z' ∈ T.cone (x (i + 1)), z'.val ∈ Z := by
    intro i hi
    rw [hIdef, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hin, c₁, hc₁, c₂, hc₂, hne, ⟨z₁, hz₁, hZ₁⟩, ⟨z₂, hz₂, hZ₂⟩⟩ := hi
    have hilt : i < n - 1 := by
      by_contra h
      have h1 := hxd i (by omega)
      have h2 : T.depth c₁ = T.depth (x i) + 1 := hc₁.2
      have h3 := T.depth_le_height c₁
      omega
    have hcx := hxc i hilt
    have h3 : x (i + 1) = c₁ ∨ x (i + 1) = c₂ := by
      by_contra! h
      have hsub : ({c₁, c₂, x (i + 1)} : Set T.graph.verts) ⊆ T.children (x i) := by
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with h | h | h <;> subst h <;> assumption
      have hcard : ({c₁, c₂, x (i + 1)} : Set T.graph.verts).ncard = 3 :=
        Set.ncard_eq_three.mpr ⟨c₁, c₂, x (i + 1), hne, fun e => h.1 e.symm,
          fun e => h.2 e.symm, rfl⟩
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      have := hB (x i)
      omega
    rcases h3 with h | h
    · exact ⟨c₂, z₂, hilt, hc₂, fun e => hne (h.symm.trans e.symm), hz₂, hZ₂,
        z₁, h ▸ hz₁, hZ₁⟩
    · exact ⟨c₁, z₁, hilt, hc₁, fun e => hne (e.trans h), hz₁, hZ₁, z₂, h ▸ hz₂, hZ₂⟩
  have : Nonempty T.graph.verts := ⟨s⟩
  choose! c zo hilt hc hcne hzo hZo hon using hbr
  set imax := I.max' hI
  have himax : imax ∈ I := I.max'_mem hI
  obtain ⟨ztop, hztop, hZtop⟩ := hon imax himax
  let zf : ℕ → T.graph.verts := fun k => if k = n - 1 then ztop else zo k
  have hzfI : ∀ i ∈ I, zf i = zo i := fun i hi => by simp [zf, (hilt i hi).ne]
  have hzftop : zf (n - 1) = ztop := by simp [zf]
  have hztops : ztop ∈ T.cone s :=
    T.mem_cone_trans (hxs (imax + 1) (hilt imax himax)) hztop
  have hzoI : ∀ k ∈ I, zo k ∈ T.cone (x k) := fun k hk =>
    T.mem_cone_trans (T.child_mem_cone (hc k hk)) (hzo k hk)
  have hmem : ∀ k ∈ insert (n - 1) (I : Set ℕ), (zf k).val ∈ Z ∧ zf k ∈ T.cone s := by
    intro k hk
    rcases hk with rfl | hk
    · rw [hzftop]; exact ⟨hZtop, hztops⟩
    · rw [hzfI k hk]
      exact ⟨hZo k hk, T.mem_cone_trans (hxs k (hilt k hk).le) (hzoI k hk)⟩
  obtain ⟨Ls, hLs, hLb, hcard⟩ := T.exists_distinct_cycle_lengths_of_branching (F := F)
    (w := w) (s := s) (ℓ := ℓ) (n := n) x zf I (n - 1) hs (by omega) hℓ
    (fun i hi => hxs i (hilt i hi).le) (fun i hi => hxd i (hilt i hi).le) hilt
    (fun i hi => ⟨c i, hc i hi, x (i + 1), hxc i (hilt i hi), hcne i hi, hzfI i hi ▸ hzo i hi,
      fun k hk hik => by
        rcases hk with rfl | hk
        · rw [hzftop]
          have hle : i ≤ imax := I.le_max' i hi
          exact T.mem_cone_trans (hmono (i + 1) (imax + 1) (by omega) (hilt imax himax)) hztop
        · rw [hzfI k hk]
          exact T.mem_cone_trans (hmono (i + 1) k hik (hilt k hk).le) (hzoI k hk)⟩)
    (fun k hk => hZd _ (hmem k hk).1) (fun k hk => (hmem k hk).2)
    (fun k hk => hR _ (hmem k hk).1 (hmem k hk).2)
  exact ⟨Ls, hLs, hLb, hcard⟩

/-- GKS Theorem 1 (§3), cycle-length form: under the hypotheses of `claims_one_to_three` and the
threshold of `claim4` for all `n ≥ m`, some `n ≥ m` has at least `n / 8` distinct cycle lengths
of `G`, all at most `4 n + 2`. -/
lemma theorem1 [Fintype V] (hT : T.IsMaximalThreeQuarterTree) (hB : T.IsBinary)
    (k : ℕ) (hk : 72 ≤ k) (hG : k + 2 ≤ G.minDegree)
    (ε : ℝ) (hε : ε * (G.minDegree : ℝ) ≤ ((k / 72 : ℕ) : ℝ) / 576)
    (m : ℕ) (hm : 2 ≤ m) (hmp : 2 ^ m + 2 ≤ gksPathOrder G ε)
    (hbig : ∀ n ≥ m, 1056 * n ^ 2 * (n + 1) * 8 ^ (n - 1) < 9 ^ (n - 1))
    (hbig4 : ∀ n ≥ m, (33 * n ^ 2 * (n + 1)) ^ 4 * 162 ^ (n - 1) < 256 ^ (n - 1)) :
    ∃ n ≥ m, ∃ Ls : Finset ℕ, (↑Ls : Set ℕ) ⊆ G.cycleLengths ∧ (∀ l ∈ Ls, l ≤ 4 * n + 2) ∧
      n ≤ 8 * Ls.card := by
  obtain ⟨F, -, n, hn, hnh, ℓ, hℓ, -, Z, hZ, hjoin, s, hs, ha, hb⟩ :=
    T.claims_one_to_three hT hB k hk hG ε hε m hm hmp hbig
  have hZt : Z ⊆ T.top := hZ.trans Set.inter_subset_right
  obtain ⟨x, hx0, hxc, -, hcount⟩ :=
    T.claim4 hB Z hZt n (by omega) s hs ha hb (hbig4 n hn)
  obtain ⟨Ls, hLs, hLb, hcard⟩ := T.exists_distinct_cycle_lengths_of_path hB (F := F)
    (by omega) hnh hℓ hZt hjoin s hs x hx0 hxc
  exact ⟨n, hn, Ls, hLs, hLb, by omega⟩

end GksRootedTree

/-- Many cycle lengths in a short range carry a fixed reciprocal mass above a low threshold:
if `n ≥ 1`, the positive naturals in `Ls` are at most `4 n + 2` and number at least `n / 8`,
then those at least `L` (with `16 L ≤ n`) have reciprocal sum at least `1 / 96`. Discarding
the lengths below `L` loses at most `L ≤ n / 16` of them (GKS Corollary 1, counting form). -/
lemma reciprocal_ge_of_many_lengths (Ls : Finset ℕ) (n L : ℕ) (hn : 1 ≤ n)
    (hpos : ∀ l ∈ Ls, 0 < l) (hle : ∀ l ∈ Ls, l ≤ 4 * n + 2) (hcard : n ≤ 8 * Ls.card)
    (hL : 16 * L ≤ n) :
    (1 : ℝ) / 96 ≤ ∑ l ∈ Ls.filter (fun l => L ≤ l), (1 : ℝ) / l := by
  have hsmall : (Ls.filter (fun l => ¬ L ≤ l)).card ≤ L := by
    calc (Ls.filter (fun l => ¬ L ≤ l)).card ≤ (Finset.range L).card := by
          apply Finset.card_le_card
          intro l hl
          simp only [Finset.mem_filter, not_le] at hl
          exact Finset.mem_range.mpr hl.2
      _ = L := Finset.card_range L
  have hsplit := Finset.card_filter_add_card_filter_not (s := Ls) (fun l => L ≤ l)
  set A := Ls.filter (fun l => L ≤ l)
  have hA : n ≤ 16 * A.card := by omega
  have hterm : ∀ l ∈ A, (1 : ℝ) / (4 * n + 2) ≤ (1 : ℝ) / l := by
    intro l hl
    have hl' := Finset.mem_filter.mp hl
    have h0 : (0 : ℝ) < l := by exact_mod_cast hpos l hl'.1
    have h1 : (l : ℝ) ≤ 4 * n + 2 := by exact_mod_cast hle l hl'.1
    exact one_div_le_one_div_of_le h0 h1
  have hsum : (A.card : ℝ) * ((1 : ℝ) / (4 * n + 2)) ≤ ∑ l ∈ A, (1 : ℝ) / l := by
    have := Finset.card_nsmul_le_sum A (fun l => (1 : ℝ) / l) _ hterm
    simpa [nsmul_eq_mul] using this
  refine le_trans ?_ hsum
  have hA' : (n : ℝ) ≤ 16 * A.card := by exact_mod_cast hA
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by norm_num), mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- GKS Theorem 1 for a graph: with `ε · 82944 ≤ 1` and minimum degree at least `148`, past a
fixed threshold `M ≥ 2`, every `m ≥ M` with `2 ^ m + 2 ≤ p(G, ε)` has some `n ≥ m` with at
least `n / 8` distinct cycle lengths, all at most `4 n + 2`. The tree is the binary maximal
three-quarter tree grown from a vertex and two of its neighbors, and `k = δ(G) - 2`. -/
lemma theorem1_graph :
    ∃ M ≥ 2, ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (ε : ℝ),
      ε * 82944 ≤ 1 → 148 ≤ G.minDegree → ∀ m ≥ M, 2 ^ m + 2 ≤ gksPathOrder G ε →
        ∃ n ≥ m, ∃ Ls : Finset ℕ, (↑Ls : Set ℕ) ⊆ G.cycleLengths ∧
          (∀ l ∈ Ls, l ≤ 4 * n + 2) ∧ n ≤ 8 * Ls.card := by
  obtain ⟨n₃, hn₃⟩ := claim3_threshold
  obtain ⟨n₄, hn₄⟩ := claim4_threshold
  refine ⟨max 2 (max n₃ n₄), le_max_left _ _, ?_⟩
  intro V _ _ G ε hε hδ m hm hmp
  obtain ⟨r⟩ := ‹Nonempty V›
  have hdeg : 1 < (G.neighborFinset r).card := by
    rw [card_neighborFinset_eq_degree]
    exact lt_of_lt_of_le (by omega) (hδ.trans (G.minDegree_le_degree r))
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hdeg
  rw [mem_neighborFinset] at hx hy
  obtain ⟨T, -, hT, hB⟩ := GksRootedTree.exists_binary_maximal_of_neighbors hx hy hxy
  have hεk : ε * (G.minDegree : ℝ) ≤ (((G.minDegree - 2) / 72 : ℕ) : ℝ) / 576 := by
    have hq : G.minDegree ≤ 144 * ((G.minDegree - 2) / 72) := by omega
    have hq' : (G.minDegree : ℝ) ≤ 144 * (((G.minDegree - 2) / 72 : ℕ) : ℝ) := by
      exact_mod_cast hq
    have h0 : (0 : ℝ) ≤ G.minDegree := Nat.cast_nonneg _
    nlinarith
  exact T.theorem1 hT hB (G.minDegree - 2) (by omega) (by omega) ε hεk m
    (le_trans (le_max_left _ _) hm) hmp
    (fun n hn => hn₃ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hm.trans hn)))
    (fun n hn => hn₄ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hm.trans hn)))

/-- A subgraph has no cycle longer than its number of vertices. -/
lemma subgraph_cycleLength_le_ncard {V : Type*} [Finite V] {G : SimpleGraph V}
    (H : G.Subgraph) {a : ℕ} (ha : a ∈ H.coe.cycleLengths) : a ≤ H.verts.ncard :=
  Lemmas.subgraph_cycleLength_le_ncard H ha

/-- GKS Corollary 1 for a graph: under the hypotheses of `theorem1_graph`, some `n ≥ m` has
reciprocal cycle-length mass at least `1 / 96` above any `L` with `16 L ≤ n`, here written as
the mass on cycle lengths outside any set `S` of numbers below `L`. -/
lemma corollary1_graph :
    ∃ M ≥ 2, ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (ε : ℝ),
      ε * 82944 ≤ 1 → 148 ≤ G.minDegree → ∀ m ≥ M, 2 ^ m + 2 ≤ gksPathOrder G ε →
        ∃ n ≥ m, ∀ (S : Set ℕ) (L : ℕ), 16 * L ≤ n → (∀ a ∈ S, a < L) →
          (1 : ℝ) / 96 ≤ ∑ᶠ a ∈ G.cycleLengths \ S, (1 : ℝ) / a := by
  obtain ⟨M, hM, hthm⟩ := theorem1_graph
  refine ⟨M, hM, ?_⟩
  intro V _ _ G ε hε hδ m hm hmp
  obtain ⟨n, hn, Ls, hLs, hle, hcard⟩ := hthm G ε hε hδ m hm hmp
  refine ⟨n, hn, fun S L hL hS => ?_⟩
  have hfin : (G.cycleLengths \ S).Finite := (Lemmas.cycleLengths_finite G).sdiff
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine (reciprocal_ge_of_many_lengths Ls n L (by omega) (fun l hl => ?_) hle hcard hL).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) (fun _ _ _ => by positivity))
  · obtain ⟨v, w, hw, hlen⟩ := hLs hl
    have := hw.three_le_length
    omega
  · obtain ⟨hl, hLl⟩ := Finset.mem_filter.mp hl
    rw [Set.Finite.mem_toFinset]
    exact ⟨hLs hl, fun hlS => absurd (hS l hlS) (not_lt.mpr hLl)⟩

/-- GKS Corollary 1, as used in the §5 descent: if a subgraph `H` has fewer than `n / 16`
vertices (`16 (|V(H)| + 1) ≤ n`), the cycle lengths of `G` that `H` does not realize carry
reciprocal mass at least `1 / 96`. -/
lemma corollary1_subgraph :
    ∃ M ≥ 2, ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (ε : ℝ),
      ε * 82944 ≤ 1 → 148 ≤ G.minDegree → ∀ m ≥ M, 2 ^ m + 2 ≤ gksPathOrder G ε →
        ∃ n ≥ m, ∀ H : G.Subgraph, 16 * (H.verts.ncard + 1) ≤ n →
          (1 : ℝ) / 96 ≤ ∑ᶠ a ∈ G.cycleLengths \ H.coe.cycleLengths, (1 : ℝ) / a := by
  obtain ⟨M, hM, hcor⟩ := corollary1_graph
  refine ⟨M, hM, ?_⟩
  intro V _ _ G ε hε hδ m hm hmp
  obtain ⟨n, hn, hmass⟩ := hcor G ε hε hδ m hm hmp
  exact ⟨n, hn, fun H hH => hmass _ _ hH fun a ha =>
    Nat.lt_succ_of_le (subgraph_cycleLength_le_ncard H ha)⟩

private structure DescentGraph where
  Vertex : Type
  finite : Fintype Vertex
  graph : SimpleGraph Vertex

attribute [instance] DescentGraph.finite

private noncomputable def DescentGraph.degree (G : DescentGraph) : ℝ := G.graph.minDegree

private noncomputable def DescentGraph.lengths (G : DescentGraph) : Finset ℕ :=
  (Lemmas.cycleLengths_finite G.graph).toFinset

/-- Combine a terminal logarithmic bound or a degree-preserving descent with a
fixed reciprocal contribution outside the smaller graph's cycle lengths. -/
lemma reciprocal_cycleLengths_of_descent
    (c b ε mass : ℝ) (hc : 0 < c) (hb : 1 ≤ b) (hε : 0 < ε) (hε' : ε < 1)
    (hmass : 0 < mass)
    (step : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), b < (G.minDegree : ℝ) →
      c * Real.log (G.minDegree : ℝ) ≤ ∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a ∨
        ∃ H : G.Subgraph, ε * (G.minDegree : ℝ) ≤ (H.coe.minDegree : ℝ) ∧
          mass ≤ ∑ᶠ a ∈ G.cycleLengths \ H.coe.cycleLengths, (1 : ℝ) / a) :
    ∃ c > (0 : ℝ), ∃ b : ℝ, ∀ k ≥ b,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        k ≤ (G.minDegree : ℝ) →
          c * Real.log k ≤ ∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a := by
  let loss := -Real.log ε
  have hloss : 0 < loss := neg_pos.mpr (Real.log_neg hε hε')
  let slope := min c (mass / loss)
  have hslope : 0 < slope := lt_min hc (div_pos hmass hloss)
  have hcost : slope * loss ≤ mass :=
    (le_div_iff₀ hloss).mp (min_le_right _ _)
  have hlogb : 0 ≤ Real.log b := Real.log_nonneg hb
  have bound (x : DescentGraph) :
      slope * (Real.log x.degree - Real.log b) ≤ ∑ a ∈ x.lengths, (1 : ℝ) / a := by
    apply Lemmas.weight_ge_of_finset_descent DescentGraph.lengths (fun a => (1 : ℝ) / a)
      (Real.log ∘ DescentGraph.degree) slope (Real.log b) loss hslope.le
    · intro a
      positivity
    intro x hx
    change Real.log b < Real.log x.degree at hx
    have hxdegree : 0 < x.degree := by
      have hnonneg : 0 ≤ x.degree := Nat.cast_nonneg _
      by_contra! h
      have heq := le_antisymm h hnonneg
      simp [heq, not_lt.mpr hlogb] at hx
    have hlarge := (Real.log_lt_log_iff (by linarith : 0 < b) hxdegree).mp hx
    rcases step x.Vertex x.graph hlarge with hterminal | ⟨H, hdegree, hband⟩
    · left
      have hsmall : slope * (Real.log x.degree - Real.log b) ≤
          c * Real.log x.degree :=
        calc
          _ ≤ slope * Real.log x.degree := by
            apply mul_le_mul_of_nonneg_left _ hslope.le
            linarith
          _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_left _ _) (hlogb.trans hx.le)
      exact hsmall.trans (by
        simpa only [DescentGraph.degree, DescentGraph.lengths,
          finsum_mem_eq_finite_toFinset_sum _ (Lemmas.cycleLengths_finite x.graph)]
          using hterminal)
    · right
      let y : DescentGraph := ⟨H.verts, inferInstance, H.coe⟩
      have hsubset : y.lengths ⊆ x.lengths := by
        intro a ha
        have ha' : a ∈ H.coe.cycleLengths := by simpa [DescentGraph.lengths, y] using ha
        simpa [DescentGraph.lengths] using
          Lemmas.cycleLengths_subset_of_injective_hom H.hom Subtype.val_injective ha'
      have hband' : mass ≤ ∑ a ∈ x.lengths \ y.lengths, (1 : ℝ) / a := by
        have hfinite : (x.graph.cycleLengths \ H.coe.cycleLengths).Finite :=
          (Lemmas.cycleLengths_finite x.graph).sdiff
        rw [finsum_mem_eq_finite_toFinset_sum _ hfinite] at hband
        convert hband using 2
        ext a
        simp [DescentGraph.lengths, y]
      have hstrict : y.lengths ⊂ x.lengths := by
        refine lt_of_le_of_ne hsubset ?_
        intro heq
        simp [heq, not_le.mpr hmass] at hband'
      refine ⟨y, hstrict, ?_, hcost.trans hband'⟩
      have hpos : 0 < ε * x.degree := mul_pos hε hxdegree
      change Real.log x.degree - loss ≤ Real.log y.degree
      rw [show Real.log x.degree - loss = Real.log (ε * x.degree) by
        rw [Real.log_mul hε.ne' hxdegree.ne']
        dsimp [loss]
        ring]
      exact Real.log_le_log hpos hdegree
  refine ⟨slope / 2, by positivity, Real.exp (2 * Real.log b), ?_⟩
  intro k hk V _ G hdegree
  let x : DescentGraph := ⟨V, inferInstance, G⟩
  have hkpos := (Real.exp_pos _).trans_le hk
  have hlogk : 2 * Real.log b ≤ Real.log k := (Real.le_log_iff_exp_le hkpos).2 hk
  have hlogdegree := Real.log_le_log hkpos hdegree
  have hscale : slope / 2 * Real.log k ≤ slope * (Real.log x.degree - Real.log b) := by
    change Real.log k ≤ Real.log x.degree at hlogdegree
    calc
      _ = slope * (Real.log k / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hslope.le
  exact hscale.trans (by
    simpa only [DescentGraph.lengths,
      finsum_mem_eq_finite_toFinset_sum _ (Lemmas.cycleLengths_finite G)]
      using bound x)

/-- GKS Lemma 3 (§4): for a two-colouring `P` of `[1, n]` using both colours, there is an
`m ≥ 2` such that every `k ≤ n / 3` not divisible by `m` is the difference of two points of
`[1, n]` with different colours. -/
lemma gks_lemma3 (P : ℕ → Prop) {n : ℕ} (hU : ∃ x, 1 ≤ x ∧ x ≤ n ∧ P x)
    (hV : ∃ x, 1 ≤ x ∧ x ≤ n ∧ ¬ P x) :
    ∃ m ≥ 2, ∀ k, 1 ≤ k → 3 * k ≤ n → ¬ m ∣ k →
      ∃ x, 1 ≤ x ∧ x + k ≤ n ∧ (P x ↔ ¬ P (x + k)) :=
  Lemmas.exists_modulus_two_coloring_differences P hU hV

/-- Invariant of the GKS Lemma 4 construction (a depth-first search stopped early): every
vertex of `Y` (the finished vertices) has all its neighbors in `S ∪ Y`, and `S` (the current
stack) lies on a path avoiding `Y`, or is empty. -/
def Lemma4Inv {V : Type*} (G : SimpleGraph V) (Y S : Finset V) : Prop :=
  (∀ y ∈ Y, ∀ u, G.Adj y u → u ∈ S ∨ u ∈ Y) ∧
    (S = ∅ ∨ ∃ u v : V, ∃ P : G.Walk u v, P.IsPath ∧ (∀ w ∈ P.support, w ∉ Y) ∧
      ∀ w ∈ S, w ∈ P.support)

/-- One step of the GKS Lemma 4 construction: extend the current path maximally away from the
finished vertices; its free end has all neighbors on the path or finished, so it can be
finished too. -/
lemma lemma4Inv_step {V : Type*} [Fintype V] {G : SimpleGraph V} {Y S : Finset V}
    (h : Lemma4Inv G Y S) (hY : Y.card < Fintype.card V) :
    ∃ Y' S' : Finset V, Lemma4Inv G Y' S' ∧ Y'.card = Y.card + 1 := by
  obtain ⟨hN, hS⟩ := h
  have hstart : ∃ u v : V, ∃ P : G.Walk u v, P.IsPath ∧ (∀ w ∈ P.support, w ∉ Y) ∧
      ∀ w ∈ S, w ∈ P.support := by
    rcases hS with rfl | hP
    · obtain ⟨w, hw⟩ : ∃ w, w ∉ Y := by
        by_contra! hall
        have : Y = Finset.univ := Finset.eq_univ_of_forall hall
        rw [this, Finset.card_univ] at hY
        exact lt_irrefl _ hY
      exact ⟨w, w, Walk.nil, Walk.IsPath.nil, by simpa using hw, by simp⟩
    · exact hP
  let C : Set ℕ := {L | ∃ u v : V, ∃ P : G.Walk u v, P.IsPath ∧ (∀ w ∈ P.support, w ∉ Y) ∧
      (∀ w ∈ S, w ∈ P.support) ∧ P.length = L}
  have hCne : C.Nonempty := by
    obtain ⟨u, v, P, hP, hPY, hPS⟩ := hstart
    exact ⟨P.length, u, v, P, hP, hPY, hPS, rfl⟩
  have hCbdd : BddAbove C := by
    refine ⟨Fintype.card V, ?_⟩
    rintro _ ⟨u, v, P, hP, -, -, rfl⟩
    exact hP.length_lt.le
  obtain ⟨y, v, Q, hQ, hQY, hQS, hQlen⟩ := Nat.sSup_mem hCne hCbdd
  have hmax : ∀ u, G.Adj y u → u ∈ Q.support ∨ u ∈ Y := by
    intro u hu
    by_contra! hcon
    have hP' : (Walk.cons hu.symm Q).IsPath := hQ.cons hcon.1
    have hmem : (Walk.cons hu.symm Q).length ∈ C := by
      refine ⟨u, v, _, hP', ?_, ?_, rfl⟩
      · intro w hw
        rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact hcon.2
        · exact hQY w hw
      · intro w hw
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem _ (hQS w hw)
    have := le_csSup hCbdd hmem
    rw [Walk.length_cons] at this
    omega
  have hyY : y ∉ Y := hQY y Q.start_mem_support
  cases Q with
  | nil =>
    refine ⟨insert y Y, ∅, ⟨?_, Or.inl rfl⟩, Finset.card_insert_of_notMem hyY⟩
    intro y' hy' u hu
    right
    rcases Finset.mem_insert.mp hy' with rfl | hy'
    · rcases hmax u hu with h | h
      · simp only [Walk.support_nil, List.mem_singleton] at h
        exact absurd h.symm hu.ne
      · exact Finset.mem_insert_of_mem h
    · rcases hN y' hy' u hu with h | h
      · have := hQS u h
        simp only [Walk.support_nil, List.mem_singleton] at this
        exact this ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem h
  | cons h Q' =>
    rw [Walk.cons_isPath_iff] at hQ
    refine ⟨insert y Y, Q'.support.toFinset, ⟨?_, Or.inr ⟨_, _, Q', hQ.1, ?_, fun w hw =>
      List.mem_toFinset.mp hw⟩⟩, Finset.card_insert_of_notMem hyY⟩
    · intro y' hy' u hu
      have hsupp : u ∈ (Walk.cons h Q').support → u ≠ y →
          u ∈ Q'.support.toFinset ∨ u ∈ insert y Y := by
        intro hu1 hu2
        rw [Walk.support_cons, List.mem_cons] at hu1
        rcases hu1 with rfl | hu1
        · exact absurd rfl hu2
        · exact Or.inl (List.mem_toFinset.mpr hu1)
      rcases Finset.mem_insert.mp hy' with rfl | hy'
      · rcases hmax u hu with h' | h'
        · exact hsupp h' hu.ne.symm
        · exact Or.inr (Finset.mem_insert_of_mem h')
      · rcases hN y' hy' u hu with h' | h'
        · by_cases huy : u = y
          · exact Or.inr (huy ▸ Finset.mem_insert_self _ _)
          · exact hsupp (hQS u h') huy
        · exact Or.inr (Finset.mem_insert_of_mem h')
    · intro w hw
      rw [Finset.mem_insert, not_or]
      refine ⟨fun hwy => hQ.2 (hwy ▸ hw), hQY w ?_⟩
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ hw

/-- The GKS Lemma 4 construction can be run for any number of steps up to the order. -/
lemma lemma4Inv_exists {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∀ k ≤ Fintype.card V, ∃ Y S : Finset V, Lemma4Inv G Y S ∧ Y.card = k := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨∅, ∅, ⟨by simp, Or.inl rfl⟩, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨Y, S, hinv, hY⟩ := ih (by omega)
    obtain ⟨Y', S', hinv', hY'⟩ := lemma4Inv_step hinv (by omega)
    exact ⟨Y', S', hinv', by omega⟩

/-- GKS Lemma 4 (§5): a nonempty finite graph with longest-path order `p` has a set `X` of `p`
vertices and a set `W ⊇ X` of at most `2 p` vertices containing every neighbor of `X`, so the
subgraph induced on `W` keeps the full degree on `X`. Use it to find a small subgraph
(order at most twice the longest path) where half of the vertices keep their degree. -/
lemma gks_lemma4 {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ X W : Finset V, X ⊆ W ∧ X.Nonempty ∧ X.card = longestPathOrder G ∧
      W.card ≤ 2 * longestPathOrder G ∧ ∀ x ∈ X, ∀ u, G.Adj x u → u ∈ W := by
  obtain ⟨u, v, P, hP, hPlen⟩ := longestPathOrder_attained G
  have hp : longestPathOrder G ≤ Fintype.card V := by
    have := hP.length_lt
    omega
  obtain ⟨Y, S, ⟨hN, hS⟩, hYc⟩ := lemma4Inv_exists G _ hp
  have hScard : S.card ≤ longestPathOrder G := by
    rcases hS with rfl | ⟨a, b, Q, hQ, -, hQS⟩
    · simp
    · calc S.card ≤ Q.support.toFinset.card :=
            Finset.card_le_card (fun w hw => List.mem_toFinset.mpr (hQS w hw))
        _ ≤ Q.support.length := List.toFinset_card_le _
        _ = Q.length + 1 := Walk.length_support _
        _ ≤ _ := path_order_le_longestPathOrder hQ
  refine ⟨Y, S ∪ Y, Finset.subset_union_right, ?_, hYc, ?_, ?_⟩
  · rw [← Finset.card_pos, hYc, ← hPlen]
    omega
  · have := Finset.card_union_le S Y
    omega
  · intro x hx w hw
    rcases hN x hx w hw with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h

/-- GKS Corollary 4 (§5): a nonempty finite graph of minimum degree `δ ≥ 1` has a nonempty
subgraph of minimum degree at least `δ / 8` with at most twice as many vertices as a longest
path. From Lemma 4 and GKS Lemma 1 (`exists_marked_degree_core_with_edge_cover`). -/
lemma gks_corollary4 {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hδ : 1 ≤ G.minDegree) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧ (G.minDegree : ℝ) / 8 ≤ (H.coe.minDegree : ℝ) ∧
      H.verts.ncard ≤ 2 * longestPathOrder G := by
  obtain ⟨X, W, hXW, hXne, hXc, hWc, hN⟩ := gks_lemma4 G
  let F : G.Subgraph := (⊤ : G.Subgraph).induce (W : Set V)
  have hFv : F.verts = (W : Set V) := rfl
  have hnb : ∀ x ∈ (X : Set V), G.minDegree ≤ (F.neighborSet x).ncard := by
    intro x hx
    have hxW : x ∈ W := hXW hx
    have heq : F.neighborSet x = G.neighborSet x := by
      ext u
      simp only [Subgraph.mem_neighborSet, mem_neighborSet, F, Subgraph.induce_adj,
        Subgraph.top_adj]
      exact ⟨fun h => h.2.2, fun h => ⟨hxW, hN x hx u h, h⟩⟩
    rw [heq, G.ncard_neighborSet]
    exact G.minDegree_le_degree x
  have hWX : (W.card : ℝ) ≤ 2 * X.card := by
    rw [hXc]
    exact_mod_cast hWc
  obtain ⟨H, hHF, hHne, hHdeg, -, -⟩ :=
    Lemmas.exists_marked_degree_core_with_edge_cover F (X : Set V)
      (by rw [hFv]; exact_mod_cast hXW) (by exact_mod_cast hXne) G.minDegree (by omega)
      ((G.minDegree : ℝ) / 8)
      (by
        rw [hFv, Set.ncard_coe_finset, Set.ncard_coe_finset]
        have h0 : (0 : ℝ) ≤ G.minDegree := Nat.cast_nonneg _
        nlinarith)
      hnb
  refine ⟨H, hHne, hHdeg, ?_⟩
  calc H.verts.ncard ≤ F.verts.ncard := Set.ncard_le_ncard hHF.1 (Set.toFinite _)
    _ = W.card := by rw [hFv, Set.ncard_coe_finset]
    _ ≤ _ := hWc

/-- The start of a longest path has all its neighbors on the path, so a nonempty finite graph
has a path with more vertices than its minimum degree: `δ(G) + 1 ≤ p(G)`. -/
lemma minDegree_lt_longestPathOrder {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.minDegree < longestPathOrder G := by
  obtain ⟨u, v, P, hP, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hsub : G.neighborFinset u ⊆ P.support.toFinset.erase u := by
    intro w hw
    rw [mem_neighborFinset] at hw
    rw [Finset.mem_erase, List.mem_toFinset]
    refine ⟨hw.ne.symm, ?_⟩
    by_contra hwP
    have := hmax w v (Walk.cons hw.symm P) (hP.cons hwP)
    rw [Walk.length_cons] at this
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr P.start_mem_support),
    card_neighborFinset_eq_degree] at hcard
  have h1 := List.toFinset_card_le P.support
  rw [Walk.length_support] at h1
  have h2 := path_order_le_longestPathOrder hP
  have h3 := G.minDegree_le_degree u
  omega

/-- The GKS path parameter is at least the relative degree bound: `ε δ(G) < p(G, ε)`, once
some nonempty subgraph is eligible. -/
lemma lt_gksPathOrder {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ε : ℝ} (H : G.Subgraph) (hH : H.verts.Nonempty)
    (hdeg : ε * (G.minDegree : ℝ) ≤ (H.coe.minDegree : ℝ)) :
    ε * (G.minDegree : ℝ) < gksPathOrder G ε := by
  obtain ⟨K, hK, hKdeg, hKp⟩ := gksPathOrder_attained H hH hdeg
  have : Nonempty K.verts := hK.to_subtype
  have h := minDegree_lt_longestPathOrder K.coe
  rw [hKp] at h
  exact hKdeg.trans_lt (by exact_mod_cast h)

/-- The GKS path parameter is monotone in the relative degree: a smaller `ε` allows more
subgraphs, so `p(G, ε) ≤ p(G, ε')` for `ε ≤ ε'` once some subgraph is eligible for `ε'`. -/
lemma gksPathOrder_mono {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ε ε' : ℝ} (hεε' : ε ≤ ε') (H : G.Subgraph) (hH : H.verts.Nonempty)
    (hdeg : ε' * (G.minDegree : ℝ) ≤ (H.coe.minDegree : ℝ)) :
    gksPathOrder G ε ≤ gksPathOrder G ε' := by
  obtain ⟨K, hK, hKdeg, hKp⟩ := gksPathOrder_attained H hH hdeg
  rw [← hKp]
  exact gksPathOrder_le K hK
    ((mul_le_mul_of_nonneg_right hεε' (Nat.cast_nonneg _)).trans hKdeg)

/-- GKS §4 "almost all even numbers" (memo `Lemmas.AlmostAllEven`). -/
abbrev AlmostAllEven (S : Set ℕ) (A B : ℕ) : Prop := Lemmas.AlmostAllEven S A B

/-- GKS Proposition 1 (memo `Lemmas.reciprocal_ge_log_of_almostAllEven`). -/
lemma reciprocal_ge_log_of_almostAllEven {S : Set ℕ} (hS : S.Finite) {A B : ℕ} (hA : 1 ≤ A)
    (hB : 256 * A ≤ B) (h : AlmostAllEven S A B) :
    (1 / 8 : ℝ) * Real.log ((B : ℝ) / A) ≤ ∑ᶠ a ∈ S, (1 : ℝ) / a :=
  Lemmas.reciprocal_ge_log_of_almostAllEven hS hA hB h

/-- The Lemma 3 counting step of GKS Theorem 2 (memo `Lemmas.almostAllEven_of_coloring`). -/
lemma almostAllEven_of_coloring (S : Set ℕ) (P : ℕ → Prop) (n h : ℕ)
    (hU : ∃ x, 1 ≤ x ∧ x ≤ n ∧ P x) (hV : ∃ x, 1 ≤ x ∧ x ≤ n ∧ ¬ P x)
    (hS : ∀ x y, 1 ≤ x → x < y → y ≤ n → (P x ↔ ¬ P y) → 2 * h + 2 * (y - x) ∈ S) :
    AlmostAllEven S (2 * h + 2) (2 * h + 2 * (n / 3)) :=
  Lemmas.almostAllEven_of_coloring S P n h hU hV hS

/-- The whole graph as a subgraph keeps the minimum degree: `δ(G) ≤ δ(⊤.coe)`. Use it to show
the graph itself is eligible in `gksPathOrder` (so `ε δ(G) < p(G, ε)` for `ε ≤ 1`). -/
lemma minDegree_le_top_coe_minDegree {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.minDegree ≤ (⊤ : G.Subgraph).coe.minDegree := by
  by_cases hV : Nonempty V
  · have : Nonempty (⊤ : G.Subgraph).verts := ⟨⟨hV.some, trivial⟩⟩
    apply le_minDegree_of_forall_le_degree
    intro v
    rw [Subgraph.coe_degree]
    refine (G.minDegree_le_degree v).trans (le_of_eq ?_)
    rw [← card_neighborSet_eq_degree]
    unfold Subgraph.degree
    exact Fintype.card_congr'
      (congrArg (fun s : Set V => ↥s) (Subgraph.neighborSet_top (G := G) v.val)).symm
  · rw [not_nonempty_iff] at hV
    rw [G.minDegree_of_subsingleton]
    exact Nat.zero_le _

/-- The path parameter exceeds the relative degree bound of the graph itself:
`ε δ(G) < p(G, ε)` for `ε ≤ 1` and nonempty `G`. -/
lemma lt_gksPathOrder_self {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {ε : ℝ} (hε : ε ≤ 1) :
    ε * (G.minDegree : ℝ) < gksPathOrder G ε := by
  refine lt_gksPathOrder ⊤ ⟨Classical.arbitrary V, trivial⟩ ?_
  calc ε * (G.minDegree : ℝ) ≤ 1 * G.minDegree :=
        mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)
    _ = G.minDegree := one_mul _
    _ ≤ _ := by exact_mod_cast minDegree_le_top_coe_minDegree G

/-- The height of a three-quarter tree is logarithmic in the order of the ambient graph:
`(3/2) ^ h(T) ≤ |V|` (GKS §4, (13), from the level growth of §2). -/
lemma GksRootedTree.three_halves_pow_height_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (T : GksRootedTree G) (hT : T.IsThreeQuarterTree) :
    (3 / 2 : ℝ) ^ T.height ≤ Fintype.card V := by
  have h1 := T.level_growth_exp hT le_rfl
  have h2 : (T.level T.height).ncard ≤ Fintype.card V := by
    calc (T.level T.height).ncard ≤ Nat.card T.graph.verts := Set.ncard_le_card _
      _ = T.graph.verts.ncard := Nat.card_coe_set_eq _
      _ ≤ Nat.card V := Set.ncard_le_card _
      _ = Fintype.card V := Nat.card_eq_fintype_card
  have h1' : (3 : ℝ) ^ T.height ≤ 2 ^ T.height * (T.level T.height).ncard := by exact_mod_cast h1
  have h2' : ((T.level T.height).ncard : ℝ) ≤ Fintype.card V := by exact_mod_cast h2
  rw [div_pow, div_le_iff₀ (by positivity)]
  nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) T.height]

/-- Indexed path to a walk (memo `Lemmas.exists_isPath_of_seq`). -/
lemma exists_isPath_of_seq {V : Type*} {G : SimpleGraph V} (s : ℕ → V) (a L : ℕ)
    (hadj : ∀ i < L, G.Adj (s (a + i)) (s (a + i + 1)))
    (hinj : ∀ i ≤ L, ∀ j ≤ L, s (a + i) = s (a + j) → i = j) :
    ∃ W : G.Walk (s a) (s (a + L)), W.IsPath ∧ W.length = L ∧
      ∀ x ∈ W.support, ∃ i ≤ L, s (a + i) = x :=
  Lemmas.exists_isPath_of_seq s a L hadj hinj

/-- GKS §4, the cycle `H(p, q)` of Theorem 2: two distinct tree vertices `a`, `b` of depth `ℓ`
joined by a path `W` of `G` that meets no tree vertex of depth below `ℓ` close, together with the
tree path `U'(a, b)`, a cycle of length `2 (ℓ - lcaDepth a b) + |W|`. -/
lemma GksRootedTree.cycle_length_of_path_above {V : Type*} {G : SimpleGraph V}
    (T : GksRootedTree G) {a b : T.graph.verts} {ℓ : ℕ} (ha : T.depth a = ℓ)
    (hb : T.depth b = ℓ) (hab : a ≠ b) (W : G.Walk a.val b.val) (hW : W.IsPath)
    (hlow : ∀ x ∈ W.support, ∀ y : T.graph.verts, y.val = x → ℓ ≤ T.depth y) :
    2 * (ℓ - T.lcaDepth a b) + W.length ∈ G.cycleLengths := by
  obtain ⟨Q, hQ, hQlen, hQs⟩ := T.exists_graph_path_lca (ha.trans hb.symm)
  have hlca : T.lcaDepth a b < ℓ := by
    obtain ⟨u, hu, hau, hbu⟩ := T.exists_lca a b
    have hle : T.lcaDepth a b ≤ ℓ := ha ▸ Nat.findGreatest_le _
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      exact hab ((T.eq_of_mem_cone_of_depth_le hau (by omega)).trans
        (T.eq_of_mem_cone_of_depth_le hbu (by omega)).symm)
  have hWpos : 1 ≤ W.length := by
    by_contra! h
    exact hab (Subtype.ext (Walk.eq_of_length_eq_zero (p := W) (by omega)))
  have h3 : 3 ≤ W.length + Q.length := by rw [hQlen, ha]; omega
  rw [ha] at hQlen
  rw [← hQlen, add_comm]
  refine Lemmas.length_add_mem_cycleLengths_of_paths hW hQ ?_ h3
  intro x hxW hxQ
  obtain ⟨y', rfl, hy'⟩ := hQs x hxQ
  have h1 := hlow _ hxW y' rfl
  rcases hy' with h | h
  · have := T.depth_le_of_mem_cone h
    exact Or.inl (congrArg Subtype.val (T.eq_of_mem_cone_of_depth_le h (by omega)).symm)
  · have := T.depth_le_of_mem_cone h
    exact Or.inr (congrArg Subtype.val (T.eq_of_mem_cone_of_depth_le h (by omega)).symm)

/-- GKS §4, proof of Theorem 2 once the path is found: let `s 0, …, s (2 n - 2)` (`n ≥ 2`) be a
path of `G` whose even positions `s (2 j)` are tree vertices of depth `ℓ` and which meets no tree
vertex of depth below `ℓ`. Splitting the even positions at the lowest common ancestor of all of
them (the root of `U'`, of height `h' ≥ 1`) into one branch `Y₁` and the rest `Y₂`, the cycles
`H(p, q)` have lengths `2 h' + 2 (q - p)`, and Lemma 3 gives almost all even numbers of
`[2 h' + 2, 2 h' + 2 ⌊n / 3⌋]`. -/
lemma GksRootedTree.almostAllEven_of_alternating_path {V : Type*} {G : SimpleGraph V}
    (T : GksRootedTree G) {ℓ n : ℕ} (hn : 2 ≤ n) (s : ℕ → V)
    (hadj : ∀ i < 2 * n - 2, G.Adj (s i) (s (i + 1)))
    (hinj : ∀ i ≤ 2 * n - 2, ∀ j ≤ 2 * n - 2, s i = s j → i = j)
    (heven : ∀ j < n, ∃ y : T.graph.verts, y.val = s (2 * j) ∧ T.depth y = ℓ)
    (hlow : ∀ i ≤ 2 * n - 2, ∀ y : T.graph.verts, y.val = s i → ℓ ≤ T.depth y) :
    ∃ h', 1 ≤ h' ∧ h' ≤ ℓ ∧
      AlmostAllEven G.cycleLengths (2 * h' + 2) (2 * h' + 2 * (n / 3)) := by
  classical
  have : Nonempty T.graph.verts := ⟨T.root⟩
  choose! y hys hyd using heven
  let P : ℕ → Prop := fun d => ∃ u, T.depth u = d ∧ ∀ j < n, y j ∈ T.cone u
  have hroot : T.depth T.root = 0 := by
    have : T.root ∈ T.level 0 := by rw [T.level_zero]; rfl
    exact this
  have hP0 : P 0 := ⟨T.root, hroot, fun j _ => by rw [T.cone_root]; trivial⟩
  obtain ⟨u, hud, hu⟩ : P (Nat.findGreatest P ℓ) :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  set D := Nat.findGreatest P ℓ with hD
  have hDℓ : D ≤ ℓ := Nat.findGreatest_le _
  have hy01 : y 0 ≠ y 1 := by
    intro h
    have := hinj 0 (by omega) 2 (by omega)
      (by rw [← hys 0 (by omega), ← hys 1 (by omega), h])
    omega
  have hDlt : D < ℓ := by
    rcases hDℓ.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hy01
      rw [T.eq_of_mem_cone_of_depth_le (hu 0 (by omega)) (by rw [hyd 0 (by omega)]; omega),
        T.eq_of_mem_cone_of_depth_le (hu 1 (by omega)) (by rw [hyd 1 (by omega)]; omega)]
  obtain ⟨c, hc, hy0c⟩ := T.exists_child_of_mem_cone (hu 0 (by omega))
    (by rw [hud, hyd 0 (by omega)]; exact hDlt)
  have hcd : T.depth c = D + 1 := by rw [hc.2, hud]
  have hcu : c ∈ T.cone u := T.child_mem_cone hc
  let Col : ℕ → Prop := fun i => y (i - 1) ∈ T.cone c
  have hU : ∃ x, 1 ≤ x ∧ x ≤ n ∧ Col x := ⟨1, le_rfl, by omega, hy0c⟩
  have hV : ∃ x, 1 ≤ x ∧ x ≤ n ∧ ¬ Col x := by
    by_contra! h
    have : P (D + 1) := ⟨c, hcd, fun j hj => by simpa [Col] using h (j + 1) (by omega) (by omega)⟩
    exact Nat.findGreatest_is_greatest (P := P) (n := ℓ) (k := D + 1) (by omega) (by omega) this
  refine ⟨ℓ - D, by omega, by omega, ?_⟩
  apply almostAllEven_of_coloring G.cycleLengths Col n (ℓ - D) hU hV
  intro x z hx hxz hz hcol
  obtain ⟨W, hW, hWlen, hWs⟩ := exists_isPath_of_seq (G := G) s (2 * (x - 1)) (2 * (z - x))
    (fun i hi => by
      have := hadj (2 * (x - 1) + i) (by omega)
      simpa [add_assoc] using this)
    (fun i hi j hj h => by have := hinj _ (by omega) _ (by omega) h; omega)
  have he : s (2 * (x - 1) + 2 * (z - x)) = s (2 * (z - 1)) := by congr 1; omega
  have hab : y (x - 1) ≠ y (z - 1) := by
    intro h
    have := hinj (2 * (x - 1)) (by omega) (2 * (z - 1)) (by omega)
      (by rw [← hys _ (by omega), ← hys _ (by omega), h])
    omega
  let W' : G.Walk (y (x - 1)).val (y (z - 1)).val :=
    W.copy (hys _ (by omega)).symm (he.trans (hys _ (by omega)).symm)
  have hW' : W'.IsPath := by simpa [W'] using hW
  have hcyc := T.cycle_length_of_path_above (hyd (x - 1) (by omega)) (hyd (z - 1) (by omega))
    hab W' hW' (by
      intro v hv w hw
      rw [Walk.support_copy] at hv
      obtain ⟨i, hi, rfl⟩ := hWs v hv
      exact hlow _ (by omega) w hw)
  have hlcaD : T.lcaDepth (y (x - 1)) (y (z - 1)) = D := by
    have hge := T.le_lcaDepth (hu (x - 1) (by omega)) (hu (z - 1) (by omega))
    have hlt : T.lcaDepth (y (x - 1)) (y (z - 1)) < D + 1 := by
      by_cases hcx : Col x
      · have hcz : ¬ Col z := fun h => (hcol.mp hcx) h
        rw [← hcd]; exact (T.lcaDepth_lt_of_mem_of_not_mem hcx hcz).1
      · have hcz : Col z := by by_contra h; exact hcx (hcol.mpr h)
        rw [← hcd]; exact (T.lcaDepth_lt_of_mem_of_not_mem hcz hcx).2
    omega
  have hlen : W'.length = 2 * (z - x) := by simp [W', hWlen]
  rw [hlcaD, hlen] at hcyc
  exact hcyc

/-- `AlmostAllEven` passes to a shorter interval: shrinking the upper end keeps it. -/
lemma AlmostAllEven.mono_right {S : Set ℕ} {A B B' : ℕ} (h : AlmostAllEven S A B) (hB : B' ≤ B) :
    AlmostAllEven S A B' := by
  unfold AlmostAllEven Lemmas.AlmostAllEven at h ⊢
  obtain ⟨t, ht, s, hs⟩ := h
  exact ⟨t, ht, s, fun k h1 h2 h3 => hs k h1 (h2.trans hB) h3⟩

/-- Parent in the previous breadth-first layer (memo `Lemmas.exists_adj_dist_eq_pred`). -/
lemma exists_adj_dist_eq_pred {V : Type*} {G : SimpleGraph V} {r x : V} {n : ℕ}
    (hx : G.Reachable r x) (hd : G.dist r x = n + 1) :
    ∃ w, G.Adj w x ∧ G.Reachable r w ∧ G.dist r w = n :=
  Lemmas.exists_adj_dist_eq_pred hx hd

/-- In a saturated tree, every tree vertex is reachable from the root at graph distance equal
to its depth. -/
lemma GksRootedTree.dist_eq_depth_of_saturated {V : Type*} [Finite V] {G : SimpleGraph V}
    (T : GksRootedTree G) (hS : T.IsSaturated) (v : T.graph.verts) :
    G.Reachable T.root.val v.val ∧ G.dist T.root.val v.val = T.depth v := by
  have h := hS (T.depth v) (T.depth_le_height v)
  have hv : v.val ∈ Subtype.val '' T.level (T.depth v) := ⟨v, rfl, rfl⟩
  rw [h] at hv
  exact hv

/-- In a saturated tree, a vertex reachable from the root within the height is a tree vertex. -/
lemma GksRootedTree.mem_verts_of_saturated {V : Type*} {G : SimpleGraph V}
    (T : GksRootedTree G) (hS : T.IsSaturated) {v : V} (hr : G.Reachable T.root.val v)
    (hd : G.dist T.root.val v ≤ T.height) : v ∈ T.graph.verts := by
  have hv : v ∈ {w | G.Reachable T.root.val w ∧ G.dist T.root.val w = G.dist T.root.val v} :=
    ⟨hr, rfl⟩
  rw [← hS _ hd] at hv
  obtain ⟨w, _, rfl⟩ := hv
  exact w.property

/-- GKS §2, saturated extension: if a saturated tree (three-quarter below its top) has an
injective allocation of fresh neighbor pairs to at least three quarters of its top, attaching
*all* vertices at the next distance (each allocated vertex to its allocated parent, the others to
any neighbor on the top) gives a saturated three-quarter tree one level higher. -/
lemma GksRootedTree.exists_saturated_pair_extension {V : Type*} [Finite V] {G : SimpleGraph V}
    (T : GksRootedTree G) (hT : ∀ i < T.height,
      3 * (T.level i).ncard ≤ 4 * {v ∈ T.level i | 2 ≤ (T.children v).ncard}.ncard)
    (hS : T.IsSaturated) (B : Set T.graph.verts) (hB : B ⊆ T.level T.height)
    (hcount : 3 * (T.level T.height).ncard ≤ 4 * B.ncard)
    (pair : (B × Bool) ↪ {v : V // v ∉ T.graph.verts})
    (hadjp : ∀ p, G.Adj p.1.val.val (pair p).val) :
    ∃ U : GksRootedTree G, U.root.val = T.root.val ∧ U.height = T.height + 1 ∧
      U.IsThreeQuarterTree ∧ U.IsSaturated := by
  classical
  set r := T.root.val with hr
  let L : Set V := {v | G.Reachable r v ∧ G.dist r v = T.height + 1}
  have htopdist : ∀ b : T.graph.verts, T.depth b = T.height →
      G.Reachable r b.val ∧ G.dist r b.val = T.height := fun b hb =>
    hb ▸ T.dist_eq_depth_of_saturated hS b
  have hpairL : ∀ p, (pair p).val ∈ L := by
    intro p
    have hb := htopdist p.1.val (hB p.1.property)
    have hadj := hadjp p
    refine ⟨hb.1.trans hadj.reachable, ?_⟩
    have hnot : ¬ G.dist r (pair p).val ≤ T.height := fun hle =>
      (pair p).property (T.mem_verts_of_saturated hS (hb.1.trans hadj.reachable) hle)
    rcases hadj.diff_dist_adj (u := r) with h | h | h <;> omega
  have hdisj : Disjoint T.graph.verts L := by
    rw [Set.disjoint_left]
    intro v hv hL
    have h1 : G.dist r v = T.depth ⟨v, hv⟩ := (T.dist_eq_depth_of_saturated hS ⟨v, hv⟩).2
    have h2 := T.depth_le_height ⟨v, hv⟩
    have h3 : G.dist r v = T.height + 1 := hL.2
    omega
  have htop : ∀ w, G.Reachable r w → G.dist r w = T.height → w ∈ T.top := by
    intro w hw hd
    have : w ∈ {v | G.Reachable T.root.val v ∧ G.dist T.root.val v = T.height} := ⟨hw, hd⟩
    rw [← hS _ le_rfl] at this
    exact this
  have hnbr : ∀ x : L, ∃ w, G.Adj w x.val ∧ w ∈ T.top := by
    intro x
    obtain ⟨w, hw, hwr, hwd⟩ := exists_adj_dist_eq_pred x.property.1 x.property.2
    exact ⟨w, hw, htop w hwr hwd⟩
  choose nbr hnbradj hnbrtop using hnbr
  let parent : L → T.top := fun x =>
    if hx : ∃ p, (pair p).val = x.val then
      ⟨(Classical.choose hx).1.val.val, ⟨(Classical.choose hx).1.val,
        hB (Classical.choose hx).1.property, rfl⟩⟩
    else ⟨nbr x, hnbrtop x⟩
  have hadj : ∀ x, G.Adj (parent x).val x.val := by
    intro x
    by_cases hx : ∃ p, (pair p).val = x.val
    · simp only [parent, hx, ↓reduceDIte]
      have := hadjp (Classical.choose hx)
      rwa [Classical.choose_spec hx] at this
    · simp only [parent, hx, ↓reduceDIte]
      exact hnbradj x
  have hparent_pair : ∀ p, (parent ⟨(pair p).val, hpairL p⟩).val = p.1.val.val := by
    intro p
    have hx : ∃ q, (pair q).val = (pair p).val := ⟨p, rfl⟩
    simp only [parent, hx, ↓reduceDIte]
    have := Classical.choose_spec hx
    rw [pair.injective (Subtype.ext this)]
  have hBne : B.Nonempty := by
    obtain ⟨v, hv⟩ := T.top_nonempty
    have hpos : 0 < (T.level T.height).ncard := by
      obtain ⟨w, hw, rfl⟩ := hv
      exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨w, hw⟩
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  have hL : L.Nonempty := by
    obtain ⟨b, hb⟩ := hBne
    exact ⟨_, hpairL (⟨b, hb⟩, true)⟩
  let U := T.attachLeaves L parent hadj hdisj
  have hext := T.extendsOneLevel_attachLeaves L parent hadj hdisj hL
  refine ⟨U, rfl, hext.2.2.1, ?_, ?_⟩
  · refine T.threeQuarter_attachLeaves_of_branching L parent hadj hdisj hT hL B hB hcount ?_
    intro v hv
    refine ⟨⟨_, hpairL (⟨v, hv⟩, true)⟩, ⟨_, hpairL (⟨v, hv⟩, false)⟩, ?_,
      hparent_pair _, hparent_pair _⟩
    intro h
    have h' : (pair (⟨v, hv⟩, true)).val = (pair (⟨v, hv⟩, false)).val :=
      congrArg (fun z : L => z.val) h
    have := pair.injective (Subtype.ext h')
    simp at this
  · intro i hi
    rw [hext.2.2.1] at hi
    change Subtype.val '' U.level i = {v | G.Reachable r v ∧ G.dist r v = i}
    rcases (Nat.lt_succ_iff.mp (Nat.lt_succ_of_le hi)).lt_or_eq with hlt | heq
    · have hle : i ≤ T.height := by omega
      rw [T.level_attachLeaves_eq_image L parent hadj hdisj hle, Set.image_image]
      exact hS i hle
    · subst heq
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases w.property with hold | hnew
        · have h1 := T.depth_attachLeaves_old L parent hadj hdisj ⟨w.val, hold⟩
          have h2 := T.depth_le_height ⟨w.val, hold⟩
          change U.depth w = T.height + 1 at hw
          change U.depth w = T.depth ⟨w.val, hold⟩ at h1
          omega
        · exact hnew
      · intro hv
        exact ⟨⟨v, Or.inr hv⟩, T.depth_attachLeaves_new L parent hadj hdisj ⟨v, hv⟩, rfl⟩

/-- GKS §2: a graph with a vertex `r` having two distinct neighbors has a saturated maximal
three-quarter tree rooted at `r`: grow the breadth-first tree level by level while some
one-level extension is a three-quarter tree (adding all vertices at the next distance only adds
branching), and take one of greatest height. -/
lemma GksRootedTree.exists_saturated_maximal {V : Type*} [Finite V] {G : SimpleGraph V}
    {r x y : V} (hx : G.Adj r x) (hy : G.Adj r y) (hxy : x ≠ y) :
    ∃ T : GksRootedTree G, T.root.val = r ∧ T.IsMaximalThreeQuarterTree ∧ T.IsSaturated := by
  classical
  -- the one-vertex tree at `r`
  let S : G.Subgraph :=
    { verts := {r}
      Adj := fun _ _ => False
      adj_sub := False.elim
      edge_vert := False.elim
      symm := ⟨by intro _ _ h; exact h⟩ }
  let root : S.verts := ⟨r, Set.mem_singleton r⟩
  have hnonempty : Nonempty S.verts := ⟨root⟩
  have hsub : Subsingleton S.verts := ⟨fun a b =>
    Subtype.ext ((Set.mem_singleton_iff.mp a.property).trans
      (Set.mem_singleton_iff.mp b.property).symm)⟩
  let T : GksRootedTree G := ⟨S, @SimpleGraph.IsTree.of_subsingleton _ hnonempty hsub _, root⟩
  have hzero : T.height = 0 := by
    have hr : Set.range T.depth = {0} := by
      ext n
      constructor
      · rintro ⟨v, rfl⟩
        rw [hsub.allEq v T.root]
        exact Set.mem_singleton_iff.mpr SimpleGraph.dist_self
      · intro hn
        rw [Set.mem_singleton_iff.mp hn]
        exact ⟨T.root, SimpleGraph.dist_self⟩
    rw [GksRootedTree.height, hr]
    exact Nat.eq_zero_of_le_zero (csSup_le ⟨0, Set.mem_singleton 0⟩ fun _ hn =>
      (Set.mem_singleton_iff.mp hn).le)
  have hsat : T.IsSaturated := by
    intro i hi
    rw [hzero] at hi
    obtain rfl : i = 0 := by omega
    rw [T.level_zero, Set.image_singleton]
    ext v
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact ⟨Reachable.refl _, SimpleGraph.dist_self⟩
    · rintro ⟨hv, hd⟩
      exact ((hv.dist_eq_zero_iff).mp hd).symm
  let B := T.level T.height
  let leaves (b : Bool) : {v : V // v ∉ T.graph.verts} :=
    if b then ⟨y, fun h => hy.ne (Set.mem_singleton_iff.mp h).symm⟩
    else ⟨x, fun h => hx.ne (Set.mem_singleton_iff.mp h).symm⟩
  let pair : (B × Bool) ↪ {v : V // v ∉ T.graph.verts} := by
    refine ⟨fun p => leaves p.2, ?_⟩
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have hc : a = c := Subtype.ext (hsub.allEq _ _)
    subst c
    cases b <;> cases d <;> simp_all [leaves, Subtype.ext_iff]
  have hadj (p : B × Bool) : G.Adj p.1.val.val (pair p).val := by
    have hr : p.1.val.val = r := Set.mem_singleton_iff.mp p.1.val.property
    rw [hr]
    rcases p with ⟨v, b⟩
    cases b
    · exact hx
    · exact hy
  obtain ⟨U₀, hU₀r, -, hU₀, hU₀s⟩ := T.exists_saturated_pair_extension (fun i hi => by omega)
    hsat B subset_rfl (by change 3 * B.ncard ≤ 4 * B.ncard; omega) pair hadj
  -- a saturated three-quarter tree of greatest height at `r`
  let heights : Set ℕ := {h | ∃ U : GksRootedTree G, U.root.val = r ∧
    U.IsThreeQuarterTree ∧ U.IsSaturated ∧ U.height = h}
  have hne : heights.Nonempty := ⟨U₀.height, U₀, hU₀r, hU₀, hU₀s, rfl⟩
  have hbdd : BddAbove heights := by
    refine ⟨Nat.card V, ?_⟩
    rintro _ ⟨U, _, _, _, rfl⟩
    exact U.height_lt_natCard.le
  obtain ⟨U, hroot, hthree, hUs, hheight⟩ := Nat.sSup_mem hne hbdd
  refine ⟨U, hroot, ⟨hthree, ?_⟩, hUs⟩
  intro W hExt hW
  obtain ⟨B', pair', hB', hcount', hadj'⟩ := U.exists_pairs_of_threeQuarter_extension hExt hW
  obtain ⟨U', hU'r, hU'h, hU', hU's⟩ :=
    U.exists_saturated_pair_extension hthree.2 hUs B' hB' hcount' pair' hadj'
  have hle : U'.height ≤ sSup heights := le_csSup hbdd ⟨U', hU'r.trans hroot, hU', hU's, rfl⟩
  omega

/-- Trimming an alternating sequence (memo `Lemmas.exists_trim_even`). -/
lemma exists_trim_even {α : Type*} (t : ℕ → α) (L : ℕ) (Q : α → Prop)
    (h : (∀ i < L, (Q (t i) ↔ ¬ Q (t (i + 1)))) ∨ (∀ i ≤ L, Q (t i))) :
    ∃ a n : ℕ, L ≤ 2 * n ∧ a + (2 * n - 2) ≤ L ∧ ∀ j < n, Q (t (a + 2 * j)) :=
  Lemmas.exists_trim_even t L Q h

/-- GKS §4, the path of Theorem 2: let `H` be a nonempty subgraph with `ε δ(G) ≤ δ(H)` (so a
longest path of `H` has at least `p(G, ε)` vertices) such that `Q` (tree vertices of depth `ℓ`)
alternates along the edges of `H`, or holds on all of `H`, and `H` meets no tree vertex below `ℓ`.
Trimming a longest path of `H` gives a path `s 0, …, s (2 n - 2)` with `p(G, ε) ≤ 2 n + 1`
whose even positions satisfy `Q`. -/
lemma GksRootedTree.exists_alternating_path_of_subgraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} (T : GksRootedTree G) {ℓ : ℕ} (Q : V → Prop)
    (hQ : ∀ v, Q v → ∃ y : T.graph.verts, y.val = v ∧ T.depth y = ℓ)
    (H : G.Subgraph) (hHne : H.verts.Nonempty) {ε : ℝ}
    (hdeg : ε * (G.minDegree : ℝ) ≤ (H.coe.minDegree : ℝ))
    (hlowH : ∀ v ∈ H.verts, ∀ y : T.graph.verts, y.val = v → ℓ ≤ T.depth y)
    (halt : (∀ v w, H.Adj v w → (Q v ↔ ¬ Q w)) ∨ (∀ v ∈ H.verts, Q v)) :
    ∃ n : ℕ, gksPathOrder G ε ≤ 2 * n + 1 ∧ ∃ s : ℕ → V,
      (∀ i < 2 * n - 2, G.Adj (s i) (s (i + 1))) ∧
      (∀ i ≤ 2 * n - 2, ∀ j ≤ 2 * n - 2, s i = s j → i = j) ∧
      (∀ j < n, ∃ y : T.graph.verts, y.val = s (2 * j) ∧ T.depth y = ℓ) ∧
      (∀ i ≤ 2 * n - 2, ∀ y : T.graph.verts, y.val = s i → ℓ ≤ T.depth y) := by
  have : Nonempty H.verts := hHne.to_subtype
  obtain ⟨u, w, P, hP, hlen⟩ := longestPathOrder_attained H.coe
  have hp := gksPathOrder_le H hHne hdeg
  let t : ℕ → V := fun i => (P.getVert i).val
  have htadj : ∀ i < P.length, H.Adj (t i) (t (i + 1)) := fun i hi => P.adj_getVert_succ hi
  have htinj : ∀ i ≤ P.length, ∀ j ≤ P.length, t i = t j → i = j := fun i hi j hj h =>
    hP.getVert_injOn hi hj (Subtype.ext h)
  have htH : ∀ i, t i ∈ H.verts := fun i => (P.getVert i).property
  obtain ⟨a, n, hLn, han, hQn⟩ := exists_trim_even t P.length Q (by
    rcases halt with h | h
    · exact Or.inl fun i hi => h _ _ (htadj i hi)
    · exact Or.inr fun i _ => h _ (htH i))
  refine ⟨n, by omega, fun i => t (a + i), fun i hi => ?_, fun i hi j hj h => ?_,
    fun j hj => hQ _ (hQn j hj), fun i hi y hy => hlowH _ (htH _) y hy⟩
  · exact H.adj_sub (htadj (a + i) (by omega))
  · have := htinj (a + i) (by omega) (a + j) (by omega) h
    omega

/-- GKS §4, Lemma 1 on one crown class (the step `F₁ ⊂ F` of Theorem 2): if every vertex of
`A ⊆ V(F)` has at least `k ≥ 1` neighbors of `F` in `B` and `|V(F)| ≤ 216 |A|`, then the edges of
`F` between `A` and `B` contain a nonempty subgraph `H` with `δ(H) ≥ k / 864` all of whose edges
go between `A` and `B` (so all its vertices lie in `A ∪ B`). -/
lemma exists_dense_core_between {V : Type*} [Fintype V] {G : SimpleGraph V} (F : G.Subgraph)
    (A B : Set V) (hA : A ⊆ F.verts) (hAne : A.Nonempty) (k : ℕ) (hk : 0 < k)
    (hF : F.verts.ncard ≤ 216 * A.ncard)
    (hdeg : ∀ x ∈ A, k ≤ (F.neighborSet x ∩ B).ncard) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧ (k : ℝ) / 864 ≤ (H.coe.minDegree : ℝ) ∧
      (∀ v w, H.Adj v w → (v ∈ A ∧ w ∈ B) ∨ (w ∈ A ∧ v ∈ B)) ∧
      ∀ v ∈ H.verts, v ∈ A ∨ v ∈ B := by
  classical
  let F' : G.Subgraph :=
    { verts := F.verts
      Adj := fun v w => F.Adj v w ∧ ((v ∈ A ∧ w ∈ B) ∨ (w ∈ A ∧ v ∈ B))
      adj_sub := fun h => F.adj_sub h.1
      edge_vert := fun h => F.edge_vert h.1
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩ }
  have hbudget : 4 * ((k : ℝ) / 864) * (F'.verts.ncard : ℝ) ≤ k * A.ncard := by
    have h1 : (F.verts.ncard : ℝ) ≤ 216 * A.ncard := by exact_mod_cast hF
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    change 4 * ((k : ℝ) / 864) * (F.verts.ncard : ℝ) ≤ k * A.ncard
    nlinarith [mul_le_mul_of_nonneg_left h1 hk0]
  obtain ⟨H, hHF, hHne, hHdeg, -, -⟩ :=
    Lemmas.exists_marked_degree_core_with_edge_cover F' A hA hAne k hk ((k : ℝ) / 864)
      hbudget (fun x hx => (hdeg x hx).trans (Set.ncard_le_ncard (fun w hw =>
        ⟨hw.1, Or.inl ⟨hx, hw.2⟩⟩) (Set.toFinite _)))
  have hedge : ∀ v w, H.Adj v w → (v ∈ A ∧ w ∈ B) ∨ (w ∈ A ∧ v ∈ B) :=
    fun v w h => (hHF.2 h).2
  refine ⟨H, hHne, hHdeg, hedge, fun v hv => ?_⟩
  have hpos : 0 < H.coe.minDegree := by
    have : (0 : ℝ) < (k : ℝ) / 864 := by positivity
    exact_mod_cast this.trans_le hHdeg
  obtain ⟨w, hw⟩ := (H.coe.degree_pos_iff_exists_adj ⟨v, hv⟩).mp
    (by convert hpos.trans_le (H.coe.minDegree_le_degree ⟨v, hv⟩))
  rcases hedge v w.val hw with h | h
  · exact Or.inl h.1
  · exact Or.inr h.2

/-- GKS §4, proof of Theorem 2 up to the cycles: for a saturated maximal three-quarter tree `T`
of a graph with `δ(G) ≥ 218` and `ε δ(G) ≤ k / 864` (`k = ⌊(δ(G) - 2) / 216⌋`), the crown `F`,
the class `A_i` (neighbors outside the tree, on the top, or on the level below) with Lemma 1,
and a longest path of the resulting subgraph `F₁` (at least `p(G, ε)` vertices), trimmed at the
ends, give a path `s 0, …, s (2 n - 2)` with `p(G, ε) ≤ 2 n + 1` whose even positions are tree
vertices of one depth `ℓ ≤ h(T)` (the top of `T'`) and which meets no tree vertex below `ℓ`. -/
lemma GksRootedTree.exists_alternating_path {V : Type*} [Fintype V] {G : SimpleGraph V}
    (T : GksRootedTree G) (hT : T.IsMaximalThreeQuarterTree) (hS : T.IsSaturated)
    (hδ : 218 ≤ G.minDegree) {ε : ℝ}
    (hε : ε * G.minDegree ≤ (((G.minDegree - 2) / 72 / 3 : ℕ) : ℝ) / 864) :
    ∃ ℓ ≤ T.height, ∃ n : ℕ, gksPathOrder G ε ≤ 2 * n + 1 ∧ ∃ s : ℕ → V,
      (∀ i < 2 * n - 2, G.Adj (s i) (s (i + 1))) ∧
      (∀ i ≤ 2 * n - 2, ∀ j ≤ 2 * n - 2, s i = s j → i = j) ∧
      (∀ j < n, ∃ y : T.graph.verts, y.val = s (2 * j) ∧ T.depth y = ℓ) ∧
      (∀ i ≤ 2 * n - 2, ∀ y : T.graph.verts, y.val = s i → ℓ ≤ T.depth y) := by
  classical
  have hh : 0 < T.height := hT.1.1
  obtain ⟨F, hFne, -, hFdeg, -, hFX⟩ :=
    T.exists_crown_nat hT (G.minDegree - 2) (by omega) (by omega)
  set k := (G.minDegree - 2) / 72 / 3 with hkdef
  have hk : 0 < k := by omega
  set X := F.verts ∩ T.top with hX
  let B₁ : Set V := {v | v ∉ T.graph.verts}
  let B₃ : Set V := Subtype.val '' T.level (T.height - 1)
  have hdepth : ∀ {i : ℕ} {y : T.graph.verts}, y.val ∈ Subtype.val '' T.level i →
      T.depth y = i := by
    rintro i y ⟨z, hz, he⟩
    rw [← Subtype.ext he]
    exact hz
  have htopv : ∀ v ∈ T.top, v ∈ T.graph.verts := by
    rintro v ⟨z, -, rfl⟩
    exact z.property
  have hQtop : ∀ v ∈ T.top, ∃ y : T.graph.verts, y.val = v ∧ T.depth y = T.height := by
    rintro v ⟨y, hy, rfl⟩
    exact ⟨y, rfl, hy⟩
  have htopd : ∀ v ∈ T.top, ∀ y : T.graph.verts, y.val = v → T.depth y = T.height := by
    rintro v hv y rfl
    exact hdepth hv
  -- GKS: by saturation, a top vertex has neighbors only outside the tree, on the top, or on the
  -- level below
  have hnbr : ∀ x ∈ T.top, ∀ w, G.Adj x w → w ∈ B₁ ∨ w ∈ T.top ∨ w ∈ B₃ := by
    intro x hx w hxw
    by_cases hw : w ∈ T.graph.verts
    · right
      obtain ⟨y, hy, rfl⟩ := hx
      have hy' : T.depth y = T.height := hy
      have h1 := (T.dist_eq_depth_of_saturated hS y).2
      have h2 : G.dist T.root.val w = T.depth ⟨w, hw⟩ :=
        (T.dist_eq_depth_of_saturated hS ⟨w, hw⟩).2
      have h3 := T.depth_le_height ⟨w, hw⟩
      rcases hxw.diff_dist_adj (u := T.root.val) with h | h | h
      · exact Or.inl ⟨⟨w, hw⟩, show T.depth _ = _ by omega, rfl⟩
      · omega
      · exact Or.inr ⟨⟨w, hw⟩, show T.depth _ = _ by omega, rfl⟩
    · exact Or.inl hw
  -- the classes `A_i`
  let A : Set V → Set V := fun B => {x ∈ X | k ≤ (F.neighborSet x ∩ B).ncard}
  have hcover : X ⊆ A B₁ ∪ A T.top ∪ A B₃ := by
    intro x hx
    have hd := hFdeg x hx.1
    have hsub : F.neighborSet x ⊆ (F.neighborSet x ∩ B₁) ∪ (F.neighborSet x ∩ T.top) ∪
        (F.neighborSet x ∩ B₃) := by
      intro w hw
      rcases hnbr x hx.2 w (F.adj_sub hw) with h | h | h
      · exact Or.inl (Or.inl ⟨hw, h⟩)
      · exact Or.inl (Or.inr ⟨hw, h⟩)
      · exact Or.inr ⟨hw, h⟩
    have hc := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    have h1 : ¬ k ≤ (F.neighborSet x ∩ B₁).ncard := fun h => hn.1.1 ⟨hx, h⟩
    have h2 : ¬ k ≤ (F.neighborSet x ∩ T.top).ncard := fun h => hn.1.2 ⟨hx, h⟩
    have h3 : ¬ k ≤ (F.neighborSet x ∩ B₃).ncard := fun h => hn.2 ⟨hx, h⟩
    omega
  have hXcard : X.ncard ≤ (A B₁).ncard + (A T.top).ncard + (A B₃).ncard :=
    (Set.ncard_le_ncard hcover (Set.toFinite _)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
  have hXpos : 0 < X.ncard := by
    have := (Set.ncard_pos (Set.toFinite _)).mpr hFne
    omega
  have hAtop : ∀ B, A B ⊆ T.top := fun B x hx => hx.1.2
  -- Lemma 1 on the chosen class
  have hcase : ∀ B, X.ncard ≤ 3 * (A B).ncard → ∃ H : G.Subgraph, H.verts.Nonempty ∧
      ε * (G.minDegree : ℝ) ≤ (H.coe.minDegree : ℝ) ∧
      (∀ v w, H.Adj v w → (v ∈ A B ∧ w ∈ B) ∨ (w ∈ A B ∧ v ∈ B)) ∧
      ∀ v ∈ H.verts, v ∈ A B ∨ v ∈ B := by
    intro B hB
    have hAne : (A B).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨H, hHne, hHdeg, hHe, hHv⟩ := exists_dense_core_between F (A B) B
      (fun x hx => hx.1.1) hAne k hk (by omega) (fun x hx => hx.2)
    exact ⟨H, hHne, hε.trans hHdeg, hHe, hHv⟩
  rcases (by omega : X.ncard ≤ 3 * (A B₁).ncard ∨ X.ncard ≤ 3 * (A T.top).ncard ∨
      X.ncard ≤ 3 * (A B₃).ncard) with h1 | h2 | h3
  · -- `i = 1`: edges to vertices outside the tree; `T' = T`
    obtain ⟨H, hHne, hdeg, hHe, hHv⟩ := hcase B₁ h1
    have hnA : ∀ u, u ∈ B₁ → u ∉ A B₁ := fun u hu hA => hu (htopv u (hAtop _ hA))
    refine ⟨T.height, le_rfl, T.exists_alternating_path_of_subgraph (· ∈ A B₁)
      (fun v hv => hQtop v (hAtop _ hv)) H hHne hdeg ?_ (Or.inl ?_)⟩
    · intro v hv y hy
      rcases hHv v hv with h | h
      · exact (htopd v (hAtop _ h) y hy).ge
      · exact absurd (hy ▸ y.property) h
    · intro v w hvw
      rcases hHe v w hvw with ⟨hv, hw⟩ | ⟨hw, hv⟩
      · exact ⟨fun _ => hnA w hw, fun _ => hv⟩
      · exact ⟨fun h => absurd h (hnA v hv), fun h => absurd hw h⟩
  · -- `i = 2`: edges inside the top; `T' = T`
    obtain ⟨H, hHne, hdeg, -, hHv⟩ := hcase T.top h2
    have hHtop : ∀ v ∈ H.verts, v ∈ T.top := fun v hv =>
      (hHv v hv).elim (fun h => hAtop _ h) id
    refine ⟨T.height, le_rfl, T.exists_alternating_path_of_subgraph (· ∈ T.top)
      hQtop H hHne hdeg ?_ (Or.inr hHtop)⟩
    intro v hv y hy
    exact (htopd v (hHtop v hv) y hy).ge
  · -- `i = 3`: edges to the level below the top; `T' = T - top(T)`
    obtain ⟨H, hHne, hdeg, hHe, hHv⟩ := hcase B₃ h3
    have hnA : ∀ u, u ∈ A B₃ → u ∉ B₃ := by
      intro u hA hu
      obtain ⟨y, hy, rfl⟩ := hu
      have e1 := htopd _ (hAtop _ hA) y rfl
      have e2 : T.depth y = T.height - 1 := hy
      omega
    refine ⟨T.height - 1, by omega, T.exists_alternating_path_of_subgraph (· ∈ B₃)
      (fun v hv => ?_) H hHne hdeg ?_ (Or.inl ?_)⟩
    · obtain ⟨y, hy, rfl⟩ := hv
      exact ⟨y, rfl, hy⟩
    · intro v hv y hy
      rcases hHv v hv with h | h
      · have := htopd v (hAtop _ h) y hy
        omega
      · subst hy
        exact (hdepth h).ge
    · intro v w hvw
      rcases hHe v w hvw with ⟨hv, hw⟩ | ⟨hw, hv⟩
      · exact ⟨fun h => absurd h (hnA v hv), fun h => absurd hw h⟩
      · exact ⟨fun _ => hnA w hw, fun _ => hv⟩

/-- GKS Theorem 2 (§4), in the form Corollary 3 uses: for a suitable `ε₂ ∈ (0, 1)` and `c₂`,
every nonempty finite graph with `δ(G) ≥ c₂` has an `h` with `(3/2)^h ≤ |V|` (the height `h'`
of the subtree `U'` of a saturated maximal three-quarter tree, `h' ≤ h(T)`) such that the cycle
lengths contain almost all even numbers of `[2 h + 2, (p(G, ε₂) - 1) / 3]`. Proof in the paper:
crown of a saturated maximal tree, Lemma 1 on one of the three classes `A_i`, a long path in
`F₁` alternating through `top(T')`, the subtree `U'` spanned by its odd vertices `Y`, a split
`Y = Y₁ ∪ Y₂` at the root of `U'`, cycles `H(p, q)` of length `2 h' + |p - q|`, and Lemma 3
on the colouring of the odd positions. -/
lemma gks_theorem2 :
    ∃ ε₂ > (0 : ℝ), ε₂ < 1 ∧ ∃ c₂ : ℝ, ∀ (V : Type) [Fintype V] [Nonempty V]
      (G : SimpleGraph V), c₂ ≤ (G.minDegree : ℝ) →
        ∃ h : ℕ, (3 / 2 : ℝ) ^ h ≤ Fintype.card V ∧
          AlmostAllEven G.cycleLengths (2 * h + 2) ((gksPathOrder G ε₂ - 1) / 3) := by
  refine ⟨1 / 373248, by norm_num, by norm_num, 1500000, ?_⟩
  intro V _ _ G hδ
  have hδn : 1500000 ≤ G.minDegree := by exact_mod_cast hδ
  -- a root with two distinct neighbors
  obtain ⟨r⟩ := ‹Nonempty V›
  have hr : 1 < (G.neighborFinset r).card := by
    rw [card_neighborFinset_eq_degree]; have := G.minDegree_le_degree r; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hr
  rw [mem_neighborFinset] at hx hy
  obtain ⟨T, -, hT, hS⟩ := GksRootedTree.exists_saturated_maximal hx hy hxy
  have hk : G.minDegree ≤ 432 * ((G.minDegree - 2) / 72 / 3) := by omega
  have hε : (1 / 373248 : ℝ) * G.minDegree ≤
      (((G.minDegree - 2) / 72 / 3 : ℕ) : ℝ) / 864 := by
    have : (G.minDegree : ℝ) ≤ 432 * (((G.minDegree - 2) / 72 / 3 : ℕ) : ℝ) := by exact_mod_cast hk
    linarith
  obtain ⟨ℓ, hℓ, n, hpn, s, hadj, hinj, heven, hlow⟩ :=
    T.exists_alternating_path hT hS (by omega) hε
  have hlt := lt_gksPathOrder_self G (ε := 1 / 373248) (by norm_num)
  have hp4 : 4 < gksPathOrder G (1 / 373248) := by
    have : (4 : ℝ) < gksPathOrder G (1 / 373248) := by
      have : (1500000 : ℝ) ≤ G.minDegree := by exact_mod_cast hδn
      linarith
    exact_mod_cast this
  obtain ⟨h', hh1, hhℓ, hall⟩ :=
    T.almostAllEven_of_alternating_path (by omega) s hadj hinj heven hlow
  refine ⟨h', ?_, hall.mono_right (by omega)⟩
  calc (3 / 2 : ℝ) ^ h' ≤ (3 / 2) ^ T.height :=
        pow_le_pow_right₀ (by norm_num) (hhℓ.trans hℓ)
    _ ≤ Fintype.card V := T.three_halves_pow_height_le hT.1

/-- The arithmetic of GKS Corollary 3: if `(3/2)^h ≤ |V|`, `9 log² |V| ≤ p`, `p ≥ 1600²`,
`ε δ ≤ p` and `δ ≥ 12⁴ / ε²`, then the interval `[2 h + 2, (p - 1) / 3]` is long
(`256 (2 h + 2) ≤ (p - 1) / 3`) and `(1/8) log` of its end ratio is at least `(1/32) log δ`. -/
lemma corollary3_arith {n h p : ℕ} {δ ε : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hh : (3 / 2 : ℝ) ^ h ≤ n) (hn : 1 ≤ n) (hp : 9 * Real.log n ^ 2 ≤ p)
    (hp0 : (2560000 : ℝ) ≤ p) (hεp : ε * δ ≤ p) (hδε : 12 ^ 4 / ε ^ 2 ≤ δ) :
    256 * (2 * h + 2) ≤ (p - 1) / 3 ∧
      (1 / 32 : ℝ) * Real.log δ ≤
        (1 / 8 : ℝ) * Real.log ((((p - 1) / 3 : ℕ) : ℝ) / ((2 * h + 2 : ℕ) : ℝ)) := by
  set P : ℝ := (p : ℝ) with hP
  set x : ℝ := Real.sqrt P with hx
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hxx : x * x = P := Real.mul_self_sqrt hP0
  have hx0 : (1600 : ℝ) ≤ x := by
    rw [hx, Real.le_sqrt (by norm_num) hP0]
    linarith
  -- `h ≤ 3 log n ≤ x`
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    norm_num at this ⊢
    linarith
  have hhlog : (h : ℝ) * Real.log (3 / 2) ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hh
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hh3 : (h : ℝ) ≤ 3 * Real.log n := by nlinarith
  have h3x : 3 * Real.log n ≤ x := by
    rw [hx, Real.le_sqrt (by positivity) hP0]
    nlinarith
  have hhx : (h : ℝ) ≤ x := hh3.trans h3x
  -- `3 B ≥ p - 3`
  have hp1 : 1 ≤ p := by
    have : (1 : ℝ) ≤ p := by linarith
    exact_mod_cast this
  have hB3 : P - 3 ≤ 3 * (((p - 1) / 3 : ℕ) : ℝ) := by
    have : p - 1 - 2 ≤ 3 * ((p - 1) / 3) := by omega
    have h' : ((p - 1 - 2 : ℕ) : ℝ) ≤ 3 * (((p - 1) / 3 : ℕ) : ℝ) := by exact_mod_cast this
    have h'' : ((p - 1 - 2 : ℕ) : ℝ) ≥ P - 3 := by
      rw [hP]
      rcases le_or_gt 3 p with h3 | h3
      · rw [Nat.cast_sub (by omega), Nat.cast_sub hp1]; push_cast; linarith
      · have : (p : ℝ) < 3 := by exact_mod_cast h3
        have : (0 : ℝ) ≤ ((p - 1 - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
    linarith
  have hA : (((2 * h + 2 : ℕ)) : ℝ) = 2 * h + 2 := by push_cast; ring
  set B : ℝ := (((p - 1) / 3 : ℕ) : ℝ) with hB
  constructor
  · have : (256 : ℝ) * (2 * h + 2) ≤ B := by nlinarith
    have : ((256 * (2 * h + 2) : ℕ) : ℝ) ≤ B := by push_cast; linarith
    rw [hB] at this
    exact_mod_cast this
  · rw [hA]
    have hA0 : (0 : ℝ) < 2 * h + 2 := by positivity
    have hx1 : (0 : ℝ) < x := by linarith
    have hratio : x / 12 ≤ B / (2 * h + 2) := by
      rw [div_le_div_iff₀ (by norm_num) hA0]
      nlinarith
    have hlogratio : Real.log x - Real.log 12 ≤ Real.log (B / (2 * h + 2)) := by
      rw [← Real.log_div hx1.ne' (by norm_num)]
      exact Real.log_le_log (by positivity) hratio
    have hlogx : Real.log P = 2 * Real.log x := by
      rw [← hxx, Real.log_mul hx1.ne' hx1.ne']; ring
    have hlogP : Real.log ε + Real.log δ ≤ Real.log P := by
      rw [← Real.log_mul hε.ne' hδ.ne']
      exact Real.log_le_log (by positivity) hεp
    have hlogδ : 4 * Real.log 12 - 2 * Real.log ε ≤ Real.log δ := by
      have := Real.log_le_log (by positivity) hδε
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
      push_cast at this
      linarith
    nlinarith

/-- GKS Corollary 3 (§4): for suitable `ε₂ ∈ (0, 1)`, `c₄` and `a₂ > 0`, every finite graph with
`δ(G) ≥ c₄` and `p(G, ε₂) ≥ 9 log² |V(G)|` (natural logarithm) has reciprocal cycle-length sum
at least `a₂ log δ(G)`. From Theorem 2 and Proposition 1. -/
lemma gks_corollary3 :
    ∃ ε₂ > (0 : ℝ), ε₂ < 1 ∧ ∃ c₄ : ℝ, ∃ a₂ > (0 : ℝ), ∀ (V : Type) [Fintype V]
      (G : SimpleGraph V), c₄ ≤ (G.minDegree : ℝ) →
        9 * Real.log (Fintype.card V) ^ 2 ≤ (gksPathOrder G ε₂ : ℝ) →
          a₂ * Real.log (G.minDegree : ℝ) ≤ ∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a := by
  obtain ⟨ε₂, hε, hε1, c₂, hthm⟩ := gks_theorem2
  refine ⟨ε₂, hε, hε1, max c₂ (2560000 / ε₂ + 12 ^ 4 / ε₂ ^ 2 + 1), 1 / 32, by norm_num, ?_⟩
  intro V _ G hδ hp
  have hδ1 : (2560000 / ε₂ + 12 ^ 4 / ε₂ ^ 2 + 1 : ℝ) ≤ G.minDegree := le_of_max_le_right hδ
  have hpos1 : (0 : ℝ) ≤ 2560000 / ε₂ := by positivity
  have hpos2 : (0 : ℝ) ≤ 12 ^ 4 / ε₂ ^ 2 := by positivity
  have hδ0 : (0 : ℝ) < G.minDegree := by linarith
  have hne : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    rw [G.minDegree_of_subsingleton] at hδ0
    simp at hδ0
  obtain ⟨h, hh, hall⟩ := hthm V G (le_of_max_le_left hδ)
  have hlt := lt_gksPathOrder_self G hε1.le
  have hp0 : (2560000 : ℝ) ≤ gksPathOrder G ε₂ := by
    have h1 : 2560000 / ε₂ ≤ G.minDegree := by linarith
    have : 2560000 ≤ G.minDegree * ε₂ := (div_le_iff₀ hε).mp h1
    linarith
  obtain ⟨hlong, hlog⟩ := corollary3_arith hε hδ0 hh Fintype.card_pos hp hp0 hlt.le
    (by linarith)
  exact hlog.trans (reciprocal_ge_log_of_almostAllEven (Lemmas.cycleLengths_finite G)
    (by omega) hlong hall)

/-- The image of a finite graph under an injective homomorphism is a subgraph of the target with
as many vertices and at least the same minimum degree (memo
`Lemmas.exists_subgraph_of_injective_hom`). -/
lemma exists_subgraph_of_injective_hom {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (f : G' →g G) (hf : Function.Injective f) :
    ∃ H : G.Subgraph, H.verts.ncard = Fintype.card W ∧ G'.minDegree ≤ H.coe.minDegree :=
  Lemmas.exists_subgraph_of_injective_hom f hf

/-- An injective homomorphism of finite graphs can only lower the reciprocal sum of the cycle
lengths (memo `Lemmas.reciprocal_cycleLengths_le_of_injective_hom`). -/
lemma reciprocal_cycleLengths_le_of_injective_hom {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (f : G' →g G) (hf : Function.Injective f) :
    (∑ᶠ a ∈ G'.cycleLengths, (1 : ℝ) / a) ≤ ∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a :=
  Lemmas.reciprocal_cycleLengths_le_of_injective_hom f hf

/-- For `ε ≤ 1` the whole graph is eligible in `gksPathOrder`: `ε δ(G) ≤ δ(⊤.coe)`. -/
lemma top_eligible_of_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) {ε : ℝ} (hε : ε ≤ 1) :
    ε * (G.minDegree : ℝ) ≤ ((⊤ : G.Subgraph).coe.minDegree : ℝ) := by
  calc ε * (G.minDegree : ℝ) ≤ 1 * G.minDegree :=
        mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)
    _ = G.minDegree := one_mul _
    _ ≤ _ := by exact_mod_cast minDegree_le_top_coe_minDegree G

/-- One step of GKS Theorem 3 (§5): the subgraph attaining `p(G, ε)`, cut down by Corollary 4,
is a nonempty graph `G'` with an injective homomorphism into `G`, minimum degree at least
`ε δ(G) / 8`, and at most `2 p(G, ε)` vertices. -/
lemma exists_small_dense_graph {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 1 ≤ G.minDegree) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G' : SimpleGraph W) (f : G' →g G),
      Function.Injective f ∧ ε * (G.minDegree : ℝ) / 8 ≤ (G'.minDegree : ℝ) ∧
        Fintype.card W ≤ 2 * gksPathOrder G ε := by
  obtain ⟨K, hK, hKdeg, hKp⟩ := gksPathOrder_attained ⊤ ⟨Classical.arbitrary V, trivial⟩
    (top_eligible_of_le_one G hε1)
  have : Nonempty K.verts := hK.to_subtype
  have hK1 : 1 ≤ K.coe.minDegree := by
    have h1 : (1 : ℝ) ≤ G.minDegree := by exact_mod_cast hδ
    have : (0 : ℝ) < K.coe.minDegree := lt_of_lt_of_le (by positivity) hKdeg
    have : 0 < K.coe.minDegree := by exact_mod_cast this
    omega
  obtain ⟨H, hH, hHdeg, hHcard⟩ := gks_corollary4 K.coe hK1
  have : Nonempty H.verts := hH.to_subtype
  refine ⟨H.verts, inferInstance, inferInstance, H.coe, K.hom.comp H.hom, ?_, ?_, ?_⟩
  · exact K.hom_injective.comp H.hom_injective
  · calc ε * (G.minDegree : ℝ) / 8 ≤ (K.coe.minDegree : ℝ) / 8 := by linarith
      _ ≤ _ := hHdeg
  · rw [← hKp, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hHcard

/-- The case split of GKS Theorem 3 (§5) on one graph: either Corollary 3 applies
(`9 log² |V| ≤ p(G, ε₂)`) and gives `a₂ log δ(G)`, or the Corollary 4 step gives a graph `G'`
inside `G` with `δ(G') ≥ ε₂ δ(G) / 8` and fewer than `18 log² |V|` vertices. -/
lemma theorem3_step {ε₂ c₄ a₂ : ℝ} (hε₂ : 0 < ε₂) (hε₂1 : ε₂ ≤ 1)
    (hcor : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), c₄ ≤ (G.minDegree : ℝ) →
        9 * Real.log (Fintype.card V) ^ 2 ≤ (gksPathOrder G ε₂ : ℝ) →
          a₂ * Real.log (G.minDegree : ℝ) ≤ ∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a)
    {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (hc₄ : c₄ ≤ (G.minDegree : ℝ))
    (hδ : 1 ≤ G.minDegree) :
    a₂ * Real.log (G.minDegree : ℝ) ≤ ∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a ∨
      ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G' : SimpleGraph W) (f : G' →g G),
        Function.Injective f ∧ ε₂ * (G.minDegree : ℝ) / 8 ≤ (G'.minDegree : ℝ) ∧
          (Fintype.card W : ℝ) < 18 * Real.log (Fintype.card V) ^ 2 := by
  by_cases hp : 9 * Real.log (Fintype.card V) ^ 2 ≤ (gksPathOrder G ε₂ : ℝ)
  · exact Or.inl (hcor V G hc₄ hp)
  · right
    obtain ⟨W, i1, i2, G', f, hf, hdeg, hcard⟩ := exists_small_dense_graph G hε₂ hε₂1 hδ
    refine ⟨W, i1, i2, G', f, hf, hdeg, ?_⟩
    have : (Fintype.card W : ℝ) ≤ 2 * gksPathOrder G ε₂ := by exact_mod_cast hcard
    linarith [not_le.mp hp]

/-- The margin of GKS Theorem 3: `2 ^ (16 (N + 1) + M) + 2 ≤ x` once `N ≤ 18 log² (18 log² (2 x))`
and `x` is large (an `exp(O((log log x)²))` bound is eventually below `x`). From `log y ≤ 4 y^{1/4}`
(`log w ≤ w` at `w = y^{1/4}`). -/
lemma theorem3_margin (M : ℕ) :
    ∃ c₀ : ℝ, ∀ x : ℝ, c₀ ≤ x → ∀ N : ℕ,
      (N : ℝ) ≤ 18 * Real.log (18 * Real.log (2 * x) ^ 2) ^ 2 →
        (2 : ℝ) ^ (16 * (N + 1) + M) + 2 ≤ x := by
  refine ⟨Real.exp (((180021 + M : ℕ) : ℝ) ^ 2), ?_⟩
  intro x hx N hN
  set K : ℝ := ((180021 + M : ℕ) : ℝ) with hK
  have hK1 : (180021 : ℝ) + M ≤ K := by rw [hK]; push_cast; exact le_rfl
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set y := Real.log (2 * x) with hy
  have hey : Real.exp y = 2 * x := Real.exp_log (by positivity)
  have hyK : K ^ 2 ≤ y := by
    have : Real.exp (K ^ 2) ≤ Real.exp y := by rw [hey]; linarith [Real.exp_pos (K ^ 2)]
    exact Real.exp_le_exp.mp this
  have hy0 : 0 ≤ y := le_trans (by positivity) hyK
  set s := Real.sqrt y with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = y := Real.mul_self_sqrt hy0
  have hsK : K ≤ s := (Real.le_sqrt (by linarith) hy0).mpr hyK
  set w := Real.sqrt s with hw
  have hww : w * w = s := Real.mul_self_sqrt hs0
  have hw1 : 1 ≤ w := (Real.le_sqrt (by norm_num) hs0).mpr (by linarith)
  have hlogy : Real.log y ≤ 4 * w := by
    have hw0 : 0 < w := by linarith
    have : y = w ^ 4 := by rw [← hss, ← hww]; ring
    rw [this, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hw0
    push_cast
    linarith
  have hy1 : 1 ≤ y := by nlinarith
  have h18 : Real.log 18 ≤ 17 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 18 by norm_num)
    linarith
  have hz : Real.log (18 * y ^ 2) ≤ 25 * w := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith
  have hz0 : 0 ≤ Real.log (18 * y ^ 2) := Real.log_nonneg (by nlinarith)
  have hz2 : Real.log (18 * y ^ 2) ^ 2 ≤ 625 * s := by
    rw [← hww]
    nlinarith
  have hNs : (N : ℝ) ≤ 11250 * s := by linarith
  set E : ℕ := 16 * (N + 1) + M with hE
  have hEy : (E : ℝ) + 5 ≤ y := by
    rw [hE, ← hss]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr (hK1.trans hsK)) hs0,
      mul_nonneg (sub_nonneg.mpr (show (1 : ℝ) ≤ s by linarith)) hM0]
  have h2E : (2 : ℝ) ^ E ≤ Real.exp E := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) E
  have hexp : 6 * Real.exp E ≤ 2 * x := by
    rw [← hey]
    have : Real.exp y = Real.exp E * Real.exp (y - E) := by rw [← Real.exp_add]; ring_nf
    have h6 : 6 ≤ Real.exp (y - E) := by linarith [Real.add_one_le_exp (y - E)]
    rw [this]
    nlinarith [Real.exp_pos (E : ℝ)]
  have h1E : 1 ≤ Real.exp E := Real.one_le_exp (Nat.cast_nonneg _)
  linarith

/-- GKS Theorem 3, in the form the §5 descent uses (with Theorem 1's `ε₁ = 1 / 82944`): for any
extra margin `M`, large minimum degree gives either the logarithmic reciprocal bound or a
subgraph `H` keeping a fixed fraction of the minimum degree whose order is logarithmically small
against the GKS path parameter, `2 ^ (16 (|V(H)| + 1) + M) + 2 ≤ p(G, ε₁)` (the paper's
`|V(H)| < log(p(G, ε₁) / 4) / 16`). The proof needs §4 (Theorem 2 via Lemma 3 and Proposition 1,
then Corollary 3) and Lemma 4 with Corollary 4. -/
lemma theorem3 (M : ℕ) :
    ∃ c₅ ≥ (1 : ℝ), ∃ a₃ > (0 : ℝ), ∃ ε₃ > (0 : ℝ), ε₃ < 1 ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), c₅ < (G.minDegree : ℝ) →
        a₃ * Real.log (G.minDegree : ℝ) ≤ ∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a ∨
          ∃ H : G.Subgraph, ε₃ * (G.minDegree : ℝ) ≤ (H.coe.minDegree : ℝ) ∧
            2 ^ (16 * (H.verts.ncard + 1) + M) + 2 ≤ gksPathOrder G (1 / 82944) := by
  obtain ⟨ε₂, hε₂, hε₂1, c₄, a₂, ha₂, hcor⟩ := gks_corollary3
  obtain ⟨c₀, hc₀⟩ := theorem3_margin M
  set ε : ℝ := min ε₂ (1 / 82944) with hεdef
  have hε : 0 < ε := lt_min hε₂ (by norm_num)
  have hεε₂ : ε ≤ ε₂ := min_le_left _ _
  have hε1 : ε ≤ 1 / 82944 := min_le_right _ _
  set η : ℝ := ε / 8 with hηdef
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := by linarith
  set ε₃ : ℝ := η ^ 3 with hε₃def
  have hε₃ : 0 < ε₃ := by positivity
  have hε₃η : ε₃ ≤ η := pow_le_of_le_one hη.le hη1 (by norm_num)
  have hε₃ηη : ε₃ ≤ η * η := by
    rw [hε₃def, pow_succ]
    exact mul_le_of_le_one_right (by positivity) hη1 |>.trans (by rw [sq])
  have hε₃1 : ε₃ < 1 := pow_lt_one₀ hη.le (by linarith) (by norm_num)
  have hA : 0 ≤ |c₄| / ε₃ := by positivity
  have hB : 0 ≤ 1 / ε₃ ^ 2 := by positivity
  have hC : 0 ≤ |c₀| / ε := by positivity
  refine ⟨1 + |c₄| / ε₃ + 1 / ε₃ ^ 2 + |c₀| / ε, by linarith, a₂ / 2, by positivity, ε₃, hε₃,
    hε₃1, ?_⟩
  intro V _ G hδ
  set δ : ℝ := (G.minDegree : ℝ) with hδdef
  have hδ0 : 0 ≤ δ := Nat.cast_nonneg _
  have hδc₄ : |c₄| ≤ δ * ε₃ := (div_le_iff₀ hε₃).mp (by linarith)
  have hδε₃ : 1 ≤ δ * ε₃ ^ 2 := (div_le_iff₀ (by positivity)).mp (by linarith)
  have hδc₀ : |c₀| ≤ δ * ε := (div_le_iff₀ hε).mp (by linarith)
  have hδ1 : 1 ≤ G.minDegree := by
    have : (1 : ℝ) ≤ δ := by linarith
    exact Nat.one_le_cast.mp this
  have hne : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    rw [G.minDegree_of_subsingleton] at hδ1
    omega
  -- every graph of the descent keeps `ε₃ δ` of the degree, enough for Corollary 3
  have hkey : ∀ x : ℝ, ε₃ * δ ≤ x →
      c₄ ≤ x ∧ 1 ≤ x ∧ (1 / 2) * Real.log δ ≤ Real.log x := by
    intro x hx
    have hε₃δ : 1 ≤ ε₃ * δ := by nlinarith
    refine ⟨by linarith [le_abs_self c₄], by linarith, ?_⟩
    have hδpos : 0 < δ := by nlinarith
    have h1 := Real.log_le_log (by positivity) hx
    rw [Real.log_mul hε₃.ne' hδpos.ne'] at h1
    have h2 := Real.log_nonneg hδε₃
    rw [Real.log_mul hδpos.ne' (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  have hlower : ∀ (W : Type) [Fintype W] (G' : SimpleGraph W) (f : G' →g G),
      Function.Injective f → (1 / 2) * Real.log δ ≤ Real.log (G'.minDegree : ℝ) →
        a₂ * Real.log (G'.minDegree : ℝ) ≤ ∑ᶠ a ∈ G'.cycleLengths, (1 : ℝ) / a →
          a₂ / 2 * Real.log δ ≤ ∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a := by
    intro W _ G' f hf hl h
    calc a₂ / 2 * Real.log δ = a₂ * ((1 / 2) * Real.log δ) := by ring
      _ ≤ a₂ * Real.log (G'.minDegree : ℝ) := mul_le_mul_of_nonneg_left hl ha₂.le
      _ ≤ _ := h.trans (reciprocal_cycleLengths_le_of_injective_hom f hf)
  -- first Corollary 4 step, on the subgraph attaining `p(G, ε)`
  obtain ⟨W₂, i₂, j₂, G₂, f₂, hf₂, hδ₂, hW₂⟩ :=
    exists_small_dense_graph G hε (by linarith) hδ1
  have d₂ : η * δ ≤ (G₂.minDegree : ℝ) := by rw [hηdef]; linarith
  obtain ⟨hc₂, h1₂, hl₂⟩ := hkey _ (le_trans (mul_le_mul_of_nonneg_right hε₃η hδ0) d₂)
  rcases theorem3_step hε₂ hε₂1.le hcor G₂ hc₂ (by exact_mod_cast h1₂) with h | 
    ⟨W₄, i₄, j₄, G₄, f₄, hf₄, hδ₄, hW₄⟩
  · exact Or.inl (hlower W₂ G₂ f₂ hf₂ hl₂ h)
  have d₄ : η * η * δ ≤ (G₄.minDegree : ℝ) := by
    have : η * (G₂.minDegree : ℝ) ≤ ε₂ * (G₂.minDegree : ℝ) / 8 := by
      have := mul_le_mul_of_nonneg_right hεε₂ (Nat.cast_nonneg (α := ℝ) G₂.minDegree)
      rw [hηdef]; linarith
    calc η * η * δ = η * (η * δ) := by ring
      _ ≤ η * (G₂.minDegree : ℝ) := mul_le_mul_of_nonneg_left d₂ hη.le
      _ ≤ _ := this.trans hδ₄
  obtain ⟨hc₄', h1₄, hl₄⟩ := hkey _ (le_trans (mul_le_mul_of_nonneg_right hε₃ηη hδ0) d₄)
  rcases theorem3_step hε₂ hε₂1.le hcor G₄ hc₄' (by exact_mod_cast h1₄) with h |
    ⟨W₆, i₆, j₆, G₆, f₆, hf₆, hδ₆, hW₆⟩
  · exact Or.inl (hlower W₄ G₄ (f₂.comp f₄) (hf₂.comp hf₄) hl₄ h)
  have d₆ : η * η * η * δ ≤ (G₆.minDegree : ℝ) := by
    have : η * (G₄.minDegree : ℝ) ≤ ε₂ * (G₄.minDegree : ℝ) / 8 := by
      have := mul_le_mul_of_nonneg_right hεε₂ (Nat.cast_nonneg (α := ℝ) G₄.minDegree)
      rw [hηdef]; linarith
    calc η * η * η * δ = η * (η * η * δ) := by ring
      _ ≤ η * (G₄.minDegree : ℝ) := mul_le_mul_of_nonneg_left d₄ hη.le
      _ ≤ _ := this.trans hδ₆
  right
  obtain ⟨H, hHcard, hHdeg⟩ :=
    exists_subgraph_of_injective_hom (f₂.comp (f₄.comp f₆)) (hf₂.comp (hf₄.comp hf₆))
  refine ⟨H, ?_, ?_⟩
  · calc ε₃ * δ = η * η * η * δ := by rw [hε₃def]; ring
      _ ≤ (G₆.minDegree : ℝ) := d₆
      _ ≤ _ := by exact_mod_cast hHdeg
  -- the order of `H` is `O(log² log² p)` with `p = p(G, ε)`
  rw [hHcard]
  set p : ℕ := gksPathOrder G ε with hpdef
  have hp : ε * δ < p := lt_gksPathOrder_self G (by linarith)
  have hpc₀ : c₀ ≤ (p : ℝ) := by linarith [le_abs_self c₀]
  have hW₂p : (Fintype.card W₂ : ℝ) ≤ 2 * p := by exact_mod_cast hW₂
  have hW₂1 : (1 : ℝ) ≤ Fintype.card W₂ := by exact_mod_cast Fintype.card_pos
  have hW₄1 : (1 : ℝ) ≤ Fintype.card W₄ := by exact_mod_cast Fintype.card_pos
  have hlog₂ : Real.log (Fintype.card W₂) ^ 2 ≤ Real.log (2 * p) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg hW₂1) (Real.log_le_log (by linarith) hW₂p) 2
  have hW₄p : (Fintype.card W₄ : ℝ) ≤ 18 * Real.log (2 * p) ^ 2 := by linarith
  have hlog₄ : Real.log (Fintype.card W₄) ^ 2 ≤ Real.log (18 * Real.log (2 * p) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg hW₄1) (Real.log_le_log (by linarith) hW₄p) 2
  have hmargin := hc₀ p hpc₀ (Fintype.card W₆) (by linarith)
  have hmono : p ≤ gksPathOrder G (1 / 82944) :=
    gksPathOrder_mono hε1 ⊤ ⟨Classical.arbitrary V, trivial⟩
      (top_eligible_of_le_one G (by norm_num))
  have : 2 ^ (16 * (Fintype.card W₆ + 1) + M) + 2 ≤ p := by exact_mod_cast hmargin
  exact this.trans hmono

/-- Theorem 3 and Corollary 1 of GKS give either the logarithmic bound
directly or a subgraph keeping a fixed fraction of the minimum degree such that the cycle
lengths of the graph that the subgraph does not realize have reciprocal sum at least `1 / 96`. -/
lemma gks_descent_step :
    ∃ c > (0 : ℝ), ∃ b ≥ (1 : ℝ), ∃ ε > (0 : ℝ), ε < 1 ∧ ∃ mass > (0 : ℝ),
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), b < (G.minDegree : ℝ) →
        c * Real.log (G.minDegree : ℝ) ≤ ∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a ∨
          ∃ H : G.Subgraph, ε * (G.minDegree : ℝ) ≤ (H.coe.minDegree : ℝ) ∧
            mass ≤ ∑ᶠ a ∈ G.cycleLengths \ H.coe.cycleLengths, (1 : ℝ) / a := by
  obtain ⟨M, -, hcor⟩ := corollary1_subgraph
  obtain ⟨c₅, hc₅, a₃, ha₃, ε₃, hε₃, hε₃', hthm⟩ := theorem3 M
  refine ⟨a₃, ha₃, max c₅ 148, le_trans hc₅ (le_max_left _ _), ε₃, hε₃, hε₃', 1 / 96,
    by norm_num, ?_⟩
  intro V _ G hδ
  rcases hthm V G (lt_of_le_of_lt (le_max_left _ _) hδ) with h | ⟨H, hH, hp⟩
  · exact Or.inl h
  right
  have hδ' : 148 ≤ G.minDegree := by
    have : (148 : ℝ) < G.minDegree := lt_of_le_of_lt (le_max_right _ _) hδ
    exact_mod_cast this.le
  have hne : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    rw [G.minDegree_of_subsingleton] at hδ'
    omega
  obtain ⟨n, hn, hmass⟩ := hcor G (1 / 82944) (by norm_num) hδ'
    (16 * (H.verts.ncard + 1) + M) (by omega) hp
  exact ⟨H, hH, hmass H (by omega)⟩

/-- GKS Theorem 4, in a form uniform in real lower bounds on the minimum degree. -/
lemma reciprocal_cycleLengths_lower_bound :
    ∃ c > (0 : ℝ), ∃ b : ℝ, ∀ k ≥ b,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nonempty V → k ≤ (G.minDegree : ℝ) →
          c * Real.log k ≤ ∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a := by
  obtain ⟨c, hc, b, hb, ε, hε, hε', mass, hmass, hstep⟩ := gks_descent_step
  obtain ⟨c', hc', b', hbound⟩ :=
    reciprocal_cycleLengths_of_descent c b ε mass hc hb hε hε' hmass hstep
  refine ⟨c', hc', b', ?_⟩
  intro k hk V _ G dec _ hdegree
  have hdec : dec = (fun a b => Classical.propDecidable (G.Adj a b)) :=
    Subsingleton.elim _ _
  subst dec
  exact hbound k hk V G hdegree

/-- The reciprocal sum is monotone under passing from an induced subgraph to the graph. -/
lemma reciprocal_cycleLengths_induce_le {V : Type} [Fintype V]
    (G : SimpleGraph V) (S : Set V) :
    (∑ᶠ a ∈ (G.induce S).cycleLengths, (1 : ℝ) / a) ≤
      ∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a := by
  have h := cycleLengths_induce_subset G S
  rw [finsum_mem_eq_finite_toFinset_sum _ (Lemmas.cycleLengths_finite (G.induce S)),
    finsum_mem_eq_finite_toFinset_sum _ (Lemmas.cycleLengths_finite G)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => by
      have ha' : a ∈ (G.induce S).cycleLengths := by simpa using ha
      simpa using h ha')
    (fun _ _ _ => by positivity)

end Erdos65GKS
