module

public import Layer2017.Tree.Path

/-!
# The minimal spanning tree of a set of nodes

The *minimal spanning tree* of a set `L` of nodes of a tree `T` (Theorems 2 and 3) is the smallest
subtree of `T` that contains `L`. Its edges, `spanEdges T L`, are the edges of the paths between the
nodes of `L`.

* `reachable_spanEdges`, `spanEdges_subset` : the edges of the paths between nodes of `L` connect
  `L`, and every set of edges of `T` that connects `L` contains them: they are the edges of the
  minimal spanning tree.
* `exists_leaf_spanEdges` (in the proof of Theorem 2): a set of at least two nodes contains a leaf
  `w` of its minimal spanning tree; the edge `e` of that tree at `w` separates `w` from the other
  nodes of the set.
-/

@[expose] public noncomputable section

namespace Layer2017

open Finset Layer2017Challenge
open scoped Classical

variable {V : Type*} {T : SimpleGraph V}

/-- The edges of the paths between the nodes of `L` connect them. -/
theorem reachable_spanEdges (hT : T.IsTree) (L : Set V) {a b : V} (ha : a ∈ L) (hb : b ∈ L) :
    (SimpleGraph.fromEdgeSet (spanEdges T L)).Reachable a b := by
  sorry

/-- A set of edges of `T` that connects the nodes of `L` contains the edges of the paths between
them: `spanEdges T L` is the edge set of the minimal spanning tree of `L`. -/
theorem spanEdges_subset (hT : T.IsTree) {L : Set V} {F : Set (Sym2 V)} (hF : F ⊆ T.edgeSet)
    (hc : ∀ a ∈ L, ∀ b ∈ L, (SimpleGraph.fromEdgeSet F).Reachable a b) : spanEdges T L ⊆ F := by
  sorry

theorem spanEdges_subset_edgeSet (L : Set V) : spanEdges T L ⊆ T.edgeSet := by
  sorry

/-- In the proof of Theorem 2 (`thm:dimcor`): a set `L` of at least two nodes contains a leaf `w` of
its minimal spanning tree, whose edge `e` in that tree separates `w` from every other node of `L`. -/
theorem exists_leaf_spanEdges [Fintype V] (hT : T.IsTree) {L : Finset V} (hL : 2 ≤ L.card) :
    ∃ w ∈ L, ∃ e ∈ spanEdges T L, w ∈ e ∧ (∀ e' ∈ spanEdges T L, w ∈ e' → e' = e) ∧
      ∀ x ∈ L, x ≠ w → Sep T e w x := by
  sorry

end Layer2017
