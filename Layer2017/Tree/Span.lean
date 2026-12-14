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
  obtain ⟨p, hp⟩ := exists_isPath hT a b
  refine ⟨p.transfer _ fun e he => ?_⟩
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  refine ⟨⟨a, ha, b, hb, ?_⟩, fun hd => ?_⟩
  · rw [pathEdges_eq_of_isPath hT p hp]
    exact List.mem_toFinset.2 he
  · exact SimpleGraph.not_isDiag_of_mem_edgeSet _ (p.edges_subset_edgeSet he) hd

/-- A set of edges of `T` that connects the nodes of `L` contains the edges of the paths between
them: `spanEdges T L` is the edge set of the minimal spanning tree of `L`. -/
theorem spanEdges_subset (hT : T.IsTree) {L : Set V} {F : Set (Sym2 V)} (hF : F ⊆ T.edgeSet)
    (hc : ∀ a ∈ L, ∀ b ∈ L, (SimpleGraph.fromEdgeSet F).Reachable a b) : spanEdges T L ⊆ F := by
  rintro e ⟨a, ha, b, hb, he⟩
  obtain ⟨q⟩ := hc a ha b hb
  have hle : SimpleGraph.fromEdgeSet F ≤ T := fun x y h => by
    rw [SimpleGraph.fromEdgeSet_adj] at h
    exact hF h.1
  rw [pathEdges_eq_of_isPath hT _ (q.mapLe hle).bypass_isPath, List.mem_toFinset] at he
  have h₁ := SimpleGraph.Walk.edges_bypass_subset_edges _ he
  rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at h₁
  have h₂ := q.edges_subset_edgeSet h₁
  rw [SimpleGraph.edgeSet_fromEdgeSet] at h₂
  exact h₂.1

theorem spanEdges_subset_edgeSet (L : Set V) : spanEdges T L ⊆ T.edgeSet := by
  rintro e ⟨a, -, b, -, he⟩
  exact pathEdges_subset_edgeSet a b e he

/-- The path between two distinct nodes has an edge. -/
theorem pathEdges_nonempty (hT : T.IsTree) {v u : V} (h : v ≠ u) : (pathEdges T v u).Nonempty := by
  obtain ⟨p, hp⟩ := exists_isPath hT v u
  rw [pathEdges_eq_of_isPath hT p hp]
  cases p with
  | nil => exact absurd rfl h
  | cons hadj q => exact ⟨_, List.mem_toFinset.2 (List.mem_cons_self ..)⟩

/-- In the proof of Theorem 2 (`thm:dimcor`): a set `L` of at least two nodes contains a leaf `w` of
its minimal spanning tree, whose edge `e` in that tree separates `w` from every other node of `L`. -/
theorem exists_leaf_spanEdges [Fintype V] (hT : T.IsTree) {L : Finset V} (hL : 2 ≤ L.card) :
    ∃ w ∈ L, ∃ e ∈ spanEdges T L, w ∈ e ∧ (∀ e' ∈ spanEdges T L, w ∈ e' → e' = e) ∧
      ∀ x ∈ L, x ≠ w → Sep T e w x := by
  -- `w` is a node of `L` farthest, in edges, from a node `u` of `L`, and `e` the edge of `P_{w,u}`
  -- at `w`
  obtain ⟨u, hu⟩ : L.Nonempty := card_pos.1 (by omega)
  obtain ⟨w, hw, hmax⟩ := L.exists_max_image (fun y => (pathEdges T u y).card) ⟨u, hu⟩
  have hwu : w ≠ u := by
    rintro rfl
    obtain ⟨y, hy, hyw⟩ := L.exists_mem_ne (by omega) w
    have h₁ := hmax y hy
    simp only [pathEdges_self, card_empty, Nat.le_zero, card_eq_zero] at h₁
    exact (pathEdges_nonempty hT hyw.symm).ne_empty h₁
  obtain ⟨p, hp⟩ := exists_isPath hT w u
  cases p with
  | nil => exact absurd rfl hwu
  | @cons _ x _ hwx q =>
  have heT : s(w, x) ∈ T.edgeSet := hwx
  have hePwu : s(w, x) ∈ pathEdges T w u := by
    rw [pathEdges_eq_of_isPath hT _ hp]
    simp
  have hσ := sep_iff_reachable hT hwx
  have hnwx : ¬ (T.deleteEdges {s(w, x)}).Reachable w x :=
    Phylogenetics.SplitsEquivalence.not_reachable_deleteEdges hT.isAcyclic hwx
  have hsepu : Sep T s(w, x) w u := ((mem_pathEdges_iff hT).1 hePwu).2
  -- the other end of an edge `f ≠ s(w, x)` at `w` stays on the side of `w` without `f`
  have side_of_ne : ∀ {f : Sym2 V} {y : V}, T.Adj w y → s(w, y) ≠ f →
      (T.deleteEdges {f}).Reachable w y := fun hadj hne =>
    (Phylogenetics.SplitsEquivalence.deleteEdges_adj_of_ne hadj hne).reachable
  -- every other node of `L` is separated from `w` by `s(w, x)`: else it would be farther from `u`
  have claim₁ : ∀ y ∈ L, y ≠ w → Sep T s(w, x) w y := by
    intro y hy hyw
    by_contra hsep
    have hdisj : ∀ f ∈ pathEdges T u w, f ∉ pathEdges T w y := by
      intro f hfuw hfwy
      by_cases hfe : f = s(w, x)
      · subst hfe
        exact hsep ((mem_pathEdges_iff hT).1 hfwy).2
      · have hf := (mem_pathEdges_iff hT).1 hfuw
        have hf' := (mem_pathEdges_iff hT).1 hfwy
        obtain ⟨σ', hσ'⟩ := exists_side hT hf.1
        have hσ'' : ∀ a b, Sep T f a b ↔ ¬ ((σ' a ↔ σ' w) ↔ (σ' b ↔ σ' w)) := fun a b => by
          rw [hσ' a b]
          tauto
        have hx : ¬ Sep T f w x := fun h => h (side_of_ne hwx (fun h' => hfe h'.symm))
        have hRy : (T.deleteEdges {s(w, x)}).Reachable w y := by
          by_contra h
          exact hsep ((hσ w y).2 fun hh => h (hh.1 (SimpleGraph.Reachable.refl w)))
        have hσy : ¬ (σ' y ↔ σ' w) := fun h => (hσ' w y).1 hf'.2 h.symm
        have hσx : σ' x ↔ σ' w := by
          by_contra h
          exact hx ((hσ' w x).2 fun h' => h h'.symm)
        have hσu : ¬ (σ' u ↔ σ' w) := (hσ' u w).1 hf.2
        exact not_four_sides hT heT hf.1 hσ hσ'' (x₁ := w) (x₂ := y) (x₃ := x) (x₄ := u)
          ⟨SimpleGraph.Reachable.refl w, Iff.rfl⟩ ⟨hRy, hσy⟩ ⟨hnwx, hσx⟩ ⟨hsepu, hσu⟩
    -- then `P_{u,y}` contains the disjoint paths `P_{u,w}` and `P_{w,y}`
    have hsub : pathEdges T u w ∪ pathEdges T w y ⊆ pathEdges T u y := by
      intro f hf
      rw [mem_pathEdges_iff_xor hT w u y f, pathEdges_comm hT w u]
      rcases mem_union.1 hf with h | h
      · exact iff_of_true h (hdisj f h)
      · exact iff_of_false (fun h' => hdisj f h' h) (not_not.2 h)
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint (disjoint_left.2 hdisj)] at hcard
    have h₁ : (pathEdges T u y).card ≤ (pathEdges T u w).card := hmax y hy
    have h₂ := (pathEdges_nonempty hT hyw.symm).card_pos
    omega
  refine ⟨w, hw, s(w, x), ⟨u, hu, w, hw, by rw [pathEdges_comm hT]; exact hePwu⟩,
    Sym2.mem_mk_left w x, ?_, claim₁⟩
  -- `w` is a leaf of the minimal spanning tree: any edge of it at `w` is `s(w, x)`
  rintro e' ⟨a, ha, b, hb, he'⟩ hwe'
  by_contra hne
  have he'T := pathEdges_subset_edgeSet a b e' he'
  obtain ⟨z, rfl⟩ : ∃ z, e' = s(w, z) := by
    induction e' using Sym2.ind with
    | _ p₁ p₂ =>
      rcases Sym2.mem_iff.1 hwe' with rfl | rfl
      · exact ⟨p₂, rfl⟩
      · exact ⟨p₁, Sym2.eq_swap⟩
  have hwz : T.Adj w z := he'T
  have hsab := ((mem_pathEdges_iff hT).1 he').2
  obtain ⟨c, hc, hcz⟩ : ∃ c ∈ L, Sep T s(w, z) w c := by
    by_cases hwa : Sep T s(w, z) w a
    · exact ⟨a, ha, hwa⟩
    · exact ⟨b, hb, (sep_iff_sep_iff hT he'T w a b).2 (iff_of_false hwa fun h => h hsab)⟩
  have hcw : c ≠ w := by
    rintro rfl
    exact hcz (SimpleGraph.Reachable.refl _)
  have hce := claim₁ c hc hcw
  have hσz := sep_iff_reachable hT hwz
  have hnwz : ¬ (T.deleteEdges {s(w, z)}).Reachable w z :=
    Phylogenetics.SplitsEquivalence.not_reachable_deleteEdges hT.isAcyclic hwz
  exact not_four_sides hT heT he'T hσ hσz (x₁ := w) (x₂ := z) (x₃ := x) (x₄ := c)
    ⟨SimpleGraph.Reachable.refl w, SimpleGraph.Reachable.refl w⟩
    ⟨side_of_ne hwz hne, hnwz⟩
    ⟨hnwx, side_of_ne hwx (fun h => hne h.symm)⟩
    ⟨hce, hcz⟩

end Layer2017
