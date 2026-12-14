module

public import Layer2017.Features

/-!
# The quartet tree

The quartet tree `quartet` of Figure 2, on the nodes `Fin 6`: the taxa `0, 1, 2, 3`, the cherry
`{0, 1}` joined at the node `4`, the cherry `{2, 3}` at the node `5`, and the edge between `4` and
`5`. Its paths, and that it is a binary phylogenetic tree in which `{0, 1}` is a split; the examples
of the footnote of the introduction and of Figure 3 are computed on it.
-/

@[expose] public noncomputable section

namespace Layer2017

open Finset Layer2017Challenge
open scoped Classical

/-- The taxa `0, 1, 2, 3` of the quartet tree, as its nodes. -/
def quartetTaxon : Fin 4 → Fin 6 := Fin.castLE (by decide)

/-- The edges of the quartet tree, as a finite set. -/
def quartetEdges : Finset (Sym2 (Fin 6)) := {s(0, 4), s(1, 4), s(2, 5), s(3, 5), s(4, 5)}

/-- The adjacency of the quartet tree, in a decidable form. -/
theorem quartet_adj {a b : Fin 6} :
    quartet.Adj a b ↔ s(a, b) ∈ quartetEdges ∧ a ≠ b := by
  rw [quartet, SimpleGraph.fromEdgeSet_adj, quartetEdges]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]

theorem quartet_edgeSet : quartet.edgeSet = (quartetEdges : Set (Sym2 (Fin 6))) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, quartet_adj, Finset.mem_coe]
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    rintro rfl
    revert h
    revert a
    decide

/-- The degree of a node of the quartet tree, counted in `quartetEdges`. -/
theorem quartet_degree (v : Fin 6) [Fintype (quartet.neighborSet v)] :
    quartet.degree v = (univ.filter fun w => s(v, w) ∈ quartetEdges ∧ v ≠ w).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [SimpleGraph.mem_neighborFinset, quartet_adj, mem_filter, mem_univ, true_and]

theorem mem_range_quartetTaxon {v : Fin 6} : v ∈ Set.range quartetTaxon ↔ v.val < 4 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact x.isLt
  · intro h
    exact ⟨⟨v, h⟩, Fin.ext rfl⟩

theorem quartet_connected : quartet.Connected := by
  have a04 : quartet.Adj 0 4 := quartet_adj.2 (by decide)
  have a14 : quartet.Adj 1 4 := quartet_adj.2 (by decide)
  have a25 : quartet.Adj 2 5 := quartet_adj.2 (by decide)
  have a35 : quartet.Adj 3 5 := quartet_adj.2 (by decide)
  have a54 : quartet.Adj 5 4 := quartet_adj.2 (by decide)
  -- every node reaches the node `4`
  have h : ∀ v, quartet.Reachable v 4 := by
    intro v
    fin_cases v
    · exact a04.reachable
    · exact a14.reachable
    · exact a25.reachable.trans a54.reachable
    · exact a35.reachable.trans a54.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact a54.reachable
  exact ⟨fun u v => (h u).trans (h v).symm⟩

theorem quartet_isTree : quartet.IsTree := by
  -- a connected graph with one edge fewer than nodes
  rw [SimpleGraph.isTree_iff_connected_and_card, quartet_edgeSet, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨quartet_connected, by decide⟩

theorem quartet_isPhyloTree : IsPhyloTree quartet quartetTaxon := by
  refine ⟨quartet_isTree, Fin.castLE_injective _, fun v => ?_⟩
  rw [mem_range_quartetTaxon, quartet_degree]
  fin_cases v <;> decide

theorem quartet_isBinaryPhyloTree : IsBinaryPhyloTree quartet quartetTaxon := by
  refine ⟨quartet_isPhyloTree, fun v hv => ?_⟩
  rw [mem_range_quartetTaxon] at hv
  rw [quartet_degree]
  fin_cases v <;> first | exact absurd (by decide) hv | decide

/-- The cherry `{0, 1}` is a split of the quartet tree, hence a generalized split. -/
theorem quartet_isGeneralizedSplit : IsGeneralizedSplit quartet quartetTaxon {0, 1} := by
  -- the split of the edge `s(4, 5)`, in the quartet tree itself
  refine ⟨6, quartet, quartetTaxon, quartet_isBinaryPhyloTree, subset_rfl, s(4, 5),
    quartet_adj.2 (by decide), 0, ?_⟩
  have d : ∀ {a b : Fin 6}, s(a, b) ∈ quartetEdges → a ≠ b → s(a, b) ≠ s(4, 5) →
      (quartet.deleteEdges {s(4, 5)}).Adj a b := fun h hne he =>
    Phylogenetics.SplitsEquivalence.deleteEdges_adj_of_ne (quartet_adj.2 ⟨h, hne⟩) he
  have r04 : (quartet.deleteEdges {s(4, 5)}).Reachable 0 4 :=
    (d (by decide) (by decide) (by decide)).reachable
  have r14 : (quartet.deleteEdges {s(4, 5)}).Reachable 1 4 :=
    (d (by decide) (by decide) (by decide)).reachable
  have r25 : (quartet.deleteEdges {s(4, 5)}).Reachable 2 5 :=
    (d (by decide) (by decide) (by decide)).reachable
  have r35 : (quartet.deleteEdges {s(4, 5)}).Reachable 3 5 :=
    (d (by decide) (by decide) (by decide)).reachable
  have n45 : ¬ (quartet.deleteEdges {s(4, 5)}).Reachable 4 5 :=
    Phylogenetics.SplitsEquivalence.not_reachable_deleteEdges quartet_isTree.isAcyclic
      (quartet_adj.2 (by decide))
  ext y
  simp only [edgeSide, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  fin_cases y
  · exact iff_of_true (Or.inl rfl) (SimpleGraph.Reachable.refl _)
  · exact iff_of_true (Or.inr rfl) (r04.trans r14.symm)
  · exact iff_of_false (by decide) fun h => n45 (r04.symm.trans (h.trans r25))
  · exact iff_of_false (by decide) fun h => n45 (r04.symm.trans (h.trans r35))

theorem quartet_pathEdges_4_0 : pathEdges quartet 4 0 = {s(0, 4)} := by
  rw [pathEdges_eq_of_isPath quartet_isTree
    (.cons (quartet_adj.2 (by decide) : quartet.Adj 4 0) .nil) (by simp)]
  decide

theorem quartet_pathEdges_4_1 : pathEdges quartet 4 1 = {s(1, 4)} := by
  rw [pathEdges_eq_of_isPath quartet_isTree
    (.cons (quartet_adj.2 (by decide) : quartet.Adj 4 1) .nil) (by simp)]
  decide

theorem quartet_pathEdges_4_2 : pathEdges quartet 4 2 = {s(4, 5), s(2, 5)} := by
  rw [pathEdges_eq_of_isPath quartet_isTree
    (.cons (quartet_adj.2 (by decide) : quartet.Adj 4 5)
      (.cons (quartet_adj.2 (by decide) : quartet.Adj 5 2) .nil)) (by simp)]
  ext e
  simp [Sym2.eq_swap (a := (5 : Fin 6)) (b := 2)]

theorem quartet_pathEdges_4_3 : pathEdges quartet 4 3 = {s(4, 5), s(3, 5)} := by
  rw [pathEdges_eq_of_isPath quartet_isTree
    (.cons (quartet_adj.2 (by decide) : quartet.Adj 4 5)
      (.cons (quartet_adj.2 (by decide) : quartet.Adj 5 3) .nil)) (by simp)]
  ext e
  simp [Sym2.eq_swap (a := (5 : Fin 6)) (b := 3)]

theorem quartet_pathEdges_5_0 : pathEdges quartet 5 0 = {s(4, 5), s(0, 4)} := by
  rw [pathEdges_eq_of_isPath quartet_isTree
    (.cons (quartet_adj.2 (by decide) : quartet.Adj 5 4)
      (.cons (quartet_adj.2 (by decide) : quartet.Adj 4 0) .nil)) (by simp)]
  ext e
  simp [Sym2.eq_swap (a := (5 : Fin 6)) (b := 4), Sym2.eq_swap (a := (4 : Fin 6)) (b := 0)]

theorem quartet_pathEdges_5_1 : pathEdges quartet 5 1 = {s(4, 5), s(1, 4)} := by
  rw [pathEdges_eq_of_isPath quartet_isTree
    (.cons (quartet_adj.2 (by decide) : quartet.Adj 5 4)
      (.cons (quartet_adj.2 (by decide) : quartet.Adj 4 1) .nil)) (by simp)]
  ext e
  simp [Sym2.eq_swap (a := (5 : Fin 6)) (b := 4), Sym2.eq_swap (a := (4 : Fin 6)) (b := 1)]

end Layer2017
