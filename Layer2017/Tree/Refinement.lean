module

public import Layer2017.Tree.Span
public import Layer2017.Tree.Binary

/-!
# Generalized splits

A *generalized split* of a phylogenetic tree `T` (Section 3) is a bipartition of the taxa induced
by deleting an edge from some binary refinement of `T`. A bipartition is one exactly when it is
compatible with every split of `T`: then the splits of `T` and the bipartition form a compatible
system, whose tree (the Splits Equivalence Theorem) refines to a binary tree.

* `compatible_of_isGeneralizedSplit`: a generalized split is compatible with every split of `T`.
* `isGeneralizedSplit_of_compatible`: a bipartition into nonempty parts that is compatible with
  every split of `T` is a generalized split.
* `spanEdges_disjoint_iff_compatible`: a bipartition is compatible with every split of `T` exactly
  when the minimal spanning trees of its two parts have no edge in common.
-/

@[expose] public noncomputable section

namespace Layer2017

open Finset Layer2017Challenge
open scoped Classical

variable {V X : Type*} [Fintype V] [Fintype X] {T : SimpleGraph V} {φ : X → V}

/-- Two bipartitions `A | Aᶜ` and `B | Bᶜ` of the taxa are compatible: one of the four
intersections of their sides is empty. -/
def Compatible (A B : Set X) : Prop :=
  A ∩ B = ∅ ∨ A ∩ Bᶜ = ∅ ∨ Aᶜ ∩ B = ∅ ∨ Aᶜ ∩ Bᶜ = ∅

omit [Fintype V] [Fintype X] in
/-- A generalized split is compatible with every split of `T`. -/
theorem compatible_of_isGeneralizedSplit {X₁ : Set X} (h : IsGeneralizedSplit T φ X₁) :
    ∀ B ∈ splitSides T φ, Compatible X₁ B := by
  obtain ⟨k, T', φ', hT', hsub, hX₁⟩ := h
  exact fun B hB => pairwiseCompatible_splitSides hT'.1.1 X₁ hX₁ B (hsub hB)

/-- A bipartition of the taxa into nonempty parts that is compatible with every split of `T` is a
generalized split of `T`. -/
theorem isGeneralizedSplit_of_compatible (hT : IsPhyloTree T φ) {X₁ : Set X} (h₁ : X₁.Nonempty)
    (h₂ : X₁ᶜ.Nonempty) (hc : ∀ B ∈ splitSides T φ, Compatible X₁ B) :
    IsGeneralizedSplit T φ X₁ := by
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨y, hy⟩ := h₂
  have : Nontrivial X := ⟨x, y, fun h => hy (h ▸ hx)⟩
  have hF : Phylogenetics.SplitsEquivalence.IsSplitSystem (insert X₁ (insert X₁ᶜ (splitSides T φ))) := by
    rintro A (rfl | rfl | hA)
    · exact ⟨⟨x, hx⟩, ⟨y, hy⟩, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
    · refine ⟨⟨y, hy⟩, by rw [compl_compl]; exact ⟨x, hx⟩, ?_⟩
      rw [compl_compl]
      exact Set.mem_insert _ _
    · obtain ⟨k₁, k₂, k₃⟩ := IsPhyloTree.isSplitSystem hT A hA
      exact ⟨k₁, k₂, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ k₃)⟩
  obtain ⟨k, T', φ', hT', hsub⟩ := exists_binaryPhyloTree hF
    (pairwiseCompatible_insert_compl (pairwiseCompatible_splitSides hT.1) hc)
  exact ⟨k, T', φ', hT', fun B hB => hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hB)),
    hsub (Set.mem_insert _ _)⟩

omit [Fintype X] in
/-- A bipartition of the taxa is compatible with every split of `T` exactly when the minimal
spanning trees of its two parts have no edge in common. -/
theorem spanEdges_disjoint_iff_compatible (hT : IsPhyloTree T φ) (X₁ : Set X) :
    Disjoint (spanEdges T (φ '' X₁)) (spanEdges T (φ '' X₁ᶜ)) ↔
      ∀ B ∈ splitSides T φ, Compatible X₁ B := by
  have hTr := hT.1
  constructor
  · rintro hdis B ⟨e, he, x, rfl⟩
    by_contra hne
    simp only [Compatible, not_or, ← Set.not_nonempty_iff_eq_empty, not_not] at hne
    obtain ⟨⟨a, ha, ka⟩, ⟨b, hb, kb⟩, ⟨c, hc, kc⟩, ⟨d, hd, kd⟩⟩ := hne
    have hab : e ∈ pathEdges T (φ a) (φ b) :=
      (mem_pathEdges_iff hTr).2 ⟨he, fun h => kb (SimpleGraph.Reachable.trans ka h)⟩
    have hcd : e ∈ pathEdges T (φ c) (φ d) :=
      (mem_pathEdges_iff hTr).2 ⟨he, fun h => kd (SimpleGraph.Reachable.trans kc h)⟩
    exact Set.disjoint_left.1 hdis ⟨φ a, ⟨a, ha, rfl⟩, φ b, ⟨b, hb, rfl⟩, hab⟩
      ⟨φ c, ⟨c, hc, rfl⟩, φ d, ⟨d, hd, rfl⟩, hcd⟩
  · intro hcomp
    rw [Set.disjoint_left]
    rintro e ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ ⟨_, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, hcd⟩
    rw [mem_pathEdges_iff hTr] at hab hcd
    obtain ⟨σ, hσ⟩ := exists_side hTr hab.1
    have hmem := fun z => mem_edgeSide_iff (φ := φ) hσ a z
    have hab' := (hσ _ _).1 hab.2
    have hcd' := (hσ _ _).1 hcd.2
    rcases hcomp _ ⟨e, hab.1, a, rfl⟩ with h | h | h | h <;>
      rw [Set.eq_empty_iff_forall_notMem] at h
    · exact h a ⟨ha, (hmem a).2 Iff.rfl⟩
    · exact h b ⟨hb, fun h' => hab' ((hmem b).1 h')⟩
    · by_cases hac : σ (φ a) ↔ σ (φ c)
      · exact h c ⟨hc, (hmem c).2 hac⟩
      · exact h d ⟨hd, (hmem d).2 (by tauto)⟩
    · by_cases hac : σ (φ a) ↔ σ (φ c)
      · exact h d ⟨hd, fun h' => hcd' (by have := (hmem d).1 h'; tauto)⟩
      · exact h c ⟨hc, fun h' => hac ((hmem c).1 h')⟩

omit [Fintype V] [Fintype X] in
/-- The sides of a generalized split are nonempty. -/
theorem IsGeneralizedSplit.nonempty {X₁ : Set X} (h : IsGeneralizedSplit T φ X₁) :
    X₁.Nonempty ∧ X₁ᶜ.Nonempty := by
  obtain ⟨k, T', φ', hT', -, hX₁⟩ := h
  obtain ⟨k₁, k₂, -⟩ := IsPhyloTree.isSplitSystem hT'.1 X₁ hX₁
  exact ⟨k₁, k₂⟩

end Layer2017
