module

public import Layer2017.Tree.Span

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

/-- A generalized split is compatible with every split of `T`. -/
theorem compatible_of_isGeneralizedSplit {X₁ : Set X} (h : IsGeneralizedSplit T φ X₁) :
    ∀ B ∈ splitSides T φ, Compatible X₁ B := by
  sorry

/-- A bipartition of the taxa into nonempty parts that is compatible with every split of `T` is a
generalized split of `T`. -/
theorem isGeneralizedSplit_of_compatible (hT : IsPhyloTree T φ) {X₁ : Set X} (h₁ : X₁.Nonempty)
    (h₂ : X₁ᶜ.Nonempty) (hc : ∀ B ∈ splitSides T φ, Compatible X₁ B) :
    IsGeneralizedSplit T φ X₁ := by
  sorry

/-- A bipartition of the taxa is compatible with every split of `T` exactly when the minimal
spanning trees of its two parts have no edge in common. -/
theorem spanEdges_disjoint_iff_compatible (hT : IsPhyloTree T φ) (X₁ : Set X) :
    Disjoint (spanEdges T (φ '' X₁)) (spanEdges T (φ '' X₁ᶜ)) ↔
      ∀ B ∈ splitSides T φ, Compatible X₁ B := by
  sorry

/-- The sides of a generalized split are nonempty. -/
theorem IsGeneralizedSplit.nonempty {X₁ : Set X} (h : IsGeneralizedSplit T φ X₁) :
    X₁.Nonempty ∧ X₁ᶜ.Nonempty := by
  sorry

end Layer2017
