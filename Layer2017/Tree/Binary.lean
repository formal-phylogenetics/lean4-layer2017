module

public import Layer2017.Tree.Path

/-!
# The splits of a phylogenetic tree, and binary trees

Facts about the splits of a phylogenetic tree, and the binary phylogenetic trees whose splits
contain a given compatible system of splits.

* `exists_leaf_branch`, `IsPhyloTree.exists_label_branch`: each branch at an edge of a finite tree
  holds a leaf, and in a phylogenetic tree a taxon.
* `IsPhyloTree.exists_compl_edgeSide`: the complement of the side of an edge of a phylogenetic
  tree is its other side, which holds a taxon.
* `IsPhyloTree.singleton_mem_splitSides`: a taxon is alone on its side of the edge at its leaf.
* `pairwiseCompatible_splitSides`: the splits of a tree are pairwise compatible.
* `exists_binaryPhyloTree`: a pairwise compatible system of splits of at least two taxa is
  contained in the splits of a binary phylogenetic tree. With the trivial splits, it extends to a
  maximal pairwise compatible system, whose tree (the Splits Equivalence Theorem) is binary: rooted
  at a taxon, a node with three children or more would give a new compatible split, the union of
  two of the children.
-/

@[expose] public noncomputable section

namespace Layer2017

open Layer2017Challenge
open Phylogenetics.SplitsEquivalence (IsSplitSystem PairwiseCompatible IsLaminar LamNode lamRoot
  lamGraph lamGraph_adj rootedSides rootedSides_isLaminar le_lamRoot mem_of_le
  exists_covBy_of_ne_root)
open scoped Classical

variable {V X : Type*} {T : SimpleGraph V} {φ : X → V}

/-! ### The sides of an edge -/

/-- Each branch at an edge of a finite tree holds a leaf: going down the branch, a node with no
further branching has a single neighbour. -/
theorem exists_leaf_branch [Finite V] (hT : T.IsTree) {a b : V} (hab : T.Adj a b) :
    ∃ y, (T.neighborSet y).ncard = 1 ∧ (T.deleteEdges {s(a, b)}).Reachable b y := by
  induction hn : {y | (T.deleteEdges {s(a, b)}).Reachable b y}.ncard using Nat.strong_induction_on
    generalizing a b with
  | _ n ih =>
    by_cases hb : (T.neighborSet b).ncard ≤ 1
    · refine ⟨b, le_antisymm hb ?_, .refl _⟩
      exact (Set.ncard_pos (Set.toFinite _)).2 ⟨a, hab.symm⟩
    · have hone : 1 < (T.neighborSet b).ncard := by omega
      obtain ⟨b', hb', hne⟩ := Set.exists_ne_of_one_lt_ncard hone a
      have hbb' : T.Adj b b' := hb'
      have hnr : ¬ (T.deleteEdges {s(b, b')}).Reachable b' b := fun h =>
        Phylogenetics.SplitsEquivalence.not_reachable_deleteEdges hT.2 hbb' h.symm
      have hstep : (T.deleteEdges {s(a, b)}).Adj b b' := by
        refine Phylogenetics.SplitsEquivalence.deleteEdges_adj_of_ne hbb' fun he => ?_
        rcases Sym2.eq_iff.1 he with ⟨h₁, -⟩ | ⟨-, h₂⟩
        · exact hab.ne h₁.symm
        · exact hne h₂
      have hsub : ∀ {y}, (T.deleteEdges {s(b, b')}).Reachable b' y →
          (T.deleteEdges {s(a, b)}).Reachable b y := fun hy =>
        hstep.reachable.trans
          (Phylogenetics.SplitsEquivalence.reachable_deleteEdges_of_not_reachable (c := b)
            (by simp) hnr hy)
      have hlt : {y | (T.deleteEdges {s(b, b')}).Reachable b' y}.ncard < n := by
        rw [← hn]
        refine Set.ncard_lt_ncard ⟨fun y hy => hsub hy, fun h => ?_⟩ (Set.toFinite _)
        exact hnr (h (show (T.deleteEdges {s(a, b)}).Reachable b b from .refl _))
      obtain ⟨y, hy, hy'⟩ := ih _ hlt hbb' rfl
      exact ⟨y, hy, hsub hy'⟩

variable [Fintype V]

/-- Each branch at an edge of a phylogenetic tree holds a taxon. -/
theorem IsPhyloTree.exists_label_branch (hT : IsPhyloTree T φ) {a b : V} (hab : T.Adj a b) :
    ∃ x, (T.deleteEdges {s(a, b)}).Reachable b (φ x) := by
  obtain ⟨y, hy, hby⟩ := exists_leaf_branch hT.1 hab
  obtain ⟨x, rfl⟩ := (hT.2.2 y).2 (by rw [← SimpleGraph.ncard_neighborSet]; exact hy)
  exact ⟨x, hby⟩

/-- The complement of the side of an edge of a phylogenetic tree is the side of a taxon: the
other side of the edge. -/
theorem IsPhyloTree.exists_compl_edgeSide (hT : IsPhyloTree T φ) {e : Sym2 V}
    (he : e ∈ T.edgeSet) (x : X) : ∃ y, (edgeSide T φ e x)ᶜ = edgeSide T φ e y := by
  induction e using Sym2.ind with
  | _ a b =>
  have hab : T.Adj a b := he
  have key : ∀ {a b : V}, T.Adj a b → (T.deleteEdges {s(a, b)}).Reachable a (φ x) →
      ∃ y, (edgeSide T φ s(a, b) x)ᶜ = edgeSide T φ s(a, b) y := by
    intro a b hab hx
    obtain ⟨y, hy⟩ := IsPhyloTree.exists_label_branch hT hab
    refine ⟨y, Phylogenetics.SplitsEquivalence.sideOf_compl hT.1 hab fun h => ?_⟩
    exact Phylogenetics.SplitsEquivalence.not_reachable_deleteEdges hT.1.2 hab
      (hx.trans (h.trans hy.symm))
  rcases Phylogenetics.SplitsEquivalence.reachable_deleteEdges_or hT.1.1 a b (φ x) with h | h
  · exact key hab h
  · rw [Sym2.eq_swap]
    exact key hab.symm (by rwa [Sym2.eq_swap])

/-- The sides of the splits of a phylogenetic tree form a split system: they are nonempty, and so
are their complements, which are sides too. -/
theorem IsPhyloTree.isSplitSystem (hT : IsPhyloTree T φ) : IsSplitSystem (splitSides T φ) := by
  rintro A ⟨e, he, x, rfl⟩
  obtain ⟨y, hy⟩ := IsPhyloTree.exists_compl_edgeSide hT he x
  refine ⟨⟨x, SimpleGraph.Reachable.refl _⟩, ?_, ⟨e, he, y, hy⟩⟩
  rw [hy]
  exact ⟨y, SimpleGraph.Reachable.refl _⟩

/-- A taxon is alone on its side of the edge at its leaf. -/
theorem IsPhyloTree.singleton_mem_splitSides (hT : IsPhyloTree T φ) (x : X) :
    ({x} : Set X) ∈ splitSides T φ := by
  have hdeg : T.degree (φ x) = 1 := (hT.2.2 _).1 ⟨x, rfl⟩
  rw [← SimpleGraph.ncard_neighborSet, Set.ncard_eq_one] at hdeg
  obtain ⟨p, hp⟩ := hdeg
  have hadj : T.Adj (φ x) p := by
    rw [← SimpleGraph.mem_neighborSet, hp]
    exact Set.mem_singleton p
  -- without its edge, the leaf `φ x` is isolated
  have hiso : ∀ u, (T.deleteEdges {s(φ x, p)}).Reachable (φ x) u → u = φ x := by
    rintro u ⟨q⟩
    cases q with
    | nil => rfl
    | cons h _ =>
      exfalso
      rw [SimpleGraph.deleteEdges_adj] at h
      have hn : _ ∈ T.neighborSet (φ x) := h.1
      rw [hp, Set.mem_singleton_iff] at hn
      exact h.2 (by rw [hn]; exact Set.mem_singleton _)
  refine ⟨s(φ x, p), hadj, x, Set.ext fun y =>
    ⟨fun hy => ?_, fun hy => Set.mem_singleton_iff.2 (hT.2.1 (hiso _ hy))⟩⟩
  rw [Set.mem_singleton_iff.1 hy]
  exact SimpleGraph.Reachable.refl _

omit [Fintype V] in
/-- Membership in the side of a taxon at an edge `e`, through a predicate `σ` that is true on
exactly one side of `e`. -/
theorem mem_edgeSide_iff {e : Sym2 V} {σ : V → Prop}
    (hσ : ∀ u v, Sep T e u v ↔ ¬ (σ u ↔ σ v)) (x y : X) :
    y ∈ edgeSide T φ e x ↔ (σ (φ x) ↔ σ (φ y)) := by
  have := hσ (φ x) (φ y)
  simp only [Sep] at this
  change (T.deleteEdges {e}).Reachable (φ x) (φ y) ↔ _
  tauto

omit [Fintype V] in
/-- The splits of a tree are pairwise compatible. -/
theorem pairwiseCompatible_splitSides (hT : T.IsTree) : PairwiseCompatible (splitSides T φ) := by
  rintro A ⟨e, he, x, rfl⟩ B ⟨e', he', y, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_side hT he
  obtain ⟨σ', hσ'⟩ := exists_side hT he'
  have hτ : ∀ u v, Sep T e u v ↔ ¬ ((σ (φ x) ↔ σ u) ↔ (σ (φ x) ↔ σ v)) := fun u v => by
    rw [hσ]
    by_cases σ (φ x) <;> by_cases σ u <;> by_cases σ v <;> simp_all
  have hτ' : ∀ u v, Sep T e' u v ↔ ¬ ((σ' (φ y) ↔ σ' u) ↔ (σ' (φ y) ↔ σ' v)) := fun u v => by
    rw [hσ']
    by_cases σ' (φ y) <;> by_cases σ' u <;> by_cases σ' v <;> simp_all
  by_contra hne
  simp only [not_or, ← Set.not_nonempty_iff_eq_empty, not_not] at hne
  obtain ⟨⟨z₁, h₁, k₁⟩, ⟨z₂, h₂, k₂⟩, ⟨z₃, h₃, k₃⟩, ⟨z₄, h₄, k₄⟩⟩ := hne
  rw [Set.mem_compl_iff] at h₃ h₄ k₂ k₄
  rw [mem_edgeSide_iff hσ] at h₁ h₂ h₃ h₄
  rw [mem_edgeSide_iff hσ'] at k₁ k₂ k₃ k₄
  exact not_four_sides hT he he' (σ := fun v => (σ (φ x) ↔ σ v))
    (σ' := fun v => (σ' (φ y) ↔ σ' v)) hτ hτ' (x₁ := φ z₁) (x₂ := φ z₂) (x₃ := φ z₃)
    (x₄ := φ z₄) ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ ⟨h₃, k₃⟩ ⟨h₄, k₄⟩

/-! ### Compatible splits

The compatibility of two splits `A | Aᶜ` and `B | Bᶜ`, in the form of
`Phylogenetics.SplitsEquivalence.PairwiseCompatible`: one of the four intersections of their sides
is empty. -/

/-- Compatibility does not depend on the order of the two splits. -/
theorem compat_symm {A B : Set X} (h : A ∩ B = ∅ ∨ A ∩ Bᶜ = ∅ ∨ Aᶜ ∩ B = ∅ ∨ Aᶜ ∩ Bᶜ = ∅) :
    B ∩ A = ∅ ∨ B ∩ Aᶜ = ∅ ∨ Bᶜ ∩ A = ∅ ∨ Bᶜ ∩ Aᶜ = ∅ := by
  rw [Set.inter_comm B A, Set.inter_comm B Aᶜ, Set.inter_comm Bᶜ A, Set.inter_comm Bᶜ Aᶜ]
  tauto

/-- Compatibility does not depend on the side that represents the second split. -/
theorem compat_compl_right {A B : Set X}
    (h : A ∩ B = ∅ ∨ A ∩ Bᶜ = ∅ ∨ Aᶜ ∩ B = ∅ ∨ Aᶜ ∩ Bᶜ = ∅) :
    A ∩ Bᶜ = ∅ ∨ A ∩ Bᶜᶜ = ∅ ∨ Aᶜ ∩ Bᶜ = ∅ ∨ Aᶜ ∩ Bᶜᶜ = ∅ := by
  rw [compl_compl]
  tauto

/-- Compatibility does not depend on the side that represents the first split. -/
theorem compat_compl_left {A B : Set X}
    (h : A ∩ B = ∅ ∨ A ∩ Bᶜ = ∅ ∨ Aᶜ ∩ B = ∅ ∨ Aᶜ ∩ Bᶜ = ∅) :
    Aᶜ ∩ B = ∅ ∨ Aᶜ ∩ Bᶜ = ∅ ∨ Aᶜᶜ ∩ B = ∅ ∨ Aᶜᶜ ∩ Bᶜ = ∅ :=
  compat_symm (compat_compl_right (compat_symm h))

/-- A trivial split `{x} | X ∖ {x}` is compatible with every split. -/
theorem compat_singleton (x : X) (B : Set X) :
    {x} ∩ B = ∅ ∨ {x} ∩ Bᶜ = ∅ ∨ ({x} : Set X)ᶜ ∩ B = ∅ ∨ ({x} : Set X)ᶜ ∩ Bᶜ = ∅ := by
  by_cases hx : x ∈ B
  · exact Or.inr (Or.inl (Set.singleton_inter_eq_empty.2 fun h => h hx))
  · exact Or.inl (Set.singleton_inter_eq_empty.2 hx)

/-- A split compatible with every split of a pairwise compatible system extends it. -/
theorem pairwiseCompatible_insert_compl {F : Set (Set X)} (hF : PairwiseCompatible F) {A : Set X}
    (hA : ∀ B ∈ F, A ∩ B = ∅ ∨ A ∩ Bᶜ = ∅ ∨ Aᶜ ∩ B = ∅ ∨ Aᶜ ∩ Bᶜ = ∅) :
    PairwiseCompatible (insert A (insert Aᶜ F)) := by
  have hA' : ∀ B ∈ F, Aᶜ ∩ B = ∅ ∨ Aᶜ ∩ Bᶜ = ∅ ∨ Aᶜᶜ ∩ B = ∅ ∨ Aᶜᶜ ∩ Bᶜ = ∅ :=
    fun B hB => compat_compl_left (hA B hB)
  rintro C (rfl | rfl | hC) D (rfl | rfl | hD)
  · simp
  · simp
  · exact hA D hD
  · simp
  · simp
  · exact hA' D hD
  · exact compat_symm (hA C hC)
  · exact compat_symm (hA' C hC)
  · exact hF C hC D hD

/-- The trivial splits `{x} | X ∖ {x}` extend a split system of at least two taxa. -/
theorem isSplitSystem_union_singletons [Nontrivial X] {F : Set (Set X)} (hF : IsSplitSystem F) :
    IsSplitSystem (F ∪ {A | ∃ x, A = {x} ∨ A = {x}ᶜ}) := by
  rintro A (hA | ⟨x, rfl | rfl⟩)
  · obtain ⟨h₁, h₂, h₃⟩ := hF A hA
    exact ⟨h₁, h₂, Or.inl h₃⟩
  · obtain ⟨y, hy⟩ := exists_ne x
    exact ⟨Set.singleton_nonempty x, ⟨y, hy⟩, Or.inr ⟨x, Or.inr rfl⟩⟩
  · obtain ⟨y, hy⟩ := exists_ne x
    refine ⟨⟨y, hy⟩, ?_, Or.inr ⟨x, Or.inl (compl_compl _)⟩⟩
    rw [compl_compl]
    exact Set.singleton_nonempty x

/-- The trivial splits `{x} | X ∖ {x}` extend a pairwise compatible system. -/
theorem pairwiseCompatible_union_singletons {F : Set (Set X)} (hF : PairwiseCompatible F) :
    PairwiseCompatible (F ∪ {A | ∃ x, A = {x} ∨ A = {x}ᶜ}) := by
  have key : ∀ {C : Set X}, (∃ x, C = {x} ∨ C = {x}ᶜ) → ∀ B : Set X,
      (C ∩ B = ∅ ∨ C ∩ Bᶜ = ∅ ∨ Cᶜ ∩ B = ∅ ∨ Cᶜ ∩ Bᶜ = ∅) ∧
        (B ∩ C = ∅ ∨ B ∩ Cᶜ = ∅ ∨ Bᶜ ∩ C = ∅ ∨ Bᶜ ∩ Cᶜ = ∅) := by
    rintro C ⟨x, rfl | rfl⟩ B
    · exact ⟨compat_singleton x B, compat_symm (compat_singleton x B)⟩
    · exact ⟨compat_compl_left (compat_singleton x B),
        compat_symm (compat_compl_left (compat_singleton x B))⟩
  rintro A (hA | hA) B (hB | hB)
  · exact hF A hA B hB
  · exact (key hB A).2
  · exact (key hA B).1
  · exact (key hA B).1

/-! ### The tree of a maximal compatible system

Rooted at the taxon `x₀`, the splits of a system `M` are the sides avoiding `x₀`, the nodes of a
tree (`Phylogenetics.SplitsEquivalence.lamGraph`) whose edges join each side to the least side
above it. -/

section Lam

variable {M : Set (Set X)} {x₀ : X}

omit [Fintype V] in
/-- A node other than the root is a side avoiding `x₀`. -/
theorem lamNode_mem {a : LamNode (rootedSides M x₀)} (ha : a ≠ lamRoot _) :
    a.1 ∈ M ∧ x₀ ∉ a.1 := by
  rcases a with ⟨A, hA | rfl⟩
  · exact hA
  · exact absurd rfl ha

omit [Fintype V] in
/-- Two children of a node are disjoint. -/
theorem lam_disjoint_of_covBy {L : Set (Set X)} (hL : IsLaminar L) {a c c' : LamNode L}
    (hc : c ⋖ a) (hc' : c' ⋖ a) (hne : c ≠ c') : Disjoint c.1 c'.1 := by
  rw [Set.disjoint_left]
  intro z hz hz'
  rcases hL.le_or_le hz hz' with h | h
  · exact hc.2 (lt_of_le_of_ne h hne) hc'.1
  · exact hc'.2 (lt_of_le_of_ne h (Ne.symm hne)) hc.1

variable [Fintype X]

omit [Fintype V] [Fintype X] in
/-- With the trivial splits, the root has a single child, the side `X ∖ {x₀}`. -/
theorem lam_neighborSet_root (hM : IsSplitSystem M) (htriv : ∀ x, ({x} : Set X) ∈ M) :
    ∃ N, (lamGraph (rootedSides M x₀)).neighborSet (lamRoot _) = {N} := by
  let N : LamNode (rootedSides M x₀) :=
    ⟨{x₀}ᶜ, Or.inl ⟨(hM _ (htriv x₀)).2.2, fun h => h (Set.mem_singleton x₀)⟩⟩
  have hNr : N ≠ lamRoot _ := fun h => by
    have : x₀ ∈ N.1 := by rw [h]; exact Set.mem_univ x₀
    exact this (Set.mem_singleton x₀)
  have hlt : N < lamRoot _ := lt_of_le_of_ne (le_lamRoot N) hNr
  have hle : ∀ b : LamNode (rootedSides M x₀), b ≠ lamRoot _ → b ≤ N := fun b hb =>
    Subtype.coe_le_coe.1 fun z hz hz' => (lamNode_mem hb).2 (Set.mem_singleton_iff.1 hz' ▸ hz)
  refine ⟨N, Set.ext fun b => ?_⟩
  simp only [SimpleGraph.mem_neighborSet, lamGraph_adj, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · exact absurd h.1 (le_lamRoot b).not_gt
    · rcases (hle b h.1.ne).eq_or_lt with hbN | hbN
      · exact hbN
      · exact absurd hlt (h.2 hbN)
  · rintro rfl
    exact Or.inr ⟨hlt, fun d hNd hdr => hNd.not_ge (hle d hdr.ne)⟩

omit [Fintype V] in
/-- A node that is a single taxon, other than the root, has no child: its only neighbour is its
parent. -/
theorem lam_neighborSet_singleton {L : Set (Set X)} (hL : IsLaminar L) {a : LamNode L}
    (ha : a ≠ lamRoot L) {y : X} (hy : a.1 = {y}) : ∃ p, (lamGraph L).neighborSet a = {p} := by
  have : Nonempty X := ⟨y⟩
  obtain ⟨p, hp⟩ := exists_covBy_of_ne_root ha
  refine ⟨p, Set.ext fun b => ?_⟩
  simp only [SimpleGraph.mem_neighborSet, lamGraph_adj, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · exact hL.covBy_unique h hp
    · exfalso
      have hsub : b.1 ⊆ {y} := by
        rw [← hy]
        exact Subtype.coe_le_coe.2 h.1.le
      have := (hL.node_nonempty b).subset_singleton_iff.1 hsub
      exact h.1.ne (Subtype.ext (this.trans hy.symm))
  · rintro rfl
    exact Or.inl hp

omit [Fintype V] in
/-- With the trivial splits, a node that is neither the root nor a single taxon has two children
at least. -/
theorem lam_exists_two_children (hM : IsSplitSystem M) (htriv : ∀ x, ({x} : Set X) ∈ M)
    {a : LamNode (rootedSides M x₀)} (ha : a ≠ lamRoot _) (hs : ∀ y, a.1 ≠ {y}) :
    ∃ c₁ c₂, c₁ ⋖ a ∧ c₂ ⋖ a ∧ c₁ ≠ c₂ := by
  have hx₀a := (lamNode_mem ha).2
  have hsing : ∀ x ∈ a.1, ∃ c, c ⋖ a ∧ x ∈ c.1 := by
    intro x hx
    let s : LamNode (rootedSides M x₀) :=
      ⟨{x}, Or.inl ⟨htriv x, fun h => hx₀a (by obtain rfl := Set.mem_singleton_iff.1 h; exact hx)⟩⟩
    have hsa : s < a := lt_of_le_of_ne (Subtype.coe_le_coe.1 (Set.singleton_subset_iff.2 hx))
      fun h => hs x (congrArg Subtype.val h).symm
    obtain ⟨c, hsc, hca⟩ := exists_le_covBy_of_lt hsa
    exact ⟨c, hca, mem_of_le hsc (Set.mem_singleton x)⟩
  obtain ⟨x, hx⟩ := (hM _ (lamNode_mem ha).1).1
  obtain ⟨c₁, hc₁, hxc₁⟩ := hsing x hx
  obtain ⟨y, hy, hyc₁⟩ : ∃ y ∈ a.1, y ∉ c₁.1 := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    exact hc₁.lt.not_ge (Subtype.coe_le_coe.1 hall)
  obtain ⟨c₂, hc₂, hyc₂⟩ := hsing y hy
  exact ⟨c₁, c₂, hc₁, hc₂, fun h => hyc₁ (h ▸ hyc₂)⟩

omit [Fintype V] in
/-- In the tree of a maximal compatible system, a node other than the root has two children at
most: the union of two children would be a split compatible with every other. -/
theorem lam_eq_of_covBy (hM : IsSplitSystem M) (hMc : PairwiseCompatible M)
    (hmax : ∀ A : Set X, A.Nonempty → Aᶜ.Nonempty →
      (∀ B ∈ M, A ∩ B = ∅ ∨ A ∩ Bᶜ = ∅ ∨ Aᶜ ∩ B = ∅ ∨ Aᶜ ∩ Bᶜ = ∅) → A ∈ M)
    {a c₁ c₂ c : LamNode (rootedSides M x₀)} (ha : a ≠ lamRoot _) (h₁ : c₁ ⋖ a) (h₂ : c₂ ⋖ a)
    (h₁₂ : c₁ ≠ c₂) (hc : c ⋖ a) : c = c₁ ∨ c = c₂ := by
  have : Nonempty X := ⟨x₀⟩
  have hL := rootedSides_isLaminar hM hMc x₀
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨hne₁, hne₂⟩ := hne
  have hr : ∀ {d : LamNode (rootedSides M x₀)}, d ⋖ a → d ≠ lamRoot _ := fun hd h =>
    (h ▸ hd.lt).not_ge (le_lamRoot a)
  have k₁₂ := lam_disjoint_of_covBy hL h₁ h₂ h₁₂
  have k₁ := lam_disjoint_of_covBy hL hc h₁ hne₁
  have k₂ := lam_disjoint_of_covBy hL hc h₂ hne₂
  set A := c₁.1 ∪ c₂.1 with hA
  have hAa : A ⊆ a.1 :=
    Set.union_subset (Subtype.coe_le_coe.2 h₁.le) (Subtype.coe_le_coe.2 h₂.le)
  have hx₀A : x₀ ∉ A := by
    rintro (h | h)
    · exact (lamNode_mem (hr h₁)).2 h
    · exact (lamNode_mem (hr h₂)).2 h
  -- `A` is compatible with every side avoiding `x₀`, hence with every split
  have key : ∀ B ∈ M, x₀ ∉ B → A ∩ B = ∅ ∨ A ∩ Bᶜ = ∅ ∨ Aᶜ ∩ B = ∅ ∨ Aᶜ ∩ Bᶜ = ∅ := by
    intro B hB hx₀B
    let nB : LamNode (rootedSides M x₀) := ⟨B, Or.inl ⟨hB, hx₀B⟩⟩
    have hsubB : A ⊆ B → A ∩ Bᶜ = ∅ := fun h =>
      Set.eq_empty_iff_forall_notMem.2 fun z hz => hz.2 (h hz.1)
    rcases hL.comparable B ⟨hB, hx₀B⟩ a.1 (lamNode_mem ha) with hd | hd | hd
    · exact Or.inl (Set.disjoint_iff_inter_eq_empty.1 (hd.symm.mono_left hAa))
    · rcases (show nB ≤ a from Subtype.coe_le_coe.1 hd).eq_or_lt with heq | hlt
      · exact Or.inr (Or.inl (hsubB (hAa.trans (congrArg Subtype.val heq).symm.subset)))
      · obtain ⟨d, hBd, hda⟩ := exists_le_covBy_of_lt hlt
        have hBd' : B ⊆ d.1 := Subtype.coe_le_coe.2 hBd
        by_cases hd₁ : d = c₁
        · subst hd₁
          exact Or.inr (Or.inr (Or.inl (Set.eq_empty_iff_forall_notMem.2 fun z hz =>
            hz.1 (Or.inl (hBd' hz.2)))))
        by_cases hd₂ : d = c₂
        · subst hd₂
          exact Or.inr (Or.inr (Or.inl (Set.eq_empty_iff_forall_notMem.2 fun z hz =>
            hz.1 (Or.inr (hBd' hz.2)))))
        have l₁ := lam_disjoint_of_covBy hL hda h₁ hd₁
        have l₂ := lam_disjoint_of_covBy hL hda h₂ hd₂
        refine Or.inl (Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_)
        rcases hz.1 with h | h
        · exact Set.disjoint_left.1 l₁ (hBd' hz.2) h
        · exact Set.disjoint_left.1 l₂ (hBd' hz.2) h
    · exact Or.inr (Or.inl (hsubB (hAa.trans hd)))
  have hAM : A ∈ M := by
    refine hmax A ((hL.node_nonempty c₁).mono Set.subset_union_left) ⟨x₀, hx₀A⟩ fun B hB => ?_
    by_cases hx₀B : x₀ ∈ B
    · have h := key Bᶜ (hM B hB).2.2 fun h => h hx₀B
      rw [compl_compl] at h
      tauto
    · exact key B hB hx₀B
  let nA : LamNode (rootedSides M x₀) := ⟨A, Or.inl ⟨hAM, hx₀A⟩⟩
  have hc₁A : c₁ < nA := by
    refine lt_of_le_of_ne (Subtype.coe_le_coe.1 Set.subset_union_left) fun h => ?_
    obtain ⟨z, hz⟩ := hL.node_nonempty c₂
    have hz' : z ∈ c₁.1 := by
      rw [congrArg Subtype.val h]
      exact Or.inr hz
    exact Set.disjoint_left.1 k₁₂ hz' hz
  have hAa' : nA < a := by
    refine lt_of_le_of_ne (Subtype.coe_le_coe.1 hAa) fun h => ?_
    obtain ⟨z, hz⟩ := hL.node_nonempty c
    have hz' : z ∈ A := by
      rw [show A = a.1 from congrArg Subtype.val h]
      exact Subtype.coe_le_coe.2 hc.le hz
    rcases hz' with h' | h'
    · exact Set.disjoint_left.1 k₁ hz h'
    · exact Set.disjoint_left.1 k₂ hz h'
  exact h₁.2 hc₁A hAa'

omit [Fintype V] in
/-- The tree of a maximal compatible system that contains the trivial splits is binary: its
labels are its leaves, one for each taxon, and its other nodes have three neighbours. -/
theorem lam_isBinary (hM : IsSplitSystem M) (hMc : PairwiseCompatible M)
    (htriv : ∀ x, ({x} : Set X) ∈ M)
    (hmax : ∀ A : Set X, A.Nonempty → Aᶜ.Nonempty →
      (∀ B ∈ M, A ∩ B = ∅ ∨ A ∩ Bᶜ = ∅ ∨ Aᶜ ∩ B = ∅ ∨ Aᶜ ∩ Bᶜ = ∅) → A ∈ M) (x₀ : X) :
    Function.Injective (rootedSides_isLaminar hM hMc x₀).label ∧
      ∀ v, (v ∈ Set.range (rootedSides_isLaminar hM hMc x₀).label ↔
          ((lamGraph (rootedSides M x₀)).neighborSet v).ncard = 1) ∧
        (v ∉ Set.range (rootedSides_isLaminar hM hMc x₀).label →
          ((lamGraph (rootedSides M x₀)).neighborSet v).ncard = 3) := by
  have : Nonempty X := ⟨x₀⟩
  set hL := rootedSides_isLaminar hM hMc x₀ with hhL
  have hlab₀ : hL.label x₀ = lamRoot _ := by
    by_contra h
    exact (lamNode_mem h).2 (hL.mem_label x₀)
  have hlab : ∀ y (v : LamNode (rootedSides M x₀)), v.1 = {y} → hL.label y = v := by
    intro y v hv
    have hle : hL.label y ≤ v := hL.label_le_iff.2 (by rw [hv]; exact Set.mem_singleton y)
    have hsub : (hL.label y).1 ⊆ {y} := hv ▸ Subtype.coe_le_coe.2 hle
    exact Subtype.ext (((hL.node_nonempty _).subset_singleton_iff.1 hsub).trans hv.symm)
  have hlabs : ∀ y, y ≠ x₀ → (hL.label y).1 = {y} := by
    intro y hy
    have := hlab y ⟨{y}, Or.inl ⟨htriv y, fun h => hy (Set.mem_singleton_iff.1 h).symm⟩⟩ rfl
    rw [this]
  have hrange : ∀ v, v ∈ Set.range hL.label ↔ v = lamRoot _ ∨ ∃ y, v.1 = {y} := by
    intro v
    constructor
    · rintro ⟨y, rfl⟩
      by_cases hy : y = x₀
      · subst hy
        exact Or.inl hlab₀
      · exact Or.inr ⟨y, hlabs y hy⟩
    · rintro (rfl | ⟨y, hy⟩)
      · exact ⟨x₀, hlab₀⟩
      · exact ⟨y, hlab y v hy⟩
  have hdeg₁ : ∀ v, (v = lamRoot _ ∨ ∃ y, v.1 = {y}) →
      ((lamGraph (rootedSides M x₀)).neighborSet v).ncard = 1 := by
    intro v hv
    by_cases hr : v = lamRoot _
    · subst hr
      obtain ⟨N, hN⟩ := lam_neighborSet_root (x₀ := x₀) hM htriv
      rw [hN, Set.ncard_singleton]
    · obtain ⟨y, hy⟩ := hv.resolve_left hr
      obtain ⟨p, hp⟩ := lam_neighborSet_singleton hL hr hy
      rw [hp, Set.ncard_singleton]
  have hdeg₃ : ∀ v, v ≠ lamRoot _ → (∀ y, v.1 ≠ {y}) →
      ((lamGraph (rootedSides M x₀)).neighborSet v).ncard = 3 := by
    intro v hr hs
    obtain ⟨p, hp⟩ := exists_covBy_of_ne_root hr
    obtain ⟨c₁, c₂, h₁, h₂, h₁₂⟩ := lam_exists_two_children hM htriv hr hs
    refine Set.ncard_eq_three.2 ⟨p, c₁, c₂, fun h => lt_asymm h₁.lt (h ▸ hp.lt),
      fun h => lt_asymm h₂.lt (h ▸ hp.lt), h₁₂, Set.ext fun b => ?_⟩
    simp only [SimpleGraph.mem_neighborSet, lamGraph_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl (hL.covBy_unique h hp)
      · exact Or.inr (lam_eq_of_covBy hM hMc hmax hr h₁ h₂ h₁₂ h)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl hp
      · exact Or.inr h₁
      · exact Or.inr h₂
  have hinj : Function.Injective hL.label := by
    have key : ∀ x y, hL.label x = hL.label y → y ≠ x₀ → x = y := fun x y h hy => by
      have := hL.mem_label x
      rw [h, hlabs y hy] at this
      exact this
    intro x y h
    by_cases hy : y = x₀
    · by_cases hx : x = x₀
      · rw [hx, hy]
      · exact (key y x h.symm hx).symm
    · exact key x y h hy
  refine ⟨hinj, fun v => ⟨?_, fun hv => ?_⟩⟩
  · rw [hrange]
    refine ⟨hdeg₁ v, fun h1 => ?_⟩
    by_contra hn
    simp only [not_or, not_exists] at hn
    have := hdeg₃ v hn.1 hn.2
    omega
  · rw [hrange] at hv
    simp only [not_or, not_exists] at hv
    exact hdeg₃ v hv.1 hv.2

end Lam

omit [Fintype V] in
/-- A pairwise compatible system of splits of at least two taxa is contained in the splits of a
binary phylogenetic tree. -/
theorem exists_binaryPhyloTree [Fintype X] [Nontrivial X] {F : Set (Set X)}
    (hF : IsSplitSystem F) (hc : PairwiseCompatible F) :
    ∃ (k : ℕ) (T' : SimpleGraph (Fin k)) (φ' : X → Fin k), IsBinaryPhyloTree T' φ' ∧
      F ⊆ splitSides T' φ' := by
  obtain ⟨M, hFM, hM⟩ := Finite.exists_le_maximal
    (p := fun M : Set (Set X) => IsSplitSystem M ∧ PairwiseCompatible M)
    ⟨isSplitSystem_union_singletons hF, pairwiseCompatible_union_singletons hc⟩
  obtain ⟨hMs, hMc⟩ := hM.1
  have htriv : ∀ x, ({x} : Set X) ∈ M := fun x => hFM (Set.mem_union_right _ ⟨x, Or.inl rfl⟩)
  have hmax : ∀ A : Set X, A.Nonempty → Aᶜ.Nonempty →
      (∀ B ∈ M, A ∩ B = ∅ ∨ A ∩ Bᶜ = ∅ ∨ Aᶜ ∩ B = ∅ ∨ Aᶜ ∩ Bᶜ = ∅) → A ∈ M := by
    intro A hA hAc hAB
    refine hM.2 ⟨?_, pairwiseCompatible_insert_compl hMc hAB⟩
      (fun B hB => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hB)) (Set.mem_insert A _)
    rintro B (rfl | rfl | hB)
    · exact ⟨hA, hAc, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
    · refine ⟨hAc, by rwa [compl_compl], ?_⟩
      rw [compl_compl]
      exact Set.mem_insert _ _
    · obtain ⟨h₁, h₂, h₃⟩ := hMs B hB
      exact ⟨h₁, h₂, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h₃)⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨hinj, hdeg⟩ := lam_isBinary hMs hMc htriv hmax x₀
  obtain ⟨n, T', ⟨f⟩⟩ :=
    Phylogenetics.SplitsEquivalence.exists_iso_fin (lamGraph (rootedSides M x₀))
  set ψ := (rootedSides_isLaminar hMs hMc x₀).label with hψ
  have hrange : ∀ v, v ∈ Set.range (f ∘ ψ) ↔ f.symm v ∈ Set.range ψ := fun v =>
    ⟨fun ⟨x, hx⟩ => ⟨x, by rw [← hx]; simp⟩, fun ⟨x, hx⟩ => ⟨x, by simp [hx]⟩⟩
  have hncard : ∀ v, T'.degree v =
      ((lamGraph (rootedSides M x₀)).neighborSet (f.symm v)).ncard := fun v => by
    rw [← SimpleGraph.ncard_neighborSet,
      ← Phylogenetics.SplitsEquivalence.ncard_neighborSet_iso f (f.symm v),
      RelIso.apply_symm_apply]
  refine ⟨n, T', f ∘ ψ, ⟨⟨f.isTree_iff.1
    (Phylogenetics.SplitsEquivalence.lamGraph_isTree (rootedSides_isLaminar hMs hMc x₀)),
    f.injective.comp hinj, fun v => ?_⟩, fun v hv => ?_⟩, ?_⟩
  · rw [hrange, hncard]
    exact (hdeg _).1
  · rw [hncard]
    exact (hdeg _).2 (by rwa [hrange] at hv)
  · intro A hA
    change A ∈ Phylogenetics.SplitsEquivalence.splitSides T' (f ∘ ψ)
    rw [Phylogenetics.SplitsEquivalence.splitSides_map f, hψ,
      Phylogenetics.SplitsEquivalence.lam_splitSides hMs hMc x₀]
    exact hFM (Or.inl hA)

end Layer2017
