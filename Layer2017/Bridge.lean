module

public import Layer2017.Tree.Refinement
public import Phylogenetics.Tree.Metric
public import Phylogenetics.Tree.Splits

/-!
# Bridges to the root library

The paper's trees are graphs with all their nodes; `Phylogenetics` represents a tree also as an
`X`-tree (`Phylogenetics.SplitsEquivalence`) and as the family of the sides of its splits, with the
tree metric `Phylogenetics.treeMetric`.

* `edgeSide_eq`, `splitSides_eq`: the Challenge's splits are the library's.
* `IsPhyloTree.isXTree`: a phylogenetic tree with no node of degree two is an `X`-tree.
* `splitFamily T φ`, `splitWeight T φ w`: the sides of the splits of `T`, as finite sets of taxa, and
  the length of each split, the total length of the edges that induce it.
* `isSplitFamily_splitFamily`: they form a split family, so an unrooted tree
  (`isUnrootedTree_splitFamily`).
* `splitWeight_pos`, `splitWeight_compl`: with positive edge lengths, a split has a positive
  length, the same on its two sides.
* `treeDist_eq_treeMetric`: the tree distance between two taxa is the library's tree metric of the
  splits.
* `splitFamily_eq_of_treeDist_eq` (`sec3:determine`): the distances between the taxa determine the
  splits of the tree and their lengths.
-/

@[expose] public noncomputable section

namespace Layer2017

open Finset Layer2017Challenge
open scoped Classical

variable {V X : Type*} [Fintype V] [Fintype X] {T : SimpleGraph V} {φ : X → V}

omit [Fintype V] [Fintype X] in
theorem edgeSide_eq (T : SimpleGraph V) (φ : X → V) (e : Sym2 V) (x : X) :
    edgeSide T φ e x = Phylogenetics.SplitsEquivalence.edgeSide T φ e x := rfl

omit [Fintype V] [Fintype X] in
theorem splitSides_eq (T : SimpleGraph V) (φ : X → V) :
    splitSides T φ = Phylogenetics.SplitsEquivalence.splitSides T φ := rfl

omit [Fintype X] in
/-- A phylogenetic tree on a nonempty set of taxa with no node of degree two is an `X`-tree of the
library. -/
theorem IsPhyloTree.isXTree [Nonempty X] (hT : IsPhyloTree T φ) (h2 : ∀ v, T.degree v ≠ 2) :
    Phylogenetics.SplitsEquivalence.IsXTree T φ := by
  refine ⟨hT.1, fun v hv => ?_⟩
  rw [SimpleGraph.ncard_neighborSet] at hv
  have h0 : T.degree v ≠ 0 := by
    intro h0
    obtain ⟨x⟩ := ‹Nonempty X›
    have hx : T.degree (φ x) = 1 := (hT.2.2 _).1 ⟨x, rfl⟩
    have hne : v ≠ φ x := fun h => by rw [← h, h0] at hx; exact absurd hx (by decide)
    obtain ⟨n, hn, -⟩ :=
      Phylogenetics.SplitsEquivalence.exists_adj_reachable_deleteEdges hT.1.1 hne
    have hpos : 0 < (T.neighborSet v).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨n, hn⟩
    rw [SimpleGraph.ncard_neighborSet] at hpos
    omega
  exact (hT.2.2 v).2 (by have := h2 v; omega)

/-- The sides of the splits of `T`, as finite sets of taxa. -/
def splitFamily (T : SimpleGraph V) (φ : X → V) : Finset (Finset X) :=
  univ.filter fun A => (A : Set X) ∈ splitSides T φ

/-- The length of the split with side `A`: the total length of the edges whose deletion induces
it. -/
def splitWeight (T : SimpleGraph V) (φ : X → V) (w : Sym2 V → ℝ) (A : Finset X) : ℝ :=
  ∑ e ∈ T.edgeFinset with (∃ x, (A : Set X) = edgeSide T φ e x), w e

/-- The sides of the splits of a phylogenetic tree form a split family. -/
theorem isSplitFamily_splitFamily (hT : IsPhyloTree T φ) :
    Phylogenetics.IsSplitFamily (splitFamily T φ) := by
  have hS := IsPhyloTree.isSplitSystem hT
  have hC := pairwiseCompatible_splitSides (φ := φ) hT.1
  have hmem : ∀ A : Finset X, A ∈ splitFamily T φ ↔ (A : Set X) ∈ splitSides T φ := fun A => by
    simp [splitFamily]
  have hempty : ∀ {s : Set X} {z : X}, s = ∅ → z ∉ s := fun h => h ▸ Set.notMem_empty _
  refine ⟨fun A hA => ?_, fun A hA => ?_, fun A hA => ?_, fun x => ?_, fun A hA B hB => ?_⟩
  · rw [hmem] at hA
    exact Finset.coe_nonempty.1 (hS _ hA).1
  · rw [hmem] at hA
    rw [← Finset.coe_nonempty, Finset.coe_compl]
    exact (hS _ hA).2.1
  · rw [hmem] at hA ⊢
    rw [Finset.coe_compl]
    exact (hS _ hA).2.2
  · rw [hmem, Finset.coe_singleton]
    exact IsPhyloTree.singleton_mem_splitSides hT x
  · rw [hmem] at hA hB
    rcases hC _ hA _ hB with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl (Finset.disjoint_left.2 fun z hzA hzB =>
        hempty h ⟨hzA, hzB⟩)))
    · exact Or.inl fun z hz => by
        by_contra hzB
        exact hempty h ⟨hz, hzB⟩
    · exact Or.inr (Or.inl fun z hz => by
        by_contra hzA
        exact hempty h ⟨hzA, hz⟩)
    · refine Or.inr (Or.inr (Or.inr (Finset.eq_univ_iff_forall.2 fun z => ?_)))
      by_contra hz
      rw [Finset.mem_union, not_or] at hz
      exact hempty h ⟨hz.1, hz.2⟩

theorem isUnrootedTree_splitFamily (hT : IsPhyloTree T φ) (hX : 2 ≤ Fintype.card X) :
    Phylogenetics.IsUnrootedTree (splitFamily T φ) :=
  (Phylogenetics.isUnrootedTree_iff hX _).2 (isSplitFamily_splitFamily hT)

/-- The tree distance between two taxa is the library's tree metric of the sides of the splits, each
with its length. -/
theorem treeDist_eq_treeMetric (hT : IsPhyloTree T φ) (w : Sym2 V → ℝ) (x y : X) :
    treeDist T w (φ x) (φ y) = Phylogenetics.treeMetric (splitFamily T φ) (splitWeight T φ w) x y := by
  have hTr := hT.1
  rw [treeDist, Phylogenetics.treeMetric]
  unfold splitWeight
  symm
  refine (Finset.sum_comm' (t' := pathEdges T (φ x) (φ y))
    (s' := fun e => {(edgeSide T φ e x).toFinset}) (f := fun _ e => w e) ?_).trans (by simp)
  intro A e
  simp only [Finset.mem_filter, Finset.mem_singleton, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨⟨-, hx, hy⟩, he, z, hz⟩
    have hx' : x ∈ (A : Set X) := hx
    have hy' : y ∉ (A : Set X) := hy
    rw [hz] at hx' hy'
    refine ⟨?_, (mem_pathEdges_iff hTr).2 ⟨he, fun h => hy' (SimpleGraph.Reachable.trans hx' h)⟩⟩
    rw [← Finset.coe_inj, Set.coe_toFinset, hz]
    exact Phylogenetics.SplitsEquivalence.sideOf_eq_of_reachable hx'
  · rintro ⟨rfl, hp⟩
    obtain ⟨he, hsep⟩ := (mem_pathEdges_iff hTr).1 hp
    refine ⟨⟨?_, ?_, ?_⟩, he, x, Set.coe_toFinset _⟩
    · simp only [splitFamily, Finset.mem_filter, Finset.mem_univ, true_and, Set.coe_toFinset]
      exact ⟨e, he, x, rfl⟩
    · rw [Set.mem_toFinset]
      exact SimpleGraph.Reachable.refl _
    · rw [Set.mem_toFinset]
      exact hsep

/-- With positive edge lengths, a split has a positive length. -/
theorem splitWeight_pos {w : Sym2 V → ℝ} (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    {A : Finset X} (hA : A ∈ splitFamily T φ) : 0 < splitWeight T φ w A := by
  have hA' : (A : Set X) ∈ splitSides T φ := by simpa [splitFamily] using hA
  obtain ⟨e, he, x, hx⟩ := hA'
  refine Finset.sum_pos (fun e' he' => hw e' ?_) ⟨e, ?_⟩
  · exact SimpleGraph.mem_edgeFinset.1 (Finset.mem_filter.1 he').1
  · exact Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 he, x, hx⟩

/-- The two sides of a split have the same length. -/
theorem splitWeight_compl (hT : IsPhyloTree T φ) (w : Sym2 V → ℝ) (A : Finset X) :
    splitWeight T φ w Aᶜ = splitWeight T φ w A := by
  unfold splitWeight
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.coe_compl]
  refine and_congr_right fun he => ⟨fun ⟨z, hz⟩ => ?_, fun ⟨z, hz⟩ => ?_⟩
  · obtain ⟨z', hz'⟩ := IsPhyloTree.exists_compl_edgeSide hT he z
    exact ⟨z', by rw [← hz', ← hz, compl_compl]⟩
  · obtain ⟨z', hz'⟩ := IsPhyloTree.exists_compl_edgeSide hT he z
    exact ⟨z', by rw [← hz', hz]⟩

/-- Section 3 (`sec3:determine`): the distances between the taxa "determine the full tree": two
phylogenetic trees on at least two taxa, with positive edge lengths and the same distances between
the taxa, have the same splits, of the same lengths. The proof is the library's uniqueness theorem
(`Phylogenetics.TreeMetric.eq_of_treeMetric_eq`, which it attributes to Buneman 1971). -/
theorem splitFamily_eq_of_treeDist_eq {V' : Type*} [Fintype V'] {T' : SimpleGraph V'} {φ' : X → V'}
    (hT : IsPhyloTree T φ) (hT' : IsPhyloTree T' φ') (hX : 2 ≤ Fintype.card X)
    {w : Sym2 V → ℝ} {w' : Sym2 V' → ℝ} (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    (hw' : ∀ e ∈ T'.edgeSet, 0 < w' e)
    (h : ∀ x y, treeDist T w (φ x) (φ y) = treeDist T' w' (φ' x) (φ' y)) :
    splitFamily T φ = splitFamily T' φ' ∧
      ∀ A ∈ splitFamily T φ, splitWeight T φ w A = splitWeight T' φ' w' A := by
  have hm : Phylogenetics.treeMetric (splitFamily T φ) (splitWeight T φ w) =
      Phylogenetics.treeMetric (splitFamily T' φ') (splitWeight T' φ' w') := by
    funext x y
    rw [← treeDist_eq_treeMetric hT, ← treeDist_eq_treeMetric hT', h]
  exact Phylogenetics.TreeMetric.eq_of_treeMetric_eq hX (isUnrootedTree_splitFamily hT hX)
    (isUnrootedTree_splitFamily hT' hX)
    (fun A hA => ⟨splitWeight_pos hw hA, splitWeight_compl hT w A⟩)
    (fun A hA => ⟨splitWeight_pos hw' hA, splitWeight_compl hT' w' A⟩) hm

end Layer2017
