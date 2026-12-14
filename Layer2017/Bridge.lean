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
* `treeDist_eq_treeMetric`: the tree distance between two taxa is the library's tree metric of the
  splits.
-/

@[expose] public noncomputable section

namespace Layer2017

open Finset Layer2017Challenge
open scoped Classical

variable {V X : Type*} [Fintype V] [Fintype X] {T : SimpleGraph V} {φ : X → V}

theorem edgeSide_eq (T : SimpleGraph V) (φ : X → V) (e : Sym2 V) (x : X) :
    edgeSide T φ e x = Phylogenetics.SplitsEquivalence.edgeSide T φ e x := rfl

theorem splitSides_eq (T : SimpleGraph V) (φ : X → V) :
    splitSides T φ = Phylogenetics.SplitsEquivalence.splitSides T φ := rfl

/-- A phylogenetic tree with no node of degree two is an `X`-tree of the library. -/
theorem IsPhyloTree.isXTree (hT : IsPhyloTree T φ) (h2 : ∀ v, T.degree v ≠ 2) :
    Phylogenetics.SplitsEquivalence.IsXTree T φ := by
  sorry

/-- The sides of the splits of `T`, as finite sets of taxa. -/
def splitFamily (T : SimpleGraph V) (φ : X → V) : Finset (Finset X) :=
  univ.filter fun A => (A : Set X) ∈ splitSides T φ

/-- The length of the split with side `A`: the total length of the edges whose deletion induces
it. -/
def splitWeight (T : SimpleGraph V) (φ : X → V) (w : Sym2 V → ℝ) (A : Finset X) : ℝ :=
  ∑ e ∈ T.edgeFinset with (∃ x, (A : Set X) = edgeSide T φ e x), w e

/-- The sides of the splits of a phylogenetic tree on at least two taxa form a split family. -/
theorem isSplitFamily_splitFamily (hT : IsPhyloTree T φ) (hX : 2 ≤ Fintype.card X) :
    Phylogenetics.IsSplitFamily (splitFamily T φ) := by
  sorry

theorem isUnrootedTree_splitFamily (hT : IsPhyloTree T φ) (hX : 2 ≤ Fintype.card X) :
    Phylogenetics.IsUnrootedTree (splitFamily T φ) :=
  (Phylogenetics.isUnrootedTree_iff hX _).2 (isSplitFamily_splitFamily hT hX)

/-- The tree distance between two taxa is the library's tree metric of the sides of the splits, each
with its length. -/
theorem treeDist_eq_treeMetric (hT : IsPhyloTree T φ) (w : Sym2 V → ℝ) (x y : X) :
    treeDist T w (φ x) (φ y) = Phylogenetics.treeMetric (splitFamily T φ) (splitWeight T φ w) x y := by
  sorry

end Layer2017
