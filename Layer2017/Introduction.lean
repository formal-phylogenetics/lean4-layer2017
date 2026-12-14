module

public import Layer2017.MDS

/-!
# Section 1: Introduction, and its footnote on de Vienne et al. (2011)

The footnote of the introduction explains the gap in the argument of de Vienne et al. (2011): by
multidimensional scaling theory, a Euclidean embedding with the distances `√d` exists exactly when
`H = −½ F D F` is positive semidefinite; the covariance matrix `Σ` of the diffusion process on a
rooted version of the tree is positive definite, `H` is not, `Σ` depends on the root and `H` does
not, and the correct relationship is `H = F Σ F`. The conclusion adds that no principal component can
be left out without losing information.

* `exists_configuration_iff_posSemidef` (`fn:mds`): a symmetric matrix `D` with zero diagonal is the
  matrix of the squared distances of points of a Euclidean space exactly when `−½ F D F` is positive
  semidefinite.
* `rootCovariance T w ρ φ` (`fn:sigma`): the covariance `Σ` of the diffusion with root `ρ`, the
  length of the path that the paths from the root to two taxa share; `rootCovariance_eq_inner`: it is
  the Gram matrix of `Ψ_ρ`.
* `rootCovariance_posDef` (`fn:sigma-pd`): `Σ` is positive definite.
* `not_posDef_doublyCentered` (`fn:h-not-pd`): `H` is not.
* `rootCovariance_ne` (`fn:sigma-root`): `Σ` depends on the root location; `H` is a function of `D`.
* `doublyCentered_eq` (`fn:h-eq`): `H = F Σ F`.
* `rank_doublyCentered` (`concl:pca`): `H` has rank `n − 1`: every principal component carries
  information.
* `exists_configuration_sqrt` (`intro:config`): the points `Ψ(x_i)` have distances the square roots
  of the tree distances.
-/

@[expose] public noncomputable section

namespace Layer2017

open Finset Layer2017Challenge Matrix
open scoped Classical RealInnerProductSpace

variable {V X : Type*} [Fintype V] [Fintype X] {T : SimpleGraph V} {w : Sym2 V → ℝ}

/-- Footnote 1 (`fn:mds`), by multidimensional scaling theory: a symmetric matrix `D` with zero
diagonal is the matrix of the squared distances between points of a Euclidean space exactly when the
doubly centered matrix `−½ F D F` is positive semidefinite. -/
theorem exists_configuration_iff_posSemidef (D : Matrix X X ℝ) (hD : D.IsSymm)
    (h0 : ∀ x, D x x = 0) :
    (∃ (k : ℕ) (y : X → EuclideanSpace ℝ (Fin k)), ∀ x x', dist (y x) (y x') ^ 2 = D x x') ↔
      (doublyCentered D).PosSemidef := by
  sorry

/-- Footnote 1 (`fn:sigma`): the covariance matrix `Σ` of the diffusion process on the tree rooted at
`ρ`: the covariance of the taxa `x` and `y` is the length of the path that `P_{ρ,x}` and `P_{ρ,y}`
share. -/
def rootCovariance (T : SimpleGraph V) (w : Sym2 V → ℝ) (ρ : V) (φ : X → V) : Matrix X X ℝ :=
  Matrix.of fun x y => ∑ e ∈ pathEdges T ρ (φ x) ∩ pathEdges T ρ (φ y), w e

/-- `Σ` is the Gram matrix of the square root embedding with base node the root. -/
theorem rootCovariance_eq_inner (hw : ∀ e ∈ T.edgeSet, 0 < w e) (ρ : V) (φ : X → V) (x y : X) :
    rootCovariance T w ρ φ x y = ⟪sqrtEmbedding T w ρ (φ x), sqrtEmbedding T w ρ (φ y)⟫ := by
  sorry

/-- Footnote 1 (`fn:sigma-pd`): the covariance matrix `Σ` of the diffusion process on a rooted
version of the tree, with its root `ρ` not a taxon, is positive definite. -/
theorem rootCovariance_posDef {φ : X → V} (hT : IsPhyloTree T φ) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    {ρ : V} (hρ : ρ ∉ Set.range φ) : (rootCovariance T w ρ φ).PosDef := by
  sorry

/-- Footnote 1 (`fn:h-not-pd`): `H` is not positive definite. -/
theorem not_posDef_doublyCentered [Nonempty X] (D : Matrix X X ℝ) : ¬ (doublyCentered D).PosDef := by
  sorry

/-- The quartet tree of Figure 2: the taxa `0`, `1`, `2`, `3`, with `0` and `1` joined at the node
`4`, `2` and `3` at the node `5`, and the edge between `4` and `5`. -/
def quartet : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet {s(0, 4), s(1, 4), s(2, 5), s(3, 5), s(4, 5)}

/-- Footnote 1 (`fn:sigma-root`): `Σ` depends on the root location. On the quartet tree with unit
edge lengths, the covariance of the taxa `0` and `1` is `0` with the root at `4` and `1` with the
root at `5`. The matrix `H` is a function of `D` alone. -/
theorem rootCovariance_ne :
    rootCovariance quartet (fun _ => 1) 4 (Fin.castLE (by decide : 4 ≤ 6)) 0 1 = 0 ∧
      rootCovariance quartet (fun _ => 1) 5 (Fin.castLE (by decide : 4 ≤ 6)) 0 1 = 1 := by
  sorry

/-- Footnote 1 (`fn:h-eq`): the correct relationship `H = F Σ F`, for any root. -/
theorem doublyCentered_eq (hT : T.IsTree) (w : Sym2 V → ℝ) (ρ : V) (φ : X → V) :
    doublyCentered (distMatrix T w φ) =
      centering X * rootCovariance T w ρ φ * centering X := by
  sorry

/-- Conclusion (`concl:pca`), by Theorem 2: `H` has rank `n − 1`, so that focusing on only some of
its principal components always loses information. -/
theorem rank_doublyCentered (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) {φ : X → V}
    (hφ : Function.Injective φ) [Nonempty X] :
    (doublyCentered (distMatrix T w φ)).rank = Fintype.card X - 1 := by
  sorry

/-- Introduction (`intro:config`): the points `Ψ(x_i)` of the taxa have distances exactly the square
roots of the tree distances between the taxa. -/
theorem exists_configuration_sqrt (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (φ : X → V) :
    ∃ P : X → EuclideanSpace ℝ T.edgeSet, ∀ x y, dist (P x) (P y) = √(treeDist T w (φ x) (φ y)) := by
  sorry

end Layer2017
