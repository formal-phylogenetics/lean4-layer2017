module

public import Layer2017.Features
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Section 4: Point configuration from distance data

Classical multidimensional scaling of the matrix `D` of the tree distances between the taxa: the
doubly centered matrix `H = −½ F D F` is positive semidefinite, factors as `H = XᵀX` with `X` an
`(n−1) × n` matrix, determined up to an orthogonal matrix, whose columns realize the configuration
and have centroid `0`; a small enough perturbation of `D` keeps `H` positive semidefinite.

* `distMatrix T w φ`: the matrix of the tree distances `d(x, y)` between the taxa.
* `doublyCentered_posSemidef` (`sec4:psd`): `H` is positive semidefinite (and symmetric).
* `exists_factorization` (`sec4:factor`): `H = XᵀX` with `X` a real `(n−1) × n` matrix.
* `gram_orthogonal_mul`, `exists_orthogonal_of_gram_eq` (`sec4:unique-Q`): `X` is determined up to
  multiplication on the left by an orthogonal matrix `Q`, since `(QX)ᵀ(QX) = XᵀX`.
* `dist_columns` (`sec4:columns`): the columns of `X` realize the configuration.
* `sum_columns` (`sec4:centroid`): their centroid is `0`.
* `dist_columns_orthogonal_mul` (`sec4:rotation`): multiplying by `Q` preserves the distances.
* `exists_posSemidef_of_near` (`sec4:perturb`): if the errors of an estimate `D̂` are small enough,
  `Ĥ = −½ F D̂ F` is positive semidefinite and the factorization still exists.
* `dist_columns_sq` (`sec4:approx`): the columns of the factor then realize the squared distances
  `D̂`, which approximate the tree distances: the configuration approximates the true one.
-/

@[expose] public noncomputable section

namespace Layer2017

open Finset Layer2017Challenge Matrix
open scoped Classical RealInnerProductSpace

variable {V X : Type*} [Fintype V] [Fintype X] {T : SimpleGraph V} {w : Sym2 V → ℝ}

/-- The matrix `D` of the tree distances between the taxa. -/
def distMatrix (T : SimpleGraph V) (w : Sym2 V → ℝ) (φ : X → V) : Matrix X X ℝ :=
  Matrix.of fun x y => treeDist T w (φ x) (φ y)

/-- The column `x` of a matrix, as a point of Euclidean space. -/
def column {k : Type*} [Fintype k] (M : Matrix k X ℝ) (x : X) : EuclideanSpace ℝ k :=
  WithLp.toLp 2 fun i => M i x

/-- Section 4 (`sec4:psd`): the doubly centered matrix `H = −½ F D F` of the tree distances between
the taxa is positive semidefinite and symmetric. -/
theorem doublyCentered_posSemidef (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (φ : X → V) :
    (doublyCentered (distMatrix T w φ)).PosSemidef := by
  sorry

/-- Section 4 (`sec4:factor`): `H = XᵀX` for a real `(n−1) × n` matrix `X`. -/
theorem exists_factorization (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (φ : X → V) :
    ∃ M : Matrix (Fin (Fintype.card X - 1)) X ℝ, doublyCentered (distMatrix T w φ) = Mᵀ * M := by
  sorry

/-- Section 4 (`sec4:unique-Q`): `(QX)ᵀ(QX) = XᵀX` for an orthogonal matrix `Q`. -/
theorem gram_orthogonal_mul {k : Type*} [Fintype k] [DecidableEq k] (M : Matrix k X ℝ)
    {Q : Matrix k k ℝ} (hQ : Q ∈ orthogonalGroup k ℝ) : (Q * M)ᵀ * (Q * M) = Mᵀ * M := by
  sorry

/-- Section 4 (`sec4:unique-Q`): `X` is determined by `XᵀX` up to multiplication on the left by an
orthogonal matrix. -/
theorem exists_orthogonal_of_gram_eq {k : ℕ} {M M' : Matrix (Fin k) X ℝ} (h : Mᵀ * M = M'ᵀ * M') :
    ∃ Q ∈ orthogonalGroup (Fin k) ℝ, M' = Q * M := by
  sorry

/-- Section 4 (`sec4:columns`): the columns of a factor `X` of `H` give points realizing the point
configuration of the taxa: their distances are the square roots of the tree distances. -/
theorem dist_columns (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (φ : X → V)
    {k : Type*} [Fintype k] {M : Matrix k X ℝ} (hM : doublyCentered (distMatrix T w φ) = Mᵀ * M)
    (x y : X) : dist (column M x) (column M y) = √(treeDist T w (φ x) (φ y)) := by
  sorry

/-- Section 4 (`sec4:centroid`): the points produced by the procedure have centroid `0`. -/
theorem sum_columns {k : Type*} [Fintype k] (D : Matrix X X ℝ) {M : Matrix k X ℝ}
    (hM : doublyCentered D = Mᵀ * M) : ∑ x, column M x = 0 := by
  sorry

/-- Section 4 (`sec4:rotation`): the indeterminacy of `X` up to `Q` reflects that distances within the
configuration are preserved by rotation and reflection. -/
theorem dist_columns_orthogonal_mul {k : Type*} [Fintype k] [DecidableEq k] (M : Matrix k X ℝ)
    {Q : Matrix k k ℝ} (hQ : Q ∈ orthogonalGroup k ℝ) (x y : X) :
    dist (column (Q * M) x) (column (Q * M) y) = dist (column M x) (column M y) := by
  sorry

/-- Section 4 (`sec4:perturb`): with only an estimate `D̂ ≈ D` of the distances between distinct
taxa, if the errors are small enough, `Ĥ = −½ F D̂ F` is positive semidefinite, and the factorization
`Ĥ = X̂ᵀX̂` with `X̂` an `(n−1) × n` matrix still exists. -/
theorem exists_posSemidef_of_near (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) {φ : X → V}
    (hφ : Function.Injective φ) :
    ∃ ε > 0, ∀ Dhat : Matrix X X ℝ, Dhat.IsSymm →
      (∀ x y, |Dhat x y - distMatrix T w φ x y| < ε) →
        (doublyCentered Dhat).PosSemidef ∧
          ∃ M : Matrix (Fin (Fintype.card X - 1)) X ℝ, doublyCentered Dhat = Mᵀ * M := by
  sorry

/-- Section 4 (`sec4:approx`): "This gives a point configuration approximating the true one". For a
symmetric estimate `D̂` with zero diagonal, the columns of a factor `X̂` of `Ĥ = −½ F D̂ F` have the
squared distances `D̂`; so, within `ε` of the tree distances, their squared distances are within `ε`
of those of the true configuration. -/
theorem dist_columns_sq {k : Type*} [Fintype k] {Dhat : Matrix X X ℝ} (hD : Dhat.IsSymm)
    (h0 : ∀ x, Dhat x x = 0) {M : Matrix k X ℝ} (hM : doublyCentered Dhat = Mᵀ * M) (x y : X) :
    dist (column M x) (column M y) ^ 2 = Dhat x y := by
  sorry

end Layer2017
