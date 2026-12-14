module

public import Layer2017.Features
public import Layer2017.Basic.Analysis.InnerProductSpace.GramMatrix
public import Layer2017.Basic.Analysis.Matrix.PosDef
public import Layer2017.Basic.Analysis.Normed.Module.FiniteDimension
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

/-! ### The centering matrix and the doubly centered matrix -/

theorem centering_apply (x y : X) :
    centering X x y = (if x = y then 1 else 0) - (Fintype.card X : ℝ)⁻¹ := by
  simp [centering, Matrix.one_apply]

theorem centering_transpose : (centering X)ᵀ = centering X := by
  ext x y
  rw [transpose_apply, centering_apply, centering_apply]
  by_cases h : x = y
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- `F u` is `u` minus the mean of its entries. -/
theorem centering_mulVec (u : X → ℝ) :
    centering X *ᵥ u = fun x => u x - (Fintype.card X : ℝ)⁻¹ * ∑ y, u y := by
  ext x
  simp [mulVec, dotProduct, centering_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem vecMul_centering (u : X → ℝ) : u ᵥ* centering X = centering X *ᵥ u := by
  conv_lhs => rw [← centering_transpose]
  exact vecMul_transpose _ _

/-- `F 𝟙 = 0`. -/
theorem centering_mulVec_one : centering X *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  ext x
  have : Nonempty X := ⟨x⟩
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp [centering_mulVec, hn]

theorem centering_mulVec_of_sum_eq_zero {u : X → ℝ} (hu : ∑ x, u x = 0) :
    centering X *ᵥ u = u := by
  rw [centering_mulVec, hu, mul_zero]
  simp

theorem sum_centering_mulVec (u : X → ℝ) : ∑ x, (centering X *ᵥ u) x = 0 := by
  rw [centering_mulVec]
  exact Finset.sum_sub_inv_card_smul_sum (k := ℝ) u

theorem doublyCentered_mulVec (D : Matrix X X ℝ) (u : X → ℝ) :
    doublyCentered D *ᵥ u = -(1 / 2 : ℝ) • (centering X *ᵥ (D *ᵥ (centering X *ᵥ u))) := by
  rw [doublyCentered, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]

/-- The quadratic form of `H = −½ F D F` at `u` is `−½` that of `D` at `F u`. -/
theorem dotProduct_doublyCentered_mulVec (D : Matrix X X ℝ) (u : X → ℝ) :
    u ⬝ᵥ doublyCentered D *ᵥ u =
      -(1 / 2 : ℝ) * ((centering X *ᵥ u) ⬝ᵥ D *ᵥ (centering X *ᵥ u)) := by
  rw [doublyCentered_mulVec, dotProduct_smul, dotProduct_mulVec, vecMul_centering, smul_eq_mul]

/-- `H 𝟙 = 0`. -/
theorem doublyCentered_mulVec_one (D : Matrix X X ℝ) :
    doublyCentered D *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  rw [doublyCentered_mulVec, centering_mulVec_one, mulVec_zero, mulVec_zero, smul_zero]

theorem doublyCentered_isSymm {D : Matrix X X ℝ} (hD : D.IsSymm) : (doublyCentered D).IsSymm := by
  rw [IsSymm, doublyCentered, transpose_smul, transpose_mul, transpose_mul, centering_transpose,
    hD.eq, Matrix.mul_assoc]

theorem doublyCentered_isHermitian {D : Matrix X X ℝ} (hD : D.IsSymm) :
    (doublyCentered D).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact doublyCentered_isSymm hD

/-- If `D x y = a x + a y − 2 G x y`, then `−½ F D F = F G F`. -/
theorem doublyCentered_eq_of_eq_add (D G : Matrix X X ℝ) (a : X → ℝ)
    (h : ∀ x y, D x y = a x + a y - 2 * G x y) :
    doublyCentered D = centering X * G * centering X := by
  have hD : D = vecMulVec a (fun _ => 1) + vecMulVec (fun _ => 1) a - (2 : ℝ) • G := by
    ext x y
    simp [vecMulVec_apply, h]
  have h1 : centering X * vecMulVec a (fun _ => 1) * centering X = 0 := by
    rw [Matrix.mul_assoc, vecMulVec_mul, vecMul_centering, centering_mulVec_one, vecMulVec_zero,
      Matrix.mul_zero]
  have h2 : centering X * vecMulVec (fun _ => 1) a = 0 := by
    rw [mul_vecMulVec, centering_mulVec_one, zero_vecMulVec]
  rw [doublyCentered, hD, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, h1, h2,
    Matrix.zero_mul, Matrix.mul_smul, Matrix.smul_mul, zero_add, zero_sub, smul_neg, smul_smul]
  norm_num

/-- `F G F`, for `G` the Gram matrix of points `p x`, is the Gram matrix of the points centered at
their centroid. -/
theorem centering_mul_gram_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : X → E) :
    centering X * gram ℝ p * centering X =
      gram ℝ fun x => p x - (Fintype.card X : ℝ)⁻¹ • ∑ y, p y := by
  have h := transpose_mul_gram_mul p (centering X)
  rw [centering_transpose] at h
  rw [h]
  congr 1
  funext x
  simp [centering_apply, sub_smul, Finset.sum_sub_distrib, ite_smul, ← Finset.smul_sum]

/-- When `D x y = ‖p x − p y‖²`, the matrix `H = −½ F D F` is the Gram matrix of the points `p x`
centered at their centroid. -/
theorem doublyCentered_eq_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : X → E) {D : Matrix X X ℝ} (h : ∀ x y, D x y = dist (p x) (p y) ^ 2) :
    doublyCentered D = gram ℝ fun x => p x - (Fintype.card X : ℝ)⁻¹ • ∑ y, p y := by
  rw [doublyCentered_eq_of_eq_add D (gram ℝ p) (fun x => ‖p x‖ ^ 2), centering_mul_gram_mul]
  intro x y
  rw [h, dist_eq_norm, norm_sub_sq_real, gram_apply]
  ring

/-- When `D x y = ‖p x − p y‖²`, the quadratic form of `D` at a vector `v` with entries summing to
`0` is `−2 ‖∑ v x p x‖²`. -/
theorem dotProduct_mulVec_eq_neg_two_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : X → E) {D : Matrix X X ℝ}
    (h : ∀ x y, D x y = dist (p x) (p y) ^ 2) {v : X → ℝ} (hv : ∑ x, v x = 0) :
    v ⬝ᵥ D *ᵥ v = -2 * ‖∑ x, v x • p x‖ ^ 2 := by
  have h1 := dotProduct_doublyCentered_mulVec D v
  rw [centering_mulVec_of_sum_eq_zero hv, doublyCentered_eq_gram p h] at h1
  have h2 := star_dotProduct_gram_mulVec (𝕜 := ℝ)
    (fun x => p x - (Fintype.card X : ℝ)⁻¹ • ∑ y, p y) v v
  rw [star_trivial] at h2
  have h3 : ∑ x, v x • (p x - (Fintype.card X : ℝ)⁻¹ • ∑ y, p y) = ∑ x, v x • p x := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hv, zero_smul, sub_zero]
  rw [h2, h3, real_inner_self_eq_norm_sq] at h1
  linarith

omit [Fintype X] in
/-- The squared distance between two columns of `M` in terms of `MᵀM`. -/
theorem dist_column_sq {k : Type*} [Fintype k] (M : Matrix k X ℝ) (x y : X) :
    dist (column M x) (column M y) ^ 2 = (Mᵀ * M) x x + (Mᵀ * M) y y - 2 * (Mᵀ * M) x y := by
  rw [transpose_mul_self_eq_gram, gram_apply, gram_apply, gram_apply, dist_eq_norm,
    norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp only [column]
  ring

/-- For a symmetric `D` with zero diagonal, `H x x + H y y − 2 H x y = D x y`. -/
theorem doublyCentered_add_sub (D : Matrix X X ℝ) (hD : D.IsSymm) (h0 : ∀ x, D x x = 0)
    (x y : X) :
    doublyCentered D x x + doublyCentered D y y - 2 * doublyCentered D x y = D x y := by
  have expand : ∀ A : Matrix X X ℝ, (Pi.single x 1 - Pi.single y 1) ⬝ᵥ
      A *ᵥ (Pi.single x 1 - Pi.single y 1) = A x x - A x y - A y x + A y y := by
    intro A
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, mulVec_single_one, single_dotProduct,
      one_mul, col_apply]
    ring
  have hu : ∑ z, (Pi.single x 1 - Pi.single y 1 : X → ℝ) z = 0 := by
    simp [Finset.sum_sub_distrib]
  have h1 := dotProduct_doublyCentered_mulVec D (Pi.single x 1 - Pi.single y 1)
  rw [centering_mulVec_of_sum_eq_zero hu, expand, expand, h0, h0, hD.apply x y,
    (doublyCentered_isSymm hD).apply x y] at h1
  linarith

/-! ### The configuration of the taxa -/

omit [Fintype X] in
theorem distMatrix_eq_dist_sq (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (φ : X → V) (v : V)
    (x y : X) :
    distMatrix T w φ x y = dist (sqrtEmbedding T w v (φ x)) (sqrtEmbedding T w v (φ y)) ^ 2 := by
  rw [dist_sqrtEmbedding hT hw, Real.sq_sqrt (treeDist_nonneg hw _ _)]
  rfl

omit [Fintype V] [Fintype X] in
theorem distMatrix_isSymm (hT : T.IsTree) (φ : X → V) : (distMatrix T w φ).IsSymm :=
  IsSymm.ext fun x y => treeDist_comm hT w (φ y) (φ x)

omit [Fintype V] [Fintype X] in
theorem distMatrix_self (φ : X → V) (x : X) : distMatrix T w φ x x = 0 :=
  treeDist_self w (φ x)

/-- By Theorem 2, the images of distinct taxa are affinely independent. -/
theorem affineIndependent_sqrtEmbedding_comp (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    {φ : X → V} (hφ : Function.Injective φ) (v : V) :
    AffineIndependent ℝ fun x => sqrtEmbedding T w v (φ x) := by
  let f : X ↪ (univ.image φ : Finset V) :=
    ⟨fun x => ⟨φ x, mem_image_of_mem φ (mem_univ x)⟩, fun _ _ hab => hφ (congrArg Subtype.val hab)⟩
  exact (theorem2_affineIndependent hT hw v (univ.image φ)).comp_embedding f

/-- Distances from affinely independent points: a symmetric estimate `D̂` close enough to `D` has a
positive semidefinite `Ĥ = −½ F D̂ F`. -/
theorem exists_posSemidef_of_affineIndependent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : X → E} (hp : AffineIndependent ℝ p) {D : Matrix X X ℝ}
    (hD : ∀ x y, D x y = dist (p x) (p y) ^ 2) :
    ∃ ε > 0, ∀ Dhat : Matrix X X ℝ, Dhat.IsSymm → (∀ x y, |Dhat x y - D x y| < ε) →
      (doublyCentered Dhat).PosSemidef := by
  obtain ⟨m, hm, hbound⟩ := hp.exists_pos_mul_sq_norm_le
  refine ⟨m / ((Fintype.card X : ℝ) ^ 2 + 1), by positivity, fun Dhat hDs hnear => ?_⟩
  refine PosSemidef.of_dotProduct_mulVec_nonneg (doublyCentered_isHermitian hDs) fun u => ?_
  rw [star_trivial, dotProduct_doublyCentered_mulVec]
  have hv := sum_centering_mulVec u
  have h1 := dotProduct_mulVec_eq_neg_two_mul p hD hv
  have h2 := abs_dotProduct_mulVec_le (A := Dhat - D)
    (fun x y => by rw [Matrix.sub_apply]; exact (hnear x y).le) (centering X *ᵥ u)
  have h3 := hbound _ hv
  have h4 : (Fintype.card X : ℝ) ^ 2 * (m / ((Fintype.card X : ℝ) ^ 2 + 1)) ≤ m := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h5 : (centering X *ᵥ u) ⬝ᵥ Dhat *ᵥ (centering X *ᵥ u) =
      (centering X *ᵥ u) ⬝ᵥ D *ᵥ (centering X *ᵥ u) +
        (centering X *ᵥ u) ⬝ᵥ (Dhat - D) *ᵥ (centering X *ᵥ u) := by
    rw [sub_mulVec, dotProduct_sub]
    ring
  have h6 := (abs_le.1 h2).2
  have h7 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖centering X *ᵥ u‖)
  have h8 : 0 ≤ m * ‖centering X *ᵥ u‖ ^ 2 := by positivity
  rw [h5, h1]
  nlinarith

/-- Section 4 (`sec4:psd`): the doubly centered matrix `H = −½ F D F` of the tree distances between
the taxa is positive semidefinite and symmetric. -/
theorem doublyCentered_posSemidef (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (φ : X → V) :
    (doublyCentered (distMatrix T w φ)).PosSemidef := by
  cases isEmpty_or_nonempty X with
  | inl _ =>
    rw [Subsingleton.elim (doublyCentered _) 0]
    exact PosSemidef.zero
  | inr h =>
    obtain ⟨x₀⟩ := h
    rw [doublyCentered_eq_gram _ (distMatrix_eq_dist_sq hT hw φ (φ x₀))]
    exact posSemidef_gram ℝ _

/-- Section 4 (`sec4:factor`): `H = XᵀX` for a real `(n−1) × n` matrix `X`. -/
theorem exists_factorization (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (φ : X → V) :
    ∃ M : Matrix (Fin (Fintype.card X - 1)) X ℝ, doublyCentered (distMatrix T w φ) = Mᵀ * M :=
  (doublyCentered_posSemidef hT hw φ).exists_eq_transpose_mul_of_mulVec_eq_zero
    (doublyCentered_mulVec_one _)

omit [Fintype X] in
/-- Section 4 (`sec4:unique-Q`): `(QX)ᵀ(QX) = XᵀX` for an orthogonal matrix `Q`. -/
theorem gram_orthogonal_mul {k : Type*} [Fintype k] [DecidableEq k] (M : Matrix k X ℝ)
    {Q : Matrix k k ℝ} (hQ : Q ∈ orthogonalGroup k ℝ) : (Q * M)ᵀ * (Q * M) = Mᵀ * M := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, (mem_orthogonalGroup_iff' k ℝ).1 hQ,
    Matrix.one_mul]

/-- Section 4 (`sec4:unique-Q`): `X` is determined by `XᵀX` up to multiplication on the left by an
orthogonal matrix. -/
theorem exists_orthogonal_of_gram_eq {k : ℕ} {M M' : Matrix (Fin k) X ℝ} (h : Mᵀ * M = M'ᵀ * M') :
    ∃ Q ∈ orthogonalGroup (Fin k) ℝ, M' = Q * M :=
  exists_mem_orthogonalGroup_of_transpose_mul_eq h

omit [Fintype V] in
/-- Section 4 (`sec4:columns`): the columns of a factor `X` of `H` give points realizing the point
configuration of the taxa: their distances are the square roots of the tree distances. -/
theorem dist_columns (hT : T.IsTree) (φ : X → V)
    {k : Type*} [Fintype k] {M : Matrix k X ℝ} (hM : doublyCentered (distMatrix T w φ) = Mᵀ * M)
    (x y : X) : dist (column M x) (column M y) = √(treeDist T w (φ x) (φ y)) := by
  have h := dist_column_sq M x y
  rw [← hM, doublyCentered_add_sub _ (distMatrix_isSymm hT φ) (distMatrix_self φ)] at h
  rw [← Real.sqrt_sq dist_nonneg, h]
  rfl

/-- Section 4 (`sec4:centroid`): the points produced by the procedure have centroid `0`. -/
theorem sum_columns {k : Type*} [Fintype k] (D : Matrix X X ℝ) {M : Matrix k X ℝ}
    (hM : doublyCentered D = Mᵀ * M) : ∑ x, column M x = 0 := by
  have h1 : M *ᵥ (fun _ => 1) = 0 := by
    rw [← conjTranspose_mul_self_mulVec_eq_zero, conjTranspose_eq_transpose_of_trivial, ← hM]
    exact doublyCentered_mulVec_one D
  ext i
  have := congrFun h1 i
  simp only [mulVec, dotProduct, mul_one, Pi.zero_apply] at this
  simp [column, WithLp.ofLp_sum, this]

omit [Fintype X] in
/-- Section 4 (`sec4:rotation`): the indeterminacy of `X` up to `Q` reflects that distances within the
configuration are preserved by rotation and reflection. -/
theorem dist_columns_orthogonal_mul {k : Type*} [Fintype k] [DecidableEq k] (M : Matrix k X ℝ)
    {Q : Matrix k k ℝ} (hQ : Q ∈ orthogonalGroup k ℝ) (x y : X) :
    dist (column (Q * M) x) (column (Q * M) y) = dist (column M x) (column M y) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_column_sq, dist_column_sq, gram_orthogonal_mul M hQ]

/-- Section 4 (`sec4:perturb`): with only an estimate `D̂ ≈ D` of the distances between distinct
taxa, if the errors are small enough, `Ĥ = −½ F D̂ F` is positive semidefinite, and the factorization
`Ĥ = X̂ᵀX̂` with `X̂` an `(n−1) × n` matrix still exists. -/
theorem exists_posSemidef_of_near (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) {φ : X → V}
    (hφ : Function.Injective φ) :
    ∃ ε > 0, ∀ Dhat : Matrix X X ℝ, Dhat.IsSymm →
      (∀ x y, |Dhat x y - distMatrix T w φ x y| < ε) →
        (doublyCentered Dhat).PosSemidef ∧
          ∃ M : Matrix (Fin (Fintype.card X - 1)) X ℝ, doublyCentered Dhat = Mᵀ * M := by
  have hfactor : ∀ Dhat : Matrix X X ℝ, (doublyCentered Dhat).PosSemidef →
      ∃ M : Matrix (Fin (Fintype.card X - 1)) X ℝ, doublyCentered Dhat = Mᵀ * M := fun Dhat h =>
    h.exists_eq_transpose_mul_of_mulVec_eq_zero (doublyCentered_mulVec_one Dhat)
  cases isEmpty_or_nonempty X with
  | inl _ =>
    refine ⟨1, one_pos, fun Dhat _ _ => ?_⟩
    have hpsd : (doublyCentered Dhat).PosSemidef := by
      rw [Subsingleton.elim (doublyCentered Dhat) 0]
      exact PosSemidef.zero
    exact ⟨hpsd, hfactor Dhat hpsd⟩
  | inr h =>
    obtain ⟨x₀⟩ := h
    obtain ⟨ε, hε, hnear⟩ := exists_posSemidef_of_affineIndependent
      (affineIndependent_sqrtEmbedding_comp hT hw hφ (φ x₀)) (distMatrix_eq_dist_sq hT hw φ (φ x₀))
    exact ⟨ε, hε, fun Dhat hDs h => ⟨hnear Dhat hDs h, hfactor Dhat (hnear Dhat hDs h)⟩⟩

/-- Section 4 (`sec4:approx`): "This gives a point configuration approximating the true one". For a
symmetric estimate `D̂` with zero diagonal, the columns of a factor `X̂` of `Ĥ = −½ F D̂ F` have the
squared distances `D̂`; so, within `ε` of the tree distances, their squared distances are within `ε`
of those of the true configuration. -/
theorem dist_columns_sq {k : Type*} [Fintype k] {Dhat : Matrix X X ℝ} (hD : Dhat.IsSymm)
    (h0 : ∀ x, Dhat x x = 0) {M : Matrix k X ℝ} (hM : doublyCentered Dhat = Mᵀ * M) (x y : X) :
    dist (column M x) (column M y) ^ 2 = Dhat x y := by
  rw [dist_column_sq, ← hM, doublyCentered_add_sub Dhat hD h0]

end Layer2017
