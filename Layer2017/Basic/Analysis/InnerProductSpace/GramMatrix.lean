module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Layer2017.Basic.Analysis.InnerProductSpace.Configuration
public import Layer2017.Basic.LinearAlgebra.AffineSpace.Centroid

/-!
# Gram matrices of real vectors

* `Matrix.transpose_mul_self_eq_gram`: `AᵀA` is the Gram matrix of the columns of `A`.
* `Matrix.transpose_mul_gram_mul`: `Aᵀ G A`, for `G` the Gram matrix of vectors `v i`, is the Gram
  matrix of the combinations `∑ i, A i j • v i`.
* `Matrix.exists_gram_eq_transpose_mul`: the Gram matrix of vectors spanning a space of dimension
  at most `k` is `MᵀM` for a matrix `M` with `k` rows.
* `Matrix.rank_gram`: the rank of a Gram matrix is the dimension of the span of the vectors.
* `exists_linearIsometryEquiv_of_inner_eq`: two families of vectors of a finite-dimensional space
  with the same Gram matrix differ by a linear isometry of the space.
* `Matrix.exists_mem_orthogonalGroup_of_transpose_mul_eq`: two matrices `M`, `M'` with
  `MᵀM = M'ᵀM'` differ by an orthogonal matrix on the left.
-/

@[expose] public noncomputable section

open Module Submodule
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : Type*} [Fintype n]

namespace Matrix

omit [Fintype n] in
/-- `AᵀA` is the Gram matrix of the columns of `A`, as vectors of Euclidean space. -/
theorem transpose_mul_self_eq_gram {m : Type*} [Fintype m] (A : Matrix m n ℝ) :
    Aᵀ * A = gram ℝ fun j => WithLp.toLp 2 fun i => A i j := by
  ext j j'
  simp [Matrix.mul_apply, PiLp.inner_apply, mul_comm]

/-- `Aᵀ G A`, for `G` the Gram matrix of the vectors `v i`, is the Gram matrix of the combinations
`∑ i, A i j • v i`. -/
theorem transpose_mul_gram_mul {m : Type*} [Fintype m] (v : n → E) (A : Matrix n m ℝ) :
    Aᵀ * gram ℝ v * A = gram ℝ fun j => ∑ i, A i j • v i := by
  ext j j'
  simp only [Matrix.mul_apply, transpose_apply, gram_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  ring

/-- The Gram matrix of vectors spanning a space of dimension at most `k` is `MᵀM` for a matrix `M`
with `k` rows. -/
theorem exists_gram_eq_transpose_mul (v : n → E) {k : ℕ}
    (h : finrank ℝ (span ℝ (Set.range v)) ≤ k) :
    ∃ M : Matrix (Fin k) n ℝ, gram ℝ v = Mᵀ * M := by
  set S := span ℝ (Set.range v)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  obtain ⟨L⟩ := EuclideanSpace.exists_linearIsometry_fin h
  let b := stdOrthonormalBasis ℝ S
  let u : n → EuclideanSpace ℝ (Fin k) := fun i => L (b.repr ⟨v i, subset_span ⟨i, rfl⟩⟩)
  refine ⟨of fun a i => u i a, ?_⟩
  rw [transpose_mul_self_eq_gram]
  ext i j
  simp only [gram_apply, of_apply, WithLp.toLp_ofLp, u, LinearIsometry.inner_map_map,
    LinearIsometryEquiv.inner_map_map, Submodule.coe_inner]

/-- The rank of a Gram matrix is the dimension of the span of the vectors. -/
theorem rank_gram [FiniteDimensional ℝ E] (v : n → E) :
    (gram ℝ v).rank = finrank ℝ (span ℝ (Set.range v)) := by
  let b := stdOrthonormalBasis ℝ E
  let e : E ≃ₗ[ℝ] (Fin (finrank ℝ E) → ℝ) :=
    b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ E) → ℝ))
  rw [gram_eq_conjTranspose_mul b v, conjTranspose_eq_transpose_of_trivial,
    rank_transpose_mul_self, ← finrank_span_range_col]
  have hrange : Set.range (of fun i j => b.repr (v j) i).col =
      (e : E →ₗ[ℝ] Fin (finrank ℝ E) → ℝ) '' Set.range v := by
    rw [← Set.range_comp]
    rfl
  rw [hrange, Submodule.span_image, LinearEquiv.finrank_map_eq]

end Matrix

/-- Two families of vectors of a finite-dimensional real inner product space with the same Gram
matrix differ by a linear isometry of the space. -/
theorem exists_linearIsometryEquiv_of_inner_eq [FiniteDimensional ℝ E] {u v : n → E}
    (h : ∀ i j, ⟪u i, u j⟫ = ⟪v i, v j⟫) : ∃ f : E ≃ₗᵢ[ℝ] E, ∀ i, f (u i) = v i := by
  classical
  let A := Fintype.linearCombination ℝ u
  let B := Fintype.linearCombination ℝ v
  have hnorm : ∀ c, ‖B c‖ = ‖A c‖ := by
    intro c
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [A, B, Fintype.linearCombination_apply, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, h]
  have hker : LinearMap.ker A ≤ LinearMap.ker B := fun c hc => by
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← norm_eq_zero, hnorm, hc, norm_zero]
  let g : LinearMap.range A →ₗ[ℝ] E :=
    (LinearMap.ker A).liftQ B hker ∘ₗ A.quotKerEquivRange.symm.toLinearMap
  have hg : ∀ c, g ⟨A c, LinearMap.mem_range_self A c⟩ = B c := by
    intro c
    simp [g, LinearMap.quotKerEquivRange_symm_apply_image]
  let L : LinearMap.range A →ₗᵢ[ℝ] E :=
    { toLinearMap := g
      norm_map' := by
        rintro ⟨_, c, rfl⟩
        rw [hg]
        exact hnorm c }
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun i => ?_⟩
  have hu : u i = A (Pi.single i 1) := by
    simp [A, Fintype.linearCombination_apply_single]
  have hv : v i = B (Pi.single i 1) := by
    simp [B, Fintype.linearCombination_apply_single]
  rw [LinearIsometry.toLinearIsometryEquiv_apply, hu, hv]
  exact (LinearIsometry.extend_apply L ⟨A _, LinearMap.mem_range_self A _⟩).trans (hg _)

namespace Matrix

/-- Two real matrices `M`, `M'` with `MᵀM = M'ᵀM'` differ by an orthogonal matrix on the left. -/
theorem exists_mem_orthogonalGroup_of_transpose_mul_eq {k : Type*} [Fintype k] [DecidableEq k]
    {M M' : Matrix k n ℝ} (h : Mᵀ * M = M'ᵀ * M') :
    ∃ Q ∈ orthogonalGroup k ℝ, M' = Q * M := by
  let c : n → EuclideanSpace ℝ k := fun x => WithLp.toLp 2 fun i => M i x
  let c' : n → EuclideanSpace ℝ k := fun x => WithLp.toLp 2 fun i => M' i x
  have hc : ∀ x y, ⟪c x, c y⟫ = ⟪c' x, c' y⟫ := by
    intro x y
    have := congrFun (congrFun h x) y
    rw [transpose_mul_self_eq_gram, transpose_mul_self_eq_gram] at this
    exact this
  obtain ⟨f, hf⟩ := exists_linearIsometryEquiv_of_inner_eq hc
  let b := EuclideanSpace.basisFun k ℝ
  refine ⟨LinearMap.toMatrix b.toBasis b.toBasis f.toLinearEquiv.toLinearMap,
    f.toMatrix_mem_unitaryGroup b b, ?_⟩
  ext i x
  have key := congrFun
    (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis f.toLinearEquiv.toLinearMap (c x)) i
  simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, hf] at key
  simpa [Matrix.mul_apply, mulVec, dotProduct, c, c', b, EuclideanSpace.basisFun_repr] using
    key.symm

end Matrix
