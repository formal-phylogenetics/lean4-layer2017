module

public import Mathlib.Analysis.Matrix.Order
public import Layer2017.Basic.Analysis.InnerProductSpace.GramMatrix

/-!
# Factorizations of real positive semidefinite matrices

* `Matrix.PosSemidef.exists_eq_transpose_mul_self`: a real positive semidefinite matrix is `BᵀB`.
* `Matrix.PosSemidef.exists_eq_transpose_mul_of_mulVec_eq_zero`: a real positive semidefinite
  `n × n` matrix that maps the vector of ones to `0` is `MᵀM` for a matrix `M` with `n - 1` rows.
* `Matrix.abs_dotProduct_mulVec_le`: the quadratic form of a matrix with entries bounded by `c` is
  bounded by `|n|² c ‖v‖²`, for the sup norm.
-/

@[expose] public noncomputable section

open Module Submodule
open scoped MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n]

/-- A real positive semidefinite matrix is `BᵀB` for a square matrix `B`. -/
theorem PosSemidef.exists_eq_transpose_mul_self {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    ∃ B : Matrix n n ℝ, A = Bᵀ * B := by
  classical
  refine ⟨CFC.sqrt A, ?_⟩
  have hB : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [hB, CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- A real positive semidefinite `n × n` matrix that maps the vector of ones to `0` is `MᵀM` for a
matrix `M` with `n - 1` rows. -/
theorem PosSemidef.exists_eq_transpose_mul_of_mulVec_eq_zero {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (h1 : A *ᵥ (fun _ => 1) = 0) :
    ∃ M : Matrix (Fin (Fintype.card n - 1)) n ℝ, A = Mᵀ * M := by
  obtain ⟨B, rfl⟩ := hA.exists_eq_transpose_mul_self
  have hB : B *ᵥ (fun _ => 1) = 0 := by
    rw [← conjTranspose_mul_self_mulVec_eq_zero, conjTranspose_eq_transpose_of_trivial]
    exact h1
  rw [transpose_mul_self_eq_gram]
  refine exists_gram_eq_transpose_mul _ (finrank_span_range_le_of_sum_eq_zero _ ?_)
  ext i
  have := congrFun hB i
  simp only [mulVec, dotProduct, mul_one, Pi.zero_apply] at this
  simp [WithLp.ofLp_sum, this]

/-- The quadratic form of a real matrix with entries bounded by `c` is bounded by `|n|² c ‖v‖²`,
for the sup norm of `v`. -/
theorem abs_dotProduct_mulVec_le {A : Matrix n n ℝ} {c : ℝ} (hA : ∀ i j, |A i j| ≤ c)
    (v : n → ℝ) : |v ⬝ᵥ A *ᵥ v| ≤ (Fintype.card n : ℝ) ^ 2 * c * ‖v‖ ^ 2 := by
  have hv : ∀ i, |v i| ≤ ‖v‖ := fun i => by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm v i
  calc |v ⬝ᵥ A *ᵥ v| ≤ ∑ i, |v i| * ∑ j, |A i j| * |v j| := by
        simp only [dotProduct, mulVec]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp only [abs_mul]
    _ ≤ ∑ _i : n, ‖v‖ * ∑ _j : n, c * ‖v‖ := by
        gcongr with i _ j _
        all_goals first
          | exact hv _
          | exact hA _ _
          | exact (abs_nonneg (A i j)).trans (hA i j)
    _ = (Fintype.card n : ℝ) ^ 2 * c * ‖v‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end Matrix
