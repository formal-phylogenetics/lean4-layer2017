module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Lower bounds by the squared norm in finite dimension

* `exists_pos_mul_sq_norm_le_of_homogeneous`: a continuous function on a finite-dimensional real
  normed space, homogeneous of degree two and positive away from `0`, is at least a positive
  multiple of the squared norm.
* `AffineIndependent.exists_pos_mul_sq_norm_le`: for affinely independent points `p i` of a real
  normed space, a combination `∑ i, v i • p i` with `∑ i, v i = 0` has squared norm at least a
  fixed positive multiple of the squared norm of `v`.
-/

@[expose] public section

open Metric

/-- A continuous function on a finite-dimensional real normed space that is homogeneous of degree
two and positive away from `0` is at least a positive multiple of the squared norm. -/
theorem exists_pos_mul_sq_norm_le_of_homogeneous {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : F → ℝ} (hf : Continuous f)
    (hsmul : ∀ (c : ℝ) x, f (c • x) = c ^ 2 * f x) (hpos : ∀ x, x ≠ 0 → 0 < f x) :
    ∃ m > 0, ∀ x, m * ‖x‖ ^ 2 ≤ f x := by
  have hf0 : f 0 = 0 := by simpa using hsmul 0 0
  cases subsingleton_or_nontrivial F with
  | inl _ => exact ⟨1, one_pos, fun x => by rw [Subsingleton.elim x 0, norm_zero, hf0]; simp⟩
  | inr _ =>
    have hK : IsCompact (sphere (0 : F) 1) := isCompact_sphere 0 1
    have hne : (sphere (0 : F) 1).Nonempty := (NormedSpace.sphere_nonempty).2 zero_le_one
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
    have hx₀0 : x₀ ≠ 0 := ne_zero_of_mem_unit_sphere ⟨x₀, hx₀⟩
    refine ⟨f x₀, hpos x₀ hx₀0, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · rw [norm_zero, hf0]
      simp
    · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hu : ‖x‖⁻¹ • x ∈ sphere (0 : F) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have h := hmin hu
      rw [Set.mem_ofPred_eq, hsmul] at h
      calc f x₀ * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * f x * ‖x‖ ^ 2 := by gcongr
        _ = f x := by field_simp

/-- For affinely independent points `p i` of a real normed space, a combination `∑ i, v i • p i`
with `∑ i, v i = 0` has squared norm at least a fixed positive multiple of the squared norm of
`v`. -/
theorem AffineIndependent.exists_pos_mul_sq_norm_le {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ι → F} (hp : AffineIndependent ℝ p) :
    ∃ m > 0, ∀ v : ι → ℝ, ∑ i, v i = 0 → m * ‖v‖ ^ 2 ≤ ‖∑ i, v i • p i‖ ^ 2 := by
  obtain ⟨m, hm, h⟩ := exists_pos_mul_sq_norm_le_of_homogeneous
    (f := fun v : ι → ℝ => ‖∑ i, v i • p i‖ ^ 2 + (∑ i, v i) ^ 2) (by fun_prop)
    (fun c v => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← Finset.mul_sum,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring)
    (fun v hv => by
      by_cases hs : ∑ i, v i = 0
      · have hne : ∑ i, v i • p i ≠ 0 := fun h0 => hv (funext fun i =>
          hp.eq_zero_of_sum_eq_zero hs h0 i (Finset.mem_univ i))
        have := norm_pos_iff.2 hne
        positivity
      · have := pow_pos (abs_pos.2 hs) 2
        rw [sq_abs] at this
        positivity)
  refine ⟨m, hm, fun v hv => ?_⟩
  simpa [hv] using h v
