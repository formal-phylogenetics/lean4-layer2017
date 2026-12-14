module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

/-!
# Gascuel (1997): the variance of the new dissimilarities of BIONJ

O. Gascuel, *BIONJ: an improved version of the NJ algorithm based on a simple model of sequence
data*, Mol. Biol. Evol. 14 (1997) 685–695.

BIONJ chooses `λ` to minimize `∑_{i ≥ 3} (λ² v_{1i} + (1 − λ)² v_{2i} + 2λ(1 − λ) cov_{1i,2i})`, the
variance of the new dissimilarities `δ_{ci} = λ δ_{1i} + (1 − λ) δ_{2i}`, where `v_{ij}` is the
variance of `δ_{ij}` and `cov_{1i,2i}` the covariance of `δ_{1i}` and `δ_{2i}`. In its model, the
variances are tree-like, so that (its Eq. (8)) `cov_{1i,2i} = ½ (v_{1i} + v_{2i} − v_{12})`, and the
variances may be estimated by the dissimilarities.

* `variance_center`: `Var(λ δ_{1i} + (1 − λ) δ_{2i}) = λ² v_{1i} + (1 − λ)² v_{2i} + 2λ(1 − λ) cov_{1i,2i}`.
* `variance_center_model` (`gascuel1997:objective`): with Eq. (8), each term of the quantity that
  BIONJ minimizes (before its Eq. (5)) is `λ² v_{1i} + λ(1 − λ)(v_{1i} + v_{2i} − v_{12}) +
  (1 − λ)² v_{2i}`. In the model the variances are estimated by `δ_{ij}/s`, with `s` the length of
  the sequences; the factor does not change the minimizing `λ`.
-/

@[expose] public noncomputable section

namespace External.Gascuel1997

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The variance of `δ_{ci} = λ δ_{1i} + (1 − λ) δ_{2i}`, the quantity that BIONJ minimizes for each
`i`. -/
theorem variance_center {Y₁ Y₂ : Ω → ℝ} (h₁ : MemLp Y₁ 2 P) (h₂ : MemLp Y₂ 2 P) (l : ℝ) :
    variance (fun ω => l * Y₁ ω + (1 - l) * Y₂ ω) P =
      l ^ 2 * variance Y₁ P + (1 - l) ^ 2 * variance Y₂ P + 2 * l * (1 - l) * covariance Y₁ Y₂ P := by
  rw [variance_fun_add (h₁.const_mul l) (h₂.const_mul (1 - l)), variance_const_mul,
    variance_const_mul, covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- **Gascuel (1997)**, the quantity minimized by BIONJ with its Eq. (8) (`gascuel1997:objective`):
when the covariance is `cov_{1i,2i} = ½ (v_{1i} + v_{2i} − v_{12})` (Eq. (8)), the variance of
`δ_{ci}` is `λ² v_{1i} + λ(1 − λ)(v_{1i} + v_{2i} − v_{12}) + (1 − λ)² v_{2i}`. -/
theorem variance_center_model {Y₁ Y₂ : Ω → ℝ} (h₁ : MemLp Y₁ 2 P) (h₂ : MemLp Y₂ 2 P)
    {v₁ v₂ v₁₂ : ℝ} (hv₁ : variance Y₁ P = v₁) (hv₂ : variance Y₂ P = v₂)
    (hcov : covariance Y₁ Y₂ P = (v₁ + v₂ - v₁₂) / 2) (l : ℝ) :
    variance (fun ω => l * Y₁ ω + (1 - l) * Y₂ ω) P =
      l ^ 2 * v₁ + l * (1 - l) * (v₁ + v₂ - v₁₂) + (1 - l) ^ 2 * v₂ := by
  rw [variance_center h₁ h₂, hv₁, hv₂, hcov]
  ring

end External.Gascuel1997
