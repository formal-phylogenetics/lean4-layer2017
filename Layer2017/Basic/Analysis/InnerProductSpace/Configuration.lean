module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Finite configurations of points in a real inner product space

* `EuclideanSpace.exists_linearIsometry_fin`: `ℝ^m` embeds linearly and isometrically in `ℝ^n` for
  `m ≤ n`.
* `exists_euclideanSpace_fin_dist_eq`: `n` points of a real inner product space have a congruent
  copy in `ℝ^(n-1)`: the affine span of `n` points has dimension at most `n - 1`.
* `LinearIndependent.of_inner_eq`: two families with the same Gram matrix are linearly independent
  together.
* `AffineIndependent.of_forall_dist_eq`: two families with the same pairwise distances are affinely
  independent together.
* `existsUnique_isometryEquiv_of_dist_eq`: two configurations of `n + 1` points with the same
  pairwise distances in an `n`-dimensional space, affinely independent, differ by a unique isometry.
-/

@[expose] public section

open Module

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `ℝ^m` embeds linearly and isometrically in `ℝ^n` for `m ≤ n`. -/
theorem EuclideanSpace.exists_linearIsometry_fin {m n : ℕ} (h : m ≤ n) :
    Nonempty (EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  classical
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let e : Fin m → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single (Fin.castLE h i) 1
  have he : Orthonormal ℝ e :=
    EuclideanSpace.orthonormal_single.comp _ (Fin.castLE_injective h)
  let f := b.toBasis.constr ℝ e
  have hf : Orthonormal ℝ (f ∘ b.toBasis) := by
    have : f ∘ b.toBasis = e := funext fun i => b.toBasis.constr_basis ℝ e i
    rw [this]
    exact he
  have hb : Orthonormal ℝ b.toBasis := by
    rw [OrthonormalBasis.coe_toBasis]
    exact b.orthonormal
  exact ⟨f.isometryOfOrthonormal hb hf⟩

/-- `n` points of a real inner product space have a congruent copy in `ℝ^(n-1)`. -/
theorem exists_euclideanSpace_fin_dist_eq {ι : Type*} [Fintype ι] (p : ι → E) :
    ∃ q : ι → EuclideanSpace ℝ (Fin (Fintype.card ι - 1)),
      ∀ i j, dist (q i) (q j) = dist (p i) (p j) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨i₀⟩ := h
    have : Nonempty ι := ⟨i₀⟩
    let V := vectorSpan ℝ (Set.range p)
    have hV : finrank ℝ V ≤ Fintype.card ι - 1 :=
      finrank_vectorSpan_range_le ℝ p (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm
    obtain ⟨L⟩ := EuclideanSpace.exists_linearIsometry_fin hV
    let b := stdOrthonormalBasis ℝ V
    let v : ι → V := fun i =>
      ⟨p i -ᵥ p i₀, vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self i₀)⟩
    refine ⟨fun i => L (b.repr (v i)), fun i j => ?_⟩
    rw [dist_eq_norm, ← map_sub, ← map_sub, L.norm_map, b.repr.norm_map, dist_eq_norm]
    change ‖((v i : E) - (v j : E))‖ = _
    simp only [v, vsub_eq_sub, sub_sub_sub_cancel_right]

/-- Two finite families with the same Gram matrix are linearly independent together. -/
theorem LinearIndependent.of_inner_eq {ι : Type*} [Finite ι] {u : ι → E} {v : ι → F}
    (hu : LinearIndependent ℝ u) (h : ∀ i j, inner ℝ (v i) (v j) = inner ℝ (u i) (u j)) :
    LinearIndependent ℝ v := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg
  apply hu g
  have key : ∀ (w : ι → E), ‖∑ i, g i • w i‖ ^ 2 = ∑ i, ∑ j, g i * g j * inner ℝ (w i) (w j) := by
    intro w
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have key' : ‖∑ i, g i • v i‖ ^ 2 = ∑ i, ∑ j, g i * g j * inner ℝ (v i) (v j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have h0 : ‖∑ i, g i • u i‖ ^ 2 = 0 := by
    rw [key u]
    simp_rw [← h]
    rw [← key', hg, norm_zero]
    ring
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)

/-- Two finite families of points with the same pairwise distances are affinely independent
together. -/
theorem AffineIndependent.of_forall_dist_eq {ι : Type*} [Finite ι] {p : ι → E} {q : ι → F}
    (hp : AffineIndependent ℝ p) (h : ∀ i j, dist (q i) (q j) = dist (p i) (p j)) :
    AffineIndependent ℝ q := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact affineIndependent_of_subsingleton ℝ q
  | inr hι =>
    obtain ⟨i₀⟩ := hι
    rw [affineIndependent_iff_linearIndependent_vsub ℝ p i₀] at hp
    rw [affineIndependent_iff_linearIndependent_vsub ℝ q i₀]
    refine hp.of_inner_eq fun i j => ?_
    have hgram : ∀ (a b c : E),
        inner ℝ (a - c) (b - c) = (dist a c ^ 2 + dist b c ^ 2 - dist a b ^ 2) / 2 := by
      intro a b c
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
        show a - b = (a - c) - (b - c) by abel, norm_sub_sq_real (a - c) (b - c)]
      ring
    have hgram' : ∀ (a b c : F),
        inner ℝ (a - c) (b - c) = (dist a c ^ 2 + dist b c ^ 2 - dist a b ^ 2) / 2 := by
      intro a b c
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
        show a - b = (a - c) - (b - c) by abel, norm_sub_sq_real (a - c) (b - c)]
      ring
    simp only [vsub_eq_sub]
    rw [hgram, hgram', h, h, h]

/-- Two configurations of `n + 1` points with the same pairwise distances in an `n`-dimensional real
inner product space, the first affinely independent, are obtained from each other by a unique
isometry of the space. -/
theorem existsUnique_isometryEquiv_of_dist_eq [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {n : ℕ} (hE : finrank ℝ E = n) (hn : Fintype.card ι = n + 1) {p q : ι → E}
    (hp : AffineIndependent ℝ p) (h : ∀ i j, dist (q i) (q j) = dist (p i) (p j)) :
    ∃! f : E ≃ᵢ E, ∀ i, f (p i) = q i := by
  classical
  have hspan : affineSpan ℝ (Set.range p) = ⊤ :=
    hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by rw [hn, hE])
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine existsUnique_of_exists_of_unique ?_ ?_
  · -- the differences from `p i₀` form a basis; the linear map sending them to the differences
    -- from `q i₀` preserves their inner products, so it is an isometry
    let u : {i // i ≠ i₀} → E := fun i => p i - p i₀
    let v : {i // i ≠ i₀} → E := fun i => q i - q i₀
    have hu : LinearIndependent ℝ u := (affineIndependent_iff_linearIndependent_vsub ℝ p i₀).1 hp
    have hcard : Fintype.card {i // i ≠ i₀} = finrank ℝ E := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn, hE]
      omega
    let b := basisOfLinearIndependentOfCardEqFinrank' u hu hcard
    have key : ∀ (r : ι → E) (a c : ι), inner ℝ (r a - r i₀) (r c - r i₀) =
        (dist (r a) (r i₀) ^ 2 + dist (r c) (r i₀) ^ 2 - dist (r a) (r c) ^ 2) / 2 := by
      intro r a c
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      have := norm_sub_sq_real (r a - r i₀) (r c - r i₀)
      rw [show r a - r i₀ - (r c - r i₀) = r a - r c by abel] at this
      linarith
    have hgram : ∀ i j, inner ℝ (v i) (v j) = inner ℝ (u i) (u j) := fun i j => by
      simp only [v, u, key, h]
    let L : E →ₗ[ℝ] E := b.constr ℝ v
    have hL : ∀ i, L (u i) = v i := fun i => by
      have h₁ : b i = u i := by simp [b]
      rw [← h₁]
      exact b.constr_basis ℝ v i
    have hinner : ∀ x y, inner ℝ (L x) (L y) = inner ℝ x y := by
      intro x y
      rw [← b.sum_repr x, ← b.sum_repr y]
      simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, b, coe_basisOfLinearIndependentOfCardEqFinrank', hL, hgram]
    let Le : E ≃ₗᵢ[ℝ] E := (L.isometryOfInner hinner).toLinearIsometryEquiv rfl
    let f : E ≃ᵃⁱ[ℝ] E := (AffineIsometryEquiv.vaddConst ℝ (p i₀)).symm.trans
      (Le.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ (q i₀)))
    have hf : ∀ x, f x = L (x - p i₀) + q i₀ := fun x => rfl
    refine ⟨f.toIsometryEquiv, fun i => ?_⟩
    change f (p i) = q i
    rw [hf]
    by_cases hi : i = i₀
    · subst hi
      simp
    · have := hL ⟨i, hi⟩
      simp only [u, v] at this
      rw [this, sub_add_cancel]
  · -- isometries are affine (Mazur–Ulam), and affine maps agreeing on a spanning set are equal
    intro f g hf hg
    have h₁ : f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap =
        g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap :=
      AffineMap.ext_on hspan (by
        rintro _ ⟨i, rfl⟩
        change f (p i) = g (p i)
        rw [hf i, hg i])
    ext x
    have := congrArg (fun F : E →ᵃ[ℝ] E => F x) h₁
    simpa using this
