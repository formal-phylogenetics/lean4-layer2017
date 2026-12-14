module

public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Vectors centered at their centroid

* `Finset.sum_sub_inv_card_smul_sum`: the vectors `p i - c`, for `c` the centroid of the `p i`, sum
  to `0`.
* `finrank_span_range_le_of_sum_eq_zero`: vectors indexed by `ι` that sum to `0` span a space of
  dimension at most `|ι| - 1`.
* `AffineIndependent.finrank_span_range_sub_centroid`: for affinely independent points `p i`, the
  vectors `p i - c` span a space of dimension exactly `|ι| - 1`.
-/

@[expose] public section

open Module Submodule

variable {ι : Type*} [Fintype ι]

/-- The vectors `p i - c`, for `c` the centroid of the `p i`, sum to `0`. -/
theorem Finset.sum_sub_inv_card_smul_sum {k M : Type*} [DivisionRing k] [CharZero k]
    [AddCommGroup M] [Module k M] (p : ι → M) :
    ∑ i, (p i - (Fintype.card ι : k)⁻¹ • ∑ j, p j) = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp
  | inr _ =>
    have hn : (Fintype.card ι : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
      smul_smul, mul_inv_cancel₀ hn, one_smul, sub_self]

/-- Vectors indexed by `ι` that sum to `0` span a space of dimension at most `|ι| - 1`. -/
theorem finrank_span_range_le_of_sum_eq_zero {K M : Type*} [DivisionRing K] [AddCommGroup M]
    [Module K M] (v : ι → M) (h : ∑ i, v i = 0) :
    finrank K (span K (Set.range v)) ≤ Fintype.card ι - 1 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ => rw [Set.range_eq_empty, span_empty, finrank_bot]; exact Nat.zero_le _
  | inr hn =>
    obtain ⟨i₀⟩ := hn
    have hle : span K (Set.range v) ≤ span K (Set.range fun i : {i // i ≠ i₀} => v i) := by
      rw [span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i₀
      · subst hi
        have hsum : v i = -∑ j : {j // j ≠ i}, v j := by
          rw [eq_neg_iff_add_eq_zero, ← h, ← Finset.add_sum_erase Finset.univ v (Finset.mem_univ i),
            Finset.sum_subtype (Finset.univ.erase i) (p := fun j => j ≠ i) (fun j => by simp)]
        rw [SetLike.mem_coe, hsum]
        exact neg_mem (sum_mem fun j _ => subset_span ⟨j, rfl⟩)
      · exact subset_span ⟨⟨i, hi⟩, rfl⟩
    have : FiniteDimensional K (span K (Set.range fun i : {i // i ≠ i₀} => v i)) :=
      FiniteDimensional.span_of_finite K (Set.finite_range _)
    calc finrank K (span K (Set.range v))
        ≤ finrank K (span K (Set.range fun i : {i // i ≠ i₀} => v i)) :=
          Submodule.finrank_mono hle
      _ ≤ Fintype.card {i // i ≠ i₀} := finrank_range_le_card _
      _ = Fintype.card ι - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- For affinely independent points `p i`, `i ∈ ι` nonempty, the vectors `p i - c`, for `c` the
centroid of the `p i`, span a space of dimension exactly `|ι| - 1`. -/
theorem AffineIndependent.finrank_span_range_sub_centroid {k M : Type*} [Field k] [CharZero k]
    [AddCommGroup M] [Module k M] [Nonempty ι] {p : ι → M} (hp : AffineIndependent k p) :
    finrank k (span k (Set.range fun i => p i - (Fintype.card ι : k)⁻¹ • ∑ j, p j)) =
      Fintype.card ι - 1 := by
  classical
  set z : ι → M := fun i => p i - (Fintype.card ι : k)⁻¹ • ∑ j, p j
  refine le_antisymm (finrank_span_range_le_of_sum_eq_zero z (Finset.sum_sub_inv_card_smul_sum p))
    ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hli := (affineIndependent_iff_linearIndependent_vsub k p i₀).1 hp
  have hle : span k (Set.range fun i : {x // x ≠ i₀} => (p i -ᵥ p i₀ : M)) ≤
      span k (Set.range z) := by
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    have : (p i -ᵥ p i₀ : M) = z i - z i₀ := by
      simp only [vsub_eq_sub, z, sub_sub_sub_cancel_right]
    simp only [SetLike.mem_coe]
    rw [this]
    exact sub_mem (subset_span ⟨i, rfl⟩) (subset_span ⟨i₀, rfl⟩)
  have : FiniteDimensional k (span k (Set.range z)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range _)
  calc Fintype.card ι - 1 = Fintype.card {x // x ≠ i₀} := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    _ = finrank k (span k (Set.range fun i : {x // x ≠ i₀} => (p i -ᵥ p i₀ : M))) :=
        (finrank_span_eq_card hli).symm
    _ ≤ finrank k (span k (Set.range z)) := Submodule.finrank_mono hle
