module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-!
# Gascuel (1994): adding a constant to the new dissimilarities

O. Gascuel, *A note on Sattath and Tversky's, Saitou and Nei's, and Studier and Keppler's
algorithms for inferring phylogenies from evolutionary distances*, Mol. Biol. Evol. 11 (1994)
961–963.

Layer and Rhodes (Section 5) quote it: "one may add a constant (that is, a number independent of
`i`) to such a formula [the dissimilarities `δ_{vi}` of the new node `v`] without affecting the later
behavior of the criterion used for picking cherries". The criterion is that of neighbor joining,
`Q(i, j) = (r − 2) δ_{ij} − ∑_k δ_{ik} − ∑_k δ_{jk}` over the `r` active nodes.

* `njCriterion δ S`: the criterion on the active nodes `S`.
* `IsShift δ δ' S`: `δ'_{ij} = δ_{ij} + c_i + c_j` for distinct active nodes, the diagonal unchanged;
  `isShift_addConst`: adding a constant to the dissimilarities of one node is such a shift.
* `njCriterion_of_isShift`: a shift changes every value of the criterion by the same amount, so the
  pairs it picks are the same (`isMin_njCriterion_iff`).
* `isShift_join`: joining two nodes by the same formula in both keeps the shift, so the later
  behavior of the criterion is the same.

The proofs do not follow Gascuel's note, which was not consulted. They rest on the row sums of a
shift, `∑_{k ∈ S} δ'_{ik} = ∑_{k ∈ S} δ_{ik} + (|S| − 2) c_i + ∑_{k ∈ S} c_k` (`sum_shift`), so that
the shift changes every value `Q(i, j)` by `−2 ∑_{k ∈ S} c_k` (`njCriterion_of_shift`).
-/

@[expose] public noncomputable section

namespace External.Gascuel1994

open Finset
open scoped Classical

variable {ι : Type*}

/-- The neighbor joining criterion on the active nodes `S`:
`Q(i, j) = (|S| − 2) δ_{ij} − ∑_{k ∈ S} δ_{ik} − ∑_{k ∈ S} δ_{jk}`. -/
def njCriterion (δ : ι → ι → ℝ) (S : Finset ι) (i j : ι) : ℝ :=
  ((S.card : ℝ) - 2) * δ i j - ∑ k ∈ S, δ i k - ∑ k ∈ S, δ j k

/-- `δ'` is `δ` shifted on the active nodes `S`: `δ'_{ij} = δ_{ij} + c_i + c_j` for distinct
`i, j ∈ S`, and `δ'_{ii} = δ_{ii}`. -/
def IsShift (δ δ' : ι → ι → ℝ) (S : Finset ι) : Prop :=
  ∃ c : ι → ℝ, (∀ i ∈ S, δ' i i = δ i i) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ' i j = δ i j + c i + c j

/-- Adding the constant `c` to the dissimilarities between the node `v` and the other nodes. -/
def addConst (δ : ι → ι → ℝ) (v : ι) (c : ℝ) : ι → ι → ℝ :=
  fun i j => if (i = v ∨ j = v) ∧ i ≠ j then δ i j + c else δ i j

/-- Adding `c` to the dissimilarities of `v` is the shift by `c` at `v` and by `0` elsewhere. -/
theorem addConst_eq (δ : ι → ι → ℝ) (v : ι) (c : ℝ) {i j : ι} (hij : i ≠ j) :
    addConst δ v c i j = δ i j + (if i = v then c else 0) + (if j = v then c else 0) := by
  by_cases hi : i = v
  · subst hi
    simp [addConst, hij, Ne.symm hij]
  · by_cases hj : j = v
    · subst hj
      simp [addConst, hi]
    · simp [addConst, hi, hj]

theorem isShift_addConst (δ : ι → ι → ℝ) (v : ι) (c : ℝ) (S : Finset ι) :
    IsShift δ (addConst δ v c) S :=
  ⟨fun i => if i = v then c else 0, fun i _ => by simp [addConst],
    fun _ _ _ _ hij => addConst_eq δ v c hij⟩

/-- The row sums of a shift: `∑_{k ∈ S} δ'_{ik} = ∑_{k ∈ S} δ_{ik} + (|S| − 2) c_i + ∑_{k ∈ S} c_k`. -/
theorem sum_shift {δ δ' : ι → ι → ℝ} {S : Finset ι} {c : ι → ℝ}
    (h0 : ∀ i ∈ S, δ' i i = δ i i) (h1 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ' i j = δ i j + c i + c j)
    {i : ι} (hi : i ∈ S) :
    ∑ k ∈ S, δ' i k = ∑ k ∈ S, δ i k + ((S.card : ℝ) - 2) * c i + ∑ k ∈ S, c k := by
  rw [← Finset.add_sum_erase S (δ' i) hi, ← Finset.add_sum_erase S (δ i) hi,
    ← Finset.add_sum_erase S c hi,
    Finset.sum_congr rfl fun k hk =>
      h1 i hi k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hi,
    h0 i hi, nsmul_eq_mul, Nat.cast_sub (Finset.card_pos.2 ⟨i, hi⟩)]
  push_cast
  ring

/-- A shift by `c` changes every value of the criterion on distinct active nodes by
`−2 ∑_{k ∈ S} c_k`. -/
theorem njCriterion_of_shift {δ δ' : ι → ι → ℝ} {S : Finset ι} {c : ι → ℝ}
    (h0 : ∀ i ∈ S, δ' i i = δ i i) (h1 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ' i j = δ i j + c i + c j)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    njCriterion δ' S i j = njCriterion δ S i j - 2 * ∑ k ∈ S, c k := by
  rw [njCriterion, njCriterion, sum_shift h0 h1 hi, sum_shift h0 h1 hj, h1 i hi j hj hij]
  ring

/-- A shift changes every value of the criterion on distinct active nodes by the same amount. -/
theorem njCriterion_of_isShift {δ δ' : ι → ι → ℝ} {S : Finset ι} (h : IsShift δ δ' S) :
    ∃ C : ℝ, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → njCriterion δ' S i j = njCriterion δ S i j + C := by
  obtain ⟨c, h0, h1⟩ := h
  exact ⟨-(2 * ∑ k ∈ S, c k), fun i hi j hj hij => by
    rw [njCriterion_of_shift h0 h1 hi hj hij, sub_eq_add_neg]⟩

/-- **Gascuel (1994)**, as Layer and Rhodes quote it (`gascuel1994:shift`): adding a constant to the
dissimilarities of one node changes every value of the criterion by `−2c`. -/
theorem njCriterion_addConst (δ : ι → ι → ℝ) {S : Finset ι} {v : ι} (hv : v ∈ S) (c : ℝ) {i j : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    njCriterion (addConst δ v c) S i j = njCriterion δ S i j - 2 * c := by
  rw [njCriterion_of_shift (c := fun i => if i = v then c else 0) (fun i _ => by simp [addConst])
    (fun _ _ _ _ hij => addConst_eq δ v c hij) hi hj hij,
    Finset.sum_eq_single v (fun k _ hk => by simp [hk]) (fun h => absurd hv h)]
  simp

/-- The criterion picks the same pairs after a shift. -/
theorem isMin_njCriterion_iff {δ δ' : ι → ι → ℝ} {S : Finset ι} (h : IsShift δ δ' S) {a b : ι}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → njCriterion δ' S a b ≤ njCriterion δ' S i j) ↔
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → njCriterion δ S a b ≤ njCriterion δ S i j) := by
  obtain ⟨C, hC⟩ := njCriterion_of_isShift h
  refine forall₂_congr fun i hi => forall₂_congr fun j hj => imp_congr_right fun hij => ?_
  rw [hC a ha b hb hab, hC i hi j hj hij, add_le_add_iff_right]

/-- Joining the nodes `a` and `b` into the node `u`, with the dissimilarities
`δ_{ui} = l δ_{ai} + (1 − l) δ_{bi}`. -/
def join (δ : ι → ι → ℝ) (a b u : ι) (l : ℝ) : ι → ι → ℝ :=
  fun i j =>
    if i = u ∧ j = u then 0
    else if i = u then l * δ a j + (1 - l) * δ b j
    else if j = u then l * δ a i + (1 - l) * δ b i
    else δ i j

/-- **Gascuel (1994)**, the later behavior: joining two nodes by the same formula keeps a shift, on
the new active nodes. -/
theorem isShift_join {δ δ' : ι → ι → ℝ} {S : Finset ι} (h : IsShift δ δ' S) {a b u : ι}
    (ha : a ∈ S) (hb : b ∈ S) (hu : u ∉ S \ {a, b}) (l : ℝ) :
    IsShift (join δ a b u l) (join δ' a b u l) (insert u (S \ {a, b})) := by
  -- the new node is shifted by `l c_a + (1 − l) c_b`, the others as before; this does not use
  -- that `u` is not an active node
  have _ := hu
  obtain ⟨c, h0, h1⟩ := h
  have mem : ∀ k ∈ insert u (S \ {a, b}), k ≠ u → k ∈ S ∧ k ≠ a ∧ k ≠ b := by
    intro k hk hku
    simp only [mem_insert, mem_sdiff, mem_singleton] at hk
    tauto
  refine ⟨fun x => if x = u then l * c a + (1 - l) * c b else c x, fun i hi => ?_,
    fun i hi j hj hij => ?_⟩
  · by_cases hiu : i = u
    · simp [join, hiu]
    · simp [join, hiu, h0 i (mem i hi hiu).1]
  · by_cases hiu : i = u
    · have hju : j ≠ u := hiu ▸ Ne.symm hij
      obtain ⟨hjS, hja, hjb⟩ := mem j hj hju
      simp only [join, hiu, hju, and_false, ↓reduceIte]
      rw [h1 a ha j hjS (Ne.symm hja), h1 b hb j hjS (Ne.symm hjb)]
      ring
    · obtain ⟨hiS, hia, hib⟩ := mem i hi hiu
      by_cases hju : j = u
      · simp only [join, hiu, hju, false_and, ↓reduceIte]
        rw [h1 a ha i hiS (Ne.symm hia), h1 b hb i hiS (Ne.symm hib)]
        ring
      · simp only [join, hiu, hju, and_false, ↓reduceIte]
        exact h1 i hiS j (mem j hj hju).1 hij

end External.Gascuel1994
