module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic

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

theorem isShift_addConst (δ : ι → ι → ℝ) (v : ι) (c : ℝ) (S : Finset ι) :
    IsShift δ (addConst δ v c) S := by
  sorry

/-- A shift changes every value of the criterion on distinct active nodes by the same amount. -/
theorem njCriterion_of_isShift {δ δ' : ι → ι → ℝ} {S : Finset ι} (h : IsShift δ δ' S) :
    ∃ C : ℝ, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → njCriterion δ' S i j = njCriterion δ S i j + C := by
  sorry

/-- **Gascuel (1994)**, as Layer and Rhodes quote it (`gascuel1994:shift`): adding a constant to the
dissimilarities of one node changes every value of the criterion by `−2c`. -/
theorem njCriterion_addConst (δ : ι → ι → ℝ) {S : Finset ι} {v : ι} (hv : v ∈ S) (c : ℝ) {i j : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    njCriterion (addConst δ v c) S i j = njCriterion δ S i j - 2 * c := by
  sorry

/-- The criterion picks the same pairs after a shift. -/
theorem isMin_njCriterion_iff {δ δ' : ι → ι → ℝ} {S : Finset ι} (h : IsShift δ δ' S) {a b : ι}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → njCriterion δ' S a b ≤ njCriterion δ' S i j) ↔
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → njCriterion δ S a b ≤ njCriterion δ S i j) := by
  sorry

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
  sorry

end External.Gascuel1994
