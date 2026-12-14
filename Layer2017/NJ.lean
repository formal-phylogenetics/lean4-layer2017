module

public import Layer2017.Features
public import Layer2017.Quartet
public import Layer2017.External.Gascuel1994.Criterion
public import Layer2017.External.Gascuel1997.Variance
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Convex.Combination

/-!
# Section 5: Relationship to NJ and BIONJ

When NJ or BIONJ joins the taxa `x₁` and `x₂` into a node `v`, both set `δ_{vi} = λ δ_{1i} +
(1 − λ) δ_{2i}` (Eq. (2)); NJ takes `λ = 1/2`, BIONJ the minimizer of `f` (Eq. (3)). For
dissimilarities `δ_{ij} = ‖z_i − z_j‖²` of a point configuration:

* `njUpdate_eq` (`sec5:dvi`): `δ_{vi} = ‖λz₁ + (1 − λ)z₂ − z_i‖² + λ(1 − λ)‖z₁ − z₂‖²`;
  `njUpdate_sub_njUpdateTilde`, `isShift_njUpdateTilde` (`sec5:drop`): the last term does not depend
  on `i`, and dropping it leads to the same topology (Gascuel 1994).
* `dist_segmentPoint` (`sec5:segment`): `v` corresponds to the point `λz₁ + (1 − λ)z₂`, at proportion
  `λ` of the way from `z₂` to `z₁`.
* `njUpdateTilde_sub`, `njUpdateTilde_sub_sub`, `njUpdateTilde_sub_eq`, `njUpdate_sub_eq`,
  `isShift_join_lambda` (`sec5:any-lambda`): for a tree metric, `δ̃_{vi}(λ₁) − δ̃_{vi}(λ₂)` does not
  depend on `i`, so that the matrices joined with any two values of `λ` differ by a shift, and lead to
  the same topology.
* `bionjObjective_eq` (`sec5:f`): `f(λ) = ∑_i ‖λz₁ + (1 − λ)z₂ − z_i‖²`.
* `bionjObjective_eq_centroid`, `deriv_bionjObjective`, `isMinOn_bionjObjective_iff`
  (`sec5:centroid`): `f` and `f̃(λ) = ‖λz₁ + (1 − λ)z₂ − c‖²`, with `c` the centroid of the other
  points, have the same minimizer, their derivatives agreeing up to the factor `n − 2`.
* `bionj_variance` (`sec5:variance`): the terms of `f` are the variances of the `δ_{vi}` in the model
  of Gascuel (1997).
* `gObjective_eq`, `isMinOn_gObjective`, `exists_isMinOn_gObjective` (`sec5:g`): for a tree
  metric, the closest point of the segment to the convex span of the other points is the closest
  point to their centroid, so BIONJ and the third algorithm produce the same `λ`.
* `norm_sum_smul_eq` (`sec5:layer2014`): the objective `g` is expressed by the dissimilarities.
* `fig3_orthogonal`, `fig3_not_orthogonal` (`fig:bionj`, Figure 3): the segment
  `Ψ(x₁)Ψ(x₂)` is orthogonal to all directions of the polyhedron of the other taxa; the caption says
  so of the segment from `p` to the centroid too, which is false: on a quartet tree the dot product
  is `1/2`, computed from the Gram matrix of `Ψ_4` (`inner_sqrtEmbedding`).
-/

@[expose] public noncomputable section

namespace Layer2017

open Finset Layer2017Challenge Module Real
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The dissimilarities of a point configuration: `δ_{ij} = ‖z_i − z_j‖²`. -/
def sqDist (z : ι → E) (i j : ι) : ℝ := ‖z i - z j‖ ^ 2

/-- The point `λz₁ + (1 − λ)z₂` of the segment between `z₁` and `z₂`. -/
def segmentPoint (z : ι → E) (x₁ x₂ : ι) (l : ℝ) : E := l • z x₁ + (1 - l) • z x₂

/-- The alternative formula `δ̃_{vi} = ‖λz₁ + (1 − λ)z₂ − z_i‖²`. -/
def njUpdateTilde (z : ι → E) (x₁ x₂ : ι) (l : ℝ) (i : ι) : ℝ := ‖segmentPoint z x₁ x₂ l - z i‖ ^ 2

omit [Fintype ι] in
/-- Section 5 (`sec5:dvi`): the formula (2) for the dissimilarities of a configuration,
`δ_{vi} = λ‖z₁ − z_i‖² + (1 − λ)‖z₂ − z_i‖² = ‖λz₁ + (1 − λ)z₂ − z_i‖² + λ(1 − λ)‖z₁ − z₂‖²`. -/
theorem njUpdate_eq (z : ι → E) (x₁ x₂ : ι) (l : ℝ) (i : ι) :
    njUpdate (sqDist z) x₁ x₂ l i =
      ‖segmentPoint z x₁ x₂ l - z i‖ ^ 2 + l * (1 - l) * ‖z x₁ - z x₂‖ ^ 2 := by
  -- expand the squared norms into inner products of `z₁`, `z₂` and `z_i`
  simp only [njUpdate, sqDist, segmentPoint, ← real_inner_self_eq_norm_sq, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (z x₁) (z x₂), real_inner_comm (z x₁) (z i), real_inner_comm (z x₂) (z i)]
  ring

omit [Fintype ι] in
/-- Section 5 (`sec5:drop`): the last term is independent of `i`. -/
theorem njUpdate_sub_njUpdateTilde (z : ι → E) (x₁ x₂ : ι) (l : ℝ) (i : ι) :
    njUpdate (sqDist z) x₁ x₂ l i - njUpdateTilde z x₁ x₂ l i = l * (1 - l) * ‖z x₁ - z x₂‖ ^ 2 := by
  rw [njUpdate_eq, njUpdateTilde]
  ring

omit [Fintype ι] in
/-- Section 5 (`sec5:drop`): dropping the last term leads to the same tree topology: after the join,
the two matrices differ by a constant added to the dissimilarities of the new node, which does not
affect the later behavior of the criterion (Gascuel 1994). -/
theorem isShift_njUpdateTilde (z : ι → E) {x₁ x₂ v : ι} (l : ℝ) (S : Finset ι) :
    External.Gascuel1994.IsShift
      (fun i j => if i = v ∧ j ≠ v then njUpdateTilde z x₁ x₂ l j
        else if j = v ∧ i ≠ v then njUpdateTilde z x₁ x₂ l i else sqDist z i j)
      (fun i j => if i = v ∧ j ≠ v then njUpdate (sqDist z) x₁ x₂ l j
        else if j = v ∧ i ≠ v then njUpdate (sqDist z) x₁ x₂ l i else sqDist z i j) S := by
  -- the shift by `λ(1 − λ)‖z₁ − z₂‖²` at the node `v`, and by `0` elsewhere
  refine ⟨fun i => if i = v then l * (1 - l) * ‖z x₁ - z x₂‖ ^ 2 else 0, fun i _ => by simp,
    fun i _ j _ hij => ?_⟩
  have key := njUpdate_sub_njUpdateTilde z x₁ x₂ l
  by_cases hi : i = v
  · have hj : j ≠ v := hi ▸ Ne.symm hij
    simp only [hi, hj, ne_eq, not_false_eq_true, and_self, ↓reduceIte, add_zero]
    linarith [key j]
  · by_cases hj : j = v
    · simp only [hi, hj, ne_eq, not_false_eq_true, and_self, false_and, ↓reduceIte]
      linarith [key i]
    · simp [hi, hj]

omit [Fintype ι] in
/-- Section 5 (`sec5:segment`): the point `λz₁ + (1 − λ)z₂` lies on the segment between `z₁` and
`z₂`, at proportion `λ` of the way from `z₂` to `z₁`. -/
theorem dist_segmentPoint (z : ι → E) (x₁ x₂ : ι) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    dist (z x₂) (segmentPoint z x₁ x₂ l) = l * dist (z x₂) (z x₁) ∧
      dist (segmentPoint z x₁ x₂ l) (z x₁) = (1 - l) * dist (z x₂) (z x₁) := by
  have e₁ : z x₂ - segmentPoint z x₁ x₂ l = l • (z x₂ - z x₁) := by
    simp only [segmentPoint, smul_sub, sub_smul, one_smul]
    abel
  have e₂ : segmentPoint z x₁ x₂ l - z x₁ = (1 - l) • (z x₂ - z x₁) := by
    simp only [segmentPoint, smul_sub, sub_smul, one_smul]
    abel
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, e₁, e₂, norm_smul, norm_smul,
    Real.norm_of_nonneg h0, Real.norm_of_nonneg (sub_nonneg.2 h1)]
  exact ⟨rfl, rfl⟩

omit [Fintype ι] in
/-- Section 5 (`sec5:any-lambda`): `δ̃_{vi}(λ₁) − δ̃_{vi}(λ₂) =
((λ₁ − λ₂)z₁ − (λ₁ − λ₂)z₂) · ((λ₁ + λ₂)z₁ + (2 − λ₁ − λ₂)z₂ − 2z_i)`. -/
theorem njUpdateTilde_sub (z : ι → E) (x₁ x₂ : ι) (l₁ l₂ : ℝ) (i : ι) :
    njUpdateTilde z x₁ x₂ l₁ i - njUpdateTilde z x₁ x₂ l₂ i =
      ⟪(l₁ - l₂) • z x₁ - (l₁ - l₂) • z x₂,
        (l₁ + l₂) • z x₁ + (2 - l₁ - l₂) • z x₂ - (2 : ℝ) • z i⟫ := by
  simp only [njUpdateTilde, segmentPoint, ← real_inner_self_eq_norm_sq, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (z x₁) (z x₂), real_inner_comm (z x₁) (z i), real_inner_comm (z x₂) (z i)]
  ring

omit [Fintype ι] in
/-- Section 5 (`sec5:any-lambda`): `(δ̃_{vi}(λ₁) − δ̃_{vi}(λ₂)) − (δ̃_{vj}(λ₁) − δ̃_{vj}(λ₂)) =
(λ₁ − λ₂)(z₁ − z₂) · 2(z_j − z_i)`. The paper prints `2(z_i − z_j)` [sic], which has the opposite
sign; the step only uses that the product vanishes. -/
theorem njUpdateTilde_sub_sub (z : ι → E) (x₁ x₂ : ι) (l₁ l₂ : ℝ) (i j : ι) :
    (njUpdateTilde z x₁ x₂ l₁ i - njUpdateTilde z x₁ x₂ l₂ i) -
        (njUpdateTilde z x₁ x₂ l₁ j - njUpdateTilde z x₁ x₂ l₂ j) =
      (l₁ - l₂) * ⟪z x₁ - z x₂, (2 : ℝ) • (z j - z i)⟫ := by
  rw [njUpdateTilde_sub, njUpdateTilde_sub]
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right, inner_sub_left,
    real_inner_smul_left]
  ring

variable {V X : Type*} [Fintype V] [Fintype X] {T : SimpleGraph V} {w : Sym2 V → ℝ}

/-- Corollary 1 (a), as Section 5 uses it: when `{x₁, x₂}` is a generalized split of the tree (as a
cherry is), for any configuration `z` of the taxa with the dissimilarities of the tree metric, the
segment `z₁z₂` is orthogonal to all directions `z_i − z_j` among the other taxa. The dot products of
differences are determined by the distances, so they are those of the square root embedding, whose
spans are orthogonal by Corollary 1. -/
theorem inner_sub_eq_zero_of_split {φ : X → V} (hT : IsPhyloTree T φ)
    (hw : ∀ e ∈ T.edgeSet, 0 < w e) {z : X → E}
    (hz : ∀ x y, ‖z x - z y‖ ^ 2 = treeDist T w (φ x) (φ y)) {x₁ x₂ : X}
    (hs : IsGeneralizedSplit T φ {x₁, x₂}) {i j : X} (hi : i ∉ ({x₁, x₂} : Set X))
    (hj : j ∉ ({x₁, x₂} : Set X)) : ⟪z x₁ - z x₂, z i - z j⟫ = 0 := by
  obtain ⟨hn₁, hn₂⟩ := IsGeneralizedSplit.nonempty hs
  have hortho := (corollary1 hT hw (φ x₁) hn₁ hn₂).1.1 hs
  have hz' : ⟪z x₁ - z x₂, z i - z j⟫ =
      ⟪sqrtEmbedding T w (φ x₁) (φ x₁) - sqrtEmbedding T w (φ x₁) (φ x₂),
        sqrtEmbedding T w (φ x₁) (φ i) - sqrtEmbedding T w (φ x₁) (φ j)⟫ := by
    have e₁ := norm_sub_sq_four_eq (z x₁) (z x₂) (z j) (z i)
    have e₂ := norm_sub_sq_four_eq (sqrtEmbedding T w (φ x₁) (φ x₁))
      (sqrtEmbedding T w (φ x₁) (φ x₂)) (sqrtEmbedding T w (φ x₁) (φ j))
      (sqrtEmbedding T w (φ x₁) (φ i))
    rw [hz, hz, hz, hz] at e₁
    rw [norm_sub_sq_sqrtEmbedding hT.1 hw, norm_sub_sq_sqrtEmbedding hT.1 hw,
      norm_sub_sq_sqrtEmbedding hT.1 hw, norm_sub_sq_sqrtEmbedding hT.1 hw] at e₂
    linarith
  rw [hz']
  exact hortho.inner_eq
    (vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem _ (Set.mem_insert _ _))
      (Set.mem_image_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    (vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem _ hi) (Set.mem_image_of_mem _ hj))

/-- **Figure 3** (`fig:bionj`): "The two line segments drawn here would then be orthogonal to all
directions in that polyhedron". For the segment `Ψ(x₁)Ψ(x₂)` this holds: when `{x₁, x₂}` is a
generalized split, it is orthogonal to the directions `Ψ(x_i) − Ψ(x_j)` of the polyhedron of the other
taxa. For the segment from `p` to the centroid it fails (`fig3_not_orthogonal`). -/
theorem fig3_orthogonal {φ : X → V} (hT : IsPhyloTree T φ) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    (v : V) {x₁ x₂ : X} (hs : IsGeneralizedSplit T φ {x₁, x₂}) {i j : X}
    (hi : i ∉ ({x₁, x₂} : Set X)) (hj : j ∉ ({x₁, x₂} : Set X)) :
    ⟪sqrtEmbedding T w v (φ x₁) - sqrtEmbedding T w v (φ x₂),
      sqrtEmbedding T w v (φ i) - sqrtEmbedding T w v (φ j)⟫ = 0 :=
  inner_sub_eq_zero_of_split hT hw (fun x y => norm_sub_sq_sqrtEmbedding hT.1 hw v (φ x) (φ y)) hs
    hi hj

/-- Section 5 (`sec5:any-lambda`): for a tree metric, when `x₁` and `x₂` form a generalized split,
`δ_{vi}(λ₁) − δ_{vi}(λ₂)` does not depend on `i`. -/
theorem njUpdate_sub_eq {φ : X → V} (hT : IsPhyloTree T φ) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    {x₁ x₂ : X} (hs : IsGeneralizedSplit T φ {x₁, x₂}) (l₁ l₂ : ℝ) {i j : X}
    (hi : i ∉ ({x₁, x₂} : Set X)) (hj : j ∉ ({x₁, x₂} : Set X)) :
    njUpdate (fun x y => treeDist T w (φ x) (φ y)) x₁ x₂ l₁ i -
        njUpdate (fun x y => treeDist T w (φ x) (φ y)) x₁ x₂ l₂ i =
      njUpdate (fun x y => treeDist T w (φ x) (φ y)) x₁ x₂ l₁ j -
        njUpdate (fun x y => treeDist T w (φ x) (φ y)) x₁ x₂ l₂ j := by
  have h4 := (four_point hT hw hs (x₁ := x₁) (x₂ := x₂) (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hi hj).2
  simp only [njUpdate]
  linear_combination (l₁ - l₂) * h4

/-- Section 5 (`sec5:any-lambda`): for a tree metric, when `x₁` and `x₂` form a generalized split,
the matrices obtained by joining them with two values of `λ` differ by a constant added to the
dissimilarities of the new node, which keeps the later behavior of the criterion (Gascuel 1994):
any choice of `λ` leads to the same tree topology. The new node takes the place of `x₁`. -/
theorem isShift_join_lambda {φ : X → V} (hT : IsPhyloTree T φ) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    {x₁ x₂ : X} (hs : IsGeneralizedSplit T φ {x₁, x₂}) (l₁ l₂ : ℝ) :
    External.Gascuel1994.IsShift
      (External.Gascuel1994.join (fun x y => treeDist T w (φ x) (φ y)) x₁ x₂ x₁ l₁)
      (External.Gascuel1994.join (fun x y => treeDist T w (φ x) (φ y)) x₁ x₂ x₁ l₂)
      (univ \ {x₂}) := by
  set δ := fun x y => treeDist T w (φ x) (φ y)
  -- the diagonal is `0` at the new node and unchanged elsewhere
  have hdiag : ∀ (l : ℝ) i, External.Gascuel1994.join δ x₁ x₂ x₁ l i i =
      if i = x₁ then 0 else δ i i := fun l i => by
    by_cases hi : i = x₁ <;> simp [External.Gascuel1994.join, hi]
  -- off the new node nothing changes
  have hoff : ∀ (l : ℝ) i j, i ≠ x₁ → j ≠ x₁ → External.Gascuel1994.join δ x₁ x₂ x₁ l i j = δ i j :=
    fun l i j hi hj => by simp [External.Gascuel1994.join, hi, hj]
  have hnew : ∀ (l : ℝ) j, j ≠ x₁ →
      External.Gascuel1994.join δ x₁ x₂ x₁ l x₁ j = njUpdate δ x₁ x₂ l j ∧
        External.Gascuel1994.join δ x₁ x₂ x₁ l j x₁ = njUpdate δ x₁ x₂ l j := fun l j hj => by
    simp [External.Gascuel1994.join, hj, njUpdate]
  have hmem : ∀ j ∈ univ \ {x₂}, j ≠ x₁ → j ∉ ({x₁, x₂} : Set X) := fun j hj hj₁ => by
    simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at hj
    simp [hj, hj₁]
  by_cases hex : ∃ j₀, j₀ ∉ ({x₁, x₂} : Set X)
  · -- the shift at the new node is the change at any other taxon `j₀`
    obtain ⟨j₀, hj₀⟩ := hex
    refine ⟨fun x => if x = x₁ then njUpdate δ x₁ x₂ l₂ j₀ - njUpdate δ x₁ x₂ l₁ j₀ else 0,
      fun i _ => by rw [hdiag, hdiag], fun i hi j hj hij => ?_⟩
    have hsub := fun k (hk : k ∉ ({x₁, x₂} : Set X)) =>
      njUpdate_sub_eq (w := w) hT hw hs l₂ l₁ hk hj₀
    by_cases hi₁ : i = x₁
    · subst hi₁
      have hj₁ : j ≠ i := Ne.symm hij
      rw [(hnew l₁ j hj₁).1, (hnew l₂ j hj₁).1]
      simp only [hj₁, ↓reduceIte, add_zero]
      linarith [hsub j (hmem j hj hj₁)]
    · by_cases hj₁ : j = x₁
      · subst hj₁
        rw [(hnew l₁ i hi₁).2, (hnew l₂ i hi₁).2]
        simp only [hi₁, ↓reduceIte]
        linarith [hsub i (hmem i hi hi₁)]
      · rw [hoff l₁ i j hi₁ hj₁, hoff l₂ i j hi₁ hj₁]
        simp [hi₁, hj₁]
  · -- every taxon is `x₁` or `x₂`, so no two distinct active nodes remain
    push Not at hex
    refine ⟨fun _ => 0, fun i _ => by rw [hdiag, hdiag], fun i hi j hj hij => ?_⟩
    exfalso
    have ki := hex i
    have kj := hex j
    simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at hi hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hi, hj, or_false] at ki kj
    exact hij (ki.trans kj.symm)

/-- Section 5 (`sec5:any-lambda`): for a dissimilarity that is a tree metric, when the joined taxa
`x₁`, `x₂` form a generalized split (as a cherry does), `δ̃_{vi}(λ₁) − δ̃_{vi}(λ₂)` is independent of
`i`. -/
theorem njUpdateTilde_sub_eq {φ : X → V} (hT : IsPhyloTree T φ) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    {z : X → E} (hz : ∀ x y, ‖z x - z y‖ ^ 2 = treeDist T w (φ x) (φ y)) {x₁ x₂ : X}
    (hs : IsGeneralizedSplit T φ {x₁, x₂}) (l₁ l₂ : ℝ) {i j : X} (hi : i ∉ ({x₁, x₂} : Set X))
    (hj : j ∉ ({x₁, x₂} : Set X)) :
    njUpdateTilde z x₁ x₂ l₁ i - njUpdateTilde z x₁ x₂ l₂ i =
      njUpdateTilde z x₁ x₂ l₁ j - njUpdateTilde z x₁ x₂ l₂ j := by
  have h := njUpdateTilde_sub_sub z x₁ x₂ l₁ l₂ i j
  rw [real_inner_smul_right, inner_sub_eq_zero_of_split hT hw hz hs hj hi, mul_zero,
    mul_zero] at h
  linarith

/-- Section 5 (`sec5:f`): the objective (3) of BIONJ is
`f(λ) = ∑_{i ≥ 3} ‖λz₁ + (1 − λ)z₂ − z_i‖²`. -/
theorem bionjObjective_eq (z : ι → E) (x₁ x₂ : ι) (l : ℝ) :
    bionjObjective (sqDist z) x₁ x₂ l = ∑ i ∈ univ \ {x₁, x₂}, ‖segmentPoint z x₁ x₂ l - z i‖ ^ 2 := by
  rw [bionjObjective]
  refine sum_congr rfl fun i _ => ?_
  simp only [sqDist, segmentPoint, ← real_inner_self_eq_norm_sq, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (z x₁) (z x₂), real_inner_comm (z x₁) (z i), real_inner_comm (z x₂) (z i)]
  ring

/-- The centroid of the points other than `z₁` and `z₂`. -/
def centroidRest (z : ι → E) (x₁ x₂ : ι) : E :=
  ((univ \ {x₁, x₂} : Finset ι).card : ℝ)⁻¹ • ∑ i ∈ univ \ {x₁, x₂}, z i

/-- The objective `f̃(λ) = ‖λz₁ + (1 − λ)z₂ − c‖²`, with `c` the centroid of the other points. -/
def centroidObjective (z : ι → E) (x₁ x₂ : ι) (l : ℝ) : ℝ :=
  ‖segmentPoint z x₁ x₂ l - centroidRest z x₁ x₂‖ ^ 2

/-- Section 5 (`sec5:centroid`): `f(λ) = (n − 2) f̃(λ) + C`, with `C` independent of `λ`. -/
theorem bionjObjective_eq_centroid (z : ι → E) {x₁ x₂ : ι} (h : x₁ ≠ x₂) :
    ∃ C : ℝ, ∀ l, bionjObjective (sqDist z) x₁ x₂ l =
      ((Fintype.card ι : ℝ) - 2) * centroidObjective z x₁ x₂ l + C := by
  -- with `c` the centroid, `∑ ‖p − z_i‖² = (n − 2)‖p − c‖² + ∑ ‖c − z_i‖²`, as `∑ (c − z_i) = 0`
  have hcard : ((univ \ {x₁, x₂} : Finset ι).card : ℝ) = (Fintype.card ι : ℝ) - 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair h,
      Nat.cast_sub (by simpa [card_pair h] using card_le_univ ({x₁, x₂} : Finset ι))]
    push_cast
    ring
  have hsum : ∑ i ∈ univ \ {x₁, x₂}, (centroidRest z x₁ x₂ - z i) = 0 := by
    rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, centroidRest]
    rcases (univ \ {x₁, x₂} : Finset ι).eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    · rw [smul_inv_smul₀ (by exact_mod_cast h0.card_pos.ne'), sub_self]
  refine ⟨∑ i ∈ univ \ {x₁, x₂}, ‖centroidRest z x₁ x₂ - z i‖ ^ 2, fun l => ?_⟩
  rw [bionjObjective_eq, centroidObjective, ← hcard]
  have e : ∀ i, segmentPoint z x₁ x₂ l - z i =
      (segmentPoint z x₁ x₂ l - centroidRest z x₁ x₂) + (centroidRest z x₁ x₂ - z i) :=
    fun i => by abel
  simp only [e, norm_add_sq_real]
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← inner_sum, hsum,
    inner_zero_right, mul_zero, add_zero]

/-- Section 5 (`sec5:centroid`): the derivatives of `f` and `f̃` are the same up to the constant factor
`n − 2`, positive when there are at least three taxa. -/
theorem deriv_bionjObjective (z : ι → E) {x₁ x₂ : ι} (h : x₁ ≠ x₂) (l : ℝ) :
    deriv (bionjObjective (sqDist z) x₁ x₂) l =
      ((Fintype.card ι : ℝ) - 2) * deriv (centroidObjective z x₁ x₂) l := by
  obtain ⟨C, hC⟩ := bionjObjective_eq_centroid z h
  rw [show bionjObjective (sqDist z) x₁ x₂ =
      fun l => ((Fintype.card ι : ℝ) - 2) * centroidObjective z x₁ x₂ l + C from funext hC,
    deriv_add_const, deriv_const_mul_field]

/-- Section 5 (`sec5:centroid`): with at least three taxa, `f` and `f̃` have the same minimizers on
`[0, 1]`: BIONJ locates the point of the segment between `z₁` and `z₂` that is closest to the
centroid of the remaining points. -/
theorem isMinOn_bionjObjective_iff (z : ι → E) {x₁ x₂ : ι} (h : x₁ ≠ x₂)
    (hn : 3 ≤ Fintype.card ι) (l : ℝ) :
    IsMinOn (bionjObjective (sqDist z) x₁ x₂) (Set.Icc 0 1) l ↔
      IsMinOn (centroidObjective z x₁ x₂) (Set.Icc 0 1) l := by
  obtain ⟨C, hC⟩ := bionjObjective_eq_centroid z h
  have hpos : 0 < (Fintype.card ι : ℝ) - 2 := by
    have : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  simp only [isMinOn_iff, hC]
  refine forall₂_congr fun l' _ => ⟨fun h => le_of_mul_le_mul_left (by linarith) hpos,
    fun h => by nlinarith⟩

omit [Fintype ι] in
/-- Section 5 (`sec5:variance`): the terms of the objective (3) are the variances of the `δ_{vi}` in
the model of Gascuel (1997), where the variance of `δ_{ij}` is estimated by `δ_{ij}` and the
covariance of `δ_{1i}` and `δ_{2i}` is `½ (δ_{1i} + δ_{2i} − δ_{12})`. -/
theorem bionj_variance {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] (δ : ι → ι → ℝ) (x₁ x₂ i : ι) {Y₁ Y₂ : Ω → ℝ}
    (h₁ : MeasureTheory.MemLp Y₁ 2 P) (h₂ : MeasureTheory.MemLp Y₂ 2 P)
    (hv₁ : ProbabilityTheory.variance Y₁ P = δ x₁ i) (hv₂ : ProbabilityTheory.variance Y₂ P = δ x₂ i)
    (hcov : ProbabilityTheory.covariance Y₁ Y₂ P = (δ x₁ i + δ x₂ i - δ x₁ x₂) / 2) (l : ℝ) :
    ProbabilityTheory.variance (fun ω => l * Y₁ ω + (1 - l) * Y₂ ω) P =
      l ^ 2 * δ x₁ i + l * (1 - l) * (δ x₁ i + δ x₂ i - δ x₁ x₂) + (1 - l) ^ 2 * δ x₂ i := by
  exact External.Gascuel1997.variance_center_model h₁ h₂ hv₁ hv₂ hcov l

/-- The objective `g(λ, μ) = ‖λ₁z₁ + λ₂z₂ − ∑_{j ≥ 3} μ_j z_j‖²`: the squared distance between a
point of the span of `z₁, z₂` and one of the span of the remaining points. -/
def gObjective (z : ι → E) (x₁ x₂ : ι) (l : ℝ) (μ : ι → ℝ) : ℝ :=
  ‖segmentPoint z x₁ x₂ l - ∑ j ∈ univ \ {x₁, x₂}, μ j • z j‖ ^ 2

/-- The weights `μ_j ≥ 0` on the taxa other than `x₁, x₂`, with `∑_{j ≥ 3} μ_j = 1`. -/
def IsRestWeights (x₁ x₂ : ι) (μ : ι → ℝ) : Prop :=
  (∀ j ∈ univ \ {x₁, x₂}, 0 ≤ μ j) ∧ ∑ j ∈ univ \ {x₁, x₂}, μ j = 1

/-- Section 5 (`sec5:g`): for a configuration of a tree metric in which `{x₁, x₂}` is a generalized
split, `g(λ, μ) = f̃(λ) + G(μ)`: the objective separates. -/
theorem gObjective_eq {φ : X → V} (hT : IsPhyloTree T φ) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    {z : X → E} (hz : ∀ x y, ‖z x - z y‖ ^ 2 = treeDist T w (φ x) (φ y)) {x₁ x₂ : X}
    (hs : IsGeneralizedSplit T φ {x₁, x₂}) :
    ∃ G : (X → ℝ) → ℝ, ∀ l μ, IsRestWeights x₁ x₂ μ →
      gObjective z x₁ x₂ l μ = centroidObjective z x₁ x₂ l + G μ := by
  -- with `c` the centroid and `q = ∑ μ_j z_j`, `p − q = ((z₂ − c) + λ(z₁ − z₂)) + (c − q)`, where
  -- `z₁ − z₂` is orthogonal to `c − q`, a combination of the directions `z_i − z_j` of the others
  set c := centroidRest z x₁ x₂ with hc
  refine ⟨fun μ => 2 * ⟪z x₂ - c, c - ∑ j ∈ univ \ {x₁, x₂}, μ j • z j⟫ +
    ‖c - ∑ j ∈ univ \ {x₁, x₂}, μ j • z j‖ ^ 2, fun l μ hμ => ?_⟩
  have hmem : ∀ i ∈ (univ \ {x₁, x₂} : Finset X), i ∉ ({x₁, x₂} : Set X) := fun i hi => by
    simpa using hi
  have hne : (univ \ {x₁, x₂} : Finset X).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h0
    have := hμ.2
    rw [h0, sum_empty] at this
    exact zero_ne_one this
  obtain ⟨i₀, hi₀⟩ := hne
  -- `⟪z₁ − z₂, z_i⟫` is the same for all the other taxa
  have hconst : ∀ i ∈ (univ \ {x₁, x₂} : Finset X), ⟪z x₁ - z x₂, z i⟫ = ⟪z x₁ - z x₂, z i₀⟫ :=
    fun i hi => by
      have := inner_sub_eq_zero_of_split hT hw hz hs (hmem i hi) (hmem i₀ hi₀)
      rw [inner_sub_right] at this
      linarith
  have hcen : ⟪z x₁ - z x₂, c⟫ = ⟪z x₁ - z x₂, z i₀⟫ := by
    rw [hc, centroidRest, real_inner_smul_right, inner_sum, sum_congr rfl hconst, sum_const,
      nsmul_eq_mul, inv_mul_cancel_left₀ (by exact_mod_cast (card_pos.2 ⟨i₀, hi₀⟩).ne')]
  have hq : ⟪z x₁ - z x₂, ∑ j ∈ univ \ {x₁, x₂}, μ j • z j⟫ = ⟪z x₁ - z x₂, z i₀⟫ := by
    rw [inner_sum, show ⟪z x₁ - z x₂, z i₀⟫ =
      ∑ j ∈ univ \ {x₁, x₂}, μ j * ⟪z x₁ - z x₂, z i₀⟫ by rw [← sum_mul, hμ.2, one_mul]]
    refine sum_congr rfl fun j hj => ?_
    rw [real_inner_smul_right, hconst j hj]
  have horth : ⟪z x₁ - z x₂, c - ∑ j ∈ univ \ {x₁, x₂}, μ j • z j⟫ = 0 := by
    rw [inner_sub_right, hcen, hq, sub_self]
  have e : segmentPoint z x₁ x₂ l - ∑ j ∈ univ \ {x₁, x₂}, μ j • z j =
      ((z x₂ - c) + l • (z x₁ - z x₂)) + (c - ∑ j ∈ univ \ {x₁, x₂}, μ j • z j) := by
    simp only [segmentPoint, smul_sub, sub_smul, one_smul]
    abel
  have e' : segmentPoint z x₁ x₂ l - c = (z x₂ - c) + l • (z x₁ - z x₂) := by
    simp only [segmentPoint, smul_sub, sub_smul, one_smul]
    abel
  rw [gObjective, centroidObjective, ← hc, e, e', norm_add_sq_real ((z x₂ - c) + l • (z x₁ - z x₂)),
    inner_add_left (z x₂ - c), real_inner_smul_left, horth]
  ring

/-- Section 5 (`sec5:g`): for a tree metric, BIONJ and the third algorithm produce exactly the same
`λ`: the `λ` of a minimizer of `g` minimizes `f̃`, and conversely `λ` minimizing `f̃` belongs to a
minimizer of `g`. The closest point in the segment to the convex span of the other points is also
the closest point to their centroid. -/
theorem isMinOn_gObjective {φ : X → V} (hT : IsPhyloTree T φ) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    {z : X → E} (hz : ∀ x y, ‖z x - z y‖ ^ 2 = treeDist T w (φ x) (φ y)) {x₁ x₂ : X}
    (hs : IsGeneralizedSplit T φ {x₁, x₂}) {l : ℝ} {μ : X → ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    (hμ : IsRestWeights x₁ x₂ μ)
    (hmin : ∀ l' ∈ Set.Icc (0 : ℝ) 1, ∀ μ', IsRestWeights x₁ x₂ μ' →
      gObjective z x₁ x₂ l μ ≤ gObjective z x₁ x₂ l' μ') :
    IsMinOn (centroidObjective z x₁ x₂) (Set.Icc 0 1) l := by
  have _ := hl
  obtain ⟨G, hG⟩ := gObjective_eq hT hw hz hs
  rw [isMinOn_iff]
  intro l' hl'
  have h := hmin l' hl' μ hμ
  rw [hG l μ hμ, hG l' μ hμ] at h
  linarith

/-- Section 5 (`sec5:g`), conversely: a `λ` that minimizes `f̃` on `[0, 1]` is the `λ` of a minimizer
of `g` over `λ ∈ [0, 1]` and the weights `μ`. -/
theorem exists_isMinOn_gObjective {φ : X → V} (hT : IsPhyloTree T φ)
    (hw : ∀ e ∈ T.edgeSet, 0 < w e) {z : X → E}
    (hz : ∀ x y, ‖z x - z y‖ ^ 2 = treeDist T w (φ x) (φ y)) {x₁ x₂ : X}
    (hs : IsGeneralizedSplit T φ {x₁, x₂}) (hn : 3 ≤ Fintype.card X) {l : ℝ}
    (hl : l ∈ Set.Icc (0 : ℝ) 1) (hmin : IsMinOn (centroidObjective z x₁ x₂) (Set.Icc 0 1) l) :
    ∃ μ, IsRestWeights x₁ x₂ μ ∧ ∀ l' ∈ Set.Icc (0 : ℝ) 1, ∀ μ', IsRestWeights x₁ x₂ μ' →
      gObjective z x₁ x₂ l μ ≤ gObjective z x₁ x₂ l' μ' := by
  have _ := hl
  obtain ⟨G, hG⟩ := gObjective_eq hT hw hz hs
  -- there is another taxon, as there are at least three
  obtain ⟨i₀, hi₀⟩ : (univ \ {x₁, x₂} : Finset X).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ]
    have := card_le_two (a := x₁) (b := x₂)
    omega
  -- the weights supported on the other taxa form a compact set `K`, on which `g(λ, ·)` has a
  -- minimizer; every weight vector agrees on the other taxa with one in `K`
  let K : Set (X → ℝ) := ((⋂ j, {μ | 0 ≤ μ j}) ∩ ⋂ j ∈ ({x₁, x₂} : Finset X), {μ | μ j = 0}) ∩
    {μ | ∑ j, μ j = 1}
  have hK : ∀ μ ∈ K, IsRestWeights x₁ x₂ μ := by
    rintro μ ⟨⟨h0, h12⟩, h1⟩
    refine ⟨fun j _ => Set.mem_iInter.1 h0 j, ?_⟩
    rw [← (h1 : ∑ j, μ j = 1)]
    refine sum_subset (subset_univ _) fun j _ hj => Set.mem_iInter₂.1 h12 j ?_
    rw [mem_sdiff, not_and, not_not] at hj
    exact hj (mem_univ j)
  have hK' : ∀ μ, IsRestWeights x₁ x₂ μ →
      (fun j => if j ∈ univ \ {x₁, x₂} then μ j else 0) ∈ K ∧
        gObjective z x₁ x₂ l (fun j => if j ∈ univ \ {x₁, x₂} then μ j else 0) =
          gObjective z x₁ x₂ l μ := by
    intro μ hμ
    refine ⟨⟨⟨Set.mem_iInter.2 fun j => ?_, Set.mem_iInter₂.2 fun j hj => ?_⟩, ?_⟩, ?_⟩
    · show 0 ≤ if j ∈ univ \ {x₁, x₂} then μ j else 0
      split_ifs with h
      exacts [hμ.1 j h, le_rfl]
    · show (if j ∈ univ \ {x₁, x₂} then μ j else 0) = 0
      have : j ∉ univ \ {x₁, x₂} := fun h => (mem_sdiff.1 h).2 hj
      simp [this]
    · show ∑ j, (if j ∈ univ \ {x₁, x₂} then μ j else 0) = 1
      rw [sum_ite_mem, univ_inter, hμ.2]
    · have : ∑ j ∈ univ \ {x₁, x₂}, (if j ∈ univ \ {x₁, x₂} then μ j else 0) • z j =
          ∑ j ∈ univ \ {x₁, x₂}, μ j • z j :=
        sum_congr rfl fun j hj => by simp only [hj, ↓reduceIte]
      simp only [gObjective, this]
  have hKc : IsCompact K := by
    refine (isCompact_Icc (a := (0 : X → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · exact ((isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply j) continuous_const)).inter
        (isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)
    · rintro μ ⟨⟨h0, -⟩, h1⟩
      have h0' : ∀ j, 0 ≤ μ j := fun j => Set.mem_iInter.1 h0 j
      refine ⟨fun j => h0' j, fun j => ?_⟩
      calc μ j ≤ ∑ k, μ k := single_le_sum (fun k _ => h0' k) (mem_univ j)
        _ = 1 := h1
  have hKn : K.Nonempty := by
    refine ⟨fun j => if j = i₀ then 1 else 0,
      ⟨⟨Set.mem_iInter.2 fun j => ?_, Set.mem_iInter₂.2 fun j hj => ?_⟩, ?_⟩⟩
    · show (0 : ℝ) ≤ if j = i₀ then 1 else 0
      split_ifs <;> norm_num
    · show (if j = i₀ then (1 : ℝ) else 0) = 0
      have : j ≠ i₀ := by
        rintro rfl
        simp only [mem_sdiff, mem_univ, true_and] at hi₀
        exact hi₀ hj
      simp [this]
    · show ∑ j, (if j = i₀ then (1 : ℝ) else 0) = 1
      simp
  have hcont : Continuous fun μ : X → ℝ => gObjective z x₁ x₂ l μ := by
    unfold gObjective
    exact ((continuous_const.sub (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).smul continuous_const)).norm).pow 2
  obtain ⟨μ, hμK, hμmin⟩ := hKc.exists_isMinOn hKn hcont.continuousOn
  refine ⟨μ, hK μ hμK, fun l' hl' μ' hμ' => ?_⟩
  obtain ⟨h1, h2⟩ := hK' μ' hμ'
  have h3 := isMinOn_iff.1 hμmin _ h1
  rw [h2, hG l μ (hK μ hμK), hG l μ' hμ'] at h3
  rw [hG l μ (hK μ hμK), hG l' μ' hμ']
  linarith [isMinOn_iff.1 hmin l' hl']

/-- Section 5 (`sec5:layer2014`, after Layer 2014): the objective `g` is expressed by the
dissimilarities: for weights `a` with `∑ a_k = 0`, `‖∑ a_k z_k‖² = −½ ∑_{k,l} a_k a_l δ_{kl}`. -/
theorem norm_sum_smul_eq (z : ι → E) (a : ι → ℝ) (ha : ∑ k, a k = 0) :
    ‖∑ k, a k • z k‖ ^ 2 = -(1 / 2) * ∑ k, ∑ l, a k * a l * sqDist z k l := by
  have h := inner_sum_smul_sum_smul_of_sum_eq_zero (s₁ := univ) (s₂ := univ) z ha z ha
  rw [real_inner_self_eq_norm_sq] at h
  rw [h]
  simp only [sqDist, sq]
  ring

/-- With nonnegative lengths, `⟪Ψ_v(a), Ψ_v(b)⟫` is the length of the common part of the paths from
`v` to `a` and from `v` to `b`. -/
theorem inner_sqrtEmbedding [DecidableEq V] (hw : ∀ e ∈ T.edgeSet, 0 ≤ w e) (v a b : V) :
    ⟪sqrtEmbedding T w v a, sqrtEmbedding T w v b⟫ =
      ∑ e ∈ pathEdges T v a ∩ pathEdges T v b, w e := by
  rw [PiLp.inner_apply, ← sum_edgeSet_ite (pathEdges T v a ∩ pathEdges T v b)
    (fun e he => pathEdges_subset_edgeSet v a e (mem_inter.1 he).1) w]
  refine sum_congr rfl fun e _ => ?_
  rw [sqrtEmbedding_apply, sqrtEmbedding_apply]
  by_cases ha : (e : Sym2 V) ∈ pathEdges T v a <;> by_cases hb : (e : Sym2 V) ∈ pathEdges T v b <;>
    simp [ha, hb, Real.sq_sqrt (hw e e.2)]

/-- When the points other than `z₁` and `z₂` are `z_a` and `z_b`, their centroid is the midpoint. -/
theorem centroidRest_eq_of_pair (z : ι → E) {x₁ x₂ a b : ι} (hab : a ≠ b)
    (h : ∀ i, (i ≠ x₁ ∧ i ≠ x₂) ↔ (i = a ∨ i = b)) :
    centroidRest z x₁ x₂ = (1 / 2 : ℝ) • (z a + z b) := by
  have hR : (univ \ {x₁, x₂} : Finset ι) = {a, b} := by
    ext i
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    exact h i
  rw [centroidRest, hR, card_pair hab, sum_pair hab]
  norm_num

/-- The lengths of the tree of `fig3_not_orthogonal`: `2` on the edge to the taxon `3`, `1` elsewhere. -/
def fig3Length : Sym2 (Fin 6) → ℝ := fun e => if e = s(3, 5) then 2 else 1

/-- Figure 3 (`fig:bionj`): the segment from `p` to the centroid `c` need not be orthogonal to the
directions of the polyhedron of the other taxa, unlike the segment `Ψ(x₁)Ψ(x₂)`. On the quartet tree,
with the cherry `{0, 1}` joined at the node `4` and the lengths `fig3Length`, the configuration
`Ψ_4` of the taxa has `p` at `λ = 1/2`, and `(p − c) · (Ψ(2) − Ψ(3)) = 1/2`. -/
theorem fig3_not_orthogonal :
    IsPhyloTree quartet quartetTaxon ∧ IsGeneralizedSplit quartet quartetTaxon {0, 1} ∧
      IsMinOn (centroidObjective (sqrtEmbedding quartet fig3Length 4 ∘ quartetTaxon) 0 1)
        (Set.Icc 0 1) (1 / 2) ∧
      ⟪segmentPoint (sqrtEmbedding quartet fig3Length 4 ∘ quartetTaxon) 0 1 (1 / 2) -
          centroidRest (sqrtEmbedding quartet fig3Length 4 ∘ quartetTaxon) 0 1,
        sqrtEmbedding quartet fig3Length 4 (quartetTaxon 2) -
          sqrtEmbedding quartet fig3Length 4 (quartetTaxon 3)⟫ = 1 / 2 := by
  set Ψ := sqrtEmbedding quartet fig3Length 4 with hΨ
  have hw : ∀ e ∈ quartet.edgeSet, 0 ≤ fig3Length e := fun e _ => by
    unfold fig3Length
    split_ifs <;> norm_num
  have G : ∀ a b, ⟪Ψ a, Ψ b⟫ =
      ∑ e ∈ pathEdges quartet 4 a ∩ pathEdges quartet 4 b, fig3Length e :=
    inner_sqrtEmbedding hw 4
  have len : ∀ e, e ≠ s(3, 5) → fig3Length e = 1 := fun e he => by simp [fig3Length, he]
  have l35 : fig3Length s(3, 5) = 2 := by simp [fig3Length]
  -- the Gram matrix of `Ψ_4` on the taxa
  have g00 : ⟪Ψ 0, Ψ 0⟫ = 1 := by
    rw [G, quartet_pathEdges_4_0, inter_self, sum_singleton, len _ (by decide)]
  have g11 : ⟪Ψ 1, Ψ 1⟫ = 1 := by
    rw [G, quartet_pathEdges_4_1, inter_self, sum_singleton, len _ (by decide)]
  have g22 : ⟪Ψ 2, Ψ 2⟫ = 2 := by
    rw [G, quartet_pathEdges_4_2, inter_self, sum_pair (by decide), len _ (by decide),
      len _ (by decide)]
    norm_num
  have g33 : ⟪Ψ 3, Ψ 3⟫ = 3 := by
    rw [G, quartet_pathEdges_4_3, inter_self, sum_pair (by decide), len _ (by decide), l35]
    norm_num
  have g23 : ⟪Ψ 2, Ψ 3⟫ = 1 := by
    rw [G, quartet_pathEdges_4_2, quartet_pathEdges_4_3,
      show ({s(4, 5), s(2, 5)} ∩ {s(4, 5), s(3, 5)} : Finset (Sym2 (Fin 6))) = {s(4, 5)} by decide,
      sum_singleton, len _ (by decide)]
  have g01 : ⟪Ψ 0, Ψ 1⟫ = 0 := by
    rw [G, quartet_pathEdges_4_0, quartet_pathEdges_4_1,
      show ({s(0, 4)} ∩ {s(1, 4)} : Finset (Sym2 (Fin 6))) = ∅ by decide, sum_empty]
  have g02 : ⟪Ψ 0, Ψ 2⟫ = 0 := by
    rw [G, quartet_pathEdges_4_0, quartet_pathEdges_4_2,
      show ({s(0, 4)} ∩ {s(4, 5), s(2, 5)} : Finset (Sym2 (Fin 6))) = ∅ by decide, sum_empty]
  have g03 : ⟪Ψ 0, Ψ 3⟫ = 0 := by
    rw [G, quartet_pathEdges_4_0, quartet_pathEdges_4_3,
      show ({s(0, 4)} ∩ {s(4, 5), s(3, 5)} : Finset (Sym2 (Fin 6))) = ∅ by decide, sum_empty]
  have g12 : ⟪Ψ 1, Ψ 2⟫ = 0 := by
    rw [G, quartet_pathEdges_4_1, quartet_pathEdges_4_2,
      show ({s(1, 4)} ∩ {s(4, 5), s(2, 5)} : Finset (Sym2 (Fin 6))) = ∅ by decide, sum_empty]
  have g13 : ⟪Ψ 1, Ψ 3⟫ = 0 := by
    rw [G, quartet_pathEdges_4_1, quartet_pathEdges_4_3,
      show ({s(1, 4)} ∩ {s(4, 5), s(3, 5)} : Finset (Sym2 (Fin 6))) = ∅ by decide, sum_empty]
  have g10 : ⟪Ψ 1, Ψ 0⟫ = 0 := by rw [real_inner_comm, g01]
  have g20 : ⟪Ψ 2, Ψ 0⟫ = 0 := by rw [real_inner_comm, g02]
  have g30 : ⟪Ψ 3, Ψ 0⟫ = 0 := by rw [real_inner_comm, g03]
  have g21 : ⟪Ψ 2, Ψ 1⟫ = 0 := by rw [real_inner_comm, g12]
  have g31 : ⟪Ψ 3, Ψ 1⟫ = 0 := by rw [real_inner_comm, g13]
  have g32 : ⟪Ψ 3, Ψ 2⟫ = 1 := by rw [real_inner_comm, g23]
  -- `p(λ) = λΨ(0) + (1 − λ)Ψ(1)` and `c = ½(Ψ(2) + Ψ(3))`
  have hseg : ∀ l, segmentPoint (Ψ ∘ quartetTaxon) 0 1 l = l • Ψ 0 + (1 - l) • Ψ 1 := fun l => rfl
  have hc : centroidRest (Ψ ∘ quartetTaxon) 0 1 = (1 / 2 : ℝ) • (Ψ 2 + Ψ 3) :=
    centroidRest_eq_of_pair _ (a := 2) (b := 3) (by decide) (by decide)
  -- `f̃(λ) = 2(λ − ½)² + 9/4`
  have hobj : ∀ l, centroidObjective (Ψ ∘ quartetTaxon) 0 1 l = 2 * (l - 1 / 2) ^ 2 + 9 / 4 := by
    intro l
    rw [centroidObjective, hseg, hc]
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, g00, g01, g02, g03, g10, g11,
      g12, g13, g20, g21, g22, g23, g30, g31, g32, g33]
    ring
  refine ⟨quartet_isPhyloTree, quartet_isGeneralizedSplit, ?_, ?_⟩
  · rw [isMinOn_iff]
    intro l _
    rw [hobj, hobj]
    nlinarith [sq_nonneg (l - 1 / 2)]
  · rw [hseg, hc, show quartetTaxon 2 = 2 from rfl, show quartetTaxon 3 = 3 from rfl]
    simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left, g02, g03, g12,
      g13, g22, g23, g32, g33]
    norm_num

end Layer2017
