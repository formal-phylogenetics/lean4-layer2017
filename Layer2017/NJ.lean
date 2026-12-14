module

public import Layer2017.Features
public import Layer2017.External.Gascuel1994.Criterion
public import Layer2017.External.Gascuel1997.Variance
public import Mathlib.Analysis.Calculus.Deriv.Basic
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
* `njUpdateTilde_sub`, `njUpdateTilde_sub_sub`, `njUpdateTilde_sub_eq` (`sec5:any-lambda`): for a
  tree metric, `δ̃_{vi}(λ₁) − δ̃_{vi}(λ₂)` does not depend on `i`, so that any choice of `λ` leads to
  the same topology.
* `bionjObjective_eq` (`sec5:f`): `f(λ) = ∑_i ‖λz₁ + (1 − λ)z₂ − z_i‖²`.
* `bionjObjective_eq_centroid`, `hasDerivAt_bionjObjective`, `isMinOn_bionjObjective_iff`
  (`sec5:centroid`): `f` and `f̃(λ) = ‖λz₁ + (1 − λ)z₂ − c‖²`, with `c` the centroid of the other
  points, have the same minimizer, their derivatives agreeing up to the factor `n − 2`.
* `bionj_variance` (`sec5:variance`): the terms of `f` are the variances of the `δ_{vi}` in the model
  of Gascuel (1997).
* `gObjective_eq`, `isMinOn_gObjective` (`sec5:g`): for a tree metric, the closest point of the
  segment to the convex span of the other points is the closest point to their centroid, so BIONJ
  and the third algorithm produce the same `λ`.
* `norm_sum_smul_eq` (`sec5:layer2014`): the objective `g` is expressed by the dissimilarities.
* `inner_sub_eq_zero_of_split`, `fig3_not_orthogonal` (`fig:bionj`, Figure 3): the segment
  `Ψ(x₁)Ψ(x₂)` is orthogonal to all directions of the polyhedron of the other taxa, but the segment
  from `p` to the centroid need not be.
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

/-- Section 5 (`sec5:dvi`): the formula (2) for the dissimilarities of a configuration,
`δ_{vi} = λ‖z₁ − z_i‖² + (1 − λ)‖z₂ − z_i‖² = ‖λz₁ + (1 − λ)z₂ − z_i‖² + λ(1 − λ)‖z₁ − z₂‖²`. -/
theorem njUpdate_eq (z : ι → E) (x₁ x₂ : ι) (l : ℝ) (i : ι) :
    njUpdate (sqDist z) x₁ x₂ l i =
      ‖segmentPoint z x₁ x₂ l - z i‖ ^ 2 + l * (1 - l) * ‖z x₁ - z x₂‖ ^ 2 := by
  sorry

/-- Section 5 (`sec5:drop`): the last term is independent of `i`. -/
theorem njUpdate_sub_njUpdateTilde (z : ι → E) (x₁ x₂ : ι) (l : ℝ) (i : ι) :
    njUpdate (sqDist z) x₁ x₂ l i - njUpdateTilde z x₁ x₂ l i = l * (1 - l) * ‖z x₁ - z x₂‖ ^ 2 := by
  sorry

/-- Section 5 (`sec5:drop`): dropping the last term leads to the same tree topology: after the join,
the two matrices differ by a constant added to the dissimilarities of the new node, which does not
affect the later behavior of the criterion (Gascuel 1994). -/
theorem isShift_njUpdateTilde (z : ι → E) {x₁ x₂ v : ι} (l : ℝ) (S : Finset ι) :
    External.Gascuel1994.IsShift
      (fun i j => if i = v ∧ j ≠ v then njUpdateTilde z x₁ x₂ l j
        else if j = v ∧ i ≠ v then njUpdateTilde z x₁ x₂ l i else sqDist z i j)
      (fun i j => if i = v ∧ j ≠ v then njUpdate (sqDist z) x₁ x₂ l j
        else if j = v ∧ i ≠ v then njUpdate (sqDist z) x₁ x₂ l i else sqDist z i j) S := by
  sorry

/-- Section 5 (`sec5:segment`): the point `λz₁ + (1 − λ)z₂` lies on the segment between `z₁` and
`z₂`, at proportion `λ` of the way from `z₂` to `z₁`. -/
theorem dist_segmentPoint (z : ι → E) (x₁ x₂ : ι) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    dist (z x₂) (segmentPoint z x₁ x₂ l) = l * dist (z x₂) (z x₁) ∧
      dist (segmentPoint z x₁ x₂ l) (z x₁) = (1 - l) * dist (z x₂) (z x₁) := by
  sorry

/-- Section 5 (`sec5:any-lambda`): `δ̃_{vi}(λ₁) − δ̃_{vi}(λ₂) =
((λ₁ − λ₂)z₁ − (λ₁ − λ₂)z₂) · ((λ₁ + λ₂)z₁ + (2 − λ₁ − λ₂)z₂ − 2z_i)`. -/
theorem njUpdateTilde_sub (z : ι → E) (x₁ x₂ : ι) (l₁ l₂ : ℝ) (i : ι) :
    njUpdateTilde z x₁ x₂ l₁ i - njUpdateTilde z x₁ x₂ l₂ i =
      ⟪(l₁ - l₂) • z x₁ - (l₁ - l₂) • z x₂,
        (l₁ + l₂) • z x₁ + (2 - l₁ - l₂) • z x₂ - (2 : ℝ) • z i⟫ := by
  sorry

/-- Section 5 (`sec5:any-lambda`): `(δ̃_{vi}(λ₁) − δ̃_{vi}(λ₂)) − (δ̃_{vj}(λ₁) − δ̃_{vj}(λ₂)) =
(λ₁ − λ₂)(z₁ − z₂) · 2(z_j − z_i)`. The paper prints `2(z_i − z_j)` [sic], which has the opposite
sign; the step only uses that the product vanishes. -/
theorem njUpdateTilde_sub_sub (z : ι → E) (x₁ x₂ : ι) (l₁ l₂ : ℝ) (i j : ι) :
    (njUpdateTilde z x₁ x₂ l₁ i - njUpdateTilde z x₁ x₂ l₂ i) -
        (njUpdateTilde z x₁ x₂ l₁ j - njUpdateTilde z x₁ x₂ l₂ j) =
      (l₁ - l₂) * ⟪z x₁ - z x₂, (2 : ℝ) • (z j - z i)⟫ := by
  sorry

variable {V X : Type*} [Fintype V] [Fintype X] {T : SimpleGraph V} {w : Sym2 V → ℝ}

/-- Figure 3 (`fig:bionj`), and Theorem 3 (a) as Section 5 uses it: when `{x₁, x₂}` is a generalized
split of the tree (as a cherry is), for any configuration `z` of the taxa with the dissimilarities
of the tree metric, the segment `z₁z₂` is orthogonal to all directions `z_i − z_j` among the other
taxa. -/
theorem inner_sub_eq_zero_of_split {φ : X → V} (hT : IsPhyloTree T φ)
    (hw : ∀ e ∈ T.edgeSet, 0 < w e) {z : X → E}
    (hz : ∀ x y, ‖z x - z y‖ ^ 2 = treeDist T w (φ x) (φ y)) {x₁ x₂ : X}
    (hs : IsGeneralizedSplit T φ {x₁, x₂}) {i j : X} (hi : i ∉ ({x₁, x₂} : Set X))
    (hj : j ∉ ({x₁, x₂} : Set X)) : ⟪z x₁ - z x₂, z i - z j⟫ = 0 := by
  sorry

/-- Section 5 (`sec5:any-lambda`): for a dissimilarity that is a tree metric, when the joined taxa
`x₁`, `x₂` form a generalized split (as a cherry does), `δ̃_{vi}(λ₁) − δ̃_{vi}(λ₂)` is independent of
`i`, so that any choice of `λ` leads to the same tree topology. -/
theorem njUpdateTilde_sub_eq {φ : X → V} (hT : IsPhyloTree T φ) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    {z : X → E} (hz : ∀ x y, ‖z x - z y‖ ^ 2 = treeDist T w (φ x) (φ y)) {x₁ x₂ : X}
    (hs : IsGeneralizedSplit T φ {x₁, x₂}) (l₁ l₂ : ℝ) {i j : X} (hi : i ∉ ({x₁, x₂} : Set X))
    (hj : j ∉ ({x₁, x₂} : Set X)) :
    njUpdateTilde z x₁ x₂ l₁ i - njUpdateTilde z x₁ x₂ l₂ i =
      njUpdateTilde z x₁ x₂ l₁ j - njUpdateTilde z x₁ x₂ l₂ j := by
  sorry

/-- Section 5 (`sec5:f`): the objective (3) of BIONJ is
`f(λ) = ∑_{i ≥ 3} ‖λz₁ + (1 − λ)z₂ − z_i‖²`. -/
theorem bionjObjective_eq (z : ι → E) (x₁ x₂ : ι) (l : ℝ) :
    bionjObjective (sqDist z) x₁ x₂ l = ∑ i ∈ univ \ {x₁, x₂}, ‖segmentPoint z x₁ x₂ l - z i‖ ^ 2 := by
  sorry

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
  sorry

/-- Section 5 (`sec5:centroid`): the derivatives of `f` and `f̃` are the same up to the positive
constant factor `n − 2`. -/
theorem hasDerivAt_bionjObjective (z : ι → E) {x₁ x₂ : ι} (h : x₁ ≠ x₂) (l : ℝ) :
    deriv (bionjObjective (sqDist z) x₁ x₂) l =
      ((Fintype.card ι : ℝ) - 2) * deriv (centroidObjective z x₁ x₂) l := by
  sorry

/-- Section 5 (`sec5:centroid`): with at least three taxa, `f` and `f̃` have the same minimizers on
`[0, 1]`: BIONJ locates the point of the segment between `z₁` and `z₂` that is closest to the
centroid of the remaining points. -/
theorem isMinOn_bionjObjective_iff (z : ι → E) {x₁ x₂ : ι} (h : x₁ ≠ x₂)
    (hn : 3 ≤ Fintype.card ι) (l : ℝ) :
    IsMinOn (bionjObjective (sqDist z) x₁ x₂) (Set.Icc 0 1) l ↔
      IsMinOn (centroidObjective z x₁ x₂) (Set.Icc 0 1) l := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- Section 5 (`sec5:layer2014`, after Layer 2014): the objective `g` is expressed by the
dissimilarities: for weights `a` with `∑ a_k = 0`, `‖∑ a_k z_k‖² = −½ ∑_{k,l} a_k a_l δ_{kl}`. -/
theorem norm_sum_smul_eq (z : ι → E) (a : ι → ℝ) (ha : ∑ k, a k = 0) :
    ‖∑ k, a k • z k‖ ^ 2 = -(1 / 2) * ∑ k, ∑ l, a k * a l * sqDist z k l := by
  sorry

/-- Figure 3 (`fig:bionj`): the segment from `p` to the centroid `c` need not be orthogonal to the
directions of the polyhedron of the other taxa. On the tree with the cherry `{0, 1}` joined at the
node `4`, the cherry `{2, 3}` at the node `5` and the edge from `4` to `5`, with all lengths `1` but
`2` on the edge to `3`, the configuration `Ψ_4`, the point `p` closest to the centroid `c` of `Ψ(2)`
and `Ψ(3)` satisfies `(p − c) · (Ψ(2) − Ψ(3)) = 1/2`. -/
theorem fig3_not_orthogonal :
    ∃ (k : ℕ) (z : Fin 4 → EuclideanSpace ℝ (Fin k)) (l : ℝ),
      IsMinOn (centroidObjective z 0 1) (Set.Icc 0 1) l ∧
      ⟪segmentPoint z 0 1 l - centroidRest z 0 1, z 2 - z 3⟫ ≠ 0 := by
  sorry

end Layer2017
