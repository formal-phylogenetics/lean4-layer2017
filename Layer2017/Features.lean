module

public import Layer2017.Embedding
public import Layer2017.Tree.Refinement
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Section 3: Further features of the point configuration

* `theorem2`, `theorem2_affineIndependent` (`thm:dimcor`, Theorem 2): the images of any `n` nodes
  span an affine space of dimension exactly `n − 1`.
* `existsUnique_isometry` (`sec3:congruent`): any two configurations of `n` nodes in `ℝ^(n-1)` with
  the distances `√d` differ by a unique isometry of `ℝ^(n-1)`.
* `card_le_of_configuration` (`fig:tet`, Figure 2): a configuration of `n` nodes in `ℝ^k` with these
  distances has `n ≤ k + 1`; the six nodes of a quartet tree need five dimensions.
* `theorem3` (`thm:ortho`, Theorem 3): for disjoint sets of nodes `L₁`, `L₂`, the minimal spanning
  trees have no edge in common, the affine spans of `Ψ(L₁)` and `Ψ(L₂)` are orthogonal, and the
  vectors `Ψ(v₁) − Ψ(w₁)`, `Ψ(v₂) − Ψ(w₂)` form acute or right angles, all three or none.
* `angle_le_pi_div_two` (`sec3:no-obtuse`): no angle at a point of the configuration is obtuse.
* `inner_ge_of_sep`, `angle_lt_pi_div_two_of_sep` (`fig:tet`, Figure 2 and the text before
  Theorem 3): across the split of an edge `e`, the vectors `Ψ(x₁) − Ψ(x₃)`, `Ψ(x₂) − Ψ(x₄)` have dot
  product at least `w(e)`, so they form an acute angle.
* `spanEdges_disjoint_of_isGeneralizedSplit` (`sec3:gen-split`): the two sides of a generalized
  split have minimal spanning trees with no edge in common.
* `corollary1` (`cor:ortho`, Corollary 1): `X₁ | X₂` is a generalized split exactly when the affine
  spans of `Ψ(X₁)` and `Ψ(X₂)` are orthogonal, and exactly when the angles across are acute or right.
* `four_point`, `four_point_eq_iff`, `four_point_le_iff` (`sec3:four-point`): the four-point
  condition for a generalized split, and its equality and inequality as conditions (a) and (b).
-/

@[expose] public noncomputable section

namespace Layer2017

open Finset Layer2017Challenge Module InnerProductGeometry Real
open scoped Classical RealInnerProductSpace

variable {V X : Type*} [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ}

/-- **Theorem 2** (`thm:dimcor`): the images of any `n` nodes are affinely independent. -/
theorem theorem2_affineIndependent (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v : V)
    (L : Finset V) : AffineIndependent ℝ fun u : L => sqrtEmbedding T w v u := by
  sorry

/-- **Theorem 2** (`thm:dimcor`): for a set `L` of `n ≥ 1` nodes, `Ψ(L)` spans an affine space of
dimension exactly `n − 1`. -/
theorem theorem2 (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v : V) {L : Finset V}
    (hL : L.Nonempty) :
    finrank ℝ (vectorSpan ℝ (sqrtEmbedding T w v '' (L : Set V))) = L.card - 1 := by
  sorry

/-- After Theorem 2 (`sec3:congruent`): any two configurations in `ℝ^(n-1)` of a set of `n` nodes
with the pairwise distances `√d` are obtained from each other by a unique Euclidean isometry of
`ℝ^(n-1)`. -/
theorem existsUnique_isometry (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) {L : Finset V}
    (p q : L → EuclideanSpace ℝ (Fin (L.card - 1)))
    (hp : ∀ a b, dist (p a) (p b) = √(treeDist T w a b))
    (hq : ∀ a b, dist (q a) (q b) = √(treeDist T w a b)) :
    ∃! f : EuclideanSpace ℝ (Fin (L.card - 1)) ≃ᵢ EuclideanSpace ℝ (Fin (L.card - 1)),
      ∀ a, f (p a) = q a := by
  sorry

/-- **Figure 2** (`fig:tet`): a configuration of `n` nodes in `ℝ^k` with the distances `√d` has
`n ≤ k + 1`. In particular the six nodes of a quartet tree can be embedded only in a space of
dimension at least five. -/
theorem card_le_of_configuration (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (L : Finset V)
    {k : ℕ} (y : L → EuclideanSpace ℝ (Fin k)) (hy : ∀ a b, dist (y a) (y b) = √(treeDist T w a b)) :
    L.card ≤ k + 1 := by
  sorry

/-- The quartet tree of Figure 2: the taxa `0`, `1`, `2`, `3`, with `0` and `1` joined at the node
`4`, `2` and `3` at the node `5`, and the edge between `4` and `5`. -/
def quartet : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet {s(0, 4), s(1, 4), s(2, 5), s(3, 5), s(4, 5)}

/-- **Figure 2** (`fig:tet`), and the text before Theorem 3: "any pair such as `Ψ(x₁)Ψ(x₃)` and
`Ψ(x₂)Ψ(x₄)` form an acute angle". When the edge `e` separates `x₁` and `x₂` from `x₃` and `x₄`,
the dot product of `Ψ(x₁) − Ψ(x₃)` and `Ψ(x₂) − Ψ(x₄)` is at least `w(e)`. -/
theorem inner_ge_of_sep (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v : V) {e : Sym2 V}
    (he : e ∈ T.edgeSet) {x₁ x₂ x₃ x₄ : V} (h₁₂ : ¬ Sep T e x₁ x₂) (h₃₄ : ¬ Sep T e x₃ x₄)
    (h₁₃ : Sep T e x₁ x₃) :
    w e ≤ ⟪sqrtEmbedding T w v x₁ - sqrtEmbedding T w v x₃,
      sqrtEmbedding T w v x₂ - sqrtEmbedding T w v x₄⟫ := by
  sorry

/-- **Figure 2** (`fig:tet`): across the split of an edge, the vectors form an acute angle. -/
theorem angle_lt_pi_div_two_of_sep (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v : V)
    {e : Sym2 V} (he : e ∈ T.edgeSet) {x₁ x₂ x₃ x₄ : V} (h₁₂ : ¬ Sep T e x₁ x₂)
    (h₃₄ : ¬ Sep T e x₃ x₄) (h₁₃ : Sep T e x₁ x₃) :
    angle (sqrtEmbedding T w v x₁ - sqrtEmbedding T w v x₃)
      (sqrtEmbedding T w v x₂ - sqrtEmbedding T w v x₄) < π / 2 := by
  sorry

/-- **Theorem 3** (`thm:ortho`): for disjoint sets of nodes `L₁` and `L₂`, the following are
equivalent: (a) the minimal spanning trees of `L₁` and `L₂` in `T` have no edges in common; (b) the
affine spans of `Ψ(L₁)` and `Ψ(L₂)` are orthogonal; (c) for all `v₁, v₂ ∈ L₁`, `w₁, w₂ ∈ L₂`, the
vectors `Ψ(v₁) − Ψ(w₁)` and `Ψ(v₂) − Ψ(w₂)` form an acute or right angle. -/
theorem theorem3 (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v : V) {L₁ L₂ : Set V}
    (hL : Disjoint L₁ L₂) :
    (Disjoint (spanEdges T L₁) (spanEdges T L₂) ↔
      vectorSpan ℝ (sqrtEmbedding T w v '' L₁) ⟂ vectorSpan ℝ (sqrtEmbedding T w v '' L₂)) ∧
    (Disjoint (spanEdges T L₁) (spanEdges T L₂) ↔
      ∀ v₁ ∈ L₁, ∀ v₂ ∈ L₁, ∀ w₁ ∈ L₂, ∀ w₂ ∈ L₂,
        angle (sqrtEmbedding T w v v₁ - sqrtEmbedding T w v w₁)
          (sqrtEmbedding T w v v₂ - sqrtEmbedding T w v w₂) ≤ π / 2) := by
  sorry

/-- After Theorem 3 (`sec3:no-obtuse`): no angle at a point in the configuration is obtuse. -/
theorem angle_le_pi_div_two (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v v₁ v₂ u : V) :
    angle (sqrtEmbedding T w v v₁ - sqrtEmbedding T w v u)
      (sqrtEmbedding T w v v₂ - sqrtEmbedding T w v u) ≤ π / 2 := by
  sorry

/-- Before Corollary 1 (`sec3:gen-split`): a generalized split gives sets of taxa whose minimal
spanning trees contain no common edges. -/
theorem spanEdges_disjoint_of_isGeneralizedSplit [Fintype X] {φ : X → V} (hT : IsPhyloTree T φ)
    {X₁ : Set X} (h : IsGeneralizedSplit T φ X₁) :
    Disjoint (spanEdges T (φ '' X₁)) (spanEdges T (φ '' X₁ᶜ)) := by
  sorry

/-- **Corollary 1** (`cor:ortho`): a bipartition `X₁ | X₂` of the taxa into nonempty sets is a
generalized split of `T` if, and only if, (a) the affine spans of `Ψ(X₁)` and `Ψ(X₂)` are
orthogonal, and if, and only if, (b) for all `x₁, x₂ ∈ X₁`, `x₃, x₄ ∈ X₂`, the vectors
`Ψ(x₁) − Ψ(x₃)` and `Ψ(x₂) − Ψ(x₄)` form an acute or right angle. -/
theorem corollary1 [Fintype X] {φ : X → V} (hT : IsPhyloTree T φ) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    (v : V) {X₁ : Set X} (h₁ : X₁.Nonempty) (h₂ : X₁ᶜ.Nonempty) :
    (IsGeneralizedSplit T φ X₁ ↔
      vectorSpan ℝ (sqrtEmbedding T w v ∘ φ '' X₁) ⟂ vectorSpan ℝ (sqrtEmbedding T w v ∘ φ '' X₁ᶜ)) ∧
    (IsGeneralizedSplit T φ X₁ ↔
      ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₁, ∀ x₃ ∈ X₁ᶜ, ∀ x₄ ∈ X₁ᶜ,
        angle (sqrtEmbedding T w v (φ x₁) - sqrtEmbedding T w v (φ x₃))
          (sqrtEmbedding T w v (φ x₂) - sqrtEmbedding T w v (φ x₄)) ≤ π / 2) := by
  sorry

/-- After Corollary 1 (`sec3:four-point`): the four-point condition for a generalized split
`X₁ | X₂` with `x₁, x₂ ∈ X₁` and `x₃, x₄ ∈ X₂`:
`d(x₁, x₂) + d(x₃, x₄) ≤ d(x₁, x₃) + d(x₂, x₄) = d(x₁, x₄) + d(x₂, x₃)`. The paper prints the last
term as `d(x₂, x₂)` [sic]. -/
theorem four_point [Fintype X] {φ : X → V} (hT : IsPhyloTree T φ) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    {X₁ : Set X} (h : IsGeneralizedSplit T φ X₁) {x₁ x₂ x₃ x₄ : X} (h₁ : x₁ ∈ X₁) (h₂ : x₂ ∈ X₁)
    (h₃ : x₃ ∈ X₁ᶜ) (h₄ : x₄ ∈ X₁ᶜ) :
    treeDist T w (φ x₁) (φ x₂) + treeDist T w (φ x₃) (φ x₄) ≤
        treeDist T w (φ x₁) (φ x₃) + treeDist T w (φ x₂) (φ x₄) ∧
      treeDist T w (φ x₁) (φ x₃) + treeDist T w (φ x₂) (φ x₄) =
        treeDist T w (φ x₁) (φ x₄) + treeDist T w (φ x₂) (φ x₃) := by
  sorry

/-- After Corollary 1 (`sec3:four-point`): with `d(x_i, x_j) = ‖Ψ(x_i) − Ψ(x_j)‖²`, the equality of
the four-point condition, for all `x₁, x₂ ∈ X₁` and `x₃, x₄ ∈ X₂`, is condition (a) of
Corollary 1. -/
theorem four_point_eq_iff [Fintype X] {φ : X → V} (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    (v : V) (X₁ X₂ : Set X) :
    (∀ x₁ ∈ X₁, ∀ x₂ ∈ X₁, ∀ x₃ ∈ X₂, ∀ x₄ ∈ X₂,
      treeDist T w (φ x₁) (φ x₃) + treeDist T w (φ x₂) (φ x₄) =
        treeDist T w (φ x₁) (φ x₄) + treeDist T w (φ x₂) (φ x₃)) ↔
      vectorSpan ℝ (sqrtEmbedding T w v ∘ φ '' X₁) ⟂ vectorSpan ℝ (sqrtEmbedding T w v ∘ φ '' X₂) := by
  sorry

/-- After Corollary 1 (`sec3:four-point`): the inequality of the four-point condition, for all
`x₁, x₂ ∈ X₁` and `x₃, x₄ ∈ X₂`, is condition (b) of Corollary 1. -/
theorem four_point_le_iff [Fintype X] {φ : X → V} (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    (v : V) (X₁ X₂ : Set X) :
    (∀ x₁ ∈ X₁, ∀ x₂ ∈ X₁, ∀ x₃ ∈ X₂, ∀ x₄ ∈ X₂,
      treeDist T w (φ x₁) (φ x₂) + treeDist T w (φ x₃) (φ x₄) ≤
        treeDist T w (φ x₁) (φ x₃) + treeDist T w (φ x₂) (φ x₄)) ↔
      ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₁, ∀ x₃ ∈ X₂, ∀ x₄ ∈ X₂,
        angle (sqrtEmbedding T w v (φ x₁) - sqrtEmbedding T w v (φ x₃))
          (sqrtEmbedding T w v (φ x₂) - sqrtEmbedding T w v (φ x₄)) ≤ π / 2 := by
  sorry

end Layer2017
