module

public import Layer2017.Introduction
public import Layer2017.NJ
public import Layer2017.Bridge

/-!
# Layer, Rhodes 2017: the proofs of the statements of record

Restates each theorem of `Layer2017.Challenge` word for word, in the namespace
`Layer2017Challenge`, and proves it from the library. The Challenge's definitions are those of
`Layer2017.Defs`, which the library uses directly. It is the entry point of the library.
-/

@[expose] public noncomputable section

namespace Layer2017Challenge

open Finset
open scoped Classical RealInnerProductSpace

variable {V X : Type*} [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ}

/-- **Theorem 1** (Eq. (1)): `(Ψ_v(v₂) − Ψ_v(v₁)) · (Ψ_v(v₄) − Ψ_v(v₃)) = ± ∑_{e ∈ P} w(e)` with
`P = P_{v₁,v₂} ∩ P_{v₃,v₄}`: positive if the common subpath is oriented in the same direction in
both paths, negative if oppositely oriented. -/
theorem theorem1 (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v v₁ v₂ v₃ v₄ : V) :
    ((∀ d ∈ pathDarts T v₁ v₂, d.edge ∈ pathEdges T v₃ v₄ → d ∈ pathDarts T v₃ v₄) →
      ⟪sqrtEmbedding T w v v₂ - sqrtEmbedding T w v v₁,
        sqrtEmbedding T w v v₄ - sqrtEmbedding T w v v₃⟫ =
        ∑ e ∈ pathEdges T v₁ v₂ ∩ pathEdges T v₃ v₄, w e) ∧
    ((∀ d ∈ pathDarts T v₁ v₂, d.edge ∈ pathEdges T v₃ v₄ → d.symm ∈ pathDarts T v₃ v₄) →
      ⟪sqrtEmbedding T w v v₂ - sqrtEmbedding T w v v₁,
        sqrtEmbedding T w v v₄ - sqrtEmbedding T w v v₃⟫ =
        -∑ e ∈ pathEdges T v₁ v₂ ∩ pathEdges T v₃ v₄, w e) :=
  Layer2017.theorem1 hT hw v v₁ v₂ v₃ v₄

/-- **Theorem 1**: the common subpath is oriented in the same direction in both paths or in opposite
directions, and it is a path. -/
theorem theorem1_subpath (hT : T.IsTree) (v₁ v₂ v₃ v₄ : V) :
    ((∀ d ∈ pathDarts T v₁ v₂, d.edge ∈ pathEdges T v₃ v₄ → d ∈ pathDarts T v₃ v₄) ∨
      (∀ d ∈ pathDarts T v₁ v₂, d.edge ∈ pathEdges T v₃ v₄ → d.symm ∈ pathDarts T v₃ v₄)) ∧
    ∃ a b, pathEdges T v₁ v₂ ∩ pathEdges T v₃ v₄ = pathEdges T a b :=
  ⟨Layer2017.theorem1_orientation hT v₁ v₂ v₃ v₄, Layer2017.theorem1_subpath hT v₁ v₂ v₃ v₄⟩

/-- **Theorem 1**, its last claim: `‖Ψ_v(v₂) − Ψ_v(v₁)‖ = √d(v₁, v₂)`. -/
theorem theorem1_norm (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v v₁ v₂ : V) :
    ‖sqrtEmbedding T w v v₂ - sqrtEmbedding T w v v₁‖ = √(treeDist T w v₁ v₂) :=
  Layer2017.theorem1_norm hT hw v v₁ v₂

/-- **Proposition 1**: with the edges ordered, `Ψ_{v₁}(v) = R Ψ_{v₂}(v) + a` for all nodes `v`, with
`R` the reflection in some coordinates of `ℝ^(m-1)`. -/
theorem proposition1 (hT : T.IsTree) (w : Sym2 V → ℝ) (o : Fin (Fintype.card V - 1) ≃ T.edgeSet)
    (v₁ v₂ : V) :
    ∃ (S : Set (Fin (Fintype.card V - 1))) (a : EuclideanSpace ℝ (Fin (Fintype.card V - 1))),
      ∀ v, sqrtEmbeddingFin T w o v₁ v =
        WithLp.toLp 2 (fun i => if i ∈ S then -sqrtEmbeddingFin T w o v₂ v i
          else sqrtEmbeddingFin T w o v₂ v i) + a := by
  obtain ⟨S, a, h⟩ := Layer2017.proposition1_fin hT w o v₁ v₂
  refine ⟨S, a, fun v => ?_⟩
  rw [h v]
  congr 1
  ext i
  rw [Layer2017.coordReflection_apply]

/-- **Theorem 2**: for a set `L` of `n ≥ 1` nodes, `Ψ(L)` spans an affine space of dimension exactly
`n − 1`. -/
theorem theorem2 (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v : V) {L : Finset V}
    (hL : L.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (sqrtEmbedding T w v '' (L : Set V))) = L.card - 1 :=
  Layer2017.theorem2 hT hw v hL

/-- **Theorem 3**: for disjoint sets of nodes, (a) the minimal spanning trees have no edges in
common, (b) the affine spans of their images are orthogonal, (c) the vectors across form acute or
right angles: (a) ↔ (b) and (a) ↔ (c). -/
theorem theorem3 (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v : V) {L₁ L₂ : Set V}
    (_hL : Disjoint L₁ L₂) :
    (Disjoint (spanEdges T L₁) (spanEdges T L₂) ↔
      vectorSpan ℝ (sqrtEmbedding T w v '' L₁) ⟂ vectorSpan ℝ (sqrtEmbedding T w v '' L₂)) ∧
    (Disjoint (spanEdges T L₁) (spanEdges T L₂) ↔
      ∀ v₁ ∈ L₁, ∀ v₂ ∈ L₁, ∀ w₁ ∈ L₂, ∀ w₂ ∈ L₂,
        InnerProductGeometry.angle (sqrtEmbedding T w v v₁ - sqrtEmbedding T w v w₁)
          (sqrtEmbedding T w v v₂ - sqrtEmbedding T w v w₂) ≤ Real.pi / 2) :=
  Layer2017.theorem3 hT hw v L₁ L₂

/-- **Corollary 1**: a bipartition `X₁ | X₂` of the taxa is a generalized split exactly when the
affine spans of `Ψ(X₁)` and `Ψ(X₂)` are orthogonal, and exactly when the vectors across form acute or
right angles. -/
theorem corollary1 [Fintype X] {φ : X → V} (hT : IsPhyloTree T φ) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    (v : V) {X₁ : Set X} (h₁ : X₁.Nonempty) (h₂ : X₁ᶜ.Nonempty) :
    (IsGeneralizedSplit T φ X₁ ↔
      vectorSpan ℝ (sqrtEmbedding T w v ∘ φ '' X₁) ⟂ vectorSpan ℝ (sqrtEmbedding T w v ∘ φ '' X₁ᶜ)) ∧
    (IsGeneralizedSplit T φ X₁ ↔
      ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₁, ∀ x₃ ∈ X₁ᶜ, ∀ x₄ ∈ X₁ᶜ,
        InnerProductGeometry.angle (sqrtEmbedding T w v (φ x₁) - sqrtEmbedding T w v (φ x₃))
          (sqrtEmbedding T w v (φ x₂) - sqrtEmbedding T w v (φ x₄)) ≤ Real.pi / 2) :=
  Layer2017.corollary1 hT hw v h₁ h₂

/-- The four-point condition for a generalized split, `x₁, x₂ ∈ X₁`, `x₃, x₄ ∈ X₂`:
`d(x₁, x₂) + d(x₃, x₄) ≤ d(x₁, x₃) + d(x₂, x₄) = d(x₁, x₄) + d(x₂, x₃)`. -/
theorem four_point [Fintype X] {φ : X → V} (hT : IsPhyloTree T φ) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    {X₁ : Set X} (h : IsGeneralizedSplit T φ X₁) {x₁ x₂ x₃ x₄ : X} (h₁ : x₁ ∈ X₁) (h₂ : x₂ ∈ X₁)
    (h₃ : x₃ ∈ X₁ᶜ) (h₄ : x₄ ∈ X₁ᶜ) :
    treeDist T w (φ x₁) (φ x₂) + treeDist T w (φ x₃) (φ x₄) ≤
        treeDist T w (φ x₁) (φ x₃) + treeDist T w (φ x₂) (φ x₄) ∧
      treeDist T w (φ x₁) (φ x₃) + treeDist T w (φ x₂) (φ x₄) =
        treeDist T w (φ x₁) (φ x₄) + treeDist T w (φ x₂) (φ x₃) :=
  Layer2017.four_point hT hw h h₁ h₂ h₃ h₄

/-- Section 4: the doubly centered matrix `H = −½ F D F` of the tree distances between the taxa is
positive semidefinite, and `H = XᵀX` for a real `(n−1) × n` matrix `X`, whose columns have
centroid `0` and realize the configuration with distances `√d`. -/
theorem mds [Fintype X] (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (φ : X → V) :
    (doublyCentered (Matrix.of fun x y => treeDist T w (φ x) (φ y))).PosSemidef ∧
      ∃ M : Matrix (Fin (Fintype.card X - 1)) X ℝ,
        doublyCentered (Matrix.of fun x y => treeDist T w (φ x) (φ y)) = M.transpose * M ∧
        (∀ i, ∑ x, M i x = 0) ∧
        ∀ x y, dist (WithLp.toLp 2 fun i => M i x : EuclideanSpace ℝ _)
          (WithLp.toLp 2 fun i => M i y) = √(treeDist T w (φ x) (φ y)) := by
  obtain ⟨M, hM⟩ := Layer2017.exists_factorization hT hw φ
  refine ⟨Layer2017.doublyCentered_posSemidef hT hw φ, M, hM, fun i => ?_,
    Layer2017.dist_columns hT φ hM⟩
  have h := congrArg (fun z : EuclideanSpace ℝ _ => z i) (Layer2017.sum_columns _ hM)
  simpa [Layer2017.column] using h

/-- Section 5: for a configuration `z` of the taxa whose squared distances are a tree metric, when
the taxa `x₁`, `x₂` joined into `v` form a generalized split (as a cherry does),
`δ̃_{vi}(λ₁) − δ̃_{vi}(λ₂)` is independent of `i`, where `δ̃_{vi}(λ) = ‖λz₁ + (1 − λ)z₂ − z_i‖²`. -/
theorem any_lambda [Fintype X] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : X → V} (hT : IsPhyloTree T φ) (hw : ∀ e ∈ T.edgeSet, 0 < w e) {z : X → E}
    (hz : ∀ x y, ‖z x - z y‖ ^ 2 = treeDist T w (φ x) (φ y)) {x₁ x₂ : X}
    (hs : IsGeneralizedSplit T φ {x₁, x₂}) (l₁ l₂ : ℝ) {i j : X} (hi : i ∉ ({x₁, x₂} : Set X))
    (hj : j ∉ ({x₁, x₂} : Set X)) :
    ‖l₁ • z x₁ + (1 - l₁) • z x₂ - z i‖ ^ 2 - ‖l₂ • z x₁ + (1 - l₂) • z x₂ - z i‖ ^ 2 =
      ‖l₁ • z x₁ + (1 - l₁) • z x₂ - z j‖ ^ 2 - ‖l₂ • z x₁ + (1 - l₂) • z x₂ - z j‖ ^ 2 :=
  Layer2017.njUpdateTilde_sub_eq hT hw hz hs l₁ l₂ hi hj

/-- Section 5: for dissimilarities `δ_{ij} = ‖z_i − z_j‖²` of points of a Euclidean space, with at
least three taxa, BIONJ's objective (3) has the same minimizers on `[0, 1]` as the squared distance
from `λz₁ + (1 − λ)z₂` to the centroid of the other points. -/
theorem bionj_centroid {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (z : ι → E) {x₁ x₂ : ι} (h : x₁ ≠ x₂) (hn : 3 ≤ Fintype.card ι) (l : ℝ) :
    IsMinOn (bionjObjective (fun i j => ‖z i - z j‖ ^ 2) x₁ x₂) (Set.Icc 0 1) l ↔
      IsMinOn (fun l => ‖l • z x₁ + (1 - l) • z x₂ -
        ((univ \ {x₁, x₂} : Finset ι).card : ℝ)⁻¹ • ∑ i ∈ univ \ {x₁, x₂}, z i‖ ^ 2)
        (Set.Icc 0 1) l :=
  Layer2017.isMinOn_bionjObjective_iff z h hn l

end Layer2017Challenge
