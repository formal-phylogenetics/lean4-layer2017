module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Order.Filter.Extr

/-! # Layer, Rhodes 2017: the statements of record

M. Layer, J. A. Rhodes, *Phylogenetic trees and Euclidean embeddings*, J. Math. Biol. 74 (2017)
99–111, <https://doi.org/10.1007/s00285-016-1018-0>.

The paper's main results, with `sorry` proofs, in Mathlib's vocabulary, in the namespace
`Layer2017Challenge`. A metric tree is a Mathlib `SimpleGraph` `T` that is a tree, with positive
edge lengths `w`; its nodes are all embedded, internal ones included, by the square root embedding
`Ψ_v` (Definition 1), with one coordinate for each edge. The taxa label the leaves through `φ`. The
definitions between the markers are copied from `Layer2017/Defs.lean`. This module imports only Lean
and Mathlib. -/

@[expose] public noncomputable section

namespace Layer2017Challenge

open Finset
open scoped Classical RealInnerProductSpace

-- BEGIN SHARED DEFINITIONS

section SharedDefinitions

variable {V X ι : Type*}

/-- The path `P_{v,u}` from `v` to `u` in `T`, as the set of its edges. In a tree the path is
unique: here it is the path obtained from any walk from `v` to `u` by removing its detours. -/
def pathEdges (T : SimpleGraph V) (v u : V) : Finset (Sym2 V) :=
  if h : T.Reachable v u then h.some.bypass.edges.toFinset else ∅

/-- The oriented path `P_{v,u}`: its edges, each traversed in the direction from `v` to `u`, as
darts of `T`. -/
def pathDarts (T : SimpleGraph V) (v u : V) : Finset T.Dart :=
  if h : T.Reachable v u then h.some.bypass.darts.toFinset else ∅

/-- The tree metric `d(v, u) = ∑_{e ∈ P_{v,u}} w(e)`. -/
def treeDist (T : SimpleGraph V) (w : Sym2 V → ℝ) (v u : V) : ℝ :=
  ∑ e ∈ pathEdges T v u, w e

variable [Fintype V]

/-- **Definition 1** (Layer, Rhodes 2017): the square root embedding `Ψ_v` of the nodes of the
metric tree `T`, with base node `v`, in the Euclidean space with one coordinate for each edge: the
`e`-coordinate of `Ψ_v(u)` is `√w(e)` if `e ∈ P_{v,u}`, and `0` otherwise. -/
def sqrtEmbedding (T : SimpleGraph V) (w : Sym2 V → ℝ) (v u : V) : EuclideanSpace ℝ T.edgeSet :=
  WithLp.toLp 2 fun e => if (e : Sym2 V) ∈ pathEdges T v u then √(w e) else 0

/-- **Definition 1** with the edges ordered as `e_1, …, e_{m-1}` by `o`: the square root embedding
`Ψ_v : V → ℝ^(m-1)`, where `m` is the number of nodes, whose `i`-th coordinate is the
`e_i`-coordinate. -/
def sqrtEmbeddingFin (T : SimpleGraph V) (w : Sym2 V → ℝ) (o : Fin (Fintype.card V - 1) ≃ T.edgeSet)
    (v u : V) : EuclideanSpace ℝ (Fin (Fintype.card V - 1)) :=
  WithLp.toLp 2 fun i => sqrtEmbedding T w v u (o i)

/-- The edges of the minimal spanning tree of the nodes `L` in the tree `T`: the edges of the paths
between nodes of `L`. -/
def spanEdges (T : SimpleGraph V) (L : Set V) : Set (Sym2 V) :=
  {e | ∃ a ∈ L, ∃ b ∈ L, e ∈ pathEdges T a b}

/-- A phylogenetic tree on the taxa `X`: a tree whose leaves are labelled by the taxa, one taxon for
each leaf, through `φ`. -/
def IsPhyloTree (T : SimpleGraph V) (φ : X → V) : Prop :=
  T.IsTree ∧ Function.Injective φ ∧ ∀ v, v ∈ Set.range φ ↔ T.degree v = 1

/-- A binary phylogenetic tree: every node that is not a leaf has degree three. -/
def IsBinaryPhyloTree (T : SimpleGraph V) (φ : X → V) : Prop :=
  IsPhyloTree T φ ∧ ∀ v, v ∉ Set.range φ → T.degree v = 3

/-- The side containing the taxon `x` of the bipartition of the taxa induced by deleting the edge
`e` of `T`. -/
def edgeSide (T : SimpleGraph V) (φ : X → V) (e : Sym2 V) (x : X) : Set X :=
  {y | (T.deleteEdges {e}).Reachable (φ x) (φ y)}

/-- The splits of `T`, as the family of their sides: the bipartitions of the taxa induced by
deleting an edge. -/
def splitSides (T : SimpleGraph V) (φ : X → V) : Set (Set X) :=
  {A | ∃ e ∈ T.edgeSet, ∃ x, A = edgeSide T φ e x}

/-- `X₁ | X₁ᶜ` is a *generalized split* of `T` (Section 3): a bipartition of the taxa induced by
deleting an edge from some binary refinement of `T`, that is, from a binary phylogenetic tree on the
taxa whose splits include those of `T`. -/
def IsGeneralizedSplit (T : SimpleGraph V) (φ : X → V) (X₁ : Set X) : Prop :=
  ∃ (k : ℕ) (T' : SimpleGraph (Fin k)) (φ' : X → Fin k), IsBinaryPhyloTree T' φ' ∧
    splitSides T φ ⊆ splitSides T' φ' ∧ X₁ ∈ splitSides T' φ'

variable [Fintype ι]

/-- The centering matrix `F = I − (1/n) 𝟙 𝟙ᵀ` (Section 4), with `n` the number of taxa. -/
def centering (ι : Type*) [Fintype ι] : Matrix ι ι ℝ :=
  1 - (Fintype.card ι : ℝ)⁻¹ • Matrix.of fun _ _ => 1

/-- The doubly centered matrix `H = −½ F D F` of a matrix of distances `D` (Section 4). -/
def doublyCentered (D : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  -(1 / 2 : ℝ) • (centering ι * D * centering ι)

/-- The formula (2) of NJ and BIONJ: the dissimilarity `δ_{vi} = λ δ_{1i} + (1 − λ) δ_{2i}` between
the node `v` that joins the taxa `x₁` and `x₂` and the taxon `i`. -/
def njUpdate (δ : ι → ι → ℝ) (x₁ x₂ : ι) (l : ℝ) (i : ι) : ℝ :=
  l * δ x₁ i + (1 - l) * δ x₂ i

/-- The objective (3) of BIONJ: `f(λ) = ∑_{i ≠ x₁, x₂} λ² δ_{1i} + λ(1 − λ)(δ_{1i} + δ_{2i} − δ_{12})
+ (1 − λ)² δ_{2i}`. -/
def bionjObjective (δ : ι → ι → ℝ) (x₁ x₂ : ι) (l : ℝ) : ℝ :=
  ∑ i ∈ univ \ {x₁, x₂}, (l ^ 2 * δ x₁ i + l * (1 - l) * (δ x₁ i + δ x₂ i - δ x₁ x₂) +
    (1 - l) ^ 2 * δ x₂ i)

end SharedDefinitions

-- END SHARED DEFINITIONS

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
        -∑ e ∈ pathEdges T v₁ v₂ ∩ pathEdges T v₃ v₄, w e) := by
  sorry

/-- **Theorem 1**: the common subpath is oriented in the same direction in both paths or in opposite
directions, and it is a path. -/
theorem theorem1_subpath (hT : T.IsTree) (v₁ v₂ v₃ v₄ : V) :
    ((∀ d ∈ pathDarts T v₁ v₂, d.edge ∈ pathEdges T v₃ v₄ → d ∈ pathDarts T v₃ v₄) ∨
      (∀ d ∈ pathDarts T v₁ v₂, d.edge ∈ pathEdges T v₃ v₄ → d.symm ∈ pathDarts T v₃ v₄)) ∧
    ∃ a b, pathEdges T v₁ v₂ ∩ pathEdges T v₃ v₄ = pathEdges T a b := by
  sorry

/-- **Theorem 1**, its last claim: `‖Ψ_v(v₂) − Ψ_v(v₁)‖ = √d(v₁, v₂)`. -/
theorem theorem1_norm (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v v₁ v₂ : V) :
    ‖sqrtEmbedding T w v v₂ - sqrtEmbedding T w v v₁‖ = √(treeDist T w v₁ v₂) := by
  sorry

/-- **Proposition 1**: with the edges ordered, `Ψ_{v₁}(v) = R Ψ_{v₂}(v) + a` for all nodes `v`, with
`R` the reflection in some coordinates of `ℝ^(m-1)`. -/
theorem proposition1 (hT : T.IsTree) (w : Sym2 V → ℝ) (o : Fin (Fintype.card V - 1) ≃ T.edgeSet)
    (v₁ v₂ : V) :
    ∃ (S : Set (Fin (Fintype.card V - 1))) (a : EuclideanSpace ℝ (Fin (Fintype.card V - 1))),
      ∀ v, sqrtEmbeddingFin T w o v₁ v =
        WithLp.toLp 2 (fun i => if i ∈ S then -sqrtEmbeddingFin T w o v₂ v i
          else sqrtEmbeddingFin T w o v₂ v i) + a := by
  sorry

/-- **Theorem 2**: for a set `L` of `n ≥ 1` nodes, `Ψ(L)` spans an affine space of dimension exactly
`n − 1`. -/
theorem theorem2 (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v : V) {L : Finset V}
    (hL : L.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (sqrtEmbedding T w v '' (L : Set V))) = L.card - 1 := by
  sorry

/-- **Theorem 3**: for disjoint sets of nodes, (a) the minimal spanning trees have no edges in
common, (b) the affine spans of their images are orthogonal, (c) the vectors across form acute or
right angles: (a) ↔ (b) and (a) ↔ (c). -/
theorem theorem3 (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v : V) {L₁ L₂ : Set V}
    (hL : Disjoint L₁ L₂) :
    (Disjoint (spanEdges T L₁) (spanEdges T L₂) ↔
      vectorSpan ℝ (sqrtEmbedding T w v '' L₁) ⟂ vectorSpan ℝ (sqrtEmbedding T w v '' L₂)) ∧
    (Disjoint (spanEdges T L₁) (spanEdges T L₂) ↔
      ∀ v₁ ∈ L₁, ∀ v₂ ∈ L₁, ∀ w₁ ∈ L₂, ∀ w₂ ∈ L₂,
        InnerProductGeometry.angle (sqrtEmbedding T w v v₁ - sqrtEmbedding T w v w₁)
          (sqrtEmbedding T w v v₂ - sqrtEmbedding T w v w₂) ≤ Real.pi / 2) := by
  sorry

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
          (sqrtEmbedding T w v (φ x₂) - sqrtEmbedding T w v (φ x₄)) ≤ Real.pi / 2) := by
  sorry

/-- The four-point condition for a generalized split, `x₁, x₂ ∈ X₁`, `x₃, x₄ ∈ X₂`:
`d(x₁, x₂) + d(x₃, x₄) ≤ d(x₁, x₃) + d(x₂, x₄) = d(x₁, x₄) + d(x₂, x₃)`. -/
theorem four_point [Fintype X] {φ : X → V} (hT : IsPhyloTree T φ) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    {X₁ : Set X} (h : IsGeneralizedSplit T φ X₁) {x₁ x₂ x₃ x₄ : X} (h₁ : x₁ ∈ X₁) (h₂ : x₂ ∈ X₁)
    (h₃ : x₃ ∈ X₁ᶜ) (h₄ : x₄ ∈ X₁ᶜ) :
    treeDist T w (φ x₁) (φ x₂) + treeDist T w (φ x₃) (φ x₄) ≤
        treeDist T w (φ x₁) (φ x₃) + treeDist T w (φ x₂) (φ x₄) ∧
      treeDist T w (φ x₁) (φ x₃) + treeDist T w (φ x₂) (φ x₄) =
        treeDist T w (φ x₁) (φ x₄) + treeDist T w (φ x₂) (φ x₃) := by
  sorry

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
  sorry

/-- Section 5: for a configuration `z` of the taxa whose squared distances are a tree metric, when
the taxa `x₁`, `x₂` joined into `v` form a generalized split (as a cherry does),
`δ̃_{vi}(λ₁) − δ̃_{vi}(λ₂)` is independent of `i`, where `δ̃_{vi}(λ) = ‖λz₁ + (1 − λ)z₂ − z_i‖²`. -/
theorem any_lambda [Fintype X] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : X → V} (hT : IsPhyloTree T φ) (hw : ∀ e ∈ T.edgeSet, 0 < w e) {z : X → E}
    (hz : ∀ x y, ‖z x - z y‖ ^ 2 = treeDist T w (φ x) (φ y)) {x₁ x₂ : X}
    (hs : IsGeneralizedSplit T φ {x₁, x₂}) (l₁ l₂ : ℝ) {i j : X} (hi : i ∉ ({x₁, x₂} : Set X))
    (hj : j ∉ ({x₁, x₂} : Set X)) :
    ‖l₁ • z x₁ + (1 - l₁) • z x₂ - z i‖ ^ 2 - ‖l₂ • z x₁ + (1 - l₂) • z x₂ - z i‖ ^ 2 =
      ‖l₁ • z x₁ + (1 - l₁) • z x₂ - z j‖ ^ 2 - ‖l₂ • z x₁ + (1 - l₂) • z x₂ - z j‖ ^ 2 := by
  sorry

/-- Section 5: for dissimilarities `δ_{ij} = ‖z_i − z_j‖²` of points of a Euclidean space, with at
least three taxa, BIONJ's objective (3) has the same minimizers on `[0, 1]` as the squared distance
from `λz₁ + (1 − λ)z₂` to the centroid of the other points. -/
theorem bionj_centroid {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (z : ι → E) {x₁ x₂ : ι} (h : x₁ ≠ x₂) (hn : 3 ≤ Fintype.card ι) (l : ℝ) :
    IsMinOn (bionjObjective (fun i j => ‖z i - z j‖ ^ 2) x₁ x₂) (Set.Icc 0 1) l ↔
      IsMinOn (fun l => ‖l • z x₁ + (1 - l) • z x₂ -
        ((univ \ {x₁, x₂} : Finset ι).card : ℝ)⁻¹ • ∑ i ∈ univ \ {x₁, x₂}, z i‖ ^ 2)
        (Set.Icc 0 1) l := by
  sorry

end Layer2017Challenge
