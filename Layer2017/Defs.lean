module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Layer2017/Challenge.lean`
(formalize-math-paper, `references/palomar.md`, Section 2).

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `Phylogenetics` or from any other repository of the collection. The library proves
that these definitions agree with those of `Phylogenetics` that it uses.

A metric tree (Section 2 of the paper) is a Mathlib `SimpleGraph` `T` on a finite type of nodes `V`
that is a tree, with a length `w e` for each edge `e`, positive on the edges of `T`. Its leaves are
labelled by the taxa through `φ : X → V`.

* `pathEdges T v u`, `pathDarts T v u`: the path `P_{v,u}` from `v` to `u`, as a set of edges and as
  a set of edges oriented from `v` to `u`.
* `treeDist T w v u`: the tree metric `d(v, u)`.
* `sqrtEmbedding T w v`: the square root embedding `Ψ_v` (Definition 1), with one coordinate for
  each edge; `sqrtEmbeddingFin`: the same with the edges ordered, in `ℝ^(m-1)`.
* `spanEdges T L`: the edges of the minimal spanning tree of the nodes `L`.
* `IsPhyloTree`, `IsBinaryPhyloTree`, `splitSides`, `IsGeneralizedSplit`: phylogenetic trees, their
  splits, and the generalized splits of Section 3.
* `centering`, `doublyCentered`: the matrices `F` and `H = -½ F D F` of Section 4.
* `njUpdate`, `bionjObjective`: the formula (2) and the objective (3) of Section 5.
-/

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

end Layer2017Challenge
