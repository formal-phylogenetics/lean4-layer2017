module

public import Layer2017.MDS
public import Layer2017.Quartet

/-!
# Section 1: Introduction, and its footnote on de Vienne et al. (2011)

The footnote of the introduction explains the gap in the argument of de Vienne et al. (2011): by
multidimensional scaling theory, a Euclidean embedding with the distances `√d` exists exactly when
`H = −½ F D F` is positive semidefinite; the covariance matrix `Σ` of the diffusion process on a
rooted version of the tree is positive definite, `H` is not, `Σ` depends on the root and `H` does
not, and the correct relationship is `H = F Σ F`. The conclusion adds that no principal component can
be left out without losing information.

* `exists_configuration_iff_posSemidef` (`fn:mds`): a symmetric matrix `D` with zero diagonal is the
  matrix of the squared distances of points of a Euclidean space exactly when `−½ F D F` is positive
  semidefinite.
* `rootCovariance T w ρ φ` (`fn:sigma`): the covariance `Σ` of the diffusion with root `ρ`, the
  length of the path that the paths from the root to two taxa share; `rootCovariance_eq_inner`: it is
  the Gram matrix of `Ψ_ρ`.
* `rootCovariance_posDef` (`fn:sigma-pd`): `Σ` is positive definite.
* `not_posDef_doublyCentered` (`fn:h-not-pd`): `H` is not.
* `rootCovariance_ne` (`fn:sigma-root`): `Σ` depends on the root location; `H` is a function of `D`.
* `doublyCentered_eq` (`fn:h-eq`): `H = F Σ F`.
* `rank_doublyCentered` (`concl:pca`): `H` has rank `n − 1`: every principal component carries
  information.
* `exists_configuration_sqrt` (`intro:config`): the points `Ψ(x_i)` have distances the square roots
  of the tree distances.
-/

@[expose] public noncomputable section

namespace Layer2017

open Finset Layer2017Challenge Matrix
open scoped Classical RealInnerProductSpace

variable {V X : Type*} [Fintype V] [Fintype X] {T : SimpleGraph V} {w : Sym2 V → ℝ}

/-- Footnote 1 (`fn:mds`), by multidimensional scaling theory: a symmetric matrix `D` with zero
diagonal is the matrix of the squared distances between points of a Euclidean space exactly when the
doubly centered matrix `−½ F D F` is positive semidefinite. -/
theorem exists_configuration_iff_posSemidef (D : Matrix X X ℝ) (hD : D.IsSymm)
    (h0 : ∀ x, D x x = 0) :
    (∃ (k : ℕ) (y : X → EuclideanSpace ℝ (Fin k)), ∀ x x', dist (y x) (y x') ^ 2 = D x x') ↔
      (doublyCentered D).PosSemidef := by
  constructor
  · rintro ⟨k, y, hy⟩
    rw [doublyCentered_eq_gram y fun x x' => (hy x x').symm]
    exact posSemidef_gram ℝ _
  · intro hH
    obtain ⟨M, hM⟩ := hH.exists_eq_transpose_mul_of_mulVec_eq_zero (doublyCentered_mulVec_one D)
    exact ⟨_, column M, dist_columns_sq hD h0 hM⟩

/-- Footnote 1 (`fn:sigma`): the covariance matrix `Σ` of the diffusion process on the tree rooted at
`ρ`: the covariance of the taxa `x` and `y` is the length of the path that `P_{ρ,x}` and `P_{ρ,y}`
share. -/
def rootCovariance (T : SimpleGraph V) (w : Sym2 V → ℝ) (ρ : V) (φ : X → V) : Matrix X X ℝ :=
  Matrix.of fun x y => ∑ e ∈ pathEdges T ρ (φ x) ∩ pathEdges T ρ (φ y), w e

omit [Fintype X] in
/-- `Σ` is the Gram matrix of the square root embedding with base node the root. -/
theorem rootCovariance_eq_inner (hw : ∀ e ∈ T.edgeSet, 0 < w e) (ρ : V) (φ : X → V) (x y : X) :
    rootCovariance T w ρ φ x y = ⟪sqrtEmbedding T w ρ (φ x), sqrtEmbedding T w ρ (φ y)⟫ := by
  have h : ∀ e : T.edgeSet,
      ⟪sqrtEmbedding T w ρ (φ x) e, sqrtEmbedding T w ρ (φ y) e⟫ =
        if (e : Sym2 V) ∈ pathEdges T ρ (φ x) ∩ pathEdges T ρ (φ y) then w e else 0 := by
    intro e
    have hwe := (hw e e.2).le
    rw [sqrtEmbedding_apply, sqrtEmbedding_apply]
    by_cases h₁ : (e : Sym2 V) ∈ pathEdges T ρ (φ x) <;>
      by_cases h₂ : (e : Sym2 V) ∈ pathEdges T ρ (φ y) <;>
      simp [h₁, h₂, mem_inter, Real.sq_sqrt hwe]
  rw [PiLp.inner_apply, Finset.sum_congr rfl fun e _ => h e,
    sum_edgeSet_ite _ (fun e he => pathEdges_subset_edgeSet _ _ e (mem_inter.1 he).1)]
  rfl

/-- Footnote 1 (`fn:sigma-pd`): the covariance matrix `Σ` of the diffusion process on a rooted
version of the tree, with its root `ρ` not a taxon, is positive definite. -/
theorem rootCovariance_posDef {φ : X → V} (hT : IsPhyloTree T φ) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    {ρ : V} (hρ : ρ ∉ Set.range φ) : (rootCovariance T w ρ φ).PosDef := by
  have hS : rootCovariance T w ρ φ = gram ℝ fun x => sqrtEmbedding T w ρ (φ x) := by
    ext x y
    exact rootCovariance_eq_inner hw ρ φ x y
  rw [hS]
  refine posDef_gram_of_linearIndependent ?_
  set L : Finset V := insert ρ (univ.image φ)
  have hρL : ρ ∈ L := mem_insert_self _ _
  have h := (affineIndependent_iff_linearIndependent_vsub ℝ _ (⟨ρ, hρL⟩ : L)).1
    (theorem2_affineIndependent hT.1 hw ρ L)
  let f : X → {u : L // u ≠ ⟨ρ, hρL⟩} := fun x =>
    ⟨⟨φ x, mem_insert_of_mem (mem_image_of_mem φ (mem_univ x))⟩,
      fun hx => hρ ⟨x, congrArg Subtype.val hx⟩⟩
  have hf : Function.Injective f := fun a b hab =>
    hT.2.1 (congrArg (fun u : {u : L // u ≠ ⟨ρ, hρL⟩} => ((u : L) : V)) hab)
  have h0 : sqrtEmbedding T w ρ ρ = 0 := by
    ext e
    simp [sqrtEmbedding_apply]
  convert h.comp f hf using 1
  funext x
  simp [f, h0]

/-- Footnote 1 (`fn:h-not-pd`): `H` is not positive definite. -/
theorem not_posDef_doublyCentered [Nonempty X] (D : Matrix X X ℝ) : ¬ (doublyCentered D).PosDef := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  have hne : (fun _ => (1 : ℝ)) ≠ 0 := fun h1 => one_ne_zero (congrFun h1 x)
  have := h.dotProduct_mulVec_pos hne
  rw [doublyCentered_mulVec_one, dotProduct_zero] at this
  exact lt_irrefl _ this

/-- Footnote 1 (`fn:sigma-root`): `Σ` depends on the root location. On the quartet tree with unit
edge lengths, the covariance of the taxa `0` and `1` is `0` with the root at `4` and `1` with the
root at `5`. The matrix `H` is a function of `D` alone. -/
theorem rootCovariance_ne :
    rootCovariance quartet (fun _ => 1) 4 quartetTaxon 0 1 = 0 ∧
      rootCovariance quartet (fun _ => 1) 5 quartetTaxon 0 1 = 1 := by
  have h0 : quartetTaxon 0 = 0 := rfl
  have h1 : quartetTaxon 1 = 1 := rfl
  simp only [rootCovariance, of_apply, h0, h1, quartet_pathEdges_4_0, quartet_pathEdges_4_1,
    quartet_pathEdges_5_0, quartet_pathEdges_5_1]
  constructor
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_zero, Finset.card_eq_zero]
    ext e
    simp only [mem_inter, mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    simp
  · rw [Finset.sum_const, Finset.card_eq_one.2 ⟨s(4, 5), ?_⟩, one_smul]
    ext e
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, h' | h'⟩ <;> simp_all
    · rintro rfl
      simp

omit [Fintype V] in
/-- Footnote 1 (`fn:h-eq`): the correct relationship `H = F Σ F`, for any root. -/
theorem doublyCentered_eq (hT : T.IsTree) (w : Sym2 V → ℝ) (ρ : V) (φ : X → V) :
    doublyCentered (distMatrix T w φ) =
      centering X * rootCovariance T w ρ φ * centering X := by
  refine doublyCentered_eq_of_eq_add _ _ (fun x => rootCovariance T w ρ φ x x) fun x y => ?_
  simp only [distMatrix, rootCovariance, of_apply, inter_self, treeDist]
  set A := pathEdges T ρ (φ x)
  set B := pathEdges T ρ (φ y)
  have hP : pathEdges T (φ x) (φ y) = (A \ B) ∪ (B \ A) := by
    ext e
    rw [mem_pathEdges_iff_xor hT ρ, mem_union, mem_sdiff, mem_sdiff]
    tauto
  rw [hP, sum_union disjoint_sdiff_sdiff, ← sum_inter_add_sum_sdiff A B w,
    ← sum_inter_add_sum_sdiff B A w, inter_comm B A]
  ring

/-- Conclusion (`concl:pca`), by Theorem 2: `H` has rank `n − 1`, so that focusing on only some of
its principal components always loses information. -/
theorem rank_doublyCentered (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) {φ : X → V}
    (hφ : Function.Injective φ) [Nonempty X] :
    (doublyCentered (distMatrix T w φ)).rank = Fintype.card X - 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [doublyCentered_eq_gram _ (distMatrix_eq_dist_sq hT hw φ (φ x₀)), rank_gram]
  exact (affineIndependent_sqrtEmbedding_comp hT hw hφ (φ x₀)).finrank_span_range_sub_centroid

omit [Fintype X] in
/-- Introduction (`intro:config`): the points `Ψ(x_i)` of the taxa have distances exactly the square
roots of the tree distances between the taxa. -/
theorem exists_configuration_sqrt (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (φ : X → V) :
    ∃ P : X → EuclideanSpace ℝ T.edgeSet, ∀ x y, dist (P x) (P y) = √(treeDist T w (φ x) (φ y)) := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | inr h =>
    obtain ⟨x₀⟩ := h
    exact ⟨fun x => sqrtEmbedding T w (φ x₀) (φ x), fun x y => dist_sqrtEmbedding hT hw _ _ _⟩

end Layer2017
