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

/-- An angle is acute or right exactly when the dot product is nonnegative. -/
theorem angle_le_pi_div_two_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : angle x y ≤ π / 2 ↔ 0 ≤ ⟪x, y⟫ := by
  rw [← not_lt, ← inner_neg_iff_pi_div_two_lt_angle, not_lt]

/-- A positive dot product makes an acute angle. -/
theorem angle_lt_pi_div_two_of_inner_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (h : 0 < ⟪x, y⟫) : angle x y < π / 2 := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  have hy : y ≠ 0 := by rintro rfl; simp at h
  rw [angle, Real.arccos_lt_pi_div_two]
  exact div_pos h (mul_pos (norm_pos_iff.2 hx) (norm_pos_iff.2 hy))

/-- `‖a − c‖² + ‖b − d‖² − ‖a − d‖² − ‖b − c‖² = 2 (a − b) · (d − c)`. -/
theorem norm_sub_sq_four_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c d : E) :
    ‖a - c‖ ^ 2 + ‖b - d‖ ^ 2 - ‖a - d‖ ^ 2 - ‖b - c‖ ^ 2 = 2 * ⟪a - b, d - c⟫ := by
  simp only [@norm_sub_sq_real, inner_sub_left, inner_sub_right, real_inner_comm]
  ring

/-- `‖a − c‖² + ‖b − d‖² − ‖a − b‖² − ‖c − d‖² = 2 (a − d) · (b − c)`. -/
theorem norm_sub_sq_four_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c d : E) :
    ‖a - c‖ ^ 2 + ‖b - d‖ ^ 2 - ‖a - b‖ ^ 2 - ‖c - d‖ ^ 2 = 2 * ⟪a - d, b - c⟫ := by
  simp only [@norm_sub_sq_real, inner_sub_left, inner_sub_right, real_inner_comm]
  ring

/-- The squared distance between `Ψ(a)` and `Ψ(b)` is the tree distance (Theorem 1). -/
theorem norm_sub_sq_sqrtEmbedding (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v a b : V) :
    ‖sqrtEmbedding T w v a - sqrtEmbedding T w v b‖ ^ 2 = treeDist T w a b := by
  rw [theorem1_norm hT hw, Real.sq_sqrt (treeDist_nonneg hw b a), treeDist_comm hT]

/-- A path does not traverse an edge in both directions. -/
theorem not_mem_pathDarts_symm (hT : T.IsTree) {d : T.Dart} {v u : V} (hd : d ∈ pathDarts T v u)
    (hs : d.symm ∈ pathDarts T v u) : False := by
  obtain ⟨d₀, -, huniq⟩ := existsUnique_mem_pathDarts hT (edge_mem_pathEdges_of_mem_pathDarts hd)
  have h₁ := huniq d ⟨rfl, hd⟩
  have h₂ := huniq d.symm ⟨d.edge_symm, hs⟩
  exact d.symm_ne (h₂.trans h₁.symm)

/-- In the proof of Theorem 3 (`thm:ortho`), by Theorem 1: when a dart of `P_{v₁,v₂}` is traversed
in the opposite direction by `P_{v₃,v₄}`, the dot product is `−∑_{e ∈ P} w(e)`. -/
theorem inner_eq_neg_of_symm (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v : V)
    {v₁ v₂ v₃ v₄ : V} {d : T.Dart} (hd : d ∈ pathDarts T v₁ v₂) (hd' : d.symm ∈ pathDarts T v₃ v₄) :
    ⟪sqrtEmbedding T w v v₂ - sqrtEmbedding T w v v₁,
      sqrtEmbedding T w v v₄ - sqrtEmbedding T w v v₃⟫ =
      -∑ e ∈ pathEdges T v₁ v₂ ∩ pathEdges T v₃ v₄, w e := by
  rcases theorem1_orientation hT v₁ v₂ v₃ v₄ with h | h
  · have he : d.edge ∈ pathEdges T v₃ v₄ := by
      rw [← d.edge_symm]
      exact edge_mem_pathEdges_of_mem_pathDarts hd'
    exact (not_mem_pathDarts_symm hT (h d hd he) hd').elim
  · exact (theorem1 hT hw v v₁ v₂ v₃ v₄).2 h

/-- By Theorem 1: when a dart of `P_{v₁,v₂}` is traversed in the same direction by `P_{v₃,v₄}`, the
dot product is `∑_{e ∈ P} w(e)`. -/
theorem inner_eq_of_mem (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v : V)
    {v₁ v₂ v₃ v₄ : V} {d : T.Dart} (hd : d ∈ pathDarts T v₁ v₂) (hd' : d ∈ pathDarts T v₃ v₄) :
    ⟪sqrtEmbedding T w v v₂ - sqrtEmbedding T w v v₁,
      sqrtEmbedding T w v v₄ - sqrtEmbedding T w v v₃⟫ =
      ∑ e ∈ pathEdges T v₁ v₂ ∩ pathEdges T v₃ v₄, w e := by
  rcases theorem1_orientation hT v₁ v₂ v₃ v₄ with h | h
  · exact (theorem1 hT hw v v₁ v₂ v₃ v₄).1 h
  · have he : d.edge ∈ pathEdges T v₃ v₄ := edge_mem_pathEdges_of_mem_pathDarts hd'
    exact (not_mem_pathDarts_symm hT hd' (h d hd he)).elim

/-- In the proof of Theorem 3 (`thm:ortho`), by Theorem 1: the dot product of `Ψ(v₂) − Ψ(v₁)` and
`Ψ(v₄) − Ψ(v₃)` vanishes exactly when the paths have no edge in common. -/
theorem inner_eq_zero_iff_disjoint (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    (v v₁ v₂ v₃ v₄ : V) :
    ⟪sqrtEmbedding T w v v₂ - sqrtEmbedding T w v v₁,
      sqrtEmbedding T w v v₄ - sqrtEmbedding T w v v₃⟫ = 0 ↔
      Disjoint (pathEdges T v₁ v₂) (pathEdges T v₃ v₄) := by
  have hpos : ∀ e ∈ pathEdges T v₁ v₂ ∩ pathEdges T v₃ v₄, 0 < w e := fun e he =>
    hw e (pathEdges_subset_edgeSet v₁ v₂ e (mem_inter.1 he).1)
  have key : ∑ e ∈ pathEdges T v₁ v₂ ∩ pathEdges T v₃ v₄, w e = 0 ↔
      Disjoint (pathEdges T v₁ v₂) (pathEdges T v₃ v₄) := by
    rw [disjoint_iff_inter_eq_empty]
    constructor
    · intro h
      by_contra hne
      exact (sum_pos hpos (nonempty_iff_ne_empty.2 hne)).ne' h
    · intro h
      rw [h, sum_empty]
  rcases theorem1_orientation hT v₁ v₂ v₃ v₄ with h | h
  · rw [(theorem1 hT hw v v₁ v₂ v₃ v₄).1 h, key]
  · rw [(theorem1 hT hw v v₁ v₂ v₃ v₄).2 h, neg_eq_zero, key]

/-- The orientation of a dart of a path of the tree, by sides: the path from `v` to `u` traverses
`d` or `d.symm` when `d.edge` separates `v` from `u`. -/
theorem mem_pathDarts_or_symm (hT : T.IsTree) {d : T.Dart} {v u : V}
    (he : d.edge ∈ pathEdges T v u) : d ∈ pathDarts T v u ∨ d.symm ∈ pathDarts T v u := by
  obtain ⟨d₀, ⟨hd₀e, hd₀⟩, -⟩ := existsUnique_mem_pathDarts hT he
  rcases (SimpleGraph.dart_edge_eq_iff d₀ d).1 hd₀e with h | h
  · exact Or.inl (h ▸ hd₀)
  · exact Or.inr (h ▸ hd₀)

/-- The reverse path traverses the reverse darts. -/
theorem symm_mem_pathDarts_comm (hT : T.IsTree) {d : T.Dart} {v u : V} (hd : d ∈ pathDarts T v u) :
    d.symm ∈ pathDarts T u v := by
  rw [mem_pathDarts_iff hT] at hd ⊢
  simp only [SimpleGraph.Dart.edge_symm]
  exact ⟨hd.2.symm, hd.1.symm⟩

/-- **Theorem 2** (`thm:dimcor`): the images of any `n` nodes are affinely independent. -/
theorem theorem2_affineIndependent (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v : V)
    (L : Finset V) : AffineIndependent ℝ fun u : L => sqrtEmbedding T w v u := by
  induction L using Finset.strongInduction generalizing v with
  | H L ih =>
  by_cases hL : L.card ≤ 1
  · have : Subsingleton L := Finset.card_le_one_iff_subsingleton_coe.1 hL
    exact affineIndependent_of_subsingleton ℝ _
  push Not at hL
  -- a leaf `w'` of the subtree spanned by `L`, its edge `e`, and a base node `v' ≠ w'` of `L`
  obtain ⟨w', hw', e, he, -, -, hsep⟩ := exists_leaf_spanEdges hT (L := L) (by omega)
  obtain ⟨v', hv', hv'w⟩ := L.exists_mem_ne hL w'
  have heT : e ∈ T.edgeSet := spanEdges_subset_edgeSet _ he
  -- the choice of the base node changes the images by an isometry (Proposition 1)
  suffices h : AffineIndependent ℝ fun u : L => sqrtEmbedding T w v' u by
    obtain ⟨f, hf⟩ := exists_isometry_base hT w v v'
    have := h.map' f.toAffineEquiv.toAffineMap f.injective
    convert this using 1
    funext u
    simp [hf]
  -- `L' = L \ {w'}` spans an `(n − 2)`-dimensional space, by induction
  let i : L := ⟨w', hw'⟩
  refine AffineIndependent.affineIndependent_of_notMem_span (i := i) ?_ ?_
  · let emb : {y : L // y ≠ i} ↪ L.erase w' :=
      ⟨fun y => ⟨y.1.1, mem_erase.2 ⟨fun h => y.2 (Subtype.ext h), y.1.2⟩⟩, fun a b h => by
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext (Subtype.ext h)⟩
    exact (ih (L.erase w') (erase_ssubset hw') v').comp_embedding emb
  · -- the `e`-coordinate of the images of `L'` is `0`, that of `Ψ(w')` is positive
    intro hmem
    have hsv' : Sep T e v' w' := fun h => hsep v' hv' hv'w h.symm
    have hzero : ∀ x ∈ L, x ≠ w' → sqrtEmbedding T w v' x ⟨e, heT⟩ = 0 := by
      intro x hx hxw
      rw [sqrtEmbedding_apply]
      have hnot : ¬ Sep T e v' x := by
        rw [sep_iff_sep_iff hT heT v' w' x]
        exact fun h => (h.1 hsv') (hsep x hx hxw)
      simp only [mem_pathEdges_iff hT, heT, true_and, hnot, ↓reduceIte]
    have hpos : sqrtEmbedding T w v' w' ⟨e, heT⟩ = √(w e) := by
      rw [sqrtEmbedding_apply]
      simp only [mem_pathEdges_iff hT, heT, true_and, hsv', ↓reduceIte]
    let Q : AffineSubspace ℝ (EuclideanSpace ℝ T.edgeSet) :=
      (LinearMap.ker ((EuclideanSpace.proj (𝕜 := ℝ) (⟨e, heT⟩ : T.edgeSet) :
        EuclideanSpace ℝ T.edgeSet →L[ℝ] ℝ) : EuclideanSpace ℝ T.edgeSet →ₗ[ℝ] ℝ)).toAffineSubspace
    have hle : affineSpan ℝ ((fun u : L => sqrtEmbedding T w v' u) '' {x | x ≠ i}) ≤ Q := by
      rw [affineSpan_le]
      rintro _ ⟨x, hx, rfl⟩
      simp only [Q, SetLike.mem_coe, Submodule.mem_toAffineSubspace, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, EuclideanSpace.proj, PiLp.proj_apply]
      exact hzero x.1 x.2 fun h => hx (Subtype.ext h)
    have h₁ := hle hmem
    simp only [Q, Submodule.mem_toAffineSubspace, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, EuclideanSpace.proj, PiLp.proj_apply] at h₁
    have h₂ : sqrtEmbedding T w v' w' ⟨e, heT⟩ = 0 := h₁
    rw [hpos] at h₂
    exact (Real.sqrt_pos.2 (hw e heT)).ne' h₂

/-- **Theorem 2** (`thm:dimcor`): for a set `L` of `n ≥ 1` nodes, `Ψ(L)` spans an affine space of
dimension exactly `n − 1`. -/
theorem theorem2 (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v : V) {L : Finset V}
    (hL : L.Nonempty) :
    finrank ℝ (vectorSpan ℝ (sqrtEmbedding T w v '' (L : Set V))) = L.card - 1 := by
  rw [Set.image_eq_range]
  exact (theorem2_affineIndependent hT hw v L).finrank_vectorSpan
    (by rw [Fintype.card_coe]; have := hL.card_pos; omega)

/-- After Theorem 2 (`sec3:congruent`): any two configurations in `ℝ^(n-1)` of a set of `n` nodes
with the pairwise distances `√d` are obtained from each other by a unique Euclidean isometry of
`ℝ^(n-1)`. -/
theorem existsUnique_isometry (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) {L : Finset V}
    (p q : L → EuclideanSpace ℝ (Fin (L.card - 1)))
    (hp : ∀ a b, dist (p a) (p b) = √(treeDist T w a b))
    (hq : ∀ a b, dist (q a) (q b) = √(treeDist T w a b)) :
    ∃! f : EuclideanSpace ℝ (Fin (L.card - 1)) ≃ᵢ EuclideanSpace ℝ (Fin (L.card - 1)),
      ∀ a, f (p a) = q a := by
  -- by Theorem 2, the `n` points span `ℝ^(n-1)`; basic facts of Euclidean geometry do the rest
  rcases L.eq_empty_or_nonempty with hL | ⟨v, hv⟩
  · have h0 : L.card - 1 = 0 := by simp [hL]
    have hsub : ∀ x y : EuclideanSpace ℝ (Fin (L.card - 1)), x = y := fun x y => by
      ext i
      exact absurd i.2 (by omega)
    exact ⟨IsometryEquiv.refl _, fun a => absurd a.2 (by simp [hL]),
      fun g _ => IsometryEquiv.ext fun x => hsub _ _⟩
  · have hind : AffineIndependent ℝ p :=
      (theorem2_affineIndependent hT hw v L).of_forall_dist_eq fun a b => by
        rw [hp, dist_sqrtEmbedding hT hw]
    exact existsUnique_isometryEquiv_of_dist_eq finrank_euclideanSpace_fin
      (by rw [Fintype.card_coe]; have := hv; have := L.card_pos.2 ⟨v, hv⟩; omega) hind
      fun a b => by rw [hq, hp]

/-- **Figure 2** (`fig:tet`): a configuration of `n` nodes in `ℝ^k` with the distances `√d` has
`n ≤ k + 1`. In particular the six nodes of a quartet tree can be embedded only in a space of
dimension at least five. -/
theorem card_le_of_configuration (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (L : Finset V)
    {k : ℕ} (y : L → EuclideanSpace ℝ (Fin k)) (hy : ∀ a b, dist (y a) (y b) = √(treeDist T w a b)) :
    L.card ≤ k + 1 := by
  rcases L.eq_empty_or_nonempty with rfl | ⟨v, -⟩
  · simp
  have hy' : AffineIndependent ℝ y :=
    (theorem2_affineIndependent hT hw v L).of_forall_dist_eq fun a b => by
      rw [hy, dist_sqrtEmbedding hT hw]
  have h₁ := hy'.card_le_finrank_succ
  have h₂ := Submodule.finrank_le (vectorSpan ℝ (Set.range y))
  rw [finrank_euclideanSpace_fin] at h₂
  rw [Fintype.card_coe] at h₁
  omega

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
  -- `e` lies on `P_{x₃,x₁}` and `P_{x₄,x₂}`, traversed in the same direction (Theorem 1)
  have he₃₁ : e ∈ pathEdges T x₃ x₁ := (mem_pathEdges_iff hT).2 ⟨he, fun h => h₁₃ h.symm⟩
  obtain ⟨d, ⟨rfl, hd⟩, -⟩ := existsUnique_mem_pathDarts hT he₃₁
  have hd' : d ∈ pathDarts T x₄ x₂ := by
    rw [mem_pathDarts_iff hT] at hd ⊢
    exact ⟨(not_not.1 h₃₄).symm.trans hd.1, hd.2.trans (not_not.1 h₁₂)⟩
  rw [inner_eq_of_mem hT hw v hd hd']
  exact single_le_sum (fun e he => (hw e (pathEdges_subset_edgeSet _ _ e (mem_inter.1 he).1)).le)
    (mem_inter.2 ⟨he₃₁, edge_mem_pathEdges_of_mem_pathDarts hd'⟩)

/-- **Figure 2** (`fig:tet`): across the split of an edge, the vectors form an acute angle. -/
theorem angle_lt_pi_div_two_of_sep (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v : V)
    {e : Sym2 V} (he : e ∈ T.edgeSet) {x₁ x₂ x₃ x₄ : V} (h₁₂ : ¬ Sep T e x₁ x₂)
    (h₃₄ : ¬ Sep T e x₃ x₄) (h₁₃ : Sep T e x₁ x₃) :
    angle (sqrtEmbedding T w v x₁ - sqrtEmbedding T w v x₃)
      (sqrtEmbedding T w v x₂ - sqrtEmbedding T w v x₄) < π / 2 :=
  angle_lt_pi_div_two_of_inner_pos
    ((hw e he).trans_le (inner_ge_of_sep hT hw v he h₁₂ h₃₄ h₁₃))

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
  have hdisj : Disjoint (spanEdges T L₁) (spanEdges T L₂) ↔ ∀ v₁ ∈ L₁, ∀ v₂ ∈ L₁, ∀ w₁ ∈ L₂,
      ∀ w₂ ∈ L₂, Disjoint (pathEdges T v₁ v₂) (pathEdges T w₁ w₂) := by
    rw [Set.disjoint_left]
    constructor
    · intro h v₁ h₁ v₂ h₂ w₁ k₁ w₂ k₂
      exact Finset.disjoint_left.2 fun e he he' => h ⟨v₁, h₁, v₂, h₂, he⟩ ⟨w₁, k₁, w₂, k₂, he'⟩
    · rintro h e ⟨v₁, h₁, v₂, h₂, he⟩ ⟨w₁, k₁, w₂, k₂, he'⟩
      exact Finset.disjoint_left.1 (h v₁ h₁ v₂ h₂ w₁ k₁ w₂ k₂) he he'
  have hpos : ∀ {a b c d : V}, ∀ e ∈ pathEdges T a b ∩ pathEdges T c d, 0 ≤ w e := fun e he =>
    (hw e (pathEdges_subset_edgeSet _ _ e (mem_inter.1 he).1)).le
  have n₁ : ∀ d : T.Dart, ¬ (T.deleteEdges {d.edge}).Reachable d.fst d.snd := fun d =>
    Phylogenetics.SplitsEquivalence.not_reachable_deleteEdges hT.isAcyclic d.adj
  refine ⟨?_, ?_⟩
  · -- (a) ↔ (b): the spans are orthogonal exactly when the differences are, and by Theorem 1 this is
    -- the disjointness of the paths
    rw [vectorSpan_def, vectorSpan_def, Submodule.isOrtho_span, hdisj]
    constructor
    · rintro h _ ⟨_, ⟨v₁, h₁, rfl⟩, _, ⟨v₂, h₂, rfl⟩, rfl⟩ _ ⟨_, ⟨w₁, k₁, rfl⟩, _, ⟨w₂, k₂, rfl⟩, rfl⟩
      simp only [vsub_eq_sub]
      rw [inner_eq_zero_iff_disjoint hT hw v v₂ v₁ w₂ w₁, pathEdges_comm hT v₂ v₁,
        pathEdges_comm hT w₂ w₁]
      exact h v₁ h₁ v₂ h₂ w₁ k₁ w₂ k₂
    · intro h v₁ h₁ v₂ h₂ w₁ k₁ w₂ k₂
      have := h ⟨_, ⟨v₂, h₂, rfl⟩, _, ⟨v₁, h₁, rfl⟩, rfl⟩ ⟨_, ⟨w₂, k₂, rfl⟩, _, ⟨w₁, k₁, rfl⟩, rfl⟩
      simp only [vsub_eq_sub] at this
      exact (inner_eq_zero_iff_disjoint hT hw v v₁ v₂ w₁ w₂).1 this
  · -- (a) ↔ (c): an obtuse angle is a common edge with opposite orientations (Theorem 1)
    rw [hdisj]
    constructor
    · intro h v₁ h₁ v₂ h₂ w₁ k₁ w₂ k₂
      rw [angle_le_pi_div_two_iff]
      by_contra hneg
      push Not at hneg
      rcases theorem1_orientation hT w₁ v₁ w₂ v₂ with ho | ho
      · rw [(theorem1 hT hw v w₁ v₁ w₂ v₂).1 ho] at hneg
        exact absurd hneg (not_lt.2 (sum_nonneg hpos))
      · rw [(theorem1 hT hw v w₁ v₁ w₂ v₂).2 ho] at hneg
        obtain ⟨e, he⟩ : (pathEdges T w₁ v₁ ∩ pathEdges T w₂ v₂).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty] at hemp
          simp [hemp] at hneg
        obtain ⟨d, ⟨rfl, hd⟩, -⟩ := existsUnique_mem_pathDarts hT (mem_inter.1 he).1
        have hd' := ho d hd (mem_inter.1 he).2
        rw [mem_pathDarts_iff hT] at hd hd'
        rw [SimpleGraph.Dart.edge_symm] at hd'
        have h₁₂ : d.edge ∈ pathEdges T v₁ v₂ :=
          (mem_pathEdges_iff hT).2 ⟨d.edge_mem, fun h => n₁ d (hd'.2.trans (h.symm.trans hd.2.symm))⟩
        have h₃₄ : d.edge ∈ pathEdges T w₁ w₂ :=
          (mem_pathEdges_iff hT).2 ⟨d.edge_mem, fun h => n₁ d (hd.1.symm.trans (h.trans hd'.1))⟩
        exact Finset.disjoint_left.1 (h v₁ h₁ v₂ h₂ w₁ k₁ w₂ k₂) h₁₂ h₃₄
    · intro h
      by_contra hnd
      push Not at hnd
      obtain ⟨a, ha, b, hb, c, hc, c', hc', hnd⟩ := hnd
      obtain ⟨e, he₁, he₂⟩ := Finset.not_disjoint_iff.1 hnd
      rw [pathEdges_comm hT a b] at he₁
      obtain ⟨d₀, ⟨rfl, hd₀⟩, -⟩ := existsUnique_mem_pathDarts hT he₁
      obtain ⟨w₁, k₁, w₂, k₂, hw₁₂⟩ : ∃ w₁ ∈ L₂, ∃ w₂ ∈ L₂, d₀ ∈ pathDarts T w₁ w₂ := by
        rcases mem_pathDarts_or_symm hT he₂ with h' | h'
        · exact ⟨c, hc, c', hc', h'⟩
        · exact ⟨c', hc', c, hc, by simpa using symm_mem_pathDarts_comm hT h'⟩
      have hang := h a ha b hb w₁ k₁ w₂ k₂
      rw [angle_le_pi_div_two_iff] at hang
      rw [mem_pathDarts_iff hT] at hd₀ hw₁₂
      have hA : d₀ ∈ pathDarts T w₁ a := (mem_pathDarts_iff hT d₀).2 ⟨hw₁₂.1, hd₀.2⟩
      have hB : d₀.symm ∈ pathDarts T w₂ b := (mem_pathDarts_iff hT d₀.symm).2 (by
        rw [SimpleGraph.Dart.edge_symm]
        exact ⟨hw₁₂.2.symm, hd₀.1.symm⟩)
      rw [inner_eq_neg_of_symm hT hw v hA hB] at hang
      have hmem : d₀.edge ∈ pathEdges T w₁ a ∩ pathEdges T w₂ b := mem_inter.2
        ⟨edge_mem_pathEdges_of_mem_pathDarts hA, by
          rw [← d₀.edge_symm]; exact edge_mem_pathEdges_of_mem_pathDarts hB⟩
      have h₁ := single_le_sum hpos hmem
      have h₂ := hw _ d₀.edge_mem
      linarith

/-- After Theorem 3 (`sec3:no-obtuse`): no angle at a point in the configuration is obtuse. -/
theorem angle_le_pi_div_two (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v v₁ v₂ u : V) :
    angle (sqrtEmbedding T w v v₁ - sqrtEmbedding T w v u)
      (sqrtEmbedding T w v v₂ - sqrtEmbedding T w v u) ≤ π / 2 := by
  -- Theorem 3 with `L₁ = {v₁, v₂}` and `L₂ = {u}`, whose minimal spanning tree has no edge
  by_cases h₁ : u = v₁
  · subst h₁
    simp
  by_cases h₂ : u = v₂
  · subst h₂
    simp
  have hd : Disjoint ({v₁, v₂} : Set V) {u} := by
    rw [Set.disjoint_singleton_right]
    rintro (h | h)
    · exact h₁ h
    · exact h₂ h
  refine ((theorem3 hT hw v hd).2.1 ?_) v₁ (by simp) v₂ (by simp) u rfl u rfl
  rw [Set.disjoint_left]
  rintro e - ⟨a, ha, b, hb, he⟩
  rw [Set.mem_singleton_iff] at ha hb
  subst ha hb
  simp at he

/-- Before Corollary 1 (`sec3:gen-split`): a generalized split gives sets of taxa whose minimal
spanning trees contain no common edges. -/
theorem spanEdges_disjoint_of_isGeneralizedSplit [Fintype X] {φ : X → V} (hT : IsPhyloTree T φ)
    {X₁ : Set X} (h : IsGeneralizedSplit T φ X₁) :
    Disjoint (spanEdges T (φ '' X₁)) (spanEdges T (φ '' X₁ᶜ)) :=
  (spanEdges_disjoint_iff_compatible hT X₁).2 (compatible_of_isGeneralizedSplit h)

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
  -- a generalized split has sides whose minimal spanning trees share no edge, and conversely
  -- (`isGeneralizedSplit_of_compatible`); Theorem 3 does the rest
  have hdisjL : Disjoint (φ '' X₁) (φ '' X₁ᶜ) := by
    rw [Set.disjoint_image_iff hT.2.1]
    exact disjoint_compl_right
  have h₃ := theorem3 hT.1 hw v hdisjL
  have hgs : IsGeneralizedSplit T φ X₁ ↔ Disjoint (spanEdges T (φ '' X₁)) (spanEdges T (φ '' X₁ᶜ)) :=
    ⟨spanEdges_disjoint_of_isGeneralizedSplit hT, fun h =>
      isGeneralizedSplit_of_compatible hT h₁ h₂ ((spanEdges_disjoint_iff_compatible hT X₁).1 h)⟩
  refine ⟨by rw [hgs, Set.image_comp, Set.image_comp]; exact h₃.1, ?_⟩
  rw [hgs, h₃.2]
  simp only [Set.forall_mem_image]

/-- After Corollary 1 (`sec3:four-point`): with `d(x_i, x_j) = ‖Ψ(x_i) − Ψ(x_j)‖²`, the equality of
the four-point condition, for all `x₁, x₂ ∈ X₁` and `x₃, x₄ ∈ X₂`, is condition (a) of
Corollary 1. -/
theorem four_point_eq_iff [Fintype X] {φ : X → V} (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    (v : V) (X₁ X₂ : Set X) :
    (∀ x₁ ∈ X₁, ∀ x₂ ∈ X₁, ∀ x₃ ∈ X₂, ∀ x₄ ∈ X₂,
      treeDist T w (φ x₁) (φ x₃) + treeDist T w (φ x₂) (φ x₄) =
        treeDist T w (φ x₁) (φ x₄) + treeDist T w (φ x₂) (φ x₃)) ↔
      vectorSpan ℝ (sqrtEmbedding T w v ∘ φ '' X₁) ⟂ vectorSpan ℝ (sqrtEmbedding T w v ∘ φ '' X₂) := by
  have hd := norm_sub_sq_sqrtEmbedding hT hw v
  rw [vectorSpan_def, vectorSpan_def, Submodule.isOrtho_span]
  constructor
  · rintro h _ ⟨_, ⟨x₁, h₁, rfl⟩, _, ⟨x₂, h₂, rfl⟩, rfl⟩ _ ⟨_, ⟨x₄, h₄, rfl⟩, _, ⟨x₃, h₃, rfl⟩, rfl⟩
    have := norm_sub_sq_four_eq (sqrtEmbedding T w v (φ x₁)) (sqrtEmbedding T w v (φ x₂))
      (sqrtEmbedding T w v (φ x₃)) (sqrtEmbedding T w v (φ x₄))
    rw [hd, hd, hd, hd, h x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄] at this
    simp only [Function.comp, vsub_eq_sub]
    linarith
  · intro h x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄
    have h' := h ⟨_, ⟨x₁, h₁, rfl⟩, _, ⟨x₂, h₂, rfl⟩, rfl⟩ ⟨_, ⟨x₄, h₄, rfl⟩, _, ⟨x₃, h₃, rfl⟩, rfl⟩
    simp only [Function.comp, vsub_eq_sub] at h'
    have := norm_sub_sq_four_eq (sqrtEmbedding T w v (φ x₁)) (sqrtEmbedding T w v (φ x₂))
      (sqrtEmbedding T w v (φ x₃)) (sqrtEmbedding T w v (φ x₄))
    rw [hd, hd, hd, hd, h'] at this
    linarith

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
  -- `d(x₁,x₄) + d(x₂,x₃) − d(x₁,x₂) − d(x₄,x₃) = 2 (Ψ(x₁) − Ψ(x₃)) · (Ψ(x₂) − Ψ(x₄))`
  have hd := norm_sub_sq_sqrtEmbedding hT hw v
  have key : ∀ x₁ x₂ x₃ x₄ : X, treeDist T w (φ x₁) (φ x₄) + treeDist T w (φ x₂) (φ x₃) -
      treeDist T w (φ x₁) (φ x₂) - treeDist T w (φ x₄) (φ x₃) =
      2 * ⟪sqrtEmbedding T w v (φ x₁) - sqrtEmbedding T w v (φ x₃),
        sqrtEmbedding T w v (φ x₂) - sqrtEmbedding T w v (φ x₄)⟫ := fun x₁ x₂ x₃ x₄ => by
    rw [← hd, ← hd, ← hd, ← hd]
    exact norm_sub_sq_four_le _ _ _ _
  simp only [angle_le_pi_div_two_iff]
  constructor
  · intro h x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄
    have := h x₁ h₁ x₂ h₂ x₄ h₄ x₃ h₃
    have := key x₁ x₂ x₃ x₄
    linarith
  · intro h x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄
    have := h x₁ h₁ x₂ h₂ x₄ h₄ x₃ h₃
    have := key x₁ x₂ x₄ x₃
    linarith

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
  obtain ⟨hn₁, hn₂⟩ := IsGeneralizedSplit.nonempty h
  have hc := corollary1 hT hw (φ x₁) hn₁ hn₂
  exact ⟨(four_point_le_iff hT.1 hw (φ x₁) X₁ X₁ᶜ).2 (hc.2.1 h) x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄,
    (four_point_eq_iff hT.1 hw (φ x₁) X₁ X₁ᶜ).2 (hc.1.1 h) x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄⟩

end Layer2017
