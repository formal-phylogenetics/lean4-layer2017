module

public import Layer2017.Tree.Path
public import Layer2017.Basic.Analysis.InnerProductSpace.Configuration
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Section 2: Metric trees and point configurations

The square root embedding `Ψ_v` of the nodes of a metric tree `T` (Definition 1), with one
coordinate for each edge, and its first properties.

* `sqrtEmbedding_apply`, `exists_edgeOrdering`, `sqrtEmbeddingFin_eq` (`def:sqrt`): Definition 1, and
  its form in `ℝ^(m-1)` once the `m - 1` edges are ordered.
* `fig1` (`ex:3leaf`, Figure 1): on a three-leaf star, `‖Ψ_v(x₁) − Ψ_v(x₂)‖ = √(w₁ + w₂) = √d(x₁, x₂)`.
* `lemma1`, `lemma1_ne_zero` (`lem:posneglemma`, Lemma 1): the coordinates of `Ψ_v(v₁) − Ψ_v(v₂)`.
* `theorem1`, `theorem1_orientation`, `theorem1_subpath`, `theorem1_norm` (`thm:subpath`,
  Theorem 1): the dot product `(Ψ_v(v₂) − Ψ_v(v₁)) · (Ψ_v(v₄) − Ψ_v(v₃)) = ± ∑_{e ∈ P} w(e)`, and
  `‖Ψ_v(v₂) − Ψ_v(v₁)‖ = √d(v₁, v₂)`.
* `inner_sqrtEmbedding_base` (`sec2:base-independent`): the dot product does not depend on `v`.
* `proposition1`, `proposition1_fin` (`prop:diffv`, Proposition 1): `Ψ_{v₁} = R Ψ_{v₂} + a`, with `R`
  a reflection in some coordinates.
* `exists_isometry_base`, `sqrtEmbeddingFin_reorder`, `signedSqrtEmbedding_eq`,
  `exists_isometry_signed` (`sec2:base-isometry`, `sec2:reorder`, `sec2:signs`): the base node, the order of the edges and the signs of
  the square roots change the image only by an isometry.
* `finrank_vectorSpan_le`, `exists_configuration` (`sec2:config`): `n` nodes span an affine space
  of dimension at most `n − 1`, so they have a configuration in `ℝ^(n-1)` with distances `√d`.
-/

@[expose] public noncomputable section

namespace Layer2017

open Finset Layer2017Challenge Module
open scoped Classical RealInnerProductSpace

variable {V : Type*} [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ}

/-- The reflection of `ℝ^ι` that changes the sign of the coordinates in `S`. -/
def coordReflection {ι : Type*} [Fintype ι] (S : Set ι) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i ∈ S then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem coordReflection_apply {ι : Type*} [Fintype ι] (S : Set ι) (x : EuclideanSpace ℝ ι)
    (i : ι) : coordReflection S x i = if i ∈ S then -x i else x i := by
  by_cases h : i ∈ S <;> simp [coordReflection, LinearIsometryEquiv.piLpCongrRight, h]

omit [Fintype V] in
theorem sqrtEmbedding_apply (T : SimpleGraph V) (w : Sym2 V → ℝ) (v u : V) (e : T.edgeSet) :
    sqrtEmbedding T w v u e = if (e : Sym2 V) ∈ pathEdges T v u then √(w e) else 0 := by
  simp [sqrtEmbedding]

/-- **Definition 1** (`def:sqrt`): a tree with `m` nodes has `m − 1` edges, which can be ordered as
`e_1, …, e_{m-1}`. -/
theorem exists_edgeOrdering [Nonempty V] (hT : T.IsTree) :
    Nonempty (Fin (Fintype.card V - 1) ≃ T.edgeSet) := by
  have h := hT.card_edgeFinset
  rw [SimpleGraph.edgeFinset_card] at h
  exact ⟨(Fintype.equivFinOfCardEq (by omega)).symm⟩

/-- **Definition 1** (`def:sqrt`): with the edges ordered, `Ψ_v : V → ℝ^(m-1)` is the embedding with
one coordinate for each edge, its coordinates renamed by the order. -/
theorem sqrtEmbeddingFin_eq (T : SimpleGraph V) (w : Sym2 V → ℝ)
    (o : Fin (Fintype.card V - 1) ≃ T.edgeSet) (v u : V) :
    sqrtEmbeddingFin T w o v u =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ o.symm (sqrtEmbedding T w v u) := by
  ext i
  simp [sqrtEmbeddingFin, Equiv.piCongrLeft']

/-- The three-leaf star of Figure 1: the node `0` (the paper's `v`) joined to the leaves `1`, `2`,
`3` (the taxa `x₁`, `x₂`, `x₃`). -/
def star3 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j => i = 0 ∧ j ≠ 0

/-- **Figure 1** (`ex:3leaf`): on the three-leaf star with edge lengths `w₁, w₂, w₃ ≥ 0`, the
Euclidean distance between `Ψ_v(x₁)` and `Ψ_v(x₂)` is `√(w₁ + w₂) = √d(x₁, x₂)`. -/
theorem fig1 {w : Sym2 (Fin 4) → ℝ} (h₁ : 0 ≤ w s(0, 1)) (h₂ : 0 ≤ w s(0, 2)) :
    ‖sqrtEmbedding star3 w 0 1 - sqrtEmbedding star3 w 0 2‖ = √(w s(0, 1) + w s(0, 2)) ∧
      w s(0, 1) + w s(0, 2) = treeDist star3 w 1 2 := by
  -- the star is a tree, with the edges `s(0, 1)`, `s(0, 2)`, `s(0, 3)`
  have hadj : ∀ a b : Fin 4,
      star3.Adj a b ↔ s(a, b) ∈ ({s(0, 1), s(0, 2), s(0, 3)} : Finset (Sym2 (Fin 4))) := by
    intro a b
    rw [star3, SimpleGraph.fromRel_adj]
    revert a b
    decide
  have hT : star3.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨fun u v => ?_⟩, ?_⟩
    · have h0 : ∀ x, star3.Reachable 0 x := fun x => by
        by_cases hx : x = 0
        · subst hx
          exact SimpleGraph.Reachable.refl _
        · exact ((hadj 0 x).2 (by revert x; decide)).reachable
      exact (h0 u).symm.trans (h0 v)
    · have hE : star3.edgeSet = ↑({s(0, 1), s(0, 2), s(0, 3)} : Finset (Sym2 (Fin 4))) := by
        ext e
        induction e using Sym2.ind with
        | _ a b => rw [SimpleGraph.mem_edgeSet, hadj, Finset.mem_coe]
      rw [hE, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
        Fintype.card_fin]
      decide
  -- the paths from `v = 0` to `x₁ = 1` and `x₂ = 2`, and between them
  have a01 : star3.Adj 0 1 := (hadj 0 1).2 (by decide)
  have a02 : star3.Adj 0 2 := (hadj 0 2).2 (by decide)
  have ne : s(0, 1) ≠ (s(0, 2) : Sym2 (Fin 4)) := by decide
  have p01 : pathEdges star3 0 1 = {s(0, 1)} := by
    rw [pathEdges_eq_of_isPath hT (.cons a01 .nil) (by simp)]
    ext e
    simp
  have p02 : pathEdges star3 0 2 = {s(0, 2)} := by
    rw [pathEdges_eq_of_isPath hT (.cons a02 .nil) (by simp)]
    ext e
    simp
  have p12 : pathEdges star3 1 2 = {s(0, 1), s(0, 2)} := by
    rw [pathEdges_eq_of_isPath hT (.cons a01.symm (.cons a02 .nil)) (by simp)]
    ext e
    simp [Sym2.eq_swap (a := (1 : Fin 4)) (b := 0)]
  -- the squared coordinates of `Ψ_v(x₁) − Ψ_v(x₂)`: `w₁` on `s(0, 1)`, `w₂` on `s(0, 2)`, and `0`
  -- elsewhere
  have hcoord : ∀ e : star3.edgeSet,
      ‖(sqrtEmbedding star3 w 0 1 - sqrtEmbedding star3 w 0 2) e‖ ^ 2 =
        (if (e : Sym2 (Fin 4)) = s(0, 1) then w e else 0) +
          (if (e : Sym2 (Fin 4)) = s(0, 2) then w e else 0) := by
    intro e
    rw [PiLp.sub_apply, sqrtEmbedding_apply, sqrtEmbedding_apply, p01, p02]
    simp only [mem_singleton]
    by_cases k₁ : (e : Sym2 (Fin 4)) = s(0, 1) <;> by_cases k₂ : (e : Sym2 (Fin 4)) = s(0, 2)
    · exact absurd (k₁.symm.trans k₂) ne
    · simp only [k₂, ↓reduceIte]
      simp only [k₁, ↓reduceIte, sub_zero, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h₁, add_zero]
    · simp only [k₁, ↓reduceIte]
      simp only [k₂, ↓reduceIte, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h₂,
        zero_add]
    · simp only [k₁, k₂, ↓reduceIte, sub_zero, norm_zero]
      norm_num
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.norm_eq]
    simp_rw [hcoord]
    rw [Fintype.sum_eq_add ⟨s(0, 1), a01⟩ ⟨s(0, 2), a02⟩
      (fun h => ne (congrArg Subtype.val h)) fun x hx => ?_]
    · simp only [ne, ne.symm, ↓reduceIte, add_zero, zero_add]
    · have k₁ : (x : Sym2 (Fin 4)) ≠ s(0, 1) := fun h => hx.1 (Subtype.ext h)
      have k₂ : (x : Sym2 (Fin 4)) ≠ s(0, 2) := fun h => hx.2 (Subtype.ext h)
      simp only [k₁, k₂, ↓reduceIte, add_zero]
  · rw [treeDist, p12, sum_pair ne]

omit [Fintype V] in
/-- **Lemma 1** (`lem:posneglemma`): the `e`-coordinate of `Ψ_v(v₁) − Ψ_v(v₂)` is `√w(e)` when
`e ∈ P_{v,v₁}` and `e ∉ P_{v,v₂}`, `−√w(e)` when `e ∈ P_{v,v₂}` and `e ∉ P_{v,v₁}`, and `0`
otherwise. -/
theorem lemma1 (T : SimpleGraph V) (w : Sym2 V → ℝ) (v v₁ v₂ : V) (e : T.edgeSet) :
    (sqrtEmbedding T w v v₁ - sqrtEmbedding T w v v₂) e =
      if (e : Sym2 V) ∈ pathEdges T v v₁ ∧ (e : Sym2 V) ∉ pathEdges T v v₂ then √(w e)
      else if (e : Sym2 V) ∈ pathEdges T v v₂ ∧ (e : Sym2 V) ∉ pathEdges T v v₁ then -√(w e)
      else 0 := by
  -- the `e`-coordinate of `Ψ_v(vᵢ)` is `√w(e)` when `e ∈ P_{v,vᵢ}`, and `0` otherwise
  rw [PiLp.sub_apply, sqrtEmbedding_apply, sqrtEmbedding_apply]
  by_cases h₁ : (e : Sym2 V) ∈ pathEdges T v v₁ <;> by_cases h₂ : (e : Sym2 V) ∈ pathEdges T v v₂ <;>
    simp [h₁, h₂]

omit [Fintype V] in
/-- **Lemma 1** (`lem:posneglemma`), its last claim: the `e`-coordinate of `Ψ_v(v₁) − Ψ_v(v₂)` is
nonzero exactly when `e ∈ P_{v₁,v₂}`. -/
theorem lemma1_ne_zero (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v v₁ v₂ : V)
    (e : T.edgeSet) :
    (sqrtEmbedding T w v v₁ - sqrtEmbedding T w v v₂) e ≠ 0 ↔ (e : Sym2 V) ∈ pathEdges T v₁ v₂ := by
  -- the edges on `P_{v₁,v₂}` are those in exactly one of `P_{v,v₁}` and `P_{v,v₂}`
  have hs : 0 < √(w e) := Real.sqrt_pos.2 (hw e e.2)
  rw [lemma1, mem_pathEdges_iff_xor hT v v₁ v₂ e]
  by_cases h₁ : (e : Sym2 V) ∈ pathEdges T v v₁ <;> by_cases h₂ : (e : Sym2 V) ∈ pathEdges T v v₂ <;>
    simp [h₁, h₂, hs.ne']

omit [Fintype V] in
/-- In the proof of Theorem 1 (`thm:subpath`): on an edge `e` of `P_{v₁,v₂}`, traversed from `d.fst`
to `d.snd`, the `e`-coordinate of `Ψ_v(v₂) − Ψ_v(v₁)` is `√w(e)` if the base node `v` is on the side
of `d.fst`, and `−√w(e)` if it is on the side of `d.snd`. -/
theorem coord_of_mem_pathDarts (hT : T.IsTree) (w : Sym2 V → ℝ) (v : V) {v₁ v₂ : V} {d : T.Dart}
    (hd : d ∈ pathDarts T v₁ v₂) :
    (sqrtEmbedding T w v v₂ - sqrtEmbedding T w v v₁) ⟨d.edge, d.edge_mem⟩ =
      if (T.deleteEdges {d.edge}).Reachable v d.fst then √(w d.edge) else -√(w d.edge) := by
  rw [mem_pathDarts_iff hT] at hd
  have hσ := sep_iff_reachable hT d.adj
  have n₁ : ¬ (T.deleteEdges {d.edge}).Reachable d.fst d.snd :=
    Phylogenetics.SplitsEquivalence.not_reachable_deleteEdges hT.isAcyclic d.adj
  have k₁ : (T.deleteEdges {d.edge}).Reachable d.fst v₁ := hd.1.symm
  have k₂ : ¬ (T.deleteEdges {d.edge}).Reachable d.fst v₂ := fun h => n₁ (h.trans hd.2.symm)
  have hmem : ∀ x, d.edge ∈ pathEdges T v x ↔
      ¬ ((T.deleteEdges {d.edge}).Reachable d.fst v ↔ (T.deleteEdges {d.edge}).Reachable d.fst x) :=
    fun x => by
      rw [mem_pathEdges_iff hT]
      exact ⟨fun h => (hσ v x).1 h.2, fun h => ⟨d.edge_mem, (hσ v x).2 h⟩⟩
  rw [lemma1]
  simp only [hmem]
  by_cases hv : (T.deleteEdges {d.edge}).Reachable d.fst v
  · have hv' : (T.deleteEdges {d.edge}).Reachable v d.fst := hv.symm
    simp [hv, hv', k₁, k₂]
  · have hv' : ¬ (T.deleteEdges {d.edge}).Reachable v d.fst := fun h => hv h.symm
    simp [hv, hv', k₁, k₂]

omit [Fintype V] in
/-- The coordinates of `Ψ_v(v₂) − Ψ_v(v₁)` vanish off `P_{v₁,v₂}` (Lemma 1). -/
theorem coord_eq_zero (hT : T.IsTree) (w : Sym2 V → ℝ) (v v₁ v₂ : V) (e : T.edgeSet)
    (he : (e : Sym2 V) ∉ pathEdges T v₁ v₂) : (sqrtEmbedding T w v v₂ - sqrtEmbedding T w v v₁) e = 0 := by
  rw [lemma1, pathEdges_comm hT v₁ v₂, mem_pathEdges_iff_xor hT v] at *
  by_cases h₁ : (e : Sym2 V) ∈ pathEdges T v v₁ <;> by_cases h₂ : (e : Sym2 V) ∈ pathEdges T v v₂ <;>
    simp_all

/-- A sum over the edges of the tree of a function supported on a set `S` of edges. -/
theorem sum_edgeSet_ite (S : Finset (Sym2 V)) (hS : ∀ e ∈ S, e ∈ T.edgeSet) (f : Sym2 V → ℝ) :
    ∑ e : T.edgeSet, (if (e : Sym2 V) ∈ S then f e else 0) = ∑ e ∈ S, f e := by
  rw [← Finset.sum_subtype T.edgeFinset (fun e => SimpleGraph.mem_edgeFinset)
    (fun e => if e ∈ S then f e else 0), Finset.sum_ite_mem]
  congr 1
  ext e
  simp only [mem_inter, SimpleGraph.mem_edgeFinset]
  exact ⟨fun h => h.2, fun h => ⟨hS e h, h⟩⟩

/-- **Theorem 1** (`thm:subpath`), Eq. (1): `(Ψ_v(v₂) − Ψ_v(v₁)) · (Ψ_v(v₄) − Ψ_v(v₃))` is
`∑_{e ∈ P} w(e)`, where `P = P_{v₁,v₂} ∩ P_{v₃,v₄}`, if the common subpath is oriented in the same
direction in both paths, and `−∑_{e ∈ P} w(e)` if oppositely oriented.

The proof is the paper's: a coordinate nonzero in both vectors comes from an edge `e ∈ P` (Lemma 1)
and has absolute value `√w(e)` in both, with the same sign in both. The paper gives the sign as
"positive if `e` falls before `v'` in `P`, and negative if after", with `v'` the node of `P` closest
to `v`; it is the reverse [sic], since an edge before `v'` lies on `P_{v,v₁}`. The proof determines
the sign by the side of `e` that contains `v` (`coord_of_mem_pathDarts`), which is the same
statement. -/
theorem theorem1 (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v v₁ v₂ v₃ v₄ : V) :
    ((∀ d ∈ pathDarts T v₁ v₂, d.edge ∈ pathEdges T v₃ v₄ → d ∈ pathDarts T v₃ v₄) →
      ⟪sqrtEmbedding T w v v₂ - sqrtEmbedding T w v v₁,
        sqrtEmbedding T w v v₄ - sqrtEmbedding T w v v₃⟫ =
        ∑ e ∈ pathEdges T v₁ v₂ ∩ pathEdges T v₃ v₄, w e) ∧
    ((∀ d ∈ pathDarts T v₁ v₂, d.edge ∈ pathEdges T v₃ v₄ → d.symm ∈ pathDarts T v₃ v₄) →
      ⟪sqrtEmbedding T w v v₂ - sqrtEmbedding T w v v₁,
        sqrtEmbedding T w v v₄ - sqrtEmbedding T w v v₃⟫ =
        -∑ e ∈ pathEdges T v₁ v₂ ∩ pathEdges T v₃ v₄, w e) := by
  -- the product is the sum over the edges of the products of the coordinates
  have hinner : ⟪sqrtEmbedding T w v v₂ - sqrtEmbedding T w v v₁,
      sqrtEmbedding T w v v₄ - sqrtEmbedding T w v v₃⟫ =
      ∑ e : T.edgeSet, (sqrtEmbedding T w v v₂ - sqrtEmbedding T w v v₁) e *
        (sqrtEmbedding T w v v₄ - sqrtEmbedding T w v v₃) e := by
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun e _ => ?_
    simp [mul_comm]
  -- by Lemma 1, a coordinate nonzero in both vectors arises from an edge `e ∈ P`, with absolute
  -- value `√w(e)` in both; its sign is that of the side of `e` containing the base node, the same in
  -- both vectors when `P` is oriented in the same direction in both paths, opposite otherwise
  have key : ∀ s : ℝ, (∀ d ∈ pathDarts T v₁ v₂, d.edge ∈ pathEdges T v₃ v₄ →
        (sqrtEmbedding T w v v₄ - sqrtEmbedding T w v v₃) ⟨d.edge, d.edge_mem⟩ =
          s * (sqrtEmbedding T w v v₂ - sqrtEmbedding T w v v₁) ⟨d.edge, d.edge_mem⟩) →
      ⟪sqrtEmbedding T w v v₂ - sqrtEmbedding T w v v₁,
        sqrtEmbedding T w v v₄ - sqrtEmbedding T w v v₃⟫ =
        s * ∑ e ∈ pathEdges T v₁ v₂ ∩ pathEdges T v₃ v₄, w e := by
    intro s hsame
    rw [hinner, mul_sum, ← sum_edgeSet_ite _ (fun e he =>
      pathEdges_subset_edgeSet v₁ v₂ e (mem_inter.1 he).1)]
    refine sum_congr rfl fun ⟨e, he⟩ _ => ?_
    by_cases h₁₂ : e ∈ pathEdges T v₁ v₂
    · by_cases h₃₄ : e ∈ pathEdges T v₃ v₄
      · obtain ⟨d, ⟨rfl, hd⟩, -⟩ := existsUnique_mem_pathDarts hT h₁₂
        simp only [mem_inter, h₁₂, h₃₄, and_self, ↓reduceIte]
        rw [hsame d hd h₃₄, coord_of_mem_pathDarts hT w v hd]
        have hw0 := Real.mul_self_sqrt (hw _ d.edge_mem).le
        split_ifs <;> linear_combination s * hw0
      · simp only [mem_inter, h₃₄, and_false, ↓reduceIte]
        rw [coord_eq_zero hT w v v₃ v₄ ⟨e, he⟩ h₃₄, mul_zero]
    · simp only [mem_inter, h₁₂, false_and, ↓reduceIte]
      rw [coord_eq_zero hT w v v₁ v₂ ⟨e, he⟩ h₁₂, zero_mul]
  have n₁ : ∀ d : T.Dart, ¬ (T.deleteEdges {d.edge}).Reachable d.fst d.snd := fun d =>
    Phylogenetics.SplitsEquivalence.not_reachable_deleteEdges hT.isAcyclic d.adj
  refine ⟨fun hsame => ?_, fun hopp => ?_⟩
  · refine (key 1 fun d hd h₃₄ => ?_).trans (one_mul _)
    rw [coord_of_mem_pathDarts hT w v (hsame d hd h₃₄), coord_of_mem_pathDarts hT w v hd, one_mul]
  · refine (key (-1) fun d hd h₃₄ => ?_).trans (neg_one_mul _)
    have hs := coord_of_mem_pathDarts hT w v (hopp d hd h₃₄)
    simp only [SimpleGraph.Dart.edge_symm, SimpleGraph.Dart.fst_symm] at hs
    rw [hs, coord_of_mem_pathDarts hT w v hd]
    rcases Phylogenetics.SplitsEquivalence.reachable_deleteEdges_or hT.connected d.fst d.snd v
      with hv | hv
    · have h₁ : (T.deleteEdges {d.edge}).Reachable v d.fst := hv.symm
      have h₂ : ¬ (T.deleteEdges {d.edge}).Reachable v d.snd := fun h => n₁ d (hv.trans h)
      simp [h₁, h₂]
    · have h₁ : (T.deleteEdges {d.edge}).Reachable v d.snd := hv.symm
      have h₂ : ¬ (T.deleteEdges {d.edge}).Reachable v d.fst :=
        fun h => n₁ d (h.symm.trans hv.symm)
      simp [h₁, h₂]

omit [Fintype V] in
/-- **Theorem 1** (`thm:subpath`): the common subpath is oriented in the same direction in both
paths, or oppositely, so that one of the two signs applies. -/
theorem theorem1_orientation (hT : T.IsTree) (v₁ v₂ v₃ v₄ : V) :
    (∀ d ∈ pathDarts T v₁ v₂, d.edge ∈ pathEdges T v₃ v₄ → d ∈ pathDarts T v₃ v₄) ∨
      (∀ d ∈ pathDarts T v₁ v₂, d.edge ∈ pathEdges T v₃ v₄ → d.symm ∈ pathDarts T v₃ v₄) :=
  common_orientation hT v₁ v₂ v₃ v₄

/-- **Theorem 1** (`thm:subpath`): `P = P_{v₁,v₂} ∩ P_{v₃,v₄}` is a subpath. -/
theorem theorem1_subpath (hT : T.IsTree) (v₁ v₂ v₃ v₄ : V) :
    ∃ a b, pathEdges T v₁ v₂ ∩ pathEdges T v₃ v₄ = pathEdges T a b :=
  exists_pathEdges_inter hT v₁ v₂ v₃ v₄

/-- **Theorem 1** (`thm:subpath`), its last claim: `‖Ψ_v(v₂) − Ψ_v(v₁)‖ = √d(v₁, v₂)`. -/
theorem theorem1_norm (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v v₁ v₂ : V) :
    ‖sqrtEmbedding T w v v₂ - sqrtEmbedding T w v v₁‖ = √(treeDist T w v₁ v₂) := by
  -- Eq. (1) with `v₃ = v₁` and `v₄ = v₂`, where the paper writes `v₁ = v₂` and `v₃ = v₄` [sic]
  rw [norm_eq_sqrt_real_inner, (theorem1 hT hw v v₁ v₂ v₁ v₂).1 fun d hd _ => hd, inter_self,
    treeDist]

theorem dist_sqrtEmbedding (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v v₁ v₂ : V) :
    dist (sqrtEmbedding T w v v₁) (sqrtEmbedding T w v v₂) = √(treeDist T w v₁ v₂) := by
  rw [dist_eq_norm, ← norm_neg, neg_sub, theorem1_norm hT hw]

/-- After Theorem 1 (`sec2:base-independent`): the right side of Eq. (1) is independent of the base
node, and so is the dot product. -/
theorem inner_sqrtEmbedding_base (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    (v v' v₁ v₂ v₃ v₄ : V) :
    ⟪sqrtEmbedding T w v v₂ - sqrtEmbedding T w v v₁,
        sqrtEmbedding T w v v₄ - sqrtEmbedding T w v v₃⟫ =
      ⟪sqrtEmbedding T w v' v₂ - sqrtEmbedding T w v' v₁,
        sqrtEmbedding T w v' v₄ - sqrtEmbedding T w v' v₃⟫ := by
  rcases theorem1_orientation hT v₁ v₂ v₃ v₄ with h | h
  · rw [(theorem1 hT hw v v₁ v₂ v₃ v₄).1 h, (theorem1 hT hw v' v₁ v₂ v₃ v₄).1 h]
  · rw [(theorem1 hT hw v v₁ v₂ v₃ v₄).2 h, (theorem1 hT hw v' v₁ v₂ v₃ v₄).2 h]

/-- **Proposition 1** (`prop:diffv`), as its proof gives it: `Ψ_{v₁}(v) = R Ψ_{v₂}(v) + a` for all
nodes `v`, where `R` is the reflection that changes the sign of the `e`-coordinates with
`e ∈ P_{v₁,v₂}`, and `a = −R Ψ_{v₂}(v₁)`. -/
theorem proposition1_spec (hT : T.IsTree) (w : Sym2 V → ℝ) (v₁ v₂ v : V) :
    sqrtEmbedding T w v₁ v =
      coordReflection {e : T.edgeSet | (e : Sym2 V) ∈ pathEdges T v₁ v₂} (sqrtEmbedding T w v₂ v) -
        coordReflection {e : T.edgeSet | (e : Sym2 V) ∈ pathEdges T v₁ v₂}
          (sqrtEmbedding T w v₂ v₁) := by
  -- from Lemma 1, `Ψ_{v₁}(v) − Ψ_{v₁}(v₁) = R(Ψ_{v₂}(v) − Ψ_{v₂}(v₁))`, where `R` changes the sign
  -- of the `e`-coordinates with `e ∈ P_{v₁,v₂}`
  have hsub : sqrtEmbedding T w v₁ v - sqrtEmbedding T w v₁ v₁ =
      coordReflection {e : T.edgeSet | (e : Sym2 V) ∈ pathEdges T v₁ v₂}
        (sqrtEmbedding T w v₂ v - sqrtEmbedding T w v₂ v₁) := by
    ext e
    rw [lemma1, coordReflection_apply, lemma1]
    have hx := mem_pathEdges_iff_xor hT v₂ v₁ v e
    rw [pathEdges_comm hT v₂ v₁] at hx
    simp only [Set.mem_ofPred_eq, pathEdges_self, Finset.notMem_empty, pathEdges_comm hT v₂ v₁]
    by_cases h₁ : (e : Sym2 V) ∈ pathEdges T v₁ v₂ <;>
      by_cases h₂ : (e : Sym2 V) ∈ pathEdges T v₂ v <;> simp_all
  -- and `Ψ_{v₁}(v₁) = 0`
  have h₀ : sqrtEmbedding T w v₁ v₁ = 0 := by
    ext e
    simp [sqrtEmbedding_apply]
  rw [← map_sub, ← hsub, h₀, sub_zero]

/-- **Proposition 1** (`prop:diffv`): the maps `Ψ_{v₁}` and `Ψ_{v₂}` differ by coordinate
reflections and a translation. -/
theorem proposition1 (hT : T.IsTree) (w : Sym2 V → ℝ) (v₁ v₂ : V) :
    ∃ (S : Set T.edgeSet) (a : EuclideanSpace ℝ T.edgeSet),
      ∀ v, sqrtEmbedding T w v₁ v = coordReflection S (sqrtEmbedding T w v₂ v) + a :=
  ⟨_, _, fun v => (proposition1_spec hT w v₁ v₂ v).trans (sub_eq_add_neg _ _)⟩

/-- **Proposition 1** (`prop:diffv`), with the edges ordered: there is a reflection `R` in some
coordinates of `ℝ^(m-1)` and a vector `a` such that `Ψ_{v₁}(v) = R Ψ_{v₂}(v) + a` for all `v`. -/
theorem proposition1_fin (hT : T.IsTree) (w : Sym2 V → ℝ)
    (o : Fin (Fintype.card V - 1) ≃ T.edgeSet) (v₁ v₂ : V) :
    ∃ (S : Set (Fin (Fintype.card V - 1))) (a : EuclideanSpace ℝ (Fin (Fintype.card V - 1))),
      ∀ v, sqrtEmbeddingFin T w o v₁ v = coordReflection S (sqrtEmbeddingFin T w o v₂ v) + a := by
  obtain ⟨S, a, h⟩ := proposition1 hT w v₁ v₂
  refine ⟨{i | o i ∈ S}, WithLp.toLp 2 fun i => a (o i), fun v => ?_⟩
  ext i
  simp only [sqrtEmbeddingFin, PiLp.add_apply, coordReflection_apply, Set.mem_ofPred_eq]
  rw [h v, PiLp.add_apply, coordReflection_apply]

/-- After Proposition 1 (`sec2:base-isometry`): the choice of the base node only changes the image of the
square root embedding by a Euclidean isometry. -/
theorem exists_isometry_base (hT : T.IsTree) (w : Sym2 V → ℝ) (v₁ v₂ : V) :
    ∃ f : EuclideanSpace ℝ T.edgeSet ≃ᵃⁱ[ℝ] EuclideanSpace ℝ T.edgeSet,
      ∀ v, sqrtEmbedding T w v₁ v = f (sqrtEmbedding T w v₂ v) := by
  obtain ⟨S, a, h⟩ := proposition1 hT w v₁ v₂
  refine ⟨(coordReflection S).toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ _ a),
    fun v => ?_⟩
  rw [h v]
  simp [add_comm]

/-- After Proposition 1 (`sec2:reorder`): reordering the edges permutes the coordinates of
`ℝ^(m-1)`. -/
theorem sqrtEmbeddingFin_reorder (T : SimpleGraph V) (w : Sym2 V → ℝ)
    (o o' : Fin (Fintype.card V - 1) ≃ T.edgeSet) :
    ∃ σ : Equiv.Perm (Fin (Fintype.card V - 1)), ∀ v u i,
      sqrtEmbeddingFin T w o' v u i = sqrtEmbeddingFin T w o v u (σ i) :=
  ⟨o'.trans o.symm, fun v u i => by simp [sqrtEmbeddingFin]⟩

/-- The square root embedding with the signs `ε e = ±1` of the square roots: the `e`-coordinate of
`u` is `ε e √w(e)` if `e ∈ P_{v,u}`, and `0` otherwise. -/
def signedSqrtEmbedding (T : SimpleGraph V) (w : Sym2 V → ℝ) (ε : T.edgeSet → ℝ) (v u : V) :
    EuclideanSpace ℝ T.edgeSet :=
  WithLp.toLp 2 fun e => if (e : Sym2 V) ∈ pathEdges T v u then ε e * √(w e) else 0

/-- After Proposition 1 (`sec2:signs`): using negative square roots in some coordinates reflects
the image in the coordinate hyperplanes of those coordinates. -/
theorem signedSqrtEmbedding_eq (T : SimpleGraph V) (w : Sym2 V → ℝ) {ε : T.edgeSet → ℝ}
    (hε : ∀ e, ε e = 1 ∨ ε e = -1) (v u : V) :
    signedSqrtEmbedding T w ε v u = coordReflection {e | ε e = -1} (sqrtEmbedding T w v u) := by
  ext e
  rw [coordReflection_apply, sqrtEmbedding_apply]
  simp only [signedSqrtEmbedding, Set.mem_ofPred_eq]
  by_cases hp : (e : Sym2 V) ∈ pathEdges T v u <;> rcases hε e with h | h <;>
    simp [hp, h, show (1 : ℝ) ≠ -1 by norm_num]

/-- After Proposition 1 (`sec2:signs`): allowing for the choices of the base node and of the signs,
the image is determined up to an isometry of Euclidean space. -/
theorem exists_isometry_signed (hT : T.IsTree) (w : Sym2 V → ℝ) {ε ε' : T.edgeSet → ℝ}
    (hε : ∀ e, ε e = 1 ∨ ε e = -1) (hε' : ∀ e, ε' e = 1 ∨ ε' e = -1) (v v' : V) :
    ∃ f : EuclideanSpace ℝ T.edgeSet ≃ᵃⁱ[ℝ] EuclideanSpace ℝ T.edgeSet,
      ∀ u, signedSqrtEmbedding T w ε' v' u = f (signedSqrtEmbedding T w ε v u) := by
  obtain ⟨f, hf⟩ := exists_isometry_base hT w v' v
  -- the reflections in coordinates are their own inverses
  have hR : ∀ (S : Set T.edgeSet) x, coordReflection S (coordReflection S x) = x := fun S x => by
    ext e
    simp only [coordReflection_apply]
    split_ifs <;> simp
  refine ⟨(coordReflection {e | ε e = -1}).toAffineIsometryEquiv.trans
    (f.trans (coordReflection {e | ε' e = -1}).toAffineIsometryEquiv), fun u => ?_⟩
  simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv, signedSqrtEmbedding_eq T w hε,
    signedSqrtEmbedding_eq T w hε', hR, hf u]

/-- End of Section 2 (`sec2:config`): the images of `n` nodes span an affine space of dimension at
most `n − 1`. -/
theorem finrank_vectorSpan_le (T : SimpleGraph V) (w : Sym2 V → ℝ) (v : V) (L : Finset V) :
    finrank ℝ (vectorSpan ℝ (sqrtEmbedding T w v '' (L : Set V))) ≤ L.card - 1 := by
  rcases L.eq_empty_or_nonempty with rfl | hL
  · simp
  · rw [← Finset.coe_image]
    exact finrank_vectorSpan_image_finset_le (k := ℝ) (sqrtEmbedding T w v) L
      (by have := hL.card_pos; omega)

/-- End of Section 2 (`sec2:config`): there is a point configuration in `ℝ^(n-1)` with pairwise
distances the square roots of the tree distances between `n` given nodes (the taxa). -/
theorem exists_configuration (hT : T.IsTree) (hw : ∀ e ∈ T.edgeSet, 0 < w e) (L : Finset V) :
    ∃ y : L → EuclideanSpace ℝ (Fin (L.card - 1)),
      ∀ a b, dist (y a) (y b) = √(treeDist T w a b) := by
  rcases L.eq_empty_or_nonempty with rfl | ⟨v, -⟩
  · exact ⟨fun a => absurd a.2 (Finset.notMem_empty _), fun a => absurd a.2 (Finset.notMem_empty _)⟩
  · obtain ⟨y, hy⟩ := exists_euclideanSpace_fin_dist_eq fun a : L => sqrtEmbedding T w v a
    generalize hn : Fintype.card L = n at y hy
    rw [Fintype.card_coe] at hn
    subst hn
    exact ⟨y, fun a b => (hy a b).trans (dist_sqrtEmbedding hT hw v a b)⟩

end Layer2017
