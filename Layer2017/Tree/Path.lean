module

public import Layer2017.Defs
public import Phylogenetics.Tree.SplitsEquivalence

/-!
# Paths in a tree

The facts about the paths of a tree that the paper uses without comment. In a tree `T`, deleting an
edge `e` leaves two components, the two *sides* of `e`.

* `pathEdges_eq_of_isPath`, `pathDarts_eq_of_isPath`: `P_{v,u}` is the unique path from `v` to `u`.
* `mem_pathEdges_iff`: an edge lies on `P_{v,u}` exactly when it separates `v` from `u`.
* `mem_pathDarts_iff`: it is traversed from `a` to `b` exactly when `v` is on the side of `a` and
  `u` on the side of `b`.
* `sep_iff_sep_iff`: an edge separates `a` from `c` exactly when it separates exactly one of them
  from `b`.
* `mem_pathEdges_iff_xor` (used in the proof of Lemma 1): the edges of `P_{v₁,v₂}` are those that
  lie in exactly one of `P_{v,v₁}` and `P_{v,v₂}`.
* `exists_median`: three nodes have a median, a node on the three paths between them.
* `exists_pathEdges_inter`: the edges common to two paths are those of a path (Theorem 1's
  "subpath common to" them).
* `common_orientation`: the common edges are all traversed in the same direction by the two paths,
  or all in opposite directions.
-/

@[expose] public noncomputable section

namespace Layer2017

open Finset Layer2017Challenge
open scoped Classical

variable {V : Type*} {T : SimpleGraph V}

/-- The edge `e` separates the nodes `a` and `b`: they are in different components of `T` without
`e`. -/
def Sep (T : SimpleGraph V) (e : Sym2 V) (a b : V) : Prop := ¬ (T.deleteEdges {e}).Reachable a b

/-- In a tree, two paths with the same ends are equal. -/
theorem walk_eq_of_isPath (hT : T.IsTree) {v u : V} {p q : T.Walk v u} (hp : p.IsPath)
    (hq : q.IsPath) : p = q :=
  congrArg Subtype.val (@Subsingleton.elim _ (hT.isAcyclic.subsingleton_path v u) ⟨p, hp⟩ ⟨q, hq⟩)

theorem bypass_some_eq (hT : T.IsTree) {v u : V} (h : T.Reachable v u) (p : T.Walk v u)
    (hp : p.IsPath) : h.some.bypass = p :=
  walk_eq_of_isPath hT h.some.bypass_isPath hp

/-- In a tree, `pathEdges` gives the edges of the unique path. -/
theorem pathEdges_eq_of_isPath (hT : T.IsTree) {v u : V} (p : T.Walk v u) (hp : p.IsPath) :
    pathEdges T v u = p.edges.toFinset := by
  have h : T.Reachable v u := ⟨p⟩
  rw [pathEdges]
  simp only [h, ↓reduceDIte]
  rw [bypass_some_eq hT _ p hp]

/-- In a tree, `pathDarts` gives the darts of the unique path. -/
theorem pathDarts_eq_of_isPath (hT : T.IsTree) {v u : V} (p : T.Walk v u) (hp : p.IsPath) :
    pathDarts T v u = p.darts.toFinset := by
  have h : T.Reachable v u := ⟨p⟩
  rw [pathDarts]
  simp only [h, ↓reduceDIte]
  rw [bypass_some_eq hT _ p hp]

/-- A tree has a path between any two nodes. -/
theorem exists_isPath (hT : T.IsTree) (v u : V) : ∃ p : T.Walk v u, p.IsPath :=
  ⟨_, (hT.connected.preconnected v u).some.bypass_isPath⟩

theorem pathEdges_subset_edgeSet (v u : V) : ∀ e ∈ pathEdges T v u, e ∈ T.edgeSet := by
  intro e he
  rw [pathEdges] at he
  split_ifs at he with h
  · exact h.some.bypass.edges_subset_edgeSet (List.mem_toFinset.1 he)
  · simp at he

/-- An edge lies on the path from `v` to `u` exactly when it separates them. -/
theorem mem_pathEdges_iff (hT : T.IsTree) {e : Sym2 V} {v u : V} :
    e ∈ pathEdges T v u ↔ e ∈ T.edgeSet ∧ Sep T e v u := by
  obtain ⟨p, hp⟩ := exists_isPath hT v u
  rw [pathEdges_eq_of_isPath hT p hp, List.mem_toFinset]
  constructor
  · intro he
    refine ⟨p.edges_subset_edgeSet he, fun ⟨q⟩ => ?_⟩
    have hq := (q.mapLe (T.deleteEdges_le {e})).bypass_isPath
    have hpq := walk_eq_of_isPath hT hp hq
    have he' : e ∈ (q.mapLe (T.deleteEdges_le {e})).bypass.edges := by
      rw [← hpq]; exact he
    have he'' := SimpleGraph.Walk.edges_bypass_subset_edges _ he'
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at he''
    have := q.edges_subset_edgeSet he''
    rw [SimpleGraph.edgeSet_deleteEdges] at this
    exact this.2 rfl
  · rintro ⟨-, hsep⟩
    by_contra h
    exact hsep ⟨p.toDeleteEdge e h⟩

/-- The path from `v` to `u` traverses the edge of the dart `d` from `d.fst` to `d.snd` exactly
when `v` is on the side of `d.fst` and `u` on the side of `d.snd`. -/
theorem edge_mem_pathEdges_of_mem_pathDarts {d : T.Dart} {v u : V} (h : d ∈ pathDarts T v u) :
    d.edge ∈ pathEdges T v u := by
  rw [pathDarts] at h
  rw [pathEdges]
  split_ifs at h ⊢ with hr
  · rw [List.mem_toFinset] at h ⊢
    exact List.mem_map_of_mem h
  · simp at h

theorem mem_pathDarts_of_reachable (hT : T.IsTree) (d : T.Dart) {v u : V}
    (hv : (T.deleteEdges {d.edge}).Reachable v d.fst)
    (hu : (T.deleteEdges {d.edge}).Reachable d.snd u) : d ∈ pathDarts T v u := by
  have hle : T.deleteEdges {d.edge} ≤ T := T.deleteEdges_le _
  have hsep : ¬ (T.deleteEdges {d.edge}).Reachable d.fst d.snd :=
    Phylogenetics.SplitsEquivalence.not_reachable_deleteEdges hT.isAcyclic d.adj
  let q₁ := hv.some.bypass
  let q₂ := hu.some.bypass
  let W : T.Walk v u := (q₁.mapLe hle).append (SimpleGraph.Walk.cons d.adj (q₂.mapLe hle))
  have hW : W.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_mapLe_eq_support,
      SimpleGraph.Walk.support_mapLe_eq_support]
    refine List.nodup_append.2 ⟨(SimpleGraph.Walk.isPath_def _).1 hv.some.bypass_isPath,
      (SimpleGraph.Walk.isPath_def _).1 hu.some.bypass_isPath, ?_⟩
    intro x hx y hy hxy
    subst hxy
    have h₁ : (T.deleteEdges {d.edge}).Reachable x d.fst :=
      (q₁.takeUntil x hx).reachable.symm.trans hv
    have h₂ : (T.deleteEdges {d.edge}).Reachable d.snd x := (q₂.takeUntil x hy).reachable
    exact hsep (h₁.symm.trans h₂.symm)
  rw [pathDarts_eq_of_isPath hT W hW, List.mem_toFinset, SimpleGraph.Walk.darts_append]
  exact List.mem_append_right _ (by simp [SimpleGraph.Walk.darts_cons])

theorem mem_pathDarts_iff (hT : T.IsTree) (d : T.Dart) {v u : V} :
    d ∈ pathDarts T v u ↔
      (T.deleteEdges {d.edge}).Reachable v d.fst ∧ (T.deleteEdges {d.edge}).Reachable d.snd u := by
  refine ⟨fun hd => ?_, fun h => mem_pathDarts_of_reachable hT d h.1 h.2⟩
  have hsep := ((mem_pathEdges_iff hT).1 (edge_mem_pathEdges_of_mem_pathDarts hd)).2
  rcases SimpleGraph.Connected.reachable_or_reachable_deleteEdges hT.connected d.fst d.snd v
    with hv | hv
  · refine ⟨hv.symm, ?_⟩
    rcases SimpleGraph.Connected.reachable_or_reachable_deleteEdges hT.connected d.fst d.snd u
      with hu | hu
    · exact absurd (hv.symm.trans hu) hsep
    · exact hu
  · exfalso
    have hu : (T.deleteEdges {d.edge}).Reachable d.fst u := by
      rcases SimpleGraph.Connected.reachable_or_reachable_deleteEdges hT.connected d.fst d.snd u
        with hu | hu
      · exact hu
      · exact absurd (hv.symm.trans hu) hsep
    have hs : d.symm ∈ pathDarts T v u :=
      mem_pathDarts_of_reachable hT d.symm (by simpa using hv.symm) (by simpa using hu)
    obtain ⟨p, hp⟩ := exists_isPath hT v u
    rw [pathDarts_eq_of_isPath hT p hp, List.mem_toFinset] at hd hs
    have hnodup : (p.darts.map SimpleGraph.Dart.edge).Nodup := by
      rw [← SimpleGraph.Walk.edges_eq_map_darts]
      exact hp.isTrail.edges_nodup
    exact d.symm_ne (List.inj_on_of_nodup_map hnodup hs hd (by simp))

/-- Each edge of the path is traversed in one direction: by exactly one of its two darts. -/
theorem existsUnique_mem_pathDarts (hT : T.IsTree) {e : Sym2 V} {v u : V}
    (he : e ∈ pathEdges T v u) : ∃! d : T.Dart, d.edge = e ∧ d ∈ pathDarts T v u := by
  obtain ⟨p, hp⟩ := exists_isPath hT v u
  rw [pathEdges_eq_of_isPath hT p hp, List.mem_toFinset, SimpleGraph.Walk.edges_eq_map_darts] at he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
  refine ⟨d, ⟨rfl, by rw [pathDarts_eq_of_isPath hT p hp]; exact List.mem_toFinset.2 hd⟩, ?_⟩
  rintro d' ⟨hd'e, hd'⟩
  rw [pathDarts_eq_of_isPath hT p hp, List.mem_toFinset] at hd'
  have hnodup : (p.darts.map SimpleGraph.Dart.edge).Nodup := by
    rw [← SimpleGraph.Walk.edges_eq_map_darts]
    exact hp.isTrail.edges_nodup
  exact List.inj_on_of_nodup_map hnodup hd' hd hd'e

/-- The two sides of the edge `s(p, q)` of a tree: it separates two nodes exactly when one of them is
reached from `p` without it and the other is not. -/
theorem sep_iff_reachable (hT : T.IsTree) {p q : V} (hpq : T.Adj p q) (x y : V) :
    Sep T s(p, q) x y ↔ ¬ ((T.deleteEdges {s(p, q)}).Reachable p x ↔
      (T.deleteEdges {s(p, q)}).Reachable p y) := by
  let R := (T.deleteEdges {s(p, q)}).Reachable
  have hpq' : ¬ R p q :=
    Phylogenetics.SplitsEquivalence.not_reachable_deleteEdges hT.isAcyclic hpq
  have key : ∀ x, (R p x ∧ ¬ R q x) ∨ (R q x ∧ ¬ R p x) := fun x => by
    rcases SimpleGraph.Connected.reachable_or_reachable_deleteEdges hT.connected p q x with h | h
    · exact Or.inl ⟨h, fun h' => hpq' (h.trans h'.symm)⟩
    · exact Or.inr ⟨h, fun h' => hpq' (h'.trans h.symm)⟩
  simp only [Sep]
  rcases key x with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩ <;> rcases key y with ⟨hy₁, hy₂⟩ | ⟨hy₁, hy₂⟩
  · exact iff_of_false (fun h => h (hx₁.symm.trans hy₁)) (by tauto)
  · exact iff_of_true (fun h => hy₂ (hx₁.trans h)) (by tauto)
  · exact iff_of_true (fun h => hx₂ (hy₁.trans h.symm)) (by tauto)
  · exact iff_of_false (fun h => h (hx₁.symm.trans hy₁)) (by tauto)

/-- The two sides of an edge `e` of a tree: a predicate `σ` on the nodes, true on one side and false
on the other, so that `e` separates two nodes exactly when `σ` differs on them. -/
theorem exists_side (hT : T.IsTree) {e : Sym2 V} (he : e ∈ T.edgeSet) :
    ∃ σ : V → Prop, ∀ x y, Sep T e x y ↔ ¬ (σ x ↔ σ y) := by
  induction e using Sym2.ind with
  | _ p q => exact ⟨_, sep_iff_reachable hT he⟩

/-- The sides of two edges of a tree are compatible: no four nodes lie on the four combinations of a
side of one and a side of the other. -/
theorem not_four_sides (hT : T.IsTree) {e e' : Sym2 V} (he : e ∈ T.edgeSet) (he' : e' ∈ T.edgeSet)
    {σ σ' : V → Prop} (hσ : ∀ x y, Sep T e x y ↔ ¬ (σ x ↔ σ y))
    (hσ' : ∀ x y, Sep T e' x y ↔ ¬ (σ' x ↔ σ' y)) {x₁ x₂ x₃ x₄ : V} (h₁ : σ x₁ ∧ σ' x₁)
    (h₂ : σ x₂ ∧ ¬ σ' x₂) (h₃ : ¬ σ x₃ ∧ σ' x₃) (h₄ : ¬ σ x₄ ∧ ¬ σ' x₄) : False := by
  induction e using Sym2.ind with
  | _ a b =>
  induction e' using Sym2.ind with
  | _ c d =>
  obtain ⟨u, v, t, t', hee, -, hff, -, hfar⟩ :=
    Phylogenetics.SplitsEquivalence.exists_far_sides hT (show T.Adj a b from he)
      (show T.Adj c d from he')
  have hF : ∀ y, (T.deleteEdges {s(a, b)}).Reachable u y ↔ (σ u ↔ σ y) := fun y => by
    have := hσ u y
    simp only [Sep] at this
    tauto
  have hF' : ∀ y, (T.deleteEdges {s(c, d)}).Reachable t y ↔ (σ' t ↔ σ' y) := fun y => by
    have := hσ' t y
    simp only [Sep] at this
    tauto
  have k₁ := hfar x₁
  have k₂ := hfar x₂
  have k₃ := hfar x₃
  have k₄ := hfar x₄
  rw [hF, hF'] at k₁ k₂ k₃ k₄
  tauto

/-- Deleting an edge of a tree leaves two components: an edge separates `a` from `c` exactly when
it separates exactly one of them from `b`. -/
theorem sep_iff_sep_iff (hT : T.IsTree) {e : Sym2 V} (he : e ∈ T.edgeSet) (a b c : V) :
    Sep T e a c ↔ (Sep T e a b ↔ ¬ Sep T e b c) := by
  obtain ⟨σ, hσ⟩ := exists_side hT he
  rw [hσ, hσ, hσ]
  tauto

theorem pathEdges_comm (hT : T.IsTree) (v u : V) : pathEdges T v u = pathEdges T u v := by
  ext e
  rw [mem_pathEdges_iff hT, mem_pathEdges_iff hT, Sep, Sep]
  exact and_congr_right fun _ => not_congr ⟨fun h => h.symm, fun h => h.symm⟩

@[simp] theorem pathEdges_self (v : V) : pathEdges T v v = ∅ := by
  have h : T.Reachable v v := SimpleGraph.Reachable.refl v
  rw [pathEdges]
  simp only [h, ↓reduceDIte]
  rw [SimpleGraph.Walk.eq_nil_iff_nil.2
    (SimpleGraph.Walk.isPath_iff_nil.1 (SimpleGraph.Walk.bypass_isPath _))]
  simp

/-- The edges of `P_{v₁,v₂}` are those that lie in exactly one of `P_{v,v₁}` and `P_{v,v₂}`. -/
theorem mem_pathEdges_iff_xor (hT : T.IsTree) (v v₁ v₂ : V) (e : Sym2 V) :
    e ∈ pathEdges T v₁ v₂ ↔ (e ∈ pathEdges T v v₁ ↔ e ∉ pathEdges T v v₂) := by
  by_cases he : e ∈ T.edgeSet
  · obtain ⟨σ, hσ⟩ := exists_side hT he
    simp only [mem_pathEdges_iff hT, he, true_and, hσ]
    tauto
  · simp [mem_pathEdges_iff hT, he]

/-- Three nodes of a tree have a median: a node on each of the three paths between them, which an
edge separates from one of the three exactly when it separates that one from both others. -/
theorem exists_median [Finite V] (hT : T.IsTree) (a b c : V) :
    ∃ m, ∀ e ∈ T.edgeSet, (Sep T e m a ↔ Sep T e a b ∧ Sep T e a c) ∧
      (Sep T e m b ↔ Sep T e b a ∧ Sep T e b c) ∧ (Sep T e m c ↔ Sep T e c a ∧ Sep T e c b) := by
  open Phylogenetics.SplitsEquivalence in
  have hX : Phylogenetics.SplitsEquivalence.IsXTree T (id : V → V) := ⟨hT, fun v _ => ⟨v, rfl⟩⟩
  let two : Set V → Prop := fun A => (a ∈ A ∧ b ∈ A) ∨ (a ∈ A ∧ c ∈ A) ∨ (b ∈ A ∧ c ∈ A)
  let O : Set (Set V) := {A | A ∈ Phylogenetics.SplitsEquivalence.splitSides T id ∧ two A}
  have hinter : ∀ A ∈ O, ∀ B ∈ O, (A ∩ B).Nonempty := by
    rintro A ⟨-, hA⟩ B ⟨-, hB⟩
    rcases hA with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hB with ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩ <;>
      first
      | exact ⟨a, by assumption, by assumption⟩
      | exact ⟨b, by assumption, by assumption⟩
      | exact ⟨c, by assumption, by assumption⟩
  have htotal : ∀ A ∈ Phylogenetics.SplitsEquivalence.splitSides T id, A ∈ O ∨ Aᶜ ∈ O := by
    rintro A ⟨e, he, x, rfl⟩
    by_cases h : two (Phylogenetics.SplitsEquivalence.edgeSide T id e x)
    · exact Or.inl ⟨⟨e, he, x, rfl⟩, h⟩
    · right
      induction e using Sym2.ind with
      | _ p q =>
      have hc : ∃ y, ¬ (T.deleteEdges {s(p, q)}).Reachable x y := by
        rcases hT.connected.reachable_or_reachable_deleteEdges p q x with hx | hx
        · exact ⟨q, fun h => not_reachable_deleteEdges hT.isAcyclic he (hx.trans h)⟩
        · exact ⟨p, fun h => not_reachable_deleteEdges hT.isAcyclic he (h.symm.trans hx.symm)⟩
      obtain ⟨y, hy⟩ := hc
      have hcompl : (Phylogenetics.SplitsEquivalence.edgeSide T id s(p, q) x)ᶜ =
          Phylogenetics.SplitsEquivalence.edgeSide T id s(p, q) y := sideOf_compl hT he hy
      refine ⟨⟨s(p, q), he, y, hcompl⟩, ?_⟩
      simp only [two, Set.mem_compl_iff] at h ⊢
      tauto
  obtain ⟨m, hm⟩ := exists_orient_eq hX (O := O) (fun A hA => hA.1) hinter htotal
  refine ⟨m, fun e he => ?_⟩
  have hS : sideOf T id e m ∈ O := hm ▸ ⟨e, he, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_side hT he
  have hmem : ∀ x, x ∈ sideOf T id e m ↔ (σ m ↔ σ x) := fun x =>
    not_iff_not.1 (hσ m x)
  have h2 := hS.2
  simp only [two, hmem] at h2
  simp only [hσ]
  tauto

/-- **The common subpath** (in Theorem 1, `thm:subpath`): the edges common to two paths of a tree
are the edges of a path. -/
theorem exists_pathEdges_inter [Finite V] (hT : T.IsTree) (v₁ v₂ v₃ v₄ : V) :
    ∃ a b, pathEdges T v₁ v₂ ∩ pathEdges T v₃ v₄ = pathEdges T a b := by
  obtain ⟨a, ha⟩ := exists_median hT v₁ v₂ v₃
  obtain ⟨b, hb⟩ := exists_median hT v₁ v₂ v₄
  refine ⟨a, b, ?_⟩
  ext e
  simp only [mem_inter, mem_pathEdges_iff hT]
  by_cases he : e ∈ T.edgeSet
  · obtain ⟨σ, hσ⟩ := exists_side hT he
    have h₁ := ha e he
    have h₂ := hb e he
    simp only [hσ] at h₁ h₂ ⊢
    simp only [he, true_and]
    by_cases k₁ : σ v₁ <;> by_cases k₂ : σ v₂ <;> by_cases k₃ : σ v₃ <;> by_cases k₄ : σ v₄ <;>
      by_cases ka : σ a <;> by_cases kb : σ b <;> simp_all
  · simp [he]

/-- The edges common to two paths of a tree are traversed by both in the same direction, or all of
them by the two in opposite directions. -/
theorem common_orientation (hT : T.IsTree) (v₁ v₂ v₃ v₄ : V) :
    (∀ d ∈ pathDarts T v₁ v₂, d.edge ∈ pathEdges T v₃ v₄ → d ∈ pathDarts T v₃ v₄) ∨
      (∀ d ∈ pathDarts T v₁ v₂, d.edge ∈ pathEdges T v₃ v₄ → d.symm ∈ pathDarts T v₃ v₄) := by
  by_contra hcon
  simp only [not_or, not_forall] at hcon
  obtain ⟨⟨d, hd, hde, hdn⟩, ⟨d', hd', hd'e, hd'n⟩⟩ := hcon
  have hds : d.symm ∈ pathDarts T v₃ v₄ := by
    obtain ⟨d₀, ⟨hd₀e, hd₀⟩, -⟩ := existsUnique_mem_pathDarts hT hde
    rcases (SimpleGraph.dart_edge_eq_iff d₀ d).1 hd₀e with h | h
    · exact absurd (h ▸ hd₀) hdn
    · rwa [h] at hd₀
  have hd's : d' ∈ pathDarts T v₃ v₄ := by
    obtain ⟨d₁, ⟨hd₁e, hd₁⟩, -⟩ := existsUnique_mem_pathDarts hT hd'e
    rcases (SimpleGraph.dart_edge_eq_iff d₁ d').1 hd₁e with h | h
    · rwa [h] at hd₁
    · exact absurd (h ▸ hd₁) hd'n
  rw [mem_pathDarts_iff hT] at hd hds hd' hd's
  simp only [SimpleGraph.Dart.edge_symm] at hds
  have hσ := sep_iff_reachable hT d.adj
  have hσ' := sep_iff_reachable hT d'.adj
  have n₁ : ¬ (T.deleteEdges {d.edge}).Reachable d.fst d.snd :=
    Phylogenetics.SplitsEquivalence.not_reachable_deleteEdges hT.isAcyclic d.adj
  have n₂ : ¬ (T.deleteEdges {d'.edge}).Reachable d'.fst d'.snd :=
    Phylogenetics.SplitsEquivalence.not_reachable_deleteEdges hT.isAcyclic d'.adj
  exact not_four_sides hT d.edge_mem d'.edge_mem hσ hσ' (x₁ := v₁) (x₂ := v₄) (x₃ := v₃) (x₄ := v₂)
    ⟨hd.1.symm, hd'.1.symm⟩ ⟨hds.2, fun h => n₂ (h.trans hd's.2.symm)⟩
    ⟨fun h => n₁ (h.trans hds.1), hd's.1.symm⟩
    ⟨fun h => n₁ (h.trans hd.2.symm), fun h => n₂ (h.trans hd'.2.symm)⟩

theorem treeDist_comm (hT : T.IsTree) (w : Sym2 V → ℝ) (v u : V) :
    treeDist T w v u = treeDist T w u v := by
  rw [treeDist, treeDist, pathEdges_comm hT]

@[simp] theorem treeDist_self (w : Sym2 V → ℝ) (v : V) : treeDist T w v v = 0 := by
  simp [treeDist]

theorem treeDist_nonneg {w : Sym2 V → ℝ} (hw : ∀ e ∈ T.edgeSet, 0 < w e) (v u : V) :
    0 ≤ treeDist T w v u :=
  sum_nonneg fun e he => (hw e (pathEdges_subset_edgeSet v u e he)).le

/-- With positive lengths, distinct nodes are at a positive distance. -/
theorem treeDist_pos (hT : T.IsTree) {w : Sym2 V → ℝ} (hw : ∀ e ∈ T.edgeSet, 0 < w e) {v u : V}
    (h : v ≠ u) : 0 < treeDist T w v u := by
  obtain ⟨p, hp⟩ := exists_isPath hT v u
  have hne : (pathEdges T v u).Nonempty := by
    rw [pathEdges_eq_of_isPath hT p hp]
    cases p with
    | nil => exact absurd rfl h
    | cons hadj q => exact ⟨_, List.mem_toFinset.2 (List.mem_cons_self ..)⟩
  exact sum_pos (fun e he => hw e (pathEdges_subset_edgeSet v u e he)) hne

end Layer2017
