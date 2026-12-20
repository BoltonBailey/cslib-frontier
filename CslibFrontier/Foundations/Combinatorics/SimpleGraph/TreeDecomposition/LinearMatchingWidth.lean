/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Path
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Basic

/-!
# Linear Cut-Matching Width and Path Decompositions

Given a finite simple graph `H` and a linear vertex ordering `π : Fin n ≃ V`, a *cut matching*
across prefix cut `t` is a vertex-disjoint collection `M : Finset (V × V)` of directed edges
crossing from `{π i | i < t}` to `{π j | t ≤ j}`. Maintaining a maximal cut matching incrementally
across all prefix cuts yields a `Cslib.SimpleGraph.PathDecomposition` of `H` of width at most
`2 * M.card` for the largest matching `M` encountered, and hence bounds `SimpleGraph.treewidth H`
by `2 * M.card`.

This is a self-contained combinatorial construction built directly on the shared
`Cslib.SimpleGraph.PathDecomposition` interface.

## Main definitions

* `Cslib.SimpleGraph.IsCutMatching`: crossing matching of a graph across a prefix of a vertex
  ordering.

## Main results

* `Cslib.SimpleGraph.exists_pathDecomposition_and_cutMatching`: for every finite graph `H` and
  linear vertex ordering `π : Fin n ≃ V`, there exist a prefix cut `t ≤ n`, a crossing matching `M`,
  and a `PathDecomposition` of `H` of width at most `2 * M.card`.
* `Cslib.SimpleGraph.exists_cutMatching_treewidth_le`: corollary bounding `SimpleGraph.treewidth H`
  by `2 * M.card` for some prefix cut matching `M`.
-/

public section

namespace Cslib.SimpleGraph

open _root_.SimpleGraph

section LinearMatchingWidth

universe uV

variable {V : Type uV}

/-- A finset of directed vertex pairs `M : Finset (V × V)` is a *cut matching* of `H` across
prefix `t` of linear ordering `π : Fin n ≃ V` if every `(u, v) ∈ M` is an edge of `H` with
`(π.symm u).val < t ≤ (π.symm v).val`, and left and right endpoints are each pairwise distinct. -/
structure IsCutMatching {n : ℕ} (H : SimpleGraph V) (π : Fin n ≃ V) (t : ℕ)
    (M : Finset (V × V)) : Prop where
  /-- Every `(u, v) ∈ M` is an edge of `H` crossing from `< t` to `≥ t`. -/
  mem_edge_crossing : ∀ e ∈ M, H.Adj e.1 e.2 ∧ (π.symm e.1).val < t ∧ t ≤ (π.symm e.2).val
  /-- Left endpoints are pairwise distinct. -/
  fst_inj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂
  /-- Right endpoints are pairwise distinct. -/
  snd_inj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂

private structure IsMaximalCutMatching {n : ℕ} [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) (t : ℕ) (M : Finset (V × V)) : Prop where
  isCutMatching : IsCutMatching H π t M
  maximal : ∀ u v : V, H.Adj u v → (π.symm u).val < t → t ≤ (π.symm v).val →
    u ∈ M.image Prod.fst ∨ v ∈ M.image Prod.snd

private lemma IsCutMatching.insert {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : ℕ} {M : Finset (V × V)} (hM : IsCutMatching H π t M)
    {u w : V} (hadj : H.Adj u w) (hu_lt : (π.symm u).val < t) (hw_ge : t ≤ (π.symm w).val)
    (hu_not : u ∉ M.image Prod.fst) (hw_not : w ∉ M.image Prod.snd) :
    IsCutMatching H π t (insert (u, w) M) where
  mem_edge_crossing e he :=
    (Finset.mem_insert.mp he).elim (· ▸ ⟨hadj, hu_lt, hw_ge⟩) (hM.mem_edge_crossing e)
  fst_inj := fun _ _ _ _ _ ↦ by grind [hM.fst_inj]
  snd_inj := fun _ _ _ _ _ ↦ by grind [hM.snd_inj]

private lemma isCutMatching_empty {n : ℕ} (H : SimpleGraph V) (π : Fin n ≃ V) (t : ℕ) :
    IsCutMatching H π t ∅ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

private lemma isCutMatching_card_verts {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : ℕ} {M : Finset (V × V)} (hM : IsCutMatching H π t M) :
    (M.image Prod.fst ∪ M.image Prod.snd).card = 2 * M.card := by
  have hdisj : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨e₂, he₂, h2⟩ := Finset.mem_image.mp hx₂
    have hlt := (hM.mem_edge_crossing e₁ he₁).2.1
    have hge := (hM.mem_edge_crossing e₂ he₂).2.2
    grind
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hM.fst_inj,
    Finset.card_image_of_injOn hM.snd_inj, two_mul]

open Classical in
/-- Greedily match `x` on the left to any unmatched neighbor across cut `k`. -/
private noncomputable def extendLeft {n : ℕ} [DecidableEq V] (H : SimpleGraph V) (π : Fin n ≃ V)
    (k : ℕ) (x : V) (M : Finset (V × V)) : Finset (V × V) :=
  if h : ∃ w : V, k ≤ (π.symm w).val ∧ H.Adj x w ∧ w ∉ M.image Prod.snd then
    insert (x, h.choose) M
  else M

private lemma subset_extendLeft {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {k : ℕ} {x : V} {M : Finset (V × V)} : M ⊆ extendLeft H π k x M := by
  unfold extendLeft
  split_ifs <;> first | exact Finset.subset_insert _ _ | exact Finset.Subset.rfl

private lemma extendLeft_isCutMatching {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {k : ℕ} {x : V} {M : Finset (V × V)} (hM : IsCutMatching H π k M)
    (hx_lt : (π.symm x).val < k) (hx_not : x ∉ M.image Prod.fst) :
    IsCutMatching H π k (extendLeft H π k x M) := by
  unfold extendLeft
  split_ifs with h
  · obtain ⟨hw_ge, hw_adj, hw_not⟩ := h.choose_spec
    exact hM.insert hw_adj hx_lt hw_ge hx_not hw_not
  · exact hM

private lemma mem_fst_extendLeft_of_adj {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {k : ℕ} {x y : V} {M : Finset (V × V)}
    (hy_ge : k ≤ (π.symm y).val) (hxy : H.Adj x y) (hy_not : y ∉ M.image Prod.snd) :
    x ∈ (extendLeft H π k x M).image Prod.fst := by
  classical
  have h : ∃ w : V, k ≤ (π.symm w).val ∧ H.Adj x w ∧ w ∉ M.image Prod.snd :=
    ⟨y, hy_ge, hxy, hy_not⟩
  simp only [extendLeft, h, ↓reduceDIte]
  exact Finset.mem_image.mpr ⟨(x, h.choose), Finset.mem_insert_self _ _, rfl⟩

private lemma fst_extendLeft_subset {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {k : ℕ} {x : V} {M : Finset (V × V)} :
    (extendLeft H π k x M).image Prod.fst ⊆ insert x (M.image Prod.fst) := by
  unfold extendLeft
  split_ifs <;> first | rw [Finset.image_insert] | exact Finset.subset_insert _ _

open Classical in
private noncomputable def cutStepMid {n : ℕ} [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) (t : Fin n) (M : Finset (V × V)) : Finset (V × V) :=
  let M₁ := M.filter fun e ↦ e.2 ≠ π t
  if hu : ∃ u : V, (u, π t) ∈ M then extendLeft H π (t.val + 1) hu.choose M₁ else M₁

private noncomputable def cutStepNext {n : ℕ} [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) (t : Fin n) (M : Finset (V × V)) : Finset (V × V) :=
  extendLeft H π (t.val + 1) (π t) (cutStepMid H π t M)

private lemma filter_subset_cutStepMid {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)} :
    (M.filter fun e ↦ e.2 ≠ π t) ⊆ cutStepMid H π t M := by
  unfold cutStepMid
  split_ifs <;> first | exact subset_extendLeft | exact Finset.Subset.rfl

private lemma cutStepMid_isCutMatching {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)} (hM : IsCutMatching H π t.val M) :
    IsCutMatching H π (t.val + 1) (cutStepMid H π t M) := by
  classical
  let M₁ := M.filter fun e ↦ e.2 ≠ π t
  have hM₁ : IsCutMatching H π (t.val + 1) M₁ :=
    { mem_edge_crossing := fun e he ↦ by
        obtain ⟨heM, hne⟩ := Finset.mem_filter.mp he
        obtain ⟨hadj, hlt, hge⟩ := hM.mem_edge_crossing e heM
        have hne_val : (π.symm e.2).val ≠ t.val := fun h ↦ hne (π.symm_apply_eq.mp (Fin.ext h))
        exact ⟨hadj, Nat.lt_succ_of_lt hlt, by omega⟩
      fst_inj := fun _ h₁ _ h₂ ↦
        hM.fst_inj _ (Finset.mem_of_mem_filter _ h₁) _ (Finset.mem_of_mem_filter _ h₂)
      snd_inj := fun _ h₁ _ h₂ ↦
        hM.snd_inj _ (Finset.mem_of_mem_filter _ h₁) _ (Finset.mem_of_mem_filter _ h₂) }
  unfold cutStepMid
  split_ifs with hu
  · refine extendLeft_isCutMatching hM₁
      (Nat.lt_succ_of_lt (hM.mem_edge_crossing _ hu.choose_spec).2.1) fun hmem ↦ ?_
    obtain ⟨e, heM₁, he1⟩ := Finset.mem_image.mp hmem
    obtain ⟨heM, hne⟩ := Finset.mem_filter.mp heM₁
    exact hne (congrArg Prod.snd (hM.fst_inj e heM _ hu.choose_spec he1))
  · exact hM₁

private lemma cutStepMid_left_subset {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)} :
    (cutStepMid H π t M).image Prod.fst ⊆ M.image Prod.fst := by
  classical
  unfold cutStepMid
  split_ifs with hu
  · exact fst_extendLeft_subset.trans <| Finset.insert_subset
      (Finset.mem_image.mpr ⟨(hu.choose, π t), hu.choose_spec, rfl⟩)
      (Finset.image_subset_image (Finset.filter_subset _ _))
  · exact Finset.image_subset_image (Finset.filter_subset _ _)

private lemma cutStepMid_right_mono {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)} {y : V} (hy : y ≠ π t)
    (hmem : y ∈ M.image Prod.snd) : y ∈ (cutStepMid H π t M).image Prod.snd := by
  obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hmem
  exact Finset.mem_image.mpr ⟨e, filter_subset_cutStepMid (Finset.mem_filter.mpr ⟨heM, hy⟩), rfl⟩

/-- If `x` is matched on the left in `M` and has an available neighbor `y` across cut `t + 1`
unused on the right in `M \ {(_, π t)}`, then `x` stays matched on the left in `cutStepMid`. -/
private lemma cutStepMid_left_mem_of_adj {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)} (hM : IsCutMatching H π t.val M)
    {x y : V} (hxM : x ∈ M.image Prod.fst) (hxy : H.Adj x y) (hy_ge : t.val + 1 ≤ (π.symm y).val)
    (hy_not : y ∉ (M.filter fun e' ↦ e'.2 ≠ π t).image Prod.snd) :
    x ∈ (cutStepMid H π t M).image Prod.fst := by
  classical
  obtain ⟨e, heM, he1⟩ := Finset.mem_image.mp hxM
  by_cases he2 : e.2 = π t
  · have hxvM : (x, π t) ∈ M := (Prod.ext he1 he2 : e = (x, π t)) ▸ heM
    have hu : ∃ u : V, (u, π t) ∈ M := ⟨x, hxvM⟩
    have hux : hu.choose = x :=
      congrArg Prod.fst (hM.snd_inj (hu.choose, π t) hu.choose_spec (x, π t) hxvM rfl)
    simp only [cutStepMid, hu, ↓reduceDIte, hux]
    exact mem_fst_extendLeft_of_adj hy_ge hxy hy_not
  · exact Finset.mem_image.mpr
      ⟨e, filter_subset_cutStepMid (Finset.mem_filter.mpr ⟨heM, he2⟩), he1⟩

private lemma cutStepNext_isMaximalCutMatching {n : ℕ} [DecidableEq V]
    {H : SimpleGraph V} {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)}
    (hM : IsMaximalCutMatching H π t.val M) :
    IsMaximalCutMatching H π (t.val + 1) (cutStepNext H π t M) := by
  classical
  let v := π t
  let M₂ := cutStepMid H π t M
  have hv_not_M₂ : v ∉ M₂.image Prod.fst := fun hmem ↦ by
    obtain ⟨e, heM, he1⟩ := Finset.mem_image.mp (cutStepMid_left_subset hmem)
    have := he1 ▸ (hM.isCutMatching.mem_edge_crossing e heM).2.1
    simp [v] at this
  have hsub_M₂ : M₂ ⊆ cutStepNext H π t M := subset_extendLeft
  refine ⟨extendLeft_isCutMatching (cutStepMid_isCutMatching hM.isCutMatching) (by simp) hv_not_M₂,
    fun x y hxy hx_lt hy_ge ↦ ?_⟩
  by_cases hxv : x = v
  · subst hxv
    by_cases hy2 : y ∈ M₂.image Prod.snd
    · exact Or.inr (Finset.image_subset_image hsub_M₂ hy2)
    · exact Or.inl (mem_fst_extendLeft_of_adj hy_ge hxy hy2)
  · have hx_lt' : (π.symm x).val < t.val :=
      lt_of_le_of_ne (Nat.lt_succ_iff.mp hx_lt) fun h ↦ hxv (π.symm_apply_eq.mp (Fin.ext h))
    have hy_ne : y ≠ v := fun h ↦ by simp [v, h] at hy_ge
    rcases hM.maximal x y hxy hx_lt' (by omega) with hxM | hyM
    · by_cases hy1 : y ∈ (M.filter fun e' ↦ e'.2 ≠ v).image Prod.snd
      · exact Or.inr (Finset.image_subset_image (filter_subset_cutStepMid.trans hsub_M₂) hy1)
      · exact Or.inl (Finset.image_subset_image hsub_M₂
          (cutStepMid_left_mem_of_adj hM.isCutMatching hxM hxy hy_ge hy1))
    · exact Or.inr (Finset.image_subset_image hsub_M₂ (cutStepMid_right_mono hy_ne hyM))

private noncomputable def cutSeq {n : ℕ} [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) : ℕ → Finset (V × V)
  | 0 => ∅
  | t + 1 =>
    if h : t < n then cutStepNext H π ⟨t, h⟩ (cutSeq H π t) else ∅

private lemma cutSeq_succ {n : ℕ} [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) {t : ℕ} (ht : t < n) :
    cutSeq H π (t + 1) = cutStepNext H π ⟨t, ht⟩ (cutSeq H π t) := by
  simp only [cutSeq, ht, ↓reduceDIte]

private lemma cutSeq_isMaximal {n : ℕ} [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) : ∀ t : ℕ, t ≤ n → IsMaximalCutMatching H π t (cutSeq H π t)
  | 0, _ => ⟨isCutMatching_empty H π 0, fun _ _ _ hlt _ ↦ by omega⟩
  | t + 1, hle => by
    have ht : t < n := Nat.lt_of_succ_le hle
    rw [cutSeq_succ H π ht]
    exact cutStepNext_isMaximalCutMatching (t := ⟨t, ht⟩) (cutSeq_isMaximal H π t (Nat.le_of_lt ht))

/-- Interleaved sequence of `2n` cut matchings: even index `2s` is `cutSeq H π s` and odd index
`2t + 1` is `cutStepMid H π t (cutSeq H π t)`. -/
private noncomputable def halfM {n : ℕ} [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) (idx : ℕ) : Finset (V × V) :=
  if h : idx / 2 < n then
    if idx % 2 = 0 then cutSeq H π (idx / 2)
    else cutStepMid H π ⟨idx / 2, h⟩ (cutSeq H π (idx / 2))
  else ∅

private lemma halfM_two_mul {n : ℕ} [DecidableEq V] (H : SimpleGraph V) (π : Fin n ≃ V)
    {s : ℕ} (hs : s < n) : halfM H π (2 * s) = cutSeq H π s := by
  simp [halfM, hs]

private lemma halfM_two_mul_add_one {n : ℕ} [DecidableEq V] (H : SimpleGraph V) (π : Fin n ≃ V)
    {s : ℕ} (hs : s < n) :
    halfM H π (2 * s + 1) = cutStepMid H π ⟨s, hs⟩ (cutSeq H π s) := by
  simp [halfM, show (2 * s + 1) / 2 = s by omega, hs]

private lemma halfM_isCutMatching {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {idx : ℕ} (hidx : idx < 2 * n) :
    IsCutMatching H π ((idx + 1) / 2) (halfM H π idx) := by
  have hcut := (cutSeq_isMaximal H π (idx / 2) (by omega)).isCutMatching
  simp only [halfM, show idx / 2 < n by omega, ↓reduceDIte]
  split_ifs with hp
  · exact (show idx / 2 = (idx + 1) / 2 by omega) ▸ hcut
  · exact (show idx / 2 + 1 = (idx + 1) / 2 by omega) ▸
      cutStepMid_isCutMatching (t := ⟨idx / 2, by omega⟩) hcut

private lemma halfM_right_step {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {a : ℕ} (ha : a + 1 < 2 * n) {z : V} (hz : (a + 2) / 2 ≤ (π.symm z).val)
    (hmem : z ∈ (halfM H π a).image Prod.snd) :
    z ∈ (halfM H π (a + 1)).image Prod.snd := by
  rcases Nat.even_or_odd' a with ⟨q, rfl | rfl⟩
  · have hq : q < n := by omega
    have hne : z ≠ π ⟨q, hq⟩ := fun heq ↦ by
      rw [heq, Equiv.symm_apply_apply] at hz
      dsimp only at hz
      omega
    rw [halfM_two_mul H π hq] at hmem
    rw [halfM_two_mul_add_one H π hq]
    exact cutStepMid_right_mono hne hmem
  · rw [halfM_two_mul_add_one H π (by omega)] at hmem
    rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, halfM_two_mul H π (by omega),
      cutSeq_succ H π (by omega)]
    exact Finset.image_subset_image subset_extendLeft hmem

private lemma halfM_left_step {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {a : ℕ} (ha : a + 1 < 2 * n) {z : V} (hz : (π.symm z).val < a / 2)
    (hmem : z ∈ (halfM H π (a + 1)).image Prod.fst) :
    z ∈ (halfM H π a).image Prod.fst := by
  rcases Nat.even_or_odd' a with ⟨q, rfl | rfl⟩
  · rw [halfM_two_mul_add_one H π (by omega)] at hmem
    rw [halfM_two_mul H π (by omega)]
    exact cutStepMid_left_subset hmem
  · have hne : z ≠ π ⟨q, by omega⟩ := fun heq ↦ by
      rw [heq, Equiv.symm_apply_apply] at hz
      dsimp only at hz
      omega
    rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, halfM_two_mul H π (by omega),
      cutSeq_succ H π (by omega)] at hmem
    rw [halfM_two_mul_add_one H π (by omega)]
    exact (Finset.mem_insert.mp (fst_extendLeft_subset hmem)).resolve_left hne

private lemma halfM_right_mono {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {a b : ℕ} (hab : a ≤ b) (hb : b < 2 * n) {z : V} (hz : (b + 1) / 2 ≤ (π.symm z).val)
    (hmem : z ∈ (halfM H π a).image Prod.snd) :
    z ∈ (halfM H π b).image Prod.snd := by
  induction b, hab using Nat.le_induction with
  | base => exact hmem
  | succ m _ ih => exact halfM_right_step hb hz (ih (by omega) (by omega))

private lemma halfM_left_mono {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {a b : ℕ} (hab : a ≤ b) (hb : b < 2 * n) {z : V} (hz : (π.symm z).val < a / 2)
    (hmem : z ∈ (halfM H π b).image Prod.fst) :
    z ∈ (halfM H π a).image Prod.fst := by
  induction b, hab using Nat.le_induction with
  | base => exact hmem
  | succ m _ ih => exact ih (by omega) (halfM_left_step hb (by omega) hmem)

/-- The bag at half-step `idx`: vertex `π (idx / 2)` together with all matched endpoints in
`halfM H π idx`. -/
private noncomputable def cutBag {n : ℕ} [DecidableEq V] (H : SimpleGraph V) (π : Fin n ≃ V)
    (idx : ℕ) : Finset V :=
  if h : idx / 2 < n then
    insert (π ⟨idx / 2, h⟩) ((halfM H π idx).image Prod.fst ∪ (halfM H π idx).image Prod.snd)
  else ∅

private lemma mem_cutBag_of_div {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {idx : ℕ} {i : Fin n} (hdiv : idx / 2 = i.val) :
    π i ∈ cutBag H π idx := by
  have h : idx / 2 < n := hdiv.symm ▸ i.isLt
  simp [cutBag, h, show (⟨idx / 2, h⟩ : Fin n) = i from Fin.ext hdiv]

private lemma mem_cutBag_of_fst {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {idx : ℕ} (hidx : idx < 2 * n) {z : V} (hz : z ∈ (halfM H π idx).image Prod.fst) :
    z ∈ cutBag H π idx := by
  simp [cutBag, show idx / 2 < n by omega, hz]

private lemma mem_cutBag_of_snd {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {idx : ℕ} (hidx : idx < 2 * n) {z : V} (hz : z ∈ (halfM H π idx).image Prod.snd) :
    z ∈ cutBag H π idx := by
  simp [cutBag, show idx / 2 < n by omega, hz]

private lemma cutBag_cover_ordered {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {i j : Fin n} (hij : i < j) (hadj : H.Adj (π i) (π j)) :
    ∃ idx < 2 * n, π i ∈ cutBag H π idx ∧ π j ∈ cutBag H π idx := by
  classical
  by_cases hji : π j ∈ (cutSeq H π i.val).image Prod.snd
  · exact ⟨2 * i.val, by omega, mem_cutBag_of_div (by omega),
      mem_cutBag_of_snd (by omega) (by rwa [halfM_two_mul H π i.isLt])⟩
  by_cases hjj : π j ∈ (cutSeq H π j.val).image Prod.snd
  · have hex : ∃ d, π j ∈ (cutSeq H π (i.val + d)).image Prod.snd :=
      ⟨j.val - i.val, by rwa [Nat.add_sub_of_le (Nat.le_of_lt hij)]⟩
    set m := Nat.find hex
    have hm_mem : π j ∈ (cutSeq H π (i.val + m)).image Prod.snd := Nat.find_spec hex
    obtain ⟨d, hd⟩ : ∃ d, m = d + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h ↦ hji (by simpa [h] using hm_mem)
    have hd_le : d + 1 ≤ j.val - i.val := by
      have : m ≤ j.val - i.val :=
        Nat.find_min' hex (by rwa [Nat.add_sub_of_le (Nat.le_of_lt hij)])
      omega
    let t : Fin n := ⟨i.val + d, by omega⟩
    have ht_mem : π j ∈ (cutSeq H π (t.val + 1)).image Prod.snd := by
      simpa [t, hd, Nat.add_assoc] using hm_mem
    have ht_not : π j ∉ (cutSeq H π t.val).image Prod.snd := Nat.find_min hex (by omega)
    have hge_j : t.val + 1 ≤ (π.symm (π j)).val := by
      simpa [t] using (by omega : i.val + d + 1 ≤ j.val)
    by_cases h0 : d = 0 ∧ π j ∈ (cutStepMid H π i (cutSeq H π i.val)).image Prod.snd
    · exact ⟨2 * i.val + 1, by omega, mem_cutBag_of_div (by omega),
        mem_cutBag_of_snd (by omega) (by simpa [halfM_two_mul_add_one H π i.isLt] using h0.2)⟩
    · have hi_in : π i ∈ (cutSeq H π (t.val + 1)).image Prod.fst := by
        rw [cutSeq_succ H π t.isLt]
        rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · have hti : t = i := Fin.ext (by simp [t])
          exact hti ▸ mem_fst_extendLeft_of_adj hge_j (hti ▸ hadj) (fun h ↦ h0 ⟨rfl, hti ▸ h⟩)
        · have hmax := cutSeq_isMaximal H π t.val t.isLt.le
          have hi_t := (hmax.maximal (π i) (π j) hadj (by simpa [t] using hd_pos)
            (by omega)).resolve_right ht_not
          exact Finset.image_subset_image subset_extendLeft <|
            cutStepMid_left_mem_of_adj hmax.isCutMatching hi_t hadj hge_j
              fun hm ↦ ht_not (Finset.image_subset_image (Finset.filter_subset _ _) hm)
      exact ⟨2 * (t.val + 1), by omega,
        mem_cutBag_of_fst (by omega) (by rwa [halfM_two_mul H π (by omega)]),
        mem_cutBag_of_snd (by omega) (by rwa [halfM_two_mul H π (by omega)])⟩
  · have hi_in_j := ((cutSeq_isMaximal H π j.val j.isLt.le).maximal (π i) (π j) hadj
      (by simpa using hij) (by simp)).resolve_right hjj
    exact ⟨2 * j.val, by omega,
      mem_cutBag_of_fst (by omega) (by rwa [halfM_two_mul H π j.isLt]),
      mem_cutBag_of_div (by omega)⟩

private lemma cutBag_mem_of_le {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {z : V} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c < 2 * n)
    (hza : z ∈ cutBag H π a) (hzc : z ∈ cutBag H π c) :
    z ∈ cutBag H π b := by
  rcases lt_trichotomy (b / 2) (π.symm z).val with hlt | heq | hgt
  · have hza_snd : z ∈ (halfM H π a).image Prod.snd := by
      simp only [cutBag, show a / 2 < n by omega, ↓reduceDIte, Finset.mem_insert,
        Finset.mem_union] at hza
      rcases hza with h1 | hfst | hsnd
      · simp only [h1, Equiv.symm_apply_apply] at hlt
        omega
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hfst
        have := ((halfM_isCutMatching (by omega : a < 2 * n)).mem_edge_crossing e he).2.1
        omega
      · exact hsnd
    exact mem_cutBag_of_snd (by omega) (halfM_right_mono hab (by omega) (by omega) hza_snd)
  · exact π.apply_symm_apply z ▸ mem_cutBag_of_div heq
  · have hzc_fst : z ∈ (halfM H π c).image Prod.fst := by
      simp only [cutBag, show c / 2 < n by omega, ↓reduceDIte, Finset.mem_insert,
        Finset.mem_union] at hzc
      rcases hzc with h1 | hfst | hsnd
      · simp only [h1, Equiv.symm_apply_apply] at hgt
        omega
      · exact hfst
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hsnd
        have := ((halfM_isCutMatching hc).mem_edge_crossing e he).2.2
        omega
    exact mem_cutBag_of_fst (by omega) (halfM_left_mono hbc hc hgt hzc_fst)

/-- For every finite graph `H` and linear vertex ordering `π : Fin n ≃ V`, there exist a prefix
cut `t ≤ n`, a crossing matching `M` across `(P_t, Q_t)`, and a `PathDecomposition` of `H` of
width at most `2 * M.card`. -/
theorem exists_pathDecomposition_and_cutMatching {n : ℕ} (H : SimpleGraph V) (π : Fin n ≃ V) :
    ∃ (t : ℕ) (_ : t ≤ n) (M : Finset (V × V)),
      IsCutMatching H π t M ∧
      ∃ (m : ℕ) (P : PathDecomposition H m), P.width ≤ 2 * M.card := by
  classical
  let _ : Fintype V := Fintype.ofEquiv (Fin n) π
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, le_rfl, ∅, isCutMatching_empty H π 0, 0, PathDecomposition.singleBag H, ?_⟩
    rw [PathDecomposition.width_singleBag, Fintype.card_congr π.symm]
    simp
  · let k : ℕ := 2 * n - 1
    obtain ⟨idx_max, _, hidx_max⟩ :=
      Finset.univ.exists_max_image (fun idx : Fin (k + 1) ↦ (halfM H π idx.val).card)
        ⟨0, Finset.mem_univ _⟩
    let P : PathDecomposition H k :=
      { bag := fun idx ↦ cutBag H π idx.val
        exists_mem_bag := fun v ↦
          ⟨⟨2 * (π.symm v).val, by omega⟩, by
            simpa using mem_cutBag_of_div (H := H) (π := π) (idx := 2 * (π.symm v).val)
              (i := π.symm v) (by omega)⟩
        exists_adj_mem_bag := fun u v huv ↦ by
          wlog hlt : π.symm u < π.symm v generalizing u v
          · obtain ⟨idx, hv, hu⟩ := this v u huv.symm
              (lt_of_le_of_ne (not_lt.mp hlt) (π.symm.injective.ne (H.ne_of_adj huv).symm))
            exact ⟨idx, hu, hv⟩
          obtain ⟨idx, hidx, hu, hv⟩ :=
            cutBag_cover_ordered (H := H) (π := π) hlt (by simpa using huv)
          exact ⟨⟨idx, by omega⟩, by simpa using hu, by simpa using hv⟩
        mem_bag_of_le := fun hab hbc hza hzc ↦ cutBag_mem_of_le hab hbc (by omega) hza hzc }
    refine ⟨(idx_max.val + 1) / 2, by omega, halfM H π idx_max.val,
      halfM_isCutMatching (by omega), k, P, ?_⟩
    rw [PathDecomposition.width_le_iff]
    intro idx
    have hdiv : idx.val / 2 < n := by omega
    have h1 : (P.bag idx).card ≤ 2 * (halfM H π idx.val).card + 1 := by
      rw [← isCutMatching_card_verts (halfM_isCutMatching (by omega))]
      simpa [P, cutBag, hdiv] using Finset.card_insert_le (π ⟨idx.val / 2, hdiv⟩) _
    exact h1.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (hidx_max idx (Finset.mem_univ idx))) 1)

/-- Corollary for `SimpleGraph.treewidth`: for every finite graph `H` and linear vertex ordering
`π : Fin n ≃ V`, there exist a prefix cut `t ≤ n` and a crossing matching `M` with
`H.treewidth ≤ 2 * M.card`. -/
theorem exists_cutMatching_treewidth_le {n : ℕ} (H : SimpleGraph V) (π : Fin n ≃ V) :
    ∃ (t : ℕ) (_ : t ≤ n) (M : Finset (V × V)),
      IsCutMatching H π t M ∧ H.treewidth ≤ 2 * M.card := by
  obtain ⟨t, ht, M, hM, m, P, hP⟩ := exists_pathDecomposition_and_cutMatching H π
  exact ⟨t, ht, M, hM, P.treewidth_le_width.trans hP⟩

end LinearMatchingWidth

end Cslib.SimpleGraph
