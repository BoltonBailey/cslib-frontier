/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Cooperative.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.PiLex
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import CslibFrontier.Tactic.SumRing
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The nucleolus, prenucleolus, and Kohlberg's balanced-collection theorem

This module formalizes the **nucleolus** and **prenucleolus** of finite transferable-utility
cooperative games ([Schmeidler1969], [Kohlberg1971]):

1. **Descending order statistics (`sortDesc`)**: characterizes the nonincreasingly sorted tuple
   of any finite real vector `u : κ → ℝ` via the minimax order-statistic formula
   `max_{|T| = k + 1} min_{s ∈ T} u s`, proving continuity in `u`, antitone ordering
   (`sortDesc_antitone`), list-permutation equivalence (`sortDesc_perm_list`), threshold counting
   (`le_sortDesc_iff`, `sortDesc_lex_lt_iff_countGe`), and Schmeidler's midpoint descent lemma
   (`sortDesc_midpoint_lt_of_ne`).
2. **Schmeidler's existence and uniqueness theorems ([Schmeidler1969])**:
   * General lexicographic minimization (`CooperativeGame.IsLexMinimizerOn`) exists over every
     nonempty compact payoff set `K : Set (A → ℝ)`
     (`CooperativeGame.exists_isLexMinimizerOn_of_isCompact`) and is unique over every convex set
     (`CooperativeGame.unique_isLexMinimizerOn_of_convex`).
   * **Nucleolus** (`CooperativeGame.nucleolus`, `CooperativeGame.existsUnique_nucleolus`): exists
     and is unique whenever the imputation set `imputations G` is nonempty
     (`∑ i, G.val {i} ≤ G.val univ`), and always lies in the core when `G.NonemptyCore`
     (`CooperativeGame.IsNucleolus.inCore`).
   * **Prenucleolus** (`CooperativeGame.prenucleolus`, `CooperativeGame.existsUnique_prenucleolus`):
     exists and is unique for *every* `CooperativeGame A` without hypotheses, and equals
     `G.nucleolus` whenever it is individually rational
     (`CooperativeGame.prenucleolus_eq_nucleolus_of_mem_imputations`).
   * Proper nonempty coalitions `properNonemptyCoalitions A` induce the exact same lexicographic
     comparison on `preimputations G` (`CooperativeGame.sortExcess_lex_lt_iff_proper`).
3. **Kohlberg's balanced-collection criterion ([Kohlberg1971])**:
   Using the affine Farkas lemma (`Matrix.exists_dual_le_of_forall_le`), proves exact
   balanced-family characterizations for both the prenucleolus
   (`CooperativeGame.isPrenucleolus_iff_kohlberg`) and the nucleolus
   (`CooperativeGame.isNucleolus_iff_kohlberg`).
4. **Axiomatic properties and cost-sharing dual**: anonymity (`perm`), symmetry (`AreSymmetric`),
   strategic-equivalence covariance (`mapAffine`), dummy player zero payoff (`IsDummyAgent`), and
   the dual `CostSharingGame.nucleolus` / `CostSharingGame.prenucleolus`.

## Main definitions

* `Cslib.GameTheory.sortDesc`: descendingly sorted order-statistic vector of `u : κ → ℝ`.
* `Cslib.GameTheory.countGe`: number of coordinates of `u : κ → ℝ` at least `r`.
* `Cslib.GameTheory.CooperativeGame.excess`: coalition excess `G.val S - ∑ i ∈ S, x i`.
* `Cslib.GameTheory.CooperativeGame.properNonemptyCoalitions`: nonempty proper coalitions
  `S ⊊ univ`.
* `Cslib.GameTheory.CooperativeGame.sortExcess`: descendingly sorted excess vector over `Finset A`.
* `Cslib.GameTheory.CooperativeGame.sortProperExcess`: descendingly sorted excess vector over
  `properNonemptyCoalitions A`.
* `Cslib.GameTheory.CooperativeGame.preimputations`,
  `Cslib.GameTheory.CooperativeGame.imputations`: efficient and individually rational payoff sets.
* `Cslib.GameTheory.CooperativeGame.IsLexMinimizerOn`,
  `Cslib.GameTheory.CooperativeGame.IsNucleolus`,
  `Cslib.GameTheory.CooperativeGame.IsPrenucleolus`,
  `Cslib.GameTheory.CooperativeGame.nucleolus`,
  `Cslib.GameTheory.CooperativeGame.prenucleolus`: nucleolus and prenucleolus predicates and
  selected allocations.
* `Cslib.GameTheory.CooperativeGame.IsPositiveBalancedOn`,
  `Cslib.GameTheory.CooperativeGame.IsImputationBalancedAt`,
  `Cslib.GameTheory.CooperativeGame.upperLevel`: Kohlberg balanced-collection predicates.
* `Cslib.GameTheory.CooperativeGame.perm`, `Cslib.GameTheory.CooperativeGame.mapAffine`,
  `Cslib.GameTheory.CooperativeGame.AreSymmetric`,
  `Cslib.GameTheory.CooperativeGame.IsDummyAgent`: permutation pushforward, positive affine
  rescaling, symmetric players, and dummy players.
* `Cslib.GameTheory.CostSharingGame.nucleolus`,
  `Cslib.GameTheory.CostSharingGame.prenucleolus`: dual nucleolus and prenucleolus for
  cost-sharing games.

## Main results

* `Cslib.GameTheory.sortDesc_antitone`, `Cslib.GameTheory.sortDesc_perm_list`,
  `Cslib.GameTheory.sortDesc_lex_lt_iff_countGe`,
  `Cslib.GameTheory.sortDesc_midpoint_lt_of_ne`: order-statistic, permutation, threshold, and
  strict-midpoint descent properties of `sortDesc`.
* `Cslib.GameTheory.CooperativeGame.exists_isLexMinimizerOn_of_isCompact`,
  `Cslib.GameTheory.CooperativeGame.unique_isLexMinimizerOn_of_convex`,
  `Cslib.GameTheory.CooperativeGame.existsUnique_isLexMinimizerOn`: Schmeidler's general
  existence and uniqueness theorems over compact convex payoff sets ([Schmeidler1969]).
* `Cslib.GameTheory.CooperativeGame.existsUnique_nucleolus`,
  `Cslib.GameTheory.CooperativeGame.existsUnique_prenucleolus`,
  `Cslib.GameTheory.CooperativeGame.IsNucleolus.inCore`,
  `Cslib.GameTheory.CooperativeGame.prenucleolus_eq_nucleolus_of_mem_imputations`: existence,
  uniqueness, and core containment of the nucleolus and prenucleolus ([Schmeidler1969]).
* `Cslib.GameTheory.CooperativeGame.isPrenucleolus_iff_kohlberg`,
  `Cslib.GameTheory.CooperativeGame.isNucleolus_iff_kohlberg`: Kohlberg's balanced-collection
  characterizations ([Kohlberg1971]).
* `Cslib.GameTheory.CooperativeGame.nucleolus_perm`,
  `Cslib.GameTheory.CooperativeGame.nucleolus_eq_of_areSymmetric`,
  `Cslib.GameTheory.CooperativeGame.nucleolus_mapAffine`,
  `Cslib.GameTheory.CooperativeGame.nucleolus_isDummyAgent`: anonymity, symmetry, covariance, and
  dummy-player properties.

## References

* [Kohlberg1971]
* [Schmeidler1969]
-/

public section

namespace Cslib.GameTheory

/-! ## Descending order statistics and lexicographic comparison -/

section OrderStatistics

private theorem powersetCard_univ_nonempty_aux {κ : Type*} [Fintype κ] (k : Fin (Fintype.card κ)) :
    ((Finset.univ : Finset κ).powersetCard (k.val + 1)).Nonempty := by
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (n := k.val + 1) (s := (Finset.univ : Finset κ))
    (by simp only [Finset.card_univ]; exact k.isLt)
  exact ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ T, hT⟩⟩

private theorem mem_powersetCard_nonempty_aux {κ : Type*} [Fintype κ] {k : Fin (Fintype.card κ)}
    {T : Finset κ} (hT : T ∈ (Finset.univ : Finset κ).powersetCard (k.val + 1)) : T.Nonempty :=
  Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 hT).2]; exact Nat.succ_pos _)

/-- The `k`-th largest (0-indexed) entry of `u : κ → ℝ`, defined via the minimax order-statistic
formula `max_{|T| = k + 1} min_{s ∈ T} u s`. -/
@[expose] noncomputable def sortDesc {κ : Type*} [Fintype κ] (u : κ → ℝ)
    (k : Fin (Fintype.card κ)) : ℝ :=
  (((Finset.univ : Finset κ).powersetCard (k.val + 1)).attach).sup'
    (Finset.attach_nonempty_iff.2 (by
      obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (n := k.val + 1)
        (s := (Finset.univ : Finset κ)) (by simp only [Finset.card_univ]; exact k.isLt)
      exact ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ T, hT⟩⟩))
    fun T => T.val.inf' (Finset.card_pos.1 (by
      rw [(Finset.mem_powersetCard.1 T.property).2]; exact Nat.succ_pos _)) u

/-- Number of coordinates `s : κ` satisfying `r ≤ u s`. -/
@[expose] noncomputable def countGe {κ : Type*} [Fintype κ] (u : κ → ℝ) (r : ℝ) : ℕ :=
  (Finset.univ.filter fun s => r ≤ u s).card

private theorem countGe_mono {κ : Type*} [Fintype κ] (u : κ → ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    countGe u r₂ ≤ countGe u r₁ :=
  Finset.card_le_card fun _ hs =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hr.trans (Finset.mem_filter.1 hs).2⟩

private theorem countGe_le_card {κ : Type*} [Fintype κ] (u : κ → ℝ) (r : ℝ) :
    countGe u r ≤ Fintype.card κ :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- `r ≤ sortDesc u k` holds iff at least `k + 1` coordinates of `u` satisfy `r ≤ u s`. -/
theorem le_sortDesc_iff {κ : Type*} [Fintype κ] (u : κ → ℝ) (k : Fin (Fintype.card κ))
    (r : ℝ) :
    r ≤ sortDesc u k ↔ k.val + 1 ≤ countGe u r := by
  dsimp only [countGe]
  set P := (Finset.univ : Finset κ).powersetCard (k.val + 1)
  have hPne : P.attach.Nonempty := Finset.attach_nonempty_iff.2 (powersetCard_univ_nonempty_aux k)
  constructor
  · intro hr
    obtain ⟨T, -, hTeq⟩ := Finset.exists_mem_eq_sup' hPne
      fun T => T.val.inf' (mem_powersetCard_nonempty_aux T.property) u
    have hinf : r ≤ T.val.inf' (mem_powersetCard_nonempty_aux T.property) u := by
      simpa only [sortDesc, P, hTeq] using hr
    have hsub : T.val ⊆ Finset.univ.filter fun s => r ≤ u s := fun s hs =>
      Finset.mem_filter.2 ⟨Finset.mem_univ s, hinf.trans (Finset.inf'_le u hs)⟩
    have hcard : T.val.card = k.val + 1 := (Finset.mem_powersetCard.1 T.property).2
    simpa only [hcard] using Finset.card_le_card hsub
  · intro hle
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
    have hTP : T ∈ P := Finset.mem_powersetCard.2 ⟨Finset.subset_univ T, hTcard⟩
    have hinf : r ≤ T.inf' (mem_powersetCard_nonempty_aux hTP) u :=
      Finset.le_inf' (mem_powersetCard_nonempty_aux hTP) u fun s hs =>
        (Finset.mem_filter.1 (hTsub hs)).2
    have hmem : (⟨T, hTP⟩ : {T // T ∈ P}) ∈ P.attach := Finset.mem_attach P ⟨T, hTP⟩
    exact hinf.trans (Finset.le_sup' (fun S : {T // T ∈ P} => S.val.inf' _ u) hmem)

theorem sortDesc_lt_iff {κ : Type*} [Fintype κ] (u : κ → ℝ) (k : Fin (Fintype.card κ))
    (r : ℝ) :
    sortDesc u k < r ↔ countGe u r ≤ k.val := by
  rw [← not_le, le_sortDesc_iff, not_le, Nat.lt_succ_iff]

theorem sortDesc_antitone {κ : Type*} [Fintype κ] (u : κ → ℝ) : Antitone (sortDesc u) := by
  intro i j hij
  have hi : i.val + 1 ≤ countGe u (sortDesc u j) :=
    (Nat.succ_le_succ hij).trans ((le_sortDesc_iff u j (sortDesc u j)).1 le_rfl)
  exact (le_sortDesc_iff u i (sortDesc u j)).2 hi

theorem sortDesc_mem_range {κ : Type*} [Fintype κ] (u : κ → ℝ) (k : Fin (Fintype.card κ)) :
    ∃ s : κ, sortDesc u k = u s := by
  set P := (Finset.univ : Finset κ).powersetCard (k.val + 1)
  have hPne : P.attach.Nonempty := Finset.attach_nonempty_iff.2 (powersetCard_univ_nonempty_aux k)
  obtain ⟨T, -, hTeq⟩ :=
    Finset.exists_mem_eq_sup' hPne fun T => T.val.inf' (mem_powersetCard_nonempty_aux T.property) u
  obtain ⟨s, -, hseq⟩ := Finset.exists_mem_eq_inf' (mem_powersetCard_nonempty_aux T.property) u
  exact ⟨s, by dsimp only [sortDesc]; rw [hTeq, hseq]⟩

theorem sortDesc_comp_equiv {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (e : κ₁ ≃ κ₂)
    (u : κ₂ → ℝ) (k : Fin (Fintype.card κ₁)) :
    sortDesc (u ∘ e) k = sortDesc u (k.cast (Fintype.card_congr e)) := by
  classical
  have hcount (r : ℝ) : countGe (u ∘ e) r = countGe u r :=
    Finset.card_nbij' (fun s => e s) (fun s => e.symm s)
      (by intro s hs; simp_all) (by intro s hs; simp_all)
      (by intro s _; simp) (by intro s _; simp)
  exact eq_of_forall_le_iff fun r => by
    rw [le_sortDesc_iff, le_sortDesc_iff, Fin.val_cast, hcount r]

theorem sortDesc_scale_add {κ : Type*} [Fintype κ] (u : κ → ℝ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (k : Fin (Fintype.card κ)) :
    sortDesc (fun s => a * u s + b) k = a * sortDesc u k + b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · refine eq_of_forall_le_iff fun r => ?_
    simp only [zero_mul, zero_add, le_sortDesc_iff, countGe]
    by_cases hr : r ≤ b
    · simp [hr, Nat.succ_le_of_lt k.isLt]
    · simp [hr]
  · refine eq_of_forall_le_iff fun r => ?_
    have hiff (s : ℝ) : r ≤ a * s + b ↔ (r - b) / a ≤ s := by
      rw [div_le_iff₀ ha_pos, sub_le_iff_le_add, mul_comm]
    have hcnt : countGe (fun s => a * u s + b) r = countGe u ((r - b) / a) := by
      simp only [countGe, hiff]
    rw [le_sortDesc_iff, hcnt, ← le_sortDesc_iff, hiff]

private theorem le_sortDesc_zero {κ : Type*} [Fintype κ] [Nonempty κ] (u : κ → ℝ) (s : κ) :
    u s ≤ sortDesc u ⟨0, Fintype.card_pos⟩ := by
  rw [le_sortDesc_iff, countGe]
  exact Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ s, le_rfl⟩⟩

private theorem sortDesc_zero_le_iff {κ : Type*} [Fintype κ] [Nonempty κ] (u : κ → ℝ) (r : ℝ) :
    sortDesc u ⟨0, Fintype.card_pos⟩ ≤ r ↔ ∀ s, u s ≤ r :=
  ⟨fun h s => (le_sortDesc_zero u s).trans h, fun h => by
    obtain ⟨s, hs⟩ := sortDesc_mem_range u ⟨0, Fintype.card_pos⟩
    exact hs ▸ h s⟩

private theorem lex_lt_of_zero_lt {m : ℕ} (hm : 0 < m) {u v : Fin m → ℝ}
    (h : u ⟨0, hm⟩ < v ⟨0, hm⟩) : toLex u < toLex v :=
  ⟨⟨0, hm⟩, fun _ hj => absurd hj (Nat.not_lt_zero _), h⟩

private theorem card_filter_le_sortDesc {κ : Type*} [Fintype κ] (u : κ → ℝ) (r : ℝ) :
    (Finset.univ.filter fun k : Fin (Fintype.card κ) => r ≤ sortDesc u k).card =
      countGe u r := by
  have hfilt : (Finset.univ.filter fun k : Fin (Fintype.card κ) => r ≤ sortDesc u k) =
      Finset.univ.filter fun k : Fin (Fintype.card κ) => k.val < countGe u r :=
    Finset.filter_congr fun k _ => by rw [le_sortDesc_iff, Nat.succ_le_iff]
  rw [hfilt]
  refine (Finset.card_bij (t := Finset.range (countGe u r)) (fun k _ => k.val)
    (fun k hk => Finset.mem_range.2 (Finset.mem_filter.1 hk).2)
    (fun _ _ _ _ h => Fin.ext h)
    fun i hi => ⟨⟨i, (Finset.mem_range.1 hi).trans_le (countGe_le_card u r)⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hi⟩, rfl⟩).trans
    (Finset.card_range _)

private theorem card_filter_lt_sortDesc {κ : Type*} [Fintype κ] (u : κ → ℝ) (r : ℝ) :
    (Finset.univ.filter fun k : Fin (Fintype.card κ) => r < sortDesc u k).card =
      (Finset.univ.filter fun s : κ => r < u s).card := by
  set S_lt := Finset.univ.filter fun s : κ => r < u s
  by_cases hne : S_lt.Nonempty
  · set b := S_lt.inf' hne u
    have hrb : r < b := by
      obtain ⟨s, hsS, hseq⟩ := Finset.exists_mem_eq_inf' hne u
      dsimp only [b]
      rw [hseq]
      exact (Finset.mem_filter.1 hsS).2
    have hlt_iff : ∀ y, (∃ s, y = u s) → (r < y ↔ b ≤ y) := by
      rintro y ⟨s, rfl⟩
      refine ⟨fun hy => Finset.inf'_le u (Finset.mem_filter.2 ⟨Finset.mem_univ s, hy⟩),
        fun hb => hrb.trans_le hb⟩
    have hfilt_k : (Finset.univ.filter fun k => r < sortDesc u k) =
        Finset.univ.filter fun k => b ≤ sortDesc u k := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlt_iff (sortDesc u k) (sortDesc_mem_range u k)
    have hfilt_s : S_lt = Finset.univ.filter fun s => b ≤ u s := by
      ext s
      simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlt_iff (u s) ⟨s, rfl⟩
    rw [hfilt_k, hfilt_s, card_filter_le_sortDesc, countGe]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro k _ hk
    obtain ⟨s, hs⟩ := sortDesc_mem_range u k
    exact hne ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ s, hs ▸ hk⟩⟩

private theorem card_filter_eq_add_lt {ι : Type*} [Fintype ι] (g : ι → ℝ) (a : ℝ) :
    (Finset.univ.filter fun i => g i = a).card +
      (Finset.univ.filter fun i => a < g i).card =
      (Finset.univ.filter fun i => a ≤ g i).card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [eq_comm]
    exact le_iff_eq_or_lt.symm
  · exact Finset.disjoint_filter.2 fun _ _ heq hlt => hlt.ne heq.symm

/-- `List.ofFn (sortDesc u)` is a permutation of `(Finset.univ : Finset κ).toList.map u`. -/
theorem sortDesc_perm_list {κ : Type*} [Fintype κ] (u : κ → ℝ) :
    (List.ofFn (sortDesc u)).Perm ((Finset.univ : Finset κ).toList.map u) := by
  classical
  have hcard_eq : ∀ a : ℝ,
      (Finset.univ.filter fun k : Fin (Fintype.card κ) => sortDesc u k = a).card =
        (Finset.univ.filter fun s : κ => u s = a).card := by
    intro a
    have h1 := card_filter_eq_add_lt (sortDesc u) a
    have h2 := card_filter_eq_add_lt u a
    rw [card_filter_le_sortDesc, card_filter_lt_sortDesc, countGe] at h1
    omega
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_eq_countP, List.countP_ofFn, List.countP_map, beq_iff_eq]
  have hcount := (Finset.nodup_toList (Finset.univ : Finset κ)).card_eq_countP
    (P := fun s => u s = a)
  rw [Finset.toList_toFinset] at hcount
  rw [hcard_eq a, hcount]
  exact List.countP_congr fun _ _ => by simp

/-- Threshold characterization of lexicographic strict inequality between sorted tuples
`sortDesc u` and `sortDesc v`: `sortDesc u` is lexicographically strictly smaller iff at the
highest threshold `r` where their upper-tail counts differ, `u` has strictly fewer entries `≥ r`. -/
theorem sortDesc_lex_lt_iff_countGe {κ : Type*} [Fintype κ] (u v : κ → ℝ) :
    toLex (sortDesc u) < toLex (sortDesc v) ↔
      ∃ r : ℝ, countGe u r < countGe v r ∧ ∀ t : ℝ, r < t → countGe u t = countGe v t := by
  constructor
  · rintro ⟨k, hk_eq, hk_lt⟩
    change sortDesc u k < sortDesc v k at hk_lt
    have hk_eq' (j : Fin (Fintype.card κ)) (hjk : j < k) : sortDesc u j = sortDesc v j :=
      hk_eq j hjk
    refine ⟨sortDesc v k, ?_, fun t ht => ?_⟩
    · have h1 := (sortDesc_lt_iff u k (sortDesc v k)).1 hk_lt
      have h2 := (le_sortDesc_iff v k (sortDesc v k)).1 le_rfl
      omega
    · rw [← card_filter_le_sortDesc u t, ← card_filter_le_sortDesc v t]
      refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
      rcases lt_or_ge j k with hjk | hkj
      · rw [hk_eq' j hjk]
      · exact iff_of_false (not_le.2 ((sortDesc_antitone u hkj).trans_lt (hk_lt.trans ht)))
          (not_le.2 ((sortDesc_antitone v hkj).trans_lt ht))
  · rintro ⟨r, hlt, heqt⟩
    let k : Fin (Fintype.card κ) := ⟨countGe u r, lt_of_lt_of_le hlt (countGe_le_card v r)⟩
    refine ⟨k, fun j hj => ?_,
      ((sortDesc_lt_iff u k r).2 le_rfl).trans_le ((le_sortDesc_iff v k r).2 hlt)⟩
    change sortDesc u j = sortDesc v j
    refine eq_of_forall_le_iff fun t => ?_
    rw [le_sortDesc_iff, le_sortDesc_iff]
    rcases lt_or_ge r t with hrt | htr
    · rw [heqt t hrt]
    · exact iff_of_true ((Nat.succ_le_of_lt hj).trans (countGe_mono u htr))
        ((Nat.succ_le_of_lt (lt_trans hj hlt)).trans (countGe_mono v htr))

private theorem sortDesc_lex_lt_of_countGe_lt {κ : Type*} [Fintype κ] {u v : κ → ℝ} (r₀ : ℝ)
    (hlt : countGe u r₀ < countGe v r₀) (hle : ∀ t : ℝ, r₀ ≤ t → countGe u t ≤ countGe v t) :
    toLex (sortDesc u) < toLex (sortDesc v) := by
  classical
  have hk_lt : countGe u r₀ < Fintype.card κ := lt_of_lt_of_le hlt (countGe_le_card v r₀)
  let k : Fin (Fintype.card κ) := ⟨countGe u r₀, hk_lt⟩
  have hr₀_v : r₀ ≤ sortDesc v k := (le_sortDesc_iff v k r₀).2 hlt
  have hlt_k : sortDesc u k < sortDesc v k :=
    ((sortDesc_lt_iff u k r₀).2 le_rfl).trans_le hr₀_v
  have hle_top : ∀ j : Fin (Fintype.card κ), j ≤ k → sortDesc u j ≤ sortDesc v j := by
    intro j hj
    by_contra! hgt
    have hu : j.val + 1 ≤ countGe u (sortDesc u j) := (le_sortDesc_iff u j _).1 le_rfl
    have hv : countGe v (sortDesc u j) ≤ j.val := (sortDesc_lt_iff v j _).1 hgt
    have hge := hle (sortDesc u j) ((hr₀_v.trans (sortDesc_antitone v hj)).trans hgt.le)
    omega
  let diff : Finset (Fin (Fintype.card κ)) :=
    Finset.univ.filter fun j => sortDesc u j ≠ sortDesc v j
  have hdiff_ne : diff.Nonempty := ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hlt_k.ne⟩⟩
  let j₀ := diff.min' hdiff_ne
  have hj₀_mem : j₀ ∈ diff := Finset.min'_mem diff hdiff_ne
  have hj₀_le_k : j₀ ≤ k :=
    Finset.min'_le diff k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hlt_k.ne⟩)
  refine ⟨j₀, fun i hi => ?_, lt_of_le_of_ne (hle_top j₀ hj₀_le_k) (Finset.mem_filter.1 hj₀_mem).2⟩
  by_contra hne_i
  exact absurd (Finset.min'_le diff i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne_i⟩))
    (not_le.2 hi)

private theorem sortDesc_lex_lt_of_tail_pres {κ : Type*} [Fintype κ] {u' u : κ → ℝ} (r₀ : ℝ)
    (hpres : ∀ t : ℝ, r₀ ≤ t → ∀ s : κ, t ≤ u' s → t ≤ u s)
    {s₀ : κ} (hge : r₀ ≤ u s₀) (hlt : u' s₀ < r₀) :
    toLex (sortDesc u') < toLex (sortDesc u) := by
  refine sortDesc_lex_lt_of_countGe_lt r₀ ?_ fun t ht => ?_
  · simp only [countGe]
    refine Finset.card_lt_card ⟨fun s hs =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hpres r₀ le_rfl s (Finset.mem_filter.1 hs).2⟩,
      fun hsub => absurd (Finset.mem_filter.1
        (hsub (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩))).2 (not_le.2 hlt)⟩
  · simp only [countGe]
    exact Finset.card_le_card fun s hs =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hpres t ht s (Finset.mem_filter.1 hs).2⟩

/-- **Schmeidler's midpoint descent lemma** ([Schmeidler1969]): if `u, v : κ → ℝ` are distinct
vectors with identical descendingly sorted tuples `sortDesc u = sortDesc v`, then their midpoint
`(u + v) / 2` has a lexicographically strictly smaller `sortDesc`. -/
theorem sortDesc_midpoint_lt_of_ne {κ : Type*} [Fintype κ] {u v : κ → ℝ}
    (heq : sortDesc u = sortDesc v) (hne : u ≠ v) :
    toLex (sortDesc fun s => (u s + v s) / 2) < toLex (sortDesc u) := by
  classical
  set D := Finset.univ.filter fun s : κ => u s ≠ v s
  have hD : D.Nonempty :=
    let ⟨s, hs⟩ := Function.ne_iff.1 hne
    ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩⟩
  set M := D.sup' hD fun s => max (u s) (v s)
  have hD_le (s : κ) (hs : u s ≠ v s) : max (u s) (v s) ≤ M :=
    Finset.le_sup' (fun t => max (u t) (v t)) (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩)
  obtain ⟨s₀, hs₀D, hs₀eq⟩ := Finset.exists_mem_eq_sup' hD fun s => max (u s) (v s)
  have hs₀ne : u s₀ ≠ v s₀ := (Finset.mem_filter.1 hs₀D).2
  have hmid (a b : κ → ℝ) (hmax : ∀ s, a s ≠ b s → max (a s) (b s) ≤ M)
      (ha : a s₀ ≠ b s₀) (haM : a s₀ = M) :
      toLex (sortDesc fun s => (a s + b s) / 2) < toLex (sortDesc a) := by
    have hlt (s : κ) (hs : a s ≠ b s) : (a s + b s) / 2 < M := by
      have hm := max_le_iff.1 (hmax s hs)
      rcases lt_or_gt_of_ne hs with h | h <;> linarith [hm.1, hm.2]
    refine sortDesc_lex_lt_of_tail_pres M (fun t ht s hts => ?_) haM.ge (hlt s₀ ha)
    exact if hs : a s = b s then by linarith else absurd (ht.trans hts) (not_le.2 (hlt s hs))
  rcases le_total (u s₀) (v s₀) with huv | hvu
  · simpa only [add_comm, heq] using
      hmid v u (fun s hs => by simpa only [max_comm] using hD_le s hs.symm)
        hs₀ne.symm (by simpa only [max_eq_right huv] using hs₀eq.symm)
  · exact hmid u v hD_le hs₀ne (by simpa only [max_eq_left hvu] using hs₀eq.symm)

theorem continuous_sortDesc {κ : Type*} [Fintype κ] (k : Fin (Fintype.card κ)) :
    Continuous fun u : κ → ℝ => sortDesc u k := by
  refine Continuous.finset_sup'_apply _ fun T _ => ?_
  exact Continuous.finset_inf'_apply _ fun s _ => continuous_apply s

private theorem exists_lexMin_of_continuous {X : Type*} [TopologicalSpace X] :
    ∀ (m : ℕ) (f : Fin m → X → ℝ), (∀ i, Continuous (f i)) →
      ∀ (K : Set X), K.Nonempty → IsCompact K →
        ∃ x ∈ K, ∀ y ∈ K, toLex (fun i => f i x) ≤ toLex (fun i => f i y)
  | 0, _, _, K, ⟨x₀, hx₀⟩, _ =>
    ⟨x₀, hx₀, fun _ _ => le_of_eq (congrArg toLex (funext fun i => i.elim0))⟩
  | m + 1, f, hf, K, hKne, hKcomp => by
    obtain ⟨x₀, hx₀K, hx₀min⟩ := hKcomp.exists_isMinOn hKne (hf 0).continuousOn
    set v₀ := f 0 x₀
    set K' := K ∩ {x | f 0 x ≤ v₀}
    have hK'ne : K'.Nonempty := ⟨x₀, hx₀K, show f 0 x₀ ≤ v₀ from le_rfl⟩
    have hK'comp : IsCompact K' := hKcomp.inter_right (isClosed_le (hf 0) continuous_const)
    obtain ⟨x, hxK', hxmin⟩ :=
      exists_lexMin_of_continuous m (fun i => f i.succ) (fun i => hf i.succ) K' hK'ne hK'comp
    refine ⟨x, hxK'.1, fun y hy => ?_⟩
    have hx_eq : f 0 x = v₀ := le_antisymm hxK'.2 (isMinOn_iff.1 hx₀min x hxK'.1)
    have hv₀_le_y : v₀ ≤ f 0 y := isMinOn_iff.1 hx₀min y hy
    rcases lt_or_eq_of_le (hx_eq ▸ hv₀_le_y) with hlt | heq
    · exact le_of_lt (lex_lt_of_zero_lt (Nat.succ_pos m) hlt)
    · have hyK' : y ∈ K' := ⟨hy, show f 0 y ≤ v₀ from by linarith⟩
      have hsucc := hxmin y hyK'
      rcases eq_or_lt_of_le hsucc with heq_succ | hlt_succ
      · refine le_of_eq (congrArg toLex (funext fun i => Fin.cases heq (fun j => ?_) i))
        exact congr_fun (congrArg ofLex heq_succ) j
      · obtain ⟨j, hj_eq, hj_lt⟩ := hlt_succ
        refine le_of_lt ⟨j.succ, fun i hi => ?_, hj_lt⟩
        cases i using Fin.cases with
        | zero => exact heq
        | succ k => exact hj_eq k (Fin.succ_lt_succ_iff.1 hi)

end OrderStatistics

namespace CooperativeGame

variable {A : Type*}

/-! ## Symmetries, affine rescaling, and dummy players on `CooperativeGame` -/

/-- Pushforward of a cooperative game along a permutation `π` of the agents: coalition `S`
receives the value of its preimage `S.map π.symm.toEmbedding`. -/
@[expose] def perm (π : Equiv.Perm A) (G : CooperativeGame A) : CooperativeGame A where
  val S := G.val (S.map π.symm.toEmbedding)
  val_empty := by simp

@[simp]
theorem perm_val (π : Equiv.Perm A) (G : CooperativeGame A) (S : Finset A) :
    (G.perm π).val S = G.val (S.map π.symm.toEmbedding) :=
  rfl

/-- Positive affine strategic equivalence rescaling
`(G.mapAffine a b).val S = a * G.val S + ∑ i ∈ S, b i` ([Schmeidler1969]; S-equivalence). -/
@[expose] def mapAffine (G : CooperativeGame A) (a : ℝ) (b : A → ℝ) : CooperativeGame A where
  val S := a * G.val S + ∑ i ∈ S, b i
  val_empty := by simp

@[simp]
theorem mapAffine_val (G : CooperativeGame A) (a : ℝ) (b : A → ℝ) (S : Finset A) :
    (G.mapAffine a b).val S = a * G.val S + ∑ i ∈ S, b i :=
  rfl

/-- Two agents `i, j` are **symmetric** in `G` if adding either one to any coalition avoiding both
produces the same value. -/
@[expose] def AreSymmetric [DecidableEq A] (G : CooperativeGame A) (i j : A) : Prop :=
  ∀ S : Finset A, i ∉ S → j ∉ S → G.val (insert i S) = G.val (insert j S)

/-- Agent `i` is a **dummy agent** in `G` if `G.val (insert i S) = G.val S` whenever `i ∉ S`. -/
@[expose] def IsDummyAgent [DecidableEq A] (G : CooperativeGame A) (i : A) : Prop :=
  ∀ S : Finset A, i ∉ S → G.val (insert i S) = G.val S

theorem IsDummyAgent.val_singleton [DecidableEq A] {G : CooperativeGame A} {i : A}
    (hd : G.IsDummyAgent i) : G.val {i} = 0 := by
  simpa using hd ∅ (Finset.notMem_empty i)

theorem AreSymmetric.perm_swap_eq [DecidableEq A] {G : CooperativeGame A} {i j : A}
    (hsym : G.AreSymmetric i j) : G.perm (Equiv.swap i j) = G := by
  ext S
  exact apply_map_swap_eq hsym S

/-! ## Excesses, preimputations, and imputations -/

/-- **Coalition excess** `e(S, x) := G.val S - ∑ i ∈ S, x i` measuring the dissatisfaction of
coalition `S` at payoff allocation `x` ([Schmeidler1969]). -/
@[expose] def excess (G : CooperativeGame A) (S : Finset A) (x : A → ℝ) : ℝ :=
  G.val S - ∑ i ∈ S, x i

@[simp]
theorem excess_empty (G : CooperativeGame A) (x : A → ℝ) : G.excess ∅ x = 0 := by
  simp [excess]

theorem excess_midpoint (G : CooperativeGame A) (S : Finset A) (x y : A → ℝ) :
    G.excess S ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = (G.excess S x + G.excess S y) / 2 := by
  sum_ring [excess, Pi.add_apply, Pi.smul_apply]

theorem inCore_iff_excess [Fintype A] (G : CooperativeGame A) (x : A → ℝ) :
    G.InCore x ↔ (∑ i : A, x i = G.val Finset.univ) ∧ ∀ S : Finset A, G.excess S x ≤ 0 := by
  simp only [InCore, excess, sub_nonpos]

/-- The finite set of nonempty proper coalitions `∅ ⊂neq S ⊂neq Finset.univ`. -/
@[expose] def properNonemptyCoalitions (A : Type*) [Fintype A] [DecidableEq A] :
    Finset (Finset A) :=
  Finset.univ.filter fun S : Finset A => S.Nonempty ∧ S ≠ Finset.univ

theorem mem_properNonemptyCoalitions [Fintype A] [DecidableEq A] {S : Finset A} :
    S ∈ properNonemptyCoalitions A ↔ S.Nonempty ∧ S ≠ Finset.univ := by
  simp [properNonemptyCoalitions]

theorem singleton_mem_properNonemptyCoalitions [Fintype A] [DecidableEq A]
    (hA : 2 ≤ Fintype.card A) (i : A) :
    ({i} : Finset A) ∈ properNonemptyCoalitions A := by
  rw [mem_properNonemptyCoalitions]
  refine ⟨Finset.singleton_nonempty i, fun heq => ?_⟩
  have hc : (Finset.univ : Finset A).card = 1 := by rw [← heq, Finset.card_singleton]
  rw [Finset.card_univ] at hc
  omega

/-- Descendingly sorted vector of all `2 ^ |A|` coalition excesses at allocation `x`. -/
@[expose] noncomputable def sortExcess [Fintype A] (G : CooperativeGame A) (x : A → ℝ) :
    Fin (Fintype.card (Finset A)) → ℝ :=
  sortDesc fun S : Finset A => G.excess S x

/-- Descendingly sorted vector of excesses over proper nonempty coalitions `S ⊊ univ`. -/
@[expose] noncomputable def sortProperExcess [Fintype A] [DecidableEq A]
    (G : CooperativeGame A) (x : A → ℝ) :
    Fin (Fintype.card {S : Finset A // S ∈ properNonemptyCoalitions A}) → ℝ :=
  sortDesc fun S : {S : Finset A // S ∈ properNonemptyCoalitions A} => G.excess S.val x

/-- Set of **preimputations** (efficient payoff vectors) `∑ i, x i = G.val univ`. -/
@[expose] def preimputations [Fintype A] (G : CooperativeGame A) : Set (A → ℝ) :=
  {x : A → ℝ | ∑ i : A, x i = G.val Finset.univ}

/-- Set of **imputations** (efficient and individually rational payoff vectors). -/
@[expose] def imputations [Fintype A] (G : CooperativeGame A) : Set (A → ℝ) :=
  {x : A → ℝ | ∑ i : A, x i = G.val Finset.univ ∧ ∀ i : A, G.val {i} ≤ x i}

private def cappedPreimputations [Fintype A] (G : CooperativeGame A) (lb : A → ℝ) :
    Set (A → ℝ) :=
  {x : A → ℝ | ∑ i : A, x i = G.val Finset.univ ∧ ∀ i : A, lb i ≤ x i}

theorem preimputations_nonempty [Fintype A] (G : CooperativeGame A) :
    G.preimputations.Nonempty := by
  by_cases hA : Nonempty A
  · let a₀ := Classical.arbitrary A
    classical
    refine ⟨fun i => if i = a₀ then G.val Finset.univ else 0, ?_⟩
    simp [preimputations]
  · have : IsEmpty A := not_nonempty_iff.1 hA
    refine ⟨fun _ => 0, ?_⟩
    simp [preimputations, Finset.univ_eq_empty]

theorem nonempty_imputations_iff [Fintype A] (G : CooperativeGame A) :
    G.imputations.Nonempty ↔ ∑ i : A, G.val {i} ≤ G.val Finset.univ := by
  constructor
  · rintro ⟨x, hsum, hir⟩
    rw [← hsum]
    exact Finset.sum_le_sum fun i _ => hir i
  · intro hle
    by_cases hA : Fintype.card A = 0
    · have : IsEmpty A := Fintype.card_eq_zero_iff.1 hA
      exact ⟨fun _ => 0, by simp [Finset.univ_eq_empty], fun i => IsEmpty.elim ‹_› i⟩
    · have hpos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Nat.pos_of_ne_zero hA)
      let slack := (G.val Finset.univ - ∑ j : A, G.val {j}) / (Fintype.card A : ℝ)
      have hslack : 0 ≤ slack := div_nonneg (sub_nonneg.2 hle) hpos.le
      refine ⟨fun i => G.val {i} + slack, ?_, fun i => le_add_of_nonneg_right hslack⟩
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [slack]
      field_simp [hpos.ne']
      ring

theorem core_subset_imputations [Fintype A] (G : CooperativeGame A) {x : A → ℝ}
    (hx : G.InCore x) : x ∈ G.imputations :=
  ⟨hx.1, fun i => by simpa using hx.2 {i}⟩

private theorem isCompact_cappedPreimputations [Fintype A]
    (G : CooperativeGame A) (lb : A → ℝ) :
    IsCompact (G.cappedPreimputations lb) := by
  classical
  let ub : A → ℝ := fun i => G.val Finset.univ - ∑ j ∈ Finset.univ.erase i, lb j
  have hbox : IsCompact (Set.univ.pi fun i : A => Set.Icc (lb i) (ub i)) :=
    isCompact_univ_pi fun i => ConditionallyCompleteLinearOrder.isCompact_Icc (lb i) (ub i)
  have hclosed : IsClosed (G.cappedPreimputations lb) := by
    have hlb : IsClosed {x : A → ℝ | ∀ i, lb i ≤ x i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
      continuous_const).inter hlb
  refine hbox.of_isClosed_subset hclosed fun x hx i _ => ⟨hx.2 i, ?_⟩
  have hsplit : x i + ∑ j ∈ Finset.univ.erase i, x j = G.val Finset.univ := by
    simpa only [Finset.add_sum_erase _ _ (Finset.mem_univ i)] using hx.1
  have hsum_lb : ∑ j ∈ Finset.univ.erase i, lb j ≤ ∑ j ∈ Finset.univ.erase i, x j :=
    Finset.sum_le_sum fun j _ => hx.2 j
  dsimp only [ub]
  linarith

theorem convex_preimputations [Fintype A] (G : CooperativeGame A) : Convex ℝ G.preimputations := by
  intro x hx y hy a b _ _ hab
  rw [preimputations, Set.mem_ofPred_eq, show G.val Finset.univ = a * ∑ i, x i + b * ∑ i, y i by
    rw [show ∑ i, x i = G.val Finset.univ from hx, show ∑ i, y i = G.val Finset.univ from hy,
      ← add_mul, hab, one_mul]]
  sum_ring [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private theorem convex_cappedPreimputations [Fintype A] (G : CooperativeGame A) (lb : A → ℝ) :
    Convex ℝ (G.cappedPreimputations lb) := by
  have heq : G.cappedPreimputations lb = G.preimputations ∩ Set.univ.pi fun i => Set.Ici (lb i) :=
    Set.ext fun _ => by simp [cappedPreimputations, preimputations, Pi.le_def]
  rw [heq]
  exact G.convex_preimputations.inter (convex_pi fun i _ => convex_Ici (lb i))

theorem isCompact_imputations [Fintype A] (G : CooperativeGame A) : IsCompact G.imputations := by
  classical
  exact G.isCompact_cappedPreimputations _

theorem convex_imputations [Fintype A] (G : CooperativeGame A) : Convex ℝ G.imputations :=
  G.convex_cappedPreimputations _

/-! ### Equivalence of full-coalition and proper-nonempty-coalition comparisons -/

theorem excess_univ_of_mem_preimputations [Fintype A] {G : CooperativeGame A} {x : A → ℝ}
    (hx : x ∈ G.preimputations) : G.excess Finset.univ x = 0 := by
  have hx' : ∑ i : A, x i = G.val Finset.univ := hx
  simp only [excess, hx', sub_self]

private theorem countGe_all_eq_proper [Fintype A] [DecidableEq A] (G : CooperativeGame A)
    {z : A → ℝ} (hz : z ∈ G.preimputations) (r : ℝ) :
    countGe (fun S : Finset A => G.excess S z) r =
      countGe (fun S : {S : Finset A // S ∈ properNonemptyCoalitions A} => G.excess S.val z) r +
        (Finset.univ.filter fun S : Finset A =>
          ¬ (S.Nonempty ∧ S ≠ Finset.univ) ∧ r ≤ 0).card := by
  have hzero : ∀ S : Finset A, ¬ (S.Nonempty ∧ S ≠ Finset.univ) → G.excess S z = 0 := by
    intro S hP
    by_cases hne : S.Nonempty
    · have hu : S = Finset.univ := not_not.1 fun hn => hP ⟨hne, hn⟩
      rw [hu, excess_univ_of_mem_preimputations hz]
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, excess_empty]
  have hsplit : (Finset.univ.filter fun S : Finset A => r ≤ G.excess S z) =
      (Finset.univ.filter fun S : Finset A =>
        (S.Nonempty ∧ S ≠ Finset.univ) ∧ r ≤ G.excess S z) ∪
      (Finset.univ.filter fun S : Finset A => ¬ (S.Nonempty ∧ S ≠ Finset.univ) ∧ r ≤ 0) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    by_cases hP : S.Nonempty ∧ S ≠ Finset.univ
    · tauto
    · rw [hzero S hP]; tauto
  have hdisj : Disjoint
      (Finset.univ.filter fun S : Finset A => (S.Nonempty ∧ S ≠ Finset.univ) ∧ r ≤ G.excess S z)
      (Finset.univ.filter fun S : Finset A => ¬ (S.Nonempty ∧ S ≠ Finset.univ) ∧ r ≤ 0) :=
    Finset.disjoint_filter.2 fun _ _ h1 h2 => h2.1 h1.1
  have hbij : (Finset.univ.filter fun S : Finset A =>
        (S.Nonempty ∧ S ≠ Finset.univ) ∧ r ≤ G.excess S z).card =
      countGe (fun S : {S : Finset A // S ∈ properNonemptyCoalitions A} => G.excess S.val z) r := by
    simp only [countGe]
    exact Finset.card_bij
      (fun S hS => ⟨S, mem_properNonemptyCoalitions.2 (Finset.mem_filter.1 hS).2.1⟩)
      (fun S hS => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hS).2.2⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h) fun S hS => ⟨S.val, Finset.mem_filter.2
        ⟨Finset.mem_univ _, mem_properNonemptyCoalitions.1 S.property,
          (Finset.mem_filter.1 hS).2⟩, rfl⟩
  rw [countGe, hsplit, Finset.card_union_of_disjoint hdisj, hbij]

theorem sortExcess_lex_lt_iff_proper [Fintype A] [DecidableEq A] (G : CooperativeGame A)
    {x y : A → ℝ} (hx : x ∈ G.preimputations) (hy : y ∈ G.preimputations) :
    toLex (G.sortExcess x) < toLex (G.sortExcess y) ↔
      toLex (G.sortProperExcess x) < toLex (G.sortProperExcess y) := by
  have hcx := countGe_all_eq_proper G hx
  have hcy := countGe_all_eq_proper G hy
  simp only [sortExcess, sortProperExcess, sortDesc_lex_lt_iff_countGe]
  constructor <;> rintro ⟨r, hlt, heq⟩
  all_goals
    refine ⟨r, ?_, fun t ht => ?_⟩
    · have := hcx r
      have := hcy r
      omega
    · have := hcx t
      have := hcy t
      have := heq t ht
      omega

theorem sortExcess_lex_le_iff_proper [Fintype A] [DecidableEq A] (G : CooperativeGame A)
    {x y : A → ℝ} (hx : x ∈ G.preimputations) (hy : y ∈ G.preimputations) :
    toLex (G.sortExcess x) ≤ toLex (G.sortExcess y) ↔
      toLex (G.sortProperExcess x) ≤ toLex (G.sortProperExcess y) := by
  rw [← not_lt, ← not_lt]
  exact not_congr (G.sortExcess_lex_lt_iff_proper hy hx)

/-! ## Schmeidler's existence and uniqueness theorems -/

section Schmeidler

private theorem lex_zero_le_of_le {m : ℕ} (hm : 0 < m) {u v : Fin m → ℝ}
    (hle : toLex u ≤ toLex v) : u ⟨0, hm⟩ ≤ v ⟨0, hm⟩ := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact le_of_eq (congr_fun (congrArg ofLex heq) _)
  · obtain ⟨k, hk_eq, hk_lt⟩ := hlt
    by_cases hk0 : k.val = 0
    · have hk : k = ⟨0, hm⟩ := Fin.ext hk0
      exact hk ▸ hk_lt.le
    · have hkpos : (⟨0, hm⟩ : Fin m) < k := Fin.mk_lt_mk.2 (Nat.pos_of_ne_zero hk0)
      exact le_of_eq (hk_eq ⟨0, hm⟩ hkpos)

private theorem inCore_of_lex_le_core [Fintype A] {G : CooperativeGame A} {x y : A → ℝ}
    (hx_pre : x ∈ G.preimputations) (hy : G.InCore y)
    (hle : toLex (G.sortExcess x) ≤ toLex (G.sortExcess y)) : G.InCore x := by
  have hy0 : G.sortExcess y ⟨0, Fintype.card_pos⟩ ≤ 0 :=
    (sortDesc_zero_le_iff _ 0).2 ((G.inCore_iff_excess y).1 hy).2
  exact (G.inCore_iff_excess x).2
    ⟨hx_pre, (sortDesc_zero_le_iff _ 0).1 ((lex_zero_le_of_le Fintype.card_pos hle).trans hy0)⟩

/-- `x` is a lexicographic excess minimizer of `G` over the payoff set `K` ([Schmeidler1969]). -/
@[expose] def IsLexMinimizerOn [Fintype A] (G : CooperativeGame A) (K : Set (A → ℝ))
    (x : A → ℝ) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, toLex (G.sortExcess x) ≤ toLex (G.sortExcess y)

/-- **Schmeidler's existence theorem** ([Schmeidler1969]): every nonempty compact payoff
set `K ⊆ (A → ℝ)` contains at least one lexicographic excess minimizer. -/
theorem exists_isLexMinimizerOn_of_isCompact [Fintype A] (G : CooperativeGame A)
    {K : Set (A → ℝ)} (hKne : K.Nonempty) (hKcomp : IsCompact K) :
    ∃ x : A → ℝ, G.IsLexMinimizerOn K x := by
  have hf : ∀ k : Fin (Fintype.card (Finset A)), Continuous fun x : A → ℝ => G.sortExcess x k := by
    intro k
    refine (continuous_sortDesc k).comp (continuous_pi fun S => ?_)
    exact continuous_const.sub (continuous_finsetSum S fun i _ => continuous_apply i)
  exact exists_lexMin_of_continuous (Fintype.card (Finset A))
    (fun k x => G.sortExcess x k) hf K hKne hKcomp

/-- **Schmeidler's uniqueness theorem** ([Schmeidler1969]): every convex payoff set `K`
has at most one lexicographic excess minimizer. -/
theorem unique_isLexMinimizerOn_of_convex [Fintype A] (G : CooperativeGame A) {K : Set (A → ℝ)}
    (hKconv : Convex ℝ K) {x y : A → ℝ}
    (hx : G.IsLexMinimizerOn K x) (hy : G.IsLexMinimizerOn K y) : x = y := by
  classical
  have hlex : G.sortExcess x = G.sortExcess y := by
    rcases eq_or_lt_of_le (hx.2 y hy.1) with heq | hlt
    · exact congrArg ofLex heq
    · exact absurd hlt (not_lt_of_ge (hy.2 x hx.1))
  by_contra hxy
  have hex_ne : (fun S : Finset A => G.excess S x) ≠ (fun S : Finset A => G.excess S y) :=
    fun heq => hxy <| funext fun i => by
      have hi := congrFun heq {i}
      simp only [excess, Finset.sum_singleton] at hi
      linarith
  let m : A → ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hmK : m ∈ K := hKconv hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  have hlt : toLex (G.sortExcess m) < toLex (G.sortExcess x) := by
    have hex_m : (fun S : Finset A => G.excess S m) =
        fun S => (G.excess S x + G.excess S y) / 2 := funext fun S => G.excess_midpoint S x y
    simpa only [sortExcess, hex_m] using sortDesc_midpoint_lt_of_ne hlex hex_ne
  exact absurd hlt (not_lt_of_ge (hx.2 m hmK))

theorem existsUnique_isLexMinimizerOn [Fintype A] (G : CooperativeGame A) {K : Set (A → ℝ)}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconv : Convex ℝ K) :
    ∃! x : A → ℝ, G.IsLexMinimizerOn K x := by
  obtain ⟨x, hx⟩ := G.exists_isLexMinimizerOn_of_isCompact hKne hKcomp
  exact ⟨x, hx, fun y hy => (G.unique_isLexMinimizerOn_of_convex hKconv hx hy).symm⟩

/-- Predicate characterizing the **nucleolus** of `G`: lexicographic excess minimizer over
`G.imputations` ([Schmeidler1969]). -/
@[expose] def IsNucleolus [Fintype A] (G : CooperativeGame A) (x : A → ℝ) : Prop :=
  G.IsLexMinimizerOn G.imputations x

/-- Predicate characterizing the **prenucleolus** of `G`: lexicographic excess minimizer over
all preimputations `G.preimputations`. -/
@[expose] def IsPrenucleolus [Fintype A] (G : CooperativeGame A) (x : A → ℝ) : Prop :=
  G.IsLexMinimizerOn G.preimputations x

/-- **Existence and uniqueness of the nucleolus** ([Schmeidler1969]): whenever the imputation set
is nonempty (`∑ i, G.val {i} ≤ G.val Finset.univ`), `G` admits a unique nucleolus. -/
theorem existsUnique_nucleolus [Fintype A] (G : CooperativeGame A)
    (hle : ∑ i : A, G.val {i} ≤ G.val Finset.univ) :
    ∃! x : A → ℝ, G.IsNucleolus x :=
  G.existsUnique_isLexMinimizerOn ((G.nonempty_imputations_iff).2 hle)
    G.isCompact_imputations G.convex_imputations

/-- The **nucleolus** of a TU cooperative game `G` (returning `0` as a total junk value when the
imputation set is empty). -/
noncomputable def nucleolus [Fintype A] (G : CooperativeGame A) : A → ℝ :=
  if h : ∑ i : A, G.val {i} ≤ G.val Finset.univ then
    (G.existsUnique_nucleolus h).choose
  else 0

theorem nucleolus_isNucleolus [Fintype A] (G : CooperativeGame A)
    (hle : ∑ i : A, G.val {i} ≤ G.val Finset.univ) :
    G.IsNucleolus G.nucleolus := by
  simp only [nucleolus, hle, ↓reduceDIte]
  exact (G.existsUnique_nucleolus hle).choose_spec.1

theorem nucleolus_mem_imputations [Fintype A] (G : CooperativeGame A)
    (hle : ∑ i : A, G.val {i} ≤ G.val Finset.univ) :
    G.nucleolus ∈ G.imputations :=
  (G.nucleolus_isNucleolus hle).1

theorem isNucleolus_iff_eq_nucleolus [Fintype A] (G : CooperativeGame A)
    (hle : ∑ i : A, G.val {i} ≤ G.val Finset.univ) {x : A → ℝ} :
    G.IsNucleolus x ↔ x = G.nucleolus :=
  ⟨fun hx => G.unique_isLexMinimizerOn_of_convex G.convex_imputations hx
      (G.nucleolus_isNucleolus hle),
    fun hx => hx ▸ G.nucleolus_isNucleolus hle⟩

/-- **Core containment of the nucleolus** ([Schmeidler1969]): if `G` has a nonempty
core, its nucleolus lies in the core. -/
theorem IsNucleolus.inCore [Fintype A] {G : CooperativeGame A} {x : A → ℝ}
    (hx : G.IsNucleolus x) (hcore : G.NonemptyCore) : G.InCore x := by
  obtain ⟨y, hy⟩ := hcore
  exact inCore_of_lex_le_core hx.1.1 hy (hx.2 y (G.core_subset_imputations hy))

theorem nucleolus_inCore_of_nonemptyCore [Fintype A] (G : CooperativeGame A)
    (hcore : G.NonemptyCore) : G.InCore G.nucleolus := by
  obtain ⟨y, hy⟩ := hcore
  have hle : ∑ i : A, G.val {i} ≤ G.val Finset.univ :=
    ((G.nonempty_imputations_iff).1 ⟨y, G.core_subset_imputations hy⟩)
  exact (G.nucleolus_isNucleolus hle).inCore ⟨y, hy⟩

/-- **Existence and uniqueness of the prenucleolus** (unconditional over arbitrary TU games `G`):
restricting to a compact lower-bounded box around an arbitrary preimputation `x₀` yields a unique
lexicographic minimizer on all of `G.preimputations`. -/
theorem existsUnique_prenucleolus [Fintype A] (G : CooperativeGame A) :
    ∃! x : A → ℝ, G.IsPrenucleolus x := by
  classical
  obtain ⟨x₀, hx₀⟩ := G.preimputations_nonempty
  set M := (Finset.univ : Finset (Finset A)).sup' Finset.univ_nonempty fun S => G.excess S x₀
  set lb : A → ℝ := fun i => G.val {i} - M
  set K := G.cappedPreimputations lb
  have hx₀K : x₀ ∈ K := ⟨hx₀, fun i => by
    have hle : G.excess {i} x₀ ≤ M := Finset.le_sup' (fun S => G.excess S x₀) (Finset.mem_univ _)
    simp only [excess, Finset.sum_singleton] at hle
    dsimp only [lb]
    linarith⟩
  obtain ⟨x, hxK, hxmin⟩ :=
    G.exists_isLexMinimizerOn_of_isCompact ⟨x₀, hx₀K⟩ (G.isCompact_cappedPreimputations lb)
  have hx_pre : G.IsPrenucleolus x := ⟨hxK.1, fun y hy => by
    by_cases hyK : y ∈ K
    · exact hxmin y hyK
    · obtain ⟨i, hi_lt⟩ : ∃ i, y i < lb i := by
        by_contra! h
        exact hyK ⟨hy, h⟩
      have hM_lt_ex : M < G.excess {i} y := by
        simp only [excess, Finset.sum_singleton]
        dsimp only [lb] at hi_lt
        linarith
      have hx₀_le_M : G.sortExcess x₀ ⟨0, Fintype.card_pos⟩ ≤ M :=
        (sortDesc_zero_le_iff _ M).2 fun S =>
          Finset.le_sup' (fun S => G.excess S x₀) (Finset.mem_univ S)
      exact le_of_lt (lex_lt_of_zero_lt Fintype.card_pos
        ((lex_zero_le_of_le Fintype.card_pos (hxmin x₀ hx₀K)).trans_lt
          (hx₀_le_M.trans_lt
            (hM_lt_ex.trans_le (le_sortDesc_zero (fun S => G.excess S y) {i})))))⟩
  exact ⟨x, hx_pre, fun y hy =>
    (G.unique_isLexMinimizerOn_of_convex G.convex_preimputations hx_pre hy).symm⟩

/-- The unique **prenucleolus** of a TU cooperative game `G`. -/
noncomputable def prenucleolus [Fintype A] (G : CooperativeGame A) : A → ℝ :=
  G.existsUnique_prenucleolus.choose

theorem prenucleolus_isPrenucleolus [Fintype A] (G : CooperativeGame A) :
    G.IsPrenucleolus G.prenucleolus :=
  G.existsUnique_prenucleolus.choose_spec.1

theorem prenucleolus_mem_preimputations [Fintype A] (G : CooperativeGame A) :
    G.prenucleolus ∈ G.preimputations :=
  G.prenucleolus_isPrenucleolus.1

theorem isPrenucleolus_iff_eq_prenucleolus [Fintype A] (G : CooperativeGame A) {x : A → ℝ} :
    G.IsPrenucleolus x ↔ x = G.prenucleolus :=
  ⟨fun hx => G.unique_isLexMinimizerOn_of_convex G.convex_preimputations hx
    G.prenucleolus_isPrenucleolus,
    fun hx => hx ▸ G.prenucleolus_isPrenucleolus⟩

theorem prenucleolus_eq_nucleolus_of_mem_imputations [Fintype A] (G : CooperativeGame A)
    (hmem : G.prenucleolus ∈ G.imputations) :
    G.prenucleolus = G.nucleolus := by
  have hle : ∑ i : A, G.val {i} ≤ G.val Finset.univ :=
    (G.nonempty_imputations_iff).1 ⟨G.prenucleolus, hmem⟩
  refine (G.isNucleolus_iff_eq_nucleolus hle).1 ⟨hmem, fun y hy => ?_⟩
  exact G.prenucleolus_isPrenucleolus.2 y hy.1

theorem prenucleolus_eq_nucleolus_of_nonemptyCore [Fintype A] (G : CooperativeGame A)
    (hcore : G.NonemptyCore) :
    G.prenucleolus = G.nucleolus := by
  obtain ⟨y, hy⟩ := hcore
  have hp := G.prenucleolus_isPrenucleolus
  have hmem_core : G.InCore G.prenucleolus :=
    inCore_of_lex_le_core hp.1 hy (hp.2 y hy.1)
  exact G.prenucleolus_eq_nucleolus_of_mem_imputations (G.core_subset_imputations hmem_core)

end Schmeidler

/-! ## Kohlberg's balanced-collection theorem -/

section Kohlberg

open Filter Matrix Set
open scoped Topology

/-- A coalition family `ℬ : Finset (Finset A)` is **positively balanced** if there exist strictly
positive weights on `ℬ` (zero outside `ℬ`) whose incidence indicators sum to `1` on every agent
`j : A` ([Kohlberg1971]). -/
@[expose] def IsPositiveBalancedOn [Fintype A] [DecidableEq A]
    (ℬ : Finset (Finset A)) : Prop :=
  ∃ w : Finset A → ℝ, (∀ S ∈ ℬ, 0 < w S) ∧ (∀ S ∉ ℬ, w S = 0) ∧
    ∀ j : A, (∑ S with j ∈ S, w S) = 1

theorem IsPositiveBalancedOn.exists_isBalancedWeights [Fintype A] [DecidableEq A]
    {ℬ : Finset (Finset A)} (hℬ : IsPositiveBalancedOn (A := A) ℬ) :
    ∃ w : Finset A → ℝ, IsBalancedWeights w ∧ (∀ S ∈ ℬ, 0 < w S) ∧ ∀ S ∉ ℬ, w S = 0 := by
  obtain ⟨w, hw_pos, hw_zero, hw_sum⟩ := hℬ
  refine ⟨w, ⟨fun S => ?_, hw_sum⟩, hw_pos, hw_zero⟩
  by_cases hS : S ∈ ℬ
  · exact (hw_pos S hS).le
  · rw [hw_zero S hS]

/-- Imputation balancedness at `x` ([Kohlberg1971]): `ℬ` can be balanced using
strictly positive weights on `ℬ` together with nonnegative singleton multipliers `u j ≥ 0`
supported on agents where individual rationality `G.val {j} = x j` is tight. -/
@[expose] def IsImputationBalancedAt [Fintype A] [DecidableEq A]
    (G : CooperativeGame A) (x : A → ℝ) (ℬ : Finset (Finset A)) : Prop :=
  ∃ (w : Finset A → ℝ) (u : A → ℝ),
    (∀ S ∈ ℬ, 0 < w S) ∧ (∀ S ∉ ℬ, w S = 0) ∧
    (∀ j : A, 0 ≤ u j) ∧ (∀ j : A, G.val {j} < x j → u j = 0) ∧
    ∀ j : A, u j + (∑ S with j ∈ S, w S) = 1

/-- Proper nonempty coalitions whose excess at `x` is at least `t`. -/
@[expose] noncomputable def upperLevel [Fintype A] [DecidableEq A] (G : CooperativeGame A)
    (x : A → ℝ) (t : ℝ) : Finset (Finset A) :=
  (properNonemptyCoalitions A).filter fun S => t ≤ G.excess S x

/-- Excess along the ray `x + ε • d`. -/
private theorem excess_add_smul (G : CooperativeGame A) (S : Finset A) (x d : A → ℝ) (ε : ℝ) :
    G.excess S (x + ε • d) = G.excess S x - ε * ∑ j ∈ S, d j := by
  sum_ring [excess, Pi.add_apply, Pi.smul_apply]

private theorem add_smul_mem_preimputations [Fintype A] {G : CooperativeGame A} {x d : A → ℝ}
    (hx : x ∈ G.preimputations) (hd : ∑ j, d j = 0) (ε : ℝ) :
    x + ε • d ∈ G.preimputations := by
  simpa only [preimputations, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, hd, mul_zero, add_zero] using hx

/-- Farkas balanced-cover criterion for a coalition family `ℬ` containing at least one nonempty
coalition with tight-singleton index set `I`: if no zero-sum direction `d` nonnegative on `I` and on
every coalition sum in `ℬ` can have a strictly positive sum over `ℬ`, then `ℬ` admits strictly
positive weights `w` on `ℬ` and nonnegative `I`-supported singleton weights `u` covering every agent
to `1`. -/
private theorem exists_positive_balanced_of_forall_sum_nonpos [Fintype A] [DecidableEq A]
    (ℬ : Finset (Finset A)) (hℬ : ∃ S ∈ ℬ, S.Nonempty) (I : Finset A)
    (h_no_pos : ∀ d : A → ℝ, (∑ j : A, d j = 0) → (∀ j ∈ I, 0 ≤ d j) →
      (∀ S ∈ ℬ, 0 ≤ ∑ j ∈ S, d j) → ∑ S ∈ ℬ, ∑ j ∈ S, d j ≤ 0) :
    ∃ (w : Finset A → ℝ) (u : A → ℝ),
      (∀ S ∈ ℬ, 0 < w S) ∧ (∀ S ∉ ℬ, w S = 0) ∧
      (∀ j : A, 0 ≤ u j) ∧ (∀ j ∉ I, u j = 0) ∧
      ∀ j : A, u j + (∑ S with j ∈ S, w S) = 1 := by
  classical
  let Row := Unit ⊕ Unit ⊕ A ⊕ Finset A
  let M : Matrix Row A ℝ
    | .inl (), _ => 1
    | .inr (.inl ()), _ => -1
    | .inr (.inr (.inl j)), i => if j ∈ I ∧ i = j then -1 else 0
    | .inr (.inr (.inr S)), i => if S ∈ ℬ ∧ i ∈ S then -1 else 0
  let obj : A → ℝ := fun j => ∑ S ∈ ℬ, if j ∈ S then 1 else 0
  have hle_M : ∀ d : A → ℝ, M *ᵥ d ≤ 0 → obj ⬝ᵥ d ≤ 0 := fun d hd => by
    have hd_sum : ∑ j : A, d j = 0 := le_antisymm
      (by simpa [M, Matrix.mulVec, dotProduct] using hd (.inl ()))
      (neg_nonpos.1 (by
        simpa [M, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib] using hd (.inr (.inl ()))))
    have hd_I : ∀ j ∈ I, 0 ≤ d j := fun j hj => by
      simpa [M, Matrix.mulVec, dotProduct, hj] using hd (.inr (.inr (.inl j)))
    have hd_ℬ : ∀ S ∈ ℬ, 0 ≤ ∑ j ∈ S, d j := fun S hS => by
      simpa [M, Matrix.mulVec, dotProduct, hS, ite_mul, ← Finset.sum_filter,
        Finset.sum_neg_distrib, Finset.filter_mem_eq_inter] using hd (.inr (.inr (.inr S)))
    have hobj : obj ⬝ᵥ d = ∑ S ∈ ℬ, ∑ j ∈ S, d j := by
      simpa only [obj, dotProduct, Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
        Finset.univ_inter] using
        Finset.sum_comm (s := Finset.univ) (t := ℬ) (f := fun j S => if j ∈ S then d j else 0)
    exact hobj.symm ▸ h_no_pos d hd_sum hd_I hd_ℬ
  obtain ⟨y, hy0, hyM, -⟩ := Matrix.exists_dual_le_of_forall_le M 0 obj 0 ⟨0, by simp⟩ hle_M
  let c : ℝ := y (.inl ()) - y (.inr (.inl ()))
  let u : A → ℝ := fun j => if j ∈ I then y (.inr (.inr (.inl j))) else 0
  let w : Finset A → ℝ := fun S => if S ∈ ℬ then y (.inr (.inr (.inr S))) else 0
  have hu_nn (j : A) : 0 ≤ u j :=
    if h : j ∈ I then by simpa [u, h] using hy0 (.inr (.inr (.inl j))) else by simp [u, h]
  have hw_nn (S : Finset A) : 0 ≤ w S :=
    if h : S ∈ ℬ then by simpa [w, h] using hy0 (.inr (.inr (.inr S))) else by simp [w, h]
  have heq_row (j : A) : u j + (∑ S with j ∈ S, w S) + obj j = c := by
    have hyj := congrFun hyM j
    dsimp only [Row] at hyj
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, M,
      mul_one, mul_neg, mul_ite, mul_zero] at hyj
    have hsum_I : ∑ a : A, (if a ∈ I ∧ j = a then -y (.inr (.inr (.inl a))) else 0) = -u j := by
      by_cases hj : j ∈ I <;> simp [u, hj, and_comm, ite_and]
    have hsum_ℬ : ∑ S : Finset A, (if S ∈ ℬ ∧ j ∈ S then -y (.inr (.inr (.inr S))) else 0) =
        -(∑ S with j ∈ S, w S) := by
      rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun S _ => by
        by_cases hS : S ∈ ℬ <;> by_cases hj : j ∈ S <;> simp [w, hS, hj]
    rw [hsum_I, hsum_ℬ] at hyj
    linarith
  have hc : 0 < c := by
    obtain ⟨S, hS, j, hj⟩ := hℬ
    have hpos : 0 < obj j := Finset.sum_pos' (fun _ _ => by positivity) ⟨S, hS, by simp [hj]⟩
    linarith [heq_row j, hu_nn j,
      (Finset.sum_nonneg fun S _ => hw_nn S : 0 ≤ ∑ S with j ∈ S, w S)]
  refine ⟨fun S => (w S + if S ∈ ℬ then 1 else 0) / c, fun j => u j / c,
    fun S hS => div_pos (by simpa [hS] using add_pos_of_nonneg_of_pos (hw_nn S) one_pos) hc,
    fun S hS => by simp [w, hS], fun j => div_nonneg (hu_nn j) hc.le,
    fun j hj => by simp [u, hj], fun j => ?_⟩
  have hcount : (∑ S with j ∈ S, if S ∈ ℬ then (1 : ℝ) else 0) = obj j := by
    simpa [obj] using congrArg Finset.card (Finset.ext fun S => by simp [and_comm] :
      (Finset.univ.filter (j ∈ ·) ∩ ℬ) = ℬ.filter (j ∈ ·))
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hcount, ← add_mul,
    ← add_assoc, heq_row, mul_inv_cancel₀ hc.ne']

private theorem kohlberg_forward [Fintype A] [DecidableEq A] (G : CooperativeGame A)
    {K : Set (A → ℝ)} {x : A → ℝ} (hx_pre : x ∈ G.preimputations)
    (hx_opt : G.IsLexMinimizerOn K x) (I : Finset A)
    (hmove : ∀ d : A → ℝ, (∑ j : A, d j = 0) → (∀ j ∈ I, 0 ≤ d j) →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε • d ∈ K)
    {t : ℝ} (hℬ : (G.upperLevel x t).Nonempty) :
    ∃ (w : Finset A → ℝ) (u : A → ℝ),
      (∀ S ∈ G.upperLevel x t, 0 < w S) ∧ (∀ S ∉ G.upperLevel x t, w S = 0) ∧
      (∀ j : A, 0 ≤ u j) ∧ (∀ j ∉ I, u j = 0) ∧
      ∀ j : A, u j + (∑ S with j ∈ S, w S) = 1 := by
  classical
  set ℬ := G.upperLevel x t
  have hℬ_sub : ∀ S ∈ ℬ, S ∈ properNonemptyCoalitions A := fun S hS => (Finset.mem_filter.1 hS).1
  refine exists_positive_balanced_of_forall_sum_nonpos ℬ
    (hℬ.imp fun S hS => ⟨hS, (mem_properNonemptyCoalitions.1 (hℬ_sub S hS)).1⟩) I
    fun d hd_sum hd_I hd_ℬ => Finset.sum_nonpos fun S₀ hS₀ => le_of_not_gt fun hd_pos => ?_
  have hgap : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ S ∈ properNonemptyCoalitions A \ ℬ,
      G.excess S (x + ε • d) < t := by
    rw [Filter.eventually_all_finset]
    intro S hS
    obtain ⟨hproper, hbelow⟩ := Finset.mem_sdiff.mp hS
    have hlt : G.excess S x < t :=
      lt_of_not_ge fun h => hbelow (Finset.mem_filter.mpr ⟨hproper, h⟩)
    simp_rw [G.excess_add_smul]
    exact (continuous_const.sub (continuous_id.mul continuous_const)).continuousWithinAt
      |>.eventually_lt tendsto_const_nhds (by simpa using hlt)
  obtain ⟨ε, hgapε, hx'K, hε0 : 0 < ε⟩ :=
    (hgap.and ((hmove d hd_sum hd_I).and self_mem_nhdsWithin)).exists
  have hx'_pre := add_smul_mem_preimputations hx_pre hd_sum ε
  let r₀ := G.excess S₀ x
  have hr₀_ge : t ≤ r₀ := (Finset.mem_filter.mp hS₀).2
  have hlt_S₀ : G.excess S₀ (x + ε • d) < r₀ := by
    rw [G.excess_add_smul]
    linarith [mul_pos hε0 hd_pos]
  have hmem_of_ge : ∀ t' : ℝ, r₀ ≤ t' →
      ∀ S : {S : Finset A // S ∈ properNonemptyCoalitions A},
        t' ≤ G.excess S.val (x + ε • d) → t' ≤ G.excess S.val x := fun t' ht' S hSt' => by
    by_cases hSℬ : S.val ∈ ℬ
    · rw [G.excess_add_smul] at hSt'
      linarith [mul_nonneg hε0.le (hd_ℬ S.val hSℬ)]
    · exact absurd ((hr₀_ge.trans ht').trans hSt')
        (not_le.2 (hgapε S.val (Finset.mem_sdiff.mpr ⟨S.property, hSℬ⟩)))
  have hprop_lt : toLex (G.sortProperExcess (x + ε • d)) < toLex (G.sortProperExcess x) :=
    sortDesc_lex_lt_of_tail_pres r₀ hmem_of_ge (s₀ := ⟨S₀, hℬ_sub S₀ hS₀⟩) le_rfl hlt_S₀
  exact absurd (hx_opt.2 (x + ε • d) hx'K)
    (not_le.2 ((G.sortExcess_lex_lt_iff_proper hx'_pre hx_pre).2 hprop_lt))

private theorem preimputation_eq_val_univ_of_card_lt_two [Fintype A] {G : CooperativeGame A}
    (hA : Fintype.card A < 2) {x : A → ℝ} (hx : x ∈ G.preimputations) (i : A) :
    x i = G.val Finset.univ := by
  have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.1 (Nat.lt_succ_iff.1 hA)
  have huniv : (Finset.univ : Finset A) = {i} := by
    ext j
    simp [Subsingleton.elim j i]
  simpa [preimputations, huniv] using hx

private theorem kohlberg_backward [Fintype A] [DecidableEq A] (G : CooperativeGame A)
    {K : Set (A → ℝ)} {x : A → ℝ} (hxK : x ∈ K) (hK_pre : K ⊆ G.preimputations)
    (hbal : ∀ t : ℝ, (G.upperLevel x t).Nonempty →
      ∃ (w : Finset A → ℝ) (u : A → ℝ),
        (∀ S ∈ G.upperLevel x t, 0 < w S) ∧ (∀ S ∉ G.upperLevel x t, w S = 0) ∧
        (∀ j : A, 0 ≤ u j) ∧ (∀ y ∈ K, ∀ j : A, 0 ≤ u j * (y j - x j)) ∧
        ∀ j : A, u j + (∑ S with j ∈ S, w S) = 1) :
    G.IsLexMinimizerOn K x := by
  refine ⟨hxK, fun y hyK => ?_⟩
  have hx_pre : x ∈ G.preimputations := hK_pre hxK
  have hy_pre : y ∈ G.preimputations := hK_pre hyK
  by_cases hA : Fintype.card A < 2
  · have hyx : y = x := funext fun i =>
      (preimputation_eq_val_univ_of_card_lt_two hA hy_pre i).trans
        (preimputation_eq_val_univ_of_card_lt_two hA hx_pre i).symm
    rw [hyx]
  · have hA2 : 2 ≤ Fintype.card A := le_of_not_gt hA
    let d : A → ℝ := fun j => y j - x j
    have hd_sum : ∑ j : A, d j = 0 := by
      simp only [d, Finset.sum_sub_distrib, sub_eq_zero]
      exact (hy_pre : ∑ j, y j = _).trans (hx_pre : ∑ j, x j = _).symm
    let D : Finset (Finset A) := (properNonemptyCoalitions A).filter fun S => ∑ j ∈ S, d j ≠ 0
    by_cases hD : D.Nonempty
    · let r : ℝ := D.sup' hD fun S => G.excess S x
      obtain ⟨S₀, hS₀D, hS₀eq⟩ := Finset.exists_mem_eq_sup' hD fun S => G.excess S x
      let ℬ := G.upperLevel x r
      have hS₀ℬ : S₀ ∈ ℬ := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hS₀D).1, hS₀eq.symm.ge⟩
      obtain ⟨w, u, hw_pos, hw_zero, _, hu_move, hrow⟩ := hbal r ⟨S₀, hS₀ℬ⟩
      have hidentity : (∑ j : A, u j * d j) + ∑ S ∈ ℬ, w S * (∑ j ∈ S, d j) = 0 := by
        have hws : ∑ S ∈ ℬ, w S * (∑ j ∈ S, d j) = ∑ S : Finset A, w S * (∑ j ∈ S, d j) :=
          Finset.sum_subset (Finset.subset_univ ℬ) fun S _ hSℬ => by rw [hw_zero S hSℬ, zero_mul]
        rw [hws, sum_coalition_mul_sum, ← Finset.sum_add_distrib]
        simpa only [← add_mul, hrow, one_mul] using hd_sum
      have hw_nonpos : ∑ S ∈ ℬ, w S * (∑ j ∈ S, d j) ≤ 0 := by
        linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hu_move y hyK j]
      have hd0_of_lt : ∀ S ∈ properNonemptyCoalitions A, r < G.excess S x → ∑ j ∈ S, d j = 0 :=
        fun S hS hr => not_not.1 fun hne => not_le.2 hr
          (Finset.le_sup' (fun T => G.excess T x) (Finset.mem_filter.2 ⟨hS, hne⟩))
      let ℬeq : Finset (Finset A) := ℬ.filter fun S => G.excess S x = r
      have hℬeq_sum : ∑ S ∈ ℬeq, w S * (∑ j ∈ S, d j) = ∑ S ∈ ℬ, w S * (∑ j ∈ S, d j) :=
        Finset.sum_subset (Finset.filter_subset _ _) fun S hSℬ hnot => by
          rw [hd0_of_lt S (Finset.mem_filter.1 hSℬ).1 (lt_of_le_of_ne (Finset.mem_filter.1 hSℬ).2
            fun heq => hnot (Finset.mem_filter.2 ⟨hSℬ, heq.symm⟩)), mul_zero]
      have hex_neg : ∃ S' ∈ ℬeq, ∑ j ∈ S', d j < 0 := by
        by_contra! hnone
        have hall_nn : ∀ S ∈ ℬeq, 0 ≤ w S * (∑ j ∈ S, d j) := fun S hS =>
          mul_nonneg (hw_pos S (Finset.mem_filter.1 hS).1).le (hnone S hS)
        exact mul_ne_zero (hw_pos S₀ hS₀ℬ).ne' (Finset.mem_filter.1 hS₀D).2
          ((Finset.sum_eq_zero_iff_of_nonneg hall_nn).1
            (le_antisymm (by rwa [hℬeq_sum]) (Finset.sum_nonneg hall_nn)) S₀
            (Finset.mem_filter.2 ⟨hS₀ℬ, hS₀eq.symm⟩))
      obtain ⟨S', hS'eq, hd_lt⟩ := hex_neg
      have hS'prop : S' ∈ properNonemptyCoalitions A :=
        (Finset.mem_filter.1 (Finset.mem_filter.1 hS'eq).1).1
      have hS'ex : G.excess S' x = r := (Finset.mem_filter.1 hS'eq).2
      have hr_lt_r₀ : r < G.excess S' y := by
        have : G.excess S' y = G.excess S' x - ∑ j ∈ S', d j := by sum_ring [excess, d]
        linarith
      have hmem_of_ge : ∀ t : ℝ, G.excess S' y ≤ t →
          ∀ S : {S : Finset A // S ∈ properNonemptyCoalitions A},
            t ≤ G.excess S.val x → t ≤ G.excess S.val y := fun t ht S hSt => by
        have hd0 := hd0_of_lt S.val S.property (hr_lt_r₀.trans_le (ht.trans hSt))
        simp only [d, Finset.sum_sub_distrib, sub_eq_zero] at hd0
        simpa only [excess, hd0] using hSt
      exact le_of_lt ((G.sortExcess_lex_lt_iff_proper hx_pre hy_pre).2
        (sortDesc_lex_lt_of_tail_pres (G.excess S' y) hmem_of_ge (s₀ := ⟨S', hS'prop⟩) le_rfl
          (hS'ex.symm ▸ hr_lt_r₀)))
    · have hyx : y = x := funext fun i => by
        have hsingle : ∑ j ∈ ({i} : Finset A), d j = 0 := not_not.1 fun hne =>
          hD ⟨{i}, Finset.mem_filter.2 ⟨singleton_mem_properNonemptyCoalitions hA2 i, hne⟩⟩
        simpa only [Finset.sum_singleton, d, sub_eq_zero] using hsingle
      rw [hyx]

/-- **Kohlberg's balanced-collection theorem for the prenucleolus** ([Kohlberg1971]): a
preimputation `x ∈ G.preimputations` is the prenucleolus of `G` iff every nonempty upper-level
coalition family `G.upperLevel x t` (`t ≤ G.excess S x` for proper nonempty `S`) is positively
balanced. -/
theorem isPrenucleolus_iff_kohlberg [Fintype A] [DecidableEq A] (G : CooperativeGame A)
    {x : A → ℝ} (hx : x ∈ G.preimputations) :
    G.IsPrenucleolus x ↔
      ∀ t : ℝ, (G.upperLevel x t).Nonempty → IsPositiveBalancedOn (G.upperLevel x t) := by
  constructor
  · intro hx_opt t hℬ
    have hmove : ∀ d : A → ℝ, (∑ j : A, d j = 0) → (∀ j ∈ (∅ : Finset A), 0 ≤ d j) →
        ∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε • d ∈ G.preimputations := by
      intro d hd_sum _
      exact Eventually.of_forall (add_smul_mem_preimputations hx hd_sum)
    obtain ⟨w, u, hw_pos, hw_zero, _, hu_zero, hrow⟩ :=
      kohlberg_forward G hx hx_opt ∅ hmove hℬ
    refine ⟨w, hw_pos, hw_zero, fun j => ?_⟩
    have hj : u j = 0 := hu_zero j (Finset.notMem_empty j)
    simpa only [hj, zero_add] using hrow j
  · intro hbal
    refine kohlberg_backward G hx (Set.Subset.refl _) fun t hℬ => ?_
    obtain ⟨w, hw_pos, hw_zero, hw_sum⟩ := hbal t hℬ
    exact ⟨w, 0, hw_pos, hw_zero, fun _ => le_rfl, fun _ _ _ => by simp,
      fun j => by simpa only [Pi.zero_apply, zero_add] using hw_sum j⟩

/-- **Kohlberg's balanced-collection theorem for the nucleolus** ([Kohlberg1971]): an imputation
`x ∈ G.imputations` is the nucleolus of `G` iff every nonempty upper-level coalition family
`G.upperLevel x t` is imputation-balanced at `x` (`IsImputationBalancedAt`). -/
theorem isNucleolus_iff_kohlberg [Fintype A] [DecidableEq A] (G : CooperativeGame A)
    {x : A → ℝ} (hx : x ∈ G.imputations) :
    G.IsNucleolus x ↔
      ∀ t : ℝ, (G.upperLevel x t).Nonempty → G.IsImputationBalancedAt x (G.upperLevel x t) := by
  constructor
  · intro hx_opt t hℬ
    let I : Finset A := Finset.univ.filter fun j => x j = G.val {j}
    have hmove : ∀ d : A → ℝ, (∑ j : A, d j = 0) → (∀ j ∈ I, 0 ≤ d j) →
        ∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε • d ∈ G.imputations := by
      intro d hd_sum hd_I
      have hIR (j : A) : ∀ᶠ ε : ℝ in 𝓝[>] 0, G.val {j} ≤ x j + ε * d j := by
        rcases (hx.2 j).lt_or_eq with hj | hj
        · have hcont : ContinuousWithinAt (fun ε : ℝ => x j + ε * d j) (Ioi 0) 0 :=
            (continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt
          exact (tendsto_const_nhds.eventually_lt hcont (by simpa using hj)).mono
            fun _ h => h.le
        · have hdj := hd_I j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩)
          filter_upwards [self_mem_nhdsWithin] with ε hε
          exact hj.trans_le (le_add_of_nonneg_right (mul_nonneg (le_of_lt hε) hdj))
      filter_upwards [Filter.eventually_all.mpr hIR] with ε hε
      exact ⟨add_smul_mem_preimputations hx.1 hd_sum ε, hε⟩
    obtain ⟨w, u, hw_pos, hw_zero, hu_nn, hu_zero, hrow⟩ :=
      kohlberg_forward G hx.1 hx_opt I hmove hℬ
    exact ⟨w, u, hw_pos, hw_zero, hu_nn,
      fun j hj => hu_zero j fun hjI => hj.ne' (Finset.mem_filter.1 hjI).2, hrow⟩
  · intro hbal
    refine kohlberg_backward G hx (fun _ hy => hy.1) fun t hℬ => ?_
    obtain ⟨w, u, hw_pos, hw_zero, hu_nn, hu_slack, hrow⟩ := hbal t hℬ
    refine ⟨w, u, hw_pos, hw_zero, hu_nn, fun y hy j => ?_, hrow⟩
    by_cases hlt : G.val {j} < x j
    · rw [hu_slack j hlt, zero_mul]
    · exact mul_nonneg (hu_nn j) (sub_nonneg.2 ((le_of_not_gt hlt).trans (hy.2 j)))

end Kohlberg

/-! ## Axiomatic properties: anonymity, symmetry, covariance, and dummy players -/

section Axioms

private def finsetPermEquiv (π : Equiv.Perm A) : Equiv.Perm (Finset A) where
  toFun S := S.map π.symm.toEmbedding
  invFun S := S.map π.toEmbedding
  left_inv S := by
    ext a
    simp
  right_inv S := by
    ext a
    simp

theorem excess_perm (π : Equiv.Perm A) (G : CooperativeGame A) (S : Finset A) (x : A → ℝ) :
    (G.perm π).excess S (x ∘ π.symm) = G.excess (S.map π.symm.toEmbedding) x := by
  simp only [excess, perm_val, Function.comp_apply, Finset.sum_map, Equiv.coe_toEmbedding]

theorem sortExcess_perm [Fintype A] (π : Equiv.Perm A) (G : CooperativeGame A) (x : A → ℝ) :
    (G.perm π).sortExcess (x ∘ π.symm) = G.sortExcess x := by
  ext k
  have hfun : (fun S : Finset A => (G.perm π).excess S (x ∘ π.symm)) =
      (fun S : Finset A => G.excess S x) ∘ finsetPermEquiv π :=
    funext fun S => excess_perm π G S x
  simp only [sortExcess, hfun]
  simpa using sortDesc_comp_equiv (finsetPermEquiv π) (fun S : Finset A => G.excess S x) k

theorem mem_preimputations_perm_iff [Fintype A] (π : Equiv.Perm A) (G : CooperativeGame A)
    (x : A → ℝ) :
    x ∘ π.symm ∈ (G.perm π).preimputations ↔ x ∈ G.preimputations := by
  simp only [preimputations, Set.mem_ofPred_eq, perm_val, Function.comp_apply]
  have hsum : ∑ i : A, x (π.symm i) = ∑ i : A, x i := Equiv.sum_comp π.symm x
  have hmap : (Finset.univ : Finset A).map π.symm.toEmbedding = Finset.univ := by
    ext i
    simp
  rw [hsum, hmap]

theorem mem_imputations_perm_iff [Fintype A] (π : Equiv.Perm A) (G : CooperativeGame A)
    (x : A → ℝ) :
    x ∘ π.symm ∈ (G.perm π).imputations ↔ x ∈ G.imputations := by
  refine and_congr (G.mem_preimputations_perm_iff π x) ?_
  simp only [perm_val, Finset.map_singleton, Equiv.coe_toEmbedding, Function.comp_apply]
  exact ⟨fun h i => by simpa using h (π i), fun h i => h (π.symm i)⟩

private theorem isLexMinimizerOn_equiv [Fintype A] {G₁ G₂ : CooperativeGame A}
    {K₁ K₂ : Set (A → ℝ)} {f g : (A → ℝ) → (A → ℝ)} (hfg : ∀ z, f (g z) = z)
    (hK : ∀ z, f z ∈ K₂ ↔ z ∈ K₁)
    (hle : ∀ x y, toLex (G₂.sortExcess (f x)) ≤ toLex (G₂.sortExcess (f y)) ↔
      toLex (G₁.sortExcess x) ≤ toLex (G₁.sortExcess y)) (x : A → ℝ) :
    G₂.IsLexMinimizerOn K₂ (f x) ↔ G₁.IsLexMinimizerOn K₁ x :=
  ⟨fun h => ⟨(hK x).1 h.1, fun y hy => (hle x y).1 (h.2 (f y) ((hK y).2 hy))⟩,
    fun h => ⟨(hK x).2 h.1, fun y hy => by
      have hy' : g y ∈ K₁ := (hK (g y)).1 ((hfg y).symm ▸ hy)
      simpa only [hfg] using (hle x (g y)).2 (h.2 (g y) hy')⟩⟩

private theorem isLexMinimizerOn_perm [Fintype A] (π : Equiv.Perm A) (G : CooperativeGame A)
    {K K' : Set (A → ℝ)} (hK : ∀ z : A → ℝ, z ∘ π.symm ∈ K' ↔ z ∈ K) (x : A → ℝ) :
    (G.perm π).IsLexMinimizerOn K' (x ∘ π.symm) ↔ G.IsLexMinimizerOn K x :=
  isLexMinimizerOn_equiv (f := (· ∘ π.symm)) (g := (· ∘ π)) (fun z => by ext i; simp) hK
    (fun z w => by rw [G.sortExcess_perm π z, G.sortExcess_perm π w]) x

theorem isPrenucleolus_perm [Fintype A] (π : Equiv.Perm A) (G : CooperativeGame A) (x : A → ℝ) :
    (G.perm π).IsPrenucleolus (x ∘ π.symm) ↔ G.IsPrenucleolus x :=
  isLexMinimizerOn_perm π G (fun z => G.mem_preimputations_perm_iff π z) x

theorem isNucleolus_perm [Fintype A] (π : Equiv.Perm A) (G : CooperativeGame A) (x : A → ℝ) :
    (G.perm π).IsNucleolus (x ∘ π.symm) ↔ G.IsNucleolus x :=
  isLexMinimizerOn_perm π G (fun z => G.mem_imputations_perm_iff π z) x

/-- **Anonymity (equivariance) of the prenucleolus** ([Schmeidler1969]): permuting agent names by
`π` permutes the prenucleolus allocation accordingly. -/
theorem prenucleolus_perm [Fintype A] (π : Equiv.Perm A) (G : CooperativeGame A) :
    (G.perm π).prenucleolus = G.prenucleolus ∘ π.symm :=
  ((G.perm π).isPrenucleolus_iff_eq_prenucleolus.1
    ((G.isPrenucleolus_perm π G.prenucleolus).2 G.prenucleolus_isPrenucleolus)).symm

/-- **Anonymity (equivariance) of the nucleolus** ([Schmeidler1969]). -/
theorem nucleolus_perm [Fintype A] (π : Equiv.Perm A) (G : CooperativeGame A)
    (hle : ∑ i : A, G.val {i} ≤ G.val Finset.univ) :
    (G.perm π).nucleolus = G.nucleolus ∘ π.symm := by
  have hle' : ∑ i : A, (G.perm π).val {i} ≤ (G.perm π).val Finset.univ := by
    simp only [perm_val, Finset.map_singleton, Equiv.coe_toEmbedding]
    rw [Equiv.sum_comp π.symm fun i => G.val {i}]
    have hmap : (Finset.univ : Finset A).map π.symm.toEmbedding = Finset.univ := by
      ext i
      simp
    rwa [hmap]
  exact (((G.perm π).isNucleolus_iff_eq_nucleolus hle').1
    ((G.isNucleolus_perm π G.nucleolus).2 (G.nucleolus_isNucleolus hle))).symm

/-- **Symmetry of the prenucleolus**: symmetric agents `i, j` receive identical payoffs in
`G.prenucleolus`. -/
theorem prenucleolus_eq_of_areSymmetric [Fintype A] [DecidableEq A] {G : CooperativeGame A}
    {i j : A} (hsym : G.AreSymmetric i j) : G.prenucleolus i = G.prenucleolus j := by
  have hperm := G.prenucleolus_perm (Equiv.swap i j)
  rw [hsym.perm_swap_eq] at hperm
  have hi := congr_fun hperm i
  simpa only [Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left] using hi

/-- **Symmetry of the nucleolus**: symmetric agents `i, j` receive identical payoffs in
`G.nucleolus`. -/
theorem nucleolus_eq_of_areSymmetric [Fintype A] [DecidableEq A] {G : CooperativeGame A}
    {i j : A} (hsym : G.AreSymmetric i j) : G.nucleolus i = G.nucleolus j := by
  by_cases hle : ∑ k : A, G.val {k} ≤ G.val Finset.univ
  · have hperm := G.nucleolus_perm (Equiv.swap i j) hle
    rw [hsym.perm_swap_eq] at hperm
    have hi := congr_fun hperm i
    simpa only [Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left] using hi
  · simp [nucleolus, hle]

theorem excess_mapAffine (G : CooperativeGame A) (a : ℝ) (b : A → ℝ) (S : Finset A) (x : A → ℝ) :
    (G.mapAffine a b).excess S (fun i => a * x i + b i) = a * G.excess S x := by
  sum_ring [excess, mapAffine_val]

theorem sortExcess_mapAffine [Fintype A] (G : CooperativeGame A) {a : ℝ} (ha : 0 ≤ a)
    (b : A → ℝ) (x : A → ℝ) :
    (G.mapAffine a b).sortExcess (fun i => a * x i + b i) = fun k => a * G.sortExcess x k := by
  ext k
  have hfun : (fun S : Finset A => (G.mapAffine a b).excess S (fun i => a * x i + b i)) =
      fun S => a * G.excess S x + 0 :=
    funext fun S => by rw [G.excess_mapAffine a b S x, add_zero]
  simp only [sortExcess, hfun]
  simpa only [add_zero] using sortDesc_scale_add (fun S : Finset A => G.excess S x) ha 0 k

private theorem lex_scale_le_iff {m : ℕ} {a : ℝ} (ha : 0 < a) (u v : Fin m → ℝ) :
    toLex (fun k => a * u k) ≤ toLex (fun k => a * v k) ↔ toLex u ≤ toLex v := by
  have hlt : ∀ p q : Fin m → ℝ,
      (toLex (fun k => a * p k) < toLex (fun k => a * q k)) ↔ (toLex p < toLex q) := by
    intro p q
    constructor <;> rintro ⟨k, hk_eq, hk_lt⟩ <;> refine ⟨k, fun j hj => ?_, ?_⟩
    · exact mul_left_cancel₀ ha.ne' (hk_eq j hj)
    · exact lt_of_mul_lt_mul_left hk_lt ha.le
    · exact congrArg (a * ·) (hk_eq j hj)
    · exact mul_lt_mul_of_pos_left hk_lt ha
  rw [← not_lt, ← not_lt]
  exact not_congr (hlt v u)

private theorem mem_preimputations_mapAffine_iff [Fintype A] (G : CooperativeGame A)
    {a : ℝ} (ha : 0 < a) (b : A → ℝ) (z : A → ℝ) :
    (fun i => a * z i + b i) ∈ (G.mapAffine a b).preimputations ↔ z ∈ G.preimputations := by
  simp only [preimputations, Set.mem_ofPred_eq, mapAffine_val, Finset.sum_add_distrib,
    ← Finset.mul_sum, add_left_inj]
  exact ⟨fun h => mul_left_cancel₀ ha.ne' h, fun h => by rw [h]⟩

private theorem mem_imputations_mapAffine_iff [Fintype A] (G : CooperativeGame A)
    {a : ℝ} (ha : 0 < a) (b : A → ℝ) (z : A → ℝ) :
    (fun i => a * z i + b i) ∈ (G.mapAffine a b).imputations ↔ z ∈ G.imputations := by
  refine and_congr (G.mem_preimputations_mapAffine_iff ha b z) ?_
  simp only [mapAffine_val, Finset.sum_singleton, add_le_add_iff_right]
  exact forall_congr' fun _ => mul_le_mul_iff_right₀ ha

private theorem isLexMinimizerOn_mapAffine [Fintype A] (G : CooperativeGame A) {a : ℝ}
    (ha : 0 < a) (b : A → ℝ) {K K' : Set (A → ℝ)}
    (hK : ∀ z : A → ℝ, (fun i => a * z i + b i) ∈ K' ↔ z ∈ K) (x : A → ℝ) :
    (G.mapAffine a b).IsLexMinimizerOn K' (fun i => a * x i + b i) ↔ G.IsLexMinimizerOn K x :=
  isLexMinimizerOn_equiv (f := fun z i => a * z i + b i) (g := fun z i => a⁻¹ * (z i - b i))
    (fun z => funext fun i => by field_simp [ha.ne']; ring) hK
    (fun z w => by
      rw [G.sortExcess_mapAffine ha.le b z, G.sortExcess_mapAffine ha.le b w, lex_scale_le_iff ha])
    x

theorem isPrenucleolus_mapAffine [Fintype A] (G : CooperativeGame A) {a : ℝ} (ha : 0 < a)
    (b : A → ℝ) (x : A → ℝ) :
    (G.mapAffine a b).IsPrenucleolus (fun i => a * x i + b i) ↔ G.IsPrenucleolus x :=
  isLexMinimizerOn_mapAffine G ha b (fun z => G.mem_preimputations_mapAffine_iff ha b z) x

theorem isNucleolus_mapAffine [Fintype A] (G : CooperativeGame A) {a : ℝ} (ha : 0 < a)
    (b : A → ℝ) (x : A → ℝ) :
    (G.mapAffine a b).IsNucleolus (fun i => a * x i + b i) ↔ G.IsNucleolus x :=
  isLexMinimizerOn_mapAffine G ha b (fun z => G.mem_imputations_mapAffine_iff ha b z) x

/-- **Covariance (S-equivalence) of the prenucleolus** ([Schmeidler1969]): positive affine
rescaling `a * v(S) + ∑_{i ∈ S} b_i` (`0 < a`) rescales the prenucleolus by `a * x_i + b_i`. -/
theorem prenucleolus_mapAffine [Fintype A] (G : CooperativeGame A) {a : ℝ} (ha : 0 < a)
    (b : A → ℝ) :
    (G.mapAffine a b).prenucleolus = fun i => a * G.prenucleolus i + b i :=
  ((G.mapAffine a b).isPrenucleolus_iff_eq_prenucleolus.1
    ((G.isPrenucleolus_mapAffine ha b G.prenucleolus).2 G.prenucleolus_isPrenucleolus)).symm

/-- **Covariance (S-equivalence) of the nucleolus** ([Schmeidler1969]). -/
theorem nucleolus_mapAffine [Fintype A] (G : CooperativeGame A) {a : ℝ} (ha : 0 < a)
    (b : A → ℝ) (hle : ∑ i : A, G.val {i} ≤ G.val Finset.univ) :
    (G.mapAffine a b).nucleolus = fun i => a * G.nucleolus i + b i := by
  have hle' : ∑ i : A, (G.mapAffine a b).val {i} ≤ (G.mapAffine a b).val Finset.univ := by
    simp only [mapAffine_val, Finset.sum_singleton, Finset.sum_add_distrib, ← Finset.mul_sum,
      add_le_add_iff_right]
    exact mul_le_mul_of_nonneg_left hle ha.le
  exact (((G.mapAffine a b).isNucleolus_iff_eq_nucleolus hle').1
    ((G.isNucleolus_mapAffine ha b G.nucleolus).2 (G.nucleolus_isNucleolus hle))).symm

private theorem erase_univ_mem_without [Fintype A] [DecidableEq A]
    (hA2 : 2 ≤ Fintype.card A) (i : A) :
    Finset.univ.erase i ∈ (properNonemptyCoalitions A).filter fun S => i ∉ S := by
  refine Finset.mem_filter.2 ⟨mem_properNonemptyCoalitions.2 ⟨?_, ?_⟩, Finset.notMem_erase i _⟩
  · refine Finset.card_pos.1 ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  · exact fun heq => Finset.notMem_erase i Finset.univ (heq.symm ▸ Finset.mem_univ i)

private theorem dummy_eq_zero_of_card_lt_two [Fintype A] [DecidableEq A] {G : CooperativeGame A}
    {i : A} (hd : G.IsDummyAgent i) (hA : Fintype.card A < 2) {x : A → ℝ}
    (hx_pre : x ∈ G.preimputations) : x i = 0 := by
  have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.1 (Nat.lt_succ_iff.1 hA)
  have huniv : (Finset.univ : Finset A) = {i} := by
    ext j
    simp [Subsingleton.elim j i]
  exact (preimputation_eq_val_univ_of_card_lt_two hA hx_pre i).trans (huniv ▸ hd.val_singleton)

private theorem dummy_excess_erase_univ [Fintype A] [DecidableEq A] {G : CooperativeGame A}
    {i : A} (hd : G.IsDummyAgent i) {x : A → ℝ} (hx_pre : x ∈ G.preimputations) :
    G.excess (Finset.univ.erase i) x = x i := by
  have hval_er : G.val (Finset.univ.erase i) = G.val Finset.univ := by
    rw [← hd (Finset.univ.erase i) (Finset.notMem_erase i _),
      Finset.insert_erase (Finset.mem_univ i)]
  have hx_eff : ∑ j : A, x j = G.val Finset.univ := hx_pre
  have hsum_er : x i + ∑ j ∈ Finset.univ.erase i, x j = G.val Finset.univ := by
    simpa only [Finset.add_sum_erase _ _ (Finset.mem_univ i)] using hx_eff
  simp only [excess, hval_er]
  linarith

private theorem dummy_upperLevel_maxWithout_nonempty [Fintype A] [DecidableEq A]
    (G : CooperativeGame A) (hA2 : 2 ≤ Fintype.card A) (i : A) (x : A → ℝ) :
    (G.upperLevel x (((properNonemptyCoalitions A).filter fun S => i ∉ S).sup'
      ⟨Finset.univ.erase i, erase_univ_mem_without hA2 i⟩ fun S => G.excess S x)).Nonempty := by
  obtain ⟨S₀, hS₀Pw, hS₀eq⟩ := Finset.exists_mem_eq_sup'
    ⟨Finset.univ.erase i, erase_univ_mem_without hA2 i⟩ fun S => G.excess S x
  exact ⟨S₀, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hS₀Pw).1, hS₀eq.symm.ge⟩⟩

private theorem dummy_pos_contradiction [Fintype A] [DecidableEq A] {G : CooperativeGame A}
    {i : A} (hd : G.IsDummyAgent i) (hA2 : 2 ≤ Fintype.card A) {x : A → ℝ}
    (hx_pre : x ∈ G.preimputations) (hxi_pos : 0 < x i)
    (hbal : ∃ (w : Finset A → ℝ) (u : A → ℝ),
      (∀ S ∉ G.upperLevel x
        (((properNonemptyCoalitions A).filter fun S => i ∉ S).sup'
          ⟨Finset.univ.erase i, erase_univ_mem_without hA2 i⟩
          fun S => G.excess S x), w S = 0) ∧
      u i = 0 ∧ u i + (∑ S with i ∈ S, w S) = 1) : False := by
  let P_without := (properNonemptyCoalitions A).filter fun S => i ∉ S
  have hPw : P_without.Nonempty := ⟨Finset.univ.erase i, erase_univ_mem_without hA2 i⟩
  set M := P_without.sup' hPw fun S => G.excess S x
  have hlt_M : ∀ T ∈ properNonemptyCoalitions A, i ∈ T → G.excess T x < M := fun T _ hiT => by
    by_cases hsingle : T = {i}
    · have hex_er := Finset.le_sup' (fun S => G.excess S x) (erase_univ_mem_without hA2 i)
      rw [dummy_excess_erase_univ hd hx_pre] at hex_er
      simp only [excess, hsingle, Finset.sum_singleton, hd.val_singleton, zero_sub]
      linarith
    · have hS_Pw : T.erase i ∈ P_without := Finset.mem_filter.2
        ⟨mem_properNonemptyCoalitions.2
          ⟨(Finset.erase_nonempty hiT).2 ((Finset.nontrivial_iff_ne_singleton hiT).2 hsingle),
            fun heq => Finset.notMem_erase i T (heq ▸ Finset.mem_univ i)⟩,
          Finset.notMem_erase i T⟩
      have hS_le : G.excess (T.erase i) x ≤ M := Finset.le_sup' (fun S => G.excess S x) hS_Pw
      have hex_T : G.excess T x = G.excess (T.erase i) x - x i := by
        conv_lhs => rw [← Finset.insert_erase hiT]
        simp only [excess, hd (T.erase i) (Finset.notMem_erase i T),
          Finset.sum_insert (Finset.notMem_erase i T)]
        ring
      linarith
  obtain ⟨w, u, hw_zero, hu0, hrow⟩ := hbal
  have hsum_zero : ∑ S with i ∈ S, w S = 0 :=
    Finset.sum_eq_zero fun S hS => hw_zero S fun hSℬ =>
      (hlt_M S (Finset.mem_filter.1 hSℬ).1 (Finset.mem_filter.1 hS).2).not_ge
        (Finset.mem_filter.1 hSℬ).2
  linarith

/-- **Dummy-player property of the nucleolus**: a dummy agent receives zero payoff in
`G.nucleolus` (assuming imputations exist). -/
theorem nucleolus_isDummyAgent [Fintype A] [DecidableEq A] {G : CooperativeGame A} {i : A}
    (hle : ∑ k : A, G.val {k} ≤ G.val Finset.univ) (hd : G.IsDummyAgent i) :
    G.nucleolus i = 0 := by
  let x := G.nucleolus
  have hx : G.IsNucleolus x := G.nucleolus_isNucleolus hle
  by_cases hA : Fintype.card A < 2
  · exact dummy_eq_zero_of_card_lt_two hd hA hx.1.1
  · have hA2 : 2 ≤ Fintype.card A := le_of_not_gt hA
    have hir : 0 ≤ x i := by simpa only [hd.val_singleton] using hx.1.2 i
    by_contra hne0
    have hxi_pos : 0 < x i := lt_of_le_of_ne hir (Ne.symm hne0)
    obtain ⟨w, u, _, hw_zero, _, hu_slack, hrow⟩ :=
      (G.isNucleolus_iff_kohlberg hx.1).1 hx _ (G.dummy_upperLevel_maxWithout_nonempty hA2 i x)
    exact dummy_pos_contradiction hd hA2 hx.1.1 hxi_pos
      ⟨w, u, hw_zero, hu_slack i (by simpa only [hd.val_singleton] using hxi_pos), hrow i⟩

/-- **Dummy-player property of the prenucleolus**: a dummy agent receives zero payoff in
`G.prenucleolus`. -/
theorem prenucleolus_isDummyAgent [Fintype A] [DecidableEq A] {G : CooperativeGame A} {i : A}
    (hd : G.IsDummyAgent i) : G.prenucleolus i = 0 := by
  let x := G.prenucleolus
  have hx : G.IsPrenucleolus x := G.prenucleolus_isPrenucleolus
  by_cases hA : Fintype.card A < 2
  · exact dummy_eq_zero_of_card_lt_two hd hA hx.1
  · have hA2 : 2 ≤ Fintype.card A := le_of_not_gt hA
    have hkohl := (G.isPrenucleolus_iff_kohlberg hx.1).1 hx
    rcases lt_trichotomy (x i) 0 with hxi_neg | hxi_zero | hxi_pos
    · let P_without := (properNonemptyCoalitions A).filter fun S => i ∉ S
      have hPw : P_without.Nonempty := ⟨Finset.univ.erase i, erase_univ_mem_without hA2 i⟩
      obtain ⟨S₀, hS₀Pw, hS₀eq⟩ := Finset.exists_mem_eq_sup' hPw fun S => G.excess S x
      set M := P_without.sup' hPw fun S => G.excess S x
      have hi_not_S₀ : i ∉ S₀ := (Finset.mem_filter.1 hS₀Pw).2
      have hex_above : ∃ T₀ ∈ properNonemptyCoalitions A, M < G.excess T₀ x := by
        by_cases hfull : insert i S₀ = Finset.univ
        · refine ⟨{i}, singleton_mem_properNonemptyCoalitions hA2 i, ?_⟩
          have hex_S₀ : G.excess S₀ x = x i :=
            (show S₀ = Finset.univ.erase i by rw [← hfull, Finset.erase_insert hi_not_S₀]) ▸
              dummy_excess_erase_univ hd hx.1
          simp only [excess, Finset.sum_singleton, hd.val_singleton, zero_sub]
          linarith
        · refine ⟨insert i S₀,
            mem_properNonemptyCoalitions.2 ⟨Finset.insert_nonempty i S₀, hfull⟩, ?_⟩
          have hex_ins : G.excess (insert i S₀) x = G.excess S₀ x - x i := by
            simp only [excess, hd S₀ hi_not_S₀, Finset.sum_insert hi_not_S₀]
            ring
          linarith
      obtain ⟨T₀, hT₀prop, hM_lt_T₀⟩ := hex_above
      obtain ⟨w, hw_pos, hw_zero, hw_sum⟩ :=
        hkohl (G.excess T₀ x) ⟨T₀, Finset.mem_filter.2 ⟨hT₀prop, le_rfl⟩⟩
      have hi_mem_all : ∀ S ∈ G.upperLevel x (G.excess T₀ x), i ∈ S := fun S hSℬ =>
        not_not.1 fun hiS => hM_lt_T₀.not_ge ((Finset.mem_filter.1 hSℬ).2.trans
          (Finset.le_sup' (fun S => G.excess S x)
            (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hSℬ).1, hiS⟩)))
      have hsum_all : (∑ S : Finset A, w S) = 1 :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => hw_zero S fun hSℬ =>
          hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi_mem_all S hSℬ⟩)).symm.trans (hw_sum i)
      obtain ⟨j, hjT₀⟩ : ∃ j : A, j ∉ T₀ := by
        by_contra! hall
        exact (mem_properNonemptyCoalitions.1 hT₀prop).2 (Finset.eq_univ_iff_forall.2 hall)
      have hw_nn (S : Finset A) : 0 ≤ w S :=
        (em _).elim (fun hS => (hw_pos S hS).le) fun hS => (hw_zero S hS).ge
      have hmiss_zero : (∑ S with j ∉ S, w S) = 0 := by
        linarith [hw_sum j, Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => j ∈ S) w]
      have hwT₀_zero : w T₀ = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun S _ => hw_nn S).1
        hmiss_zero T₀ (Finset.mem_filter.2 ⟨Finset.mem_univ T₀, hjT₀⟩)
      exact absurd (hw_pos T₀ (Finset.mem_filter.2 ⟨hT₀prop, le_rfl⟩)) (by linarith)
    · exact hxi_zero
    · obtain ⟨w, _, hw_zero, hw_sum⟩ := hkohl _ (G.dummy_upperLevel_maxWithout_nonempty hA2 i x)
      exact False.elim (dummy_pos_contradiction hd hA2 hx.1 hxi_pos
        ⟨w, 0, hw_zero, rfl, by simpa using hw_sum i⟩)

end Axioms

end CooperativeGame

namespace CostSharingGame

variable {A : Type*}

/-- The **nucleolus** cost allocation of a cost-sharing game `C`, defined via the dual
cooperative surplus game `C.toCooperativeGame` (`α = -x`) whenever imputations exist
(`C.cost Finset.univ ≤ ∑ i, C.cost {i}`). -/
noncomputable def nucleolus [Fintype A] (C : CostSharingGame A) : A → ℝ :=
  -C.toCooperativeGame.nucleolus

theorem nucleolus_eq [Fintype A] (C : CostSharingGame A) :
    C.nucleolus = -C.toCooperativeGame.nucleolus := by
  unfold nucleolus
  rfl

/-- The **prenucleolus** cost allocation of a cost-sharing game `C`. -/
noncomputable def prenucleolus [Fintype A] (C : CostSharingGame A) : A → ℝ :=
  -C.toCooperativeGame.prenucleolus

theorem prenucleolus_eq [Fintype A] (C : CostSharingGame A) :
    C.prenucleolus = -C.toCooperativeGame.prenucleolus := by
  unfold prenucleolus
  rfl

theorem sum_nucleolus [Fintype A] (C : CostSharingGame A)
    (hle : C.cost Finset.univ ≤ ∑ i : A, C.cost {i}) :
    ∑ i : A, C.nucleolus i = C.cost Finset.univ := by
  have hle' : ∑ i : A, C.toCooperativeGame.val {i} ≤ C.toCooperativeGame.val Finset.univ := by
    simpa only [toCooperativeGame_val, Finset.sum_neg_distrib, neg_le_neg_iff] using hle
  have hsum := (C.toCooperativeGame.nucleolus_mem_imputations hle').1
  rw [C.toCooperativeGame_val Finset.univ] at hsum
  simp only [nucleolus, Pi.neg_apply, Finset.sum_neg_distrib, hsum, neg_neg]

theorem nucleolus_le_singleton [Fintype A] (C : CostSharingGame A)
    (hle : C.cost Finset.univ ≤ ∑ i : A, C.cost {i}) (i : A) :
    C.nucleolus i ≤ C.cost {i} := by
  have hle' : ∑ j : A, C.toCooperativeGame.val {j} ≤ C.toCooperativeGame.val Finset.univ := by
    simpa only [toCooperativeGame_val, Finset.sum_neg_distrib, neg_le_neg_iff] using hle
  have hir := (C.toCooperativeGame.nucleolus_mem_imputations hle').2 i
  rw [C.toCooperativeGame_val {i}] at hir
  simp only [nucleolus, Pi.neg_apply]
  linarith

theorem sum_prenucleolus [Fintype A] (C : CostSharingGame A) :
    ∑ i : A, C.prenucleolus i = C.cost Finset.univ := by
  have hsum : ∑ i : A, C.toCooperativeGame.prenucleolus i = C.toCooperativeGame.val Finset.univ :=
    C.toCooperativeGame.prenucleolus_mem_preimputations
  rw [C.toCooperativeGame_val Finset.univ] at hsum
  simp only [prenucleolus, Pi.neg_apply, Finset.sum_neg_distrib, hsum, neg_neg]

/-- Whenever a cost-sharing game `C` has a nonempty core, `C.nucleolus` lies in `C.InCore`. -/
theorem nucleolus_inCore_of_nonemptyCore [Fintype A] (C : CostSharingGame A)
    (hcore : C.NonemptyCore) : C.InCore C.nucleolus := by
  rw [← C.inCore_toCooperativeGame_iff, nucleolus, neg_neg]
  exact C.toCooperativeGame.nucleolus_inCore_of_nonemptyCore
    ((C.nonemptyCore_toCooperativeGame_iff).2 hcore)

theorem prenucleolus_eq_nucleolus_of_nonemptyCore [Fintype A] (C : CostSharingGame A)
    (hcore : C.NonemptyCore) : C.prenucleolus = C.nucleolus := by
  simp only [prenucleolus, nucleolus]
  rw [C.toCooperativeGame.prenucleolus_eq_nucleolus_of_nonemptyCore
    ((C.nonemptyCore_toCooperativeGame_iff).2 hcore)]

end CostSharingGame

end Cslib.GameTheory
