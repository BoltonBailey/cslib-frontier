/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeRouting
public import Mathlib.Data.List.Destutter
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Static Look-Ahead Seed Survival Ratio and Online Subsequence Rehash Bounds

This module is an intermediate building block toward `#5349` for the multi-level dictionary tree of
Tianxiao Li, Jingxun Liang, Huacheng Yu, and Renfei Zhou, *Dynamic Dictionary with Subconstant
Wasted Bits per Key* ([LiLiangYuZhou2024, Section 5.5];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1)). It proves a static finite-set
cardinality survival ratio corresponding to the per-window counting step behind `Claim 5.4` (PDF
p. 35 / printed p. 34) and an original online first-failure stopping-time subsequence bound. Full
`Claim 5.4` over randomized `Algorithm 4` dictionary histories, multi-level tree execution, and
`Lemma 5.3` remain tracked under `#5349`.

## Scope, model adaptations, and original bounds

* **Regime-switched child-router adaptation:** Throughout this module, `P.NodeSeed ℓ` uses the
  repository's regime-switched child-router family (`trinomialPolyHash` below
  `FeistelPerm.childRouterThreshold`, double tabulation at or above threshold) under
  `P.ConcentrationReady`, rather than uniform double tabulation at every level.
* **Static finite-set window survival ratio (building block for `Claim 5.4`):** Given externally
  supplied deterministic root key-set sequences `S` and ancestor seed assignments satisfying
  assumed `hroot`, `hanc_good`, and `hanc_eq` across `k ≤ rehashWindow ℓ` steps,
  `TreeSchedule.goodNodeSeed_survives_treeWindow_ratio_ge_half` proves the finite-set
  cardinality ratio `(#G_all : ℝ) / (#G₀ : ℝ) ≥ 1 / 2` on the initial-ancestor routed primitive-ID
  sets. Connecting this static ratio to randomized `Algorithm 4` execution histories remains
  tracked under `#5349`.
* **Online stopping-time subsequence bound (original formalization):** `expectedRemRehashes` and
  `expectedSubseqSuccesses` define a real-valued recurrence for a single node across a list of
  primitive-ID sets, restarting whenever the current seed fails. Whenever every set where the
  recurrence samples admits at least one good seed (guaranteed under `P.ConcentrationReady` and
  `validPrimBounds`), they match the exact expected remaining and total successful rehashes; on an
  empty good-seed pool for `s₀`, `expectedSubseqSuccesses` still adds `1` (the empty-`Finset`
  average evaluates to `0` by division by zero), whereas the valid-occupancy bridge in
  `SingleNodeExec` guarantees a nonempty good-seed pool under `validPrimBounds` (and
  `queryGoodOrArb` makes zero queries on an invalid set). Strong induction on list length combined
  with `List.destutter'` proves the stutter-invariant bound
  `expectedSubseqSuccesses ℓ s₀ ss ≤ 1 + 20 * listChanges s₀ ss / (nFloor ℓ) ^ 2`
  (`TreeSchedule.expectedSubseqSuccesses_le`).

## Main definitions

* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.listChanges`: adjacent-change count via
  `List.destutter'`.
* `TreeSchedule.validPrimBounds`, `TreeSchedule.rehashWindow`: level-`ℓ` primitive-ID occupancy
  predicate and look-ahead window `⌈n_ℓ ^ 2 / 10⌉`.
* `TreeSchedule.expectedRemRehashes`, `TreeSchedule.expectedSubseqSuccesses`: real-valued
  recurrences matching the exact expected remaining and total successful rehashes whenever every
  sampled primitive-ID set has a nonempty good-seed pool.

## Main results

* `TreeSchedule.goodNodeSeed_survives_treeWindow_ratio_ge_half`: static finite-set survival
  ratio `(#G_all : ℝ) / (#G₀ : ℝ) ≥ 1 / 2` across `k ≤ rehashWindow ℓ` externally supplied
  ancestor-unchanged steps (building block for `Claim 5.4`).
* `TreeSchedule.expectedSubseqSuccesses_le`: stutter-invariant `1 + 20 * listChanges / n_ℓ ^ 2`
  expected-rehash bound per valid subsequence.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy

open Cslib.DataStructure.Dictionary
open Finset

/-- Number of consecutive distinct transitions in `(s₀, ss)`, via `List.destutter'`. -/
@[expose]
def listChanges {α : Type*} [DecidableEq α] (s₀ : α) (ss : List α) : ℕ :=
  (ss.destutter' (· ≠ ·) s₀).tail.length

/-- Unfolding equation for `listChanges` on a `cons` step. -/
theorem listChanges_cons {α : Type*} [DecidableEq α] (s₀ s₁ : α) (ss : List α) :
    listChanges s₀ (s₁ :: ss) = (if s₁ = s₀ then 0 else 1) + listChanges s₁ ss := by
  dsimp only [listChanges]
  by_cases h : s₁ = s₀
  · subst h
    rw [ite_eq_left rfl, Nat.zero_add, List.destutter'_cons_neg ss (not_not.mpr rfl)]
  · rw [ite_eq_right h, List.destutter'_cons_pos ss (Ne.symm h), List.tail_cons, List.length_tail,
      Nat.add_sub_of_le (List.length_pos_of_ne_nil (List.destutter'_ne_nil ss (· ≠ ·)))]

private theorem head_destutter' {α : Type*} [DecidableEq α] :
    ∀ (s₀ : α) (ss : List α),
      (ss.destutter' (· ≠ ·) s₀).head (List.destutter'_ne_nil ss (· ≠ ·)) = s₀
  | _, [] => rfl
  | s₀, s₁ :: ss => by
    by_cases h : s₀ ≠ s₁
    · simp [List.destutter'_cons_pos ss h]
    · simp [List.destutter'_cons_neg ss h, head_destutter']

namespace TreeSchedule

variable (P : TreeSchedule)

/-- Level-`ℓ` occupancy window `P.nLow ℓ ≤ #s ≤ P.nHigh ℓ` on `s : Finset (P.PrimId ℓ)`. -/
abbrev validPrimBounds (ℓ : ℕ) (s : Finset (P.PrimId ℓ)) : Prop :=
  P.nLow ℓ ≤ #s ∧ #s ≤ P.nHigh ℓ

/-- Look-ahead survival window `⌈(nFloor ℓ) ^ 2 / 10⌉` at level `ℓ`
([LiLiangYuZhou2024, Section 5.5, Claim 5.4];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF p. 35 / printed p. 34). -/
@[expose]
def rehashWindow (ℓ : ℕ) : ℕ :=
  ((P.nFloor ℓ) ^ 2 + 9) / 10

open scoped Classical in
private theorem card_goodNodeSeed_fails_after_le (hcr : P.ConcentrationReady) {ℓ : ℕ}
    (hℓ : ℓ ≤ P.depth) {s₀ : Finset (P.PrimId ℓ)} {ms : List (Finset (P.PrimId ℓ))}
    (h0 : P.validPrimBounds ℓ s₀) (hms : ∀ s ∈ ms, P.validPrimBounds ℓ s) :
    let G₀ := Finset.univ.filter fun g : P.NodeSeed ℓ => P.IsGoodNodeSeed ℓ g s₀
    let B := G₀.filter fun g => ∃ s ∈ ms, ¬ P.IsGoodNodeSeed ℓ g s
    ((P.nFloor ℓ) ^ 2 - 3) * #B ≤ 3 * ms.length * #G₀ := by
  intro G₀ B
  let D : Finset (P.PrimId ℓ) → Finset (P.NodeSeed ℓ) := fun s =>
    Finset.univ.filter fun g : P.NodeSeed ℓ => ¬ P.IsGoodNodeSeed ℓ g s
  have hdens_B : (dens B : ℝ) ≤ (ms.length : ℝ) * (3 / (P.nFloor ℓ : ℝ) ^ 2) :=
    calc (dens B : ℝ)
        ≤ ∑ s ∈ ms.toFinset, (dens (D s) : ℝ) := by
          simpa only [NNRat.cast_sum] using (NNRat.cast_le (K := ℝ)).2
            ((dens_le_dens (t := ms.toFinset.biUnion D) fun g hg => by
              obtain ⟨_, s, hs, hbad⟩ := mem_filter.mp hg
              exact mem_biUnion.mpr ⟨s, List.mem_toFinset.mpr hs,
                mem_filter.mpr ⟨mem_univ g, hbad⟩⟩).trans dens_biUnion_le)
      _ ≤ ∑ _s ∈ ms.toFinset, (3 / (P.nFloor ℓ : ℝ) ^ 2) := sum_le_sum fun s hs =>
          let h := hms s (List.mem_toFinset.mp hs)
          P.dens_not_isGoodNodeSeed_le hcr hℓ s h.1 h.2
      _ ≤ (ms.length : ℝ) * (3 / (P.nFloor ℓ : ℝ) ^ 2) := by
          rw [sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast List.toFinset_card_le ms
  have hNB : (P.nFloor ℓ) ^ 2 * #B ≤ 3 * ms.length * Fintype.card (P.NodeSeed ℓ) := by
    rw [dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
      mul_div_assoc', div_le_div_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := P.NodeSeed ℓ)))
        (sq_pos_of_pos (Nat.cast_pos.mpr (P.nFloor_pos ℓ hℓ)))] at hdens_B
    linarith [(by exact_mod_cast hdens_B :
      #B * (P.nFloor ℓ) ^ 2 ≤ ms.length * 3 * Fintype.card (P.NodeSeed ℓ))]
  exact Nat.le_of_mul_le_mul_left
    (show ((P.nFloor ℓ) ^ 2 * Fintype.card (P.NodeSeed ℓ)) * (((P.nFloor ℓ) ^ 2 - 3) * #B) ≤
        ((P.nFloor ℓ) ^ 2 * Fintype.card (P.NodeSeed ℓ)) * (3 * ms.length * #G₀) by
      nlinarith [Nat.mul_le_mul (P.card_isGoodNodeSeed_ge hcr hℓ s₀ h0.1 h0.2) hNB])
    (Nat.mul_pos (sq_pos_of_pos (P.nFloor_pos ℓ hℓ)) Fintype.card_pos)

open scoped Classical in
private theorem two_mul_card_fails_le_of_le_window (hcr : P.ConcentrationReady) {ℓ : ℕ}
    (hℓ : ℓ ≤ P.depth) {s₀ : Finset (P.PrimId ℓ)} {ms : List (Finset (P.PrimId ℓ))}
    (h0 : P.validPrimBounds ℓ s₀) (hms : ∀ s ∈ ms, P.validPrimBounds ℓ s)
    (hlen : ms.length ≤ P.rehashWindow ℓ) :
    let G₀ := Finset.univ.filter fun g : P.NodeSeed ℓ => P.IsGoodNodeSeed ℓ g s₀
    2 * #(G₀.filter fun g => ∃ s ∈ ms, ¬ P.IsGoodNodeSeed ℓ g s) ≤ #G₀ := by
  have h36 : 36 ≤ (P.nFloor ℓ) ^ 2 := by nlinarith [hcr.six_le_nFloor ℓ hℓ]
  have hNB := P.card_goodNodeSeed_fails_after_le hcr hℓ h0 hms
  have h6 : 6 * ms.length ≤ (P.nFloor ℓ) ^ 2 - 3 := by
    dsimp only [rehashWindow] at hlen
    omega
  exact Nat.le_of_mul_le_mul_left (c := (P.nFloor ℓ) ^ 2 - 3) (by nlinarith) (by omega)

open scoped Classical in
/-- Intermediate static cardinality-ratio step toward [LiLiangYuZhou2024, Section 5.5, Claim 5.4]
(tracked by `#5349`), not `Claim 5.4` itself: under the regime-switched `P.NodeSeed` adaptation
and `P.ConcentrationReady`, for any externally supplied deterministic sequence `S` and ancestor
seed schedule satisfying root-size, good-ancestor, and ancestor-constancy hypotheses across
`k ≤ rehashWindow ℓ` steps, `(#G_all : ℝ) / (#G₀ : ℝ) ≥ 1 / 2`. -/
theorem goodNodeSeed_survives_treeWindow_ratio_ge_half (hcr : P.ConcentrationReady) {ℓ k : ℕ}
    (hℓ : ℓ ≤ P.depth) (hk : k ≤ P.rehashWindow ℓ) (u : Fin (P.numNodes ℓ))
    {S : Fin (k + 1) → Finset (Fin P.paddedUniv)}
    {seeds : Fin (k + 1) → P.SeedAssignment}
    (hroot : ∀ i : Fin (k + 1), P.nLow 0 ≤ #(S i) ∧ #(S i) ≤ P.nHigh 0)
    (hanc_good : ∀ (i : Fin (k + 1)) (j : ℕ) (hj : j < ℓ),
      P.IsGoodNodeSeed j ((seeds i).seed j (hj.le.trans hℓ) (P.ancestorAt hj.le u))
        ((seeds i).primSetAt (S i) j (hj.le.trans hℓ) (P.ancestorAt hj.le u)))
    (hanc_eq : ∀ (i : Fin (k + 1)) (j : ℕ) (hj : j < ℓ),
      (seeds i).seed j (hj.le.trans hℓ) (P.ancestorAt hj.le u) =
        (seeds 0).seed j (hj.le.trans hℓ) (P.ancestorAt hj.le u)) :
    let G₀ := Finset.univ.filter fun g : P.NodeSeed ℓ =>
      P.IsGoodNodeSeed ℓ g ((seeds 0).primSetAt (S 0) ℓ hℓ u)
    let G_all := G₀.filter fun g =>
      ∀ i : Fin (k + 1), P.IsGoodNodeSeed ℓ g ((seeds 0).primSetAt (S i) ℓ hℓ u)
    (1 : ℝ) / 2 ≤ (#G_all : ℝ) / (#G₀ : ℝ) := by
  intro G₀ G_all
  have hvalid0 (i : Fin (k + 1)) : P.validPrimBounds ℓ ((seeds 0).primSetAt (S i) ℓ hℓ u) :=
    SeedAssignment.primSetAt_congr_ancestors (S i) hℓ u (hanc_eq i) ▸
      (seeds i).card_primSetAt_bounds_of_ancestorsGood (hroot i) hℓ u (hanc_good i)
  let ms : List (Finset (P.PrimId ℓ)) :=
    (List.finRange k).map fun j => (seeds 0).primSetAt (S j.succ) ℓ hℓ u
  have h2B := P.two_mul_card_fails_le_of_le_window hcr hℓ (ms := ms) (hvalid0 0)
    (fun s hs => let ⟨j, _, hj⟩ := List.mem_map.mp hs; hj ▸ hvalid0 j.succ) (by simpa [ms] using hk)
  obtain ⟨g₀, hg₀⟩ := P.exists_isGoodNodeSeed hcr hℓ _ (hvalid0 0).1 (hvalid0 0).2
  have hG₀_pos : 0 < #G₀ := card_pos.mpr ⟨g₀, mem_filter.mpr ⟨Finset.mem_univ g₀, hg₀⟩⟩
  have hpart := card_filter_add_card_filter_not (s := G₀)
    (p := fun g => ∀ i : Fin (k + 1), P.IsGoodNodeSeed ℓ g ((seeds 0).primSetAt (S i) ℓ hℓ u))
  rw [show (G₀.filter fun g =>
      ¬ ∀ i : Fin (k + 1), P.IsGoodNodeSeed ℓ g ((seeds 0).primSetAt (S i) ℓ hℓ u)) =
      G₀.filter fun g => ∃ s ∈ ms, ¬ P.IsGoodNodeSeed ℓ g s from Finset.ext fun g => by
    simp only [G₀, ms, mem_filter, Finset.mem_univ, true_and, not_forall, List.mem_map,
      List.mem_finRange, exists_exists_eq_and]
    exact and_congr_right fun hg0 =>
      ⟨fun ⟨i, hi⟩ => Fin.cases (fun h => absurd hg0 h) (fun j h => ⟨j, h⟩) i hi,
        fun ⟨j, hj⟩ => ⟨j.succ, hj⟩⟩] at hpart
  change #G_all + #(G₀.filter fun g => ∃ s ∈ ms, ¬ P.IsGoodNodeSeed ℓ g s) = #G₀ at hpart
  change 2 * #(G₀.filter fun g => ∃ s ∈ ms, ¬ P.IsGoodNodeSeed ℓ g s) ≤ #G₀ at h2B
  rw [le_div_iff₀ (Nat.cast_pos.mpr hG₀_pos)]
  cast_linarith [show #G₀ ≤ 2 * #G_all by omega]

/-- Step-by-step recurrence for the expected remaining rehashes starting from seed `g` across
updates `ss`, keeping `g` while `IsGoodNodeSeed` holds and averaging over good seeds at the first
failing step; matches the probabilistic expectation whenever every failing step has a nonempty
good-seed pool (on an empty pool, division by zero makes the average term `0`). -/
noncomputable def expectedRemRehashes (ℓ : ℕ) :
    List (Finset (P.PrimId ℓ)) → P.NodeSeed ℓ → ℝ
  | [], _ => 0
  | s₁ :: tail, g =>
    open scoped Classical in
    if P.IsGoodNodeSeed ℓ g s₁ then
      expectedRemRehashes ℓ tail g
    else
      let G₁ := Finset.univ.filter fun g' : P.NodeSeed ℓ => P.IsGoodNodeSeed ℓ g' s₁
      1 + (∑ g' ∈ G₁, expectedRemRehashes ℓ tail g') / (#G₁ : ℝ)

/-- Recurrence `1 + avg_{g ∈ G₀} expectedRemRehashes ℓ ss g` across updates `ss` starting from `s₀`;
matches the expected number of successful rehashes whenever `G₀` and every failing-step good-seed
pool are nonempty (guaranteed under `P.ConcentrationReady` and `validPrimBounds`), whereas on an
empty `G₀` it still evaluates to `1` via division by zero (unlike `queryGoodOrArb`, which makes
zero queries on an invalid set). -/
@[expose]
noncomputable def expectedSubseqSuccesses (ℓ : ℕ)
    (s₀ : Finset (P.PrimId ℓ)) (ss : List (Finset (P.PrimId ℓ))) : ℝ :=
  open scoped Classical in
  let G₀ := Finset.univ.filter fun g : P.NodeSeed ℓ => P.IsGoodNodeSeed ℓ g s₀
  1 + (∑ g ∈ G₀, P.expectedRemRehashes ℓ ss g) / (#G₀ : ℝ)

/-- On an empty update list, no remaining rehashes occur. -/
@[simp]
theorem expectedRemRehashes_nil (ℓ : ℕ) (g : P.NodeSeed ℓ) :
    P.expectedRemRehashes ℓ [] g = 0 := by
  rw [expectedRemRehashes]

open scoped Classical in
/-- Unfolding equation for `expectedRemRehashes` on a non-empty update list. -/
@[simp]
theorem expectedRemRehashes_cons (ℓ : ℕ) (s₁ : Finset (P.PrimId ℓ))
    (tail : List (Finset (P.PrimId ℓ))) (g : P.NodeSeed ℓ) :
    P.expectedRemRehashes ℓ (s₁ :: tail) g =
      if P.IsGoodNodeSeed ℓ g s₁ then
        P.expectedRemRehashes ℓ tail g
      else
        P.expectedSubseqSuccesses ℓ s₁ tail := by
  rw [expectedRemRehashes]
  rfl

/-- Expected remaining rehashes are nonnegative for every update list and starting seed. -/
theorem expectedRemRehashes_nonneg (ℓ : ℕ) :
    ∀ (ss : List (Finset (P.PrimId ℓ))) (g : P.NodeSeed ℓ),
      0 ≤ P.expectedRemRehashes ℓ ss g
  | [], _ => le_rfl
  | s₁ :: tail, g => by
    classical
    rw [P.expectedRemRehashes_cons]
    split_ifs
    · exact expectedRemRehashes_nonneg ℓ tail g
    · exact add_nonneg zero_le_one
        (div_nonneg (sum_nonneg fun _ _ => expectedRemRehashes_nonneg ℓ tail _) (Nat.cast_nonneg _))

private theorem sum_le_of_filter_bounds {α : Type*}
    (G : Finset α) (p : α → Prop) [DecidablePred p] (f : α → ℝ) (hi lo : ℝ)
    (hhi : ∀ g ∈ G, p g → f g ≤ hi) (hlo : ∀ g ∈ G, ¬ p g → f g ≤ lo) :
    ∑ g ∈ G, f g ≤ #(G.filter p) * hi + ((#G : ℝ) - #(G.filter p)) * lo := by
  have hcomp : (#(G.filter fun g => ¬ p g) : ℝ) = #G - #(G.filter p) := by
    cast_linarith [card_filter_add_card_filter_not (s := G) (p := p)]
  refine (sum_le_sum (g := fun g => if p g then hi else lo) fun g hg => by
    split_ifs <;> first | exact hhi g hg ‹_› | exact hlo g hg ‹_›).trans_eq ?_
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hcomp]

private theorem expectedRemRehashes_le_of_survive {ℓ : ℕ} (hN_pos : 0 < (P.nFloor ℓ : ℝ) ^ 2)
    (g : P.NodeSeed ℓ) :
    ∀ (ls : List (Finset (P.PrimId ℓ))) (k : ℕ),
      k ≤ ls.length →
      (∀ s ∈ ls.take k, P.IsGoodNodeSeed ℓ g s) →
      (∀ s ∈ ls, P.validPrimBounds ℓ s) →
      (∀ s₁ tail, tail.length < ls.length → P.validPrimBounds ℓ s₁ →
        (∀ s ∈ tail, P.validPrimBounds ℓ s) →
        P.expectedSubseqSuccesses ℓ s₁ tail ≤ 1 + 20 * (tail.length : ℝ) / (P.nFloor ℓ : ℝ) ^ 2) →
      (P.nFloor ℓ : ℝ) ^ 2 * P.expectedRemRehashes ℓ ls g ≤
        if k = ls.length then 0 else (P.nFloor ℓ : ℝ) ^ 2 + 20 * ((ls.length - (k + 1) : ℕ) : ℝ)
  | [], k, hk, _, _, _ => by
    obtain rfl : k = 0 := by simpa using hk
    simp
  | s₁ :: tail, 0, _, _, hls, hih => by
    classical
    rw [P.expectedRemRehashes_cons, List.length_cons,
      ite_eq_right (Nat.zero_ne_add_one tail.length), Nat.add_sub_cancel]
    have htl : ∀ s ∈ tail, P.validPrimBounds ℓ s := fun s hs => hls s (List.mem_cons_of_mem s₁ hs)
    split_ifs with hg1
    · have hrec := expectedRemRehashes_le_of_survive hN_pos g tail 0 (Nat.zero_le _)
        (by simp) htl (fun s' t' ht' => hih s' t' (ht'.trans (Nat.lt_succ_self _)))
      split_ifs at hrec
      · exact hrec.trans (by positivity)
      · cast_linarith [Nat.sub_le tail.length 1]
    · have hmul := mul_le_mul_of_nonneg_left
        (hih s₁ tail (Nat.lt_succ_self _) (hls s₁ List.mem_cons_self) htl) hN_pos.le
      rwa [mul_add, mul_one, mul_div_cancel₀ _ hN_pos.ne'] at hmul
  | s₁ :: tail, k + 1, hk, hsurv, hls, hih => by
    classical
    rw [P.expectedRemRehashes_cons, ite_eq_left (hsurv s₁ (by simp))]
    simpa only [List.length_cons, Nat.add_right_cancel_iff, Nat.add_sub_add_right] using
      expectedRemRehashes_le_of_survive hN_pos g tail k (Nat.le_of_succ_le_succ hk)
        (fun s hs => hsurv s (by simp [hs]))
        (fun s hs => hls s (List.mem_cons_of_mem s₁ hs))
        (fun s' t' ht' => hih s' t' (ht'.trans (Nat.lt_succ_self _)))

private theorem sum_expectedRemRehashes_le_of_ih (hcr : P.ConcentrationReady) {ℓ : ℕ}
    (hℓ : ℓ ≤ P.depth) {s₀ : Finset (P.PrimId ℓ)} {ss : List (Finset (P.PrimId ℓ))}
    (h0 : P.validPrimBounds ℓ s₀) (hss : ∀ s ∈ ss, P.validPrimBounds ℓ s)
    (hih : ∀ s₁ tail, tail.length < ss.length → P.validPrimBounds ℓ s₁ →
      (∀ s ∈ tail, P.validPrimBounds ℓ s) →
      P.expectedSubseqSuccesses ℓ s₁ tail ≤ 1 + 20 * (tail.length : ℝ) / (P.nFloor ℓ : ℝ) ^ 2) :
    let G₀ := open scoped Classical in
      Finset.univ.filter fun g : P.NodeSeed ℓ => P.IsGoodNodeSeed ℓ g s₀
    ∑ g ∈ G₀, (P.nFloor ℓ : ℝ) ^ 2 * P.expectedRemRehashes ℓ ss g ≤
      20 * (ss.length : ℝ) * (#G₀ : ℝ) := by
  classical
  intro G₀
  set W := P.rehashWindow ℓ
  have hN36_nat : 36 ≤ (P.nFloor ℓ) ^ 2 := by nlinarith [hcr.six_le_nFloor ℓ hℓ]
  obtain ⟨hW_lo_nat, hW_hi_nat⟩ : (P.nFloor ℓ) ^ 2 ≤ 10 * W ∧ 10 * W ≤ (P.nFloor ℓ) ^ 2 + 9 := by
    dsimp only [W, rehashWindow]
    omega
  set N : ℝ := (P.nFloor ℓ : ℝ) ^ 2 with hN
  have hN_pos : 0 < N := by cast_linarith
  have hb0 (g : P.NodeSeed ℓ) : N * P.expectedRemRehashes ℓ ss g ≤ N + 20 * (ss.length : ℝ) := by
    have hb := P.expectedRemRehashes_le_of_survive hN_pos g ss 0 (Nat.zero_le _) (by simp) hss hih
    split_ifs at hb
    · linarith
    · cast_linarith [Nat.sub_le ss.length 1]
  by_cases hTW : ss.length ≤ W
  · let p : P.NodeSeed ℓ → Prop := fun g => ∃ s ∈ ss, ¬ P.IsGoodNodeSeed ℓ g s
    have hNB_r : (N - 3) * (#(G₀.filter p) : ℝ) ≤ 3 * (ss.length : ℝ) * (#G₀ : ℝ) := by
      simpa only [Nat.cast_sub (by omega : 3 ≤ (P.nFloor ℓ) ^ 2), Nat.cast_pow, Nat.cast_ofNat]
        using (show (((P.nFloor ℓ) ^ 2 - 3 : ℕ) : ℝ) * (#(G₀.filter p) : ℝ) ≤
            3 * (ss.length : ℝ) * (#G₀ : ℝ) by
          exact_mod_cast P.card_goodNodeSeed_fails_after_le hcr hℓ h0 hss)
    have hsum := sum_le_of_filter_bounds G₀ p (fun g => N * P.expectedRemRehashes ℓ ss g) (4 * N) 0
      (fun g _ _ => (hb0 g).trans (by cast_linarith))
      (fun g _ hnp => by
        have hb := P.expectedRemRehashes_le_of_survive hN_pos g ss ss.length le_rfl
          (fun s hs => by_contra fun hb => hnp ⟨s, List.mem_of_mem_take hs, hb⟩) hss hih
        rwa [ite_eq_left rfl] at hb)
    cast_nlinarith
  · have hW_lt : W + 1 ≤ ss.length := by omega
    let p : P.NodeSeed ℓ → Prop := fun g => ∃ s ∈ ss.take W, ¬ P.IsGoodNodeSeed ℓ g s
    have h2BW : 2 * (#(G₀.filter p) : ℝ) ≤ (#G₀ : ℝ) := by
      exact_mod_cast P.two_mul_card_fails_le_of_le_window hcr hℓ h0
        (fun s hs => hss s (List.mem_of_mem_take hs)) (List.length_take_le W ss)
    have hsum := sum_le_of_filter_bounds G₀ p (fun g => N * P.expectedRemRehashes ℓ ss g)
      (N + 20 * (ss.length : ℝ)) (20 * (ss.length : ℝ) - N) (fun g _ _ => hb0 g)
      (fun g _ hnp => by
        have hb := P.expectedRemRehashes_le_of_survive hN_pos g ss W (by omega)
          (fun s hs => by_contra fun hb => hnp ⟨s, hs, hb⟩) hss hih
        rw [ite_eq_right (by omega : W ≠ ss.length), Nat.cast_sub hW_lt, Nat.cast_add,
          Nat.cast_one] at hb
        cast_linarith)
    cast_nlinarith

private theorem expectedSubseqSuccesses_le_length (hcr : P.ConcentrationReady) {ℓ : ℕ}
    (hℓ : ℓ ≤ P.depth) :
    ∀ (n : ℕ) (s₀ : Finset (P.PrimId ℓ)) (ss : List (Finset (P.PrimId ℓ))),
      ss.length = n → P.validPrimBounds ℓ s₀ → (∀ s ∈ ss, P.validPrimBounds ℓ s) →
      P.expectedSubseqSuccesses ℓ s₀ ss ≤ 1 + 20 * (ss.length : ℝ) / (P.nFloor ℓ : ℝ) ^ 2 := by
  classical
  have hN_pos : (0 : ℝ) < (P.nFloor ℓ : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (P.nFloor_pos ℓ hℓ))
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro s₀ ss rfl h0 hss
    dsimp only [expectedSubseqSuccesses]
    obtain ⟨g₀, hg₀⟩ := P.exists_isGoodNodeSeed hcr hℓ s₀ h0.1 h0.2
    have hG₀_real : (0 : ℝ) < (#(Finset.univ.filter fun g : P.NodeSeed ℓ =>
        P.IsGoodNodeSeed ℓ g s₀) : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨g₀, mem_filter.mpr ⟨Finset.mem_univ g₀, hg₀⟩⟩)
    have hsum_goal := P.sum_expectedRemRehashes_le_of_ih hcr hℓ h0 hss
      fun s₁ tail ht => ih tail.length ht s₁ tail rfl
    dsimp only at hsum_goal
    rw [← Finset.mul_sum] at hsum_goal
    exact add_le_add le_rfl ((div_le_div_iff₀ hG₀_real hN_pos).mpr (by linarith))

private theorem expectedRemRehashes_destutter'_tail (ℓ : ℕ) :
    ∀ (ss : List (Finset (P.PrimId ℓ))) (s₀ : Finset (P.PrimId ℓ)) (g : P.NodeSeed ℓ),
      P.IsGoodNodeSeed ℓ g s₀ →
      P.expectedRemRehashes ℓ ss g =
        P.expectedRemRehashes ℓ (ss.destutter' (· ≠ ·) s₀).tail g
  | [], _, _, _ => rfl
  | s₁ :: tail, s₀, g, hg0 => by
    classical
    by_cases h10 : s₀ = s₁
    · subst h10
      rw [List.destutter'_cons_neg tail (not_not.mpr rfl), P.expectedRemRehashes_cons,
        ite_eq_left hg0]
      exact expectedRemRehashes_destutter'_tail ℓ tail s₀ g hg0
    · have hd_eq : ((s₁ :: tail).destutter' (· ≠ ·) s₀).tail =
          s₁ :: (tail.destutter' (· ≠ ·) s₁).tail := by
        rw [List.destutter'_cons_pos tail h10, List.tail_cons]
        simpa only [head_destutter'] using
          (List.cons_head_tail (List.destutter'_ne_nil tail (· ≠ ·))).symm
      rw [hd_eq, P.expectedRemRehashes_cons, P.expectedRemRehashes_cons]
      split_ifs with hg1
      · exact expectedRemRehashes_destutter'_tail ℓ tail s₁ g hg1
      · dsimp only [expectedSubseqSuccesses]
        congr 2
        exact Finset.sum_congr rfl fun g' hg' =>
          expectedRemRehashes_destutter'_tail ℓ tail s₁ g' (mem_filter.mp hg').2

/-- Stutter-invariant online subsequence rehash bound (original consequence under
`P.ConcentrationReady`): expected successful rehashes across `(s₀, ss)` are at most
`1 + 20 * listChanges s₀ ss / (nFloor ℓ) ^ 2`. -/
theorem expectedSubseqSuccesses_le (hcr : P.ConcentrationReady) {ℓ : ℕ}
    (hℓ : ℓ ≤ P.depth) (s₀ : Finset (P.PrimId ℓ)) (ss : List (Finset (P.PrimId ℓ)))
    (h0 : P.validPrimBounds ℓ s₀) (hss : ∀ s ∈ ss, P.validPrimBounds ℓ s) :
    P.expectedSubseqSuccesses ℓ s₀ ss ≤
      1 + 20 * (listChanges s₀ ss : ℝ) / (P.nFloor ℓ : ℝ) ^ 2 := by
  classical
  have heq : P.expectedSubseqSuccesses ℓ s₀ ss =
      P.expectedSubseqSuccesses ℓ s₀ (ss.destutter' (· ≠ ·) s₀).tail := by
    dsimp only [expectedSubseqSuccesses]
    congr 2
    exact Finset.sum_congr rfl fun g hg =>
      P.expectedRemRehashes_destutter'_tail ℓ ss s₀ g (mem_filter.mp hg).2
  rw [heq]
  exact P.expectedSubseqSuccesses_le_length hcr hℓ _ s₀ _ rfl h0 fun s hs =>
    (List.mem_cons.mp ((List.destutter'_sublist ss (· ≠ ·) s₀).subset
      (List.mem_of_mem_tail hs))).elim (fun h => h ▸ h0) (hss s)

end TreeSchedule

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
