/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.Params
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.Probability
import Mathlib.Tactic.Ring

/-!
# Dual-Epoch Event Windows, Prefix Coverage, Capacity Hysteresis, and Padded `1 · OPT` Space Bounds

Pure event-log windowing, prefix-monotone window coverage, `1 · OPT + O(n log log n)` padded
dual-epoch word-space accounting, and deterministic dual-epoch rebuild capacity hysteresis for the
resizable succinct high-probability dynamic dictionary tracked by `#3167` and `#5356`. All
definitions and theorems in this module are **original**, motivated by [Bender, Farach-Colton,
J. Kuszmaul, and W. Kuszmaul, SOSA 2024, Sections 3–6][BenderFarachColtonKuszmaulKuszmaul2024].

1. **Event-log to `EpochWindowSpec` bridge (`EpochUpdate`, `EpochUpdate.windowOfEvents`):**
   Maps any deterministic update sequence `evs` of length at most `4 * N` whose live domain stays
   bounded by `N` at every prefix to an oblivious `EpochWindowSpec U N`, grouped into sub-epochs
   every `qEpochWhp N = (slabScale N) ^ 18` fresh insertions.
2. **Prefix-monotone window coverage (`WindowCovers`):**
   Certifies that an oblivious `EpochWindowSpec U N` covers every snapshot, sub-epoch union, and
   draining batch of a prefix `evs`, with prefix monotonicity `WindowCovers.of_append` and
   canonical realization `windowCovers_windowOfEvents`.
3. **Metadata ratio and padded `1 · OPT` dual-epoch space bounds (`dualPaddedWords`):**
   Proves `epochMetaWordsWhp c w N ≤ N + 120` whenever `N ≤ 2 ^ w` and bounds the worst-case
   dual-epoch padded footprint `dualPaddedWords c U V w nSrc nDst n_t` inside
   `Dynamic.succinctWords (whpResizableSpaceFactor c) whpResizableSpaceConst U V w n_t`.
4. **Deterministic capacity hysteresis and trigger rules (`dualTriggerCap`, `DualIdleSafe`,
   `DualPostUpdateSafe`, `active_rebuild_safe`):**
   Proves that trigger-selected target capacities preserve `EpochCapSafe` on both epochs and
   restore `DualIdleSafe` on the destination epoch across every cardinality drift within
   `max (whpThreshold c) nSrc / 16`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.EpochUpdate`,
  `EpochUpdate.eval`, `EpochUpdate.liveDom`, `EpochUpdate.freshCount`, `EpochUpdate.freshBatch`,
  `EpochUpdate.subStart`, `EpochUpdate.windowOfEvents`: pure event-log semantics and canonical
  oblivious epoch window construction.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.WindowCovers`: prefix-monotone
  coverage predicate connecting an update prefix to an `EpochWindowSpec U N`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.rootHdrWhp`,
  `whpResizableSpaceFactor`, `whpResizableSpaceConst`, `dualPaddedWords`: dual-epoch root header,
  redundancy constants, and padded footprint word count.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.dualTriggerCap`, `DualIdleSafe`,
  `DualPostUpdateSafe`: seed-independent rebuild trigger rule and resting/post-update capacity
  invariants.

## Main results

* `four_le_qEpochWhp`, `two_mul_qEpochWhp_le`: lower and upper bounds on the sub-epoch batch size
  `qEpochWhp N`.
* `EpochUpdate.liveDom_take_subset_subStart_union`, `EpochUpdate.eval_take_mem_allKeys`:
  sub-epoch live-domain containment and key-universe containment along event prefixes.
* `WindowCovers.of_append`, `windowCovers_windowOfEvents`: prefix monotonicity and canonical
  coverage of `EpochUpdate.windowOfEvents`.
* `sixtyThousand_mul_ell_le_log`, `epochMetaWordsWhp_le_self`, `dualPaddedWords_le_succinctWords`:
  metadata-width ratio bounds and `1 · OPT` padded dual-epoch succinct word bound.
* `whpThreshold_ge_pow20`, `dualIdleSafe_empty`, `dualIdleSafe_to_epochCapSafe`,
  `dualPostUpdateSafe_of_idle`, `active_rebuild_safe`: hysteresis preservation and drift-tolerant
  active rebuild safety.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 3–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Finset

/-! ## Section 1: Pure `EpochUpdate` Log to `EpochWindowSpec` -/

/-- `qEpochWhp N = (slabScale N) ^ 18` is at least `4` for every `N`. -/
theorem four_le_qEpochWhp (N : ℕ) : 4 ≤ qEpochWhp N := by
  have hL : 2 ≤ slabScale N := two_le_slabScale N
  calc 4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) (by decide)
    _ ≤ slabScale N ^ 18 := Nat.pow_le_pow_left hL 18

/-- Above the WHP threshold, `2 * qEpochWhp N ≤ N`. -/
theorem two_mul_qEpochWhp_le {c N : ℕ} (hth : whpThreshold c ≤ N) :
    2 * qEpochWhp N ≤ N :=
  calc 2 * qEpochWhp N
      ≤ slabScale N * (slabScale N) ^ 18 := Nat.mul_le_mul_right _ (two_le_slabScale N)
    _ = (slabScale N) ^ 19 := (@Nat.pow_succ' (slabScale N) 18).symm
    _ ≤ (slabScale N) ^ 96 := Nat.pow_le_pow_right (slabScale_pos N) (by decide)
    _ ≤ N := slabScale_pow96_le hth

/-- Basic epoch-level mutation event tracked for building `EpochWindowSpec`. -/
inductive EpochUpdate (U V : ℕ) where
  /-- Insert or overwrite `(u, v)`. -/
  | insert (u : Fin U) (v : Fin V)
  /-- Delete `u` (no-op if absent). -/
  | delete (u : Fin U)

namespace EpochUpdate

/-- Target key touched by an `EpochUpdate`. -/
@[expose] def key {U V : ℕ} : EpochUpdate U V → Fin U
  | insert u _ => u
  | delete u => u

/-- Single-step update of an abstract dictionary map `s : Fin U → Option (Fin V)`. -/
@[expose] def apply {U V : ℕ} (s : Fin U → Option (Fin V)) :
    EpochUpdate U V → Fin U → Option (Fin V)
  | insert u v => Function.update s u (some v)
  | delete u => Function.update s u none

/-- Replay a list of updates starting from the empty dictionary `fun _ => none`. -/
@[expose] def eval {U V : ℕ} (evs : List (EpochUpdate U V)) : Fin U → Option (Fin V) :=
  evs.foldl apply (fun _ => none)

/-- Live domain `Finset` of `s : Fin U → Option (Fin V)`. -/
@[expose] def liveDom {U V : ℕ} (s : Fin U → Option (Fin V)) : Finset (Fin U) :=
  Finset.univ.filter fun u => s u ≠ none

/-- Evaluating the empty update list yields the empty dictionary. -/
@[simp] theorem eval_nil (U V : ℕ) : eval (U := U) (V := V) [] = fun _ => none := rfl

/-- Appending a single update applies it to the result of evaluating the prefix. -/
theorem eval_append_singleton {U V : ℕ} (evs : List (EpochUpdate U V)) (e : EpochUpdate U V) :
    eval (evs ++ [e]) = apply (eval evs) e := by
  simp only [eval, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Taking `k + 1` updates applies the `k`-th update to the `k`-prefix evaluation. -/
theorem eval_take_succ {U V : ℕ} {evs : List (EpochUpdate U V)} {k : ℕ} (hk : k < evs.length) :
    eval (evs.take (k + 1)) = apply (eval (evs.take k)) evs[k] := by
  rw [List.take_succ_eq_append_getElem hk, eval_append_singleton]

/-- A key belongs to `liveDom s` iff `s u ≠ none`. -/
theorem mem_liveDom_iff {U V : ℕ} (s : Fin U → Option (Fin V)) (u : Fin U) :
    u ∈ liveDom s ↔ s u ≠ none := by
  simp only [liveDom, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Indicator `true` iff step `k` of `evs` is a fresh-key insertion
(`eval (evs.take k) u = none`). -/
@[expose] def isFreshAt {U V : ℕ} (evs : List (EpochUpdate U V)) (k : ℕ) : Bool :=
  if hk : k < evs.length then
    match evs[k] with
    | insert u _ => decide (eval (evs.take k) u = none)
    | delete _ => false
  else false

/-- Number of fresh-key insertions strictly before step `k` in `evs`. -/
@[expose] def freshCount {U V : ℕ} (evs : List (EpochUpdate U V)) (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun i => isFreshAt evs i = true).card

/-- Zero steps contain zero fresh-key insertions. -/
theorem freshCount_zero {U V : ℕ} (evs : List (EpochUpdate U V)) : freshCount evs 0 = 0 := by
  simp only [freshCount, Finset.range_zero, Finset.filter_empty, Finset.card_empty]

/-- Step-by-step recurrence for `freshCount`. -/
theorem freshCount_succ {U V : ℕ} (evs : List (EpochUpdate U V)) (k : ℕ) :
    freshCount evs (k + 1) = freshCount evs k + if isFreshAt evs k = true then 1 else 0 := by
  unfold freshCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_filter, Finset.mem_range,
      lt_self_iff_false, false_and, not_false_eq_true])]
  · rfl

/-- `freshCount evs` is monotone in the prefix length. -/
theorem freshCount_mono {U V : ℕ} (evs : List (EpochUpdate U V)) {a b : ℕ} (hab : a ≤ b) :
    freshCount evs a ≤ freshCount evs b := by
  unfold freshCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))

/-- At most `k` fresh-key insertions occur strictly before step `k`. -/
theorem freshCount_le {U V : ℕ} (evs : List (EpochUpdate U V)) (k : ℕ) :
    freshCount evs k ≤ k := by
  calc freshCount evs k ≤ (Finset.range k).card := Finset.card_filter_le _ _
    _ = k := Finset.card_range k

private theorem card_freshBucket_le {U V : ℕ} (evs : List (EpochUpdate U V)) {Q : ℕ}
    (hQ : 0 < Q) (e : ℕ) :
    ((Finset.range evs.length).filter
      fun i => isFreshAt evs i = true ∧ freshCount evs i / Q = e).card ≤ Q := by
  let S := (Finset.range evs.length).filter
    fun i => isFreshAt evs i = true ∧ freshCount evs i / Q = e
  have hinj : Set.InjOn (fun i => freshCount evs i % Q) (S : Set ℕ) := by
    intro i hi j hj heq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hi hj
    obtain ⟨_, hi_fr, hi_div⟩ := hi
    obtain ⟨_, hj_fr, hj_div⟩ := hj
    have hmod : freshCount evs i % Q = freshCount evs j % Q := heq
    have hsame : freshCount evs i = freshCount evs j := by
      have hi_d := Nat.div_add_mod (freshCount evs i) Q
      have hj_d := Nat.div_add_mod (freshCount evs j) Q
      rw [← hi_d, ← hj_d, hi_div, hj_div, hmod]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hst := freshCount_succ evs i
      have hmo := freshCount_mono evs (show i + 1 ≤ j by omega)
      simp only [hi_fr, ↓reduceIte] at hst
      omega
    · rfl
    · have hst := freshCount_succ evs j
      have hmo := freshCount_mono evs (show j + 1 ≤ i by omega)
      simp only [hj_fr, ↓reduceIte] at hst
      omega
  calc S.card
      ≤ (Finset.range Q).card :=
        Finset.card_le_card_of_injOn (fun i => freshCount evs i % Q)
          (fun _ _ => by
            simp only [Finset.mem_coe, Finset.mem_range]
            exact Nat.mod_lt _ hQ)
          hinj
    _ = Q := Finset.card_range Q

/-- `Finset` of keys freshly inserted during sub-epoch index `e` (`freshCount evs i / Q = e`). -/
@[expose] def freshBatch {U V : ℕ} (evs : List (EpochUpdate U V))
    (Q e : ℕ) : Finset (Fin U) :=
  (Finset.univ.filter fun i : Fin evs.length =>
    isFreshAt evs i.val = true ∧ freshCount evs i.val / Q = e).image fun i => evs[i.val].key

private theorem card_freshBatch_le {U V : ℕ} (evs : List (EpochUpdate U V))
    {Q : ℕ} (hQ : 0 < Q) (e : ℕ) :
    (freshBatch evs Q e).card ≤ Q := by
  refine Finset.card_image_le.trans ?_
  let S_fin : Finset (Fin evs.length) := Finset.univ.filter fun i =>
    isFreshAt evs i.val = true ∧ freshCount evs i.val / Q = e
  let S_nat : Finset ℕ := (Finset.range evs.length).filter fun i =>
    isFreshAt evs i = true ∧ freshCount evs i / Q = e
  have hle : S_fin.card ≤ S_nat.card :=
    Finset.card_le_card_of_injOn Fin.val
      (fun i hi => by
        simp only [S_fin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [S_nat, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        exact ⟨i.isLt, hi⟩)
      (fun _ _ _ _ h => Fin.ext h)
  exact hle.trans (card_freshBucket_le evs hQ e)

open Classical in
/-- Earliest prefix index `k ≤ evs.length` with `e * Q ≤ freshCount evs k` (or `evs.length`). -/
@[expose] noncomputable def subStart {U V : ℕ} (evs : List (EpochUpdate U V))
    (Q e : ℕ) : ℕ :=
  if h : ∃ k ≤ evs.length, e * Q ≤ freshCount evs k then
    Nat.find h
  else
    evs.length

private theorem subStart_le_len {U V : ℕ} (evs : List (EpochUpdate U V)) (Q e : ℕ) :
    subStart evs Q e ≤ evs.length := by
  unfold subStart
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

private theorem subStart_le_of_eq {U V : ℕ} {evs : List (EpochUpdate U V)} {Q k : ℕ}
    (hk : k ≤ evs.length) :
    subStart evs Q (freshCount evs k / Q) ≤ k := by
  have hm : (freshCount evs k / Q) * Q ≤ freshCount evs k := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le _ _
  have hex : ∃ j ≤ evs.length, freshCount evs k / Q * Q ≤ freshCount evs j := ⟨k, hk, hm⟩
  unfold subStart
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨hk, hm⟩

private theorem subStart_fresh_div {U V : ℕ} {evs : List (EpochUpdate U V)} {Q i e : ℕ}
    (hQ : 0 < Q) (hi_lo : subStart evs Q e ≤ i) (hi_hi : i < evs.length)
    (hle : freshCount evs i / Q ≤ e) :
    freshCount evs i / Q = e := by
  by_cases hex : ∃ k ≤ evs.length, e * Q ≤ freshCount evs k
  · have hge : e * Q ≤ freshCount evs (subStart evs Q e) := by
      unfold subStart
      simp only [hex, ↓reduceDIte]
      exact (Nat.find_spec hex).2
    have hmo := freshCount_mono evs hi_lo
    have hdiv : e ≤ freshCount evs i / Q := by
      rw [Nat.le_div_iff_mul_le hQ]
      omega
    omega
  · unfold subStart at hi_lo
    simp only [hex, ↓reduceDIte] at hi_lo
    omega

private theorem freshCount_eq_of_length_le {U V : ℕ} (evs : List (EpochUpdate U V)) {k : ℕ}
    (hk : evs.length ≤ k) : freshCount evs k = freshCount evs evs.length := by
  unfold freshCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hf⟩
    by_cases hi : i < evs.length
    · exact ⟨hi, hf⟩
    · unfold isFreshAt at hf
      simp only [hi, ↓reduceDIte, Bool.false_eq_true] at hf
  · rintro ⟨hi, hf⟩
    exact ⟨lt_of_lt_of_le hi hk, hf⟩

/-- Every live key after `k` updates was either already live at
`subStart evs Q (freshCount evs k / Q)` or freshly inserted during sub-epoch
`freshCount evs k / Q`. -/
theorem liveDom_take_subset_subStart_union {U V : ℕ} (evs : List (EpochUpdate U V))
    {Q k : ℕ} (hQ : 0 < Q) :
    liveDom (eval (evs.take k)) ⊆
      liveDom (eval (evs.take (subStart evs Q (freshCount evs k / Q)))) ∪
        freshBatch evs Q (freshCount evs k / Q) := by
  have hnorm : evs.take k = evs.take (min k evs.length) ∧
      freshCount evs k = freshCount evs (min k evs.length) := by
    rcases le_total k evs.length with h | h
    · rw [Nat.min_eq_left h]
      exact ⟨rfl, rfl⟩
    · rw [Nat.min_eq_right h, List.take_of_length_le h, List.take_of_length_le le_rfl,
        freshCount_eq_of_length_le evs h]
      exact ⟨rfl, rfl⟩
  rw [hnorm.1, hnorm.2]
  set k' := min k evs.length
  have hk' : k' ≤ evs.length := Nat.min_le_right _ _
  set e := freshCount evs k' / Q
  set s₀ := subStart evs Q e
  have hs₀ : s₀ ≤ k' := subStart_le_of_eq hk'
  intro u hu
  rw [mem_liveDom_iff] at hu
  have haux : ∀ j, s₀ ≤ j → j ≤ k' → eval (evs.take j) u ≠ none →
      u ∈ liveDom (eval (evs.take s₀)) ∪ freshBatch evs Q e := by
    intro j hj_lo hj_hi hne
    induction j with
    | zero =>
      rw [show s₀ = 0 by omega]
      exact Finset.mem_union_left _ ((mem_liveDom_iff _ _).mpr hne)
    | succ m ih =>
      by_cases hsm : s₀ = m + 1
      · rw [hsm]
        exact Finset.mem_union_left _ ((mem_liveDom_iff _ _).mpr hne)
      · have hm_lt : m < evs.length := by omega
        rw [eval_take_succ hm_lt] at hne
        cases hm_ev : evs[m] with
        | delete u' =>
          simp only [hm_ev, apply] at hne
          by_cases heq : u = u'
          · subst heq
            simp only [Function.update_self, ne_eq, not_true_eq_false] at hne
          · rw [Function.update_of_ne heq] at hne
            exact ih (by omega) (by omega) hne
        | insert u' v' =>
          simp only [hm_ev, apply] at hne
          by_cases heq : u = u'
          · subst heq
            by_cases hprev : eval (evs.take m) u = none
            · refine Finset.mem_union_right _ ?_
              unfold freshBatch
              have hfr_eq : isFreshAt evs m = true := by
                unfold isFreshAt
                simp only [hm_lt, ↓reduceDIte, hm_ev, hprev, decide_true]
              exact Finset.mem_image.mpr ⟨⟨m, hm_lt⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hfr_eq, subStart_fresh_div hQ (by omega : s₀ ≤ m) hm_lt
                  (Nat.div_le_div_right (freshCount_mono evs (by omega : m ≤ k')))⟩,
                by simp only [hm_ev, key]⟩
            · exact ih (by omega) (by omega) hprev
          · rw [Function.update_of_ne heq] at hne
            exact ih (by omega) (by omega) hne
  exact haux k' hs₀ le_rfl hu

/-- Every key live after `k` steps appears as the key of some event in `evs`. -/
theorem eval_take_mem_allKeys {U V : ℕ} (evs : List (EpochUpdate U V))
    {k : ℕ} {u : Fin U} (hu : eval (evs.take k) u ≠ none) :
    ∃ i : Fin evs.length, evs[i.val].key = u := by
  induction k with
  | zero => simp only [List.take_zero, eval_nil, ne_eq, not_true_eq_false] at hu
  | succ m ih =>
    by_cases hm : m < evs.length
    · rw [eval_take_succ hm] at hu
      cases he : evs[m] with
      | delete u' =>
        simp only [he, apply] at hu
        by_cases heq : u = u'
        · subst heq
          simp only [Function.update_self, ne_eq, not_true_eq_false] at hu
        · rw [Function.update_of_ne heq] at hu
          exact ih hu
      | insert u' v' =>
        simp only [he, apply] at hu
        by_cases heq : u = u'
        · subst heq
          exact ⟨⟨m, hm⟩, by simp only [he, key]⟩
        · rw [Function.update_of_ne heq] at hu
          exact ih hu
    · rw [List.take_of_length_le (by omega : evs.length ≤ m + 1),
        ← List.take_of_length_le (by omega : evs.length ≤ m)] at hu
      exact ih hu

private theorem liveDom_take_subset_allKeys {U V : ℕ} (evs : List (EpochUpdate U V)) (k : ℕ) :
    liveDom (eval (evs.take k)) ⊆ Finset.univ.image (fun i : Fin evs.length => evs[i.val].key) := by
  intro u hu
  rw [mem_liveDom_iff] at hu
  obtain ⟨i, hi⟩ := eval_take_mem_allKeys evs hu
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩

private theorem freshBatch_subset_allKeys {U V : ℕ} (evs : List (EpochUpdate U V)) (Q e : ℕ) :
    freshBatch evs Q e ⊆ Finset.univ.image (fun i : Fin evs.length => evs[i.val].key) := by
  intro u hu
  unfold freshBatch at hu
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- Build an oblivious `EpochWindowSpec U N` from any deterministic update log `evs` of length
`≤ 4 * N` whose live dictionary size stays `≤ N` at every prefix. -/
@[expose] noncomputable def windowOfEvents {c U V N : ℕ}
    (hth : whpThreshold c ≤ N) (evs : List (EpochUpdate U V))
    (hlen : evs.length ≤ 4 * N)
    (hcard : ∀ k ≤ evs.length, (liveDom (eval (evs.take k))).card ≤ N) :
    EpochWindowSpec U N :=
  let Q := qEpochWhp N
  { allKeys := Finset.univ.image fun i : Fin evs.length => evs[i.val].key
    numSnaps := evs.length + 1
    snaps := fun t => liveDom (eval (evs.take t.val))
    numSubs := evs.length / Q + 2
    subUnions := fun e =>
      liveDom (eval (evs.take (subStart evs Q e.val))) ∪
        freshBatch evs Q e.val ∪
        (if e.val = 0 then ∅ else freshBatch evs Q (e.val - 1))
    subBatches := fun e => if e.val = 0 then ∅ else freshBatch evs Q (e.val - 1)
    card_allKeys_le := by
      calc (Finset.univ.image fun i : Fin evs.length => evs[i.val].key).card
          ≤ (Finset.univ : Finset (Fin evs.length)).card := Finset.card_image_le
        _ = evs.length := Fintype.card_fin _
        _ ≤ 8 * N := by omega
    numSnaps_le := by omega
    snap_sub := fun t => by exact liveDom_take_subset_allKeys evs t.val
    card_snap_le := fun t => hcard t.val (Nat.lt_succ_iff.mp t.isLt)
    numSubs_le := by
      have hdiv : evs.length / Q ≤ evs.length / 4 :=
        Nat.div_le_div_left (four_le_qEpochWhp N) (by decide)
      have hN_pos : 1 ≤ N := (whpThreshold_pos c).trans_le hth
      omega
    subUnion_sub := fun e => by
      refine Finset.union_subset
        (Finset.union_subset (liveDom_take_subset_allKeys evs (subStart evs Q e.val))
          (freshBatch_subset_allKeys evs Q e.val)) ?_
      split_ifs
      · exact Finset.empty_subset _
      · exact freshBatch_subset_allKeys evs Q (e.val - 1)
    card_subUnion_le := fun e => by
      have hQpos : 0 < Q := lt_of_lt_of_le (by decide) (four_le_qEpochWhp N)
      have h2Q : 2 * Q ≤ N := two_mul_qEpochWhp_le hth
      have h1 : (liveDom (eval (evs.take (subStart evs Q e.val)))).card ≤ N :=
        hcard _ (subStart_le_len evs Q e.val)
      have h2 : (freshBatch evs Q e.val).card ≤ Q := card_freshBatch_le evs hQpos e.val
      have h3 : (if e.val = 0 then (∅ : Finset (Fin U)) else
          freshBatch evs Q (e.val - 1)).card ≤ Q := by
        split_ifs
        · simp only [Finset.card_empty, Nat.zero_le]
        · exact card_freshBatch_le evs hQpos (e.val - 1)
      have hu1 := Finset.card_union_le
        (liveDom (eval (evs.take (subStart evs Q e.val))) ∪ freshBatch evs Q e.val)
        (if e.val = 0 then ∅ else freshBatch evs Q (e.val - 1))
      have hu2 := Finset.card_union_le
        (liveDom (eval (evs.take (subStart evs Q e.val)))) (freshBatch evs Q e.val)
      omega
    subBatch_sub := fun _ => Finset.subset_union_right
    card_subBatch_le := fun e => by
      have hQpos : 0 < Q := lt_of_lt_of_le (by decide) (four_le_qEpochWhp N)
      split_ifs
      · simp only [Finset.card_empty, Nat.zero_le]
      · exact card_freshBatch_le evs hQpos (e.val - 1) }

/-- Explicit sub-epoch count of `windowOfEvents`. -/
@[simp] theorem windowOfEvents_numSubs {c U V N : ℕ}
    (hth : whpThreshold c ≤ N) (evs : List (EpochUpdate U V))
    (hlen : evs.length ≤ 4 * N)
    (hcard : ∀ k ≤ evs.length, (liveDom (eval (evs.take k))).card ≤ N) :
    (windowOfEvents hth evs hlen hcard).numSubs = evs.length / qEpochWhp N + 2 := rfl

end EpochUpdate

open EpochUpdate

/-! ## Section 2: Prefix-Monotone `WindowCovers` Invariant -/

/-- `WindowCovers evs win` certifies that an oblivious `EpochWindowSpec U N` covers the entire
prefix `evs : List (EpochUpdate U V)` (every snapshot, current sub-epoch union, and draining old
batch), with prefix monotonicity `WindowCovers (evs ++ extra) win → WindowCovers evs win`. -/
structure WindowCovers {U V N : ℕ}
    (evs : List (EpochUpdate U V)) (win : EpochWindowSpec U N) : Prop where
  /-- Every prefix snapshot index `0, ..., evs.length` lies inside `Fin win.numSnaps`. -/
  len_lt : evs.length < win.numSnaps
  /-- The current sub-epoch index lies inside `Fin win.numSubs`. -/
  sub_lt : freshCount evs evs.length / qEpochWhp N < win.numSubs
  /-- Every prefix live domain is contained in the corresponding window snapshot. -/
  snaps_cov : ∀ (t : Fin win.numSnaps), t.val ≤ evs.length →
    liveDom (EpochUpdate.eval (evs.take t.val)) ⊆ win.snaps t
  /-- Every active sub-epoch's starting live domain and fresh batch lie inside `win.subUnions`. -/
  unions_cov : ∀ (e : Fin win.numSubs), e.val ≤ freshCount evs evs.length / qEpochWhp N →
    liveDom (EpochUpdate.eval (evs.take (subStart evs (qEpochWhp N) e.val))) ∪
      freshBatch evs (qEpochWhp N) e.val ⊆ win.subUnions e
  /-- Every positive sub-epoch's previous fresh batch lies inside `win.subBatches`. -/
  batches_cov : ∀ (e : Fin win.numSubs), 0 < e.val →
    e.val ≤ freshCount evs evs.length / qEpochWhp N →
    freshBatch evs (qEpochWhp N) (e.val - 1) ⊆ win.subBatches e

/-- Appending events after `evs` does not change `isFreshAt` at indices `< evs.length`. -/
theorem isFreshAt_append_left {U V : ℕ} (evs extra : List (EpochUpdate U V)) {k : ℕ}
    (hk : k < evs.length) :
    isFreshAt (evs ++ extra) k = isFreshAt evs k := by
  unfold isFreshAt
  have hka : k < (evs ++ extra).length := by
    rw [List.length_append]
    omega
  simp only [hka, hk, ↓reduceDIte]
  have hget : (evs ++ extra)[k] = evs[k] := List.getElem_append_left hk
  have htake : (evs ++ extra).take k = evs.take k := List.take_append_of_le_length hk.le
  rw [hget, htake]

/-- Appending events after `evs` does not change `freshCount` at prefixes `k ≤ evs.length`. -/
theorem freshCount_append_left {U V : ℕ} (evs extra : List (EpochUpdate U V)) {k : ℕ}
    (hk : k ≤ evs.length) :
    freshCount (evs ++ extra) k = freshCount evs k := by
  unfold freshCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi, hf⟩
    exact ⟨hi, by rwa [← isFreshAt_append_left evs extra (lt_of_lt_of_le hi hk)]⟩
  · rintro ⟨hi, hf⟩
    exact ⟨hi, by rwa [isFreshAt_append_left evs extra (lt_of_lt_of_le hi hk)]⟩

/-- Appending events after `evs` preserves `subStart` for every sub-epoch reached within `evs`. -/
theorem subStart_append_left {U V : ℕ} (evs extra : List (EpochUpdate U V)) {Q e : ℕ}
    (hge : e * Q ≤ freshCount evs evs.length) :
    subStart (evs ++ extra) Q e = subStart evs Q e := by
  have hlen_le : evs.length ≤ (evs ++ extra).length := by
    rw [List.length_append]
    exact Nat.le_add_right _ _
  have hex1 : ∃ k ≤ evs.length, e * Q ≤ freshCount evs k := ⟨evs.length, le_rfl, hge⟩
  have hex2 : ∃ k ≤ (evs ++ extra).length, e * Q ≤ freshCount (evs ++ extra) k :=
    ⟨evs.length, hlen_le, by rwa [freshCount_append_left evs extra le_rfl]⟩
  unfold subStart
  simp only [hex2, hex1, ↓reduceDIte]
  have h1_le : Nat.find hex1 ≤ evs.length := (Nat.find_spec hex1).1
  have h2_le : Nat.find hex2 ≤ Nat.find hex1 :=
    Nat.find_min' hex2 ⟨h1_le.trans hlen_le, by
      rw [freshCount_append_left evs extra h1_le]
      exact (Nat.find_spec hex1).2⟩
  have h2_len : Nat.find hex2 ≤ evs.length := h2_le.trans h1_le
  have h1_le2 : Nat.find hex1 ≤ Nat.find hex2 :=
    Nat.find_min' hex1 ⟨h2_len, by
      rw [← freshCount_append_left evs extra h2_len]
      exact (Nat.find_spec hex2).2⟩
  omega

/-- Appending events after `evs` can only enlarge `freshBatch`. -/
theorem freshBatch_subset_append {U V : ℕ} (evs extra : List (EpochUpdate U V)) (Q e : ℕ) :
    freshBatch evs Q e ⊆ freshBatch (evs ++ extra) Q e := by
  intro u hu
  unfold freshBatch at hu ⊢
  obtain ⟨⟨i, hi⟩, hmem, rfl⟩ := Finset.mem_image.mp hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  have hia : i < (evs ++ extra).length := by
    rw [List.length_append]
    omega
  refine Finset.mem_image.mpr ⟨⟨i, hia⟩, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isFreshAt_append_left evs extra hi, freshCount_append_left evs extra hi.le]
    exact hmem
  · simp only [List.getElem_append_left hi]

/-- Key prefix monotonicity: any `EpochWindowSpec U N` covering `evs ++ extra` covers `evs`. -/
theorem WindowCovers.of_append {U V N : ℕ} {evs extra : List (EpochUpdate U V)}
    {win : EpochWindowSpec U N} (hc : WindowCovers (evs ++ extra) win) :
    WindowCovers evs win := by
  set Q := qEpochWhp N
  have hlen_le : evs.length ≤ (evs ++ extra).length := by
    rw [List.length_append]
    exact Nat.le_add_right _ _
  have hfr_le : freshCount evs evs.length ≤ freshCount (evs ++ extra) (evs ++ extra).length := by
    rw [← freshCount_append_left evs extra le_rfl]
    exact freshCount_mono (evs ++ extra) hlen_le
  have hdiv_le : freshCount evs evs.length / Q ≤
      freshCount (evs ++ extra) (evs ++ extra).length / Q :=
    Nat.div_le_div_right hfr_le
  exact
    { len_lt := lt_of_le_of_lt hlen_le hc.len_lt
      sub_lt := lt_of_le_of_lt hdiv_le hc.sub_lt
      snaps_cov := fun t ht => by
        have htk : (evs ++ extra).take t.val = evs.take t.val :=
          List.take_append_of_le_length ht
        simpa only [htk] using hc.snaps_cov t (ht.trans hlen_le)
      unions_cov := fun e he => by
        have hge : e.val * Q ≤ freshCount evs evs.length := by
          calc e.val * Q ≤ (freshCount evs evs.length / Q) * Q := Nat.mul_le_mul_right Q he
            _ ≤ freshCount evs evs.length := by
              rw [Nat.mul_comm]
              exact Nat.mul_div_le _ _
        have hss := subStart_append_left evs extra hge
        have hss_le : subStart evs Q e.val ≤ evs.length := subStart_le_len evs Q e.val
        have htake : (evs ++ extra).take (subStart (evs ++ extra) Q e.val) =
            evs.take (subStart evs Q e.val) := by
          rw [hss]
          exact List.take_append_of_le_length hss_le
        have hsub := hc.unions_cov e (he.trans hdiv_le)
        refine Finset.union_subset ?_ ?_
        · rw [← htake]
          exact Finset.Subset.trans Finset.subset_union_left hsub
        · exact (freshBatch_subset_append evs extra Q e.val).trans
            (Finset.Subset.trans Finset.subset_union_right hsub)
      batches_cov := fun e he0 he =>
        (freshBatch_subset_append evs extra Q (e.val - 1)).trans
          (hc.batches_cov e he0 (he.trans hdiv_le)) }

/-- The canonical window `windowOfEvents hth evs hlen hcard` covers `evs`. -/
theorem windowCovers_windowOfEvents {c U V N : ℕ}
    (hth : whpThreshold c ≤ N) (evs : List (EpochUpdate U V))
    (hlen : evs.length ≤ 4 * N)
    (hcard : ∀ k ≤ evs.length, (liveDom (EpochUpdate.eval (evs.take k))).card ≤ N) :
    WindowCovers evs (windowOfEvents hth evs hlen hcard) := by
  have hfr_le : freshCount evs evs.length ≤ evs.length := freshCount_le evs evs.length
  have hdiv : freshCount evs evs.length / qEpochWhp N ≤ evs.length / qEpochWhp N :=
    Nat.div_le_div_right hfr_le
  exact
    { len_lt := by
        simp only [windowOfEvents, Nat.lt_succ_self]
      sub_lt := by
        simp only [windowOfEvents]
        omega
      snaps_cov := fun t _ => by
        simp only [windowOfEvents, Finset.Subset.refl]
      unions_cov := fun e _ => by
        change liveDom (EpochUpdate.eval (evs.take (subStart evs (qEpochWhp N) e.val))) ∪
          freshBatch evs (qEpochWhp N) e.val ⊆
          liveDom (EpochUpdate.eval (evs.take (subStart evs (qEpochWhp N) e.val))) ∪
            freshBatch evs (qEpochWhp N) e.val ∪ _
        exact Finset.subset_union_left
      batches_cov := fun e he0 _ => by
        change freshBatch evs (qEpochWhp N) (e.val - 1) ⊆
          if e.val = 0 then ∅ else freshBatch evs (qEpochWhp N) (e.val - 1)
        simp only [Nat.pos_iff_ne_zero.mp he0, ↓reduceIte, Finset.Subset.refl] }

/-! ## Section 3: Metadata-Ratio and Padded `1 · OPT` Dual-Epoch Space Bounds -/

private theorem mul_le_two_pow_of_22 {k : ℕ} (hk : 22 ≤ k) : 180000 * k ≤ 2 ^ k := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 22 := ⟨k - 22, by omega⟩
  induction d with
  | zero => decide
  | succ d ih =>
    have hprev := ih (by omega)
    have hpow : 180000 ≤ 2 ^ (d + 22) :=
      calc 180000 ≤ 180000 * (d + 22) := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ 2 ^ (d + 22) := hprev
    rw [show d + 1 + 22 = (d + 22) + 1 by omega, Nat.pow_succ]
    omega

/-- At every large capacity `whpThreshold c ≤ N`, `60000 * Dynamic.logLogFactor N ≤ Nat.log 2 N`. -/
theorem sixtyThousand_mul_ell_le_log {c N : ℕ} (hth : whpThreshold c ≤ N) :
    60000 * Dynamic.logLogFactor N ≤ Nat.log 2 N := by
  have hm_ge : 6553600 ≤ Nat.log 2 N := (le_bMinWhp c).trans (bMinWhp_le_log hth)
  have hN_ge : 4 ≤ N := four_le_of_whpThreshold_le hth
  have hlt_clog : Nat.clog 2 N ≤ Nat.log 2 N + 1 :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (Nat.lt_pow_succ_log_self Nat.one_lt_two N).le
  have hL_le : Dynamic.logLogFactor N ≤ Nat.clog 2 (Nat.log 2 N + 1) := by
    unfold Dynamic.logLogFactor
    rw [max_eq_left hN_ge]
    exact Nat.clog_mono_right 2 hlt_clog
  set k := Dynamic.logLogFactor N
  by_cases hk : k ≤ 24
  · have : 60000 * k ≤ 60000 * 24 := Nat.mul_le_mul_left 60000 hk
    omega
  · have hlt_m : 2 ^ (k - 1) < Nat.log 2 N + 1 := by
      have hk_pos : 0 < k := Dynamic.one_le_logLogFactor N
      exact (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp (by omega)
    have hdom := mul_le_two_pow_of_22 (k := k - 1) (by omega)
    have h60 : 60000 * k ≤ 180000 * (k - 1) := by omega
    omega

/-- Whenever `N ≤ 2 ^ w`, `epochMetaWordsWhp c w N ≤ N + 120`. -/
theorem epochMetaWordsWhp_le_self {c w N : ℕ} (hNw : N ≤ 2 ^ w) :
    epochMetaWordsWhp c w N ≤ N + 120 := by
  by_cases hth : whpThreshold c ≤ N
  · have hbits := epochMetaWordsWhp_le_bits c w N
    have hw_ge : Nat.log 2 N ≤ w := by
      calc Nat.log 2 N ≤ Nat.log 2 (2 ^ w) := Nat.log_mono_right hNw
        _ = w := Nat.log_pow Nat.one_lt_two w
    have hratio := sixtyThousand_mul_ell_le_log hth
    have hmul : 60000 * N * Dynamic.logLogFactor N ≤ N * w := by
      calc 60000 * N * Dynamic.logLogFactor N
          = N * (60000 * Dynamic.logLogFactor N) := by ring
        _ ≤ N * Nat.log 2 N := Nat.mul_le_mul_left N hratio
        _ ≤ N * w := Nat.mul_le_mul_left N hw_ge
    have hdiv : (60000 * N * Dynamic.logLogFactor N + w - 1) / w ≤ N := by
      have h1 : 1 ≤ Dynamic.logLogFactor N := Dynamic.one_le_logLogFactor N
      have hw_pos : 0 < w := by omega
      rw [Nat.div_le_iff_le_mul_add_pred hw_pos, Nat.mul_comm w N]
      omega
    omega
  · unfold epochMetaWordsWhp
    simp only [Nat.lt_of_not_ge hth, ↓reduceIte, Nat.zero_le]

/-- Root control header size (`192` words) storing universe bounds, live counts, dual-epoch
rebuild control words, small-epoch headers, and two 64-word epoch parameter tables. -/
@[expose] def rootHdrWhp : ℕ := 192

/-- `c`-only redundancy multiplier on `n_t * Dynamic.logLogFactor n_t` covering both resting and
dual-epoch migration states (`12 * whpSpaceFactor c + 960000`). -/
@[expose] def whpResizableSpaceFactor (c : ℕ) : ℕ :=
  12 * whpSpaceFactor c + 960000

/-- Universal additive `w`-bit word slack (`1024` words, independent of `c`, `U`, `V`, `w`,
`n_t`). -/
@[expose] def whpResizableSpaceConst : ℕ := 1024

/-- Worst-case `1 · OPT` padded target frontier above `base` across every phase of a rebuild
`(nSrc, nDst)` at current live count `n_t`. -/
@[expose] def dualPaddedWords (c U V w nSrc nDst n_t : ℕ) : ℕ :=
  rootHdrWhp + max (epochMetaWordsWhp c w nSrc) (epochMetaWordsWhp c w nDst) +
    epochMetaWordsWhp c w nDst + 16 +
    packedWords n_t (max (epochItemBitsWhp c U V nSrc) (epochItemBitsWhp c U V nDst)) w

private theorem epochCapSafe_le_four_mul {threshold U N n_t : ℕ}
    (hsafe : EpochCapSafe threshold U N n_t) : N ≤ 4 * n_t := by
  by_cases hN0 : N = 0
  · subst hN0
    exact Nat.zero_le _
  · simp only [EpochCapSafe, hN0, ↓reduceIte] at hsafe
    obtain ⟨_, _, hN4⟩ := hsafe
    exact hN4.le

/-- **Padded Dual-Epoch `1 · OPT` Space Theorem (`dualPaddedWords_le_succinctWords`).**
Whenever both epochs satisfy `EpochCapSafe (whpThreshold c) U _ n_t`, the padded dual-epoch
footprint `dualPaddedWords c U V w nSrc nDst n_t` fits inside
`Dynamic.succinctWords (whpResizableSpaceFactor c) whpResizableSpaceConst U V w n_t`
(`1 · OPT + O(n_t log log n_t)`). -/
theorem dualPaddedWords_le_succinctWords {c U V w nSrc nDst n_t : ℕ}
    (hsrc : EpochCapSafe (whpThreshold c) U nSrc n_t)
    (hdst : EpochCapSafe (whpThreshold c) U nDst n_t) :
    dualPaddedWords c U V w nSrc nDst n_t ≤
      Dynamic.succinctWords (whpResizableSpaceFactor c) whpResizableSpaceConst U V w n_t := by
  set Bm := 960000 * n_t * Dynamic.logLogFactor n_t
  set wMax := max (epochItemBitsWhp c U V nSrc) (epochItemBitsWhp c U V nDst)
  have hm_src : epochMetaWordsWhp c w nSrc ≤ (Bm + w - 1) / w + 120 :=
    epochMetaWordsWhp_le_of_le_four_mul (epochCapSafe_le_four_mul hsrc)
  have hm_dst : epochMetaWordsWhp c w nDst ≤ (Bm + w - 1) / w + 120 :=
    epochMetaWordsWhp_le_of_le_four_mul (epochCapSafe_le_four_mul hdst)
  have hm_pad : max (epochMetaWordsWhp c w nSrc) (epochMetaWordsWhp c w nDst) ≤
      (Bm + w - 1) / w + 120 := max_le hm_src hm_dst
  have hmax_item : n_t * wMax ≤
      Dynamic.optBits U V n_t + (bMinWhp c + 48) * n_t * Dynamic.logLogFactor n_t := by
    rcases max_choice (epochItemBitsWhp c U V nSrc) (epochItemBitsWhp c U V nDst) with h | h
    · rw [show wMax = epochItemBitsWhp c U V nSrc from h]
      exact epochSafe_itemBits_le_optBits hsrc
    · rw [show wMax = epochItemBitsWhp c U V nDst from h]
      exact epochSafe_itemBits_le_optBits hdst
  have hfac : 1920048 + bMinWhp c ≤ whpResizableSpaceFactor c := by
    unfold whpResizableSpaceFactor whpSpaceFactor
    omega
  have hbits : Bm + Bm + n_t * wMax ≤
      Dynamic.optBits U V n_t + whpResizableSpaceFactor c * n_t * Dynamic.logLogFactor n_t :=
    calc Bm + Bm + n_t * wMax
        ≤ Bm + Bm +
            (Dynamic.optBits U V n_t + (bMinWhp c + 48) * n_t * Dynamic.logLogFactor n_t) :=
          Nat.add_le_add_left hmax_item _
      _ = Dynamic.optBits U V n_t + (1920048 + bMinWhp c) * n_t * Dynamic.logLogFactor n_t := by
          dsimp only [Bm]
          ring
      _ ≤ Dynamic.optBits U V n_t +
            whpResizableSpaceFactor c * n_t * Dynamic.logLogFactor n_t :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hfac)) _
  have h12 := ceil_div_add_le Bm Bm w
  have h123 := div_add_packedWords_le (Bm + Bm) 241 n_t wMax w
  have hdiv : (Bm + Bm + n_t * wMax + w - 1) / w ≤
      (Dynamic.optBits U V n_t + whpResizableSpaceFactor c * n_t * Dynamic.logLogFactor n_t +
        w - 1) / w := Nat.div_le_div_right (by omega)
  unfold dualPaddedWords rootHdrWhp Dynamic.succinctWords whpResizableSpaceConst
  dsimp only [wMax] at h123 hdiv
  omega

/-! ## Section 4: Deterministic Dual-Epoch Hysteresis and Trigger Rules -/

/-- Deterministic resting-to-rebuild target capacity rule driven solely by `(c, U, nSrc, nLive,
epochOps)` (completely independent of every hash seed). Returns `some nDst` when starting a new
rebuild (`nDst = 0` = small target; `whpThreshold c ≤ nDst ≤ U` = large target). -/
@[expose] def dualTriggerCap (c U nSrc nLive epochOps : ℕ) : Option ℕ :=
  if nSrc = 0 then
    if whpThreshold c ≤ U ∧ whpThreshold c ≤ nLive then
      some (min (2 * nLive) U)
    else
      none
  else if nSrc < U ∧ 3 * nSrc ≤ 4 * nLive then
    some (min (2 * nLive) U)
  else if 5 * nLive ≤ 2 * nSrc then
    if 2 * nLive < whpThreshold c then some 0 else some (min (2 * nLive) U)
  else if nSrc ≤ 4 * epochOps then
    some nSrc
  else
    none

/-- Resting numerical invariant on `(nSrc, nLive)` when entering or resting in `idle`, strong
enough to tolerate back-to-back rebuild drift of `±max (whpThreshold c) nSrc / 16`. -/
@[expose] def DualIdleSafe (c U nSrc nLive : ℕ) : Prop :=
  if nSrc = 0 then
    nLive ≤ U ∧ nLive < whpThreshold c
  else
    whpThreshold c ≤ nSrc ∧ nSrc ≤ U ∧ nLive ≤ U ∧
    27 * nSrc ≤ 80 * nLive ∧
    (nSrc < U → 16 * nLive ≤ 13 * nSrc)

/-- Slightly wider precondition checked immediately before `dualTriggerCap` after a single `±1`
update from `DualIdleSafe`. -/
@[expose] def DualPostUpdateSafe (c U nSrc nLive : ℕ) : Prop :=
  if nSrc = 0 then
    nLive ≤ U ∧ nLive ≤ whpThreshold c
  else
    whpThreshold c ≤ nSrc ∧ nSrc ≤ U ∧ nLive ≤ U ∧
    27 * nSrc ≤ 80 * nLive + 80 ∧
    (nSrc < U → 16 * nLive ≤ 13 * nSrc + 16)

/-- `whpThreshold c` is always at least `2 ^ 20`. -/
theorem whpThreshold_ge_pow20 (c : ℕ) : 2 ^ 20 ≤ whpThreshold c := by
  have hb := le_bMinWhp c
  rw [whpThreshold_eq]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The empty dictionary `(nSrc = 0, nLive = 0)` satisfies `DualIdleSafe`. -/
theorem dualIdleSafe_empty (c U : ℕ) : DualIdleSafe c U 0 0 := by
  simp only [DualIdleSafe, ↓reduceIte]
  exact ⟨Nat.zero_le U, whpThreshold_pos c⟩

private theorem epochCapSafe_of_pos {threshold U N n_t : ℕ} (hN : N ≠ 0)
    (hth : threshold ≤ N) (hnN : n_t ≤ N) (hN4 : N < 4 * n_t) (hNU : N ≤ U) :
    EpochCapSafe threshold U N n_t := by
  simp only [EpochCapSafe, hN, ↓reduceIte]
  exact ⟨hth, ResizableSuccinct.epochValid_iff_capacity_bounds.mpr ⟨hnN, hN4.le, hNU⟩, hN4⟩

/-- Resting `DualIdleSafe` implies single-epoch `EpochCapSafe`. -/
theorem dualIdleSafe_to_epochCapSafe {c U nSrc nLive : ℕ} (h : DualIdleSafe c U nSrc nLive) :
    EpochCapSafe (whpThreshold c) U nSrc nLive := by
  by_cases h0 : nSrc = 0
  · subst h0
    simp only [DualIdleSafe, EpochCapSafe, ↓reduceIte] at h ⊢
    exact ⟨by omega, h.1⟩
  · simp only [DualIdleSafe, h0, ↓reduceIte] at h
    obtain ⟨hth, hNU, hnU, hlo, hhi⟩ := h
    have hth_big := whpThreshold_ge_pow20 c
    have hnN : nLive ≤ nSrc := by
      by_cases hlt : nSrc < U
      · have := hhi hlt
        omega
      · omega
    exact epochCapSafe_of_pos h0 hth hnN (by omega) hNU

/-- A single `±1` cardinality step from a resting `DualIdleSafe` state lands in
`DualPostUpdateSafe`. -/
theorem dualPostUpdateSafe_of_idle {c U nSrc nLive nNext : ℕ}
    (h : DualIdleSafe c U nSrc nLive)
    (hstep : nNext ≤ nLive + 1 ∧ nLive ≤ nNext + 1) (hnextU : nNext ≤ U) :
    DualPostUpdateSafe c U nSrc nNext := by
  by_cases h0 : nSrc = 0
  · subst h0
    simp only [DualIdleSafe, DualPostUpdateSafe, ↓reduceIte] at h ⊢
    exact ⟨hnextU, by omega⟩
  · simp only [DualIdleSafe, DualPostUpdateSafe, h0, ↓reduceIte] at h ⊢
    obtain ⟨hth, hNU, _, hlo, hhi⟩ := h
    refine ⟨hth, hNU, hnextU, by omega, fun hlt => ?_⟩
    have := hhi hlt
    omega

/-- Active rebuild drift theorem: whenever `dualTriggerCap c U nSrc nTrig epochOps = some nDst`
fires from `DualPostUpdateSafe c U nSrc nTrig`, throughout every `nCur` within drift
`d ≤ max (whpThreshold c) nSrc / 16`:
1. `nDst ≤ 2 * max (whpThreshold c) nSrc`.
2. `EpochCapSafe (whpThreshold c) U nSrc nCur`.
3. `EpochCapSafe (whpThreshold c) U nDst nCur`.
4. `DualIdleSafe c U nDst nCur`. -/
theorem active_rebuild_safe {c U nSrc nTrig epochOps nDst nCur d : ℕ}
    (hpost : DualPostUpdateSafe c U nSrc nTrig)
    (htrig : dualTriggerCap c U nSrc nTrig epochOps = some nDst)
    (hdrift_hi : nCur ≤ nTrig + d) (hdrift_lo : nTrig ≤ nCur + d)
    (hd_le : 16 * d ≤ max (whpThreshold c) nSrc) (hcurU : nCur ≤ U) :
    nDst ≤ 2 * max (whpThreshold c) nSrc ∧
    EpochCapSafe (whpThreshold c) U nSrc nCur ∧
    EpochCapSafe (whpThreshold c) U nDst nCur ∧
    DualIdleSafe c U nDst nCur := by
  have hth_big : 2 ^ 20 ≤ whpThreshold c := whpThreshold_ge_pow20 c
  by_cases h0 : nSrc = 0
  · subst h0
    simp only [DualPostUpdateSafe, ↓reduceIte] at hpost
    simp only [dualTriggerCap, ↓reduceIte] at htrig
    rw [max_eq_left (Nat.zero_le _)] at hd_le ⊢
    split_ifs at htrig with hok
    cases htrig
    have hdst_pos : min (2 * nTrig) U ≠ 0 := by omega
    have hdst_idle : DualIdleSafe c U (min (2 * nTrig) U) nCur := by
      simp only [DualIdleSafe, hdst_pos, ↓reduceIte]
      exact ⟨by omega, min_le_right _ _, hcurU, by omega, fun hlt => by omega⟩
    refine ⟨by omega, ?_, dualIdleSafe_to_epochCapSafe hdst_idle, hdst_idle⟩
    simp only [EpochCapSafe, ↓reduceIte]
    exact ⟨by omega, hcurU⟩
  · simp only [DualPostUpdateSafe, h0, ↓reduceIte] at hpost
    obtain ⟨hth, hNU, htrigU, hlo, hhi⟩ := hpost
    rw [max_eq_right hth] at hd_le ⊢
    simp only [dualTriggerCap, h0, ↓reduceIte] at htrig
    have hcur_le_src : nCur ≤ nSrc := by
      by_cases hlt : nSrc < U
      · have := hhi hlt
        omega
      · omega
    have hsrc_safe : EpochCapSafe (whpThreshold c) U nSrc nCur :=
      epochCapSafe_of_pos h0 hth hcur_le_src (by omega) hNU
    split_ifs at htrig with hg hs hsm href
    · cases htrig
      have hhi_t := hhi hg.1
      have hdst_ne : min (2 * nTrig) U ≠ 0 := by omega
      have hdst_idle : DualIdleSafe c U (min (2 * nTrig) U) nCur := by
        simp only [DualIdleSafe, hdst_ne, ↓reduceIte]
        exact ⟨by omega, min_le_right _ _, hcurU, by omega, fun hlt => by omega⟩
      exact ⟨by omega, hsrc_safe, dualIdleSafe_to_epochCapSafe hdst_idle, hdst_idle⟩
    · cases htrig
      have hdst_idle : DualIdleSafe c U 0 nCur := by
        simp only [DualIdleSafe, ↓reduceIte]
        exact ⟨hcurU, by omega⟩
      exact ⟨by omega, hsrc_safe, dualIdleSafe_to_epochCapSafe hdst_idle, hdst_idle⟩
    · cases htrig
      have hdst_ne : min (2 * nTrig) U ≠ 0 := by omega
      have hdst_idle : DualIdleSafe c U (min (2 * nTrig) U) nCur := by
        simp only [DualIdleSafe, hdst_ne, ↓reduceIte]
        exact ⟨by omega, min_le_right _ _, hcurU, by omega, fun _ => by omega⟩
      exact ⟨by omega, hsrc_safe, dualIdleSafe_to_epochCapSafe hdst_idle, hdst_idle⟩
    · cases htrig
      have hdst_idle : DualIdleSafe c U nSrc nCur := by
        simp only [DualIdleSafe, h0, ↓reduceIte]
        refine ⟨hth, hNU, hcurU, by omega, fun hlt => ?_⟩
        have : ¬(3 * nSrc ≤ 4 * nTrig) := fun hh => hg ⟨hlt, hh⟩
        omega
      exact ⟨by omega, hsrc_safe, hsrc_safe, hdst_idle⟩

/-! ## Section 5: Non-Vacuity Witness -/

private example :
    let U := whpThreshold 1
    let e₀ : EpochUpdate U 2 := EpochUpdate.insert ⟨0, whpThreshold_pos 1⟩ ⟨0, by decide⟩
    let evs : List (EpochUpdate U 2) := [e₀, EpochUpdate.delete ⟨0, whpThreshold_pos 1⟩]
    (∃ win : EpochWindowSpec U U, WindowCovers evs win ∧ WindowCovers [e₀] win) ∧
    DualIdleSafe 1 U 0 0 ∧
    dualPaddedWords 1 U 2 64 0 0 0 ≤
      Dynamic.succinctWords (whpResizableSpaceFactor 1) whpResizableSpaceConst U 2 64 0 ∧
    dualPaddedWords 1 U 2 64 0 U U ≤
      Dynamic.succinctWords (whpResizableSpaceFactor 1) whpResizableSpaceConst U 2 64 U := by
  let U := whpThreshold 1
  have hU20 : 2 ^ 20 ≤ U := whpThreshold_ge_pow20 1
  let e₀ : EpochUpdate U 2 := EpochUpdate.insert ⟨0, whpThreshold_pos 1⟩ ⟨0, by decide⟩
  let evs : List (EpochUpdate U 2) := [e₀, EpochUpdate.delete ⟨0, whpThreshold_pos 1⟩]
  have hlen : evs.length ≤ 4 * U := by
    simp only [evs, List.length_cons, List.length_nil]
    omega
  have hcard : ∀ k ≤ evs.length, (liveDom (EpochUpdate.eval (evs.take k))).card ≤ U :=
    fun _ _ => (Finset.card_le_univ _).trans_eq (Fintype.card_fin U)
  have hcov : WindowCovers evs (windowOfEvents (c := 1) le_rfl evs hlen hcard) :=
    windowCovers_windowOfEvents (c := 1) le_rfl evs hlen hcard
  have hcov_pre := WindowCovers.of_append
    (evs := [e₀]) (extra := [EpochUpdate.delete ⟨0, whpThreshold_pos 1⟩]) hcov
  have h0 : DualIdleSafe 1 U 0 0 := dualIdleSafe_empty 1 U
  have hcap0 := dualIdleSafe_to_epochCapSafe h0
  have hpost : DualPostUpdateSafe 1 U 0 U := by
    simp only [DualPostUpdateSafe, ↓reduceIte]
    exact ⟨le_rfl, le_rfl⟩
  have hU_le : whpThreshold 1 ≤ U := le_rfl
  have h2U : U ≤ 2 * U := by omega
  have htrig : dualTriggerCap 1 U 0 U 0 = some U := by
    simp only [dualTriggerCap, hU_le, and_self, ↓reduceIte, min_eq_right h2U]
  obtain ⟨_, hsrc, hdst, _⟩ :=
    active_rebuild_safe (d := 0) hpost htrig le_rfl le_rfl (Nat.zero_le _) le_rfl
  exact ⟨⟨_, hcov, hcov_pre⟩, h0, dualPaddedWords_le_succinctWords hcap0 hcap0,
    dualPaddedWords_le_succinctWords hsrc hdst⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
