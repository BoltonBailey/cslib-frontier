/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Words.CriticalFactorization
public import CslibFrontier.Algorithms.Lean.KMP.Search

/-!
# Crochemore–Perrin Two-Way Exact String Matching

This module implements the **Two-Way string-matching algorithm** of Crochemore and Perrin
(`[CrochemorePerrin1991]`) as a direct algorithmic client of the Critical Factorization Theorem
(`CslibFrontier/Foundations/Combinatorics/Words/CriticalFactorization.lean`).

Given a nonempty pattern `p` with a critical factorization `p = u ++ v` (`l = u.length`,
`localPeriod u v = p.minPeriod`) satisfying the sharp prefix bound `l ≤ p.minPeriod`,
each alignment `s` in the text `t` scans `v` left-to-right from `max l mem` and then `u`
right-to-left down to `mem`, where `mem` remembers a prefix of `p` already known to match at `s`:

1. **Right mismatch at `i < p.length`** (`no_match_of_right_mismatch`): `p` cannot occur at any
   shift in `(s, s + (i - l)]`, so advancing `s` to `s + (i - l + 1)` with `mem = 0` skips no
   occurrences.
2. **Full match of `v`** (`no_match_of_right_match`): after checking `u` on `[mem, l)` (and
   reporting `s` on a full match), `p` cannot occur at any shift in `(s, s + q)` where
   `q = p.minPeriod`. Advancing `s` to `s + q` with `mem = p.length - q` skips no occurrences
   and preserves the memory invariant because `l ≤ q` places every `k + q` (`k < p.length - q`)
   inside the already-matched right half `v`.

## Source Conventions

* **Shifts and empty pattern:** match shifts are `0`-indexed (`s ≤ t.length` and `p <+: t.drop s`),
  returning `List.range (t.length + 1)` when `p = []`, matching
  `Cslib.Algorithms.Lean.KMP.kmpMatchesList`.
* **Scope:** this module proves functional correctness, shift soundness, strict output ordering, and
  agreement with KMP for pure list execution. Machine-level running-time and space bounds are not
  claimed here.

## Main definitions

* `Cslib.Algorithms.Lean.TwoWayMatching.twoWaySearchWithFactorization`: two-way search given any
  critical split `l` and global period `q` with `l ≤ q`.
* `Cslib.Algorithms.Lean.TwoWayMatching.twoWayMatches`: exact two-way matcher over `[LinearOrder α]`
  using `criticalSplitPos p` and `p.minPeriod`.

## Main results

* `Cslib.Algorithms.Lean.TwoWayMatching.no_match_of_right_mismatch`: Crochemore–Perrin right-scan
  mismatch shift soundness (`[CrochemorePerrin1991]`, Lemma 2.1).
* `Cslib.Algorithms.Lean.TwoWayMatching.no_match_of_right_match`: Crochemore–Perrin left-phase
  period shift soundness (`[CrochemorePerrin1991]`, Lemma 2.2).
* `Cslib.Algorithms.Lean.TwoWayMatching.mem_twoWaySearchWithFactorization_iff`: soundness and
  completeness for any valid critical factorization with `l ≤ q`.
* `Cslib.Algorithms.Lean.TwoWayMatching.pairwise_lt_twoWaySearchWithFactorization`: unconditional
  strict ordering of emitted shifts.
* `Cslib.Algorithms.Lean.TwoWayMatching.mem_twoWayMatches_iff`,
  `Cslib.Algorithms.Lean.TwoWayMatching.pairwise_lt_twoWayMatches`, and
  `Cslib.Algorithms.Lean.TwoWayMatching.twoWayMatches_eq_kmpMatchesList`: unconditional exactness
  and agreement with `KMP.kmpMatchesList`.

## References

* [C. Choffrut and J. Karhumäki, *Combinatorics of Words*, in *Handbook of Formal Languages*,
  Vol. 1, Chapter 6, §6.3, Theorem 6.2, p. 382][ChoffrutKarhumaki1997]
* [M. Crochemore and D. Perrin, *Two-Way String-Matching*, JACM 38(3),
  pp. 651–675][CrochemorePerrin1991]
-/

public section

namespace Cslib.Algorithms.Lean.TwoWayMatching

open Cslib.Combinatorics.Words Cslib.ForMathlib.List
open Cslib.ForMathlib.List.HasPeriod (of_dvd)

universe u

variable {α : Type u}

/-! ## Shift-soundness lemmas from critical factorizations -/

private theorem getElem_of_prefix_drop {p t : List α} {s : ℕ} (hp : p ≠ [])
    (hpref : p <+: t.drop s) :
    s + p.length ≤ t.length ∧
      ∀ (m : ℕ) (hm : m < p.length), p[m]'hm = t[s + m]'(by
        have := List.length_pos_iff.mpr hp
        have hle := hpref.length_le
        simp only [List.length_drop] at hle
        omega) := by
  have hpos : 0 < p.length := List.length_pos_iff.mpr hp
  have hlen : s + p.length ≤ t.length := by
    have hle := hpref.length_le
    simp only [List.length_drop] at hle
    omega
  refine ⟨hlen, fun m hm => ?_⟩
  have hget := hpref.getElem hm
  simpa only [List.getElem_drop] using hget

private theorem prefix_drop_iff_getElem {p t : List α} {s : ℕ} (hs : s + p.length ≤ t.length) :
    p <+: t.drop s ↔ ∀ (m : ℕ) (hm : m < p.length), p[m]'hm = t[s + m]'(by omega) := by
  constructor
  · intro h m hm
    exact (getElem_of_prefix_drop (List.ne_nil_of_length_pos (by omega)) h).2 m hm
  · intro h
    rw [List.prefix_iff_eq_take]
    refine List.ext_getElem (by
        simp only [List.length_take, List.length_drop]
        omega)
      fun m hm1 _ => ?_
    simp only [List.getElem_take, List.getElem_drop]
    exact h m hm1

/-- **Two-Way right-mismatch shift lemma** (`[CrochemorePerrin1991]`, Lemma 2.1): if
`(p.take l, p.drop l)` is a critical factorization of `p`, `p.drop l` matches `t` at `s + l` on its
first `j` positions and mismatches at `j`, then `p` cannot occur in `t` at any shift `s'` with
`s < s' ≤ s + j`. -/
theorem no_match_of_right_mismatch [DecidableEq α] {p t : List α} {l s j : ℕ}
    (hcrit : localPeriod (p.take l) (p.drop l) = minPeriod p)
    (hj : l + j < p.length) (hst : s + p.length ≤ t.length)
    (hmatch : ∀ (k : ℕ) (hk : k < j), p[l + k]'(by omega) = t[s + (l + k)]'(by omega))
    (hmis : p[l + j]'hj ≠ t[s + (l + j)]'(by omega))
    {s' : ℕ} (hs1 : s < s') (hs2 : s' ≤ s + j) :
    ¬ (p <+: t.drop s') := by
  have hp : p ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hl : l ≤ p.length := by omega
  intro hpref
  obtain ⟨hs'_len, hocc⟩ := getElem_of_prefix_drop hp hpref
  set d := s' - s
  have hp_split : p.take l ++ p.drop l = p := List.take_append_drop l p
  have hne_split : p.take l ++ p.drop l ≠ [] := by rwa [hp_split]
  have hu_len : (p.take l).length = l := List.length_take_of_le hl
  have hloc_d : IsLocalPeriod (p.take l) (p.drop l) d := by
    rw [isLocalPeriod_iff hne_split]
    refine ⟨by omega, fun i r hi hlr hr hri => ?_⟩
    simp only [hp_split, hu_len] at hi hlr hr ⊢
    have h1 := hocc i (by omega)
    have h2 := hmatch (r - l) (by omega)
    have hidx1 : s' + i = s + (l + (r - l)) := by omega
    have hidx2 : l + (r - l) = r := by omega
    simp only [hidx1, hidx2] at h1 h2
    exact h1.trans h2.symm
  set q := minPeriod p
  have hq_per : p.HasPeriod q := hasPeriod_minPeriod p
  by_cases hdvd : q ∣ d
  · have hper_d : p.HasPeriod d := of_dvd hq_per hdvd
    have hi0 : l + j - d < p.length := by omega
    have h1 : p[l + j - d]'hi0 = p[l + j]'hj := by
      have hidx : l + j - d + d = l + j := by omega
      simpa only [hidx] using hasPeriod_iff_getElem.mp hper_d (l + j - d) (by omega)
    have h2 : p[l + j - d]'hi0 = t[s + (l + j)]'(by omega) := by
      have hidx : s' + (l + j - d) = s + (l + j) := by omega
      simpa only [hidx] using hocc (l + j - d) hi0
    exact hmis (h1.symm.trans h2)
  · set r := d % q
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
    have hr_lt : r < q := Nat.mod_lt d (minPeriod_pos hp)
    have hdiv : q * (d / q) + r = d := Nat.div_add_mod d q
    have hloc_r : IsLocalPeriod (p.take l) (p.drop l) r := by
      rw [isLocalPeriod_iff hne_split]
      refine ⟨hr_pos, fun i a hi hla ha hai => ?_⟩
      simp only [hp_split, hu_len] at hi hla ha ⊢
      have hid_lt : i + d < p.length := by omega
      have h1 : p[a]'ha = p[i + d]'hid_lt := by
        have hidx : a + q * (d / q) = i + d := by omega
        simpa only [hidx] using
          hasPeriod_iff_getElem.mp (of_dvd hq_per (dvd_mul_right q (d / q))) a (by omega)
      have hstr := ((isLocalPeriod_iff hne_split).mp hloc_d).2
      have h2 : p[i]'(by omega) = p[i + d]'hid_lt := by
        simpa only [hp_split] using hstr i (i + d) (hu_len.symm ▸ hi) (by
          rw [hu_len]
          omega) (hp_split.symm ▸ hid_lt) rfl
      exact h2.trans h1.symm
    have hle := localPeriod_le_of_isLocalPeriod hloc_r
    omega

/-- **Two-Way left-phase shift lemma** (`[CrochemorePerrin1991]`, Lemma 2.2): if
`(p.take l, p.drop l)` is a critical factorization of a nonempty pattern `p` and `p.drop l`
matches `t` at `s + l`, then `p` cannot occur in `t` at any shift `s'` with
`s < s' < s + p.minPeriod`. -/
theorem no_match_of_right_match [DecidableEq α] {p t : List α} {l s : ℕ}
    (hp : p ≠ [])
    (hcrit : localPeriod (p.take l) (p.drop l) = minPeriod p)
    (hst : s + p.length ≤ t.length)
    (hmatch : ∀ (r : ℕ) (hr : r < p.length), l ≤ r → p[r]'hr = t[s + r]'(by omega))
    {s' : ℕ} (hs1 : s < s') (hs2 : s' < s + minPeriod p) :
    ¬ (p <+: t.drop s') := by
  have hp_split : p.take l ++ p.drop l = p := List.take_append_drop l p
  have hne_split : p.take l ++ p.drop l ≠ [] := by rwa [hp_split]
  have hl : l ≤ p.length := by
    by_contra hlt
    have hloc1 : IsLocalPeriod (p.take l) (p.drop l) 1 :=
      (isLocalPeriod_iff hne_split).mpr ⟨Nat.one_pos, fun _ _ _ hlr hr _ => by
        simp only [hp_split, List.length_take] at hlr hr
        omega⟩
    have := localPeriod_le_of_isLocalPeriod hloc1
    omega
  intro hpref
  obtain ⟨_, hocc⟩ := getElem_of_prefix_drop hp hpref
  set d := s' - s
  have hu_len : (p.take l).length = l := List.length_take_of_le hl
  have hloc_d : IsLocalPeriod (p.take l) (p.drop l) d := by
    rw [isLocalPeriod_iff hne_split]
    refine ⟨by omega, fun i r hi hlr hr hri => ?_⟩
    simp only [hp_split, hu_len] at hi hlr hr ⊢
    have h1 : p[i]'(by omega) = t[s + r]'(by omega) := by
      have hidx : s' + i = s + r := by omega
      simpa only [hidx] using hocc i (by omega)
    exact h1.trans (hmatch r hr hlr).symm
  have hle := localPeriod_le_of_isLocalPeriod hloc_d
  omega

/-! ## Pure Two-Way matching algorithm -/

/-- Right-half scan advancing `i` while `p[i] = t[s + i]`. -/
private def rightScan [DecidableEq α] (p t : List α) (s i : ℕ) : ℕ :=
  if h : i < p.length ∧ s + i < t.length then
    if p[i]'h.1 = t[s + i]'h.2 then
      rightScan p t s (i + 1)
    else i
  else i
termination_by p.length - i

private theorem rightScan_le [DecidableEq α] {p t : List α} {s i : ℕ} (hi : i ≤ p.length) :
    rightScan p t s i ≤ p.length := by
  fun_induction rightScan p t s i with
  | case1 _ h _ ih => exact ih (by omega)
  | case2 _ _ _ => exact hi
  | case3 _ _ => exact hi

private theorem rightScan_spec [DecidableEq α] {p t : List α} {s i : ℕ}
    (hst : s + p.length ≤ t.length) (hi : i ≤ p.length) :
    i ≤ rightScan p t s i ∧
      (∀ (k : ℕ) (hk : k < rightScan p t s i), i ≤ k →
        p[k]'(hk.trans_le (rightScan_le hi)) =
          t[s + k]'(by
            have := rightScan_le (t := t) (s := s) hi
            omega)) ∧
      (∀ (hlt : rightScan p t s i < p.length),
        p[rightScan p t s i]'hlt ≠ t[s + rightScan p t s i]'(by omega)) := by
  by_cases hlt : i < p.length
  · have hboth : i < p.length ∧ s + i < t.length := ⟨hlt, by omega⟩
    by_cases heq : p[i]'hlt = t[s + i]'(by omega)
    · have hstep : rightScan p t s i = rightScan p t s (i + 1) := by
        conv_lhs => rw [rightScan]
        simp only [hboth, and_self, ↓reduceDIte, heq, ↓reduceIte]
      obtain ⟨h1, hmatch, hmis⟩ := rightScan_spec (p := p) (t := t) (s := s) (i := i + 1)
        hst (by omega)
      refine ⟨by omega, fun k hk hik => ?_, fun h => ?_⟩
      · rcases Nat.eq_or_lt_of_le hik with rfl | hkgt
        · exact heq
        · exact hmatch k (hstep ▸ hk) hkgt
      · simpa only [hstep] using hmis (hstep ▸ h)
    · have hstep : rightScan p t s i = i := by
        conv_lhs => rw [rightScan]
        simp only [hboth, and_self, ↓reduceDIte, heq, ↓reduceIte]
      refine ⟨by omega, fun _ hk hik => by omega, fun _ => ?_⟩
      simpa only [hstep] using heq
  · have hstep : rightScan p t s i = i := by
      conv_lhs => rw [rightScan]
      simp only [hlt, false_and, ↓reduceDIte]
    exact ⟨by omega, fun _ hk hik => by omega, fun h => by omega⟩
termination_by p.length - i

/-- Left-half check verifying `p[k] = t[s + k]` for `k` descending from `l - 1` down to `mem`. -/
private def leftMatch [DecidableEq α] (p t : List α) (s mem : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if k < mem then true
    else if h : k < p.length ∧ s + k < t.length then
      if p[k]'h.1 = t[s + k]'h.2 then leftMatch p t s mem k
      else false
    else false

private theorem leftMatch_eq_true_iff [DecidableEq α] {p t : List α} {s mem l : ℕ}
    (hl : l ≤ p.length) (hst : s + p.length ≤ t.length) :
    leftMatch p t s mem l = true ↔
      ∀ (k : ℕ) (hk : k < l), mem ≤ k → p[k]'(hk.trans_le hl) = t[s + k]'(by omega) := by
  induction l with
  | zero =>
    simp [leftMatch]
  | succ k ih =>
    simp only [leftMatch]
    by_cases hkm : k < mem
    · simp only [hkm, ↓reduceIte, true_iff]
      intro r hr hmr
      omega
    · have hk_bounds : k < p.length ∧ s + k < t.length := ⟨by omega, by omega⟩
      simp only [hkm, ↓reduceIte, hk_bounds, and_self, ↓reduceDIte]
      split_ifs with heq
      · rw [ih (by omega)]
        refine ⟨fun h r hr hmr => ?_, fun h r hr hmr => h r (Nat.lt_succ_of_lt hr) hmr⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · exact h r hlt hmr
        · exact heq
      · refine iff_of_false (by decide) fun h => ?_
        exact heq (h k (Nat.lt_succ_self k) (by omega))

private theorem mem_of_gap {p t : List α} {s step : ℕ} {rest : List ℕ}
    (hstep : 0 < step)
    (hgap : ∀ s', s < s' → s' < s + step → ¬ (p <+: t.drop s'))
    (hrest : ∀ s', s' ∈ rest ↔ s + step ≤ s' ∧ s' ≤ t.length ∧ p <+: t.drop s') (s' : ℕ) :
    s' ∈ rest ↔ s < s' ∧ s' ≤ t.length ∧ p <+: t.drop s' :=
  (hrest s').trans <| and_congr_left fun ⟨_, hpref⟩ =>
    ⟨fun h => by omega, fun hlt => not_lt.mp fun hlt2 => hgap s' hlt hlt2 hpref⟩

/-- Core Two-Way search loop scanning alignments from `s` onward with remembered prefix length
`mem`. -/
private def twoWayLoop [DecidableEq α] (p t : List α) (l q s mem : ℕ) (hq : 0 < q) : List ℕ :=
  if _hs : s + p.length ≤ t.length then
    let i := rightScan p t s (max l mem)
    if _hi : i < p.length then
      twoWayLoop p t l q (s + (i - l + 1)) 0 hq
    else
      let rest := twoWayLoop p t l q (s + q) (p.length - q) hq
      if leftMatch p t s mem l then s :: rest else rest
  else []
termination_by t.length + 1 - s

private theorem twoWayLoop_pairwise [DecidableEq α] {p t : List α} {l q s mem : ℕ} (hq : 0 < q) :
    (∀ s' ∈ twoWayLoop p t l q s mem hq, s ≤ s') ∧
      (twoWayLoop p t l q s mem hq).Pairwise (· < ·) := by
  rw [twoWayLoop]
  by_cases hs : s + p.length ≤ t.length
  · simp only [hs, ↓reduceDIte]
    by_cases hi : rightScan p t s (max l mem) < p.length
    · simp only [hi, ↓reduceDIte]
      obtain ⟨hge, hpw⟩ := twoWayLoop_pairwise (p := p) (t := t) (l := l) (q := q)
        (s := s + (rightScan p t s (max l mem) - l + 1)) (mem := 0) hq
      exact ⟨fun s' hs' => le_trans (by omega) (hge s' hs'), hpw⟩
    · simp only [hi, ↓reduceDIte]
      obtain ⟨hge, hpw⟩ := twoWayLoop_pairwise (p := p) (t := t) (l := l) (q := q)
        (s := s + q) (mem := p.length - q) hq
      split_ifs
      · exact ⟨fun s' hs' => (List.mem_cons.mp hs').elim (fun h => h ▸ le_rfl)
            fun hs' => le_trans (by omega) (hge s' hs'),
          List.Pairwise.cons (fun s' hs' => lt_of_lt_of_le (by omega) (hge s' hs')) hpw⟩
      · exact ⟨fun s' hs' => le_trans (by omega) (hge s' hs'), hpw⟩
  · simp only [hs, ↓reduceDIte]
    exact ⟨fun _ h => absurd h List.not_mem_nil, .nil⟩
termination_by t.length + 1 - s

private theorem twoWayLoop_spec [DecidableEq α] {p t : List α} {l q s mem : ℕ} (hq : 0 < q)
    (hp : p ≠ []) (hlq : l ≤ q) (hq_eq : q = minPeriod p)
    (hcrit : localPeriod (p.take l) (p.drop l) = q)
    (hmem_le : mem ≤ p.length)
    (hmem : ∀ (k : ℕ) (hk : k < mem) (hs : s + p.length ≤ t.length),
      p[k]'(hk.trans_le hmem_le) = t[s + k]'(by omega)) :
    ∀ s', s' ∈ twoWayLoop p t l q s mem hq ↔ s ≤ s' ∧ s' ≤ t.length ∧ p <+: t.drop s' := by
  have hq_le : q ≤ p.length := hq_eq ▸ minPeriod_le_length p
  have hl_le : l ≤ p.length := by omega
  rw [twoWayLoop]
  by_cases hs : s + p.length ≤ t.length
  · simp only [hs, ↓reduceDIte]
    set i := rightScan p t s (max l mem)
    have hmax_le : max l mem ≤ p.length := max_le hl_le hmem_le
    obtain ⟨hge_max, hr_match, hr_mis⟩ := rightScan_spec hs hmax_le
    have hi_le : i ≤ p.length := rightScan_le hmax_le
    have hmatch_i : ∀ (r : ℕ) (hr : r < i), l ≤ r →
        p[r]'(hr.trans_le hi_le) = t[s + r]'(by omega) := fun r hr _ =>
      if hrm : r < max l mem then hmem r (by omega) hs else hr_match r hr (by omega)
    by_cases hi : i < p.length
    · simp only [hi, ↓reduceDIte]
      have hmis_i : p[l + (i - l)]'(by omega) ≠ t[s + (l + (i - l))]'(by omega) := by
        simpa only [Nat.add_sub_cancel' (by omega : l ≤ i)] using hr_mis hi
      have hmem_next := twoWayLoop_spec (p := p) (t := t) (l := l) (q := q)
        (s := s + (i - l + 1)) (mem := 0) hq hp hlq hq_eq hcrit (Nat.zero_le _)
        (fun _ hk _ => by omega)
      have hlt_iff := mem_of_gap (by omega)
        (fun s' hs1 hs2 => no_match_of_right_mismatch (hq_eq ▸ hcrit) (by omega) hs
          (fun k hk => hmatch_i (l + k) (by omega) (by omega)) hmis_i hs1 (by omega)) hmem_next
      exact fun s' => (hlt_iff s').trans (and_congr_left fun ⟨_, hpref⟩ =>
        ⟨Nat.le_of_lt, fun hle => lt_of_le_of_ne hle fun heq =>
          hmis_i ((getElem_of_prefix_drop hp (heq ▸ hpref)).2 (l + (i - l)) (by omega))⟩)
    · simp only [hi, ↓reduceDIte]
      have hmem_next_inv : ∀ (k : ℕ) (hk : k < p.length - q) (_ : s + q + p.length ≤ t.length),
          p[k]'(by omega) = t[(s + q) + k]'(by omega) := fun k hk _ =>
        (hasPeriod_iff_getElem.mp (hq_eq ▸ hasPeriod_minPeriod p) k (by omega)).trans
          (by simpa only [Nat.add_assoc, Nat.add_comm q k] using
            hmatch_i (k + q) (by omega) (by omega))
      have hmem_rest := twoWayLoop_spec (p := p) (t := t) (l := l) (q := q)
        (s := s + q) (mem := p.length - q) hq hp hlq hq_eq hcrit (Nat.sub_le _ _) hmem_next_inv
      have hlt_iff := mem_of_gap hq
        (fun s' hs1 hs2 => no_match_of_right_match hp (hq_eq ▸ hcrit) hs
          (fun r hr hlr => hmatch_i r (by omega) hlr) hs1 (hq_eq ▸ hs2)) hmem_rest
      have hleft_iff : leftMatch p t s mem l = true ↔ p <+: t.drop s := by
        rw [leftMatch_eq_true_iff hl_le hs, prefix_drop_iff_getElem hs]
        exact ⟨fun hleft m hm =>
          if hml : m < l then if hmm : m < mem then hmem m hmm hs else hleft m hml (by omega)
          else hmatch_i m (by omega) (by omega),
          fun hall k hk _ => hall k (hk.trans_le hl_le)⟩
      intro s'
      split_ifs with hbt
      · rcases eq_or_ne s' s with rfl | hne
        · simp only [List.mem_cons, true_or, le_rfl, Nat.le_of_add_right_le hs, hleft_iff.mp hbt,
            and_self]
        · simp only [List.mem_cons, hne, false_or, hlt_iff]
          exact and_congr_left fun _ => ⟨Nat.le_of_lt, fun hle => lt_of_le_of_ne hle hne.symm⟩
      · exact (hlt_iff s').trans (and_congr_left fun ⟨_, hpref⟩ =>
          ⟨Nat.le_of_lt, fun hle => lt_of_le_of_ne hle fun heq =>
            hbt (hleft_iff.mpr (heq ▸ hpref))⟩)
  · simp only [hs, ↓reduceDIte]
    exact fun s' => iff_of_false List.not_mem_nil fun ⟨hle, _, hpref⟩ =>
      absurd (getElem_of_prefix_drop hp hpref).1 (by omega)
termination_by t.length + 1 - s

/-- Two-Way exact string search using a supplied critical factorization `(p.take l, p.drop l)` and
global period `q` (`[CrochemorePerrin1991]`). Returns `List.range (t.length + 1)` when `p = []`. -/
def twoWaySearchWithFactorization [DecidableEq α] (p t : List α) (l q : ℕ) : List ℕ :=
  if p = [] then
    List.range (t.length + 1)
  else if hq : 0 < q then
    twoWayLoop p t l q 0 0 hq
  else []

/-- Soundness and completeness of `twoWaySearchWithFactorization` for any critical factorization
`(p.take l, p.drop l)` of `p` with `l ≤ p.minPeriod`. -/
theorem mem_twoWaySearchWithFactorization_iff [DecidableEq α] {p t : List α} {l q : ℕ}
    (hlq : p ≠ [] → l ≤ q) (hq_eq : p ≠ [] → q = minPeriod p)
    (hcrit : p ≠ [] → localPeriod (p.take l) (p.drop l) = q) (s : ℕ) :
    s ∈ twoWaySearchWithFactorization p t l q ↔ s ≤ t.length ∧ p <+: t.drop s := by
  unfold twoWaySearchWithFactorization
  split_ifs with hp hq
  · subst hp
    simp [Nat.lt_succ_iff]
  · have hmem := twoWayLoop_spec (p := p) (t := t) (s := 0) (mem := 0)
      hq hp (hlq hp) (hq_eq hp) (hcrit hp) (Nat.zero_le _) (fun _ hk _ => by omega)
    simpa only [Nat.zero_le, true_and] using hmem s
  · exact absurd (hq_eq hp ▸ minPeriod_pos hp) hq

/-- `twoWaySearchWithFactorization` unconditionally emits shifts in strictly increasing order. -/
theorem pairwise_lt_twoWaySearchWithFactorization [DecidableEq α] (p t : List α) (l q : ℕ) :
    (twoWaySearchWithFactorization p t l q).Pairwise (· < ·) := by
  unfold twoWaySearchWithFactorization
  split_ifs with hp hq
  · exact List.pairwise_lt_range
  · exact (twoWayLoop_pairwise (p := p) (t := t) (l := l) (s := 0) (mem := 0) hq).2
  · exact .nil

/-- **Crochemore–Perrin Two-Way exact string matching** (`[CrochemorePerrin1991]`): computes the
maximal-suffix critical split `criticalSplitPos p` and minimal global period `p.minPeriod`,
then finds all `0`-indexed occurrences of `p` in `t` in strictly increasing order. -/
def twoWayMatches [LinearOrder α] (p t : List α) : List ℕ :=
  twoWaySearchWithFactorization p t (criticalSplitPos p) (minPeriod p)

/-- Unconditional soundness and completeness of `twoWayMatches`: `s ∈ twoWayMatches p t` iff
`s ≤ t.length` and `p` is a prefix of `t.drop s`. -/
theorem mem_twoWayMatches_iff [LinearOrder α] (p t : List α) (s : ℕ) :
    s ∈ twoWayMatches p t ↔ s ≤ t.length ∧ p <+: t.drop s :=
  mem_twoWaySearchWithFactorization_iff
    (fun hp => (criticalSplitPos_lt_minPeriod hp).le)
    (fun _ => rfl)
    (fun hp => localPeriod_criticalSplitPos hp) s

/-- `twoWayMatches p t` lists all match shifts in strictly increasing order. -/
theorem pairwise_lt_twoWayMatches [LinearOrder α] (p t : List α) :
    (twoWayMatches p t).Pairwise (· < ·) :=
  pairwise_lt_twoWaySearchWithFactorization p t _ _

/-- Two-Way string matching agrees exactly with Knuth–Morris–Pratt matching (`KMP.kmpMatchesList`)
on every pattern and text. -/
theorem twoWayMatches_eq_kmpMatchesList [LinearOrder α] (p t : List α) :
    twoWayMatches p t = KMP.kmpMatchesList p t :=
  (pairwise_lt_twoWayMatches p t).eq_of_mem_iff (KMP.pairwise_lt_kmpMatchesList p t) fun s => by
    rw [mem_twoWayMatches_iff, KMP.mem_kmpMatchesList_iff]

/-! ## Boundary and execution witnesses -/

-- Overlapping, unary, dual-order, empty-pattern, and empty-text boundary witnesses.
private example :
    twoWayMatches ([0, 1, 0] : List ℕ) [0, 1, 0, 1, 0, 1, 0] = [0, 2, 4] ∧
      twoWayMatches ([0, 0] : List ℕ) [0, 0, 0, 0] = [0, 1, 2] ∧
      twoWayMatches ([1, 0, 0, 1] : List ℕ) [1, 0, 0, 1, 0, 0, 1] = [0, 3] ∧
      twoWayMatches ([] : List ℕ) [0, 1] = [0, 1, 2] ∧
      twoWayMatches ([0] : List ℕ) [] = [] := by
  simp only [twoWayMatches_eq_kmpMatchesList, KMP.kmpMatchesList_eq_filter_range]
  decide

-- Sharp `l = q` boundary witness: nontrivial unary critical factorization `p = [0, 0]`,
-- `l = 1 = q = p.minPeriod`, where `twoWaySearchWithFactorization` matches KMP exactly.
private example :
    twoWaySearchWithFactorization ([0, 0] : List ℕ) [0, 0, 0, 0] 1 1 = [0, 1, 2] := by
  have hmin : minPeriod ([0, 0] : List ℕ) = 1 :=
    (minPeriod_eq_iff (by decide)).mpr ⟨Nat.one_pos, by decide, fun _ hq _ => hq⟩
  have hcrit : localPeriod (([0, 0] : List ℕ).take 1) (([0, 0] : List ℕ).drop 1) = 1 := by
    have hpos := localPeriod_pos (u := ([0, 0] : List ℕ).take 1) (v := ([0, 0] : List ℕ).drop 1)
      (by decide)
    have hle := localPeriod_le_minPeriod (([0, 0] : List ℕ).take 1) (([0, 0] : List ℕ).drop 1)
    rw [List.take_append_drop, hmin] at hle
    omega
  have heq : twoWaySearchWithFactorization ([0, 0] : List ℕ) [0, 0, 0, 0] 1 1 =
      KMP.kmpMatchesList ([0, 0] : List ℕ) [0, 0, 0, 0] :=
    (pairwise_lt_twoWaySearchWithFactorization _ _ 1 1).eq_of_mem_iff
      (KMP.pairwise_lt_kmpMatchesList _ _) fun s => by
        rw [mem_twoWaySearchWithFactorization_iff (fun _ => le_rfl) (fun _ => hmin.symm)
          (fun _ => hcrit), KMP.mem_kmpMatchesList_iff]
  rw [heq, KMP.kmpMatchesList_eq_filter_range]
  decide

end Cslib.Algorithms.Lean.TwoWayMatching
