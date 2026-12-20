/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.KtTournament.SurplusNot.Recurrence
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Foundations.Data.Nat.Choose.Two
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Surplus-`NOT` edge-rigidity law `tStar`, inverse `mMax`, and `Δ = 1` rigidity

This module establishes the exact surplus-`NOT` edge-rigidity threshold `tStar`, its strict
monotonicity, the 1-D and circuit edge-rigidity laws (`tStar_le_of_eval1D`, `tStar_le_of_circuit`),
the computable binary-search inverse `mMax` (`mMax_spec`, `edgeCount_ge_of_circuit`), exact 1-D
attainment (`exists_seq_eval1D_eq_pow`), and exact `Δ = 1` zero-edge-savings rigidity for all
`t₀ ≥ 3` (`phiCap_lt_pow_of_delta_one`, `edgeCount_ge_choose_of_delta_one`).

All definitions and theorems in this module are original; background on negation-limited Boolean
circuit complexity appears in [Markov1958], [Fischer1975], and [BealsNishinoTanaka1998].

## Main definitions

* `Cslib.Circuits.Boolean.KtTournament.tStar`: exact surplus-`NOT` threshold `T*(M)`.
* `Cslib.Circuits.Boolean.KtTournament.mMax`: computable binary-search inverse
  `M_max(Δ) = max {M | T*(M) ≤ Δ}` of `tStar`.

## Main results

* `Cslib.Circuits.Boolean.KtTournament.tStar_choose_sub`,
  `Cslib.Circuits.Boolean.KtTournament.tStar_choose_two`: closed-form triangular evaluation of
  `tStar`.
* `Cslib.Circuits.Boolean.KtTournament.tStar_strictMono`: `tStar` is strictly increasing on `ℕ`.
* `Cslib.Circuits.Boolean.KtTournament.tStar_le_of_eval1D`,
  `Cslib.Circuits.Boolean.KtTournament.tStar_le_of_circuit`: `|E_dir(p)| ≤ choose t₀ 2 - M` and
  `2 ^ t₀ ≤ 1 + trChain p X` force `t₀ ≤ p.notCount` and `tStar M ≤ p.notCount - t₀`.
* `Cslib.Circuits.Boolean.KtTournament.mMax_spec`,
  `Cslib.Circuits.Boolean.KtTournament.edgeCount_ge_of_circuit`: binary-search inversion and the
  equivalent edge lower bound `|E_dir(p)| ≥ choose t₀ 2 - mMax (p.notCount - t₀)`.
* `Cslib.Circuits.Boolean.KtTournament.exists_seq_eval1D_eq_pow`: exact 1-D attainment of
  `tStar M`.
* `Cslib.Circuits.Boolean.KtTournament.phiCap_lt_pow_of_delta_one`,
  `Cslib.Circuits.Boolean.KtTournament.edgeCount_ge_choose_of_delta_one`: `Δ = 1` saves `0` direct
  edges for every `t₀ ≥ 3`.

## Implementation notes

* The sorted-list case split behind both `tStar_le_of_eval1D` and `phiCap_lt_pow_of_delta_one` is
  kept `private` and structured through `TriCeilSpec`, `SmallSumSurplus`, and
  `SortedPrefixReduction` so downstream callers see only the clean 1-D, DAG, and circuit bounds.
* `mMax` is kept opaque (not `@[expose]`) and used via `mMax_spec` and `mMax_eq_of_bounds`.

## References

* [R. Beals, T. Nishino, and K. Tanaka, *On the complexity of negation-limited Boolean
  networks*][BealsNishinoTanaka1998]
* [M. J. Fischer, *The complexity of negation-limited networks — a brief survey*][Fischer1975]
* [A. A. Markov, *On the inversion complexity of a system of functions* (J. ACM)][Markov1958]
-/

public section

namespace Cslib.Circuits.Boolean.KtTournament

open Finset

/-! ### Exact surplus-`NOT` threshold `tStar` -/

/-- Exact 1-D surplus-`NOT` threshold `T*(M)`: `0` at `M = 0`, and for `M = choose k 2 - r`
(`k ≥ 2`, `0 ≤ r ≤ k - 2`), `2 ^ k - 2 ^ r - k`. -/
@[expose] def tStar (M : ℕ) : ℕ :=
  if M = 0 then 0
  else
    let k := triCeil M
    2 ^ k - 2 ^ (Nat.choose k 2 - M) - k

@[simp]
theorem tStar_zero : tStar 0 = 0 := rfl

@[simp]
theorem tStar_one : tStar 1 = 1 := by
  have htri : triCeil 1 = 2 :=
    triCeil_eq_of_bounds (by decide) (by decide) fun p _ _ => by
      interval_cases p
      decide
  simp [tStar, htri]

/-- Canonical triangular decomposition `M = choose k 2 - r` with `k = triCeil M ≥ 2` and
`r ≤ k - 2`. -/
private structure TriCeilSpec (M k r : ℕ) : Prop where
  two_le : 2 ≤ k
  rem_le : r ≤ k - 2
  eq_choose_sub : M = Nat.choose k 2 - r

private theorem triCeil_decomp {M : ℕ} (hM : M ≠ 0) :
    TriCeilSpec M (triCeil M) (Nat.choose (triCeil M) 2 - M) := by
  rcases triCeil_spec M with ⟨hk1, hk2, hk3⟩
  set k := triCeil M
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hstep : Nat.choose k 2 = Nat.choose s 2 + s := hs ▸ Nat.choose_two_succ s
  have hk2' : 2 ≤ k := by
    by_contra h
    have := Nat.choose_eq_zero_of_lt (show k < 2 by omega)
    omega
  have := hk3 s (by omega) (by omega)
  exact ⟨hk2', by omega, by omega⟩

theorem tStar_choose_sub {k r : ℕ} (hr : r ≤ k - 1) :
    tStar (Nat.choose k 2 - r) = 2 ^ k - 2 ^ r - k := by
  have hmain : ∀ {m s : ℕ}, 2 ≤ m → s ≤ m - 2 →
      tStar (Nat.choose m 2 - s) = 2 ^ m - 2 ^ s - m := fun {m s} hm hs => by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hstep := Nat.choose_two_succ m'
    have htri : triCeil (Nat.choose (m' + 1) 2 - s) = m' + 1 :=
      triCeil_eq_of_bounds (by omega) (Nat.sub_le _ _) fun p _ hp =>
        (Nat.choose_le_choose 2 (show p ≤ m' by omega)).trans_lt (by omega)
    simp only [tStar, show Nat.choose (m' + 1) 2 - s ≠ 0 by omega, ↓reduceIte, htri,
      show Nat.choose (m' + 1) 2 - (Nat.choose (m' + 1) 2 - s) = s by omega]
  by_cases hk2 : k ≤ 2
  · interval_cases k <;> interval_cases r <;> simp [Nat.choose, tStar_one]
  · by_cases hr2 : r ≤ k - 2
    · exact hmain (by omega) hr2
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hstep := Nat.choose_two_succ k'
      rw [show Nat.choose (k' + 1) 2 - r = Nat.choose k' 2 - 0 by omega,
        hmain (by omega) (Nat.zero_le _), pow_zero, show r = k' by omega, pow_succ]
      omega

theorem tStar_choose_two (k : ℕ) : tStar (Nat.choose k 2) = 2 ^ k - k - 1 := by
  simpa only [Nat.sub_zero, pow_zero, Nat.sub_right_comm] using
    tStar_choose_sub (k := k) (r := 0) (Nat.zero_le _)

/-- `tStar` is strictly increasing on `ℕ`. -/
theorem tStar_strictMono : StrictMono tStar := strictMono_nat_of_lt_succ fun m => by
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · set k := triCeil m
    set r := Nat.choose k 2 - m
    obtain ⟨hk_ge2, hr_le, hm_eq⟩ : TriCeilSpec m k r := triCeil_decomp hm0
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hlt_k' := Nat.lt_two_pow_self (n := k')
    rw [hm_eq, tStar_choose_sub (by omega)]
    by_cases hr0 : r = 0
    · rw [hr0, show Nat.choose k 2 - 0 + 1 = Nat.choose (k + 1) 2 - k' by
          have := Nat.choose_two_succ k
          omega,
        tStar_choose_sub (by omega), pow_zero, hk']
      have : 2 ≤ 2 ^ k' := (show 2 = 2 ^ 1 from rfl) ▸ Nat.pow_le_pow_right (by decide) (by omega)
      simp only [pow_succ]
      omega
    · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      rw [show Nat.choose k 2 - r + 1 = Nat.choose k 2 - r' by omega,
        tStar_choose_sub (by omega), hk', hr']
      have hpk := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r' + 3 ≤ k' + 1)
      have : 1 ≤ 2 ^ r' := Nat.one_le_two_pow
      simp only [pow_succ] at hpk ⊢
      omega

/-! ### Sorted-list analysis and surplus-`NOT` edge-rigidity law -/

/-- Bundled conclusion of the small-sum subcase (`ds.sum ≤ t₀ - 2`). -/
private structure SmallSumSurplus (t₀ M len : ℕ) : Prop where
  le_length : t₀ ≤ len
  tStar_le : tStar M ≤ len - t₀
  two_le_of_four_le : 4 ≤ t₀ → 2 ≤ len - t₀

/-- Small-sum subcase (`ds.sum ≤ t₀ - 2`) of the surplus-`NOT` edge-rigidity law. -/
private theorem subcase_two_c {t₀ M : ℕ} (ht₀ : 2 ≤ t₀) (ds : List ℕ)
    (heval : 2 ^ t₀ ≤ eval1D 1 ds)
    (hM_bd : M ≤ Nat.choose t₀ 2) (hsum_le : ds.sum ≤ Nat.choose t₀ 2 - M)
    (hE_small : ds.sum ≤ t₀ - 2) :
    SmallSumSurplus t₀ M ds.length := by
  have hlen_ge : t₀ ≤ ds.length := by
    by_contra hlt
    have := (heval.trans (eval1D_le_mul_two_pow 1 ds)).trans_lt
      (by simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : ds.length < t₀))
    omega
  have htstar_le : tStar M ≤ 2 ^ t₀ - 2 ^ ds.sum - t₀ :=
    tStar_choose_sub (by omega : ds.sum ≤ t₀ - 1) ▸ tStar_strictMono.monotone (by omega)
  have hsum_bd : ∀ xs : List ℕ, (xs.map (2 ^ ·)).sum + 1 ≤ xs.length + 2 ^ xs.sum := fun xs => by
    induction xs with
    | nil => decide
    | cons d rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, pow_add]
      nlinarith only [ih, Nat.one_le_two_pow (n := d), Nat.one_le_two_pow (n := rest.sum)]
  have hpow_sum := heval.trans (eval1D_le_add_sum_pow 1 ds)
  have hbd := hsum_bd ds
  have hposE : 1 ≤ 2 ^ ds.sum := Nat.one_le_two_pow
  refine ⟨hlen_ge, by omega, fun ht4 => ?_⟩
  have hpow4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : ds.sum + 2 ≤ t₀)
  have h16 : 16 ≤ 2 ^ t₀ := (show 16 = 2 ^ 4 from rfl) ▸ Nat.pow_le_pow_right (by decide) ht4
  obtain ⟨t₀', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t₀ ≠ 0)
  have := Nat.lt_two_pow_self (n := t₀')
  simp only [pow_succ] at hpow4 h16 hpow_sum ⊢
  omega

/-- Sorted prefix obtained in Case 2b of the sorted-list reduction, dropping at least `2` vertices
and `t₀ - 1` edges while still reaching `2 ^ (t₀ - 1)`. -/
private structure SortedPrefixReduction (t₀ : ℕ) (ds pref : List ℕ) : Prop where
  pairwise : pref.Pairwise (· ≤ ·)
  eval_ge : 2 ^ (t₀ - 1) ≤ eval1D 1 pref
  length_add_two_le : pref.length + 2 ≤ ds.length
  sum_add_le : pref.sum + (t₀ - 1) ≤ ds.sum

/-- Shared Case-2 split for sorted lists with maximum degree `≤ t₀ - 2`: either a suffix of length
`≥ 2` carries sum `≥ t₀ - 1` leaving a sorted prefix reaching `2 ^ (t₀ - 1)`, or
`ds.sum ≤ t₀ - 2`. -/
private theorem sorted_split_or_small_sum {t₀ : ℕ} (ht₀ : 2 ≤ t₀) (ds : List ℕ)
    (hsort : ds.Pairwise (· ≤ ·)) (hmax : ∀ d ∈ ds, d ≤ t₀ - 2) (heval : 2 ^ t₀ ≤ eval1D 1 ds) :
    (∃ pref : List ℕ, SortedPrefixReduction t₀ ds pref) ∨ ds.sum ≤ t₀ - 2 := by
  have hne_nil : ds ≠ [] := by
    rintro rfl
    have : 4 ≤ 2 ^ t₀ := (show 4 = 2 ^ 2 from rfl) ▸ Nat.pow_le_pow_right (by decide) ht₀
    simp only [eval1D_nil] at heval
    omega
  set dt := ds.getLast hne_nil
  have hdt_le : dt ≤ t₀ - 2 := hmax dt (List.getLast_mem hne_nil)
  set s := t₀ - 1 - dt
  set a := 2 ^ s
  have hall_le_dt : ∀ d ∈ ds, d ≤ dt := fun d hd =>
    let hsp := (List.dropLast_append_getLast hne_nil).symm
    (List.mem_append.1 (hsp ▸ hd)).elim
      (fun hm => (List.pairwise_append.1 (hsp ▸ hsort)).2.2 d hm _ List.mem_cons_self)
      fun hm => (List.mem_singleton.1 hm).le
  have ha2 : 2 ≤ a := (show 2 = 2 ^ 1 from rfl) ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have ha_mul : a * 2 ^ dt = 2 ^ (t₀ - 1) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hpow_succ : 2 ^ t₀ = 2 ^ (t₀ - 1) * 2 := by
    conv_lhs => rw [show t₀ = t₀ - 1 + 1 by omega, pow_succ]
  have ht_gt_a : a < ds.length := by
    by_contra hle
    have hbd := eval1D_le_add_len_mul_pow 1 dt ds hall_le_dt
    have hm := ha_mul ▸ Nat.mul_le_mul_right (2 ^ dt) (Nat.le_of_not_lt hle)
    have : 2 ≤ 2 ^ (t₀ - 1) :=
      (show 2 = 2 ^ 1 from rfl) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let p := ds.length - a
  let pref := ds.take p
  let suff := ds.drop p
  have hdecomp : ds = pref ++ suff := (List.take_append_drop p ds).symm
  have hsuff_len : suff.length = a := (List.length_drop ..).trans (Nat.sub_sub_self ht_gt_a.le)
  have hpref_len : pref.length = p := (List.length_take ..).trans (min_eq_left (Nat.sub_le _ _))
  have hsum_split : pref.sum + suff.sum = ds.sum := by rw [← List.sum_append, ← hdecomp]
  by_cases h2b : t₀ - 1 ≤ suff.sum
  · refine Or.inl ⟨pref, hsort.sublist (List.take_sublist p ds), ?_, by omega, by omega⟩
    rw [hdecomp, eval1D_append] at heval
    have hsuff_le := eval1D_le_add_len_mul_pow (eval1D 1 pref) dt suff
      fun d hd => hall_le_dt d (List.mem_of_mem_drop hd)
    rw [hsuff_len, ha_mul] at hsuff_le
    omega
  · right
    have hne_s : suff ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast_suff : suff.getLast hne_s = dt := by
      have h1 : ds.getLast hne_nil = (pref ++ suff).getLast (hdecomp ▸ hne_nil) := by congr 1
      rw [List.getLast_append_of_ne_nil] at h1
      exact h1.symm
    have hh0 : suff.head hne_s = 0 := by
      by_contra hpos
      cases hs : suff with
      | nil => exact absurd hs hne_s
      | cons y ys =>
        simp only [hs, List.head_cons] at hpos
        have hps : (y :: ys).Pairwise (· ≤ ·) := hs ▸ hsort.sublist (List.drop_sublist p ds)
        have hdl_sum : 2 ^ s - 1 ≤ suff.dropLast.sum :=
          (show suff.dropLast.length = 2 ^ s - 1 by simp [hsuff_len, a]) ▸
            List.length_le_sum_of_one_le _ fun x hx =>
              (List.mem_cons.1 (hs ▸ List.mem_of_mem_dropLast hx)).elim (fun h => by omega)
                fun hmem => lt_of_lt_of_le (Nat.pos_of_ne_zero hpos)
                  ((List.pairwise_cons.1 hps).1 x hmem)
        have hs_sum : suff.sum = suff.dropLast.sum + dt := by
          simpa [hlast_suff] using congrArg List.sum (List.dropLast_append_getLast hne_s).symm
        have : s ≤ 2 ^ s - 1 := Nat.le_sub_one_of_lt Nat.lt_two_pow_self
        omega
    have hpref_sum0 : pref.sum = 0 := List.sum_eq_zero_iff.2 fun d hd =>
      Nat.le_zero.1 (hh0 ▸ (List.pairwise_append.1 (hdecomp ▸ hsort)).2.2 d hd _
        (List.head_mem hne_s))
    omega

/-- **Sorted 1-D surplus-`NOT` edge-rigidity law.** -/
private theorem tStar_le_of_eval1D_sorted :
    ∀ {t₀ M : ℕ} (ds : List ℕ), ds.Pairwise (· ≤ ·) → 2 ^ t₀ ≤ eval1D 1 ds →
      M ≤ Nat.choose t₀ 2 → ds.sum ≤ Nat.choose t₀ 2 - M →
      t₀ ≤ ds.length ∧ tStar M ≤ ds.length - t₀
  | 0, _, _, _, _, hM_bd, _ => ⟨Nat.zero_le _, by simp [Nat.le_zero.1 hM_bd]⟩
  | 1, _, [], _, heval, _, _ => by
    simp only [eval1D_nil] at heval
    omega
  | 1, _, _ :: _, _, _, hM_bd, _ => by simp [Nat.le_zero.1 hM_bd]
  | t₀' + 2, M, ds, hsort, heval, hM_bd, hsum_le => by
    have ht₀_ge2 : 2 ≤ t₀' + 2 := Nat.le_add_left 2 t₀'
    have hne_nil : ds ≠ [] := by
      rintro rfl
      have : 4 ≤ 2 ^ (t₀' + 2) :=
        (show 4 = 2 ^ 2 from rfl) ▸ Nat.pow_le_pow_right (by decide) ht₀_ge2
      simp only [eval1D_nil] at heval
      omega
    set dt := ds.getLast hne_nil
    have hsplit_last : ds = ds.dropLast ++ [dt] := (List.dropLast_append_getLast hne_nil).symm
    have hstep_choose : Nat.choose (t₀' + 2) 2 = Nat.choose (t₀' + 1) 2 + (t₀' + 1) :=
      Nat.choose_two_succ (t₀' + 1)
    by_cases hcase1 : t₀' + 1 ≤ dt
    · have hpref_eval : 2 ^ (t₀' + 1) ≤ eval1D 1 ds.dropLast := by
        rw [hsplit_last, eval1D_append, pow_succ] at heval
        have h2 := step1D_le_two_mul (eval1D 1 ds.dropLast) dt
        dsimp only [eval1D] at heval
        omega
      have hpref_sum : ds.dropLast.sum + dt = ds.sum := by
        simpa using congrArg List.sum hsplit_last.symm
      obtain ⟨hl, hd⟩ := tStar_le_of_eval1D_sorted (t₀ := t₀' + 1) (M := M) ds.dropLast
        (hsort.sublist (List.dropLast_sublist ds)) hpref_eval (by omega) (by omega)
      have hlen_eq : ds.dropLast.length + 1 = ds.length :=
        (List.length_dropLast ..).symm ▸ Nat.sub_add_cancel (List.length_pos_iff.2 hne_nil)
      exact ⟨by omega, by omega⟩
    · have hmax : ∀ d ∈ ds, d ≤ t₀' + 2 - 2 := fun d hd =>
        (List.mem_append.1 (hsplit_last ▸ hd)).elim
          (fun hm => le_trans
            ((List.pairwise_append.1 (hsplit_last ▸ hsort)).2.2 d hm _ List.mem_cons_self)
            (by omega))
          fun hm => (List.mem_singleton.1 hm).le.trans (by omega)
      rcases sorted_split_or_small_sum ht₀_ge2 ds hsort hmax heval with ⟨pref, hred⟩ | hE_small
      · have hps : pref.sum + (t₀' + 1) ≤ ds.sum := hred.sum_add_le
        have hpl := hred.length_add_two_le
        obtain ⟨hl, hd⟩ := tStar_le_of_eval1D_sorted (t₀ := t₀' + 1) (M := M) pref
          hred.pairwise hred.eval_ge (by omega) (by omega)
        exact ⟨by omega, by omega⟩
      · have hsc := subcase_two_c ht₀_ge2 ds heval hM_bd hsum_le hE_small
        exact ⟨hsc.le_length, hsc.tStar_le⟩

/-- Unsorted 1-D surplus-`NOT` edge-rigidity law via `List.insertionSort`. -/
theorem tStar_le_of_eval1D {t₀ M : ℕ} (ds : List ℕ)
    (heval : 2 ^ t₀ ≤ eval1D 1 ds) (hM_bd : M ≤ Nat.choose t₀ 2)
    (hsum_le : ds.sum ≤ Nat.choose t₀ 2 - M) :
    t₀ ≤ ds.length ∧ tStar M ≤ ds.length - t₀ :=
  let hperm := List.perm_insertionSort (· ≤ ·) ds
  hperm.length_eq ▸ tStar_le_of_eval1D_sorted (ds.insertionSort (· ≤ ·))
    (List.pairwise_insertionSort (· ≤ ·) ds)
    (heval.trans (eval1D_le_insertionSort 1 ds)) hM_bd (hperm.sum_eq.symm ▸ hsum_le)

/-- **Circuit surplus-`NOT` edge-rigidity.** Any De Morgan program `p` achieving
`1 + trChain p X ≥ 2 ^ t₀` with `|E_dir(p)| ≤ choose t₀ 2 - M` must have at least `t₀ + tStar M`
negation gates. -/
theorem tStar_le_of_circuit {n g m t₀ M : ℕ} (p : Program Boolean.signature n g)
    (X : MonoChain n m) (hphi : 2 ^ t₀ ≤ 1 + trChain p X) (hM_bd : M ≤ Nat.choose t₀ 2)
    (hE : (directNotDAG p).edgeCount ≤ Nat.choose t₀ 2 - M) :
    t₀ ≤ p.notCount ∧ tStar M ≤ p.notCount - t₀ := by
  simpa only [List.length_map, List.length_finRange] using tStar_le_of_eval1D
    ((List.finRange p.notCount).map (directNotDAG p).inDeg)
    (hphi.trans ((one_add_trChain_le_phiCap p X).trans (directNotDAG p).phiCap_le_eval1D_inDegs))
    hM_bd hE

/-! ### Computable binary-search inverse `mMax` -/

/-- Upper-bound binary search helper for `mMax`. -/
private def mMaxBinSearch (delta lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    if hi ≤ lo then lo
    else
      let mid := (lo + hi + 1) / 2
      if tStar mid ≤ delta then mMaxBinSearch delta mid hi fuel
      else mMaxBinSearch delta lo (mid - 1) fuel

/-- Computable binary-search inverse `M_max(Δ) = max {M | T*(M) ≤ Δ}` of `tStar`. -/
def mMax (delta : ℕ) : ℕ :=
  if delta = 0 then 0
  else
    let k := Nat.log2 (delta + 2) + 2
    mMaxBinSearch delta 0 (Nat.choose k 2) (k * 2 + 4)

private theorem mMaxBinSearch_spec (delta lo hi fuel : ℕ) (hlo : tStar lo ≤ delta)
    (hhi : delta < tStar (hi + 1)) (hfuel : hi - lo < 2 ^ fuel) :
    tStar (mMaxBinSearch delta lo hi fuel) ≤ delta ∧
      delta < tStar (mMaxBinSearch delta lo hi fuel + 1) := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [mMaxBinSearch]
    exact ⟨hlo, hhi.trans_le (tStar_strictMono.monotone (by omega))⟩
  | succ fuel ih =>
    simp only [mMaxBinSearch]
    have hpf := pow_succ 2 fuel
    split_ifs with hle hmid
    · exact ⟨hlo, hhi.trans_le (tStar_strictMono.monotone (by omega))⟩
    · exact ih _ hi hmid hhi (by omega)
    · refine ih lo ((lo + hi + 1) / 2 - 1) hlo ?_ (by omega)
      rw [show (lo + hi + 1) / 2 - 1 + 1 = (lo + hi + 1) / 2 by omega]
      omega

/-- Exact characterization `tStar (mMax Δ) ≤ Δ < tStar (mMax Δ + 1)`. -/
theorem mMax_spec (delta : ℕ) : tStar (mMax delta) ≤ delta ∧ delta < tStar (mMax delta + 1) := by
  unfold mMax
  split_ifs with h0
  · subst h0
    simp
  · set k := Nat.log2 (delta + 2) + 2
    have hlog : delta + 2 < 2 ^ (Nat.log2 (delta + 2) + 1) := Nat.lt_log2_self
    have hpow_k : 2 ^ k = 2 * 2 ^ (Nat.log2 (delta + 2) + 1) := pow_succ' 2 _
    have hge_k : Nat.log2 (delta + 2) + 1 < 2 ^ (Nat.log2 (delta + 2) + 1) := Nat.lt_two_pow_self
    exact mMaxBinSearch_spec delta 0 (Nat.choose k 2) (k * 2 + 4) (by simp)
      (lt_trans (tStar_choose_two k ▸ by omega) (tStar_strictMono (Nat.lt_succ_self _)))
      ((Nat.choose_le_two_pow k 2).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))

/-- Uniqueness characterization of `mMax Δ`, convenient for fast symbolic certificates. -/
theorem mMax_eq_of_bounds {delta m : ℕ} (hle : tStar m ≤ delta) (hlt : delta < tStar (m + 1)) :
    mMax delta = m :=
  le_antisymm (Nat.le_of_lt_succ (tStar_strictMono.lt_iff_lt.1 ((mMax_spec delta).1.trans_lt hlt)))
    (Nat.le_of_lt_succ (tStar_strictMono.lt_iff_lt.1 (hle.trans_lt (mMax_spec delta).2)))

/-- Edge lower bound form of surplus-`NOT` rigidity:
`|E_dir(p)| ≥ choose t₀ 2 - mMax (p.notCount - t₀)`. -/
theorem edgeCount_ge_of_circuit {n g m t₀ : ℕ} (p : Program Boolean.signature n g)
    (X : MonoChain n m) (hphi : 2 ^ t₀ ≤ 1 + trChain p X) :
    t₀ ≤ p.notCount ∧ Nat.choose t₀ 2 - mMax (p.notCount - t₀) ≤ (directNotDAG p).edgeCount := by
  have ht₀_le : t₀ ≤ p.notCount := by
    by_contra hlt
    have := (hphi.trans
      ((one_add_trChain_le_phiCap p X).trans (directNotDAG p).phiCap_le_two_pow)).trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_of_not_ge hlt))
    omega
  refine ⟨ht₀_le, ?_⟩
  by_contra hlt
  have hts := (tStar_le_of_circuit p X hphi (by omega)
    (by omega : _ ≤ Nat.choose t₀ 2 - (mMax (p.notCount - t₀) + 1))).2
  have := (mMax_spec (p.notCount - t₀)).2
  omega

/-! ### Exact 1-D attainment of `tStar` -/

private theorem eval1D_range_add (k len : ℕ) :
    eval1D (2 ^ k) ((List.range len).map (k + ·)) = 2 ^ (k + len) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, eval1D_append, ih]
    simp only [eval1D, step1D, min_self, ← Nat.add_assoc, pow_succ]
    ring

private theorem sum_range_add_choose_two (k len : ℕ) :
    ((List.range len).map (k + ·)).sum + Nat.choose k 2 = Nat.choose (k + len) 2 := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ← Nat.add_assoc k len 1, Nat.choose_two_succ]
    omega

/-- Exact 1-D attainment of `tStar M` for every `t₀` and `M ≤ Nat.choose t₀ 2`. -/
theorem exists_seq_eval1D_eq_pow {t₀ M : ℕ} (hM : M ≤ Nat.choose t₀ 2) :
    ∃ ds : List ℕ, ds.length = t₀ + tStar M ∧ ds.sum = Nat.choose t₀ 2 - M ∧
      eval1D 1 ds = 2 ^ t₀ := by
  by_cases hM0 : M = 0
  · subst hM0
    refine ⟨(List.range t₀).map (0 + ·), by simp,
      by simpa [Nat.choose_zero_succ] using sum_range_add_choose_two 0 t₀,
      by simpa only [pow_zero, zero_add] using eval1D_range_add 0 t₀⟩
  · have ht₀ : 1 ≤ t₀ := Nat.pos_of_ne_zero fun h => hM0 (Nat.le_zero.1 (by simpa [h] using hM))
    set k := triCeil M
    set r := Nat.choose k 2 - M
    obtain ⟨hk_ge2, hr_le, hM_eq⟩ : TriCeilSpec M k r := triCeil_decomp hM0
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hkt : k ≤ t₀ := triCeil_le_of_le_choose ht₀ hM
    have hrk' : 2 ^ r ≤ 2 ^ k' := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt_k' := Nat.lt_two_pow_self (n := k')
    have hpk : 2 ^ k = 2 * 2 ^ k' := hk' ▸ pow_succ' 2 k'
    have hpr : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    let ds := List.replicate (2 ^ k - 2 ^ r - 1) 0 ++ [r] ++ (List.range (t₀ - k)).map (k + ·)
    refine ⟨ds, ?_, ?_, ?_⟩
    · rw [hM_eq, tStar_choose_sub (by omega)]
      simp only [ds, List.length_append, List.length_replicate, List.length_singleton,
        List.length_map, List.length_range]
      omega
    · have htail_k := Nat.add_sub_cancel' hkt ▸ sum_range_add_choose_two k (t₀ - k)
      simp only [ds, List.sum_append, List.sum_replicate, smul_eq_mul, mul_zero, zero_add,
        List.sum_singleton]
      omega
    · simp only [ds, eval1D_append, eval1D_replicate_zero 1 _ le_rfl]
      rw [show eval1D (1 + (2 ^ k - 2 ^ r - 1)) [r] = 2 ^ k by
          dsimp only [eval1D, step1D]
          rw [min_eq_left (by omega : 2 ^ r ≤ 1 + (2 ^ k - 2 ^ r - 1))]
          omega,
        eval1D_range_add k (t₀ - k), Nat.add_sub_cancel' hkt]

/-! ### `Δ = 1` zero-edge-savings rigidity (`t₀ ≥ 3`) -/

private theorem phiCap_lt_eight_of_four_two (G : TopoDAG 4) (hE : G.edgeCount ≤ 2) :
    G.phiCap < 8 := by
  rw [TopoDAG.phiCap_eq_one_add_sum]
  rw [TopoDAG.edgeCount_eq_sum_inDeg] at hE
  by_cases hex2 : ∃ i : Fin 4, G.inDeg i = 2
  · obtain ⟨i₀, hi₀⟩ := hex2
    have hother : ∀ j ∈ Finset.univ.erase i₀, G.inDeg j = 0 := fun j hj => by
      rw [← Finset.add_sum_erase _ G.inDeg (Finset.mem_univ i₀)] at hE
      have := Finset.single_le_sum (f := G.inDeg) (fun _ _ => Nat.zero_le _) hj
      omega
    have hcap_i₀ : G.capAt i₀ ≤ 3 := G.capAt_le_three_of_inDeg_two i₀ hi₀ fun u hu =>
      hother u (Finset.mem_erase.2 ⟨fun h =>
        lt_irrefl _ (h ▸ TopoDAG.anc_lt (TopoDAG.mem_ancFinset.1 hu)), Finset.mem_univ u⟩)
    have hrest : ∑ j ∈ Finset.univ.erase i₀, G.capAt j ≤ 3 := by
      simpa only [smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin] using Finset.sum_le_card_nsmul (Finset.univ.erase i₀) G.capAt 1 fun j hj =>
        by simpa only [hother j hj, pow_zero] using G.capAt_le_two_pow_inDeg j
    rw [← Finset.add_sum_erase _ G.capAt (Finset.mem_univ i₀)]
    omega
  · push Not at hex2
    have hsum : ∑ i : Fin 4, G.capAt i ≤ ∑ i : Fin 4, (1 + G.inDeg i) :=
      Finset.sum_le_sum fun i _ => (G.capAt_le_two_pow_inDeg i).trans <| by
        have := (Finset.single_le_sum (f := G.inDeg)
          (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hE
        have := hex2 i
        have hle1 : G.inDeg i ≤ 1 := by omega
        interval_cases G.inDeg i <;> decide
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_fin] at hsum
    omega

private theorem phiCap_lt_pow_of_all_inDeg_le {m : ℕ} (G : TopoDAG (m + 5))
    (hE : G.edgeCount < Nat.choose (m + 4) 2)
    (hdeg : ∀ i : Fin (m + 5), G.inDeg i ≤ m + 2) : G.phiCap < 2 ^ (m + 4) := by
  by_contra! hge
  let ds := (List.finRange (m + 5)).map G.inDeg
  have hperm := List.perm_insertionSort (· ≤ ·) ds
  have hsum_s : (ds.insertionSort (· ≤ ·)).sum ≤ Nat.choose (m + 4) 2 - 1 :=
    hperm.sum_eq.symm ▸ Nat.le_sub_one_of_lt hE
  have heval_s : 2 ^ (m + 4) ≤ eval1D 1 (ds.insertionSort (· ≤ ·)) :=
    hge.trans (G.phiCap_le_eval1D_inDegs.trans (eval1D_le_insertionSort 1 ds))
  have hlen_s : (ds.insertionSort (· ≤ ·)).length = m + 5 := by simp [hperm.length_eq, ds]
  have hch4 : Nat.choose (m + 4) 2 = Nat.choose (m + 3) 2 + (m + 3) := Nat.choose_two_succ (m + 3)
  have h1le : 1 ≤ Nat.choose (m + 3) 2 :=
    (show 1 = Nat.choose 2 2 by decide) ▸ Nat.choose_le_choose 2 (by omega)
  rcases sorted_split_or_small_sum (by omega : 2 ≤ m + 4) _ (List.pairwise_insertionSort _ ds)
    (fun d hd => (List.mem_map.1 (hperm.mem_iff.1 hd)).elim fun i ⟨_, he⟩ => he ▸ hdeg i)
    heval_s with ⟨pref, hred⟩ | hE_small
  · have hps : pref.sum + (m + 3) ≤ (ds.insertionSort (· ≤ ·)).sum := hred.sum_add_le
    have hpl := hred.length_add_two_le
    have ⟨_, hd⟩ := tStar_le_of_eval1D_sorted (t₀ := m + 3) (M := 1) pref hred.pairwise hred.eval_ge
      h1le (by omega)
    rw [tStar_one] at hd
    omega
  · have := (subcase_two_c (by omega) _ heval_s (by omega) hsum_s hE_small).two_le_of_four_le
      (by omega)
    omega

/-- **`Δ = 1` zero-edge-savings DAG rigidity.** For every `t₀ ≥ 3` and every
topological DAG `G` on `t₀ + 1` vertices with strictly fewer than `Nat.choose t₀ 2` edges,
`phiCap G < 2 ^ t₀`. -/
theorem phiCap_lt_pow_of_delta_one {t₀ : ℕ} (ht₀ : 3 ≤ t₀) (G : TopoDAG (t₀ + 1))
    (hE : G.edgeCount < Nat.choose t₀ 2) : G.phiCap < 2 ^ t₀ := by
  induction t₀ using Nat.strong_induction_on with
  | _ t₀ ih =>
    by_cases ht3 : t₀ = 3
    · subst ht3
      exact phiCap_lt_eight_of_four_two G (Nat.le_sub_one_of_lt hE)
    · obtain ⟨m, rfl⟩ : ∃ m, t₀ = m + 4 := ⟨t₀ - 4, by omega⟩
      let last : Fin (m + 5) := ⟨m + 4, by omega⟩
      let prev : Fin (m + 5) := ⟨m + 3, by omega⟩
      have hch4 : Nat.choose (m + 4) 2 = Nat.choose (m + 3) 2 + (m + 3) :=
        Nat.choose_two_succ (m + 3)
      have hE_split1 : G.edgeCount = (G.restrictPrefix (m + 4) (by omega)).edgeCount +
          G.inDeg last := by
        simpa only [TopoDAG.edgeCount_restrictPrefix_self] using
          G.edgeCount_restrictPrefix_succ (k := m + 4) (by omega)
      have htop_step : G.phiCap ≤ G.prefixSum (m + 4) +
          min (2 ^ G.inDeg last) (G.prefixSum (m + 4)) := by
        simpa only [G.prefixSum_self] using G.prefixSum_succ_le (k := m + 4) (by omega)
      by_cases hlast_hi : m + 3 ≤ G.inDeg last
      · have hih : G.prefixSum (m + 4) < 2 ^ (m + 3) :=
          (G.phiCap_restrictPrefix (k := m + 4) (by omega)).symm ▸
            ih (m + 3) (by omega) (by omega) (G.restrictPrefix (m + 4) (by omega)) (by omega)
        have : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by ring
        omega
      · by_cases hprev_le : G.inDeg prev ≤ m + 2
        · refine phiCap_lt_pow_of_all_inDeg_le G hE fun i => by
            have := G.inDeg_le i
            have := i.isLt
            by_cases h1 : i.val = m + 4
            · exact (show i = last from Fin.ext h1) ▸ by omega
            · by_cases h2 : i.val = m + 3
              · exact (show i = prev from Fin.ext h2) ▸ by omega
              · omega
        · have hprev_eq : G.inDeg prev = m + 3 := le_antisymm (G.inDeg_le prev) (by omega)
          by_cases hlast0 : G.inDeg last = 0
          · have hcap' : G.prefixSum (m + 4) ≤ 3 * 2 ^ (m + 2) :=
              (G.phiCap_restrictPrefix (k := m + 4) (by omega)).symm ▸
                (G.restrictPrefix (m + 4) (by omega)).phiCap_le_three_mul_pow_of_edgeCount_lt
                  (by omega) (by omega)
            rw [hlast0, pow_zero] at htop_step
            have : 2 ≤ 2 ^ (m + 2) :=
              (show 2 = 2 ^ 1 from rfl) ▸ Nat.pow_le_pow_right (by decide) (by omega)
            have : 2 ^ (m + 4) = 4 * 2 ^ (m + 2) := by ring
            omega
          · have hE_split2 : (G.restrictPrefix (m + 4) (by omega)).edgeCount =
                (G.restrictPrefix (m + 3) (by omega)).edgeCount + G.inDeg prev :=
              G.edgeCount_restrictPrefix_succ (k := m + 3) (by omega)
            have hS_prev : G.prefixSum (m + 4) ≤ 2 * G.prefixSum (m + 3) :=
              ((G.prefixSum_succ_le (k := m + 3) (by omega)).trans
                (Nat.add_le_add_left (min_le_right _ _) _)).trans_eq (two_mul _).symm
            by_cases hlast_mid : G.inDeg last ≤ m + 1
            · have hcap'' : G.prefixSum (m + 3) ≤ 3 * 2 ^ (m + 1) :=
                (G.phiCap_restrictPrefix (k := m + 3) (by omega)).symm ▸
                  (G.restrictPrefix (m + 3) (by omega)).phiCap_le_three_mul_pow_of_edgeCount_lt
                    (by omega) (by omega)
              have hpow_l : 2 ^ G.inDeg last ≤ 2 ^ (m + 1) :=
                Nat.pow_le_pow_right (by decide) hlast_mid
              have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
              have : 2 ^ (m + 4) = 8 * 2 ^ (m + 1) := by ring
              omega
            · have hlast_eq : G.inDeg last = m + 2 := by omega
              have hch3 : Nat.choose (m + 3) 2 = Nat.choose (m + 2) 2 + (m + 2) :=
                Nat.choose_two_succ (m + 2)
              rw [hlast_eq] at htop_step
              by_cases hm0 : m = 0
              · subst hm0
                have hE0 : (G.restrictPrefix (0 + 3) (by omega)).edgeCount = 0 := by
                  have : Nat.choose (0 + 2) 2 = 1 := by decide
                  omega
                have hcap'' := (G.restrictPrefix (0 + 3) (by omega)).phiCap_le_phi1DStar
                rw [hE0, phi1DStar_zero_right, G.phiCap_restrictPrefix] at hcap''
                omega
              · have hih : G.prefixSum (m + 3) < 2 ^ (m + 2) :=
                  (G.phiCap_restrictPrefix (k := m + 3) (by omega)).symm ▸
                    ih (m + 2) (by omega) (by omega)
                      (G.restrictPrefix (m + 3) (by omega)) (by omega)
                have : 2 ^ (m + 4) = 4 * 2 ^ (m + 2) := by ring
                omega

/-- Circuit corollary of `Δ = 1` rigidity: for all `t₀ ≥ 3`, any De Morgan program with at most
`t₀ + 1` negation gates and `2 ^ t₀ ≤ 1 + trChain p X` needs at least `Nat.choose t₀ 2` direct
edges. -/
theorem edgeCount_ge_choose_of_delta_one {n g m t₀ : ℕ} (ht₀ : 3 ≤ t₀)
    (p : Program Boolean.signature n g) (hnot : p.notCount ≤ t₀ + 1) (X : MonoChain n m)
    (hphi : 2 ^ t₀ ≤ 1 + trChain p X) : Nat.choose t₀ 2 ≤ (directNotDAG p).edgeCount := by
  have hmain : ∀ {k : ℕ} (G : TopoDAG k), k ≤ t₀ + 1 → 2 ^ t₀ ≤ G.phiCap →
      Nat.choose t₀ 2 ≤ G.edgeCount := fun {k} G hk hG => by
    by_contra hlt
    rcases lt_trichotomy k t₀ with hlt_t₀ | rfl | hgt_t₀
    · have := G.phiCap_le_two_pow.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt_t₀)
      omega
    · have h3 := G.phiCap_le_three_mul_pow_of_edgeCount_lt (by omega) (by omega)
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
      have : 2 ^ (k' + 2) = 4 * 2 ^ k' := by ring
      simp only [Nat.add_sub_cancel] at h3
      omega
    · obtain rfl : k = t₀ + 1 := by omega
      exact (phiCap_lt_pow_of_delta_one ht₀ G (by omega)).not_ge hG
  exact hmain (directNotDAG p) hnot (hphi.trans (one_add_trChain_le_phiCap p X))

end Cslib.Circuits.Boolean.KtTournament
