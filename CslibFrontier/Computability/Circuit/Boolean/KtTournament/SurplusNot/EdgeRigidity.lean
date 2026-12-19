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
    triCeil_eq_of_bounds (by decide) (by decide) fun p hp1 hp2 => by
      interval_cases p
      decide
  simp only [tStar, one_ne_zero, ↓reduceIte, htri]
  decide

private theorem two_pow_ge_add_two {k : ℕ} (hk : 2 ≤ k) : k + 2 ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm
      decide
    · have hih := ih (by omega)
      rw [pow_succ]
      omega

private theorem two_mul_le_two_pow {k : ℕ} (hk : 4 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 3
    · subst hm
      decide
    · have hih := ih (by omega)
      rw [pow_succ]
      omega

private theorem four_mul_two_pow_le {a b : ℕ} (h : a + 2 ≤ b) : 4 * 2 ^ a ≤ 2 ^ b := by
  calc 4 * 2 ^ a = 2 ^ (a + 2) := by
        rw [pow_succ, pow_succ]
        ring
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h

private theorem choose_two_eq_pred {k : ℕ} (hk : 1 ≤ k) :
    Nat.choose k 2 = Nat.choose (k - 1) 2 + (k - 1) := by
  cases k with
  | zero => omega
  | succ s => exact Nat.choose_two_succ s

/-- Canonical triangular decomposition `M = choose k 2 - r` with `k = triCeil M ≥ 2` and
`r ≤ k - 2`. -/
private structure TriCeilSpec (M k r : ℕ) : Prop where
  two_le : 2 ≤ k
  rem_le : r ≤ k - 2
  eq_choose_sub : M = Nat.choose k 2 - r

private theorem triCeil_decomp {M : ℕ} (hM : M ≠ 0) :
    TriCeilSpec M (triCeil M) (Nat.choose (triCeil M) 2 - M) := by
  set k := triCeil M
  rcases triCeil_spec M with ⟨hk1, hk2, hk3⟩
  change 1 ≤ k at hk1
  change M ≤ Nat.choose k 2 at hk2
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk1' : k = 1 := by omega
    rw [hk1'] at hk2
    have hc : Nat.choose 1 2 = 0 := by decide
    omega
  have hstep_k := choose_two_eq_pred (by omega : 1 ≤ k)
  have hprev := hk3 (k - 1) (by omega) (by omega)
  exact ⟨hk_ge2, by omega, by omega⟩

theorem tStar_choose_sub {k r : ℕ} (hr : r ≤ k - 1) :
    tStar (Nat.choose k 2 - r) = 2 ^ k - 2 ^ r - k := by
  have hlt_sub : ∀ {m s : ℕ}, 2 ≤ m → s ≤ m - 2 →
      tStar (Nat.choose m 2 - s) = 2 ^ m - 2 ^ s - m := by
    intro m s hm hs
    have hstep := choose_two_eq_pred (by omega : 1 ≤ m)
    have hpos : 0 < Nat.choose m 2 - s := by omega
    have htri : triCeil (Nat.choose m 2 - s) = m := by
      refine triCeil_eq_of_bounds (by omega) (Nat.sub_le _ _) fun p _ hp => ?_
      have hp' : p ≤ m - 1 := by omega
      have hmono := Nat.choose_le_choose 2 hp'
      omega
    unfold tStar
    have hne : Nat.choose m 2 - s ≠ 0 := by omega
    have hs_eq : Nat.choose m 2 - (Nat.choose m 2 - s) = s := by omega
    simp only [hne, ↓reduceIte, htri, hs_eq]
  by_cases hk2 : k ≤ 2
  · interval_cases k <;> interval_cases r
    · simp only [Nat.choose, Nat.sub_zero, tStar_zero]
      decide
    · simp only [Nat.choose, Nat.sub_zero]
      decide
    · have hc2 : Nat.choose 2 2 = 1 := by decide
      rw [hc2, Nat.sub_zero, tStar_one]
      decide
    · have hc2 : Nat.choose 2 2 = 1 := by decide
      rw [hc2, Nat.sub_self, tStar_zero]
      decide
  · by_cases hr2 : r ≤ k - 2
    · exact hlt_sub (by omega) hr2
    · have hr_eq : r = k - 1 := by omega
      have hstep := choose_two_eq_pred (by omega : 1 ≤ k)
      have hsub : Nat.choose k 2 - r = Nat.choose (k - 1) 2 - 0 := by omega
      rw [hsub, hlt_sub (by omega) (Nat.zero_le _), pow_zero, hr_eq]
      have hpow := (pow_mul_pow_sub (2 : ℕ) (by omega : 1 ≤ k)).symm
      rw [pow_one] at hpow
      omega

theorem tStar_choose_two (k : ℕ) : tStar (Nat.choose k 2) = 2 ^ k - k - 1 := by
  have h := tStar_choose_sub (k := k) (r := 0) (Nat.zero_le _)
  simp only [Nat.sub_zero, pow_zero] at h
  omega

/-- `tStar` is strictly increasing on `ℕ`. -/
theorem tStar_strictMono : StrictMono tStar := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  by_cases hm0 : m = 0
  · subst hm0
    rw [tStar_zero, zero_add, tStar_one]
    decide
  · set k := triCeil m
    set r := Nat.choose k 2 - m
    obtain ⟨hk_ge2, hr_le, hm_eq⟩ : TriCeilSpec m k r := triCeil_decomp hm0
    rw [hm_eq, tStar_choose_sub (by omega)]
    by_cases hr0 : r = 0
    · -- Crossing a triangular boundary `choose k 2 ↦ choose (k + 1) 2 - (k - 1)`.
      rw [hr0]
      have hstep_succ := Nat.choose_two_succ k
      have hm1_eq : Nat.choose k 2 - 0 + 1 = Nat.choose (k + 1) 2 - (k - 1) := by omega
      rw [hm1_eq, tStar_choose_sub (by omega), pow_zero]
      have hpred_add : k - 1 + 2 = k + 1 := by omega
      have hp1 : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
        rw [← hpred_add, pow_succ, pow_succ]
        ring
      have hp2 := (pow_mul_pow_sub (2 : ℕ) (by omega : 1 ≤ k)).symm
      have hge := two_pow_ge_add_two hk_ge2
      have hk1 : 1 ≤ k - 1 := by omega
      have hp3 : 2 ≤ 2 ^ (k - 1) :=
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) hk1
      omega
    · -- Stepping within the same triangular block (`r ≥ 1`).
      have hm1 : Nat.choose k 2 - r + 1 = Nat.choose k 2 - (r - 1) := by omega
      rw [hm1, tStar_choose_sub (by omega)]
      have hp_r := (pow_mul_pow_sub (2 : ℕ) (by omega : 1 ≤ r)).symm
      have hp_k : 4 * 2 ^ r ≤ 2 ^ k := four_mul_two_pow_le (by omega)
      have hpos_r : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
      by_cases hk3' : k = 3
      · have hr1 : r = 1 := by omega
        rw [hk3', hr1]
        decide
      · have hk4 : 2 * k ≤ 2 ^ k := two_mul_le_two_pow (by omega)
        omega

/-! ### Sorted-list analysis and surplus-`NOT` edge-rigidity law -/

/-- Helper inequality `∑ (2 ^ d - 1) + 1 ≤ 2 ^ (∑ d)`. -/
private theorem sum_two_pow_sub_one_le (xs : List ℕ) :
    (xs.map (fun d => 2 ^ d - 1)).sum + 1 ≤ 2 ^ xs.sum := by
  induction xs with
  | nil => decide
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, pow_add]
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ ds.sum := Nat.one_le_two_pow
    have hsub : 2 ^ d - 1 + 1 = 2 ^ d := Nat.sub_add_cancel h1
    nlinarith

private theorem sum_pow_le_add_pow_sum (xs : List ℕ) :
    (xs.map (fun d => 2 ^ d)).sum ≤ xs.length + 2 ^ xs.sum - 1 := by
  have hadd : (xs.map (fun d => 2 ^ d - 1)).sum + xs.length = (xs.map (fun d => 2 ^ d)).sum := by
    induction xs with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [← ih]
      omega
  have h := sum_two_pow_sub_one_le xs
  omega

/-- Every element of a nondecreasing nonempty list is at most its last element. -/
private theorem forall_le_getLast_of_pairwise {ds : List ℕ} (hsort : ds.Pairwise (· ≤ ·))
    (hne : ds ≠ []) : ∀ d ∈ ds, d ≤ ds.getLast hne := by
  intro d hd
  have hsplit : ds = ds.dropLast ++ [ds.getLast hne] := (List.dropLast_append_getLast hne).symm
  rw [hsplit] at hd
  rcases List.mem_append.mp hd with hmem | hmem
  · obtain ⟨_, _, hrel⟩ := List.pairwise_append.mp (hsplit ▸ hsort)
    exact hrel d hmem (ds.getLast hne) (List.mem_singleton_self _)
  · rw [List.mem_singleton.mp hmem]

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
    have hmul := eval1D_le_mul_two_pow 1 ds
    rw [one_mul] at hmul
    by_contra hlt
    have hpow : 2 ^ ds.length < 2 ^ t₀ := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have htstar_le : tStar M ≤ tStar (Nat.choose t₀ 2 - ds.sum) :=
    tStar_strictMono.monotone (by omega)
  rw [tStar_choose_sub (by omega)] at htstar_le
  have hpow_sum := le_trans heval (eval1D_le_add_sum_pow 1 ds)
  have hsum_bd := sum_pow_le_add_pow_sum ds
  have hposE : 1 ≤ 2 ^ ds.sum := Nat.one_le_two_pow
  refine ⟨hlen_ge, by omega, fun ht4 => ?_⟩
  have hpow4 : 4 * 2 ^ ds.sum ≤ 2 ^ t₀ := four_mul_two_pow_le (by omega)
  have h16 : 16 ≤ 2 ^ t₀ :=
    calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ t₀ := Nat.pow_le_pow_right (by omega) ht4
  have h2k := two_mul_le_two_pow ht4
  omega

/-- Sorted prefix obtained in Case 2b of the sorted-list reduction, dropping at least `2` vertices
and `t₀ - 1` edges while still reaching `2 ^ (t₀ - 1)`. -/
private structure SortedPrefixReduction (t₀ : ℕ) (ds pref : List ℕ) : Prop where
  pairwise : pref.Pairwise (· ≤ ·)
  eval_ge : 2 ^ (t₀ - 1) ≤ eval1D 1 pref
  length_add_two_le : pref.length + 2 ≤ ds.length
  sum_add_le : pref.sum + (t₀ - 1) ≤ ds.sum

/-- If a sorted nonempty suffix of length `2 ^ s` ends at `dt` and has sum strictly below `s + dt`,
then its first element must be `0`. -/
private theorem head_eq_zero_of_sorted_suff_sum_lt {s dt : ℕ} (suff : List ℕ) (hne : suff ≠ [])
    (hsort : suff.Pairwise (· ≤ ·)) (hlen : suff.length = 2 ^ s) (hlast : suff.getLast hne = dt)
    (hsum_lt : suff.sum < s + dt) : suff.head hne = 0 := by
  by_contra hpos
  have hall_ge1 : ∀ x ∈ suff, 1 ≤ x := by
    cases hs : suff with
    | nil => exact absurd hs hne
    | cons y ys =>
      intro x hx
      simp only [hs, List.head_cons] at hpos
      rw [hs] at hsort
      rcases List.mem_cons.mp hx with rfl | hmem
      · omega
      · have hle := (List.pairwise_cons.mp hsort).1 x hmem
        omega
  have hsd : suff = suff.dropLast ++ [dt] := hlast ▸ (List.dropLast_append_getLast hne).symm
  have hdl_sum : 2 ^ s - 1 ≤ suff.dropLast.sum := by
    have hdl_len : suff.dropLast.length = 2 ^ s - 1 := by
      simp only [List.length_dropLast, hlen]
    rw [← hdl_len]
    exact List.length_le_sum_of_one_le _ fun x hx => hall_ge1 x (List.mem_of_mem_dropLast hx)
  have hs_sum : suff.sum = suff.dropLast.sum + dt := by
    conv_lhs => rw [hsd]
    simp only [List.sum_append, List.sum_singleton]
  have hpow_ge : s ≤ 2 ^ s - 1 := Nat.le_sub_one_of_lt Nat.lt_two_pow_self
  omega

/-- Shared Case-2 split for sorted lists with maximum degree `≤ t₀ - 2`: either a suffix of length
`≥ 2` carries sum `≥ t₀ - 1` leaving a sorted prefix reaching `2 ^ (t₀ - 1)`, or
`ds.sum ≤ t₀ - 2`. -/
private theorem sorted_split_or_small_sum {t₀ : ℕ} (ht₀ : 2 ≤ t₀) (ds : List ℕ)
    (hsort : ds.Pairwise (· ≤ ·)) (hmax : ∀ d ∈ ds, d ≤ t₀ - 2) (heval : 2 ^ t₀ ≤ eval1D 1 ds) :
    (∃ pref : List ℕ, SortedPrefixReduction t₀ ds pref) ∨ ds.sum ≤ t₀ - 2 := by
  have hne_nil : ds ≠ [] := by
    intro h
    subst h
    have h4 : 4 ≤ 2 ^ t₀ :=
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ t₀ := Nat.pow_le_pow_right (by omega) ht₀
    simp only [eval1D_nil] at heval
    omega
  -- Phase 1: split off the last `a = 2 ^ (t₀ - 1 - dt)` entries of `ds`.
  set dt := ds.getLast hne_nil
  have hdt_le : dt ≤ t₀ - 2 := hmax dt (List.getLast_mem hne_nil)
  set t₀' := t₀ - 1
  set s := t₀' - dt
  have hall_le_dt : ∀ d ∈ ds, d ≤ dt := forall_le_getLast_of_pairwise hsort hne_nil
  set a := 2 ^ s
  have hs1 : 1 ≤ s := by omega
  have ha2 : 2 ≤ a :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs1
  have ha_mul : a * 2 ^ dt = 2 ^ t₀' := by
    dsimp only [a]
    rw [← pow_add]
    congr 1
    omega
  have ht0_succ : t₀ = t₀' + 1 := by omega
  have ht_gt_a : a < ds.length := by
    by_contra hle
    have hbd := eval1D_le_add_len_mul_pow 1 dt ds hall_le_dt
    have hm : ds.length * 2 ^ dt ≤ a * 2 ^ dt :=
      Nat.mul_le_mul_right _ (Nat.le_of_not_lt hle)
    rw [ha_mul] at hm
    have ht₀'1 : 1 ≤ t₀' := by omega
    have hpow2 : 2 ≤ 2 ^ t₀' :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ t₀' := Nat.pow_le_pow_right (by omega) ht₀'1
    rw [ht0_succ, pow_succ] at heval
    omega
  let p := ds.length - a
  let pref := ds.take p
  let suff := ds.drop p
  have hdecomp : ds = pref ++ suff := (List.take_append_drop p ds).symm
  have hsuff_len : suff.length = a := by
    simp only [suff, List.length_drop, p]
    omega
  have hpref_len : pref.length = p := by
    simp only [pref, List.length_take, p]
    omega
  have hsum_split : pref.sum + suff.sum = ds.sum := by
    conv_rhs => rw [hdecomp]
    simp only [List.sum_append]
  -- Phase 2: if the suffix sum is `≥ t₀'`, recurse on `pref`; otherwise `pref` is all zeros.
  by_cases h2b : t₀' ≤ suff.sum
  · left
    refine ⟨pref, hsort.sublist (List.take_sublist p ds), ?_, by omega, by omega⟩
    change 2 ^ t₀' ≤ eval1D 1 pref
    rw [hdecomp, eval1D_append] at heval
    have hsuff_le := eval1D_le_add_len_mul_pow (eval1D 1 pref) dt suff
      (fun d hd => hall_le_dt d (List.mem_of_mem_drop hd))
    rw [hsuff_len, ha_mul] at hsuff_le
    rw [ht0_succ, pow_succ] at heval
    omega
  · right
    have hne_s : suff ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast_suff : suff.getLast hne_s = dt := by
      have hne_app : pref ++ suff ≠ [] := by
        rw [← hdecomp]
        exact hne_nil
      have h1 : ds.getLast hne_nil = (pref ++ suff).getLast hne_app := by congr 1
      rw [List.getLast_append_of_ne_nil] at h1
      exact h1.symm
    have hh0 : suff.head hne_s = 0 :=
      head_eq_zero_of_sorted_suff_sum_lt suff hne_s
        (hsort.sublist (List.drop_sublist p ds)) hsuff_len hlast_suff (by omega)
    have hhead0 : ∀ d ∈ pref, d = 0 := by
      intro d hd
      obtain ⟨_, _, hrel⟩ := List.pairwise_append.mp (hdecomp ▸ hsort)
      have hle_head : d ≤ suff.head hne_s := hrel d hd _ (List.head_mem hne_s)
      omega
    have hpref_sum0 : pref.sum = 0 := List.sum_eq_zero_iff.mpr hhead0
    omega

/-- **Sorted 1-D surplus-`NOT` edge-rigidity law.** -/
private theorem tStar_le_of_eval1D_sorted {t₀ M : ℕ} (ds : List ℕ)
    (hsort : ds.Pairwise (· ≤ ·)) (heval : 2 ^ t₀ ≤ eval1D 1 ds)
    (hM_bd : M ≤ Nat.choose t₀ 2) (hsum_le : ds.sum ≤ Nat.choose t₀ 2 - M) :
    t₀ ≤ ds.length ∧ tStar M ≤ ds.length - t₀ := by
  induction t₀ generalizing ds M with
  | zero =>
    have hM0 : M = 0 := by
      have hc : Nat.choose 0 2 = 0 := by decide
      omega
    subst hM0
    exact ⟨Nat.zero_le _, by simp only [tStar_zero, Nat.zero_le]⟩
  | succ t₀' ih =>
    by_cases hbase : t₀' = 0
    · subst hbase
      have hM0 : M = 0 := by
        have hc : Nat.choose (0 + 1) 2 = 0 := by decide
        omega
      subst hM0
      have hlen : 1 ≤ ds.length := by
        cases ds with
        | nil =>
          simp only [eval1D_nil] at heval
          omega
        | cons _ _ =>
          simp only [List.length_cons]
          omega
      exact ⟨hlen, by simp only [tStar_zero, Nat.zero_le]⟩
    · set t₀ := t₀' + 1
      have ht₀_ge2 : 2 ≤ t₀ := by omega
      have hne_nil : ds ≠ [] := by
        intro h
        subst h
        have h4 : 4 ≤ 2 ^ t₀ :=
          calc 4 = 2 ^ 2 := rfl
            _ ≤ 2 ^ t₀ := Nat.pow_le_pow_right (by omega) ht₀_ge2
        simp only [eval1D_nil] at heval
        omega
      set dt := ds.getLast hne_nil
      have hsplit_last : ds = ds.dropLast ++ [dt] := (List.dropLast_append_getLast hne_nil).symm
      have hstep_choose : Nat.choose t₀ 2 = Nat.choose t₀' 2 + t₀' := Nat.choose_two_succ t₀'
      by_cases hcase1 : t₀' ≤ dt
      · -- Case 1: last degree `dt ≥ t₀'`, so dropping the last entry steps `t₀ ↦ t₀'`.
        let pref := ds.dropLast
        have hpref_eval : 2 ^ t₀' ≤ eval1D 1 pref := by
          rw [hsplit_last, eval1D_append] at heval
          dsimp only [eval1D] at heval
          change 2 ^ t₀ ≤ step1D (eval1D 1 pref) dt at heval
          have h2 := step1D_le_two_mul (eval1D 1 pref) dt
          rw [pow_succ] at heval
          omega
        have hpref_sum : pref.sum + dt = ds.sum := by
          conv_rhs => rw [hsplit_last]
          simp only [List.sum_append, List.sum_singleton, pref]
        obtain ⟨hl, hd⟩ := ih (M := M) pref (hsort.sublist (List.dropLast_sublist ds)) hpref_eval
          (by omega) (by omega)
        have hlen_eq : ds.length = pref.length + 1 := by
          conv_lhs => rw [hsplit_last]
          simp only [List.length_append, List.length_singleton, pref]
        exact ⟨by omega, by omega⟩
      · -- Case 2: every degree is `≤ t₀ - 2`, handled via `sorted_split_or_small_sum`.
        have hmax : ∀ d ∈ ds, d ≤ t₀ - 2 := fun d hd => by
          have hle := forall_le_getLast_of_pairwise hsort hne_nil d hd
          omega
        rcases sorted_split_or_small_sum ht₀_ge2 ds hsort hmax heval with
          ⟨pref, hred⟩ | hE_small
        · have hpref_eval' : 2 ^ t₀' ≤ eval1D 1 pref := hred.eval_ge
          have hpref_sum := hred.sum_add_le
          have hpref_len := hred.length_add_two_le
          obtain ⟨hl, hd⟩ := ih (M := M) pref hred.pairwise hpref_eval' (by omega) (by omega)
          exact ⟨by omega, by omega⟩
        · have hsc := subcase_two_c ht₀_ge2 ds heval hM_bd hsum_le hE_small
          exact ⟨hsc.le_length, hsc.tStar_le⟩

/-- Case-2 strict surplus lemma used in `Δ = 1` rigidity: when `t₀ ≥ 4` and every degree is
`≤ t₀ - 2`, reaching `2 ^ t₀` with at least one missing edge forces `Δ ≥ 2`. -/
private theorem two_le_surplus_of_max_le {t₀ : ℕ} (ht₀ : 4 ≤ t₀) (ds : List ℕ)
    (hsort : ds.Pairwise (· ≤ ·)) (hmax : ∀ d ∈ ds, d ≤ t₀ - 2)
    (heval : 2 ^ t₀ ≤ eval1D 1 ds) (hsum_le : ds.sum ≤ Nat.choose t₀ 2 - 1) :
    2 ≤ ds.length - t₀ := by
  have ht₀_ge2 : 2 ≤ t₀ := by omega
  have hstep_choose := choose_two_eq_pred (by omega : 1 ≤ t₀)
  rcases sorted_split_or_small_sum ht₀_ge2 ds hsort hmax heval with
    ⟨pref, hred⟩ | hE_small
  · have h2_le : 2 ≤ t₀ - 1 := by omega
    have h1_le : 1 ≤ Nat.choose (t₀ - 1) 2 :=
      calc 1 = Nat.choose 2 2 := by decide
        _ ≤ Nat.choose (t₀ - 1) 2 := Nat.choose_le_choose 2 h2_le
    have hpref_sum := hred.sum_add_le
    obtain ⟨hl, hd⟩ := tStar_le_of_eval1D_sorted pref hred.pairwise hred.eval_ge h1_le (by omega)
    rw [tStar_one] at hd
    have := hred.length_add_two_le
    omega
  · have h1_le : 1 ≤ Nat.choose t₀ 2 :=
      calc 1 = Nat.choose 2 2 := by decide
        _ ≤ Nat.choose t₀ 2 := Nat.choose_le_choose 2 ht₀_ge2
    exact (subcase_two_c ht₀_ge2 ds heval h1_le hsum_le hE_small).two_le_of_four_le ht₀

/-- Unsorted 1-D surplus-`NOT` edge-rigidity law via `List.insertionSort`. -/
theorem tStar_le_of_eval1D {t₀ M : ℕ} (ds : List ℕ)
    (heval : 2 ^ t₀ ≤ eval1D 1 ds) (hM_bd : M ≤ Nat.choose t₀ 2)
    (hsum_le : ds.sum ≤ Nat.choose t₀ 2 - M) :
    t₀ ≤ ds.length ∧ tStar M ≤ ds.length - t₀ := by
  have hperm := List.perm_insertionSort (· ≤ ·) ds
  have hsum_sorted : (ds.insertionSort (· ≤ ·)).sum ≤ Nat.choose t₀ 2 - M := by
    rw [hperm.sum_eq]
    exact hsum_le
  have h := tStar_le_of_eval1D_sorted (ds.insertionSort (· ≤ ·))
    (List.pairwise_insertionSort (· ≤ ·) ds)
    (le_trans heval (eval1D_le_insertionSort 1 ds)) hM_bd hsum_sorted
  rwa [hperm.length_eq] at h

/-- **Circuit surplus-`NOT` edge-rigidity.** Any De Morgan program `p` achieving
`1 + trChain p X ≥ 2 ^ t₀` with `|E_dir(p)| ≤ choose t₀ 2 - M` must have at least `t₀ + tStar M`
negation gates. -/
theorem tStar_le_of_circuit {n g m t₀ M : ℕ} (p : Program Boolean.signature n g)
    (X : MonoChain n m) (hphi : 2 ^ t₀ ≤ 1 + trChain p X) (hM_bd : M ≤ Nat.choose t₀ 2)
    (hE : (directNotDAG p).edgeCount ≤ Nat.choose t₀ 2 - M) :
    t₀ ≤ p.notCount ∧ tStar M ≤ p.notCount - t₀ := by
  let ds := (List.finRange p.notCount).map (directNotDAG p).inDeg
  have heval : 2 ^ t₀ ≤ eval1D 1 ds :=
    le_trans hphi
      (le_trans (one_add_trChain_le_phiCap p X) (directNotDAG p).phiCap_le_eval1D_inDegs)
  have hsum : ds.sum = (directNotDAG p).edgeCount := rfl
  have hlen : ds.length = p.notCount := by
    simp only [ds, List.length_map, List.length_finRange]
  have h := tStar_le_of_eval1D ds heval hM_bd (hsum ▸ hE)
  rwa [hlen] at h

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
    have heq : hi ≤ lo := by omega
    simp only [mMaxBinSearch]
    refine ⟨hlo, ?_⟩
    exact lt_of_lt_of_le hhi (tStar_strictMono.monotone (by omega))
  | succ fuel ih =>
    simp only [mMaxBinSearch]
    split_ifs with hle hmid
    · exact ⟨hlo, lt_of_lt_of_le hhi (tStar_strictMono.monotone (by omega))⟩
    · refine ih ((lo + hi + 1) / 2) hi hmid hhi ?_
      rw [pow_succ] at hfuel
      omega
    · refine ih lo ((lo + hi + 1) / 2 - 1) hlo ?_ ?_
      · have heq : (lo + hi + 1) / 2 - 1 + 1 = (lo + hi + 1) / 2 := by omega
        rw [heq]
        omega
      · rw [pow_succ] at hfuel
        omega

/-- Exact characterization `tStar (mMax Δ) ≤ Δ < tStar (mMax Δ + 1)`. -/
theorem mMax_spec (delta : ℕ) : tStar (mMax delta) ≤ delta ∧ delta < tStar (mMax delta + 1) := by
  unfold mMax
  split_ifs with h0
  · subst h0
    rw [tStar_zero, zero_add, tStar_one]
    decide
  · set k := Nat.log2 (delta + 2) + 2
    have hlog : delta + 2 < 2 ^ (Nat.log2 (delta + 2) + 1) := Nat.lt_log2_self
    have hpow_k : 2 ^ k = 2 * 2 ^ (Nat.log2 (delta + 2) + 1) := by
      dsimp only [k]
      rw [pow_succ]
      ring
    have hge_k : Nat.log2 (delta + 2) + 1 < 2 ^ (Nat.log2 (delta + 2) + 1) := Nat.lt_two_pow_self
    have hhi_strict : delta < tStar (Nat.choose k 2) := by
      rw [tStar_choose_two k]
      omega
    have hhi : delta < tStar (Nat.choose k 2 + 1) :=
      lt_trans hhi_strict (tStar_strictMono (Nat.lt_succ_self _))
    exact mMaxBinSearch_spec delta 0 (Nat.choose k 2) (k * 2 + 4)
      (by simp only [tStar_zero, Nat.zero_le]) hhi
      ((Nat.choose_le_two_pow k 2).trans_lt (Nat.pow_lt_pow_right (by omega) (by omega)))

/-- Uniqueness characterization of `mMax Δ`, convenient for fast symbolic certificates. -/
theorem mMax_eq_of_bounds {delta m : ℕ} (hle : tStar m ≤ delta) (hlt : delta < tStar (m + 1)) :
    mMax delta = m := by
  rcases mMax_spec delta with ⟨h1, h2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hm : mMax delta + 1 ≤ m := by omega
    have := tStar_strictMono.monotone hm
    omega
  · have hm : m + 1 ≤ mMax delta := by omega
    have := tStar_strictMono.monotone hm
    omega

/-- Edge lower bound form of surplus-`NOT` rigidity:
`|E_dir(p)| ≥ choose t₀ 2 - mMax (p.notCount - t₀)`. -/
theorem edgeCount_ge_of_circuit {n g m t₀ : ℕ} (p : Program Boolean.signature n g)
    (X : MonoChain n m) (hphi : 2 ^ t₀ ≤ 1 + trChain p X) :
    t₀ ≤ p.notCount ∧ Nat.choose t₀ 2 - mMax (p.notCount - t₀) ≤ (directNotDAG p).edgeCount := by
  have ht₀_le : t₀ ≤ p.notCount := by
    have hpow := le_trans hphi (le_trans (one_add_trChain_le_phiCap p X)
      (directNotDAG p).phiCap_le_two_pow)
    by_contra hlt
    have := Nat.pow_lt_pow_right (by omega : 1 < 2) (Nat.lt_of_not_ge hlt)
    omega
  refine ⟨ht₀_le, ?_⟩
  by_contra hlt
  set Δ := p.notCount - t₀
  have hM_bd : mMax Δ + 1 ≤ Nat.choose t₀ 2 := by omega
  have hE : (directNotDAG p).edgeCount ≤ Nat.choose t₀ 2 - (mMax Δ + 1) := by omega
  have hts := (tStar_le_of_circuit p X hphi hM_bd hE).2
  have hspec := (mMax_spec Δ).2
  omega

/-! ### Exact 1-D attainment of `tStar` -/

private theorem eval1D_range_add (k len : ℕ) :
    eval1D (2 ^ k) ((List.range len).map (k + ·)) = 2 ^ (k + len) := by
  induction len with
  | zero => simp only [List.range_zero, List.map_nil, eval1D_nil, add_zero]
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
      List.sum_singleton]
    have hch : Nat.choose (k + (len + 1)) 2 = Nat.choose (k + len) 2 + (k + len) := by
      rw [← Nat.add_assoc]
      exact Nat.choose_two_succ (k + len)
    omega

/-- Exact 1-D attainment of `tStar M` for every `t₀` and `M ≤ Nat.choose t₀ 2`. -/
theorem exists_seq_eval1D_eq_pow {t₀ M : ℕ} (hM : M ≤ Nat.choose t₀ 2) :
    ∃ ds : List ℕ, ds.length = t₀ + tStar M ∧ ds.sum = Nat.choose t₀ 2 - M ∧
      eval1D 1 ds = 2 ^ t₀ := by
  by_cases hM0 : M = 0
  · subst hM0
    refine ⟨(List.range t₀).map (0 + ·), by simp, ?_,
      by simpa only [pow_zero, zero_add] using eval1D_range_add 0 t₀⟩
    have hs := sum_range_add_choose_two 0 t₀
    rw [Nat.choose_zero_succ, add_zero, zero_add] at hs
    simpa only [Nat.sub_zero] using hs
  · have ht₀ : 1 ≤ t₀ := by
      by_contra h
      have h0 : t₀ = 0 := by omega
      subst h0
      have hc : Nat.choose 0 2 = 0 := by decide
      omega
    set k := triCeil M
    set r := Nat.choose k 2 - M
    obtain ⟨hk_ge2, hr_le, hM_eq⟩ : TriCeilSpec M k r := triCeil_decomp hM0
    have hkt : k ≤ t₀ := triCeil_le_of_le_choose ht₀ hM
    have hpow_kr : 4 * 2 ^ r ≤ 2 ^ k := four_mul_two_pow_le (by omega)
    have hpr : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hkr_le : 2 ^ r + k ≤ 2 ^ k := by
      by_cases hk3' : k ≤ 3
      · interval_cases k <;> interval_cases r <;> decide
      · have := two_mul_le_two_pow (by omega : 4 ≤ k)
        omega
    -- Construct `2 ^ k - 2 ^ r - 1` zeros, followed by `[r]`, followed by `k, k + 1, ..., t₀ - 1`.
    let ds := List.replicate (2 ^ k - 2 ^ r - 1) 0 ++ [r] ++ (List.range (t₀ - k)).map (k + ·)
    refine ⟨ds, ?_, ?_, ?_⟩
    · rw [hM_eq, tStar_choose_sub (by omega)]
      simp only [ds, List.length_append, List.length_replicate, List.length_singleton,
        List.length_map, List.length_range]
      omega
    · have htail_k := sum_range_add_choose_two k (t₀ - k)
      rw [Nat.add_sub_cancel' hkt] at htail_k
      simp only [ds, List.sum_append, List.sum_replicate, smul_eq_mul, mul_zero, zero_add,
        List.sum_singleton]
      omega
    · simp only [ds, eval1D_append, eval1D_replicate_zero 1 _ le_rfl]
      have hmid : eval1D (1 + (2 ^ k - 2 ^ r - 1)) [r] = 2 ^ k := by
        dsimp only [eval1D, step1D]
        rw [min_eq_left (by omega : 2 ^ r ≤ 1 + (2 ^ k - 2 ^ r - 1))]
        omega
      rw [hmid, eval1D_range_add k (t₀ - k), Nat.add_sub_cancel' hkt]

/-! ### `Δ = 1` zero-edge-savings rigidity (`t₀ ≥ 3`) -/

private theorem phiCap_lt_eight_of_four_two (G : TopoDAG 4) (hE : G.edgeCount ≤ 2) :
    G.phiCap < 8 := by
  rw [TopoDAG.phiCap_eq_one_add_sum]
  rw [TopoDAG.edgeCount_eq_sum_inDeg] at hE
  by_cases hex2 : ∃ i : Fin 4, G.inDeg i = 2
  · obtain ⟨i₀, hi₀⟩ := hex2
    have hother : ∀ j ∈ Finset.univ.erase i₀, G.inDeg j = 0 := by
      intro j hj
      rw [← Finset.add_sum_erase _ (G.inDeg) (Finset.mem_univ i₀)] at hE
      have hle := Finset.single_le_sum (f := G.inDeg) (fun _ _ => Nat.zero_le _) hj
      omega
    have hcap_other : ∀ j ∈ Finset.univ.erase i₀, G.capAt j ≤ 1 := fun j hj => by
      have hle := G.capAt_le_two_pow_inDeg j
      rw [hother j hj, pow_zero] at hle
      exact hle
    have hcap_i₀ : G.capAt i₀ ≤ 3 := G.capAt_le_three_of_inDeg_two i₀ hi₀ fun u hu => by
      refine hother u (Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ u⟩)
      subst h
      exact lt_irrefl _ (TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hu))
    have hrest : ∑ j ∈ Finset.univ.erase i₀, G.capAt j ≤ 3 := by
      have hsum := Finset.sum_le_card_nsmul _ _ 1 hcap_other
      simpa only [smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin] using hsum
    rw [← Finset.add_sum_erase _ (G.capAt) (Finset.mem_univ i₀)]
    omega
  · push Not at hex2
    have hstep_le : ∀ i : Fin 4, G.capAt i ≤ 1 + G.inDeg i := by
      intro i
      have h1 := G.capAt_le_two_pow_inDeg i
      have hi_le : G.inDeg i ≤ 2 :=
        le_trans (Finset.single_le_sum (f := G.inDeg) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)) hE
      have hne := hex2 i
      have hle1 : G.inDeg i ≤ 1 := by omega
      interval_cases (G.inDeg i) <;> simp_all only [pow_zero, pow_one, add_zero, le_rfl]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep_le i
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_fin] at hsum
    omega

private theorem TopoDAG.cast_phiCap_edgeCount {t₁ t₂ : ℕ} (h : t₁ = t₂) (G : TopoDAG t₁) :
    (h ▸ G : TopoDAG t₂).phiCap = G.phiCap ∧
      (h ▸ G : TopoDAG t₂).edgeCount = G.edgeCount := by
  subst h
  exact ⟨rfl, rfl⟩

private theorem TopoDAG.prefixSum_succ_le_two_mul {t k : ℕ} (G : TopoDAG t) (hk : k < t) :
    G.prefixSum (k + 1) ≤ 2 * G.prefixSum k := by
  have h1 := G.prefixSum_succ_le hk
  have h2 := Nat.min_le_right (2 ^ G.inDeg ⟨k, hk⟩) (G.prefixSum k)
  omega

private theorem TopoDAG.prefixSum_succ_le_add_pow {t k : ℕ} (G : TopoDAG t) (hk : k < t) :
    G.prefixSum (k + 1) ≤ G.prefixSum k + 2 ^ G.inDeg ⟨k, hk⟩ := by
  have h1 := G.prefixSum_succ_le hk
  have h2 := Nat.min_le_left (2 ^ G.inDeg ⟨k, hk⟩) (G.prefixSum k)
  omega

/-- DAG-level wrapper for Case 2 of `Δ = 1` rigidity: if every vertex of `G : TopoDAG (m + 5)` has
in-degree `≤ m + 2` and `G.edgeCount < Nat.choose (m + 4) 2`, then `G.phiCap < 2 ^ (m + 4)`. -/
private theorem phiCap_lt_pow_of_all_inDeg_le {m : ℕ} (G : TopoDAG (m + 5))
    (hE : G.edgeCount < Nat.choose (m + 4) 2)
    (hdeg : ∀ i : Fin (m + 5), G.inDeg i ≤ m + 2) : G.phiCap < 2 ^ (m + 4) := by
  by_contra hge
  push Not at hge
  let ds := (List.finRange (m + 5)).map G.inDeg
  have hperm := List.perm_insertionSort (· ≤ ·) ds
  have hall : ∀ d ∈ ds.insertionSort (· ≤ ·), d ≤ (m + 4) - 2 := fun d hd => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hd)
    exact hdeg i
  have hsum_sorted : (ds.insertionSort (· ≤ ·)).sum ≤ Nat.choose (m + 4) 2 - 1 := by
    rw [hperm.sum_eq]
    exact Nat.le_sub_one_of_lt hE
  have h2 := two_le_surplus_of_max_le (t₀ := m + 4) (by omega) (ds.insertionSort (· ≤ ·))
    (List.pairwise_insertionSort (· ≤ ·) ds) hall
    (le_trans hge (le_trans G.phiCap_le_eval1D_inDegs (eval1D_le_insertionSort 1 ds)))
    hsum_sorted
  rw [hperm.length_eq] at h2
  have hlen : ds.length = m + 5 := by
    simp only [ds, List.length_map, List.length_finRange]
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
      have hc : Nat.choose 3 2 = 3 := by decide
      exact phiCap_lt_eight_of_four_two G (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, t₀ = m + 4 := ⟨t₀ - 4, by omega⟩
      let last : Fin (m + 5) := ⟨m + 4, by omega⟩
      let prev : Fin (m + 5) := ⟨m + 3, by omega⟩
      have hch4 : Nat.choose (m + 4) 2 = Nat.choose (m + 3) 2 + (m + 3) :=
        Nat.choose_two_succ (m + 3)
      have hE_split1 : G.edgeCount = (G.restrictPrefix (m + 4) (by omega)).edgeCount +
          G.inDeg last := by
        simpa only [TopoDAG.edgeCount_restrictPrefix_self] using
          G.edgeCount_restrictPrefix_succ (k := m + 4) (by omega)
      have htop_two : G.phiCap ≤ 2 * G.prefixSum (m + 4) := by
        simpa only [G.prefixSum_self] using G.prefixSum_succ_le_two_mul (k := m + 4) (by omega)
      have htop_pow : G.phiCap ≤ G.prefixSum (m + 4) + 2 ^ G.inDeg last := by
        simpa only [G.prefixSum_self] using G.prefixSum_succ_le_add_pow (k := m + 4) (by omega)
      -- Case 1: last vertex has in-degree `≥ m + 3`; apply IH to the `(m + 4)`-vertex prefix.
      by_cases hlast_hi : m + 3 ≤ G.inDeg last
      · have hih := ih (m + 3) (by omega) (by omega) (G.restrictPrefix (m + 4) (by omega))
          (by omega)
        rw [G.phiCap_restrictPrefix] at hih
        change G.prefixSum (m + 4) < 2 ^ (m + 3) at hih
        rw [pow_succ]
        omega
      · -- Case 2: both `last` and `prev` have in-degree `≤ m + 2`; apply the sorted Case-2 bound.
        by_cases hprev_le : G.inDeg prev ≤ m + 2
        · refine phiCap_lt_pow_of_all_inDeg_le G hE fun i => ?_
          rcases eq_or_ne i last with rfl | h1
          · omega
          · rcases eq_or_ne i prev with rfl | h2
            · omega
            · have hi1 : i.val ≠ m + 4 := Fin.val_ne_of_ne h1
              have hi2 : i.val ≠ m + 3 := Fin.val_ne_of_ne h2
              have hiLt := i.isLt
              exact le_trans (G.inDeg_le i) (by omega)
        · -- Case 3: `inDeg prev = m + 3` and `inDeg last ≤ m + 2`; split on `inDeg last`.
          have hprev_eq : G.inDeg prev = m + 3 := le_antisymm (G.inDeg_le prev) (by omega)
          have hpow2 : 2 ^ (m + 4) = 4 * 2 ^ (m + 2) := by
            rw [pow_succ, pow_succ]
            ring
          by_cases hlast0 : G.inDeg last = 0
          · have hcap' :=
              (G.restrictPrefix (m + 4) (by omega)).phiCap_le_three_mul_pow_of_edgeCount_lt
                (by omega) (by omega)
            have hsub2 : m + 4 - 2 = m + 2 := by omega
            rw [G.phiCap_restrictPrefix, hsub2] at hcap'
            rw [hlast0, pow_zero] at htop_pow
            have hpos : 2 ≤ 2 ^ (m + 2) :=
              calc 2 = 2 ^ 1 := rfl
                _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          · have hE_split2 : (G.restrictPrefix (m + 4) (by omega)).edgeCount =
                (G.restrictPrefix (m + 3) (by omega)).edgeCount + G.inDeg prev :=
              G.edgeCount_restrictPrefix_succ (k := m + 3) (by omega)
            have hS_prev : G.prefixSum (m + 4) ≤ 2 * G.prefixSum (m + 3) :=
              G.prefixSum_succ_le_two_mul (k := m + 3) (by omega)
            by_cases hlast_mid : G.inDeg last ≤ m + 1
            · have hcap'' :=
                (G.restrictPrefix (m + 3) (by omega)).phiCap_le_three_mul_pow_of_edgeCount_lt
                  (by omega) (by omega)
              have hsub1 : m + 3 - 2 = m + 1 := by omega
              rw [G.phiCap_restrictPrefix, hsub1] at hcap''
              have hpow_l : 2 ^ G.inDeg last ≤ 2 ^ (m + 1) :=
                Nat.pow_le_pow_right (by omega) hlast_mid
              have hpow3 : 2 ^ (m + 4) = 8 * 2 ^ (m + 1) := by
                rw [pow_succ, pow_succ, pow_succ]
                ring
              have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
              omega
            · have hlast_eq : G.inDeg last = m + 2 := by omega
              have hch3 : Nat.choose (m + 3) 2 = Nat.choose (m + 2) 2 + (m + 2) :=
                Nat.choose_two_succ (m + 2)
              rw [hlast_eq] at htop_pow
              by_cases hm0 : m = 0
              · subst hm0
                have hE0 : (G.restrictPrefix (0 + 3) (by omega)).edgeCount = 0 := by
                  have hc : Nat.choose (0 + 2) 2 = 1 := by decide
                  omega
                have hcap'' : (G.restrictPrefix (0 + 3) (by omega)).phiCap ≤ 4 := by
                  have h := (G.restrictPrefix (0 + 3) (by omega)).phiCap_le_phi1DStar
                  rw [hE0, phi1DStar_zero_right] at h
                  exact h
                rw [G.phiCap_restrictPrefix] at hcap''
                omega
              · have hih := ih (m + 2) (by omega) (by omega)
                  (G.restrictPrefix (m + 3) (by omega)) (by omega)
                rw [G.phiCap_restrictPrefix] at hih
                change G.prefixSum (m + 3) < 2 ^ (m + 2) at hih
                omega

/-- Circuit corollary of `Δ = 1` rigidity: for all `t₀ ≥ 3`, any De Morgan program with at most
`t₀ + 1` negation gates and `2 ^ t₀ ≤ 1 + trChain p X` needs at least `Nat.choose t₀ 2` direct
edges. -/
theorem edgeCount_ge_choose_of_delta_one {n g m t₀ : ℕ} (ht₀ : 3 ≤ t₀)
    (p : Program Boolean.signature n g) (hnot : p.notCount ≤ t₀ + 1) (X : MonoChain n m)
    (hphi : 2 ^ t₀ ≤ 1 + trChain p X) : Nat.choose t₀ 2 ≤ (directNotDAG p).edgeCount := by
  by_contra hlt
  have h1 := one_add_trChain_le_phiCap p X
  by_cases hlt_t₀ : p.notCount < t₀
  · have h2 := (directNotDAG p).phiCap_le_two_pow
    have hpow := Nat.pow_lt_pow_right (by omega : 1 < 2) hlt_t₀
    omega
  · by_cases heq_t₀ : p.notCount = t₀
    · rcases TopoDAG.cast_phiCap_edgeCount heq_t₀ (directNotDAG p) with ⟨hcap_eq, hedge_eq⟩
      have h2 := (heq_t₀ ▸ directNotDAG p).phiCap_le_three_mul_pow_of_edgeCount_lt
        (by omega) (by omega)
      have hpow := (pow_mul_pow_sub (2 : ℕ) (by omega : 2 ≤ t₀)).symm
      have hpos : 1 ≤ 2 ^ (t₀ - 2) := Nat.one_le_two_pow
      omega
    · have heq_succ : p.notCount = t₀ + 1 := by omega
      rcases TopoDAG.cast_phiCap_edgeCount heq_succ (directNotDAG p) with ⟨hcap_eq, hedge_eq⟩
      have h2 := phiCap_lt_pow_of_delta_one ht₀ (heq_succ ▸ directNotDAG p) (by omega)
      omega

end Cslib.Circuits.Boolean.KtTournament
