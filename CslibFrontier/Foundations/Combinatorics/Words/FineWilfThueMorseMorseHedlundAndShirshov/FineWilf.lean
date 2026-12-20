/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.List.PeriodicityLemma

import CslibFrontier.Foundations.Data.List.Period
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fine–Wilf Unit-Exact Extremal Word

Strictly zero-`Real`, zero-`Complex`, and completely computable formalization of the unit-exact
binary sharpness construction `fineWilfExtremalWord` for N. J. Fine and H. S. Wilf's (1965)
periodicity theorem, stated directly against Mathlib's `List.HasPeriod` and `List.HasPeriod.gcd`
(`Mathlib.Data.List.PeriodicityLemma`).

## Main definitions

* `Cslib.Combinatorics.Words.fineWilfExtremalWord`: closed-form binary extremal Fine–Wilf word of
  length `p + q - Nat.gcd p q - 1` whenever `¬ (p ∣ q)` and `¬ (q ∣ p)`.

## Main results

* `Cslib.Combinatorics.Words.fineWilfExtremalWord_spec_and_iff`: `fineWilfExtremalWord p q`
  witnesses unit-exact sharpness for `List.HasPeriod.gcd` whenever `¬ (p ∣ q)` and `¬ (q ∣ p)`,
  and a binary counterexample of length `p + q - Nat.gcd p q - 1` exists iff
  `¬ (p ∣ q) ∧ ¬ (q ∣ p)`.

## Implementation notes

* `fineWilfExtremalWord` cuts the `p'`-step cycle modulo `M = p' + q'` (for `p' = p / d`,
  `q' = q / d`, `d = Nat.gcd p q`) at the two missing positions `M - 2` and `M - 1`, placing the
  resulting indicator on residue class `d - 1` modulo `d`. Bijectivity of coprime modular
  multiplication (`mul_mod_bijective_of_coprime`) simultaneously supplies the modular inverse `u`
  and establishes non-periodicity at `d`.

## References

* N. J. Fine, H. S. Wilf, *Uniqueness theorems for periodic functions*, *Proc. AMS* 16 (1965)
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.Words

open Cslib.ForMathlib.List (hasPeriod_iff_getElem)
open Cslib.ForMathlib.List.HasPeriod (of_dvd)

/-- Closed-form binary extremal Fine–Wilf word of exact length `p + q - Nat.gcd p q - 1` when
`¬ (p ∣ q)` and `¬ (q ∣ p)` (cutting the `p'`-step cycle modulo `p' + q'` at `M - 2` and `M - 1`
for `p' = p / d, q' = q / d`, and placing it on residue class `d - 1` modulo `d = Nat.gcd p q`). -/
@[expose] def fineWilfExtremalWord (p q : ℕ) : List Bool :=
  let d := Nat.gcd p q
  if d = 0 ∨ q % p = 0 ∨ p % q = 0 then []
  else
    let p' := p / d
    let q' := q / d
    let M := p' + q'
    let u := ((List.range M).find? fun x => decide (x * p' % M = 1)).getD 0
    let a := u * (M - 2) % M
    let b := u * (M - 1) % M
    let r₁ := min a b
    let r₂ := max a b
    (List.range (p + q - d - 1)).map fun i =>
      if i % d = d - 1 then
        let pos := u * (i / d) % M
        decide (r₁ < pos ∧ pos < r₂)
      else false

/-- Multiplication by any `c` coprime to `M > 0` is a bijection on `Fin M`. -/
private theorem mul_mod_bijective_of_coprime {M : ℕ} (hM : 0 < M) {c : ℕ} (hc : Nat.Coprime c M) :
    Function.Bijective (fun x : Fin M => (⟨c * x.val % M, Nat.mod_lt _ hM⟩ : Fin M)) := by
  refine Finite.injective_iff_bijective.mp fun x y hxy => ?_
  have hmod : c * x.val % M = c * y.val % M := congrArg Fin.val hxy
  have hdiff : ∀ a b : ℕ, a ≤ b → b < M → c * a % M = c * b % M → a = b := by
    intro a b hab hbM heq
    have hdvd_mul : M ∣ c * (b - a) := by
      rw [Nat.mul_sub]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left c hab)).mp heq
    have hdvd : M ∣ (b - a) := hc.symm.dvd_of_dvd_mul_left hdvd_mul
    rcases eq_or_lt_of_le (Nat.zero_le (b - a)) with h0 | hpos
    · omega
    · have := Nat.le_of_dvd hpos hdvd
      omega
  rcases le_total x.val y.val with hle | hle
  · exact Fin.ext (hdiff x.val y.val hle y.isLt hmod)
  · exact Fin.ext (hdiff y.val x.val hle x.isLt hmod.symm).symm

/-- Computable modular inverse found by linear search over `List.range M` satisfies `u * c % M = 1`
and is coprime to `M`. -/
private theorem find_modInv_spec {M c u : ℕ} (hM : 2 ≤ M) (hc : Nat.Coprime c M)
    (hu : u = ((List.range M).find? fun x => decide (x * c % M = 1)).getD 0) :
    u * c % M = 1 ∧ Nat.Coprime u M := by
  subst hu
  have hM_pos : 0 < M := by omega
  obtain ⟨uFin, huFin⟩ := (mul_mod_bijective_of_coprime hM_pos hc).right ⟨1, by omega⟩
  have hex_inv : ∃ x ∈ List.range M, decide (x * c % M = 1) = true :=
    ⟨uFin.val, List.mem_range.mpr uFin.isLt,
      decide_eq_true (Nat.mul_comm uFin.val c ▸ congrArg Fin.val huFin)⟩
  set opt := (List.range M).find? fun x => decide (x * c % M = 1)
  cases hopt : opt with
  | none =>
    obtain ⟨x, hxmem, hxp⟩ := hex_inv
    have hnone := List.find?_eq_none.mp hopt x hxmem
    exact absurd hxp (by simp [hnone])
  | some u₀ =>
    have hu_inv : u₀ * c % M = 1 :=
      of_decide_eq_true (List.find?_some (p := fun x => decide (x * c % M = 1)) hopt)
    have hcop_uM : Nat.Coprime u₀ M := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hdiv := Nat.div_add_mod (u₀ * c) M
      rw [hu_inv] at hdiv
      have hg_u : Nat.gcd u₀ M ∣ u₀ * c := dvd_mul_of_dvd_left (Nat.gcd_dvd_left u₀ M) c
      have hg_M : Nat.gcd u₀ M ∣ M * (u₀ * c / M) :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_right u₀ M) _
      have h1eq : 1 = u₀ * c - M * (u₀ * c / M) := by omega
      exact Nat.dvd_one.mp (h1eq ▸ Nat.dvd_sub hg_u hg_M)
    simpa [opt, hopt] using And.intro hu_inv hcop_uM

/-- Stepping by `+1 (mod M)` cannot cross either boundary `r₁` or `r₂` if both endpoints avoid
`{r₁, r₂}`. -/
private theorem decide_open_interval_mod_step {M r₁ r₂ x y : ℕ} (hx : x < M) (hr₂ : r₂ < M)
    (hx1 : x ≠ r₁) (hx2 : x ≠ r₂) (hy1 : y ≠ r₁) (hy2 : y ≠ r₂) (hxy : y = (x + 1) % M) :
    decide (r₁ < x ∧ x < r₂) = decide (r₁ < y ∧ y < r₂) := by
  apply decide_eq_decide.mpr
  by_cases hxM : x + 1 < M
  · rw [Nat.mod_eq_of_lt hxM] at hxy
    omega
  · have hxM' : x + 1 = M := by omega
    rw [hxM', Nat.mod_self] at hxy
    omega

/-- Specification of `fineWilfExtremalWord p q` in the non-divisibility regime `¬ (p ∣ q)` and
`¬ (q ∣ p)`. -/
private theorem fineWilfExtremalWord_spec {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hnpq : ¬ (p ∣ q)) (hnqp : ¬ (q ∣ p)) :
    (fineWilfExtremalWord p q).length = p + q - Nat.gcd p q - 1 ∧
      (fineWilfExtremalWord p q).HasPeriod p ∧
      (fineWilfExtremalWord p q).HasPeriod q ∧
      ¬ (fineWilfExtremalWord p q).HasPeriod (Nat.gcd p q) := by
  -- Phase 1: Reduce `p, q` by `d = Nat.gcd p q` to coprime `p', q' ≥ 2` and modulus `M = p' + q'`.
  set d := Nat.gcd p q
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left q hp
  have hqmod : q % p ≠ 0 := fun h => hnpq (Nat.dvd_of_mod_eq_zero h)
  have hpmod : p % q ≠ 0 := fun h => hnqp (Nat.dvd_of_mod_eq_zero h)
  have hcond : ¬ (d = 0 ∨ q % p = 0 ∨ p % q = 0) := by omega
  set p' := p / d
  set q' := q / d
  have hp_eq : d * p' = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hq_eq : d * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have hp'_ge2 : 2 ≤ p' := by
    by_contra hlt
    have hp'1 : p' = 1 := by
      have : 1 ≤ p' := Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)) hd_pos
      omega
    have hpd : p = d := by
      rw [← hp_eq, hp'1, mul_one]
    exact hnpq (hpd ▸ Nat.gcd_dvd_right p q)
  have hq'_ge2 : 2 ≤ q' := by
    by_contra hlt
    have hq'1 : q' = 1 := by
      have : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)) hd_pos
      omega
    have hqd : q = d := by
      rw [← hq_eq, hq'1, mul_one]
    exact hnqp (hqd ▸ Nat.gcd_dvd_left p q)
  set M := p' + q'
  have hcop_pq : Nat.Coprime p' q' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hp'_ne_q' : p' ≠ q' := fun h => by
    have hg : Nat.gcd p' q' = 1 := hcop_pq.gcd_eq_one
    rw [h, Nat.gcd_self] at hg
    omega
  have hM_ge5 : 5 ≤ M := by omega
  have hM_pos : 0 < M := by omega
  have hcop_pM : Nat.Coprime p' M := by
    have h1 : Nat.Coprime p' (q' + p') := Nat.coprime_add_self_right.mpr hcop_pq
    rwa [Nat.add_comm] at h1
  -- Phase 2: Extract the computable modular inverse `u` of `p' (mod M)` and verify bijectivity.
  set u := ((List.range M).find? fun x => decide (x * p' % M = 1)).getD 0
  obtain ⟨hu_inv, hcop_uM⟩ := find_modInv_spec (by omega) hcop_pM rfl
  let posFn : Fin M → Fin M := fun k => ⟨u * k.val % M, Nat.mod_lt _ hM_pos⟩
  have hpos_bij : Function.Bijective posFn := mul_mod_bijective_of_coprime hM_pos hcop_uM
  have hstep_p' : ∀ k : ℕ, u * (k + p') % M = (u * k % M + 1) % M := fun k => by
    rw [Nat.mul_add, Nat.add_mod, hu_inv]
  have hstep_q' : ∀ k : ℕ, (u * (k + q') % M + 1) % M = u * k % M := fun k => by
    calc (u * (k + q') % M + 1) % M
        = (u * (k + q') % M + u * p' % M) % M := by rw [hu_inv]
      _ = (u * (k + q') + u * p') % M := (Nat.add_mod _ _ M).symm
      _ = (u * k + M * u) % M := by
        congr 1
        dsimp only [M]
        ring
      _ = u * k % M := Nat.add_mul_mod_self_left _ _ _
  -- Phase 3: Show cut points `a, b` are non-adjacent in `ℤ / Mℤ`, leaving both arcs nonempty.
  set a := u * (M - 2) % M
  set b := u * (M - 1) % M
  set r₁ := min a b
  set r₂ := max a b
  have ha_lt : a < M := Nat.mod_lt _ hM_pos
  have hb_lt : b < M := Nat.mod_lt _ hM_pos
  have hab_ne : a ≠ b := fun heq => by
    have hfin : posFn ⟨M - 2, by omega⟩ = posFn ⟨M - 1, by omega⟩ := Fin.ext heq
    have h := congrArg Fin.val (hpos_bij.left hfin)
    dsimp only at h
    omega
  have hpos_step_ne : ∀ (x y : ℕ), x < M → y < M → x + p' = M + y →
      u * y % M = (u * x % M + 1) % M := fun x y _ _ hxy => by
    have h1 : (u * x % M + 1) % M = u * (x + p') % M := (hstep_p' x).symm
    rw [h1, hxy, Nat.mul_add, Nat.mul_comm u M, Nat.mul_add_mod]
  have hstep_ab : b ≠ (a + 1) % M := fun heq => by
    have h1 : u * (p' - 2) % M = (a + 1) % M := hpos_step_ne (M - 2) (p' - 2)
      (by omega) (by omega) (by omega)
    have hfin : posFn ⟨M - 1, by omega⟩ = posFn ⟨p' - 2, by omega⟩ :=
      Fin.ext (heq.trans h1.symm)
    have h := congrArg Fin.val (hpos_bij.left hfin)
    dsimp only at h
    omega
  have hstep_ba : a ≠ (b + 1) % M := fun heq => by
    have h1 : u * (p' - 1) % M = (b + 1) % M := hpos_step_ne (M - 1) (p' - 1)
      (by omega) (by omega) (by omega)
    have hfin : posFn ⟨M - 2, by omega⟩ = posFn ⟨p' - 1, by omega⟩ :=
      Fin.ext (heq.trans h1.symm)
    have h := congrArg Fin.val (hpos_bij.left hfin)
    dsimp only at h
    omega
  have hM1_succ : M - 1 + 1 = M := by omega
  have hr12_gap : r₁ + 2 ≤ r₂ ∧ (0 < r₁ ∨ r₂ + 1 < M) := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · have hr1 : r₁ = a := min_eq_left hlt.le
      have hr2 : r₂ = b := max_eq_right hlt.le
      rw [hr1, hr2]
      have h1 : a + 1 ≠ b := fun h => hstep_ab (by rw [h, Nat.mod_eq_of_lt hb_lt])
      have h2 : ¬ (a = 0 ∧ b = M - 1) := fun ⟨h0, hM1⟩ => hstep_ba (by
        rw [h0, hM1, hM1_succ, Nat.mod_self])
      omega
    · have hr1 : r₁ = b := min_eq_right hgt.le
      have hr2 : r₂ = a := max_eq_left hgt.le
      rw [hr1, hr2]
      have h1 : b + 1 ≠ a := fun h => hstep_ba (by rw [h, Nat.mod_eq_of_lt ha_lt])
      have h2 : ¬ (b = 0 ∧ a = M - 1) := fun ⟨h0, hM1⟩ => hstep_ab (by
        rw [h0, hM1, hM1_succ, Nat.mod_self])
      omega
  -- Phase 4: Unfold `fineWilfExtremalWord p q` and verify length and periods `p` and `q`.
  set w := fineWilfExtremalWord p q
  have hw_def : w = (List.range (p + q - d - 1)).map fun i =>
      if i % d = d - 1 then decide (r₁ < u * (i / d) % M ∧ u * (i / d) % M < r₂) else false := by
    unfold w fineWilfExtremalWord
    simp only [d, hcond, ↓reduceIte, p', q', M, u, a, b, r₁, r₂]
  have hw_len : w.length = p + q - d - 1 := by
    rw [hw_def, List.length_map, List.length_range]
  have hw_get : ∀ (i : ℕ) (hi : i < w.length),
      w[i] = if i % d = d - 1 then decide (r₁ < u * (i / d) % M ∧ u * (i / d) % M < r₂)
        else false := fun i hi => by
    have hi' : i < p + q - d - 1 := hw_len ▸ hi
    simp only [hw_def, List.getElem_map, List.getElem_range]
  have hbound_d : p + q - d = d * (M - 1) := by
    have h1 : d * M = p + q := by
      dsimp only [M]
      rw [Nat.mul_add, hp_eq, hq_eq]
    have h2 : d * (M - 1) + d = d * M := by
      rw [← Nat.mul_add_one, hM1_succ]
    omega
  have hdiv_lt : ∀ i : ℕ, i < p + q - d - 1 → i % d = d - 1 → i / d < M - 2 := by
    intro i hi hmod
    have hdecomp : d * (i / d) + (d - 1) = i := by
      have := Nat.div_add_mod i d
      omega
    have hlt_mul : d * (i / d + 1) < d * (M - 1) := by
      have h1 : d * (i / d + 1) = d * (i / d) + d := by ring
      have hM1 : 4 ≤ M - 1 := by omega
      have h2 : 4 ≤ d * (M - 1) := by nlinarith
      omega
    have : i / d + 1 < M - 1 := (Nat.mul_lt_mul_left hd_pos).mp hlt_mul
    omega
  have hnot_ab : ∀ k : ℕ, k < M - 2 → u * k % M ≠ r₁ ∧ u * k % M ≠ r₂ := by
    intro k hk
    have hna : u * k % M ≠ a := fun h => by
      have heq := congrArg Fin.val (hpos_bij.left (show posFn ⟨k, by omega⟩ =
        posFn ⟨M - 2, by omega⟩ from Fin.ext h))
      dsimp only at heq
      omega
    have hnb : u * k % M ≠ b := fun h => by
      have heq := congrArg Fin.val (hpos_bij.left (show posFn ⟨k, by omega⟩ =
        posFn ⟨M - 1, by omega⟩ from Fin.ext h))
      dsimp only at heq
      omega
    rcases le_total a b with hle | hle
    · dsimp only [r₁, r₂]
      rw [min_eq_left hle, max_eq_right hle]
      exact ⟨hna, hnb⟩
    · dsimp only [r₁, r₂]
      rw [min_eq_right hle, max_eq_left hle]
      exact ⟨hnb, hna⟩
  have hr₂_lt : r₂ < M := max_lt ha_lt hb_lt
  have hper_p : w.HasPeriod p := hasPeriod_iff_getElem.mpr fun i hi => by
    rw [hw_get i (by omega), hw_get (i + p) hi]
    have hmod_eq : (i + p) % d = i % d := by
      rw [← hp_eq, Nat.add_mul_mod_self_left]
    rw [hmod_eq]
    by_cases hm : i % d = d - 1
    · simp only [hm, ↓reduceIte]
      have hi_lt : i / d < M - 2 := hdiv_lt i (by omega) hm
      have hj_lt : (i + p) / d < M - 2 := hdiv_lt (i + p) (hw_len ▸ hi) (hmod_eq.trans hm)
      have hjd : (i + p) / d = i / d + p' := by
        rw [← hp_eq, Nat.add_mul_div_left _ _ hd_pos]
      rw [hjd]
      exact decide_open_interval_mod_step (Nat.mod_lt _ hM_pos) hr₂_lt
        (hnot_ab _ hi_lt).left (hnot_ab _ hi_lt).right
        (hnot_ab _ (hjd ▸ hj_lt)).left (hnot_ab _ (hjd ▸ hj_lt)).right
        (hstep_p' (i / d))
    · simp only [hm, ↓reduceIte]
  have hper_q : w.HasPeriod q := hasPeriod_iff_getElem.mpr fun i hi => by
    rw [hw_get i (by omega), hw_get (i + q) hi]
    have hmod_eq : (i + q) % d = i % d := by
      rw [← hq_eq, Nat.add_mul_mod_self_left]
    rw [hmod_eq]
    by_cases hm : i % d = d - 1
    · simp only [hm, ↓reduceIte]
      have hi_lt : i / d < M - 2 := hdiv_lt i (by omega) hm
      have hj_lt : (i + q) / d < M - 2 := hdiv_lt (i + q) (hw_len ▸ hi) (hmod_eq.trans hm)
      have hjd : (i + q) / d = i / d + q' := by
        rw [← hq_eq, Nat.add_mul_div_left _ _ hd_pos]
      rw [hjd]
      exact (decide_open_interval_mod_step (Nat.mod_lt _ hM_pos) hr₂_lt
        (hnot_ab _ (hjd ▸ hj_lt)).left (hnot_ab _ (hjd ▸ hj_lt)).right
        (hnot_ab _ hi_lt).left (hnot_ab _ hi_lt).right
        (hstep_q' (i / d)).symm).symm
    · simp only [hm, ↓reduceIte]
  -- Phase 5: Show `d` is not a period by finding `true` and `false` entries on residue `d - 1`.
  have hnot_d : ¬ w.HasPeriod d := by
    intro hwd
    have hd1_lt : d - 1 < w.length := by
      rw [hw_len, hbound_d]
      have : d * 2 ≤ d * (M - 1) := Nat.mul_le_mul_left d (show 2 ≤ M - 1 by omega)
      omega
    have hconst : ∀ k : ℕ, (hk : d * k + (d - 1) < w.length) →
        w[d - 1]'hd1_lt = w[d * k + (d - 1)]'hk := fun k hk => by
      have h1 := hasPeriod_iff_getElem.mp (of_dvd hwd (dvd_mul_right d k)) (d - 1) (by omega)
      simpa only [Nat.add_comm (d - 1) (d * k)] using h1
    obtain ⟨k₁, hk₁⟩ := hpos_bij.right ⟨r₁ + 1, by omega⟩
    let t_out : ℕ := if 0 < r₁ then 0 else M - 1
    have ht_lt : t_out < M := by
      dsimp only [t_out]
      split_ifs <;> omega
    obtain ⟨k₂, hk₂⟩ := hpos_bij.right ⟨t_out, ht_lt⟩
    have hk1_val : u * k₁.val % M = r₁ + 1 := congrArg Fin.val hk₁
    have hk2_val : u * k₂.val % M = t_out := congrArg Fin.val hk₂
    have hk1_lt : k₁.val < M - 2 := by
      have hne1 : k₁.val ≠ M - 2 := fun h => by
        rw [h] at hk1_val
        have := min_le_left a b
        have := le_max_left a b
        omega
      have hne2 : k₁.val ≠ M - 1 := fun h => by
        rw [h] at hk1_val
        have := min_le_right a b
        have := le_max_right a b
        omega
      omega
    have hk2_lt : k₂.val < M - 2 := by
      have ht_not : t_out ≠ r₁ ∧ t_out ≠ r₂ := by
        dsimp only [t_out]
        split_ifs <;> omega
      have hne1 : k₂.val ≠ M - 2 := fun h => by
        rw [h] at hk2_val
        rcases le_total a b with hle | hle
        · exact ht_not.left (hk2_val.symm.trans (min_eq_left hle).symm)
        · exact ht_not.right (hk2_val.symm.trans (max_eq_left hle).symm)
      have hne2 : k₂.val ≠ M - 1 := fun h => by
        rw [h] at hk2_val
        rcases le_total a b with hle | hle
        · exact ht_not.right (hk2_val.symm.trans (max_eq_right hle).symm)
        · exact ht_not.left (hk2_val.symm.trans (min_eq_right hle).symm)
      omega
    have hM2_succ : M - 2 + 1 = M - 1 := by omega
    have hidx_lt : ∀ k : ℕ, k < M - 2 → d * k + (d - 1) < w.length := fun k hk => by
      rw [hw_len, hbound_d]
      have h1 : d * (k + 1) ≤ d * (M - 2) := Nat.mul_le_mul_left d hk
      have h2 : d * (M - 2) + d = d * (M - 1) := by
        rw [← Nat.mul_add_one, hM2_succ]
      have h3 : d * (k + 1) = d * k + d := by ring
      omega
    have hget_block : ∀ (k : ℕ) (hk : k < M - 2),
        w[d * k + (d - 1)]'(hidx_lt k hk) =
          decide (r₁ < u * k % M ∧ u * k % M < r₂) := fun k hk => by
      rw [hw_get]
      have hmod : (d * k + (d - 1)) % d = d - 1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (d * k + (d - 1)) / d = k := by
        rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega), add_zero]
      rw [hmod, hdiv, ite_eq_left rfl]
    have h1 : w[d * k₁.val + (d - 1)]'(hidx_lt k₁.val hk1_lt) = true := by
      rw [hget_block k₁.val hk1_lt, hk1_val]
      exact decide_eq_true ⟨by omega, by omega⟩
    have h2 : w[d * k₂.val + (d - 1)]'(hidx_lt k₂.val hk2_lt) = false := by
      rw [hget_block k₂.val hk2_lt, hk2_val]
      refine decide_eq_false ?_
      dsimp only [t_out]
      split_ifs <;> omega
    have heq := (hconst k₁.val (hidx_lt k₁.val hk1_lt)).symm.trans
      (hconst k₂.val (hidx_lt k₂.val hk2_lt))
    rw [h1, h2] at heq
    exact Bool.noConfusion heq
  exact ⟨hw_len, hper_p, hper_q, hnot_d⟩

/-- **Unit-exact sharpness of Fine–Wilf (`fineWilfExtremalWord`):** for every `p, q ≥ 1` with
`¬ (p ∣ q)` and `¬ (q ∣ p)`, `fineWilfExtremalWord p q` has exact length
`p + q - Nat.gcd p q - 1`, has both periods `p` and `q`, and does NOT have period `Nat.gcd p q`;
hence a counterexample of length `p + q - Nat.gcd p q - 1` exists iff `¬ (p ∣ q) ∧ ¬ (q ∣ p)`. -/
theorem fineWilfExtremalWord_spec_and_iff {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (¬ (p ∣ q) → ¬ (q ∣ p) →
      (fineWilfExtremalWord p q).length = p + q - Nat.gcd p q - 1 ∧
        (fineWilfExtremalWord p q).HasPeriod p ∧
        (fineWilfExtremalWord p q).HasPeriod q ∧
        ¬ (fineWilfExtremalWord p q).HasPeriod (Nat.gcd p q)) ∧
      ((∃ w : List Bool, w.length = p + q - Nat.gcd p q - 1 ∧
          w.HasPeriod p ∧ w.HasPeriod q ∧ ¬ w.HasPeriod (Nat.gcd p q)) ↔
        ¬ (p ∣ q) ∧ ¬ (q ∣ p)) := by
  refine ⟨fun h1 h2 => fineWilfExtremalWord_spec hp hq h1 h2,
    ⟨?_, fun ⟨h1, h2⟩ => ⟨fineWilfExtremalWord p q, fineWilfExtremalWord_spec hp hq h1 h2⟩⟩⟩
  rintro ⟨w, _, hwp, hwq, hnd⟩
  refine ⟨fun hpq => hnd ?_, fun hqp => hnd ?_⟩
  · rwa [Nat.gcd_eq_left hpq]
  · rwa [Nat.gcd_eq_right hqp]

end Cslib.Combinatorics.Words
