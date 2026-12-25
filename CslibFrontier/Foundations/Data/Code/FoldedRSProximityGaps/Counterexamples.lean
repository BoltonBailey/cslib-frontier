/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Prime.Defs

import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount

/-!
# Converse Counterexamples for Folded Reed–Solomon Proximity Gaps

Explicit counterexamples showing the sharpness of the proximity-gap and correlated-agreement
barriers for Reed–Solomon and Folded Reed–Solomon codes:

* An all-characteristic Frobenius-norm Reed–Solomon curve `w_z(x) = x^{ℓq} (x + z)^ℓ` over
  `GF(q^2)` where every curve point `z` has many codewords agreeing strictly past the rate-form
  Johnson threshold `1 - √(k / n)` (`(q + 1)^2 < (ℓ + 1) * q^2`), strictly past the exact
  distance-form Johnson bound `1 - √(1 - δ)` (`(q + 1)^2 < ℓ * q^2`) for `2 ≤ ℓ`, and strictly
  past the `q^2`-ary Johnson bound `J_{q^2}(δ)` (`q^2 < (ℓ - 1) * (q^2 - 1)`) for `3 ≤ ℓ`
  (whereas `ℓ = 1` stays inside `1 - √(1 - δ)` and `ℓ = 2` stays inside `J_{q^2}(δ)`), yet
  simultaneous correlated agreement is bounded by `2 * ℓ`, together with direct bridges to
  canonical `Cslib.Code.reedSolomon`.
* A large-field degree-`ℓ` Folded Reed–Solomon curve with empty canonical correlated-agreement list
  and at least `ℓ * (n - t + 1)` false witnesses.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.rs_frobenius_norm_every_z_close`: over `GF(q^2)`, every point
  `z` on the Frobenius-norm RS curve has at least `(q - 1) / gcd(ℓ, q - 1)` degree-`< ℓ + 1`
  polynomials agreeing on at least `q + 1` points, strictly past the rate-form Johnson threshold
  `1 - √(k / n)` (`(q + 1)^2 < (ℓ + 1) * q^2`), the exact distance-form Johnson bound
  `1 - √(1 - δ)` for `2 ≤ ℓ`, and the `q^2`-ary Johnson bound `J_{q^2}(δ)` for `3 ≤ ℓ`.
* `Cslib.Code.FoldedRSProximityGaps.rs_frobenius_norm_low_corr_agr`: the Frobenius-norm RS curve
  coefficient words have simultaneous correlated agreement at most `2 * ℓ`.
* `Cslib.Code.FoldedRSProximityGaps.rs_frobenius_norm_every_z_close_reedSolomon`: canonical
  `Cslib.Code.reedSolomon` bridge for `rs_frobenius_norm_every_z_close`.
* `Cslib.Code.FoldedRSProximityGaps.rs_frobenius_norm_low_corr_agr_reedSolomon`: canonical
  `Cslib.Code.reedSolomon` bridge for `rs_frobenius_norm_low_corr_agr`.
* `Cslib.Code.FoldedRSProximityGaps.frs_curve_false_witness_lower_bound`: large-field explicit
  degree-`ℓ` FRS curve with empty canonical list and at least `ℓ * (n - t + 1)` false witnesses.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Polynomial Finset Cslib.Code

section Helpers

/-- In a field `F` of prime characteristic `p`, `(a - b) ^ (p ^ n) = a ^ (p ^ n) - b ^ (p ^ n)`. -/
private lemma sub_pow_char_pow {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (n : ℕ) (a b : F) : (a - b) ^ (p ^ n) = a ^ (p ^ n) - b ^ (p ^ n) :=
  eq_sub_of_add_eq (sub_add_cancel a b ▸ add_pow_char_pow (a - b) b p n).symm

/-- A finset `S` whose elements all satisfy `x ^ d = a` has cardinality at most `d` for `1 ≤ d`. -/
private lemma card_subset_pow_eq_le {F : Type*} [Field F]
    (S : Finset F) {d : ℕ} (hd : 1 ≤ d) (a : F) (hS : ∀ x ∈ S, x ^ d = a) :
    S.card ≤ d := by
  have hdeg : (X ^ d - C a : F[X]).natDegree = d :=
    (natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, natDegree_X_pow]; omega)).trans
      (natDegree_X_pow d)
  exact (Polynomial.card_le_natDegree_of_forall_eval_eq_zero
    (fun h0 => by rw [h0, natDegree_zero] at hdeg; omega) fun x hx => by simp [hS x hx]).trans
    hdeg.le

/-- Cardinality of the subfield `{c : F | c ≠ 0 ∧ c ^ q = c}` and exact norm fiber sizes `q + 1`. -/
private lemma frob_norm_fiber_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p a : ℕ} [Fact p.Prime] (ha : 1 ≤ a) (hcard : Fintype.card F = (p ^ a) ^ 2) :
    let q := p ^ a
    let Fsub : Finset F := Finset.univ.filter (fun c : F => c ≠ 0 ∧ c ^ q = c)
    Fsub.card = q - 1 ∧
      ∀ c ∈ Fsub, (Finset.univ.filter (fun y : F => y ≠ 0 ∧ y ^ (q + 1) = c)).card = q + 1 := by
  intro q Fsub
  have hq2 : 2 ≤ q := (Fact.out : p.Prime).two_le.trans <|
    (pow_one p).symm.trans_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos ha)
  have hFsub_le : Fsub.card ≤ q - 1 := by
    have hg_deg : (X ^ q - X : F[X]).natDegree = q :=
      (natDegree_sub_eq_left_of_natDegree_lt (by
        rw [natDegree_X, natDegree_X_pow]
        omega)).trans (natDegree_X_pow q)
    have hle := Polynomial.card_le_natDegree_of_forall_eval_eq_zero
      (fun (h0 : (X ^ q - X : F[X]) = 0) => by
        rw [h0, natDegree_zero] at hg_deg
        omega) (s := insert 0 Fsub)
      fun x hx => (mem_insert.1 hx).elim (fun h => by simp [h, zero_pow (by omega : q ≠ 0)])
        fun h => by simp [(mem_filter.1 h).2.2]
    rw [card_insert_of_notMem (by simp [Fsub]), hg_deg] at hle
    omega
  have hfiber_le c (_ : c ∈ Fsub) :
      (univ.filter fun y : F => y ≠ 0 ∧ y ^ (q + 1) = c).card ≤ q + 1 :=
    card_subset_pow_eq_le _ (by omega) c fun _ hy => (mem_filter.1 hy).2.2
  have hsum_fibers : ∑ c ∈ Fsub, (univ.filter fun y : F => y ≠ 0 ∧ y ^ (q + 1) = c).card =
      (q - 1) * (q + 1) := by
    have hnz : (univ.filter fun y : F => y ≠ 0).card = (q - 1) * (q + 1) := by
      have hcard' : Fintype.card F = q ^ 2 := hcard
      rw [show univ.filter (fun y : F => y ≠ 0) = univ.erase 0 from ext fun _ => by simp,
        card_erase_of_mem (mem_univ 0), card_univ, hcard']
      have : (q - 1) * (q + 1) + 1 = q ^ 2 := by
        zify [show 1 ≤ q by omega]
        ring
      omega
    rw [← hnz, card_eq_sum_card_fiberwise (f := (· ^ (q + 1))) (t := Fsub) fun y hy =>
      mem_filter.2 ⟨mem_univ _, pow_ne_zero _ (mem_filter.1 hy).2, by
        dsimp only
        rw [← pow_mul, show (q + 1) * q = q ^ 2 + q by ring, pow_add,
          show y ^ (q ^ 2) = y from hcard ▸ FiniteField.pow_card y, pow_succ']⟩]
    exact sum_congr rfl fun _ _ => congrArg card (ext fun _ => by simp)
  have hFsub_eq : Fsub.card = q - 1 := le_antisymm hFsub_le <| Nat.le_of_mul_le_mul_right
    (hsum_fibers ▸ (sum_le_sum hfiber_le).trans_eq (by simp)) (by omega)
  exact ⟨hFsub_eq, (sum_eq_sum_iff_of_le hfiber_le).1 (by simp [hsum_fibers, hFsub_eq])⟩

/-- Rate-form, exact distance-form (`2 ≤ ℓ`), and `q^2`-ary (`3 ≤ ℓ`) Johnson threshold
inequalities for agreement `q + 1` in `RS(GF(q^2), ℓ + 1)` (`n = q^2`, `d = q^2 - ℓ`). -/
private lemma frob_johnson_thresholds {q ℓ : ℕ} (hℓ2 : ℓ < q)
    (hJ : (ℓ = 1 ∧ 3 ≤ q) ∨ (2 ≤ ℓ ∧ 2 ≤ q)) :
    (q + 1) ^ 2 < (ℓ + 1) * q ^ 2 ∧
      (2 ≤ ℓ → (q + 1) ^ 2 < ℓ * q ^ 2) ∧
      (3 ≤ ℓ → q ^ 2 < (ℓ - 1) * (q ^ 2 - 1)) := by
  refine ⟨?_, fun hℓ => by nlinarith, fun hℓ => ?_⟩
  · rcases hJ with ⟨rfl, hq3⟩ | ⟨_, hq2⟩ <;> nlinarith
  · zify [show 1 ≤ ℓ by omega, show 1 ≤ q ^ 2 by nlinarith]
    nlinarith

end Helpers

/-- All-characteristic Frobenius-norm RS curve over `GF(q^2)` (`n = q^2`, `k = ℓ + 1`,
`d = q^2 - ℓ`, `δ = d / n`): every point `z` has at least `(q - 1) / gcd(ℓ, q - 1)`
degree-`< ℓ + 1` polynomials agreeing on at least `q + 1` points. The threshold
`(q + 1)^2 < (ℓ + 1) * q^2` is the rate-form Johnson threshold `1 - √(k / n)`: `ℓ = 1` stays
strictly inside the exact distance-form Johnson bound `1 - √(1 - δ)` of `Johnson.lean`
(`ℓ * q^2 < (q + 1)^2`), while `2 ≤ ℓ` exceeds it (`(q + 1)^2 < ℓ * q^2`); likewise `ℓ = 2`
stays strictly inside the `q^2`-ary Johnson bound `J_{q^2}(δ)`
(`(q^2 - 1) * q^2 * ℓ < (q^2 - 1) * (q + 1)^2 + (q^2 - (q + 1))^2`), while `3 ≤ ℓ` exceeds it
(`q^2 < (ℓ - 1) * (q^2 - 1)`). -/
theorem rs_frobenius_norm_every_z_close {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p a ℓ : ℕ} [Fact p.Prime] [CharP F p] (ha : 1 ≤ a)
    (hcard : Fintype.card F = (p ^ a) ^ 2) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ < p ^ a)
    (hJ : (ℓ = 1 ∧ 3 ≤ p ^ a) ∨ (2 ≤ ℓ ∧ 2 ≤ p ^ a)) (z : F) :
    let q := p ^ a
    (q + 1) ^ 2 < (ℓ + 1) * q ^ 2 ∧
      (2 ≤ ℓ → (q + 1) ^ 2 < ℓ * q ^ 2) ∧
      (3 ≤ ℓ → q ^ 2 < (ℓ - 1) * (q ^ 2 - 1)) ∧
      ∃ C : Finset F[X], (q - 1) / Nat.gcd ℓ (q - 1) ≤ C.card ∧
        ∀ f ∈ C, f ∈ Polynomial.degreeLT F (ℓ + 1) ∧
          q + 1 ≤ (Finset.univ.filter (fun x : F => f.eval x = frobNormWord q ℓ z x)).card := by
  intro q
  obtain ⟨hRate, hExact, hQary⟩ := frob_johnson_thresholds hℓ2 hJ
  refine ⟨hRate, hExact, hQary, ?_⟩
  obtain ⟨hFsub_card, hfiber_card⟩ := frob_norm_fiber_card (F := F) ha hcard
  let Fsub : Finset F := univ.filter fun c : F => c ≠ 0 ∧ c ^ q = c
  let fzc (c : F) : F[X] := (C c - C (z ^ q) * (X + C z)) ^ ℓ
  refine ⟨Fsub.image fzc, ?_, fun f hf => ?_⟩
  · have hC_ge : (Fsub.image (· ^ ℓ)).card ≤ (Fsub.image fzc).card :=
      (show Fsub.image (· ^ ℓ) = (Fsub.image fzc).image (·.eval (-z)) from
        (image_image (f := fzc) (g := (·.eval (-z))) (s := Fsub)).symm ▸
          image_congr fun c _ => by simp [fzc]) ▸ card_image_le
    let g := Nat.gcd ℓ (q - 1)
    have hpow_Fsub {c : F} (hc : c ∈ Fsub) : c ^ (q - 1) = 1 :=
      mul_right_cancel₀ (mem_filter.1 hc).2.1 <| by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), (mem_filter.1 hc).2.2, one_mul]
    have hcard_mul : q - 1 ≤ (Fsub.image (· ^ ℓ)).card * g := by
      rw [← show Fsub.card = q - 1 from hFsub_card,
        card_eq_sum_card_fiberwise (f := (· ^ ℓ)) fun _ h => mem_image_of_mem _ h]
      refine (sum_le_sum (g := fun _ => g) fun y hy => ?_).trans_eq (by simp)
      obtain ⟨c0, hc0, rfl⟩ := mem_image.1 hy
      have hc0_ne : c0 ≠ 0 := (mem_filter.1 hc0).2.1
      refine card_subset_pow_eq_le _ (Nat.gcd_pos_of_pos_left _ (by omega)) (c0 ^ g) fun c hc => ?_
      have hrg : (c * c0⁻¹) ^ g = 1 := orderOf_dvd_iff_pow_eq_one.1 <| Nat.dvd_gcd
        (orderOf_dvd_of_pow_eq_one (by
          simp [mul_pow, inv_pow, (mem_filter.1 hc).2, mul_inv_cancel₀ (pow_ne_zero _ hc0_ne)]))
        (orderOf_dvd_of_pow_eq_one (by
          simp [mul_pow, inv_pow, hpow_Fsub (mem_filter.1 hc).1, hpow_Fsub hc0]))
      simpa [mul_pow, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero g hc0_ne)] using
        congrArg (· * c0 ^ g) hrg
    exact (Nat.div_le_of_le_mul (by rwa [mul_comm])).trans hC_ge
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hf
    refine ⟨mem_degreeLT.2 <| (eq_or_ne (fzc c) 0).elim (fun h0 => h0 ▸ degree_zero (R := F) ▸
        WithBot.bot_lt_coe _) fun hf0 => (natDegree_lt_iff_degree_lt hf0).1 <|
        Nat.lt_succ_of_le <| natDegree_pow_le.trans <| (Nat.mul_le_mul_left ℓ <|
          (natDegree_sub_le _ _).trans <| max_le ((natDegree_C c).le.trans (Nat.zero_le 1)) <|
            (natDegree_C_mul_le _ _).trans (natDegree_X_add_C z).le).trans_eq (mul_one ℓ), ?_⟩
    rw [← hfiber_card c hc, ← card_image_of_injective _ (f := fun y => y - z) fun _ _ h =>
      sub_left_inj.1 h]
    refine card_le_card fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simp only [fzc, frobNormWord, eval_pow, eval_sub, eval_mul, eval_add, eval_C, eval_X,
        sub_add_cancel]
      rw [show (y - z) ^ (ℓ * q) * y ^ ℓ = ((y - z) ^ q * y) ^ ℓ by
        rw [mul_pow, ← pow_mul, mul_comm q ℓ]]
      congr 1
      rw [sub_pow_char_pow a y z, sub_mul, ← pow_succ, (mem_filter.1 hy).2.2]

/-- Frobenius-norm RS curve has simultaneous correlated agreement at most `2 * ℓ`. -/
theorem rs_frobenius_norm_low_corr_agr {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p a ℓ : ℕ} (ha : 1 ≤ a) (hcard : Fintype.card F = (p ^ a) ^ 2) (hℓ1 : 1 ≤ ℓ)
    (g : Fin (ℓ + 1) → F[X]) (hg : ∀ i, g i ∈ Polynomial.degreeLT F (ℓ + 1)) :
    (Finset.univ.filter (fun x : F =>
      ∀ i : Fin (ℓ + 1), (g i).eval x = frobNormCoeff (p ^ a) ℓ i x)).card ≤ 2 * ℓ := by
  have _ := ha
  let q := p ^ a
  let g0 := g ⟨0, Nat.succ_pos ℓ⟩
  let gℓ := g ⟨ℓ, Nat.lt_succ_self ℓ⟩
  have hg0_deg : g0.natDegree ≤ ℓ := natDegree_le_pred_of_degree_lt (mem_degreeLT.1 (hg _))
  have hgℓ_deg : gℓ.natDegree ≤ ℓ := natDegree_le_pred_of_degree_lt (mem_degreeLT.1 (hg _))
  by_cases hpoly0 : X ^ ℓ * gℓ - g0 ≠ 0
  · exact (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hpoly0 fun x hx => by
      have h0 := (mem_filter.1 hx).2 ⟨0, Nat.succ_pos ℓ⟩
      have hℓ := (mem_filter.1 hx).2 ⟨ℓ, Nat.lt_succ_self ℓ⟩
      simp only [frobNormCoeff, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_zero, Nat.add_sub_cancel] at h0 hℓ
      simp only [eval_sub, eval_mul, eval_pow, eval_X, g0, gℓ, h0, hℓ, ← pow_add, add_comm,
        sub_self]).trans <|
      (natDegree_sub_le _ _).trans <| max_le (natDegree_mul_le.trans (by
        rw [natDegree_X_pow]
        omega)) (by omega)
  · have heq_poly : X ^ ℓ * gℓ = g0 := sub_eq_zero.1 (not_ne_iff.1 hpoly0)
    have hgℓ_deg0 : gℓ.natDegree = 0 := (eq_or_ne gℓ 0).elim (by simp [·]) fun h0 => by
      have hmul := natDegree_mul (pow_ne_zero ℓ X_ne_zero) h0
      rw [heq_poly, natDegree_X_pow] at hmul
      omega
    exact (card_subset_pow_eq_le _ hℓ1 ((gℓ.coeff 0) ^ q) fun x hx => by
      have hℓ := (mem_filter.1 hx).2 ⟨ℓ, Nat.lt_succ_self ℓ⟩
      simp only [frobNormCoeff, Nat.choose_self, Nat.cast_one, one_mul, Nat.add_sub_cancel] at hℓ
      have hxq : x ^ (ℓ * q) = gℓ.coeff 0 := hℓ.symm.trans <| by
        change gℓ.eval x = _
        rw [eq_C_of_natDegree_eq_zero hgℓ_deg0, eval_C, coeff_C_zero]
      rw [← hxq, ← pow_mul, show ℓ * q * q = q ^ 2 * ℓ by ring, pow_mul,
        show x ^ (q ^ 2) = x from hcard ▸ FiniteField.pow_card x]).trans (by omega)

/-- Canonical `Cslib.Code.reedSolomon` bridge for `rs_frobenius_norm_every_z_close`: for every
`z : F`, there exist at least `(q - 1) / gcd(ℓ, q - 1)` distinct codewords in
`reedSolomon (id : F → F) (ℓ + 1)` agreeing with `frobNormWord q ℓ z` on at least `q + 1` points
of `F`, strictly past the rate-form Johnson threshold `1 - √(k / n)` (`(q + 1)^2 < (ℓ + 1) * q^2`),
the exact distance-form Johnson bound `1 - √(1 - δ)` for `2 ≤ ℓ` (`(q + 1)^2 < ℓ * q^2`), and the
`q^2`-ary Johnson bound `J_{q^2}(δ)` for `3 ≤ ℓ` (`q^2 < (ℓ - 1) * (q^2 - 1)`), while `ℓ = 1`
stays inside `1 - √(1 - δ)` and `ℓ = 2` stays inside `J_{q^2}(δ)`. -/
theorem rs_frobenius_norm_every_z_close_reedSolomon {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p a ℓ : ℕ} [Fact p.Prime] [CharP F p] (ha : 1 ≤ a)
    (hcard : Fintype.card F = (p ^ a) ^ 2) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ < p ^ a)
    (hJ : (ℓ = 1 ∧ 3 ≤ p ^ a) ∨ (2 ≤ ℓ ∧ 2 ≤ p ^ a)) (z : F) :
    let q := p ^ a
    (q + 1) ^ 2 < (ℓ + 1) * q ^ 2 ∧
      (2 ≤ ℓ → (q + 1) ^ 2 < ℓ * q ^ 2) ∧
      (3 ≤ ℓ → q ^ 2 < (ℓ - 1) * (q ^ 2 - 1)) ∧
      ∃ C : Finset (F → F), (q - 1) / Nat.gcd ℓ (q - 1) ≤ C.card ∧
        ∀ c ∈ C, c ∈ reedSolomon (id : F → F) (ℓ + 1) ∧
          q + 1 ≤ (Finset.univ.filter (fun x : F => c x = frobNormWord q ℓ z x)).card := by
  intro q
  obtain ⟨hRate, hExact, hQary, C, hC_card, hC_prop⟩ :=
    rs_frobenius_norm_every_z_close (F := F) ha hcard hℓ1 hℓ2 hJ z
  refine ⟨hRate, hExact, hQary, C.image (fun f x => f.eval x), ?_, fun c hc => ?_⟩
  · rw [card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq => by_contra fun hne => by
      have hdeg : (f₁ - f₂).natDegree ≤ ℓ := natDegree_le_pred_of_degree_lt <|
        mem_degreeLT.1 ((degreeLT F (ℓ + 1)).sub_mem (hC_prop f₁ hf₁).1 (hC_prop f₂ hf₂).1)
      have hle := Polynomial.card_le_natDegree_of_forall_eval_eq_zero (s := (univ : Finset F))
        (sub_ne_zero.2 hne) fun x _ => by simp [eval_sub, congrFun heq x]
      rw [card_univ, hcard] at hle
      have hq2 : 2 ≤ p ^ a := (Fact.out : p.Prime).two_le.trans <|
        (pow_one p).symm.trans_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos ha)
      nlinarith]
    exact hC_card
  · obtain ⟨f, hf, rfl⟩ := mem_image.1 hc
    exact ⟨eval_mem_reedSolomon id (mem_degreeLT.1 (hC_prop f hf).1), (hC_prop f hf).2⟩

/-- Canonical `Cslib.Code.reedSolomon` bridge for `rs_frobenius_norm_low_corr_agr`: for any tuple
of codewords `v : Fin (ℓ + 1) → (F → F)` in `reedSolomon (id : F → F) (ℓ + 1)`, the simultaneous
agreement set with `frobNormCoeff (p ^ a) ℓ` has cardinality at most `2 * ℓ`. -/
theorem rs_frobenius_norm_low_corr_agr_reedSolomon {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p a ℓ : ℕ} (ha : 1 ≤ a)
    (hcard : Fintype.card F = (p ^ a) ^ 2) (hℓ1 : 1 ≤ ℓ)
    (v : Fin (ℓ + 1) → (F → F))
    (hv : ∀ i, v i ∈ reedSolomon (id : F → F) (ℓ + 1)) :
    (Finset.univ.filter (fun x : F =>
      ∀ i : Fin (ℓ + 1), v i x = frobNormCoeff (p ^ a) ℓ i x)).card ≤ 2 * ℓ := by
  choose g hg_deg hg_eq using fun i => mem_reedSolomon.1 (hv i)
  simpa only [← hg_eq, id_eq] using
    rs_frobenius_norm_low_corr_agr (F := F) ha hcard hℓ1 g fun i => mem_degreeLT.2 (hg_deg i)

open Classical in
/-- Large-field explicit degree-`ℓ` FRS curve false-witness lower bound. -/
theorem frs_curve_false_witness_lower_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : FRSParams F) {ℓ t : ℕ} (hℓ : 1 ≤ ℓ) (ht1 : 1 ≤ t) (htn : t ≤ P.D.card)
    (huniq : P.D.card + (P.k - 1) / P.s + 1 < 2 * t)
    (hF : ℓ * (P.D.card - t + 1) ≤ Fintype.card F) :
    ∃ u : Fin (ℓ + 1) → P.D → Fin P.s → F,
      canonicalList P u t = ∅ ∧
      ℓ * (P.D.card - t + 1) ≤
        (Finset.univ.filter (fun z : F =>
          (frsList P (fun α j => ∑ b : Fin (ℓ + 1), z ^ (b : ℕ) * u b α j) t).Nonempty)).card := by
  have _ := hℓ
  obtain ⟨S0, -, hS0_card⟩ := exists_subset_card_eq (s := (univ : Finset P.D)) (n := t - 1)
    (by simp; omega)
  let Scomp : Finset P.D := univ \ S0
  have hScomp_card : Scomp.card = P.D.card - t + 1 := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_coe, hS0_card]
    omega
  obtain ⟨ζ, hζ_inj⟩ := Function.Embedding.nonempty_of_card_le (α := Scomp × Fin ℓ) (β := F)
    (by simpa [hScomp_card, mul_comm] using hF)
  let qPoly (α : Scomp) : F[X] := ∏ i : Fin ℓ, (X - C (ζ (α, i)))
  have hqPoly_deg (α : Scomp) : (qPoly α).natDegree = ℓ := by
    simp [qPoly, natDegree_prod_of_monic _ (fun i => X - C (ζ (α, i))) fun _ _ => monic_X_sub_C _]
  let u : Fin (ℓ + 1) → P.D → Fin P.s → F := fun b α j =>
    if h : α ∈ Scomp then if (j : ℕ) = 0 then (qPoly ⟨α, h⟩).coeff (b : ℕ) else 0 else 0
  refine ⟨u, Set.eq_empty_iff_forall_notMem.2 fun g ⟨hg_deg, hg_card⟩ => ?_, ?_⟩
  · let S := corrAgreeSet P u g
    have hS_ge : t ≤ S.card := hg_card
    let gℓ := g ⟨ℓ, Nat.lt_succ_self ℓ⟩
    by_cases hgℓ0 : gℓ = 0
    · have hsub : S ⊆ S0 := fun α hα => by_contra fun hnot => by
        have hαc : α ∈ Scomp := mem_sdiff.2 ⟨mem_univ α, hnot⟩
        have hj0 : (0 : F) = (qPoly ⟨α, hαc⟩).coeff ℓ := by
          simpa only [frsEval, show g ⟨ℓ, Nat.lt_succ_self ℓ⟩ = 0 from hgℓ0, eval_zero, u, hαc,
            ↓reduceDIte, ↓reduceIte] using
            congrFun ((mem_filter.1 hα).2 ⟨ℓ, Nat.lt_succ_self ℓ⟩) ⟨0, P.hs⟩
        rw [← hqPoly_deg ⟨α, hαc⟩, coeff_natDegree,
          (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).leadingCoeff] at hj0
        exact zero_ne_one hj0
      have := (card_le_card hsub).trans hS0_card.le
      omega
    · have hroots := Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hgℓ0
        (s := (S ∩ S0) ×ˢ (univ : Finset (Fin P.s))) (Set.injOn_of_injective P.horb) fun p hp => by
          obtain ⟨⟨hαS, hαS0⟩, _⟩ := And.imp mem_inter.1 id (mem_product.1 hp)
          simpa only [frsEval, u, show p.1 ∉ Scomp by simp [Scomp, hαS0], ↓reduceDIte] using
            congrFun ((mem_filter.1 hαS).2 ⟨ℓ, Nat.lt_succ_self ℓ⟩) p.2
      rw [card_product, card_univ, Fintype.card_fin] at hroots
      have := (Nat.le_div_iff_mul_le P.hs).2 <|
        hroots.trans (natDegree_le_pred_of_degree_lt (mem_degreeLT.1 (hg_deg _)))
      have := (card_le_card fun α hα => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hα).2⟩ :
        (S \ S0).card ≤ Scomp.card).trans hScomp_card.le
      have := card_inter_add_card_sdiff S S0
      omega
  · rw [show ℓ * (P.D.card - t + 1) = (univ.image (fun p : Scomp × Fin ℓ => ζ p)).card by
      rw [card_image_of_injective _ hζ_inj]
      simp [hScomp_card, mul_comm]]
    refine card_le_card fun z hz => by
      obtain ⟨⟨α, i⟩, _, rfl⟩ := mem_image.1 hz
      refine mem_filter.2 ⟨mem_univ _, 0, Submodule.zero_mem _,
        (show (insert α.val S0).card = t by
          rw [card_insert_of_notMem (mem_sdiff.1 α.property).2, hS0_card]
          omega) ▸ card_le_card fun β hβ => mem_filter.2 ⟨mem_univ _, funext fun j => ?_⟩⟩
      simp only [frsEval, eval_zero]
      rcases mem_insert.1 hβ with rfl | hβS0
      · by_cases hj0 : (j : ℕ) = 0
        · rw [show ∑ b : Fin (ℓ + 1), ζ (α, i) ^ (b : ℕ) * u b α.val j =
              (qPoly α).eval (ζ (α, i)) from by
              rw [eval_eq_sum_range' (n := ℓ + 1) (by rw [hqPoly_deg α]; omega),
                ← Fin.sum_univ_eq_sum_range]
              exact sum_congr rfl fun b _ => by simp [u, α.property, hj0, mul_comm],
            eq_comm, eval_prod]
          exact prod_eq_zero (mem_univ i) (by simp)
        · simp [u, α.property, hj0]
      · simp [u, show β ∉ Scomp by simp [Scomp, hβS0]]

/-! ### Johnson threshold boundary witnesses -/

/-- Boundary witnesses separating rate-form (`1 - √(k / n)`), exact distance-form
(`1 - √(1 - δ)`), and `q^2`-ary (`J_{q^2}(δ)`) Johnson thresholds for `RS(GF(q^2), ℓ + 1)` at
agreement `q + 1`: `(q = 3, ℓ = 1)` passes rate-form (`16 < 18`) but stays strictly inside exact
distance-form Johnson (`9 < 16`); `(q = 3, ℓ = 2)` passes exact distance-form (`16 < 18`) but stays
strictly inside `q^2`-ary Johnson (`144 < 153`); `(q = 4, ℓ = 3)` strictly exceeds all three
(`25 < 64`, `25 < 48`, `16 < 30`, equivalently `496 < 720`). -/
private example :
    ((3 + 1) ^ 2 < (1 + 1) * 3 ^ 2 ∧ ¬ ((3 + 1) ^ 2 < 1 * 3 ^ 2) ∧
        ¬ (3 ^ 2 < (1 - 1) * (3 ^ 2 - 1))) ∧
      ((3 + 1) ^ 2 < 2 * 3 ^ 2 ∧ ¬ (3 ^ 2 < (2 - 1) * (3 ^ 2 - 1)) ∧
        (3 ^ 2 - 1) * 3 ^ 2 * 2 < (3 ^ 2 - 1) * (3 + 1) ^ 2 + (3 ^ 2 - (3 + 1)) ^ 2) ∧
      ((4 + 1) ^ 2 < (3 + 1) * 4 ^ 2 ∧ (4 + 1) ^ 2 < 3 * 4 ^ 2 ∧
        4 ^ 2 < (3 - 1) * (4 ^ 2 - 1) ∧
        (4 ^ 2 - 1) * (4 + 1) ^ 2 + (4 ^ 2 - (4 + 1)) ^ 2 < (4 ^ 2 - 1) * 4 ^ 2 * 3) := by
  decide

/-- Positive instantiation of `rs_frobenius_norm_every_z_close_reedSolomon` at
`(p = 2, a = 2, q = 4, ℓ = 3)` confirming both the exact distance-form (`(4 + 1)^2 < 3 * 4^2`)
and `q^2`-ary (`4^2 < (3 - 1) * (4^2 - 1)`) Johnson threshold conjuncts hold simultaneously. -/
private example {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hcard : Fintype.card F = (2 ^ 2) ^ 2) (z : F) :
    (4 + 1) ^ 2 < 3 * 4 ^ 2 ∧ 4 ^ 2 < (3 - 1) * (4 ^ 2 - 1) ∧
      ∃ C : Finset (F → F), 1 ≤ C.card ∧
        ∀ c ∈ C, c ∈ reedSolomon (id : F → F) 4 ∧
          5 ≤ (Finset.univ.filter (fun x : F => c x = frobNormWord 4 3 z x)).card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨_, hExact, hQary, C, hCard, hProp⟩ :=
    rs_frobenius_norm_every_z_close_reedSolomon (F := F) (p := 2) (a := 2) (ℓ := 3)
      (by decide) hcard (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩) z
  exact ⟨hExact (by decide), hQary (by decide), C, hCard, hProp⟩

end Cslib.Code.FoldedRSProximityGaps
