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

import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Converse Counterexamples for Folded Reed–Solomon Proximity Gaps

Explicit counterexamples showing the sharpness of the proximity-gap and correlated-agreement
barriers for Reed–Solomon and Folded Reed–Solomon codes:

* An all-characteristic Frobenius-norm Reed–Solomon curve `w_z(x) = x^{ℓq} (x + z)^ℓ` over
  `GF(q^2)` where every curve point `z` has many codewords agreeing beyond the Johnson bound,
  yet simultaneous correlated agreement is bounded by `2 * ℓ`, together with direct bridges to
  canonical `Cslib.Code.reedSolomon`.
* A large-field degree-`ℓ` Folded Reed–Solomon curve with empty canonical correlated-agreement list
  and at least `ℓ * (n - t + 1)` false witnesses.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.rs_frobenius_norm_every_z_close`: over `GF(q^2)`, every point
  `z` on the Frobenius-norm RS curve has at least `(q - 1) / gcd(ℓ, q - 1)` degree-`< ℓ + 1`
  polynomials agreeing on at least `q + 1` points, strictly beyond the Johnson bound.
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
    (n : ℕ) (a b : F) : (a - b) ^ (p ^ n) = a ^ (p ^ n) - b ^ (p ^ n) := by
  have h := add_pow_char_pow (a - b) b p n
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- A finset `S` whose elements all satisfy `x ^ d = a` has cardinality at most `d` for `1 ≤ d`. -/
private lemma card_subset_pow_eq_le {F : Type*} [Field F]
    (S : Finset F) {d : ℕ} (hd : 1 ≤ d) (a : F) (hS : ∀ x ∈ S, x ^ d = a) :
    S.card ≤ d := by
  let poly : F[X] := Polynomial.X ^ d - Polynomial.C a
  have hdeg : poly.natDegree = d := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow d
    · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C]; omega
  have hne : poly ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  exact (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hne fun x hx => by
    simp [poly, hS x hx]).trans (le_of_eq hdeg)

/-- Cardinality of the subfield `{c : F | c ≠ 0 ∧ c ^ q = c}` and exact norm fiber sizes `q + 1`. -/
private lemma frob_norm_fiber_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p a : ℕ} [Fact p.Prime] (ha : 1 ≤ a)
    (hcard : Fintype.card F = (p ^ a) ^ 2) :
    let q := p ^ a
    let Fsub : Finset F := Finset.univ.filter (fun c : F => c ≠ 0 ∧ c ^ q = c)
    Fsub.card = q - 1 ∧
      ∀ c ∈ Fsub, (Finset.univ.filter (fun y : F => y ≠ 0 ∧ y ^ (q + 1) = c)).card = q + 1 := by
  intro q Fsub
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ q := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
  have hpow_q2 : ∀ x : F, x ^ (q ^ 2) = x := by
    intro x
    rw [← hcard]
    exact FiniteField.pow_card x
  -- `|Fsub| ≤ q - 1` because `X^q - X` has `≤ q` roots including `0`
  have hFsub_le : Fsub.card ≤ q - 1 := by
    let g : F[X] := Polynomial.X ^ q - Polynomial.X
    have hg_deg : g.natDegree = q := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow q
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
    have hg_ne : g ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hg_deg; omega
    have h0_not : (0 : F) ∉ Fsub := by simp [Fsub]
    have hcard_le : (insert (0 : F) Fsub).card ≤ g.natDegree := by
      refine Polynomial.card_le_natDegree_of_forall_eval_eq_zero hg_ne fun x hx => ?_
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [g, zero_pow (by omega : q ≠ 0)]
      · simp [g, (Finset.mem_filter.mp hx).2.2]
    rw [Finset.card_insert_of_notMem h0_not, hg_deg] at hcard_le
    omega
  -- Every `y ≠ 0` has `y^(q+1) ∈ Fsub`
  have hnorm_mem : ∀ y : F, y ≠ 0 → y ^ (q + 1) ∈ Fsub := by
    intro y hy
    simp only [Fsub, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨pow_ne_zero _ hy, ?_⟩
    calc (y ^ (q + 1)) ^ q = y ^ ((q + 1) * q) := (pow_mul y (q + 1) q).symm
      _ = y ^ (q ^ 2 + q) := by congr 1; ring
      _ = y ^ (q ^ 2) * y ^ q := pow_add y (q ^ 2) q
      _ = y * y ^ q := by rw [hpow_q2 y]
      _ = y ^ (q + 1) := by rw [pow_succ']
  -- Each fiber has size `≤ q + 1`
  have hfiber_le : ∀ c ∈ Fsub,
      (Finset.univ.filter (fun y : F => y ≠ 0 ∧ y ^ (q + 1) = c)).card ≤ q + 1 := fun c _ =>
    card_subset_pow_eq_le _ (by omega) c (fun _ hy => (Finset.mem_filter.mp hy).right.right)
  -- Sum of fiber sizes equals `q^2 - 1 = (q - 1) * (q + 1)`
  have hsum_fibers : ∑ c ∈ Fsub, (Finset.univ.filter (fun y : F => y ≠ 0 ∧ y ^ (q + 1) = c)).card =
      (q - 1) * (q + 1) := by
    have hnonzero_card : (Finset.univ.filter (fun y : F => y ≠ 0)).card = (q - 1) * (q + 1) := by
      have h1 : Finset.univ.filter (fun y : F => y ≠ 0) = Finset.univ.erase (0 : F) := by
        ext y; simp
      have hcard' : Fintype.card F = q ^ 2 := hcard
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard']
      have : (q - 1) * (q + 1) + 1 = q ^ 2 := by
        zify [show 1 ≤ q by omega]; ring
      omega
    rw [← hnonzero_card]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun y : F => y ^ (q + 1))
      (s := Finset.univ.filter (fun y : F => y ≠ 0))
      (t := Fsub)
      (fun y hy => hnorm_mem y (Finset.mem_filter.mp hy).right)
    rw [hfib]
    apply Finset.sum_congr rfl
    intro c _
    congr 1; ext y; simp
  have hsum_ub : ∑ c ∈ Fsub, (Finset.univ.filter (fun y : F => y ≠ 0 ∧ y ^ (q + 1) = c)).card ≤
      Fsub.card * (q + 1) := by
    calc ∑ c ∈ Fsub, (Finset.univ.filter (fun y : F => y ≠ 0 ∧ y ^ (q + 1) = c)).card
        ≤ ∑ _c ∈ Fsub, (q + 1) := Finset.sum_le_sum hfiber_le
      _ = Fsub.card * (q + 1) := by simp
  have hFsub_eq : Fsub.card = q - 1 := by
    have hge : q - 1 ≤ Fsub.card := Nat.le_of_mul_le_mul_right (hsum_fibers ▸ hsum_ub) (by omega)
    exact le_antisymm hFsub_le hge
  refine ⟨hFsub_eq, fun c hc => ?_⟩
  by_contra hne
  have hlt : (Finset.univ.filter (fun y : F => y ≠ 0 ∧ y ^ (q + 1) = c)).card < q + 1 :=
    lt_of_le_of_ne (hfiber_le c hc) hne
  have hstrict : ∑ c' ∈ Fsub, (Finset.univ.filter (fun y : F => y ≠ 0 ∧ y ^ (q + 1) = c')).card <
      ∑ _c' ∈ Fsub, (q + 1) :=
    Finset.sum_lt_sum hfiber_le ⟨c, hc, hlt⟩
  rw [Finset.sum_const, smul_eq_mul, hFsub_eq, hsum_fibers] at hstrict
  exact lt_irrefl _ hstrict

end Helpers

/-- All-characteristic Frobenius-norm RS curve: every point `z` has at least
`(q - 1) / gcd(ℓ, q - 1)` degree-`< ℓ + 1` polynomials agreeing on at least `q + 1` points,
strictly past the Johnson bound. -/
theorem rs_frobenius_norm_every_z_close {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p a ℓ : ℕ} [Fact p.Prime] [CharP F p] (ha : 1 ≤ a)
    (hcard : Fintype.card F = (p ^ a) ^ 2) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ < p ^ a)
    (hJ : (ℓ = 1 ∧ 3 ≤ p ^ a) ∨ (2 ≤ ℓ ∧ 2 ≤ p ^ a)) (z : F) :
    let q := p ^ a
    (q + 1) ^ 2 < (ℓ + 1) * q ^ 2 ∧
      ∃ C : Finset F[X], (q - 1) / Nat.gcd ℓ (q - 1) ≤ C.card ∧
        ∀ f ∈ C, f ∈ Polynomial.degreeLT F (ℓ + 1) ∧
          q + 1 ≤ (Finset.univ.filter (fun x : F => f.eval x = frobNormWord q ℓ z x)).card := by
  intro q
  refine ⟨?_, ?_⟩
  · rcases hJ with ⟨rfl, hq3⟩ | ⟨hℓ2', hq2⟩
    · have : 3 ≤ q := hq3; nlinarith
    · have : 2 ≤ q := hq2; nlinarith
  · obtain ⟨hFsub_card, hfiber_card⟩ := frob_norm_fiber_card (F := F) ha hcard
    let Fsub : Finset F := Finset.univ.filter (fun c : F => c ≠ 0 ∧ c ^ q = c)
    let fzc : F → F[X] := fun c =>
      (Polynomial.C c - Polynomial.C (z ^ q) * (Polynomial.X + Polynomial.C z)) ^ ℓ
    let Cset : Finset F[X] := Fsub.image fzc
    refine ⟨Cset, ?_, ?_⟩
    · -- Count `Cset.card ≥ (q - 1) / gcd ℓ (q - 1)` via `c ↦ c ^ ℓ`
      have hC_ge_pow : (Fsub.image (fun c : F => c ^ ℓ)).card ≤ Cset.card := by
        have hcomp : Fsub.image (fun c : F => c ^ ℓ) =
            Cset.image (fun f : F[X] => f.eval (-z)) := by
          rw [Finset.image_image]
          apply Finset.image_congr
          intro c _
          simp [fzc]
        rw [hcomp]
        exact Finset.card_image_le
      -- Every fiber of `c ↦ c ^ ℓ` on `Fsub` has size `≤ Nat.gcd ℓ (q - 1)`
      let g := Nat.gcd ℓ (q - 1)
      have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left (q - 1) (by omega)
      have hpow_card_Fsub : ∀ c ∈ Fsub, c ^ (q - 1) = 1 := by
        intro c hc
        have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).right.left
        have hcq : c ^ q = c := (Finset.mem_filter.mp hc).right.right
        have hq1 : 1 ≤ q := by omega
        have hmul : c ^ (q - 1) * c = 1 * c := by
          rw [← pow_succ, Nat.sub_add_cancel hq1, hcq, one_mul]
        exact mul_right_cancel₀ hc0 hmul
      have hfib_le_g : ∀ y ∈ Fsub.image (fun c : F => c ^ ℓ),
          (Fsub.filter (fun c : F => c ^ ℓ = y)).card ≤ g := by
        intro y hy
        obtain ⟨c0, hc0, rfl⟩ := Finset.mem_image.mp hy
        have hc0_ne : c0 ≠ 0 := (Finset.mem_filter.mp hc0).right.left
        refine card_subset_pow_eq_le _ hg_pos (c0 ^ g) (fun c hc => ?_)
        rw [Finset.mem_filter] at hc
        let r : F := c * c0⁻¹
        have hr_ℓ : r ^ ℓ = 1 := by
          simp only [r, mul_pow, inv_pow, hc.right, mul_inv_cancel₀ (pow_ne_zero _ hc0_ne)]
        have hr_q1 : r ^ (q - 1) = 1 := by
          simp only [r, mul_pow, inv_pow, hpow_card_Fsub c hc.left, hpow_card_Fsub c0 hc0,
            inv_one, mul_one]
        have hr_g : r ^ g = 1 := by
          have hd1 : orderOf r ∣ ℓ := orderOf_dvd_of_pow_eq_one hr_ℓ
          have hd2 : orderOf r ∣ (q - 1) := orderOf_dvd_of_pow_eq_one hr_q1
          exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd hd1 hd2)
        have h1 : c ^ g * (c0 ^ g)⁻¹ = 1 := by simpa [r, mul_pow, inv_pow] using hr_g
        have h2 := congr_arg (fun t => t * c0 ^ g) h1
        simp only [mul_assoc, inv_mul_cancel₀ (pow_ne_zero g hc0_ne), mul_one, one_mul] at h2
        exact h2
      have hcard_mul : q - 1 ≤ (Fsub.image (fun c : F => c ^ ℓ)).card * g := by
        calc q - 1 = Fsub.card := hFsub_card.symm
          _ = ∑ y ∈ Fsub.image (fun c : F => c ^ ℓ), (Fsub.filter (fun c => c ^ ℓ = y)).card :=
              Finset.card_eq_sum_card_fiberwise (fun c hc => Finset.mem_image_of_mem _ hc)
          _ ≤ ∑ _y ∈ Fsub.image (fun c : F => c ^ ℓ), g := Finset.sum_le_sum hfib_le_g
          _ = (Fsub.image (fun c : F => c ^ ℓ)).card * g := by simp
      exact (Nat.div_le_of_le_mul (by rwa [mul_comm])).trans hC_ge_pow
    · intro f hf
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hf
      refine ⟨?_, ?_⟩
      · rw [Polynomial.mem_degreeLT]
        have hlin_deg :
            (Polynomial.C c - Polynomial.C (z ^ q) * (Polynomial.X + Polynomial.C z)).natDegree ≤
              1 := by
          apply (Polynomial.natDegree_sub_le _ _).trans
          apply max_le (by rw [Polynomial.natDegree_C]; omega)
          exact Polynomial.natDegree_mul_le.trans (by
            have h1 : (Polynomial.C (z ^ q)).natDegree = 0 := Polynomial.natDegree_C _
            have h2 : (Polynomial.X + Polynomial.C z).natDegree ≤ 1 :=
              (Polynomial.natDegree_add_le _ _).trans (by simp)
            omega)
        by_cases hf0 : fzc c = 0
        · rw [hf0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hf0]
          have hpow_le : (fzc c).natDegree ≤ ℓ := by
            calc (fzc c).natDegree
                ≤ ℓ * (Polynomial.C c -
                    Polynomial.C (z ^ q) * (Polynomial.X + Polynomial.C z)).natDegree :=
                  Polynomial.natDegree_pow_le
              _ ≤ ℓ * 1 := Nat.mul_le_mul_left ℓ hlin_deg
              _ = ℓ := mul_one ℓ
          exact_mod_cast Nat.lt_succ_of_le hpow_le
      · -- Agreement on `{y - z | y ∈ N⁻¹(c)}` of cardinality `q + 1`
        let Fib := Finset.univ.filter (fun y : F => y ≠ 0 ∧ y ^ (q + 1) = c)
        have hFib_card : Fib.card = q + 1 := hfiber_card c hc
        rw [← hFib_card]
        have himg_sub : Fib.image (fun y : F => y - z) ⊆
            Finset.univ.filter (fun x : F => (fzc c).eval x = frobNormWord q ℓ z x) := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          have hy_norm : y ^ (q + 1) = c := (Finset.mem_filter.mp hy).right.right
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [fzc, frobNormWord, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
            sub_add_cancel]
          have hmul : (y - z) ^ (ℓ * q) * y ^ ℓ = ((y - z) ^ q * y) ^ ℓ := by
            rw [mul_pow, ← pow_mul, mul_comm q ℓ]
          rw [hmul]
          congr 1
          rw [sub_pow_char_pow a y z, sub_mul, ← pow_succ, hy_norm]
        calc Fib.card = (Fib.image (fun y : F => y - z)).card :=
              (Finset.card_image_of_injective Fib (fun _ _ h => sub_left_inj.mp h)).symm
          _ ≤ (Finset.univ.filter (fun x : F => (fzc c).eval x = frobNormWord q ℓ z x)).card :=
              Finset.card_le_card himg_sub

/-- Frobenius-norm RS curve has simultaneous correlated agreement at most `2 * ℓ`. -/
theorem rs_frobenius_norm_low_corr_agr {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p a ℓ : ℕ} (ha : 1 ≤ a)
    (hcard : Fintype.card F = (p ^ a) ^ 2) (hℓ1 : 1 ≤ ℓ)
    (g : Fin (ℓ + 1) → F[X]) (hg : ∀ i, g i ∈ Polynomial.degreeLT F (ℓ + 1)) :
    (Finset.univ.filter (fun x : F =>
      ∀ i : Fin (ℓ + 1), (g i).eval x = frobNormCoeff (p ^ a) ℓ i x)).card ≤ 2 * ℓ := by
  have _ := ha
  let q := p ^ a
  let S := Finset.univ.filter (fun x : F =>
    ∀ i : Fin (ℓ + 1), (g i).eval x = frobNormCoeff q ℓ i x)
  let g0 := g ⟨0, Nat.succ_pos ℓ⟩
  let gℓ := g ⟨ℓ, Nat.lt_succ_self ℓ⟩
  have hdeg_le : ∀ i, (g i).natDegree ≤ ℓ := by
    intro i
    by_cases h0 : g i = 0
    · simp [h0]
    · have hm := hg i
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree h0] at hm
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hm)
  have hg0_deg : g0.natDegree ≤ ℓ := hdeg_le ⟨0, Nat.succ_pos ℓ⟩
  have hgℓ_deg : gℓ.natDegree ≤ ℓ := hdeg_le ⟨ℓ, Nat.lt_succ_self ℓ⟩
  have hrel : ∀ x ∈ S, (Polynomial.X ^ ℓ * gℓ - g0).eval x = 0 := by
    intro x hx
    have hall := (Finset.mem_filter.mp hx).right
    have h0 := hall ⟨0, Nat.succ_pos ℓ⟩
    have hℓ := hall ⟨ℓ, Nat.lt_succ_self ℓ⟩
    simp only [frobNormCoeff, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.sub_zero, Nat.add_sub_cancel] at h0 hℓ
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      g0, gℓ, h0, hℓ]
    rw [← pow_add, add_comm, sub_self]
  by_cases hpoly0 : Polynomial.X ^ ℓ * gℓ - g0 ≠ 0
  · have hdeg : (Polynomial.X ^ ℓ * gℓ - g0).natDegree ≤ 2 * ℓ := by
      apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le _ (by omega)
      calc (Polynomial.X ^ ℓ * gℓ).natDegree
          ≤ (Polynomial.X ^ ℓ).natDegree + gℓ.natDegree := Polynomial.natDegree_mul_le
        _ ≤ ℓ + ℓ := by rw [Polynomial.natDegree_X_pow]; omega
        _ = 2 * ℓ := by ring
    exact (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hpoly0 hrel).trans hdeg
  · push Not at hpoly0
    have heq_poly : Polynomial.X ^ ℓ * gℓ = g0 := sub_eq_zero.mp hpoly0
    have hgℓ_deg0 : gℓ.natDegree = 0 := by
      by_cases h0 : gℓ = 0
      · simp [h0]
      · have hmul_deg : (Polynomial.X ^ ℓ * gℓ).natDegree = ℓ + gℓ.natDegree := by
          rw [Polynomial.natDegree_mul (pow_ne_zero ℓ Polynomial.X_ne_zero) h0,
            Polynomial.natDegree_X_pow]
        rw [heq_poly] at hmul_deg
        omega
    let c : F := gℓ.coeff 0
    have hgℓ_eq : gℓ = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hgℓ_deg0
    have hpow_q2 : ∀ x : F, x ^ (q ^ 2) = x := fun x => by
      rw [← hcard]; exact FiniteField.pow_card x
    have hS_pow : ∀ x ∈ S, x ^ ℓ = c ^ q := by
      intro x hx
      have hℓ := (Finset.mem_filter.mp hx).right ⟨ℓ, Nat.lt_succ_self ℓ⟩
      simp only [frobNormCoeff, Nat.choose_self, Nat.cast_one, one_mul, Nat.add_sub_cancel] at hℓ
      have hxq : x ^ (ℓ * q) = c :=
        hℓ.symm.trans (by change gℓ.eval x = c; rw [hgℓ_eq, Polynomial.eval_C])
      calc x ^ ℓ = (x ^ (q ^ 2)) ^ ℓ := by rw [hpow_q2 x]
        _ = x ^ (q ^ 2 * ℓ) := (pow_mul x (q ^ 2) ℓ).symm
        _ = x ^ (ℓ * q * q) := by congr 1; ring
        _ = (x ^ (ℓ * q)) ^ q := pow_mul x (ℓ * q) q
        _ = c ^ q := by rw [hxq]
    exact (card_subset_pow_eq_le S hℓ1 (c ^ q) hS_pow).trans (by omega)

/-- Canonical `Cslib.Code.reedSolomon` bridge for `rs_frobenius_norm_every_z_close`: for every
`z : F`, there exist at least `(q - 1) / gcd(ℓ, q - 1)` distinct codewords in
`reedSolomon (id : F → F) (ℓ + 1)` agreeing with `frobNormWord q ℓ z` on at least `q + 1` points
of `F`. -/
theorem rs_frobenius_norm_every_z_close_reedSolomon {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p a ℓ : ℕ} [Fact p.Prime] [CharP F p] (ha : 1 ≤ a)
    (hcard : Fintype.card F = (p ^ a) ^ 2) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ < p ^ a)
    (hJ : (ℓ = 1 ∧ 3 ≤ p ^ a) ∨ (2 ≤ ℓ ∧ 2 ≤ p ^ a)) (z : F) :
    let q := p ^ a
    (q + 1) ^ 2 < (ℓ + 1) * q ^ 2 ∧
      ∃ C : Finset (F → F), (q - 1) / Nat.gcd ℓ (q - 1) ≤ C.card ∧
        ∀ c ∈ C, c ∈ reedSolomon (id : F → F) (ℓ + 1) ∧
          q + 1 ≤ (Finset.univ.filter (fun x : F => c x = frobNormWord q ℓ z x)).card := by
  intro q
  obtain ⟨hJ_lt, C, hC_card, hC_prop⟩ :=
    rs_frobenius_norm_every_z_close (F := F) ha hcard hℓ1 hℓ2 hJ z
  refine ⟨hJ_lt, C.image (fun f x => f.eval x), ?_, ?_⟩
  · have hinj : Set.InjOn (fun f : F[X] => fun x : F => f.eval x) C := by
      intro f₁ hf₁ f₂ hf₂ heq
      by_contra hne
      have hsub_ne : f₁ - f₂ ≠ 0 := sub_ne_zero.mpr hne
      have hsub_deg : f₁ - f₂ ∈ Polynomial.degreeLT F (ℓ + 1) :=
        (Polynomial.degreeLT F (ℓ + 1)).sub_mem (hC_prop f₁ hf₁).left (hC_prop f₂ hf₂).left
      have hnatDeg : (f₁ - f₂).natDegree < ℓ + 1 := by
        rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hsub_ne] at hsub_deg
        exact_mod_cast hsub_deg
      have hle : (Finset.univ : Finset F).card ≤ (f₁ - f₂).natDegree :=
        Polynomial.card_le_natDegree_of_forall_eval_eq_zero hsub_ne fun x _ => by
          simp [Polynomial.eval_sub, congr_fun heq x]
      rw [Finset.card_univ, hcard] at hle
      have hq2 : 2 ≤ p ^ a := by
        calc 2 ≤ p := (Fact.out : p.Prime).two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ a := Nat.pow_le_pow_right (Fact.out : p.Prime).pos ha
      nlinarith
    rw [Finset.card_image_of_injOn hinj]
    exact hC_card
  · intro c hc
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hf_deg, hf_agr⟩ := hC_prop f hf
    exact ⟨eval_mem_reedSolomon id (Polynomial.mem_degreeLT.mp hf_deg), hf_agr⟩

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
  have hmem : ∀ i, ∃ g : F[X], g.degree < (ℓ + 1 : ℕ) ∧ (fun x => g.eval x) = v i := fun i =>
    mem_reedSolomon.mp (hv i)
  choose g hg_deg hg_eq using hmem
  have hdeg : ∀ i, g i ∈ Polynomial.degreeLT F (ℓ + 1) := fun i =>
    Polynomial.mem_degreeLT.mpr (hg_deg i)
  have hfilter : Finset.univ.filter (fun x : F =>
      ∀ i : Fin (ℓ + 1), v i x = frobNormCoeff (p ^ a) ℓ i x) =
      Finset.univ.filter (fun x : F =>
      ∀ i : Fin (ℓ + 1), (g i).eval x = frobNormCoeff (p ^ a) ℓ i x) := by
    congr 1; ext x; simp only [← hg_eq]
  rw [hfilter]
  exact rs_frobenius_norm_low_corr_agr (F := F) ha hcard hℓ1 g hdeg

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
  have hS0_le : t - 1 ≤ (Finset.univ : Finset P.D).card := by
    simp only [Finset.card_univ, Fintype.card_coe]; omega
  obtain ⟨S0, _, hS0_card⟩ := Finset.exists_subset_card_eq hS0_le
  let Scomp : Finset P.D := Finset.univ \ S0
  have hScomp_card : Scomp.card = P.D.card - t + 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe, hS0_card]
    omega
  have hcard_prod : Fintype.card (Scomp × Fin ℓ) ≤ Fintype.card F := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hScomp_card, mul_comm]
    exact hF
  obtain ⟨ζ, hζ_inj⟩ := Function.Embedding.nonempty_of_card_le hcard_prod
  let qPoly : Scomp → F[X] := fun α =>
    ∏ i : Fin ℓ, (Polynomial.X - Polynomial.C (ζ (α, i)))
  have hqPoly_monic : ∀ α : Scomp, (qPoly α).Monic := fun α =>
    Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have hqPoly_deg : ∀ α : Scomp, (qPoly α).natDegree = ℓ := by
    intro α
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp_rw [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  let u : Fin (ℓ + 1) → P.D → Fin P.s → F := fun b α j =>
    if h : α ∈ Scomp then
      if (j : ℕ) = 0 then (qPoly ⟨α, h⟩).coeff (b : ℕ) else 0
    else 0
  refine ⟨u, ?_, ?_⟩
  · -- Show `canonicalList P u t = ∅`
    rw [Set.eq_empty_iff_forall_notMem]
    intro g hg
    obtain ⟨hg_deg, hg_card⟩ := hg
    let S := corrAgreeSet P u g
    have hS_ge : t ≤ S.card := hg_card
    let gℓ := g ⟨ℓ, Nat.lt_succ_self ℓ⟩
    have hgℓ_deg : gℓ ∈ Polynomial.degreeLT F P.k := hg_deg ⟨ℓ, Nat.lt_succ_self ℓ⟩
    by_cases hgℓ0 : gℓ = 0
    · have hS_sub : S ⊆ S0 := by
        intro α hα
        by_contra hnot
        have hα_comp : α ∈ Scomp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ α, hnot⟩
        have hagr := (Finset.mem_filter.mp hα).right ⟨ℓ, Nat.lt_succ_self ℓ⟩
        have hj0 := congr_fun hagr ⟨0, P.hs⟩
        simp only [frsEval, u] at hj0
        change gℓ.eval (P.γ ^ 0 * (α : F)) = _ at hj0
        simp only [hgℓ0, Polynomial.eval_zero, hα_comp, ↓reduceDIte, ↓reduceIte] at hj0
        have hlc : (qPoly ⟨α, hα_comp⟩).coeff ℓ = 1 := by
          rw [← hqPoly_deg ⟨α, hα_comp⟩, Polynomial.coeff_natDegree, (hqPoly_monic _).leadingCoeff]
        rw [hlc] at hj0
        exact zero_ne_one hj0
      have hle := (Finset.card_le_card hS_sub).trans (le_of_eq hS0_card)
      omega
    · -- `gℓ ≠ 0`: every `α ∈ S ∩ S0` gives `P.s` distinct roots of `gℓ`
      have hroots : P.s * (S ∩ S0).card ≤ P.k - 1 := by
        have hdeg_lt : gℓ.natDegree ≤ P.k - 1 := by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hgℓ0] at hgℓ_deg
          have : gℓ.natDegree < P.k := by exact_mod_cast hgℓ_deg
          omega
        have hle : ((S ∩ S0) ×ˢ (Finset.univ : Finset (Fin P.s))).card ≤ gℓ.natDegree := by
          refine Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hgℓ0
            (Set.injOn_of_injective P.horb) fun p hp => ?_
          have hαS : p.fst ∈ S := (Finset.mem_inter.mp (Finset.mem_product.mp hp).left).left
          have hαS0 : p.fst ∈ S0 := (Finset.mem_inter.mp (Finset.mem_product.mp hp).left).right
          have hnot_comp : p.fst ∉ Scomp := by simp [Scomp, hαS0]
          have hj := congr_fun ((Finset.mem_filter.mp hαS).right ⟨ℓ, Nat.lt_succ_self ℓ⟩) p.snd
          simpa only [frsEval, u, hnot_comp, ↓reduceDIte] using hj
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at hle
        exact hle.trans hdeg_lt
      have hPs_pos : 0 < P.s := P.hs
      have hinter_le : (S ∩ S0).card ≤ (P.k - 1) / P.s :=
        (Nat.le_div_iff_mul_le hPs_pos).mpr (by rwa [mul_comm])
      have hsdiff_le : (S \ S0).card ≤ P.D.card - t + 1 := by
        have hsub : S \ S0 ⊆ Scomp := fun α hα =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hα).right⟩
        exact (Finset.card_le_card hsub).trans (le_of_eq hScomp_card)
      have hScard : S.card = (S ∩ S0).card + (S \ S0).card :=
        (Finset.card_inter_add_card_sdiff S S0).symm
      omega
  · -- Show `≥ ℓ * (n - t + 1)` false witnesses `z = ζ (α, i)` with `0 ∈ frsList P (w z) t`
    let Zset : Finset F := Finset.univ.image (fun p : Scomp × Fin ℓ => ζ p)
    have hZset_card : Zset.card = ℓ * (P.D.card - t + 1) := by
      rw [Finset.card_image_of_injective _ hζ_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_coe, Fintype.card_fin, hScomp_card, mul_comm]
    rw [← hZset_card]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨⟨α, i⟩, _, rfl⟩ := Finset.mem_image.mp hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    have hα_notS0 : α.val ∉ S0 := (Finset.mem_sdiff.mp α.property).right
    have hsub : insert α.val S0 ⊆
        frsAgreeSet P (fun β j => ∑ b : Fin (ℓ + 1), ζ (α, i) ^ (b : ℕ) * u b β j) 0 := by
      intro β hβ
      simp only [frsAgreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      ext j
      simp only [frsEval, Polynomial.eval_zero]
      rw [Finset.mem_insert] at hβ
      rcases hβ with rfl | hβS0
      · by_cases hj0 : (j : ℕ) = 0
        · have hu_eq : ∀ b : Fin (ℓ + 1), u b α.val j = (qPoly α).coeff (b : ℕ) := by
            intro b; simp [u, α.property, hj0]
          simp_rw [hu_eq]
          have heval : ∑ b : Fin (ℓ + 1), ζ (α, i) ^ (b : ℕ) * (qPoly α).coeff (b : ℕ) =
              (qPoly α).eval (ζ (α, i)) := by
            rw [Polynomial.eval_eq_sum_range' (n := ℓ + 1) (by rw [hqPoly_deg α]; omega),
              ← Fin.sum_univ_eq_sum_range]
            apply Finset.sum_congr rfl; intro b _; ring
          rw [heval]
          symm
          simp only [qPoly, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
        · have hu_eq : ∀ b : Fin (ℓ + 1), u b α.val j = 0 := fun b => by
            simp [u, α.property, hj0]
          simp [hu_eq]
      · have hnot_comp : β ∉ Scomp := by simp [Scomp, hβS0]
        have hu_eq : ∀ b : Fin (ℓ + 1), u b β j = 0 := fun b => by simp [u, hnot_comp]
        simp [hu_eq]
    have hcard_ins : (insert α.val S0).card = t := by
      rw [Finset.card_insert_of_notMem hα_notS0, hS0_card]; omega
    rw [← hcard_ins]
    exact Finset.card_le_card hsub

end Cslib.Code.FoldedRSProximityGaps
