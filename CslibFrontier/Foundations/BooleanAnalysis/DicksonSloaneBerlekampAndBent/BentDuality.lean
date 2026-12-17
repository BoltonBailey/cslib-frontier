/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import Mathlib.Algebra.Group.Even

import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonNormalForm
import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonClassification
import CslibFrontier.Foundations.Data.Nat.DigitSum
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bent Duality, Binary McEliece Divisibility, Rothaus's Bound, and Hou's Law

This module develops the structural algebraic theory of bent functions on `2 * k` bits:

* bent functions exist on `n` bits iff `Even n` (`exists_isBent_iff_even`);
* the dual bent function `bentDual f` is bent, involutive, and determines `boolHammingWeight f`
  (`isBent_bentDual_and_involutive`);
* binary McEliece / Ax–Katz divisibility of `boolHammingWeight f` by `2 ^ (⌈n / d⌉ - 1)` for
  `boolAlgDeg f ≤ d`;
* Rothaus's sharp degree bound `2 ≤ boolAlgDeg f ≤ k` (`boolAlgDeg_le_of_isBent`), Hou's
  dual-degree inequality `(d - 1) * boolAlgDeg (bentDual f) ≤ (d - 2) * k + d`
  (`mul_boolAlgDeg_bentDual_le`), and preservation of the extreme degrees `2` and `k`
  (`boolAlgDeg_bentDual_extremes_iff`).

## Main definitions

* `Cslib.BooleanAnalysis.DicksonBent.bentDual`

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.exists_isBent_iff_even`
* `Cslib.BooleanAnalysis.DicksonBent.isBent_bentDual_and_involutive`
* `Cslib.BooleanAnalysis.DicksonBent.boolAlgDeg_le_of_isBent`
* `Cslib.BooleanAnalysis.DicksonBent.mul_boolAlgDeg_bentDual_le`
* `Cslib.BooleanAnalysis.DicksonBent.boolAlgDeg_bentDual_extremes_iff`

## Implementation notes

* Binary McEliece divisibility (`two_pow_dvd_boolHammingWeight`) is proved purely in `ℤ` via
  Legendre's `2`-adic valuation formula (`Nat.sub_one_mul_factorization_factorial`) and the
  multinomial expansion of `F(x) ^ (2 ^ M)`, avoiding `p`-adic fields and `Real`.
* Both Rothaus's degree ceiling and Hou's dual-degree inequality flow from the single integer
  subset-Walsh identity `bent_subset_walsh_identity` paired with
  `boolAnfCoeff_bentDual_eq_zero_of_dvd`.
-/

assert_not_exists Real

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset

public section

/-! ### Existence parity and involutive bent duality -/

/-- A bent function on `n` bits exists if and only if `n` is even. -/
theorem exists_isBent_iff_even (n : ℕ) :
    (∃ f : (Fin n → ZMod 2) → ZMod 2, IsBent f) ↔ Even n := by
  constructor
  · rintro ⟨f, hf⟩
    have h0 := hf 0
    have hnat : (boolWalshSum f 0).natAbs ^ 2 = 2 ^ n := by
      have h1 : ((boolWalshSum f 0).natAbs : ℤ) ^ 2 = (2 : ℤ) ^ n := by
        simpa [sq_abs] using h0
      exact_mod_cast h1
    exact even_of_sq_eq_two_pow hnat
  · rintro ⟨k, rfl⟩
    have h2k : k + k = 2 * k := by omega
    rw [h2k]
    refine ⟨dicksonNormalForm (2 * k) k false 0, ?_⟩
    have hdeg := boolAlgDeg_dicksonNormalForm_le (2 * k) k false 0
    have hrank := finrank_polarRadical_dicksonNormalForm (n := 2 * k) (h := k) (ε := false)
      (c := 0) (le_refl (2 * k))
    have hfr0 : Module.finrank (ZMod 2)
        (polarRadical (dicksonNormalForm (2 * k) k false 0) hdeg) = 0 := by omega
    obtain ⟨_, _, _, hbent_iff⟩ := quadratic_boolWalshSum_spectrum hdeg hrank
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact hbent_iff.mpr (Submodule.finrank_eq_zero.mp hfr0)

/-- The dual Boolean function `f̃(α) = [boolWalshSum f α = -2 ^ k]` on `2 * k` bits. -/
@[expose] def bentDual {k : ℕ} (f : (Fin (2 * k) → ZMod 2) → ZMod 2)
    (α : Fin (2 * k) → ZMod 2) : ZMod 2 :=
  if boolWalshSum f α = -((2 : ℤ) ^ k) then 1 else 0

/-- Dual bent involution and exact bent Hamming weight. -/
theorem isBent_bentDual_and_involutive {k : ℕ} {f : (Fin (2 * k) → ZMod 2) → ZMod 2}
    (hf : IsBent f) :
    (∀ α : Fin (2 * k) → ZMod 2,
      boolWalshSum f α = if bentDual f α = 0 then (2 : ℤ) ^ k else -((2 : ℤ) ^ k)) ∧
    IsBent (bentDual f) ∧
    bentDual (bentDual f) = f ∧
    (1 ≤ k → boolHammingWeight f =
      if bentDual f 0 = 0 then 2 ^ (2 * k - 1) - 2 ^ (k - 1)
      else 2 ^ (2 * k - 1) + 2 ^ (k - 1)) := by
  have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
  have hsign : ∀ α : Fin (2 * k) → ZMod 2,
      boolWalshSum f α = if bentDual f α = 0 then (2 : ℤ) ^ k else -((2 : ℤ) ^ k) := fun α => by
    have hsq : boolWalshSum f α ^ 2 = ((2 : ℤ) ^ k) ^ 2 := by
      rw [hf α, ← pow_mul, mul_comm k 2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · simp only [bentDual, hpos, ite_eq_right (by linarith : (2 : ℤ) ^ k ≠ -((2 : ℤ) ^ k)),
        ↓reduceIte]
    · simp [bentDual, hneg]
  have hwalsh_dual : ∀ x : Fin (2 * k) → ZMod 2,
      boolWalshSum (bentDual f) x = (2 : ℤ) ^ k * zmod2Sign (f x) := fun x => by
    have hinv := walsh_inversion f x
    have hterm : ∀ α : Fin (2 * k) → ZMod 2,
        boolWalshSum f α * zmod2Sign (dotProduct x α) =
          (2 : ℤ) ^ k * zmod2Sign (bentDual f α + dotProduct α x) := fun α => by
      rw [hsign α, zmod2Sign_add, dotProduct_comm α x]
      unfold zmod2Sign
      split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum] at hinv
    have h2k_eq : (2 : ℤ) ^ (2 * k) = (2 : ℤ) ^ k * (2 : ℤ) ^ k := by
      rw [← pow_add, two_mul]
    rw [h2k_eq, mul_assoc] at hinv
    exact mul_left_cancel₀ (ne_of_gt h2k_pos) hinv
  have hdual_bent : IsBent (bentDual f) := fun x => by
    rw [hwalsh_dual x, mul_pow, zmod2Sign_sq, mul_one, ← pow_mul, mul_comm k 2]
  have hinvol : bentDual (bentDual f) = f := by
    ext x
    change (if boolWalshSum (bentDual f) x = -((2 : ℤ) ^ k) then (1 : ZMod 2) else 0) = f x
    rw [hwalsh_dual x]
    rcases ZMod.eq_zero_or_one (f x) with h0 | h1
    · rw [h0, zmod2Sign_zero, mul_one, ite_eq_right]
      linarith only [h2k_pos]
    · rw [h1, zmod2Sign_one, mul_neg_one, ite_eq_left rfl]
  refine ⟨hsign, hdual_bent, hinvol, fun hk => ?_⟩
  have h0 := hsign 0
  by_cases hd0 : bentDual f 0 = 0
  · simp only [hd0, ↓reduceIte] at h0 ⊢
    exact (boolHammingWeight_eq_sub_iff_walsh_zero (by omega) hk (by omega) f).mpr h0
  · simp only [hd0, ↓reduceIte] at h0 ⊢
    exact (boolHammingWeight_eq_add_iff_walsh_zero (by omega) hk f).mpr h0

/-! ### Binary McEliece divisibility via Legendre's `2`-adic valuation -/

private theorem digits_sum_pos_of_pos {a : ℕ} (ha : 0 < a) : 1 ≤ (Nat.digits 2 a).sum := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rw [Nat.digits_def' (by omega : 1 < 2) ha]
    simp only [List.sum_cons]
    by_cases hmod : a % 2 = 0
    · have hq : 0 < a / 2 := by omega
      have hlt : a / 2 < a := Nat.div_lt_self ha (by omega)
      have := ih (a / 2) hlt hq
      omega
    · omega

private theorem two_pow_dvd_multinomial_two_pow {ι : Type*}
    (𝒜 : Finset ι) (k : ι → ℕ) (M : ℕ) (hsum : ∑ S ∈ 𝒜, k S = 2 ^ M) :
    2 ^ ((𝒜.filter fun S => 0 < k S).card - 1) ∣ Nat.multinomial 𝒜 k := by
  classical
  have hspec := Nat.multinomial_spec 𝒜 k
  rw [hsum] at hspec
  have hmul_ne : Nat.multinomial 𝒜 k ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hspec
    exact Nat.factorial_ne_zero (2 ^ M) hspec.symm
  have hprod_ne : (∏ S ∈ 𝒜, Nat.factorial (k S)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun S _ => Nat.factorial_ne_zero (k S)
  have hprod_fac : (∏ S ∈ 𝒜, Nat.factorial (k S)).factorization 2 =
      ∑ S ∈ 𝒜, (Nat.factorial (k S)).factorization 2 :=
    Nat.factorization_prod_apply (fun S _ => Nat.factorial_ne_zero (k S))
  have hval := congrArg (fun a : ℕ => a.factorization 2) hspec
  rw [Nat.factorization_mul hprod_ne hmul_ne] at hval
  simp only [FunLike.coe_add, Pi.add_apply, hprod_fac] at hval
  have hleg : ∀ m : ℕ, (Nat.factorial m).factorization 2 + (Nat.digits 2 m).sum = m := fun m => by
    have hL := Nat.sub_one_mul_factorization_factorial (n := m) Nat.prime_two
    have hd := Nat.digit_sum_le 2 m
    omega
  have hleg_rhs := hleg (2 ^ M)
  rw [Nat.sum_digits_pow (by decide : 0 < 2) M] at hleg_rhs
  have hleg_sum : (∑ S ∈ 𝒜, (Nat.factorial (k S)).factorization 2) +
      (∑ S ∈ 𝒜, (Nat.digits 2 (k S)).sum) = 2 ^ M := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun S _ => hleg (k S)), hsum]
  have hdig_ge : (𝒜.filter fun S => 0 < k S).card ≤ ∑ S ∈ 𝒜, (Nat.digits 2 (k S)).sum := by
    calc (𝒜.filter fun S => 0 < k S).card
        = ∑ _S ∈ 𝒜.filter (fun S => 0 < k S), 1 := by simp
      _ ≤ ∑ S ∈ 𝒜.filter (fun S => 0 < k S), (Nat.digits 2 (k S)).sum :=
          Finset.sum_le_sum fun S hS => digits_sum_pos_of_pos (mem_filter.mp hS).2
      _ ≤ ∑ S ∈ 𝒜, (Nat.digits 2 (k S)).sum :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hval_ge : (𝒜.filter fun S => 0 < k S).card - 1 ≤
      (Nat.multinomial 𝒜 k).factorization 2 := by omega
  exact (Nat.pow_dvd_pow 2 hval_ge).trans (Nat.ordProj_dvd (Nat.multinomial 𝒜 k) 2)

private theorem two_pow_dvd_odd_pow_two_pow_sub_one (m : ℤ) (r : ℕ) :
    (2 : ℤ) ^ (r + 1) ∣ (2 * m + 1) ^ (2 ^ r) - 1 := by
  induction r with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, add_sub_cancel_right]
    exact dvd_mul_right 2 m
  | succ r ih =>
    obtain ⟨q, hq⟩ := ih
    have hsq : (2 * m + 1) ^ (2 ^ (r + 1)) - 1 =
        ((2 * m + 1) ^ (2 ^ r) - 1) * ((2 * m + 1) ^ (2 ^ r) + 1) := by
      rw [pow_succ, pow_mul]
      ring
    rw [hsq, hq]
    have hval : (2 * m + 1) ^ (2 ^ r) = 2 ^ (r + 1) * q + 1 := by linarith only [hq]
    rw [hval]
    refine ⟨q * (2 ^ r * q + 1), ?_⟩
    have hpow : (2 : ℤ) ^ (r + 1) = 2 * (2 : ℤ) ^ r := by
      rw [pow_succ]
      ring
    have hpow2 : (2 : ℤ) ^ (r + 1 + 1) = 2 * (2 : ℤ) ^ (r + 1) := by
      rw [pow_succ]
      ring
    rw [hpow2]
    calc (2 : ℤ) ^ (r + 1) * q * (2 ^ (r + 1) * q + 1 + 1)
        = (2 : ℤ) ^ (r + 1) * q * (2 * (2 ^ r * q + 1)) := by
            rw [hpow]
            ring
      _ = 2 * (2 : ℤ) ^ (r + 1) * (q * (2 ^ r * q + 1)) := by ring

private theorem two_pow_dvd_boolHammingWeight {n d : ℕ} (hd : 1 ≤ d)
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : boolAlgDeg f ≤ d) :
    2 ^ ((n + d - 1) / d - 1) ∣ boolHammingWeight f := by
  set M := (n + d - 1) / d
  by_cases hM : M ≤ 1
  · rw [show M - 1 = 0 by omega, pow_zero]
    exact one_dvd _
  let 𝒜 : Finset (Finset (Fin n)) := univ.filter fun S : Finset (Fin n) => boolAnfCoeff f S ≠ 0
  have h𝒜_deg : ∀ S ∈ 𝒜, S.card ≤ d := fun S hS =>
    by_contra fun hgt => (mem_filter.mp hS).2 ((boolAlgDeg_le_iff f d).mp hf S (by omega))
  -- Lift the ANF of `f` to `ℤ`: `F(x) ^ (2 ^ M) ≡ [f(x) ≠ 0] (mod 2 ^ (M - 1))`.
  let F : (Fin n → ZMod 2) → ℤ := fun x => ∑ S ∈ 𝒜, if S ⊆ vecSupp x then (1 : ℤ) else 0
  have hF_mod : ∀ x : Fin n → ZMod 2,
      (2 : ℤ) ^ (M - 1) ∣ F x ^ (2 ^ M) - if f x ≠ 0 then (1 : ℤ) else 0 := fun x => by
    have hcast : ((F x : ℤ) : ZMod 2) = f x := by
      rw [anf_expansion f x]
      dsimp only [F]
      rw [Int.cast_sum]
      have hsub : (∑ S : Finset (Fin n), boolAnfCoeff f S * ∏ i ∈ S, x i) =
          ∑ S ∈ 𝒜, boolAnfCoeff f S * ∏ i ∈ S, x i := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS => ?_
        simp only [𝒜, mem_filter, mem_univ, true_and, not_not] at hS
        rw [hS, zero_mul]
      rw [hsub]
      refine sum_congr rfl fun S hS => ?_
      rw [ZMod.eq_one_of_ne_zero (mem_filter.mp hS).2, one_mul, prod_eq_ite_subset]
      split_ifs <;> simp
    by_cases hfx : f x = 0
    · rw [ite_eq_right (not_not.mpr hfx), sub_zero]
      obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (F x) 2).mp (hfx ▸ hcast)
      rw [hm, mul_pow]
      have := Nat.lt_two_pow_self (n := M)
      exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (by omega : M - 1 ≤ 2 ^ M)) _
    · rw [ite_eq_left hfx]
      have hfx1 : f x = 1 := ZMod.eq_one_of_ne_zero hfx
      obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (F x - 1) 2).mp (by
        rw [Int.cast_sub, Int.cast_one, hcast, hfx1, sub_self])
      have hFx : F x = 2 * m + 1 := by
        simp only [Nat.cast_ofNat] at hm
        linarith only [hm]
      rw [hFx]
      exact (pow_dvd_pow (2 : ℤ) (by omega : M - 1 ≤ M + 1)).trans
        (two_pow_dvd_odd_pow_two_pow_sub_one m M)
  have hsum_cong : (2 : ℤ) ^ (M - 1) ∣
      (∑ x : Fin n → ZMod 2, F x ^ (2 ^ M)) - (boolHammingWeight f : ℤ) := by
    have hwt : (boolHammingWeight f : ℤ) =
        ∑ x : Fin n → ZMod 2, if f x ≠ 0 then (1 : ℤ) else 0 := by
      rw [boolHammingWeight, Finset.card_filter, Nat.cast_sum]
      exact sum_congr rfl fun _ _ => by split_ifs <;> rfl
    rw [hwt, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun x _ => hF_mod x
  -- Expand `∑ x, F(x) ^ (2 ^ M)` via the multinomial theorem and combine `v_2` with `2 ^ (n-|T|)`.
  have hsum_dvd : (2 : ℤ) ^ (M - 1) ∣ ∑ x : Fin n → ZMod 2, F x ^ (2 ^ M) := by
    simp_rw [show ∀ x : Fin n → ZMod 2, F x ^ (2 ^ M) =
        ∑ k ∈ 𝒜.piAntidiag (2 ^ M),
          (Nat.multinomial 𝒜 k : ℤ) * ∏ S ∈ 𝒜, (if S ⊆ vecSupp x then (1 : ℤ) else 0) ^ (k S) from
      fun x => Finset.sum_pow_eq_sum_piAntidiag ..]
    rw [Finset.sum_comm]
    refine Finset.dvd_sum fun k hk => ?_
    rw [← Finset.mul_sum]
    have hk_sum : ∑ S ∈ 𝒜, k S = 2 ^ M := (Finset.mem_piAntidiag.mp hk).1
    let 𝒜_pos := 𝒜.filter fun S => 0 < k S
    let T : Finset (Fin n) := 𝒜_pos.biUnion id
    have hprod_eq : ∀ x : Fin n → ZMod 2,
        (∏ S ∈ 𝒜, (if S ⊆ vecSupp x then (1 : ℤ) else 0) ^ (k S)) =
          if T ⊆ vecSupp x then (1 : ℤ) else 0 := fun x => by
      by_cases hT : T ⊆ vecSupp x
      · rw [ite_eq_left hT]
        refine Finset.prod_eq_one fun S hS => ?_
        by_cases hkS : 0 < k S
        · have hST : S ⊆ T := Finset.subset_biUnion_of_mem id (mem_filter.mpr ⟨hS, hkS⟩)
          rw [ite_eq_left (hST.trans hT), one_pow]
        · rw [show k S = 0 by omega, pow_zero]
      · rw [ite_eq_right hT]
        obtain ⟨i, hiT, hni⟩ := Finset.not_subset.mp hT
        obtain ⟨S, hSpos, hiS⟩ := Finset.mem_biUnion.mp hiT
        refine Finset.prod_eq_zero (mem_filter.mp hSpos).1 ?_
        rw [ite_eq_right fun hsub => hni (hsub hiS),
          zero_pow (Nat.ne_of_gt (mem_filter.mp hSpos).2)]
    simp_rw [hprod_eq, Finset.sum_boole]
    have hcard_T :
        (univ.filter fun x : Fin n → ZMod 2 => T ⊆ vecSupp x).card = 2 ^ (n - T.card) := by
      have h := card_filter_vecSupp_between (Finset.subset_univ T)
      simpa [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
        Fintype.card_fin] using h
    rw [hcard_T, Nat.cast_pow, Nat.cast_ofNat]
    have hdvd_mult : (2 : ℤ) ^ (𝒜_pos.card - 1) ∣ (Nat.multinomial 𝒜 k : ℤ) := by
      exact_mod_cast two_pow_dvd_multinomial_two_pow 𝒜 k M hk_sum
    have h𝒜_pos_ne : 1 ≤ 𝒜_pos.card := by
      by_contra h0
      have hemp : 𝒜_pos = ∅ := Finset.card_eq_zero.mp (by omega)
      have hall0 : ∀ S ∈ 𝒜, k S = 0 := fun S hS => by_contra fun hne =>
        Finset.notMem_empty S (hemp ▸ mem_filter.mpr ⟨hS, Nat.pos_of_ne_zero hne⟩)
      exact (Nat.pow_pos (by omega : 0 < 2)).ne ((Finset.sum_eq_zero hall0).symm.trans hk_sum)
    have hT_le : T.card ≤ 𝒜_pos.card * d :=
      Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun S hS =>
        h𝒜_deg S (mem_filter.mp hS).1).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
    have hT_le_n : T.card ≤ n := (Finset.card_le_univ T).trans_eq (Fintype.card_fin n)
    have hexp_ge : M - 1 ≤ (𝒜_pos.card - 1) + (n - T.card) := by
      by_contra hlt
      have h1 : n ≤ (M - 1) * d := calc n = T.card + (n - T.card) := by omega
        _ ≤ 𝒜_pos.card * d + (n - T.card) * d :=
            Nat.add_le_add hT_le (Nat.le_mul_of_pos_right _ (by omega))
        _ = (𝒜_pos.card + (n - T.card)) * d := (Nat.add_mul _ _ _).symm
        _ ≤ (M - 1) * d := Nat.mul_le_mul_right d (by omega)
      have hmul : (M - 1) * d + d = M * d := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left d (by omega))]
      have hlt_mul : n + d - 1 < d * M := by
        rw [mul_comm]
        omega
      exact Nat.lt_irrefl M (Nat.div_lt_of_lt_mul hlt_mul)
    refine (pow_dvd_pow (2 : ℤ) hexp_ge).trans ?_
    rw [pow_add]
    exact mul_dvd_mul hdvd_mult dvd_rfl
  exact_mod_cast (by simpa using dvd_sub hsum_dvd hsum_cong :
    (2 : ℤ) ^ (M - 1) ∣ (boolHammingWeight f : ℤ))

/-! ### Rothaus's degree ceiling and Hou's dual-degree law -/

private theorem bent_subset_walsh_identity {k : ℕ} {f : (Fin (2 * k) → ZMod 2) → ZMod 2}
    (hf : IsBent f) (S : Finset (Fin (2 * k))) :
    (2 : ℤ) ^ (k + 1) *
        ((univ.filter fun α : Fin (2 * k) → ZMod 2 =>
          (∀ i, α i ≠ 0 → i ∈ S) ∧ bentDual f α ≠ 0).card : ℤ) +
      (2 : ℤ) ^ (2 * k) =
    (2 : ℤ) ^ (k + S.card) +
      (2 : ℤ) ^ (S.card + 1) *
        ((univ.filter fun x : Fin (2 * k) → ZMod 2 =>
          (∀ i ∈ S, x i = 0) ∧ f x ≠ 0).card : ℤ) := by
  let subS : Finset (Fin (2 * k) → ZMod 2) := univ.filter fun α => vecSupp α ⊆ S
  have hsubS_iff : ∀ α : Fin (2 * k) → ZMod 2, vecSupp α ⊆ S ↔ ∀ i, α i ≠ 0 → i ∈ S := fun α => by
    simp [Finset.subset_iff, vecSupp]
  have hsubS_card : subS.card = 2 ^ S.card := by
    simpa [subS] using card_filter_vecSupp_between (Finset.empty_subset S)
  -- Evaluate `∑_{α ∈ subS} boolWalshSum f α` directly via `bentDual f`.
  have hway1 : (∑ α ∈ subS, boolWalshSum f α) =
      (2 : ℤ) ^ (k + S.card) - (2 : ℤ) ^ (k + 1) *
        ((univ.filter fun α : Fin (2 * k) → ZMod 2 =>
          (∀ i, α i ≠ 0 → i ∈ S) ∧ bentDual f α ≠ 0).card : ℤ) := by
    have hsign := (isBent_bentDual_and_involutive hf).1
    have hterm : ∀ α ∈ subS, boolWalshSum f α =
        (2 : ℤ) ^ k * (1 - 2 * if bentDual f α ≠ 0 then (1 : ℤ) else 0) := fun α _ => by
      rw [hsign α]
      by_cases hd : bentDual f α = 0 <;> simp [hd]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.sum_boole, hsubS_card, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    have hfilt_eq : subS.filter (fun α => bentDual f α ≠ 0) =
        univ.filter fun α : Fin (2 * k) → ZMod 2 =>
          (∀ i, α i ≠ 0 → i ∈ S) ∧ bentDual f α ≠ 0 := by
      ext α
      simp [subS, hsubS_iff]
    rw [hfilt_eq, mul_sub, ← pow_add, ← mul_assoc, ← pow_succ]
  -- Evaluate the same sum by swapping sums and applying `sum_zmod2Sign_dotProduct_on_sub`.
  have hway2 : (∑ α ∈ subS, boolWalshSum f α) =
      (2 : ℤ) ^ (2 * k) - (2 : ℤ) ^ (S.card + 1) *
        ((univ.filter fun x : Fin (2 * k) → ZMod 2 =>
          (∀ i ∈ S, x i = 0) ∧ f x ≠ 0).card : ℤ) := by
    have hexp : ∀ α ∈ subS, boolWalshSum f α =
        ∑ x : Fin (2 * k) → ZMod 2, zmod2Sign (f x) * zmod2Sign (dotProduct x α) := fun α _ => by
      rw [boolWalshSum_eq_sum_sign]
      exact sum_congr rfl fun _ _ => zmod2Sign_add _ _
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    dsimp only [subS]
    simp_rw [← Finset.mul_sum, sum_zmod2Sign_dotProduct_on_sub S, mul_ite, mul_zero,
      ← Finset.sum_filter, mul_comm (zmod2Sign _), ← Finset.mul_sum]
    let Zset : Finset (Fin (2 * k) → ZMod 2) := univ.filter fun x => ∀ i ∈ S, x i = 0
    have hZ_card : Zset.card = 2 ^ (2 * k - S.card) := by
      have h := card_filter_vecSupp_between (Finset.empty_subset (univ \ S))
      have hZeq : Zset = univ.filter fun x : Fin (2 * k) → ZMod 2 => vecSupp x ⊆ univ \ S := by
        ext x
        simp only [Zset, mem_filter, mem_univ, true_and, Finset.subset_iff, vecSupp, mem_sdiff]
        exact ⟨fun h i hne hiS => hne (h i hiS),
          fun h i hiS => by_contra fun hne => h hne hiS⟩
      simpa [hZeq, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
        Fintype.card_fin] using h
    have hZ_eq : (∑ x ∈ Zset, zmod2Sign (f x)) =
        (2 : ℤ) ^ (2 * k - S.card) - 2 *
          ((univ.filter fun x : Fin (2 * k) → ZMod 2 =>
            (∀ i ∈ S, x i = 0) ∧ f x ≠ 0).card : ℤ) := by
      have hterm2 : ∀ x ∈ Zset,
          zmod2Sign (f x) = (1 : ℤ) - 2 * if f x ≠ 0 then (1 : ℤ) else 0 := fun x _ => by
        unfold zmod2Sign
        by_cases hfx : f x = 0 <;> simp [hfx]
      have hfiltZ : Zset.filter (fun x => f x ≠ 0) =
          univ.filter fun x : Fin (2 * k) → ZMod 2 => (∀ i ∈ S, x i = 0) ∧ f x ≠ 0 := by
        ext x
        simp [Zset]
      rw [Finset.sum_congr rfl hterm2, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.sum_boole, hZ_card, hfiltZ, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat]
    change (2 : ℤ) ^ S.card * (∑ x ∈ Zset, zmod2Sign (f x)) = _
    rw [hZ_eq, mul_sub, ← pow_add,
      Nat.add_sub_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin (2 * k))),
      ← mul_assoc, ← pow_succ]
  linarith only [hway1, hway2]

private theorem boolAnfCoeff_eq_zero_of_two_dvd_wt_sub {n : ℕ}
    (g : (Fin n → ZMod 2) → ZMod 2) (S : Finset (Fin n))
    (hdvd : (2 : ℤ) ∣
      ((univ.filter fun α : Fin n → ZMod 2 => (∀ i, α i ≠ 0 → i ∈ S) ∧ g α ≠ 0).card : ℤ)) :
    boolAnfCoeff g S = 0 := by
  have hcast : ((univ.filter fun α : Fin n → ZMod 2 =>
      (∀ i, α i ≠ 0 → i ∈ S) ∧ g α ≠ 0).card : ZMod 2) = boolAnfCoeff g S := by
    unfold boolAnfCoeff
    have hfilt : (univ.filter fun α : Fin n → ZMod 2 =>
        (∀ i, α i ≠ 0 → i ∈ S) ∧ g α ≠ 0) =
        (univ.filter fun α : Fin n → ZMod 2 => ∀ i, α i ≠ 0 → i ∈ S).filter
          fun α => g α ≠ 0 := by
      ext α
      simp
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine sum_congr rfl fun α _ => ?_
    rcases ZMod.eq_zero_or_one (g α) with h' | h' <;> simp [h']
  rw [← hcast]
  have hcast_int : (((univ.filter fun α : Fin n → ZMod 2 =>
      (∀ i, α i ≠ 0 → i ∈ S) ∧ g α ≠ 0).card : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd
  simpa using hcast_int

private theorem boolAnfCoeff_bentDual_eq_zero_of_dvd {k : ℕ}
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsBent f) (S : Finset (Fin (2 * k)))
    (hk2 : k + 2 ≤ 2 * k) (hSk : k + 2 ≤ k + S.card)
    (h3 : (2 : ℤ) ^ (k + 2) ∣ (2 : ℤ) ^ (S.card + 1) *
      ((univ.filter fun x : Fin (2 * k) → ZMod 2 => (∀ i ∈ S, x i = 0) ∧ f x ≠ 0).card : ℤ)) :
    boolAnfCoeff (bentDual f) S = 0 := by
  apply boolAnfCoeff_eq_zero_of_two_dvd_wt_sub
  have hid := bent_subset_walsh_identity hf S
  have h1 : (2 : ℤ) ^ (k + 2) ∣ (2 : ℤ) ^ (2 * k) := pow_dvd_pow 2 hk2
  have h2 : (2 : ℤ) ^ (k + 2) ∣ (2 : ℤ) ^ (k + S.card) := pow_dvd_pow 2 hSk
  have hterm : (2 : ℤ) ^ (k + 1) *
      ((univ.filter fun α : Fin (2 * k) → ZMod 2 =>
        (∀ i, α i ≠ 0 → i ∈ S) ∧ bentDual f α ≠ 0).card : ℤ) =
      (2 : ℤ) ^ (k + S.card) +
      (2 : ℤ) ^ (S.card + 1) *
        ((univ.filter fun x : Fin (2 * k) → ZMod 2 =>
          (∀ i ∈ S, x i = 0) ∧ f x ≠ 0).card : ℤ) -
      (2 : ℤ) ^ (2 * k) := by linarith only [hid]
  have hdvd : (2 : ℤ) ^ (k + 2) ∣ (2 : ℤ) ^ (k + 1) *
      ((univ.filter fun α : Fin (2 * k) → ZMod 2 =>
        (∀ i, α i ≠ 0 → i ∈ S) ∧ bentDual f α ≠ 0).card : ℤ) := by
    rw [hterm]
    exact dvd_sub (dvd_add h2 h3) h1
  have hk12 : k + 2 = (k + 1) + 1 := by omega
  rw [hk12, pow_succ] at hdvd
  exact (mul_dvd_mul_iff_left (pow_ne_zero (k + 1) (by decide : (2 : ℤ) ≠ 0))).mp hdvd

private theorem boolAlgDeg_bentDual_le_half {k : ℕ} (hk : 2 ≤ k)
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsBent f) :
    boolAlgDeg (bentDual f) ≤ k := by
  rw [boolAlgDeg_le_iff]
  intro S hS
  exact boolAnfCoeff_bentDual_eq_zero_of_dvd hf S (by omega) (by omega)
    (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _)

private theorem two_le_boolAlgDeg_of_isBent {k : ℕ} (hk : 1 ≤ k)
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsBent f) :
    2 ≤ boolAlgDeg f := by
  by_contra hlt
  have hdeg1 : boolAlgDeg f ≤ 1 := by omega
  let α : Fin (2 * k) → ZMod 2 := fun i => boolAnfCoeff f {i}
  let c : ZMod 2 := boolAnfCoeff f ∅
  have hf_aff : ∀ x : Fin (2 * k) → ZMod 2, f x = dotProduct x α + c := fun x => by
    rw [anf_expansion f x]
    have hsub : (∑ S : Finset (Fin (2 * k)), boolAnfCoeff f S * ∏ i ∈ S, x i) =
        ∑ S ∈ univ.filter (fun S : Finset (Fin (2 * k)) => S.card ≤ 1),
          boolAnfCoeff f S * ∏ i ∈ S, x i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS => ?_
      simp only [mem_filter, mem_univ, true_and, not_le] at hS
      rw [(boolAlgDeg_le_iff f 1).mp hdeg1 S hS, zero_mul]
    rw [hsub]
    have hsplit : (univ.filter fun S : Finset (Fin (2 * k)) => S.card ≤ 1) =
        insert ∅ (univ.image fun i : Fin (2 * k) => ({i} : Finset (Fin (2 * k)))) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_insert, Finset.mem_image]
      constructor
      · intro hle
        have h01 : S.card = 0 ∨ S.card = 1 := by omega
        rcases h01 with h0 | h1
        · exact Or.inl (Finset.card_eq_zero.mp h0)
        · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
          exact Or.inr ⟨i, hi.symm⟩
      · rintro (rfl | ⟨i, rfl⟩) <;> simp
    rw [hsplit, Finset.sum_insert (by simp)]
    rw [Finset.sum_image (fun i _ j _ h' => Finset.singleton_injective h')]
    simp only [Finset.prod_empty, mul_one, Finset.prod_singleton, c, α, dotProduct]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hwα : boolWalshSum f α = zmod2Sign c * (2 : ℤ) ^ (2 * k) := by
    rw [boolWalshSum_eq_sum_sign]
    have hterm : ∀ x : Fin (2 * k) → ZMod 2,
        zmod2Sign (f x + dotProduct x α) = zmod2Sign c := fun x => by
      rw [hf_aff x]
      congr 1
      calc dotProduct x α + c + dotProduct x α = c + (dotProduct x α + dotProduct x α) := by ring
        _ = c := by rw [CharTwo.add_self_eq_zero, add_zero]
    simp_rw [hterm]
    rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  have hsq := hf α
  rw [hwα, mul_pow, zmod2Sign_sq, one_mul, ← pow_mul] at hsq
  have hpow_lt : (2 : ℤ) ^ (2 * k) < (2 : ℤ) ^ (2 * k * 2) :=
    pow_lt_pow_right₀ (by omega : (1 : ℤ) < 2) (by omega)
  linarith only [hsq, hpow_lt]

/-- **Rothaus's theorem (1976):** every bent function on `2 * k` bits with `2 ≤ k` has algebraic
degree `2 ≤ boolAlgDeg f ≤ k`. -/
theorem boolAlgDeg_le_of_isBent {k : ℕ} (hk : 2 ≤ k) {f : (Fin (2 * k) → ZMod 2) → ZMod 2}
    (hf : IsBent f) :
    2 ≤ boolAlgDeg f ∧ boolAlgDeg f ≤ k := by
  refine ⟨two_le_boolAlgDeg_of_isBent (by omega) hf, ?_⟩
  obtain ⟨_, hdual_bent, hinvol, _⟩ := isBent_bentDual_and_involutive hf
  have hle := boolAlgDeg_bentDual_le_half hk hdual_bent
  rwa [hinvol] at hle

/-- **Hou's dual-degree inequality (1998):** for bent `f` on `2 * k` bits (`2 ≤ k`) with
`boolAlgDeg f ≤ d` (`2 ≤ d`), `(d - 1) * boolAlgDeg (bentDual f) ≤ (d - 2) * k + d`. -/
theorem mul_boolAlgDeg_bentDual_le {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d)
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsBent f) (hdeg : boolAlgDeg f ≤ d) :
    (d - 1) * boolAlgDeg (bentDual f) ≤ (d - 2) * k + d := by
  by_contra hgt
  -- Step 1: Pick a maximal-degree monomial `S` of `bentDual f` and bound `|S|`.
  have hdeg_pos : 0 < boolAlgDeg (bentDual f) := by
    by_contra h0
    have hz : boolAlgDeg (bentDual f) = 0 := by omega
    rw [hz, mul_zero] at hgt
    exact hgt (Nat.zero_le _)
  have hne_filt : (univ.filter fun S : Finset (Fin (2 * k)) =>
      boolAnfCoeff (bentDual f) S ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : boolAlgDeg (bentDual f) = 0 := by
      unfold boolAlgDeg
      rw [hemp]
      rfl
    omega
  obtain ⟨S, hSmem, hScard⟩ := Finset.exists_mem_eq_sup _ hne_filt Finset.card
  have hScard_eq : S.card = boolAlgDeg (bentDual f) := hScard.symm
  have hS_ne : boolAnfCoeff (bentDual f) S ≠ 0 := (mem_filter.mp hSmem).2
  have hS_le_k : S.card ≤ k := by
    rw [hScard_eq]
    exact boolAlgDeg_bentDual_le_half hk hf
  have hS_ge_3 : 3 ≤ S.card := by
    by_contra hlt3
    have h1 : (d - 1) * S.card ≤ 2 * (d - 1) := by
      calc (d - 1) * S.card ≤ (d - 1) * 2 := Nat.mul_le_mul_left (d - 1) (by omega)
        _ = 2 * (d - 1) := mul_comm _ _
    have h2 : 2 * (d - 1) ≤ (d - 2) * k + d := by
      have hdk : (d - 2) * 2 ≤ (d - 2) * k := Nat.mul_le_mul_left (d - 2) hk
      omega
    rw [← hScard_eq] at hgt
    omega
  have hmul_lt : (k - S.card + 1) * d < 2 * k - S.card := by
    rw [← hScard_eq] at hgt
    have hgt' : (d - 2) * k + d < (d - 1) * S.card := by omega
    zify [show 1 ≤ d by omega, show 2 ≤ d by omega, hS_le_k,
      show S.card ≤ 2 * k by omega] at hgt' ⊢
    nlinarith only [hgt']
  have hdiv_ge : k - S.card + 1 ≤ ((2 * k - S.card) + d - 1) / d - 1 := by
    have hle : (k - S.card + 2) * d ≤ (2 * k - S.card) + d - 1 := by
      have : (k - S.card + 2) * d = (k - S.card + 1) * d + d := by ring
      omega
    have hdiv : k - S.card + 2 ≤ ((2 * k - S.card) + d - 1) / d :=
      (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr hle
    omega
  -- Step 2: Restrict `f` to `{x | ∀ i ∈ S, x i = 0}` and apply binary McEliece divisibility.
  let comp : Finset (Fin (2 * k)) := univ \ S
  have hcomp_card : comp.card = 2 * k - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  let eComp : Fin (2 * k - S.card) ≃ comp :=
    (comp.equivFinOfCardEq hcomp_card).symm
  let ι : (Fin (2 * k - S.card) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * k) → ZMod 2) :=
    { toFun := fun y i => if hi : i ∈ comp then y (eComp.symm ⟨i, hi⟩) else 0
      map_add' := fun _ _ => by
        ext i
        by_cases hi : i ∈ comp <;> simp [hi]
      map_smul' := fun _ _ => by
        ext i
        by_cases hi : i ∈ comp <;> simp [hi] }
  let fRest : (Fin (2 * k - S.card) → ZMod 2) → ZMod 2 := fun y => f (ι y + 0)
  have hfRest_deg : boolAlgDeg fRest ≤ d := (boolAlgDeg_affine_le f ι 0).trans hdeg
  have hwt_eq : boolHammingWeight fRest =
      (univ.filter fun x : Fin (2 * k) → ZMod 2 => (∀ i ∈ S, x i = 0) ∧ f x ≠ 0).card := by
    unfold boolHammingWeight
    refine Finset.card_bij (fun y _ => ι y) ?_ ?_ ?_
    · intro y hy
      have hne : f (ι y) ≠ 0 := by simpa [fRest] using (mem_filter.mp hy).2
      rw [mem_filter]
      refine ⟨mem_univ _, fun i hiS => ?_, hne⟩
      have hnc : i ∉ comp := by simp [comp, hiS]
      simp [ι, hnc]
    · intro y₁ _ y₂ _ h'
      ext j
      simpa [ι] using congrFun h' (eComp j).val
    · intro x hx
      rcases (mem_filter.mp hx).2 with ⟨hx0, hne⟩
      have hι : ι (fun j => x (eComp j).val) = x := by
        ext i
        by_cases hic : i ∈ comp
        · simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, hic, ↓reduceDIte]
          exact congrArg x (congrArg Subtype.val (eComp.apply_symm_apply ⟨i, hic⟩))
        · simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, hic, ↓reduceDIte]
          have hiS : i ∈ S := by
            by_contra hns
            exact hic (mem_sdiff.mpr ⟨mem_univ _, hns⟩)
          exact (hx0 i hiS).symm
      exact ⟨fun j => x (eComp j).val, mem_filter.mpr ⟨mem_univ _, by simpa [fRest, hι] using hne⟩,
        hι⟩
  have hdvd_mc := two_pow_dvd_boolHammingWeight (by omega : 1 ≤ d) hfRest_deg
  rw [hwt_eq] at hdvd_mc
  have hdvd_rest : (2 : ℤ) ^ (k - S.card + 1) ∣
      ((univ.filter fun x : Fin (2 * k) → ZMod 2 => (∀ i ∈ S, x i = 0) ∧ f x ≠ 0).card : ℤ) := by
    exact_mod_cast (Nat.pow_dvd_pow 2 hdiv_ge).trans hdvd_mc
  have h3 : (2 : ℤ) ^ (k + 2) ∣ (2 : ℤ) ^ (S.card + 1) *
      ((univ.filter fun x : Fin (2 * k) → ZMod 2 => (∀ i ∈ S, x i = 0) ∧ f x ≠ 0).card : ℤ) := by
    have hexp : k + 2 = (S.card + 1) + (k - S.card + 1) := by omega
    rw [hexp, pow_add]
    exact mul_dvd_mul dvd_rfl hdvd_rest
  exact hS_ne (boolAnfCoeff_bentDual_eq_zero_of_dvd hf S (by omega) (by omega) h3)

/-- Extreme bent degrees (`2` and `k`) are preserved by `bentDual` for all `2 ≤ k`. -/
theorem boolAlgDeg_bentDual_extremes_iff {k : ℕ} (hk : 2 ≤ k)
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsBent f) :
    (boolAlgDeg f = 2 ↔ boolAlgDeg (bentDual f) = 2) ∧
    (boolAlgDeg f = k ↔ boolAlgDeg (bentDual f) = k) := by
  obtain ⟨_, hdual_bent, hinvol, _⟩ := isBent_bentDual_and_involutive hf
  have hdeg_f := boolAlgDeg_le_of_isBent hk hf
  have hdeg_d := boolAlgDeg_le_of_isBent hk hdual_bent
  constructor
  · constructor
    · intro h2
      have hle := mul_boolAlgDeg_bentDual_le hk (le_refl 2) hf h2.le
      omega
    · intro h2
      have hle := mul_boolAlgDeg_bentDual_le hk (le_refl 2) hdual_bent h2.le
      rw [hinvol] at hle
      omega
  · have hlt_imp : ∀ g : (Fin (2 * k) → ZMod 2) → ZMod 2,
        IsBent g → boolAlgDeg g < k → boolAlgDeg (bentDual g) < k := fun g hg hlt => by
      have hge2 := (boolAlgDeg_le_of_isBent hk hg).1
      have hk3 : 3 ≤ k := by omega
      have hhou := mul_boolAlgDeg_bentDual_le hk (by omega : 2 ≤ k - 1) hg
        (by omega : boolAlgDeg g ≤ k - 1)
      have hstrict : (k - 1 - 2) * k + (k - 1) < (k - 1 - 1) * k := by
        have hk1 : k - 1 - 1 = (k - 1 - 2) + 1 := by omega
        have hstep : (k - 1 - 1) * k = (k - 1 - 2) * k + k := by
          rw [hk1, add_mul, one_mul]
        omega
      have hmul_lt : (k - 1 - 1) * boolAlgDeg (bentDual g) < (k - 1 - 1) * k :=
        lt_of_le_of_lt hhou hstrict
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    constructor
    · intro heq
      by_contra hne
      have hlt : boolAlgDeg (bentDual f) < k := by omega
      have := hlt_imp (bentDual f) hdual_bent hlt
      rw [hinvol] at this
      omega
    · intro heq
      by_contra hne
      have hlt : boolAlgDeg f < k := by omega
      have := hlt_imp f hf hlt
      omega

end

end Cslib.BooleanAnalysis.DicksonBent
