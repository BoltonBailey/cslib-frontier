/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

import CslibFrontier.Foundations.Combinatorics.Additive.KelleyMekaRoth.Iteration
import CslibFrontier.Tactic.LinarithCast

/-!
# Explicit-Constant Kelley–Meka / Bloom–Sisask Exponent-`1/9` Quasipolynomial Roth Theorem

Explicit-constant (zero `O(·)`) quasipolynomial upper bounds on `ThreeAPFree` sets uniformly on
`Fin n → ZMod M` (`n : ℕ`, odd `M : ℕ`), specialized to `ZMod M`, and lifted to `Finset.range N`
and Mathlib's `rothNumberNat N` for all `N : ℕ`.

## Main results

* `Cslib.Combinatorics.Additive.logb_card_lt_kelleyMeka_of_threeAPFree`
* `Cslib.Combinatorics.Additive.card_le_kelleyMeka_of_threeAPFree_pi`
* `Cslib.Combinatorics.Additive.card_le_kelleyMeka_of_threeAPFree_zmod`
* `Cslib.Combinatorics.Additive.card_le_kelleyMeka_of_threeAPFree`
* `Cslib.Combinatorics.Additive.rothNumberNat_le_kelleyMeka`

## Proof architecture

Decomposed under `CslibFrontier.Foundations.Combinatorics.Additive.KelleyMekaRoth`:
`Core` (averages, `2`-dilation, regular Bohr bounds, `Lᵖ`/`log₂`), `Fourier` (characters,
convolutions, Parseval, `k`-fold Plancherel, balanced indicators, smoothed Riesz weights),
`Alignment` (Lemma 2.2), `Sifting` (Lemmas 2.3–2.4), `AlmostPeriodicity` (Lemma 2.5),
`LocalChang` (Lemma 2.6), and `Iteration` (Theorem 2.7).

## References

* Z. Kelley and R. Meka, *Strong bounds for 3-progressions*, FOCS 2023 (arXiv:2302.05537).
* T. F. Bloom and O. Sisask, *An improvement to the Kelley–Meka bounds on three-term arithmetic
  progressions*, 2023 (arXiv:2309.02353).
* T. Sanders, *On Roth's theorem on progressions*, Annals of Mathematics 174 (2011).
* J. Bourgain, *On triples in arithmetic progression*, GAFA 9 (1999).
-/

public section

namespace Cslib.Combinatorics.Additive

open Finset Real

/-- **1. Master explicit-constant Kelley–Meka / Bloom–Sisask exponent-`1/9` threshold** on
`Fin n → ZMod M`, holding uniformly for every `n : ℕ` and every odd `M : ℕ` (prime or composite,
zero `O(·)` constants; `2 ^ 117 = (2 ^ 13) ^ 9`). -/
theorem logb_card_lt_kelleyMeka_of_threeAPFree {n M : ℕ} (hodd : Odd M)
    {A : Finset (Fin n → ZMod M)} (hA : A.Nonempty)
    (hfree : ThreeAPFree (A : Set (Fin n → ZMod M))) :
    Real.logb 2 ((M : ℝ) ^ n) <
      (2 : ℝ) ^ 117 * (Real.logb 2 (2 * (M : ℝ) ^ n / (A.card : ℝ))) ^ 9 :=
  KelleyMeka.master_kelleyMeka_threshold hodd hA hfree

/-- **2. Explicit quasipolynomial 3-AP upper bound on `Fin n → ZMod M`** (`∀ n : ℕ, ∀ odd M : ℕ`,
uniform in both `n` and `M`). -/
theorem card_le_kelleyMeka_of_threeAPFree_pi {n M : ℕ} (hodd : Odd M)
    {A : Finset (Fin n → ZMod M)}
    (hfree : ThreeAPFree (A : Set (Fin n → ZMod M))) :
    (A.card : ℝ) ≤ 2 * (M : ℝ) ^ n *
      (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 ((M : ℝ) ^ n)) ^ ((1 : ℝ) / 9))) := by
  have : NeZero M := ⟨hodd.pos.ne'⟩
  by_cases hdeg : n = 0 ∨ M = 1
  · have hMn : M ^ n = 1 := by rcases hdeg with rfl | rfl <;> simp
    have hcard_le : A.card ≤ 1 := (card_le_univ A).trans_eq (by rw [TorusBohr.card_vec, hMn])
    rw [show (M : ℝ) ^ n = 1 by exact_mod_cast hMn, Real.logb_one,
      Real.zero_rpow (by norm_num : ((1 : ℝ) / 9) ≠ 0), mul_zero, neg_zero, Real.rpow_zero,
      mul_one, mul_one]
    exact_mod_cast hcard_le.trans (by omega : 1 ≤ 2)
  · push Not at hdeg
    have hM : 3 ≤ M := by
      obtain ⟨k, rfl⟩ := hodd
      omega
    rcases A.eq_empty_or_nonempty with rfl | hA
    · rw [card_empty, Nat.cast_zero]
      positivity
    have hM_pos : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (by omega)) n
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hA_le_G : (A.card : ℝ) ≤ (M : ℝ) ^ n := by
      exact_mod_cast (card_le_univ A).trans_eq (TorusBohr.card_vec n M)
    have h3_le_G : (3 : ℝ) ≤ (M : ℝ) ^ n := by
      exact_mod_cast le_trans hM (Nat.le_self_pow hdeg.left M)
    set G : ℝ := (M : ℝ) ^ n
    set L : ℝ := Real.logb 2 (2 * G / (A.card : ℝ))
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (by
      rw [← Real.logb_self_eq_one one_lt_two]
      exact Real.logb_le_logb_of_le one_lt_two two_pos ((le_div_iff₀ hA_pos).mpr (by linarith)))
    have hlogG_pos : 0 < Real.logb 2 G :=
      Real.logb_pos one_lt_two (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) h3_le_G)
    have hL_gt : (2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 G) ^ ((1 : ℝ) / 9) < L := by
      refine lt_of_pow_lt_pow_left₀ 9 hL_pos.le ?_
      rw [mul_pow, show ((Real.logb 2 G) ^ ((1 : ℝ) / 9)) ^ 9 = Real.logb 2 G by
        rw [one_div]
        simpa only [Nat.cast_ofNat] using
          Real.rpow_inv_natCast_pow hlogG_pos.le (n := 9) (by omega)]
      have hmul := mul_lt_mul_of_pos_left (logb_card_lt_kelleyMeka_of_threeAPFree hodd hA hfree)
        (by positivity : (0 : ℝ) < ((2 : ℝ) ^ (-13 : ℤ)) ^ 9)
      rwa [← mul_assoc, show ((2 : ℝ) ^ (-13 : ℤ)) ^ 9 * (2 : ℝ) ^ 117 = 1 by norm_num, one_mul]
        at hmul
    have h2L : (A.card : ℝ) / (2 * G) ≤
        (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 G) ^ ((1 : ℝ) / 9))) := by
      rw [show (A.card : ℝ) / (2 * G) = (2 : ℝ) ^ (-L) by
        rw [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos one_lt_two.ne' (by positivity),
          inv_div]]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hL_gt.le)
    exact (show (A.card : ℝ) = 2 * G * ((A.card : ℝ) / (2 * G)) by field_simp [hM_pos.ne']).trans_le
      (mul_le_mul_of_nonneg_left h2L (by positivity))

/-- **3. Explicit quasipolynomial 3-AP upper bound on cyclic groups `ZMod M`** (`∀ odd M : ℕ`). -/
theorem card_le_kelleyMeka_of_threeAPFree_zmod {M : ℕ} (hodd : Odd M)
    {A : Finset (ZMod M)} (hfree : ThreeAPFree (A : Set (ZMod M))) :
    (A.card : ℝ) ≤ 2 * (M : ℝ) *
      (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 M) ^ ((1 : ℝ) / 9))) := by
  let lift : ZMod M → (Fin 1 → ZMod M) := fun a _ => a
  have hcard : (A.image lift).card = A.card := card_image_of_injective A fun _ _ h => congrFun h 0
  have hfree' : ThreeAPFree ((A.image lift : Finset (Fin 1 → ZMod M)) : Set (Fin 1 → ZMod M)) := by
    intro x hx y hy z hz hap
    rcases mem_image.mp (mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases mem_image.mp (mem_coe.mp hy) with ⟨b, hb, rfl⟩
    rcases mem_image.mp (mem_coe.mp hz) with ⟨c, hc, rfl⟩
    rw [hfree (mem_coe.mpr ha) (mem_coe.mpr hb) (mem_coe.mpr hc) (congrFun hap 0)]
  simpa only [hcard, pow_one] using card_le_kelleyMeka_of_threeAPFree_pi (n := 1) hodd hfree'

/-- **4. Explicit Kelley–Meka / Bloom–Sisask exponent-`1/9` quasipolynomial Roth theorem on `ℕ`**
(valid for every `N : ℕ` with zero side conditions, using Mathlib's canonical `ThreeAPFree` and
`rothNumberNat`; strictly `< N` for all `N` with `log₂ N ≥ 2 ^ 135`). -/
theorem card_le_kelleyMeka_of_threeAPFree {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.range N) (hfree : ThreeAPFree (A : Set ℕ)) :
    (A.card : ℝ) ≤ 4 * (N : ℝ) *
      (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 N) ^ ((1 : ℝ) / 9))) := by
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · match N, hN2 with
    | 0, _ => simp [subset_empty.mp (by simpa using hsub)]
    | 1, _ =>
      have hA1 : A.card ≤ 1 := (card_le_card hsub).trans (by simp)
      simp only [Nat.cast_one, Real.logb_one, Real.zero_rpow (by norm_num : ((1 : ℝ) / 9) ≠ 0),
        mul_zero, neg_zero, Real.rpow_zero, mul_one]
      cast_linarith [hA1]
  · set M : ℕ := 2 * N - 1
    have hodd : Odd M := ⟨N - 1, by omega⟩
    have : NeZero M := ⟨by omega⟩
    let castZ : ℕ → ZMod M := fun a => (a : ZMod M)
    have hinj : Set.InjOn castZ (A : Set ℕ) := fun a ha b hb hab => by
      have haM : a < M := lt_of_lt_of_le (mem_range.mp (hsub (mem_coe.mp ha))) (by omega)
      have hbM : b < M := lt_of_lt_of_le (mem_range.mp (hsub (mem_coe.mp hb))) (by omega)
      have hval := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt haM, ZMod.val_natCast_of_lt hbM] at hval
    have hfree_z : ThreeAPFree ((A.image castZ : Finset (ZMod M)) : Set (ZMod M)) := by
      intro x hx y hy z hz hap
      rcases mem_image.mp (mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases mem_image.mp (mem_coe.mp hy) with ⟨b, hb, rfl⟩
      rcases mem_image.mp (mem_coe.mp hz) with ⟨c, hc, rfl⟩
      have haN := mem_range.mp (hsub ha)
      have hbN := mem_range.mp (hsub hb)
      have hcN := mem_range.mp (hsub hc)
      have hval := congrArg ZMod.val (show ((a + c : ℕ) : ZMod M) = ((b + b : ℕ) : ZMod M) by
        simpa only [castZ, Nat.cast_add] using hap)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      rw [hfree (mem_coe.mpr ha) (mem_coe.mpr hb) (mem_coe.mpr hc) hval]
    have hzm := card_le_kelleyMeka_of_threeAPFree_zmod hodd hfree_z
    rw [card_image_of_injOn hinj] at hzm
    have hNM : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : N ≤ M)
    have hM2N : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : M ≤ 2 * N)
    have hlogN_nn : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ N))
    have hlog_le : Real.logb 2 (N : ℝ) ≤ Real.logb 2 (M : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr (by omega)) hNM
    calc (A.card : ℝ)
        ≤ 2 * (M : ℝ) *
            (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 (M : ℝ)) ^ ((1 : ℝ) / 9))) := hzm
      _ ≤ 2 * (2 * (N : ℝ)) *
            (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 (N : ℝ)) ^ ((1 : ℝ) / 9))) := by
          gcongr
          norm_num
      _ = 4 * (N : ℝ) *
            (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 (N : ℝ)) ^ ((1 : ℝ) / 9))) := by ring

/-- **5. Explicit quasipolynomial Roth bound on Mathlib's `rothNumberNat N`** (`∀ N : ℕ`, zero
side conditions). -/
theorem rothNumberNat_le_kelleyMeka (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 4 * (N : ℝ) *
      (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 N) ^ ((1 : ℝ) / 9))) := by
  obtain ⟨A, hsub, hcard, hfree⟩ := rothNumberNat_spec N
  exact hcard ▸ card_le_kelleyMeka_of_threeAPFree hsub hfree

-- Concrete non-triviality regime check: at `N = 2 ^ (2 ^ 135)`, `rothNumberNat_le_kelleyMeka`
-- strictly beats the trivial bound `rothNumberNat N ≤ N` by a factor of `4`.
private example :
    let N : ℕ := 2 ^ (2 ^ 135)
    (rothNumberNat N : ℝ) ≤ (N : ℝ) / 4 := by
  intro N
  have hbound := rothNumberNat_le_kelleyMeka N
  have hlog : Real.logb 2 (N : ℝ) = (2 : ℝ) ^ (135 : ℕ) := by
    dsimp only [N]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hrpow : (Real.logb 2 (N : ℝ)) ^ ((1 : ℝ) / 9) = (2 : ℝ) ^ (15 : ℕ) := by
    rw [hlog, ← Real.rpow_natCast (2 : ℝ) 135, ← Real.rpow_mul zero_le_two,
      show ((135 : ℕ) : ℝ) * ((1 : ℝ) / 9) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hexp : (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 (N : ℝ)) ^ ((1 : ℝ) / 9))) =
      (1 / 16 : ℝ) := by
    rw [hrpow, show -((2 : ℝ) ^ (-13 : ℤ) * (2 : ℝ) ^ (15 : ℕ)) = ((-4 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]
    norm_num
  rw [hexp] at hbound
  linarith

end Cslib.Combinatorics.Additive

end
