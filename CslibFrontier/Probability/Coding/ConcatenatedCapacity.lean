/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.WeightedChecks
public import CslibFrontier.Foundations.Data.Code.LinearConcatenation
public import CslibFrontier.Probability.Coding.SymmetricChannel
import CslibFrontier.Foundations.Data.Code.ErasureDistance
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rate and error for concatenation with a Reed–Solomon outer code

This is an original information-theoretic variant of [Roth2006], §12.5, pp. 378–381.
It leaves the resource requirements of Theorem 12.7 open. Direct Reed–Solomon
evaluation over the nonzero points of the inner message field suffices for the
rate and error exponent. This choice avoids an additional layer of concatenation,
but gives no efficient search for the inner code. The decoder first applies a
nearest-word decision to each block and then recovers the transmitted outer word
by Berlekamp–Massey and Forney.

## Main results

* `eventually_exists_concat_rate_error` gives a single code and decoder at each
  sufficiently large inner length, with the same bound for every transmitted word.
-/

public section

namespace Cslib.Code

open BerlekampMasseyBCHForney Module Real Filter Set

variable {F K : Type*} [Field K] [DecidableEq K]
  {N n m : ℕ} {p : ℝ}

/-- Apply a hard decision to each inner block and decode the outer evaluations
using their inverse Lagrange denominators as parity-check weights. -/
@[expose] noncomputable def decodeRSBlocks (loc : Fin N → K) (m : ℕ)
    (dec : (Fin n → F) → K) (y : Fin N × Fin n → F) : Fin N → K :=
  let v := Lagrange.nodalWeight Finset.univ loc
  erasureBMDecode loc 0 (N - m) ∅ ((dec ∘ Function.curry y) * v) / v

/-- Fixed-length reliability for the weighted Reed–Solomon outer decoder. Each inner
symbol may have a different error probability under the common exponential bound. -/
theorem memorylessError_decodeRSBlocks_le [Finite F] {loc : Fin N → K}
    (hinj : Function.Injective loc) (hne : ∀ i, loc i ≠ 0)
    {q δ b E : ℝ} (hq : 1 < q) (hδ : δ ∈ Icc 0 1)
    (hm : m ≤ ⌈(1 - δ) * N⌉₊) (hn : 0 < n)
    {A : Type*} (W : A → PMF F) (enc : K → Fin n → A) (dec : (Fin n → F) → K)
    (c : Fin N → K) (hc : c ∈ reedSolomon loc m)
    (hdec : ∀ i, memorylessError W (enc (c i)) dec (c i) ≤ 4 * q ^ (-(n : ℝ) * E))
    (hgap : logb q 4 / n ≤ E * δ / 2 - b) :
    memorylessError W (concat enc c) (decodeRSBlocks loc m dec) c ≤
      q ^ (-(n : ℝ) * N * b) := by
  let v := Lagrange.nodalWeight Finset.univ loc
  let out := fun w => erasureBMDecode loc 0 (N - m) ∅ (w * v) / v
  have hm' : m ≤ N := hm.trans (Nat.ceil_le.mpr
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self _ hδ.1)))
  have houter (z : Fin N → K) (hz : (hammingDist z c : ℝ) < δ * Fintype.card (Fin N) / 2) :
      out z = c := by
    apply reedSolomon_erasureBMDecode_eq hne hinj hc
    rw [card_disagreementsOutside_empty, Finset.card_empty, add_zero]
    apply Nat.le_of_lt_succ
    have hh : (m : ℝ) < (1 - δ) * N + 1 :=
      (Nat.cast_le.mpr hm).trans_lt
        (Nat.ceil_lt_add_one (mul_nonneg (sub_nonneg.mpr hδ.2) (Nat.cast_nonneg _)))
    rw [Fintype.card_fin] at hz
    have : (2 : ℝ) * hammingDist z c < ↑(N - m) + 1 := by
      rw [Nat.cast_sub hm']
      linarith
    exact_mod_cast this
  have h := memorylessError_concat_le_of_gap W enc c dec out c hq hδ
    (by simpa using hn) (b := b) (E := E) (by simpa using hgap)
    (by simpa using hdec) houter
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact h

-- The outer rate 1 − √δ leaves room for rounding the inner dimension.
-- Its exponent also absorbs the union bound's factor 4 per outer symbol.
private theorem eventually_slack {q : ℕ} {R r δ E : ℝ}
    (hR : 0 < R) (hr : R < r) (hδ : δ ∈ Ioo 0 1)
    (hrate : r * (1 - √δ) ^ 2 = R) (hb : 0 < E * δ / 2) :
    √δ ∈ Ioo 0 1 ∧ ∀ᶠ n : ℕ in atTop,
      0 < n ∧ R * n < (⌊r * n⌋₊ : ℝ) * (1 - √δ) ∧
      logb q 4 / n < E * √δ / 2 - E * δ / 2 := by
  let a := √δ
  let b := E * δ / 2
  have ha : a ∈ Ioo 0 1 := ⟨sqrt_pos.mpr hδ.1, by
    rw [show a = √δ from rfl, sqrt_lt' zero_lt_one, one_pow]
    exact hδ.2⟩
  have hda : δ < a := by nlinarith only [sq_sqrt hδ.1.le, ha.1, ha.2]
  have hE : 0 < E := by
    apply pos_of_mul_pos_left _ hδ.1.le
    linarith only [show 0 < E * δ / 2 from hb]
  have hgap : 0 < E * a / 2 - b :=
    sub_pos.mpr (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hda hE) (by norm_num))
  have hr0 := hR.trans hr
  have ha1 := sub_pos.mpr ha.2
  change r * (1 - a) ^ 2 = R at hrate
  have hslack : 0 < r * (1 - a) - R := by
    linarith only [hrate, mul_pos hr0 (mul_pos ha1 ha.1)]
  refine ⟨ha, ?_⟩
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := logb q 4)).div_atTop ht
  filter_upwards [ht.eventually_gt_atTop ((1 - a) / (r * (1 - a) - R)),
    hl.eventually (gt_mem_nhds hgap), eventually_gt_atTop 0] with n h₁ h₂ hn
  let k := ⌊r * n⌋₊
  have hkr : R * n < (k : ℝ) * (1 - a) := by
    linarith only [(div_lt_iff₀ hslack).mp h₁,
      mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (r * n)) ha1]
  exact ⟨hn, hkr, h₂⟩

/-- Original rate and reliability result toward [Roth2006], Theorem 12.7, p. 381.
For each positive rate below symmetric-channel capacity, every sufficiently large
inner length admits a linear concatenated code of at least that rate. The maximum
in (12.15) gives a positive exponent uniformly over transmitted words. At zero
crossover we use the finite exponent convention of `qaryInnerExponent`. Neither
construction nor decoding time is bounded here. -/
theorem eventually_exists_concat_rate_error (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {R : ℝ} (hp : p ∈ Icc 0 1) (hp' : p < 1 - 1 / (Fintype.card F : ℝ))
    (hR : 0 < R) (hC : R < 1 - qaryEntropy (Fintype.card F) p / log (Fintype.card F)) :
    let q := Fintype.card F
    ∃ b : ℝ, 0 < b ∧ IsGreatest ((fun s => qaryInnerExponent q p s * (1 - √(R / s)) ^ 2 / 2)
      '' Icc R (1 - qaryEntropy q p / log q)) b ∧
      ∀ᶠ n : ℕ in atTop, ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
        (_ : Algebra F K) (enc : K →ₗ[F] (Fin n → F)) (dec : (Fin n → F) → K)
        (N m : ℕ) (loc : Fin N → K),
        0 < N ∧ 0 < m ∧ m ≤ N ∧ Function.Injective loc ∧ (∀ i, loc i ≠ 0) ∧
        Function.Injective enc ∧ BitString.IsNearestDecoder enc dec ∧
        R * (n * N : ℝ) ≤ finrank F (linearConcatCode (fun _ => enc) (reedSolomon loc m)) ∧
        ∀ c ∈ reedSolomon loc m,
          memorylessError (qarySymmetric hp) (concat enc c) (decodeRSBlocks loc m dec) c ≤
            (q : ℝ) ^ (-(n : ℝ) * N * b) := by
  classical
  intro q
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨r, hr, hδ, hrate, hb, hmax⟩ := exists_max_concatExponent hq ⟨hp.1, hp'⟩ hR hC
  let δ := (1 - √(R / r)) ^ 2
  let a := √δ
  let E := qaryInnerExponent q p r
  let b := E * δ / 2
  change δ ∈ Ioo 0 1 at hδ
  change 0 < b at hb
  refine ⟨b, hb, ⟨⟨r, ⟨hr.1.le, hr.2.le⟩, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hmax hs
  obtain ⟨ha, hslack⟩ := eventually_slack (q := q) hR hr.1 hδ hrate hb
  have hr0 := hR.trans hr.1
  have ha1 := sub_pos.mpr ha.2
  filter_upwards [hslack] with n h
  obtain ⟨hn, hkr, h₂⟩ := h
  let k := ⌊r * n⌋₊
  have hk : (k : ℝ) ≤ r * n := Nat.floor_le (by positivity)
  have hk0 : 0 < k := by
    exact_mod_cast pos_of_mul_pos_left (lt_trans (by positivity) hkr) ha1.le
  let : NeZero k := ⟨hk0.ne'⟩
  let : Fact (ringChar F).Prime := ⟨CharP.prime_ringChar F⟩
  let K := FiniteField.Extension F (ringChar F) k
  let := Fintype.ofFinite K
  have hK : finrank F K = k := FiniteField.finrank_extension F (ringChar F) k
  let e : K ≃ₗ[F] (Fin k → F) := LinearEquiv.ofFinrankEq _ _ (hK.trans (finrank_fin_fun F).symm)
  obtain ⟨A, hA, err⟩ := exists_linear_qarySymmetric_error_le F hp hp' hr.2 hk
  let enc := A.comp e.toLinearMap
  have hi : Function.Injective enc := hA.comp e.injective
  obtain ⟨dec, hd⟩ := BitString.exists_isNearestDecoder enc
  have hDe : BitString.IsNearestDecoder A (e ∘ dec) := fun y x => by
    simpa only [enc, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      e.apply_symm_apply, Function.comp_apply]
      using hd y (e.symm x)
  have herr (x : K) : memorylessError (qarySymmetric hp) (enc x) dec x ≤
      (q : ℝ) ^ (-(n : ℝ) * E) := by
    simpa only [memorylessError, Function.comp_apply, ne_eq, e.injective.eq_iff, enc, q, E,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      using err _ hDe (e x)
  let N := Fintype.card Kˣ
  have hN : 0 < N := Fintype.card_pos
  let loc := fun i : Fin N => (((Fintype.equivFin Kˣ).symm i : Kˣ) : K)
  have hloc : Function.Injective loc :=
    Units.val_injective.comp (Fintype.equivFin Kˣ).symm.injective
  have hne (i : Fin N) : loc i ≠ 0 := Units.ne_zero _
  let m := ⌈(1 - a) * N⌉₊
  have hm : m ≤ N := Nat.ceil_le.mpr
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self _ ha.1.le))
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, enc, dec, N, m, loc,
    hN, Nat.ceil_pos.mpr (mul_pos ha1 (by positivity)), hm, hloc, hne, hi, hd, ?_,
    fun c hc => memorylessError_decodeRSBlocks_le hloc hne
      (by exact_mod_cast (show 1 < q from hq) : (1 : ℝ) < q) (E := E)
      ⟨ha.1.le, ha.2.le⟩ le_rfl hn (qarySymmetric hp) enc dec c hc
      (fun _ => (herr _).trans (le_mul_of_one_le_left (by positivity) (by norm_num))) h₂.le⟩
  rw [finrank_linearConcatCode (fun _ => hi), hK,
    finrank_reedSolomon hloc (by rwa [Fintype.card_fin]), Nat.cast_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hkr.le (Nat.cast_nonneg N)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)

end Cslib.Code
