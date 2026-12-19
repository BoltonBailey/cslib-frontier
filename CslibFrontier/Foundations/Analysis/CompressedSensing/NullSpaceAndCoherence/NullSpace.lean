/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Null-Space Property, Robust NSP, RIP, and Basis Pursuit Recovery

Exact and robust Null-Space Properties (`HasNullSpaceProperty`, `HasL1RobustNSP`, `HasRobustNSP`),
Restricted Isometry Property (`HasRIP`), Basis Pursuit specifications (`IsBasisPursuitSol`,
`IsNoisyBasisPursuitSol`), the Cohen–Dahmen–DeVore equivalence
(`hasNullSpaceProperty_iff_basisPursuit_unique`), and instance-optimal stable/noisy `ℓ₁` and `ℓ₂`
recovery bounds ([CohenDahmenDeVore2009], [FoucartRauhut2013]).

## References

* [CohenDahmenDeVore2009]
* [FoucartRauhut2013]
-/

assert_not_exists Complex

public section

namespace Cslib.CompressedSensing

open Finset
open scoped BigOperators

/-- `xHat` solves equality-constrained Basis Pursuit `min ‖z‖₁` subject to `A z = y`. -/
@[expose] def IsBasisPursuitSol {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (y : Fin m → ℝ) (xHat : Fin N → ℝ) : Prop :=
  A.mulVec xHat = y ∧ ∀ z : Fin N → ℝ, A.mulVec z = y → l1Norm xHat ≤ l1Norm z

/-- `xHat` solves quadratically constrained Basis Pursuit `min ‖z‖₁` subject to
`‖A z - y‖₂ ≤ ε`. -/
@[expose] def IsNoisyBasisPursuitSol {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (y : Fin m → ℝ) (ε : ℝ) (xHat : Fin N → ℝ) : Prop :=
  l2Norm (A.mulVec xHat - y) ≤ ε ∧
    ∀ z : Fin N → ℝ, l2Norm (A.mulVec z - y) ≤ ε → l1Norm xHat ≤ l1Norm z

/-- Exact `s`-sparse **Null-Space Property** (NSP) ([CohenDahmenDeVore2009],
[FoucartRauhut2013]). -/
@[expose] def HasNullSpaceProperty {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) (s : ℕ) : Prop :=
  ∀ v : Fin N → ℝ, A.mulVec v = 0 → v ≠ 0 →
    ∀ S : Finset (Fin N), S.card ≤ s →
      l1Norm (restrictSupport S v) < l1Norm (restrictSupport Sᶜ v)

/-- `ℓ₁`-robust Null-Space Property of order `s` with parameters `0 ≤ ρ < 1` and `0 ≤ τ`
([FoucartRauhut2013]). -/
@[expose] def HasL1RobustNSP {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (s : ℕ) (ρ τ : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ τ ∧
    ∀ v : Fin N → ℝ, ∀ S : Finset (Fin N), S.card ≤ s →
      l1Norm (restrictSupport S v) ≤
        ρ * l1Norm (restrictSupport Sᶜ v) + τ * l2Norm (A.mulVec v)

/-- `ℓ₂`-robust Null-Space Property of order `s` with parameters `0 ≤ ρ < 1` and `0 ≤ τ`
([FoucartRauhut2013]). -/
@[expose] def HasRobustNSP {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (s : ℕ) (ρ τ : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ τ ∧
    ∀ v : Fin N → ℝ, ∀ S : Finset (Fin N), S.card ≤ s →
      l2Norm (restrictSupport S v) ≤
        ρ / Real.sqrt s * l1Norm (restrictSupport Sᶜ v) + τ * l2Norm (A.mulVec v)

/-- Restricted Isometry Property (RIP) of order `s` with constant `δ ≥ 0`
([FoucartRauhut2013]). -/
@[expose] def HasRIP {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) (s : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ x : Fin N → ℝ, IsSparse s x →
    (1 - δ) * l2NormSq x ≤ l2NormSq (A.mulVec x) ∧
      l2NormSq (A.mulVec x) ≤ (1 + δ) * l2NormSq x

private lemma l2Norm_mulVec_sub_le_two_mul {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    {x xHat : Fin N → ℝ} {y : Fin m → ℝ} {ε : ℝ}
    (hx : l2Norm (A.mulVec x - y) ≤ ε) (hxh : l2Norm (A.mulVec xHat - y) ≤ ε) :
    l2Norm (A.mulVec (xHat - x)) ≤ 2 * ε := by
  have hrew : A.mulVec (xHat - x) = (A.mulVec xHat - y) - (A.mulVec x - y) := by
    rw [Matrix.mulVec_sub]
    abel
  rw [hrew]
  linarith [l2Norm_sub_le_add (A.mulVec xHat - y) (A.mulVec x - y)]

private lemma l1Norm_restrictSupport_le_sqrt_card_mul_l2Norm {N : ℕ} (S : Finset (Fin N))
    (x : Fin N → ℝ) :
    l1Norm (restrictSupport S x) ≤ Real.sqrt S.card * l2Norm (restrictSupport S x) := by
  have h := abs_sum_mul_le_sqrt S (fun _ => (1 : ℝ)) (fun j => |x j|)
  rw [l1Norm_restrictSupport_eq, l2Norm, l2NormSq_restrictSupport_eq]
  exact (le_abs_self _).trans (by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] using h)

private lemma cone_ineq_of_l1Norm_le {N : ℕ} {x xHat : Fin N → ℝ} (S : Finset (Fin N))
    (hle : l1Norm xHat ≤ l1Norm x) :
    l1Norm (restrictSupport Sᶜ (xHat - x)) ≤
      l1Norm (restrictSupport S (xHat - x)) + 2 * l1Norm (restrictSupport Sᶜ x) := by
  have h1 : ∑ j ∈ S, (|x j| - |(xHat - x) j|) ≤ ∑ j ∈ S, |xHat j| :=
    Finset.sum_le_sum fun j _ => by
      simp only [Pi.sub_apply]
      linarith [abs_sub_abs_le_abs_sub (x j) (xHat j), abs_sub_comm (x j) (xHat j)]
  have h2 : ∑ j ∈ Sᶜ, (|(xHat - x) j| - |x j|) ≤ ∑ j ∈ Sᶜ, |xHat j| :=
    Finset.sum_le_sum fun j _ => by
      simp only [Pi.sub_apply]
      linarith [abs_sub (xHat j) (x j)]
  simp only [Finset.sum_sub_distrib] at h1 h2
  simp only [l1Norm_restrictSupport_eq]
  simp only [l1Norm] at hle
  linarith [Finset.sum_add_sum_compl S (fun j => |x j|),
    Finset.sum_add_sum_compl S (fun j => |xHat j|)]

/-- **Cohen–Dahmen–DeVore Null-Space Property equivalence** ([CohenDahmenDeVore2009],
[FoucartRauhut2013]): `HasNullSpaceProperty A s` holds if and only if every `s`-sparse vector `x`
is the unique equality-constrained Basis Pursuit solution for `y = A x`. -/
theorem hasNullSpaceProperty_iff_basisPursuit_unique {m N s : ℕ}
    (A : Matrix (Fin m) (Fin N) ℝ) :
    HasNullSpaceProperty A s ↔
      ∀ x : Fin N → ℝ, IsSparse s x →
        IsBasisPursuitSol A (A.mulVec x) x ∧
          ∀ xHat : Fin N → ℝ, IsBasisPursuitSol A (A.mulVec x) xHat → xHat = x := by
  constructor
  · intro hnsp x ⟨S, hS, h0⟩
    have hstrict : ∀ z : Fin N → ℝ, A.mulVec z = A.mulVec x → z ≠ x → l1Norm x < l1Norm z := by
      intro z hz hne
      have hlt := hnsp (z - x) (by simp only [Matrix.mulVec_sub, hz, sub_self])
        (sub_ne_zero.mpr hne) S hS
      have hxc : l1Norm (restrictSupport Sᶜ x) = 0 := by
        rw [l1Norm_restrictSupport_eq]
        exact Finset.sum_eq_zero fun j hj => by simp only [h0 j (Finset.mem_compl.mp hj), abs_zero]
      exact lt_of_not_ge fun hle => by linarith [cone_ineq_of_l1Norm_le S hle]
    refine ⟨⟨rfl, fun z hz => (eq_or_ne z x).elim (· ▸ le_rfl) fun hne => (hstrict z hz hne).le⟩,
      fun xHat ⟨hAx, hmin⟩ => by_contra fun hne => by linarith [hstrict xHat hAx hne, hmin x rfl]⟩
  · intro huniq v hv0 hvne S hS
    set x := restrictSupport S v
    set z := -restrictSupport Sᶜ v
    have hdiff : x - z = v := by
      funext j
      by_cases hj : j ∈ S <;> simp [x, z, restrictSupport, hj]
    have hAz : A.mulVec z = A.mulVec x :=
      (sub_eq_zero.mp (by rw [← Matrix.mulVec_sub, hdiff, hv0])).symm
    have hzx : z ≠ x := fun heq => hvne (by rw [← hdiff, heq, sub_self])
    obtain ⟨⟨_, hx_min⟩, hx_uniq⟩ := huniq x
      ⟨S, hS, fun j hj => by simp only [x, restrictSupport, hj, ↓reduceIte]⟩
    have hlt : l1Norm x < l1Norm z := lt_of_not_ge fun hle =>
      hzx (hx_uniq z ⟨hAz, fun w hw => hle.trans (hx_min w hw)⟩)
    simpa only [x, z, l1Norm_neg] using hlt

/-- Every `ℓ₁`-robust Null-Space Property implies the exact Null-Space Property
([FoucartRauhut2013]). -/
theorem HasL1RobustNSP.toNullSpaceProperty {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    {ρ τ : ℝ} (hnsp : HasL1RobustNSP A s ρ τ) :
    HasNullSpaceProperty A s := by
  obtain ⟨_, hρ1, _, hbound⟩ := hnsp
  intro v hv0 hvne S hS
  have h1 := hbound v S hS
  rw [hv0, (l2Norm_eq_zero_iff 0).mpr rfl, mul_zero, add_zero] at h1
  have hpos : 0 < l1Norm (restrictSupport Sᶜ v) := lt_of_not_ge fun hle => by
    have hc0 : l1Norm (restrictSupport Sᶜ v) = 0 := le_antisymm hle (l1Norm_nonneg _)
    have hs0 : l1Norm (restrictSupport S v) = 0 := by
      rw [hc0, mul_zero] at h1
      linarith [l1Norm_nonneg (restrictSupport S v)]
    exact hvne ((l1Norm_eq_zero_iff v).mp (by rw [← l1Norm_split S v, hs0, hc0, add_zero]))
  nlinarith

/-- **Instance-optimal stable and noisy `ℓ₁` recovery under `HasL1RobustNSP`**
([FoucartRauhut2013]). -/
theorem HasL1RobustNSP.noisy_recovery_l1 {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    {ρ τ ε : ℝ} (hnsp : HasL1RobustNSP A s ρ τ) {x xHat : Fin N → ℝ} {y : Fin m → ℝ}
    (hx : l2Norm (A.mulVec x - y) ≤ ε) (hsol : IsNoisyBasisPursuitSol A y ε xHat) :
    l1Norm (xHat - x) ≤
      2 * (1 + ρ) / (1 - ρ) * bestSparseErrL1 s x + 4 * τ / (1 - ρ) * ε := by
  obtain ⟨hρ0, hρ1, hτ0, hbound⟩ := hnsp
  set v := xHat - x
  set T := topSupport s x
  obtain ⟨hTcard, _, hTerr, _⟩ := topSupport_spec s x
  have hcone : l1Norm (restrictSupport Tᶜ v) ≤
      l1Norm (restrictSupport T v) + 2 * bestSparseErrL1 s x :=
    hTerr ▸ cone_ineq_of_l1Norm_le T (hsol.2 x hx)
  have hTv : l1Norm (restrictSupport T v) ≤ ρ * l1Norm (restrictSupport Tᶜ v) + 2 * τ * ε := by
    have hb := hbound v T (hTcard ▸ Nat.min_le_left s N)
    have hmul := mul_le_mul_of_nonneg_left (l2Norm_mulVec_sub_le_two_mul A hx hsol.1) hτ0
    linarith
  have h1mρ : 0 < 1 - ρ := by linarith
  have hstep := mul_le_mul_of_nonneg_left
    ((le_div_iff₀ h1mρ).mpr (by linarith) :
      l1Norm (restrictSupport Tᶜ v) ≤ (2 * bestSparseErrL1 s x + 2 * τ * ε) / (1 - ρ))
    (by linarith : 0 ≤ 1 + ρ)
  have halg : (1 + ρ) * ((2 * bestSparseErrL1 s x + 2 * τ * ε) / (1 - ρ)) + 2 * τ * ε =
      2 * (1 + ρ) / (1 - ρ) * bestSparseErrL1 s x + 4 * τ / (1 - ρ) * ε := by
    field_simp [h1mρ.ne']
    ring
  linarith [l1Norm_split T v]

/-- Every `ℓ₂`-robust NSP implies `ℓ₁`-robust NSP with stability parameter `τ √s`
([FoucartRauhut2013]). -/
theorem HasRobustNSP.toL1RobustNSP {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {ρ τ : ℝ}
    (hnsp : HasRobustNSP A s ρ τ) :
    HasL1RobustNSP A s ρ (τ * Real.sqrt s) := by
  obtain ⟨hρ0, hρ1, hτ0, hbound⟩ := hnsp
  refine ⟨hρ0, hρ1, mul_nonneg hτ0 (Real.sqrt_nonneg _), fun v S hS => ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hS), l1Norm_restrictSupport_eq, Finset.sum_empty]
    exact add_nonneg (mul_nonneg hρ0 (l1Norm_nonneg _))
      (mul_nonneg (mul_nonneg hτ0 (Real.sqrt_nonneg _)) (l2Norm_nonneg _))
  · have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)
    have hmul1 := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (by exact_mod_cast hS : (S.card : ℝ) ≤ s))
      (l2Norm_nonneg (restrictSupport S v))
    have hmul2 := mul_le_mul_of_nonneg_left (hbound v S hS) hsqrt_pos.le
    have halg : Real.sqrt s * (ρ / Real.sqrt s * l1Norm (restrictSupport Sᶜ v) +
        τ * l2Norm (A.mulVec v)) =
        ρ * l1Norm (restrictSupport Sᶜ v) + (τ * Real.sqrt s) * l2Norm (A.mulVec v) := by
      field_simp [hsqrt_pos.ne']
    linarith [l1Norm_restrictSupport_le_sqrt_card_mul_l2Norm S v]

/-- **Stable and noisy `ℓ₁` recovery under `HasRobustNSP`** ([FoucartRauhut2013]). -/
theorem HasRobustNSP.noisy_recovery_l1 {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    {ρ τ ε : ℝ} (hnsp : HasRobustNSP A s ρ τ) {x xHat : Fin N → ℝ} {y : Fin m → ℝ}
    (hx : l2Norm (A.mulVec x - y) ≤ ε) (hsol : IsNoisyBasisPursuitSol A y ε xHat) :
    l1Norm (xHat - x) ≤
      2 * (1 + ρ) / (1 - ρ) * bestSparseErrL1 s x +
        4 * τ * Real.sqrt s / (1 - ρ) * ε := by
  have h := hnsp.toL1RobustNSP.noisy_recovery_l1 hx hsol
  linarith [show 4 * (τ * Real.sqrt s) / (1 - ρ) * ε = 4 * τ * Real.sqrt s / (1 - ρ) * ε by ring]

/-- **Instance-optimal `ℓ₁/ℓ₂` stable and noisy `ℓ₂` recovery under `HasRobustNSP`**, for
`s ≥ 1` ([CohenDahmenDeVore2009], [FoucartRauhut2013]). -/
theorem HasRobustNSP.noisy_recovery_l2 {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    {ρ τ ε : ℝ} (hs : 1 ≤ s) (hnsp : HasRobustNSP A s ρ τ) {x xHat : Fin N → ℝ} {y : Fin m → ℝ}
    (hx : l2Norm (A.mulVec x - y) ≤ ε) (hsol : IsNoisyBasisPursuitSol A y ε xHat) :
    l2Norm (xHat - x) ≤
      (1 + 2 * ρ) * (1 + ρ) / ((1 - ρ) * Real.sqrt s) * bestSparseErrL1 s x +
        2 * (2 + ρ) / (1 - ρ) * τ * ε := by
  have hl1 := hnsp.noisy_recovery_l1 hx hsol
  obtain ⟨hρ0, hρ1, hτ0, hbound⟩ := hnsp
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)
  have h1mρ : 0 < 1 - ρ := by linarith
  set v := xHat - x
  set T := topSupport s v
  have htri : l2Norm v ≤ l2Norm (restrictSupport T v) + l2Norm (restrictSupport Tᶜ v) := by
    have hv : restrictSupport T v + restrictSupport Tᶜ v = v := by
      funext j
      by_cases hj : j ∈ T <;> simp [restrictSupport, hj]
    simpa only [hv] using l2Norm_add_le (restrictSupport T v) (restrictSupport Tᶜ v)
  have hhead := hbound v T ((topSupport_spec s v).1 ▸ Nat.min_le_left s N)
  have h2 := mul_le_mul_of_nonneg_left (l1Norm_restrictSupport_le Tᶜ v)
    (div_nonneg hρ0 hsqrt_pos.le)
  have h3 := mul_le_mul_of_nonneg_left (l2Norm_mulVec_sub_le_two_mul A hx hsol.1) hτ0
  have htail := l2Norm_compl_topSupport_le hs v
  have hsub := mul_le_mul_of_nonneg_left hl1 (by positivity : 0 ≤ (1 + 2 * ρ) / (2 * Real.sqrt s))
  have halg1 : ρ / Real.sqrt s * l1Norm v + l1Norm v / (2 * Real.sqrt s) =
      (1 + 2 * ρ) / (2 * Real.sqrt s) * l1Norm v := by
    field_simp [hsqrt_pos.ne']
    ring
  have halg2 : (1 + 2 * ρ) / (2 * Real.sqrt s) *
        (2 * (1 + ρ) / (1 - ρ) * bestSparseErrL1 s x +
          4 * τ * Real.sqrt s / (1 - ρ) * ε) + 2 * τ * ε =
      (1 + 2 * ρ) * (1 + ρ) / ((1 - ρ) * Real.sqrt s) * bestSparseErrL1 s x +
        2 * (2 + ρ) / (1 - ρ) * τ * ε := by
    field_simp [hsqrt_pos.ne', h1mρ.ne']
    ring
  linarith

end Cslib.CompressedSensing
