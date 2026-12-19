/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Measurement.Restrict
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vector-Space Quantum Amplitude Amplification

This module formalizes Brassard–Høyer–Mosca–Tapp ([BrassardHoyerMoscaTapp2002], §2,
`arXiv:quant-ph/0005055v1`) amplitude amplification directly on an arbitrary vector
`ψ : EuclideanSpace ℂ κ` and outcome predicate `good : κ → Prop`, together with the
Boyer–Brassard–Høyer–Tapp ([BoyerBrassardHoyerTapp1998], §4, Lemmas 1–2,
`arXiv:quant-ph/9605034v1`) trigonometric averages for randomized iteration counts.

This shared geometric layer underlies both the matrix-unitary amplitude amplification and
estimation API in `CslibFrontier.Algorithms.Quantum.AmplitudeEstimation`, the fixed-budget unknown
search in `CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch`, and the amplified
QROM extractor probabilities in `CslibFrontier.Crypto.Quantum.QROM.ExtractAmplifyMeasure`.

**Scope:** All operators (`goodReflection`, `stateReflection`, `ampIterate`) are modeled as
abstract linear isometric equivalences on finite-dimensional `EuclideanSpace ℂ κ`; no gate-level
circuit synthesis or query-model oracle count is claimed here.

## Main definitions

* `Cslib.Quantum.goodReflection`: phase reflection `R_good = I - 2 P_good` flipping the sign on
  coordinates satisfying `good`.
* `Cslib.Quantum.stateReflection`: reflection `R_ψ = 2 |ψ⟩⟨ψ| / ‖ψ‖² - I` across `ℂ ∙ ψ`.
* `Cslib.Quantum.ampIterate`: one amplitude amplification iterate `Q = R_ψ ∘ R_good`.
* `Cslib.Quantum.ampAngle`: amplification angle `θ = arcsin (‖P_good ψ‖ / ‖ψ‖) ∈ [0, π/2]`.
* `Cslib.Quantum.ampAvgProb`: average success probability `(1/R) ∑_{k < R} Pr[Q^k ψ ∈ good]` for
  a uniformly random iteration count `k < R`.

## Main results

* `Cslib.Quantum.ampIterate_projOutcomes_good`, `Cslib.Quantum.ampIterate_projOutcomes_bad`:
  invariant-plane action of `Q` on `P_good ψ` and `P_{¬good} ψ` ([BrassardHoyerMoscaTapp2002], §2,
  Lemma 1).
* `Cslib.Quantum.ampIterate_pow_decomp`, `Cslib.Quantum.measureProb_ampIterate_pow`: exact `k`-step
  rotation and success probability `‖ψ‖² sin²((2k + 1) θ)` ([BrassardHoyerMoscaTapp2002], §2,
  eq. (8)).
* `Cslib.Quantum.two_mul_sin_mul_sum_cos`, `Cslib.Quantum.sum_sin_sq_div`,
  `Cslib.Quantum.le_sum_sin_sq`: cosine sum and average `sin²` lower bound
  ([BoyerBrassardHoyerTapp1998], §4, Lemmas 1–2).
* `Cslib.Quantum.avg_sin_sq_lower_bound`, `Cslib.Quantum.ampAvgProb_lower_bound`: universal
  randomized-round lower bound `(1/8) min(‖ψ‖², R² measureProb ψ good)` for all `R ≥ 1`.

## References

* [M. Boyer, G. Brassard, P. Høyer, A. Tapp, *Tight Bounds on Quantum
  Searching*][BoyerBrassardHoyerTapp1998], §4, Lemmas 1–2 (`arXiv:quant-ph/9605034v1`).
* [G. Brassard, P. Høyer, M. Mosca, A. Tapp, *Quantum Amplitude Amplification and
  Estimation*][BrassardHoyerMoscaTapp2002], §2 (`arXiv:quant-ph/0005055v1`).
-/

public section

namespace Cslib.Quantum

open Finset
open scoped BigOperators

section Geometry

variable {κ : Type*} [Fintype κ]

/-- Phase reflection `R_good = I - 2 P_good` flipping the sign on coordinates satisfying `good`. -/
@[expose] noncomputable def goodReflection (good : κ → Prop) [DecidablePred good] :
    EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ where
  toLinearEquiv :=
    { toFun := fun φ => WithLp.toLp 2 fun x => if good x then -φ.ofLp x else φ.ofLp x
      invFun := fun φ => WithLp.toLp 2 fun x => if good x then -φ.ofLp x else φ.ofLp x
      left_inv := fun φ => by
        ext x
        dsimp only
        split_ifs <;> simp
      right_inv := fun φ => by
        ext x
        dsimp only
        split_ifs <;> simp
      map_add' := fun φ₁ φ₂ => by
        ext x
        simp only [WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c φ => by
        ext x
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  norm_map' := fun φ => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun x _ => ?_
    change ‖if good x then -φ.ofLp x else φ.ofLp x‖ ^ 2 = ‖φ.ofLp x‖ ^ 2
    split_ifs <;> simp

/-- Coordinate evaluation of `goodReflection`. -/
@[simp, scoped grind =]
theorem goodReflection_apply (good : κ → Prop) [DecidablePred good]
    (φ : EuclideanSpace ℂ κ) (x : κ) :
    (goodReflection good φ).ofLp x = if good x then -φ.ofLp x else φ.ofLp x :=
  rfl

/-- `goodReflection` acts as `-1` on `projOutcomes good φ` and `+1` on
`projOutcomes (¬ good ·) φ`. -/
theorem goodReflection_projOutcomes (good : κ → Prop) [DecidablePred good]
    (φ : EuclideanSpace ℂ κ) :
    goodReflection good (projOutcomes good φ) = -projOutcomes good φ ∧
      goodReflection good (projOutcomes (fun x => ¬good x) φ) =
        projOutcomes (fun x => ¬good x) φ := by
  constructor <;>
    (ext x
     simp only [goodReflection_apply, projOutcomes_apply, WithLp.ofLp_neg, Pi.neg_apply]
     split_ifs <;> simp_all)

/-- State reflection `R_ψ = 2 |ψ⟩⟨ψ| / ‖ψ‖² - I` across the 1D subspace spanned by `ψ`. -/
@[expose] noncomputable def stateReflection (ψ : EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ :=
  (ℂ ∙ ψ).reflection

/-- Explicit inner-product formula for `stateReflection ψ`. -/
theorem stateReflection_span_eq (ψ φ : EuclideanSpace ℂ κ) :
    stateReflection ψ φ = ((2 : ℂ) * (inner ℂ ψ φ / ((‖ψ‖ ^ 2 : ℝ) : ℂ))) • ψ - φ := by
  rw [stateReflection, Submodule.reflection_apply, Submodule.starProjection_singleton]
  simp only [two_smul, mul_smul, div_eq_inv_mul]
  module

/-- One Brassard–Høyer–Mosca–Tapp amplitude amplification iterate `Q = R_ψ ∘ R_good`. -/
@[expose] noncomputable def ampIterate (ψ : EuclideanSpace ℂ κ)
    (good : κ → Prop) [DecidablePred good] :
    EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ :=
  (goodReflection good).trans (stateReflection ψ)

/-- Amplitude amplification angle `θ ∈ [0, π / 2]` with `sin θ = ‖P_good ψ‖ / ‖ψ‖`
(defined as `0` when `ψ = 0`). -/
@[expose] noncomputable def ampAngle (ψ : EuclideanSpace ℂ κ)
    (good : κ → Prop) [DecidablePred good] : ℝ :=
  if ψ = 0 then 0 else Real.arcsin (‖projOutcomes good ψ‖ / ‖ψ‖)

/-- `ampAngle` lies in `[0, π / 2]`. -/
theorem ampAngle_mem_Icc (ψ : EuclideanSpace ℂ κ) (good : κ → Prop) [DecidablePred good] :
    0 ≤ ampAngle ψ good ∧ ampAngle ψ good ≤ Real.pi / 2 := by
  unfold ampAngle
  split_ifs
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨Real.arcsin_nonneg.mpr (by positivity), Real.arcsin_le_pi_div_two _⟩

/-- `sin (ampAngle ψ good) = ‖projOutcomes good ψ‖ / ‖ψ‖` for nonzero `ψ`. -/
theorem sin_ampAngle {ψ : EuclideanSpace ℂ κ} (hψ : ψ ≠ 0)
    (good : κ → Prop) [DecidablePred good] :
    Real.sin (ampAngle ψ good) = ‖projOutcomes good ψ‖ / ‖ψ‖ := by
  simp only [ampAngle, hψ, ↓reduceIte]
  have hle : ‖projOutcomes good ψ‖ / ‖ψ‖ ≤ 1 :=
    (div_le_one (norm_pos_iff.mpr hψ)).mpr (norm_projOutcomes_le good ψ)
  have hnn : 0 ≤ ‖projOutcomes good ψ‖ / ‖ψ‖ :=
    div_nonneg (norm_nonneg (projOutcomes good ψ)) (norm_nonneg ψ)
  exact Real.sin_arcsin (by linarith) hle

/-- `cos (ampAngle ψ good) = ‖projOutcomes (¬ good ·) ψ‖ / ‖ψ‖` for nonzero `ψ`. -/
theorem cos_ampAngle {ψ : EuclideanSpace ℂ κ} (hψ : ψ ≠ 0)
    (good : κ → Prop) [DecidablePred good] :
    Real.cos (ampAngle ψ good) = ‖projOutcomes (fun x => ¬good x) ψ‖ / ‖ψ‖ := by
  have hpyth := norm_projOutcomes_sq_add_not good ψ
  have hcos_nonneg : 0 ≤ Real.cos (ampAngle ψ good) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(ampAngle_mem_Icc ψ good).1, Real.pi_pos],
      (ampAngle_mem_Icc ψ good).2⟩
  refine (sq_eq_sq₀ hcos_nonneg (by positivity)).mp ?_
  have hsc := Real.sin_sq_add_cos_sq (ampAngle ψ good)
  rw [sin_ampAngle hψ good] at hsc
  have hne : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hψ
  field_simp at hsc ⊢
  linarith

/-- **Invariant-plane action on `P_good ψ`** ([BrassardHoyerMoscaTapp2002], §2, Lemma 1):
with `a = ‖P_good ψ‖² / ‖ψ‖²`, `Q (P_good ψ) = (1 - 2a) P_good ψ - 2a P_{¬good} ψ`. -/
theorem ampIterate_projOutcomes_good (ψ : EuclideanSpace ℂ κ)
    (good : κ → Prop) [DecidablePred good] :
    let a := ‖projOutcomes good ψ‖ ^ 2 / ‖ψ‖ ^ 2
    ampIterate ψ good (projOutcomes good ψ) =
      ((1 - 2 * a : ℝ) : ℂ) • projOutcomes good ψ -
        ((2 * a : ℝ) : ℂ) • projOutcomes (fun x => ¬good x) ψ := by
  dsimp only
  set g := projOutcomes good ψ
  set b := projOutcomes (fun x => ¬good x) ψ
  have hψeq : ψ = g + b := (projOutcomes_add_projOutcomes_not good ψ).symm
  have hinner : inner ℂ ψ g = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    have h : inner ℂ ψ (projOutcomes good (projOutcomes good ψ)) = inner ℂ g g :=
      inner_projOutcomes_right good ψ (projOutcomes good ψ)
    rw [projOutcomes_idem] at h
    rw [h, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  change stateReflection ψ (goodReflection good g) = _
  rw [(goodReflection_projOutcomes good ψ).1, stateReflection_span_eq, inner_neg_right, hinner,
    sub_neg_eq_add]
  rw [show ((2 : ℂ) * (-((‖g‖ ^ 2 : ℝ) : ℂ) / ((‖ψ‖ ^ 2 : ℝ) : ℂ))) • ψ =
      ((2 : ℂ) * (-((‖g‖ ^ 2 : ℝ) : ℂ) / ((‖ψ‖ ^ 2 : ℝ) : ℂ))) • (g + b) by rw [hψeq]]
  ext x
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **Invariant-plane action on `P_{¬good} ψ`** ([BrassardHoyerMoscaTapp2002], §2, Lemma 1):
with `a = ‖P_good ψ‖² / ‖ψ‖²`, `Q (P_{¬good} ψ) = 2(1 - a) P_good ψ + (1 - 2a) P_{¬good} ψ`. -/
theorem ampIterate_projOutcomes_bad {ψ : EuclideanSpace ℂ κ} (hψ : ψ ≠ 0)
    (good : κ → Prop) [DecidablePred good] :
    let a := ‖projOutcomes good ψ‖ ^ 2 / ‖ψ‖ ^ 2
    ampIterate ψ good (projOutcomes (fun x => ¬good x) ψ) =
      ((2 * (1 - a) : ℝ) : ℂ) • projOutcomes good ψ +
        ((1 - 2 * a : ℝ) : ℂ) • projOutcomes (fun x => ¬good x) ψ := by
  dsimp only
  set g := projOutcomes good ψ
  set b := projOutcomes (fun x => ¬good x) ψ
  have hψeq : ψ = g + b := (projOutcomes_add_projOutcomes_not good ψ).symm
  have hpyth := norm_projOutcomes_sq_add_not good ψ
  have hinner : inner ℂ ψ b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    have h : inner ℂ ψ (projOutcomes (fun x => ¬good x) (projOutcomes (fun x => ¬good x) ψ)) =
        inner ℂ b b :=
      inner_projOutcomes_right (fun x => ¬good x) ψ (projOutcomes (fun x => ¬good x) ψ)
    rw [projOutcomes_idem] at h
    rw [h, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hb_div : ‖b‖ ^ 2 / ‖ψ‖ ^ 2 = 1 - ‖g‖ ^ 2 / ‖ψ‖ ^ 2 := by
    have hψn : (‖ψ‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ)
    field_simp
    linarith
  change stateReflection ψ (goodReflection good b) = _
  rw [(goodReflection_projOutcomes good ψ).2, stateReflection_span_eq, hinner,
    ← Complex.ofReal_div, hb_div]
  rw [show ((2 : ℂ) * ((1 - ‖g‖ ^ 2 / ‖ψ‖ ^ 2 : ℝ) : ℂ)) • ψ =
      ((2 : ℂ) * ((1 - ‖g‖ ^ 2 / ‖ψ‖ ^ 2 : ℝ) : ℂ)) • (g + b) by rw [hψeq]]
  ext x
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- When `P_good ψ = 0`, `ψ` is fixed by every power of `ampIterate ψ good`. -/
theorem ampIterate_pow_eq_of_good_eq_zero {ψ : EuclideanSpace ℂ κ}
    (good : κ → Prop) [DecidablePred good] (hg : projOutcomes good ψ = 0) (k : ℕ) :
    (ampIterate ψ good ^ k) ψ = ψ := by
  have hfix : ampIterate ψ good ψ = ψ := by
    have hb : projOutcomes (fun x => ¬good x) ψ = ψ := by
      simpa only [hg, zero_add] using projOutcomes_add_projOutcomes_not good ψ
    change stateReflection ψ (goodReflection good ψ) = ψ
    rw [← hb, (goodReflection_projOutcomes good ψ).2, hb, stateReflection]
    exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self ψ)
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change ampIterate ψ good ((ampIterate ψ good ^ k) ψ) = ψ
    rw [ih, hfix]

/-- When `P_{¬good} ψ = 0`, `Q^k ψ = (-1)^k • ψ`. -/
theorem ampIterate_pow_eq_of_bad_eq_zero {ψ : EuclideanSpace ℂ κ}
    (good : κ → Prop) [DecidablePred good] (hb : projOutcomes (fun x => ¬good x) ψ = 0) (k : ℕ) :
    (ampIterate ψ good ^ k) ψ = ((-1 : ℂ) ^ k) • ψ := by
  have hneg : ampIterate ψ good ψ = -ψ := by
    have hgψ : projOutcomes good ψ = ψ := by
      simpa only [hb, add_zero] using projOutcomes_add_projOutcomes_not good ψ
    change stateReflection ψ (goodReflection good ψ) = -ψ
    rw [← hgψ, (goodReflection_projOutcomes good ψ).1, hgψ, map_neg, stateReflection,
      Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self ψ)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change ampIterate ψ good ((ampIterate ψ good ^ k) ψ) = _
    rw [ih, map_smul, hneg, smul_neg, pow_succ, mul_smul, neg_one_smul, smul_neg]

/-- Exact 2D invariant-subspace rotation formula for `k` iterations of `ampIterate ψ good` when both
good and bad components are nonzero ([BrassardHoyerMoscaTapp2002], §2, eq. (8)). -/
theorem ampIterate_pow_decomp {ψ : EuclideanSpace ℂ κ}
    (good : κ → Prop) [DecidablePred good]
    (hg : projOutcomes good ψ ≠ 0) (hb : projOutcomes (fun x => ¬good x) ψ ≠ 0) (k : ℕ) :
    (ampIterate ψ good ^ k) ψ =
      (((Real.sin ((2 * k + 1) * ampAngle ψ good) * ‖ψ‖ / ‖projOutcomes good ψ‖ : ℝ) : ℂ)) •
          projOutcomes good ψ +
        (((Real.cos ((2 * k + 1) * ampAngle ψ good) * ‖ψ‖ /
            ‖projOutcomes (fun x => ¬good x) ψ‖ : ℝ) : ℂ)) •
          projOutcomes (fun x => ¬good x) ψ := by
  set g := projOutcomes good ψ
  set b := projOutcomes (fun x => ¬good x) ψ
  set θ := ampAngle ψ good
  have hψ : ψ ≠ 0 := fun h => hg (by simp [g, h])
  have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hψn : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hψ
  have hs : Real.sin θ = ‖g‖ / ‖ψ‖ := sin_ampAngle hψ good
  have hc : Real.cos θ = ‖b‖ / ‖ψ‖ := cos_ampAngle hψ good
  have hpyth := norm_projOutcomes_sq_add_not good ψ
  induction k with
  | zero =>
    change ψ = _
    have h1 : Real.sin ((2 * (0 : ℕ) + 1) * θ) * ‖ψ‖ / ‖g‖ = 1 := by
      simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, hs]
      field_simp
    have h2 : Real.cos ((2 * (0 : ℕ) + 1) * θ) * ‖ψ‖ / ‖b‖ = 1 := by
      simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, hc]
      field_simp
    rw [h1, h2, Complex.ofReal_one, one_smul, one_smul, projOutcomes_add_projOutcomes_not]
  | succ k ih =>
    rw [pow_succ']
    change ampIterate ψ good ((ampIterate ψ good ^ k) ψ) = _
    rw [ih, map_add, map_smul, map_smul, ampIterate_projOutcomes_good ψ good,
      ampIterate_projOutcomes_bad hψ good]
    have harg : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = (2 * k + 1) * θ + 2 * θ := by
      push_cast
      ring
    have hb_div : 1 - ‖g‖ ^ 2 / ‖ψ‖ ^ 2 = ‖b‖ ^ 2 / ‖ψ‖ ^ 2 := by
      field_simp
      linarith
    have hcos2 : Real.cos (2 * θ) = 1 - 2 * (‖g‖ ^ 2 / ‖ψ‖ ^ 2) := by
      rw [Real.cos_two_mul', hs, hc, div_pow, div_pow]
      field_simp
      linarith
    have hsin2 : Real.sin (2 * θ) = 2 * (‖g‖ * ‖b‖ / ‖ψ‖ ^ 2) := by
      rw [Real.sin_two_mul, hs, hc]
      ring
    have hcg : Real.sin ((2 * k + 1) * θ) * ‖ψ‖ / ‖g‖ * (1 - 2 * (‖g‖ ^ 2 / ‖ψ‖ ^ 2)) +
        Real.cos ((2 * k + 1) * θ) * ‖ψ‖ / ‖b‖ * (2 * (1 - ‖g‖ ^ 2 / ‖ψ‖ ^ 2)) =
        Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) * ‖ψ‖ / ‖g‖ := by
      rw [harg, Real.sin_add, hcos2, hsin2, hb_div]
      field_simp
    have hcb : -(Real.sin ((2 * k + 1) * θ) * ‖ψ‖ / ‖g‖ * (2 * (‖g‖ ^ 2 / ‖ψ‖ ^ 2))) +
        Real.cos ((2 * k + 1) * θ) * ‖ψ‖ / ‖b‖ * (1 - 2 * (‖g‖ ^ 2 / ‖ψ‖ ^ 2)) =
        Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) * ‖ψ‖ / ‖b‖ := by
      rw [harg, Real.cos_add, hcos2, hsin2]
      field_simp
      ring
    rw [← hcg, ← hcb]
    ext x
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

/-- **Exact Brassard–Høyer–Mosca–Tapp Amplitude Amplification Probability**:
after `k` iterations of `ampIterate ψ good` on any state `ψ`, measuring `good` succeeds with
probability `‖ψ‖² * sin²((2k + 1) * ampAngle ψ good)` ([BrassardHoyerMoscaTapp2002], §2,
eq. (8)). -/
theorem measureProb_ampIterate_pow (ψ : EuclideanSpace ℂ κ)
    (good : κ → Prop) [DecidablePred good] (k : ℕ) :
    measureProb ((ampIterate ψ good ^ k) ψ) (univ.filter good) =
      ‖ψ‖ ^ 2 * Real.sin ((2 * k + 1) * ampAngle ψ good) ^ 2 := by
  by_cases hψ : ψ = 0
  · subst hψ
    simp only [map_zero, measureProb, WithLp.ofLp_zero, Pi.zero_apply, norm_zero,
      zero_pow two_ne_zero, sum_const_zero, zero_mul]
  · by_cases hg : projOutcomes good ψ = 0
    · have hθ : ampAngle ψ good = 0 := by
        simp only [ampAngle, hψ, ↓reduceIte, hg, norm_zero, zero_div, Real.arcsin_zero]
      rw [ampIterate_pow_eq_of_good_eq_zero good hg k, ← norm_projOutcomes_sq, hg, hθ, norm_zero,
        zero_pow two_ne_zero, mul_zero, Real.sin_zero, zero_pow two_ne_zero, mul_zero]
    · by_cases hb : projOutcomes (fun x => ¬good x) ψ = 0
      · have hgψ : projOutcomes good ψ = ψ := by
          simpa only [hb, add_zero] using projOutcomes_add_projOutcomes_not good ψ
        have hθ : ampAngle ψ good = Real.pi / 2 := by
          simp only [ampAngle, hψ, ↓reduceIte, hgψ, div_self (norm_ne_zero_iff.mpr hψ),
            Real.arcsin_one]
        have hsin : Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2)) ^ 2 = 1 := by
          rw [show (2 * (k : ℝ) + 1) * (Real.pi / 2) = (k : ℝ) * Real.pi + Real.pi / 2 by ring,
            Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, ← sq_abs, abs_pow, abs_neg, abs_one,
            one_pow, one_pow]
        rw [ampIterate_pow_eq_of_bad_eq_zero good hb k, ← norm_projOutcomes_sq, map_smul, hgψ,
          norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hθ, hsin, mul_one]
      · have h0 : projOutcomes good (projOutcomes (fun x => ¬good x) ψ) = 0 := by
          ext x
          simp only [projOutcomes_apply, WithLp.ofLp_zero, Pi.zero_apply]
          split_ifs <;> simp
        rw [ampIterate_pow_decomp good hg hb k, ← norm_projOutcomes_sq, map_add, map_smul,
          map_smul, projOutcomes_idem, h0, smul_zero, add_zero, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs, div_pow, mul_pow,
          div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg))]
        ring

end Geometry

/-! ### Randomized Iteration Counts (`[BoyerBrassardHoyerTapp1998]`) -/

section RandomRounds

/-- **The cosine sum** of [Boyer, Brassard, Høyer, Tapp][BoyerBrassardHoyerTapp1998] (§4, Lemma 1
with `α = β`): `2 sin α ∑_{j < m} cos((2j + 1) α) = sin(2mα)`. -/
theorem two_mul_sin_mul_sum_cos (α : ℝ) (m : ℕ) :
    2 * Real.sin α * ∑ j ∈ range m, Real.cos ((2 * j + 1) * α) = Real.sin (2 * m * α) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih, Real.two_mul_sin_mul_cos]
    have h1 : α - (2 * m + 1) * α = -(2 * m * α) := by ring
    have h2 : α + (2 * m + 1) * α = 2 * ((m + 1 : ℕ) : ℝ) * α := by
      push_cast
      ring
    rw [h1, h2, Real.sin_neg]
    ring

private theorem sum_sin_sq_eq (θ : ℝ) (m : ℕ) :
    ∑ j ∈ range m, Real.sin ((2 * j + 1) * θ) ^ 2 =
      m / 2 - (∑ j ∈ range m, Real.cos ((2 * j + 1) * (2 * θ))) / 2 := by
  simp only [Real.sin_sq_eq_half_sub, mul_left_comm (2 : ℝ) _ θ, sum_sub_distrib, sum_const,
    card_range, nsmul_eq_mul, ← sum_div]
  ring

/-- **The average success probability of a random number of iterations** [Boyer, Brassard, Høyer,
Tapp][BoyerBrassardHoyerTapp1998] (§4, Lemma 2): for `j` uniform below `m`,
`(1/m) ∑_{j < m} sin²((2j + 1) θ) = 1/2 - sin(4mθ) / (4m sin 2θ)`. -/
theorem sum_sin_sq_div (θ : ℝ) {m : ℕ} (hm : 0 < m) (hθ : Real.sin (2 * θ) ≠ 0) :
    (∑ j ∈ range m, Real.sin ((2 * j + 1) * θ) ^ 2) / m =
      1 / 2 - Real.sin (4 * m * θ) / (4 * m * Real.sin (2 * θ)) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h4 : 4 * (m : ℝ) * θ = 2 * m * (2 * θ) := by ring
  rw [sum_sin_sq_eq, h4, ← two_mul_sin_mul_sum_cos]
  generalize ∑ j ∈ range m, Real.cos ((2 * j + 1) * (2 * θ)) = σ
  field_simp
  ring

/-- **A lower bound on the average success probability** [Boyer, Brassard, Høyer,
Tapp][BoyerBrassardHoyerTapp1998] (§4, Lemma 2): if `sin 2θ > 0`, then
`∑_{j < m} sin²((2j + 1) θ) ≥ m / 2 - 1 / (4 sin 2θ)`. -/
theorem le_sum_sin_sq (θ : ℝ) (m : ℕ) (hθ : 0 < Real.sin (2 * θ)) :
    m / 2 - 1 / (4 * Real.sin (2 * θ)) ≤ ∑ j ∈ range m, Real.sin ((2 * j + 1) * θ) ^ 2 := by
  have h := two_mul_sin_mul_sum_cos (2 * θ) m
  have h1 := Real.sin_le_one (2 * m * (2 * θ))
  rw [sum_sin_sq_eq, sub_le_sub_iff_left, div_le_div_iff₀ zero_lt_two (by positivity)]
  nlinarith

private theorem sum_odd_sq_bounds (R : ℕ) :
    (R : ℝ) ^ 3 ≤ ∑ k ∈ range R, (2 * (k : ℝ) + 1) ^ 2 ∧
      ∑ k ∈ range R, (2 * (k : ℝ) + 1) ^ 2 ≤ (4 / 3 : ℝ) * (R : ℝ) ^ 3 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ, Nat.cast_succ]
    exact ⟨by nlinarith [ih.1, Nat.cast_nonneg (α := ℝ) R],
      by nlinarith [ih.2, Nat.cast_nonneg (α := ℝ) R]⟩

private theorem mul_lt_pi_div_six_of_mul_sin_two_lt {α : ℝ} (h0 : 0 ≤ α) (hpi : α ≤ Real.pi / 4)
    {R : ℕ} (hbig : (R : ℝ) * Real.sin (2 * α) < 2 / 3) :
    (R : ℝ) * α < Real.pi / 6 := by
  have hlin : (2 / Real.pi) * (2 * α) ≤ Real.sin (2 * α) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg R)
  have h2 : (4 / Real.pi) * ((R : ℝ) * α) < 2 / 3 := by
    linarith [show (R : ℝ) * (2 / Real.pi * (2 * α)) = (4 / Real.pi) * ((R : ℝ) * α) by ring]
  have h3 := mul_lt_mul_of_pos_left h2 Real.pi_pos
  field_simp [Real.pi_ne_zero] at h3
  linarith

private theorem avg_sin_sq_small_angle {θ : ℝ} (hθ0 : 0 ≤ θ) (hhalf : θ ≤ Real.pi / 4)
    {R : ℕ} (hR : 1 ≤ R) (hbig : (R : ℝ) * Real.sin (2 * θ) < 2 / 3) :
    (1 / 8 : ℝ) * ((R : ℝ) ^ 2 * Real.sin θ ^ 2) ≤
      (R : ℝ)⁻¹ * ∑ k ∈ range R, Real.sin ((2 * k + 1) * θ) ^ 2 := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hRθ := mul_lt_pi_div_six_of_mul_sin_two_lt hθ0 hhalf hbig
  have hterm (k : ℕ) (hk : k ∈ range R) :
      ((2 / Real.pi) * (2 * (k : ℝ) + 1) * Real.sin θ) ^ 2 ≤
        Real.sin ((2 * k + 1) * θ) ^ 2 := by
    have hkR : (k : ℝ) + 1 ≤ R := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hk)
    have h1 := Real.mul_le_sin (by positivity : 0 ≤ (2 * (k : ℝ) + 1) * θ)
      (by nlinarith [Real.pi_pos])
    have h2 := mul_le_mul_of_nonneg_left (Real.sin_le hθ0)
      (by positivity : (0 : ℝ) ≤ 2 / Real.pi * (2 * (k : ℝ) + 1))
    have hsin0 := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
    exact pow_le_pow_left₀ (by positivity) ((h2.trans_eq (by ring)).trans h1) 2
  calc
    (1 / 8 : ℝ) * ((R : ℝ) ^ 2 * Real.sin θ ^ 2)
        ≤ (2 / Real.pi) ^ 2 * ((R : ℝ) ^ 2 * Real.sin θ ^ 2) := by
          gcongr
          rw [div_pow, le_div_iff₀ (by positivity)]
          nlinarith [Real.pi_pos, Real.pi_lt_four]
    _ = (R : ℝ)⁻¹ * ((2 / Real.pi) ^ 2 * Real.sin θ ^ 2 * (R : ℝ) ^ 3) := by field_simp
    _ ≤ (R : ℝ)⁻¹ * ((2 / Real.pi) ^ 2 * Real.sin θ ^ 2 * ∑ k ∈ range R, (2 * (k : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sum_odd_sq_bounds R).1 (by positivity)) (by positivity)
    _ = (R : ℝ)⁻¹ * ∑ k ∈ range R, ((2 / Real.pi) * (2 * (k : ℝ) + 1) * Real.sin θ) ^ 2 := by
        rw [mul_sum]
        exact congrArg _ (sum_congr rfl fun k _ => by ring)
    _ ≤ (R : ℝ)⁻¹ * ∑ k ∈ range R, Real.sin ((2 * k + 1) * θ) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)

private theorem avg_sin_sq_near_pi_div_two {θ : ℝ} (hhalf : Real.pi / 4 < θ)
    (hθpi : θ ≤ Real.pi / 2) {R : ℕ} (hR : 1 ≤ R) (hbig : (R : ℝ) * Real.sin (2 * θ) < 2 / 3) :
    (1 / 8 : ℝ) ≤ (R : ℝ)⁻¹ * ∑ k ∈ range R, Real.sin ((2 * k + 1) * θ) ^ 2 := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  set φ := Real.pi / 2 - θ with hφ
  have hRφ : (R : ℝ) * φ < 2 / 3 := by
    have hsin : Real.sin (2 * φ) = Real.sin (2 * θ) := by
      rw [show 2 * φ = Real.pi - 2 * θ by linarith, Real.sin_pi_sub]
    have hlt := mul_lt_pi_div_six_of_mul_sin_two_lt (by linarith) (by linarith) (hsin.symm ▸ hbig)
    linarith [Real.pi_lt_four]
  have hterm (k : ℕ) : 1 - ((2 * (k : ℝ) + 1) * φ) ^ 2 ≤ Real.sin ((2 * k + 1) * θ) ^ 2 := by
    rw [show (2 * (k : ℝ) + 1) * θ = (Real.pi / 2 - (2 * (k : ℝ) + 1) * φ) + (k : ℝ) * Real.pi by
          rw [hφ]
          ring,
      Real.sin_add_nat_mul_pi, mul_pow ((-1 : ℝ) ^ k), ← sq_abs ((-1 : ℝ) ^ k), abs_pow, abs_neg,
      abs_one, one_pow, one_pow, one_mul, Real.sin_pi_div_two_sub, Real.cos_sq']
    have hle : Real.sin ((2 * (k : ℝ) + 1) * φ) ^ 2 ≤ ((2 * (k : ℝ) + 1) * φ) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs ((2 * (k : ℝ) + 1) * φ)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    linarith
  have hsub : ∑ k ∈ range R, (1 - ((2 * (k : ℝ) + 1) * φ) ^ 2) =
      (R : ℝ) - φ ^ 2 * ∑ k ∈ range R, (2 * (k : ℝ) + 1) ^ 2 := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, mul_sum]
    exact congrArg _ (sum_congr rfl fun k _ => by ring)
  calc
    (1 / 8 : ℝ) ≤ 1 - (4 / 3 : ℝ) * ((R : ℝ) * φ) ^ 2 := by
        nlinarith [pow_le_pow_left₀ (mul_nonneg hRpos.le (by linarith : 0 ≤ φ)) hRφ.le 2]
    _ = (R : ℝ)⁻¹ * ((R : ℝ) - (4 / 3 : ℝ) * (R : ℝ) ^ 3 * φ ^ 2) := by field_simp
    _ ≤ (R : ℝ)⁻¹ * ∑ k ∈ range R, Real.sin ((2 * k + 1) * θ) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hup := mul_le_mul_of_nonneg_left (sum_odd_sq_bounds R).2 (sq_nonneg φ)
        exact (by linarith : _ ≤ _).trans (hsub ▸ sum_le_sum fun k _ => hterm k)

/-- **Universal Trigonometric Average Lower Bound**:
for every `θ ∈ [0, π / 2]` and `R ≥ 1`, the average of `sin²((2k + 1) θ)` over `k ∈ {0, ..., R-1}`
is at least `(1 / 8) * min 1 (R² * sin² θ)`. -/
theorem avg_sin_sq_lower_bound {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2)
    {R : ℕ} (hR : 1 ≤ R) :
    (1 / 8 : ℝ) * min 1 ((R : ℝ) ^ 2 * Real.sin θ ^ 2) ≤
      (R : ℝ)⁻¹ * ∑ k ∈ range R, Real.sin ((2 * k + 1) * θ) ^ 2 := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  by_cases hbig : (2 / 3 : ℝ) ≤ (R : ℝ) * Real.sin (2 * θ)
  · have hsin2 : 0 < Real.sin (2 * θ) := by nlinarith
    have h14 : (1 / 8 : ℝ) ≤ (R : ℝ)⁻¹ * ((R : ℝ) / 2 - 1 / (4 * Real.sin (2 * θ))) := by
      rw [show (R : ℝ)⁻¹ * ((R : ℝ) / 2 - 1 / (4 * Real.sin (2 * θ))) =
        1 / 2 - 1 / (4 * ((R : ℝ) * Real.sin (2 * θ))) by field_simp]
      have : (1 : ℝ) / (4 * ((R : ℝ) * Real.sin (2 * θ))) ≤ 3 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    exact ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq (mul_one _)).trans
      (h14.trans (mul_le_mul_of_nonneg_left (le_sum_sin_sq θ R hsin2) (by positivity)))
  · push Not at hbig
    by_cases hhalf : θ ≤ Real.pi / 4
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans
        (avg_sin_sq_small_angle hθ0 hhalf hR hbig)
    · push Not at hhalf
      exact ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq (mul_one _)).trans
        (avg_sin_sq_near_pi_div_two hhalf hθpi hR hbig)

variable {κ : Type*} [Fintype κ]

/-- Randomized-round amplitude amplification success probability: selects `k ∈ {0, ..., R - 1}`
uniformly at random, applies `k` iterates of `ampIterate ψ good`, and measures `good`. -/
@[expose] noncomputable def ampAvgProb (ψ : EuclideanSpace ℂ κ)
    (good : κ → Prop) [DecidablePred good] (R : ℕ) : ℝ :=
  if R = 0 then 0
  else (R : ℝ)⁻¹ * ∑ k ∈ range R, measureProb ((ampIterate ψ good ^ k) ψ) (univ.filter good)

/-- `ampAvgProb` at `R = 0` is `0`. -/
@[simp, scoped grind =]
theorem ampAvgProb_zero (ψ : EuclideanSpace ℂ κ) (good : κ → Prop) [DecidablePred good] :
    ampAvgProb ψ good 0 = 0 :=
  rfl

/-- `ampAvgProb` at `R = 1` equals the unamplified base measurement probability. -/
@[simp, scoped grind =]
theorem ampAvgProb_one (ψ : EuclideanSpace ℂ κ) (good : κ → Prop) [DecidablePred good] :
    ampAvgProb ψ good 1 = measureProb ψ (univ.filter good) := by
  simp only [ampAvgProb, one_ne_zero, ↓reduceIte, Nat.cast_one, inv_one, one_mul, range_one,
    sum_singleton, pow_zero]
  rfl

/-- `ampAvgProb` is always nonnegative. -/
theorem ampAvgProb_nonneg (ψ : EuclideanSpace ℂ κ) (good : κ → Prop) [DecidablePred good] (R : ℕ) :
    0 ≤ ampAvgProb ψ good R := by
  unfold ampAvgProb
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => measureProb_nonneg _ _)

/-- `ampAvgProb` is at most `‖ψ‖²`. -/
theorem ampAvgProb_le_norm_sq (ψ : EuclideanSpace ℂ κ) (good : κ → Prop) [DecidablePred good]
    (R : ℕ) :
    ampAvgProb ψ good R ≤ ‖ψ‖ ^ 2 := by
  unfold ampAvgProb
  split_ifs with hR
  · exact sq_nonneg _
  · have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR)
    calc
      (R : ℝ)⁻¹ * ∑ k ∈ range R, measureProb ((ampIterate ψ good ^ k) ψ) (univ.filter good)
          ≤ (R : ℝ)⁻¹ * ∑ _k ∈ range R, ‖ψ‖ ^ 2 := by
        gcongr with k _
        refine (measureProb_le_measureProb_univ _ _).trans_eq ?_
        rw [measureProb_univ, (ampIterate ψ good ^ k).norm_map]
      _ = ‖ψ‖ ^ 2 := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hRpos.ne', one_mul]

/-- Exact trigonometric average formula for `ampAvgProb`. -/
theorem ampAvgProb_eq_avg_sin_sq (ψ : EuclideanSpace ℂ κ) (good : κ → Prop) [DecidablePred good]
    {R : ℕ} (hR : R ≠ 0) :
    ampAvgProb ψ good R =
      ‖ψ‖ ^ 2 * ((R : ℝ)⁻¹ * ∑ k ∈ range R, Real.sin ((2 * k + 1) * ampAngle ψ good) ^ 2) := by
  simp only [ampAvgProb, hR, ↓reduceIte, measureProb_ampIterate_pow, ← mul_sum]
  ring

/-- **Universal Randomized-Round Amplitude Amplification Lower Bound**:
for any state `ψ : EuclideanSpace ℂ κ`, any outcome predicate `good`, and any budget `R ≥ 1`,
randomized `R`-round amplitude amplification achieves at least
`(1 / 8) * min ‖ψ‖² (R² * measureProb ψ (univ.filter good))`. -/
theorem ampAvgProb_lower_bound (ψ : EuclideanSpace ℂ κ) (good : κ → Prop) [DecidablePred good]
    {R : ℕ} (hR : 1 ≤ R) :
    (1 / 8 : ℝ) * min (‖ψ‖ ^ 2) ((R : ℝ) ^ 2 * measureProb ψ (univ.filter good)) ≤
      ampAvgProb ψ good R := by
  by_cases hψ : ψ = 0
  · subst hψ
    simp only [norm_zero, zero_pow two_ne_zero, measureProb, WithLp.ofLp_zero, Pi.zero_apply,
      sum_const_zero, mul_zero, min_self, ampAvgProb_nonneg]
  · rw [ampAvgProb_eq_avg_sin_sq ψ good (by omega)]
    have hθ := ampAngle_mem_Icc ψ good
    have hmul := mul_le_mul_of_nonneg_left (avg_sin_sq_lower_bound hθ.1 hθ.2 hR) (sq_nonneg ‖ψ‖)
    have hsin_sq : ‖ψ‖ ^ 2 * Real.sin (ampAngle ψ good) ^ 2 =
        measureProb ψ (univ.filter good) := by
      rw [sin_ampAngle hψ good, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ)), norm_projOutcomes_sq]
    have hmin :
        ‖ψ‖ ^ 2 * ((1 / 8 : ℝ) * min 1 ((R : ℝ) ^ 2 * Real.sin (ampAngle ψ good) ^ 2)) =
          (1 / 8 : ℝ) * min (‖ψ‖ ^ 2) ((R : ℝ) ^ 2 * measureProb ψ (univ.filter good)) := by
      rw [← mul_assoc, mul_comm (‖ψ‖ ^ 2) (1 / 8 : ℝ), mul_assoc,
        mul_min_of_nonneg _ _ (sq_nonneg ‖ψ‖), mul_one,
        show ‖ψ‖ ^ 2 * ((R : ℝ) ^ 2 * Real.sin (ampAngle ψ good) ^ 2) =
          (R : ℝ) ^ 2 * (‖ψ‖ ^ 2 * Real.sin (ampAngle ψ good) ^ 2) by ring, hsin_sq]
    exact hmin ▸ hmul

end RandomRounds

-- Concrete non-vacuity check: on the 16-state uniform superposition with one marked outcome,
-- base probability `1/16` boosts to `121/256` after 1 iteration and `1/32 ≤ ampAvgProb ≤ 1` at
-- `R = 2`.
private example :
    let ψ : EuclideanSpace ℂ (Fin 16) := WithLp.toLp 2 fun _ => ((1 / 4 : ℝ) : ℂ)
    let good : Fin 16 → Prop := (· = 0)
    measureProb ψ (univ.filter good) = 1 / 16 ∧
      measureProb ((ampIterate ψ good ^ 1) ψ) (univ.filter good) = 121 / 256 ∧
      (1 / 32 : ℝ) ≤ ampAvgProb ψ good 2 ∧ ampAvgProb ψ good 2 ≤ 1 := by
  intro ψ good
  have hnorm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [ψ, Complex.norm_real, Real.norm_eq_abs, sq_abs, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    nlinarith [norm_nonneg ψ]
  have hψ0 : ψ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    norm_num at hnorm
  have hbase : measureProb ψ (univ.filter good) = 1 / 16 := by
    have hfilt : univ.filter good = {(0 : Fin 16)} := by
      ext x
      simp [good]
    rw [hfilt, measureProb, sum_singleton]
    simp only [ψ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_num
  have hsin : Real.sin (ampAngle ψ good) = 1 / 4 := by
    rw [sin_ampAngle hψ0 good, hnorm, div_one]
    nlinarith [norm_projOutcomes_sq good ψ, hbase, norm_nonneg (projOutcomes good ψ)]
  have h1 : measureProb ((ampIterate ψ good ^ 1) ψ) (univ.filter good) = 121 / 256 := by
    rw [measureProb_ampIterate_pow, hnorm, one_pow, one_mul,
      show (2 * (1 : ℕ) + 1 : ℝ) * ampAngle ψ good = 3 * ampAngle ψ good by norm_num,
      Real.sin_three_mul, hsin]
    norm_num
  have hlb := ampAvgProb_lower_bound ψ good (R := 2) (by omega)
  rw [hnorm, one_pow, hbase, show (1 / 8 : ℝ) * min 1 ((2 : ℕ) ^ 2 * (1 / 16 : ℝ)) = 1 / 32 by
    norm_num] at hlb
  exact ⟨hbase, h1, hlb, (ampAvgProb_le_norm_sq ψ good 2).trans_eq (by rw [hnorm, one_pow])⟩

end Cslib.Quantum
