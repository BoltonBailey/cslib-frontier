/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.RGSW.Concrete
meta import CslibFrontier.Crypto.Computational.RLWE.RGSW

/-!
# Concrete Witnesses for Core RGSW External Product and Homomorphic CMux

External-module tests and multi-premise non-vacuity witnesses for
`CslibFrontier.Crypto.Computational.RLWE.RGSW` and
`CslibFrontier.Crypto.Computational.RLWE.RGSW.Concrete` (without `import all`):

1. **Concrete RGSW witness at `d = 4`, `b = 4`, `ℓ = 3`, `q = 2017`**
   (`2017 ≤ 2 ^ (3 * 4) = 4096` and `2 * 360 < 2017`): exercises `rgswEncrypt`,
   `isRGSW_rgswEncrypt`, `phase_rgswExternalProduct`, `abs_rgswExtNoise_le`, and
   `phase_rgswCMux_bool` on both selector bits (`false` and `true`) with manifestly nonzero
   external-product noise bounded by `2 * 3 * 4 * (2 ^ 4 - 1) * 1 = 360`.
2. **External defining-equation check**: exercises `rgswEncrypt_maskPart`,
   `rgswEncrypt_bodyPart`, `rgswExternalProduct_eq`, and `rgswCMux_eq` without `import all`.
3. **Concrete scaled CMux-tree decryption, finite-control transfers, and breaks**
   (`section Concrete`): exercises `rgswScaledDecryptCorrect_cmuxTree` at
   `d = 2, Q = 4096, p = 3, b = 6, ℓ = 2, k = 1` (`4096 ≤ 2 ^ (2 * 6)` and `Q % p = 1`),
   `rgsw_indistinguishableWithin_of_moduleLWEWith` parameterized over arbitrary
   `(secret, errMask, errBody, ε)` with `prepareControlProfile`,
   `not_rgsw_controlWithin_of_noiseless` and `advantage_rgswNoiselessParity_zero_one`
   (`3 / 4` at `d = 2, q = 4, b = 2, ℓ = 1` with `4 ≤ 2 ^ (1 * 2)`),
   `not_rgsw_indistinguishable_of_noiseless`, and
   `advantage_rgswSecretSearch_ge` (`3 ^ 4 = 81 < 512 = 8 ^ 3` at `d = 1, q = 8, b = 2, ℓ = 2`,
4. **Compiled `@[csimp]` materialization regressions**: `#guard` checks exercising chained
   `rgswExternalProduct` (`L = 7` at `d = 2, ℓ = 2` and `L = 8` at `d = 4, b = 4, ℓ = 3, q = 2017`),
   chained `rgswCMux` (`L = 10`), `rgswCMuxBatch`, multi-output reads (`List.ofFn`, `List.map`,
   `decide`), and boundary cases (`ℓ = 0`, `b = 0`, `d = 0`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto.RLWE
open scoped Matrix

/-- Concrete multi-premise non-vacuity witness at `d = 4`, `b = 4`, `ℓ = 3`, `q = 2017`
(`2017 ≤ 2 ^ (3 * 4)`): exercises `rgswEncrypt`, `phase_rgswExternalProduct`,
`abs_rgswExtNoise_le`, and `phase_rgswCMux_bool` for both `false` and `true` selector bits with
nonzero external-product noise bounded by `360`. -/
example :
    let s : Negacyclic (ZMod 2017) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let e₀ : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, 0, 0, -1]
    let e₁ : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![0, -1, 1, 0]
    let a₀ : Fin 3 → Negacyclic (ZMod 2017) 4 := fun _ => Negacyclic.ofCoeffs ![7, 13, 29, 41]
    let a₁ : Fin 3 → Negacyclic (ZMod 2017) 4 := fun _ => Negacyclic.ofCoeffs ![11, 19, 31, 53]
    let m : Negacyclic (ZMod 2017) 4 := Negacyclic.ofCoeffs ![2, 0, 1, 0]
    let C_m : RGSWCiphertext 4 2017 3 := rgswEncrypt 4 s m a₀ a₁ e₀ e₁
    let C_zero : RGSWCiphertext 4 2017 3 := rgswEncrypt 4 s 0 a₀ a₁ e₀ e₁
    let C_one : RGSWCiphertext 4 2017 3 := rgswEncrypt 4 s 1 a₀ a₁ e₀ e₁
    let ct₀ : Ciphertext 4 2017 :=
      ⟨Negacyclic.ofCoeffs ![3, 1, 4, 2],
       Negacyclic.ofCoeffs ![3, 1, 4, 2] * s + Negacyclic.ofCoeffs ![10, 20, 30, 40]⟩
    let ct₁ : Ciphertext 4 2017 :=
      ⟨Negacyclic.ofCoeffs ![5, 2, 1, 7],
       Negacyclic.ofCoeffs ![5, 2, 1, 7] * s + Negacyclic.ofCoeffs ![11, 22, 33, 44]⟩
    let e_prod := rgswExtNoise 4 3 ct₀ e₀ e₁
    let e_cmux := rgswExtNoise 4 3 (ct₁ - ct₀) e₀ e₁
    -- 1. External product multiplies phase by `m` with nonzero noise `≤ 360`.
    ((rgswExternalProduct 4 3 C_m ct₀).phase s = m * ct₀.phase s + castPoly e_prod ∧
      (∀ i : Fin 4, |e_prod.coeffs i| ≤ 360) ∧ e_prod ≠ 0) ∧
    -- 2. Boolean CMux selects `ct₀` when `bit = false` and `ct₁` when `bit = true`.
    ((rgswCMux 4 3 C_zero ct₀ ct₁).phase s = ct₀.phase s + castPoly e_cmux ∧
      (rgswCMux 4 3 C_one ct₀ ct₁).phase s = ct₁.phase s + castPoly e_cmux ∧
      (∀ i : Fin 4, |e_cmux.coeffs i| ≤ 360) ∧ e_cmux ≠ 0) := by
  intro s e₀ e₁ a₀ a₁ m C_m C_zero C_one ct₀ ct₁ e_prod e_cmux
  have he₀ : ∀ (j : Fin 3) (i : Fin 4), |(e₀ j).coeffs i| ≤ (1 : ℕ) := fun _ i => by
    fin_cases i <;> decide
  have he₁ : ∀ (j : Fin 3) (i : Fin 4), |(e₁ j).coeffs i| ≤ (1 : ℕ) := fun _ i => by
    fin_cases i <;> decide
  have hCm : IsRGSW 4 s m C_m e₀ e₁ := isRGSW_rgswEncrypt 4 s m a₀ a₁ e₀ e₁
  have hCzero : IsRGSW 4 s (if false then 1 else 0) C_zero e₀ e₁ := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using isRGSW_rgswEncrypt 4 s 0 a₀ a₁ e₀ e₁
  have hCone : IsRGSW 4 s (if true then 1 else 0) C_one e₀ e₁ := by
    simpa only [↓reduceIte] using isRGSW_rgswEncrypt 4 s 1 a₀ a₁ e₀ e₁
  refine ⟨⟨phase_rgswExternalProduct 4 3 (by decide) s m C_m e₀ e₁ hCm ct₀,
      fun i => (abs_rgswExtNoise_le 4 3 1 ct₀ e₀ e₁ he₀ he₁ i).trans (by decide), by decide⟩,
    ?_⟩
  obtain ⟨hph0, hbd⟩ := phase_rgswCMux_bool (d := 4) (q := 2017) 4 3 1 (by decide) s false
    C_zero e₀ e₁ hCzero he₀ he₁ ct₀ ct₁
  obtain ⟨hph1, _⟩ := phase_rgswCMux_bool (d := 4) (q := 2017) 4 3 1 (by decide) s true
    C_one e₀ e₁ hCone he₀ he₁ ct₀ ct₁
  exact ⟨by simpa only [Bool.false_eq_true, ↓reduceIte] using hph0,
    by simpa only [↓reduceIte] using hph1,
    fun i => (hbd i).trans (by decide), by decide⟩

/-- Exercise defining equation lemmas (`rgswEncrypt_maskPart`, `rgswEncrypt_bodyPart`,
`rgswExternalProduct_eq`, `rgswCMux_eq`) from an external module without `import all`. -/
example {d q ℓ : ℕ} (b : ℕ) (s m : Negacyclic (ZMod q) d)
    (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) (e₀ e₁ : Fin ℓ → Negacyclic ℤ d)
    (ct₀ ct₁ : Ciphertext d q) (j : Fin ℓ) :
    let C := rgswEncrypt b s m a₀ a₁ e₀ e₁
    (C.maskPart j).mask = a₀ j ∧ (C.bodyPart j).mask = a₁ j ∧
      (rgswExternalProduct b ℓ C ct₀).mask =
        (∑ k : Fin ℓ, castPoly (polyDecomp b ℓ ct₀.mask k) * (C.maskPart k).mask) +
          ∑ k : Fin ℓ, castPoly (polyDecomp b ℓ ct₀.body k) * (C.bodyPart k).mask ∧
      rgswCMux b ℓ C ct₀ ct₁ = ct₀ + rgswExternalProduct b ℓ C (ct₁ - ct₀) := by
  intro C
  refine ⟨?_, ?_, ?_, rgswCMux_eq b ℓ C ct₀ ct₁⟩
  · rw [rgswEncrypt_maskPart]
  · rw [rgswEncrypt_bodyPart]
  · rw [rgswExternalProduct_eq]

section Concrete

open Cslib.Crypto Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-- Concrete depth-`1` scaled CMux-tree modulus-switching witness with non-dividing modulus at
`d = 2, Q = 4096, p = 3, b = 6, ℓ = 2, B_rgsw = 1, B_M = 1, B_in = 1` (`4096 ≤ 2 ^ (2 * 6)`,
`4096 % 3 = 1`, and `2 * (3 * (1 + 504) + 1 * 1) = 3032 < 4096`). -/
example :
    (let s : Negacyclic (ZMod 4096) 2 := Negacyclic.ofCoeffs ![1, -1]
     let a₀ : Fin 2 → Negacyclic (ZMod 4096) 2 := fun _ => Negacyclic.ofCoeffs ![3, 7]
     let a₁ : Fin 2 → Negacyclic (ZMod 4096) 2 := fun _ => Negacyclic.ofCoeffs ![5, 11]
     let e₀ : Fin 1 → Fin 2 → Negacyclic ℤ 2 := fun _ _ => Negacyclic.ofCoeffs ![1, 0]
     let e₁ : Fin 1 → Fin 2 → Negacyclic ℤ 2 := fun _ _ => Negacyclic.ofCoeffs ![0, -1]
     let mInt : Fin 2 → Negacyclic ℤ 2 := fun j =>
       if j.val = 0 then Negacyclic.ofCoeffs ![1, 0] else Negacyclic.ofCoeffs ![0, 1]
     let eLeaf : Fin 2 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![1, -1]
     let cts : Fin 2 → Ciphertext 2 4096 := fun j =>
       ⟨Negacyclic.ofCoeffs ![2, 5],
        Negacyclic.ofCoeffs ![2, 5] * s +
          ((4096 / 3 : ℕ) : ZMod 4096) • castPoly (mInt j) + castPoly (eLeaf j)⟩
     let selF : Fin 1 → RGSWCiphertext 2 4096 2 := fun lvl =>
       rgswEncrypt 6 s 0 a₀ a₁ (e₀ lvl) (e₁ lvl)
     let selT : Fin 1 → RGSWCiphertext 2 4096 2 := fun lvl =>
       rgswEncrypt 6 s 1 a₀ a₁ (e₀ lvl) (e₁ lvl)
     (∀ i : Fin 2,
       ZMod.modulusSwitch 3 (((cmuxTree 6 2 1 selF cts).phase s).coeffs i) =
         ((mInt (BitString.equivFin 1 fun _ => false)).coeffs i : ZMod 3)) ∧
     (∀ i : Fin 2,
       ZMod.modulusSwitch 3 (((cmuxTree 6 2 1 selT cts).phase s).coeffs i) =
         ((mInt (BitString.equivFin 1 fun _ => true)).coeffs i : ZMod 3))) := by
  intro s a₀ a₁ e₀ e₁ mInt eLeaf cts selF selT
  have he₀ : ∀ lvl (j : Fin 2) (i : Fin 2), |(e₀ lvl j).coeffs i| ≤ (1 : ℕ) :=
    fun _ _ i => by fin_cases i <;> decide
  have he₁ : ∀ lvl (j : Fin 2) (i : Fin 2), |(e₁ lvl j).coeffs i| ≤ (1 : ℕ) :=
    fun _ _ i => by fin_cases i <;> decide
  have hm : ∀ (j : Fin 2) (i : Fin 2), |(mInt j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have heL : ∀ (j : Fin 2) (i : Fin 2), |(eLeaf j).coeffs i| ≤ (1 : ℕ) :=
    fun _ i => by fin_cases i <;> decide
  have hcts : ∀ j : Fin 2, (cts j).phase s =
      ((4096 / 3 : ℕ) : ZMod 4096) • castPoly (mInt j) + castPoly (eLeaf j) := by
    intro j
    simp [cts, Ciphertext.phase, add_assoc]
  have hselF : ∀ lvl : Fin 1,
      IsRGSW 6 s (if (fun _ : Fin 1 => false) lvl then 1 else 0) (selF lvl) (e₀ lvl) (e₁ lvl) :=
    fun lvl => by simpa using isRGSW_rgswEncrypt 6 s 0 a₀ a₁ (e₀ lvl) (e₁ lvl)
  have hselT : ∀ lvl : Fin 1,
      IsRGSW 6 s (if (fun _ : Fin 1 => true) lvl then 1 else 0) (selT lvl) (e₀ lvl) (e₁ lvl) :=
    fun lvl => by simpa using isRGSW_rgswEncrypt 6 s 1 a₀ a₁ (e₀ lvl) (e₁ lvl)
  exact ⟨fun i => rgswScaledDecryptCorrect_cmuxTree 6 2 1 1 1 1 (by decide) s (fun _ => false)
      selF e₀ e₁ hselF he₀ he₁ cts _ _ i (hcts (BitString.equivFin 1 fun _ => false))
      (hm (BitString.equivFin 1 fun _ => false) i) (heL (BitString.equivFin 1 fun _ => false) i)
      (by decide),
    fun i => rgswScaledDecryptCorrect_cmuxTree 6 2 1 1 1 1 (by decide) s (fun _ => true)
      selT e₀ e₁ hselT he₀ he₁ cts _ _ i (hcts (BitString.equivFin 1 fun _ => true))
      (hm (BitString.equivFin 1 fun _ => true) i) (heL (BitString.equivFin 1 fun _ => true) i)
      (by decide)⟩

/-- Concrete parameterized finite-control transfer at fixed `d = 2, q = 17, b = 3, ℓ = 2`
(`2 ^ (2 * 3) = 64 ≥ 17`) over arbitrary `(secret, errMask, errBody, ε)`: discharges the polytime
schedule premises via `ComputableInPolyTime.const`, tracks `prepareControlProfile`, and shows
that `ε 0 (prepareControlProfile kGlue sGlue c dPow B₀) < 1 / 2` yields `< 1` RGSW loss. -/
example (secret : (κ : ℕ) → PMF (Fin 1 → Fin 2 → ZMod 17))
    (errMask errBody : (κ : ℕ) → PMF (Fin 2 → Negacyclic (ZMod 17) 2))
    (ε : ℕ → ControlProfile → ℝ≥0) (B₀ : ControlProfile)
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ)
        (combineRGSWErrorLaw (errMask κ) (errBody κ)) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 2 * 2) (fun _ => 1) (fun _ => 2) (fun _ => 17)) ε) :
    ∃ kGlue sGlue c dPow : ℕ, 1 ≤ c ∧ 1 ≤ dPow ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (rgswEncodedEnsemble (fun _ => 2) (fun _ => 17) (fun _ => 3) (fun _ => 2)
            (fun k => polyLaw (secret k)) errMask errBody (fun _ => 0) κ) (W κ))
        (fun W κ => distinguishingGame
          (rgswEncodedEnsemble (fun _ => 2) (fun _ => 17) (fun _ => 3) (fun _ => 2)
            (fun k => polyLaw (secret k)) errMask errBody (fun _ => 1) κ) (W κ))
        WithinDistinguisherControl
        (fun κ B => 2 * ε κ (prepareControlProfile kGlue sGlue c dPow B)) ∧
      (ε 0 (prepareControlProfile kGlue sGlue c dPow B₀) < 1 / 2 →
        2 * ε 0 (prepareControlProfile kGlue sGlue c dPow B₀) < 1) := by
  have hq : ComputableInPolyTime (fun _ : ℕ => 17) encUnary encNat :=
    ComputableInPolyTime.const 17
  have hb : ComputableInPolyTime (fun _ : ℕ => 3) encUnary encNat :=
    ComputableInPolyTime.const 3
  have hℓ : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary :=
    ComputableInPolyTime.const 2
  have hm₀ : ComputableInPolyTime
      (fun _ : ℕ => polyResidues (0 : Negacyclic (ZMod 17) 2).coeffs) encUnary (encList encNat) :=
    ComputableInPolyTime.const _
  have hm₁ : ComputableInPolyTime
      (fun _ : ℕ => polyResidues (1 : Negacyclic (ZMod 17) 2).coeffs) encUnary (encList encNat) :=
    ComputableInPolyTime.const _
  obtain ⟨kGlue, sGlue, c, dPow, hc, hdPow, hInd⟩ :=
    rgsw_indistinguishableWithin_of_moduleLWEWith (fun _ => 2) (fun _ => 17) (fun _ => 3)
      (fun _ => 2) (fun _ => 0) (fun _ => 1) hq hb hℓ hm₀ hm₁
  refine ⟨kGlue, sGlue, c, dPow, hc, hdPow, hInd secret errMask errBody hLWE, fun hlt => ?_⟩
  have hcoe : ((ε 0 (prepareControlProfile kGlue sGlue c dPow B₀) : ℝ≥0) : ℝ) < 1 / 2 := hlt
  rw [← NNReal.coe_lt_coe]
  push_cast
  linarith

/-- Concrete strict-PPT noiseless even-modulus parity break at valid gadget width
`d = 2, q = 4, b = 2, ℓ = 1` (`4 ≤ 2 ^ (1 * 2) = 4`, exact advantage `3 / 4` between `0` and `1`,
and `WithinDistinguisherControl` refutation for any `ε 0 B < 3 / 4`) plus unbounded
exhaustive-search statistical break at `d = 1, q = 8, b = 2, ℓ = 2, B_e = 1` (`8 ≤ 2 ^ (2 * 2)`,
`3 ^ 4 = 81 < 512 = 8 ^ 3`, advantage `≥ 1 - 81 / 512 > 0`). -/
example :
    let d : ℕ → ℕ := fun _ => 2
    let q : ℕ → ℕ := fun _ => 4
    let b : ℕ → ℕ := fun _ => 2
    let ℓ : ℕ → ℕ := fun _ => 1
    let sec : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)) :=
      fun _ => PMF.uniformOfFintype _
    let secP : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)) := fun k => polyLaw (sec k)
    IsPPTOn (encProd encUnary encBits) encBool
      (fun x => rgswNoiselessParityDistinguisher ℓ d x.1 x.2) ∧
    Game.advantage
      (distinguishingGame
        (rgswEncodedEnsemble d q b ℓ secP (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
          (fun _ => 0) 0) (rgswNoiselessParityDistinguisher ℓ d 0))
      (distinguishingGame
        (rgswEncodedEnsemble d q b ℓ secP (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
          (fun _ => 1) 0) (rgswNoiselessParityDistinguisher ℓ d 0)) =
      1 - (1 / 2 : ℝ≥0) ^ (2 * 1) ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ ε : ℕ → ControlProfile → ℝ≥0, ε 0 B < 1 - (1 / 2 : ℝ≥0) ^ (2 * 1) →
        ¬ Game.IndistinguishableWithin
          (fun D k => distinguishingGame
            (rgswEncodedEnsemble d q b ℓ secP (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
              (fun _ => 0) k) (D k))
          (fun D k => distinguishingGame
            (rgswEncodedEnsemble d q b ℓ secP (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
              (fun _ => 1) k) (D k))
          WithinDistinguisherControl ε) ∧
    ¬ ComputationallyIndistinguishable
      (rgswEncodedEnsemble d q b ℓ secP (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0))
      (rgswEncodedEnsemble d q b ℓ secP (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1)) ∧
    (let eInt : (κ : ℕ) → PMF (Fin 2 → Negacyclic ℤ 1) :=
       fun _ => PMF.pure (fun _ => Negacyclic.ofCoeffs ![1])
     (0 : ℝ≥0) < 1 - (((2 * 1 + 1 : ℕ) : ℝ≥0) ^ (2 * 2) / (8 : ℝ≥0) ^ (2 * 2 - 1)) ^ 1 ∧
     1 - (((2 * 1 + 1 : ℕ) : ℝ≥0) ^ (2 * 2) / (8 : ℝ≥0) ^ (2 * 2 - 1)) ^ 1 ≤
       Game.advantage
         (distinguishingGame
           (rgswEncodedEnsemble (fun _ => 1) (fun _ => 8) (fun _ => 2) (fun _ => 2)
             (fun _ => PMF.uniformOfFintype _)
             (fun m => (eInt m).map fun e j => castPoly (e j))
             (fun m => (eInt m).map fun e j => castPoly (e j)) (fun _ => 0) 0)
           (rgswSecretSearchDistinguisher (fun _ => 2) (fun _ => 1) (fun _ => 8) (fun _ => 1) 0))
         (distinguishingGame
           (ModuleLWE.uniformEnsemble (fun _ => 2 * 2) (fun _ => 1) (fun _ => 1) (fun _ => 8) 0)
           (rgswSecretSearchDistinguisher (fun _ => 2) (fun _ => 1) (fun _ => 8)
             (fun _ => 1) 0))) := by
  intro d q b ℓ sec secP
  have hℓ : ComputableInPolyTime ℓ encUnary encUnary := ComputableInPolyTime.const 1
  have hd : ComputableInPolyTime d encUnary encUnary := ComputableInPolyTime.const 2
  obtain ⟨B, hB, hNot⟩ := not_rgsw_controlWithin_of_noiseless hℓ hd
  refine ⟨isPPT_rgswNoiselessParityDistinguisher hℓ hd,
    advantage_rgswNoiselessParity_zero_one d q b ℓ secP (by decide) (by decide),
    ⟨B, hB, fun ε hε => hNot q b secP (by decide) (by decide) hε⟩,
    not_rgsw_indistinguishable_of_noiseless d q b ℓ secP hℓ hd
      (Filter.Frequently.of_forall fun _ => ⟨by decide, by decide, by decide⟩), ?_⟩
  intro eInt
  have hratio : (((2 * 1 + 1 : ℕ) : ℝ≥0) ^ (2 * 2) / (8 : ℝ≥0) ^ (2 * 2 - 1)) ^ 1 < 1 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  have hpos : (0 : ℝ≥0) <
      1 - (((2 * 1 + 1 : ℕ) : ℝ≥0) ^ (2 * 2) / (8 : ℝ≥0) ^ (2 * 2 - 1)) ^ 1 :=
    tsub_pos_of_lt hratio
  have he : ∀ e ∈ (eInt 0).support, ∀ (j : Fin 2) (i : Fin 1), |(e j).coeffs i| ≤ (1 : ℕ) := by
    intro e he j i
    have hmem : e = fun _ => Negacyclic.ofCoeffs ![1] := by simpa [eInt] using he
    subst hmem
    fin_cases i
    simp
  exact ⟨hpos, advantage_rgswSecretSearch_ge (fun _ => 1) (fun _ => 8) (fun _ => 2) (fun _ => 2)
    (fun _ => 1) (fun _ => PMF.uniformOfFintype _) eInt eInt (κ := 0) (by decide) he he⟩

end Concrete

/-! ### Compiled `@[csimp]` Materialization Regressions -/

private meta def mkTestPoly (d q seed : ℕ) : Negacyclic (ZMod q) d :=
  Negacyclic.ofCoeffs fun i => ((seed + 3 * i.val + 1) : ZMod q)

private meta def iterExtProd {d q ℓ : ℕ} (b : ℕ) (C : RGSWCiphertext d q ℓ) :
    ℕ → Ciphertext d q → Ciphertext d q
  | 0, ct => ct
  | n + 1, ct => iterExtProd b C n (rgswExternalProduct b ℓ C ct)

private meta def iterCMux {d q ℓ : ℕ} (b : ℕ) (C : RGSWCiphertext d q ℓ) (ct₁ : Ciphertext d q) :
    ℕ → Ciphertext d q → Ciphertext d q
  | 0, ct => ct
  | n + 1, ct => iterCMux b C ct₁ n (rgswCMux b ℓ C ct ct₁)

-- Depth-7 chained `rgswExternalProduct` (d = 2, ell = 2, q = 17, b = 2): single and multi-output.
set_option linter.hashCommand false in
#guard
  let C : RGSWCiphertext 2 17 2 :=
    ⟨fun j => ⟨mkTestPoly 2 17 (j.val + 1), mkTestPoly 2 17 (j.val + 2)⟩,
     fun j => ⟨mkTestPoly 2 17 (j.val + 3), mkTestPoly 2 17 (j.val + 4)⟩⟩
  let out := iterExtProd 2 C 7 ⟨mkTestPoly 2 17 5, mkTestPoly 2 17 7⟩
  let v1 := List.ofFn fun i : Fin 2 => (out.mask.coeffs i, out.body.coeffs i)
  let v2 := (List.finRange 2).map fun i => (out.mask.coeffs i, out.body.coeffs i)
  let ok := decide (∀ i : Fin 2, (out.mask.coeffs i).val < 17 ∧ (out.body.coeffs i).val < 17)
  (out.body.coeffs ⟨0, by decide⟩).val == 14 && v1 == v2 && ok

-- Depth-8 algebraic chain at d = 4, q = 2017, b = 4, ell = 3: multiplying by X eight times yields
-- X^8 = 1 in `Negacyclic (ZMod 2017) 4`, recovering the original phase exactly when error is zero.
set_option linter.hashCommand false in
#guard
  let s : Negacyclic (ZMod 2017) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
  let a₀ : Fin 3 → Negacyclic (ZMod 2017) 4 := fun j => mkTestPoly 4 2017 (j.val + 3)
  let a₁ : Fin 3 → Negacyclic (ZMod 2017) 4 := fun j => mkTestPoly 4 2017 (j.val + 9)
  let zErr : Fin 3 → Negacyclic ℤ 4 := fun _ => 0
  let C_x := rgswEncrypt 4 s (Negacyclic.negacyclicX (R := ZMod 2017) (d := 4)) a₀ a₁ zErr zErr
  let msg : Negacyclic (ZMod 2017) 4 := Negacyclic.ofCoeffs ![13, 29, 47, 83]
  let mask0 : Negacyclic (ZMod 2017) 4 := Negacyclic.ofCoeffs ![5, 11, 17, 23]
  let ct0 : Ciphertext 4 2017 := ⟨mask0, mask0 * s + msg⟩
  let out := iterExtProd 4 C_x 8 ct0
  let ph := out.phase s
  decide (∀ i : Fin 4, ph.coeffs i = msg.coeffs i)

-- Depth-10 chained `rgswCMux` and `rgswCMuxBatch` agreement with exact phase preservation.
set_option linter.hashCommand false in
#guard
  let s : Negacyclic (ZMod 2017) 4 := Negacyclic.ofCoeffs ![1, -1, 2, 0]
  let a₀ : Fin 3 → Negacyclic (ZMod 2017) 4 := fun j => mkTestPoly 4 2017 (j.val + 2)
  let a₁ : Fin 3 → Negacyclic (ZMod 2017) 4 := fun j => mkTestPoly 4 2017 (j.val + 6)
  let zErr : Fin 3 → Negacyclic ℤ 4 := fun _ => 0
  let C_zero := rgswEncrypt 4 s 0 a₀ a₁ zErr zErr
  let C_one := rgswEncrypt 4 s 1 a₀ a₁ zErr zErr
  let m0 : Negacyclic (ZMod 2017) 4 := Negacyclic.ofCoeffs ![10, 20, 30, 40]
  let m1 : Negacyclic (ZMod 2017) 4 := Negacyclic.ofCoeffs ![55, 66, 77, 88]
  let ct0 : Ciphertext 4 2017 := ⟨mkTestPoly 4 2017 1, mkTestPoly 4 2017 1 * s + m0⟩
  let ct1 : Ciphertext 4 2017 := ⟨mkTestPoly 4 2017 4, mkTestPoly 4 2017 4 * s + m1⟩
  let out0 := iterCMux 4 C_zero ct1 10 ct0
  let out1 := iterCMux 4 C_one ct1 10 ct0
  let batch := rgswCMuxBatch 4 C_one (n := 2) ![⟨ct0, ct1⟩, ⟨ct1, ct0⟩]
  decide (∀ i : Fin 4,
    (out0.phase s).coeffs i = m0.coeffs i ∧
    (out1.phase s).coeffs i = m1.coeffs i ∧
    (batch[0].phase s).coeffs i = m1.coeffs i ∧
    (batch[1].phase s).coeffs i = m0.coeffs i)

-- Boundary cases: `ℓ = 0`, `b = 0`, and `d = 0`.
set_option linter.hashCommand false in
#guard
  let C0 : RGSWCiphertext 4 17 0 := ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  let ct : Ciphertext 4 17 := ⟨mkTestPoly 4 17 1, mkTestPoly 4 17 2⟩
  let out0 := rgswExternalProduct 4 0 C0 ct
  let C_b0 : RGSWCiphertext 4 17 2 :=
    ⟨fun _ => ct, fun _ => ct⟩
  let outB0 := rgswExternalProduct 0 2 C_b0 ct
  let C_d0 : RGSWCiphertext 0 17 2 := ⟨fun _ => 0, fun _ => 0⟩
  let outD0 := rgswCMux 2 2 C_d0 0 0
  decide (∀ i : Fin 4,
    out0.mask.coeffs i = 0 ∧ out0.body.coeffs i = 0 ∧
    outB0.mask.coeffs i = 0 ∧ outB0.body.coeffs i = 0) &&
    decide (∀ i : Fin 0, outD0.body.coeffs i = 0)
