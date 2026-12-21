/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.Module.Concrete
public import CslibFrontier.Crypto.Computational.RLWE.BFV

import CslibFrontier.Crypto.Computational.LWE.Module.ControlUpTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-Control Concrete Security and Noise Regimes for BFV RLWE Encryption

Complements `CslibFrontier.Crypto.Computational.RLWE.BFV` (Brakerski–Fan–Vercauteren scale-invariant
Ring-LWE encryption over `Negacyclic (ZMod q) d`) with:

1. **Normalized decryption noise-margin ratio** (`bfvDecryptRatio`): single `ℚ`-parameterized ratio
   `bfvDecryptRatio q t B_v < 1` matching the sufficient worst-case decryption guard of
   `decrypt_encrypt`, `decrypt_add`, `decrypt_mul`, and `decrypt_automorphKeySwitch`, plus `t ∣ q`
   simplification (`bfvDecryptRatio_dvd`) and `delta`-margin sufficiency
   (`bfvDecryptRatio_lt_one_of_delta_lt`).
2. **Finite-control `(t, ε)` security transfers and asymptotic recovery**
   (`exists_withinDistinguisherControl_bfvOneTime`, `oneTime_controlWithin_of_moduleLWEWord`,
   `oneTime_controlWithin_of_moduleLWEWith`, `exists_withinDistinguisherControl_bfvRelin`,
   `relin_controlWithin_of_circularControlWithin`, `oneTime_indistinguishable_of_controlWithin`,
   `relin_oneTime_indistinguishable_of_circularControlWithin`): single-ciphertext and joint
   `(rlk, ct)` concrete security reductions against `WithinDistinguisherControl` and
   `WithinModuleLWEControl`, recovering uniform strict-PPT asymptotic security.
3. **Scaling-degeneracy and unconditional concrete break witnesses**:
   - `q < t` (`delta = 0`) trivial zero-advantage collapse (`ciphertextLaw_eq_of_lt`) vs
     noiseless decryption collision (`decrypt_encrypt_collides_of_lt`);
   - `bfvZeroBodyDistinguisher`: parameter-free strict-PPT `advantage = 1` attack on zero-secret
     noiseless BFV for arbitrary `d, q, t` (`1 ≤ d κ`, `2 ≤ t κ ≤ q κ`);
   - `bfvZeroMaskPlainDistinguisher`: strict-PPT `advantage = 1 / q ^ d` attack on
     arbitrary-secret noiseless BFV at fixed `(d, q, t)`;
   - `bfvRelinZeroBodyDistinguisher`: parameter-free strict-PPT `CircularSecure` break
     (`advantage = 1 - 1 / q ^ d`) and joint `(rlk, ct)` zero-secret noiseless break
     (`advantage = 1`).

## Scope

Matches `CslibFrontier.Crypto.Computational.RLWE.BFV`: homomorphic noise bounds are deterministic
worst-case `ℓ_∞` guarantees, and security statements cover single-ciphertext and joint `(rlk, ct)`
fixed-two-message symmetric eavesdropping against uniform distinguishers without public-key
IND-CPA or chosen-plaintext encryption oracles. Primary paper PDFs were not locally inspected for
internal theorem or section locators.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvDecryptRatio`: `ℚ`-parameterized normalized BFV decryption noise ratio
  whose `< 1` condition captures the sufficient worst-case decryption guard.
* `Cslib.Crypto.RLWE.BFV.bfvOneTimeWordDistinguisher`,
  `Cslib.Crypto.RLWE.BFV.bfvRelinWordDistinguisher`: explicit BFV-to-Module-LWE and circular-key
  reduction distinguishers.
* `Cslib.Crypto.RLWE.BFV.bfvZeroBodyDistinguisher`,
  `Cslib.Crypto.RLWE.BFV.bfvZeroMaskPlainDistinguisher`,
  `Cslib.Crypto.RLWE.BFV.bfvRelinZeroBodyDistinguisher`: strict-PPT concrete break distinguishers.

## Main results

* `Cslib.Crypto.RLWE.BFV.bfvDecryptRatio_dvd`,
  `Cslib.Crypto.RLWE.BFV.bfvDecryptRatio_lt_one_of_delta_lt`: `t ∣ q` remainder elimination and
  `delta`-margin sufficiency for `bfvDecryptRatio < 1`.
* `Cslib.Crypto.RLWE.BFV.oneTime_controlWithin_of_moduleLWEWord`,
  `Cslib.Crypto.RLWE.BFV.oneTime_controlWithin_of_moduleLWEWith`: finite-control concrete BFV
  single-ciphertext transfers.
* `Cslib.Crypto.RLWE.BFV.relin_controlWithin_of_circularControlWithin`: finite-control circular-key
  transfer for joint `(rlk, ct)` ciphertexts.
* `Cslib.Crypto.RLWE.BFV.oneTime_indistinguishable_of_controlWithin`,
  `Cslib.Crypto.RLWE.BFV.relin_oneTime_indistinguishable_of_circularControlWithin`: asymptotic
  recovery from finite-control concrete bounds.
* `Cslib.Crypto.RLWE.BFV.ciphertextLaw_eq_of_lt`,
  `Cslib.Crypto.RLWE.BFV.decrypt_encrypt_collides_of_lt`,
  `Cslib.Crypto.RLWE.BFV.advantage_bfvZeroBody_zeroSecretZeroNoise_eq_one`,
  `Cslib.Crypto.RLWE.BFV.not_oneTimeControlWithin_zeroSecretZeroNoise_of_lt_one`,
  `Cslib.Crypto.RLWE.BFV.not_oneTime_indistinguishable_zeroSecretZeroNoise`,
  `Cslib.Crypto.RLWE.BFV.advantage_bfvZeroMaskPlain_zeroNoise_eq_inv`,
  `Cslib.Crypto.RLWE.BFV.not_oneTimeControlWithin_zeroNoise_of_lt_inv`,
  `Cslib.Crypto.RLWE.BFV.not_oneTime_indistinguishable_zeroNoise_fixedParams`,
  `Cslib.Crypto.RLWE.BFV.advantage_bfvRelinZeroBody_circular_eq_one_sub_inv`,
  `Cslib.Crypto.RLWE.BFV.not_circularControlWithin_zeroSecretZeroNoise_of_lt`,
  `Cslib.Crypto.RLWE.BFV.advantage_bfvRelinZeroBody_zeroSecretZeroNoise_eq_one`,
  `Cslib.Crypto.RLWE.BFV.not_relinOneTimeControlWithin_zeroSecretZeroNoise_of_lt_one`,
  `Cslib.Crypto.RLWE.BFV.not_relinOneTime_indistinguishable_zeroSecretZeroNoise`: parameter
  degeneracy and unconditional concrete/asymptotic break witnesses.

## References

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 3.11 (concrete game-based framework).
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability Probability.ControlTime Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### Normalized Decryption Noise Ratio -/

/-- Normalized BFV decryption noise ratio `(2 * (t * B_v + (q % t) * (t - 1))) / q` over `ℚ`;
for `0 < q`, `bfvDecryptRatio q t B_v < 1` is equivalent to the sufficient worst-case decryption
guard of `decrypt_encrypt`, `decrypt_add`, `decrypt_mul`, and `decrypt_automorphKeySwitch`. -/
@[expose] def bfvDecryptRatio (q t : ℕ) (B_v : ℚ) : ℚ :=
  (2 * ((t : ℚ) * B_v + ((q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ))) / (q : ℚ)

/-- When `t ∣ q`, the remainder wrap penalty vanishes and `bfvDecryptRatio` simplifies to
`(2 * t * B_v) / q`. -/
theorem bfvDecryptRatio_dvd {q t : ℕ} {B_v : ℚ} (hdvd : t ∣ q) :
    bfvDecryptRatio q t B_v = (2 * (t : ℚ) * B_v) / (q : ℚ) := by
  simp only [bfvDecryptRatio, Nat.dvd_iff_mod_eq_zero.mp hdvd, Nat.cast_zero, zero_mul, add_zero,
    mul_assoc]

/-- Simple scaling-margin criterion `2 * (B_v + (t - 1)) < Δ` guaranteeing
`bfvDecryptRatio q t B_v < 1` for `0 ≤ B_v` and `0 < t` (no divisibility `t ∣ q` required). -/
theorem bfvDecryptRatio_lt_one_of_delta_lt {q t : ℕ} {B_v : ℚ} (hB : 0 ≤ B_v) (ht : 0 < t)
    (hmarg : 2 * (B_v + ((t - 1 : ℕ) : ℚ)) < (delta q t : ℚ)) :
    bfvDecryptRatio q t B_v < 1 := by
  have hmul := mul_lt_mul_of_pos_left hmarg (Nat.cast_pos (α := ℚ).mpr ht)
  have hdiv : (t : ℚ) * (delta q t : ℚ) ≤ q := by exact_mod_cast Nat.mul_div_le q t
  have hrem : ((q % t : ℕ) : ℚ) < t := Nat.cast_lt.mpr (Nat.mod_lt q ht)
  rw [bfvDecryptRatio, div_lt_one (by nlinarith [Nat.cast_nonneg (α := ℚ) (t - 1)])]
  nlinarith [Nat.cast_nonneg (α := ℚ) (t - 1)]

/-! ### Finite-Control Reductions and Asymptotic Recovery -/

/-- Word-level BFV-to-Module-LWE reduction distinguisher: shifts a rank-1 sample word by
`scalePlain (q := q κ) (m κ)` and runs `W κ`. -/
@[expose] def bfvOneTimeWordDistinguisher (d q t : ℕ → ℕ)
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (W : Crypto.Distinguisher) :
    Crypto.Distinguisher :=
  fun κ word => W κ (shiftWord (q κ) (coeffResidues (scalePlain (q := q κ) (m κ))) word)

/-- Finite-control preparation bound for `bfvOneTimeWordDistinguisher` across both challenge bits
`false`/`true` (`m₀`/`m₁`), with machine-dimension overheads `(kGlue, sGlue, c, dGlue)`
independent of `W`, `B`, and `κ`. -/
theorem exists_withinDistinguisherControl_bfvOneTime (d q t : ℕ → ℕ)
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat)) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ : ℕ) (B : ControlProfile) (W : Crypto.Distinguisher) (bit : Bool),
        WithinDistinguisherControl κ B W →
        WithinDistinguisherControl κ (prepareControlProfile kGlue sGlue c dGlue B)
          (bfvOneTimeWordDistinguisher d q t (bif bit then m₁ else m₀) W) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, h, _⟩ := exists_withinDistinguisherControl_pairMap
    (computableInPolyTime_shiftWord hq hm₀) (computableInPolyTime_shiftWord hq hm₁)
  exact ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W bit hW =>
    bit.casesOn (h κ B W hW).1 (h κ B W hW).2⟩

private theorem bfvTwoHop_advantage_le {real ideal enc₀ enc₁ : PMF (List Bool)}
    {f₀ f₁ : List Bool → List Bool} (W : List Bool → ProbComp Bool)
    (hreal₀ : real.map f₀ = enc₀) (hreal₁ : real.map f₁ = enc₁)
    (hideal₀ : ideal.map f₀ = ideal) (hideal₁ : ideal.map f₁ = ideal)
    {ε : ℝ≥0}
    (hb₀ : Game.advantage (distinguishingGame real fun w => W (f₀ w))
      (distinguishingGame ideal fun w => W (f₀ w)) ≤ ε)
    (hb₁ : Game.advantage (distinguishingGame real fun w => W (f₁ w))
      (distinguishingGame ideal fun w => W (f₁ w)) ≤ ε) :
    Game.advantage (distinguishingGame enc₀ W) (distinguishingGame enc₁ W) ≤ 2 * ε := by
  have hmap (μ : PMF (List Bool)) (f : List Bool → List Bool) :
      distinguishingGame (μ.map f) W = distinguishingGame μ (fun w => W (f w)) := by
    simp only [distinguishingGame_eq_bind, pmf_norm, Function.comp_def]
  rw [← hreal₀, ← hreal₁, hmap, hmap]
  refine (Game.advantage_triangle _ (distinguishingGame ideal W) _).trans
    ((add_le_add ?_ ?_).trans_eq (two_mul _).symm)
  · rw [← hideal₀, hmap]
    exact hb₀
  · rw [← hideal₁, hmap, Game.advantage_comm]
    exact hb₁

private theorem realEnsemble_map_shiftWord {d q t : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ) :
    (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ).map
        (shiftWord (q κ) (coeffResidues (scalePlain (q := q κ) (m κ)))) =
      encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m κ := by
  simp only [ModuleLWE.realEnsemble, encodedEnsemble, ciphertextLaw, shiftCtLaw_eq_moduleLWE_map,
    pmf_norm]
  exact congrArg (PMF.bind _) (funext fun p =>
    congrArg PMF.pure (shiftWord_encodeSample (scalePlain (q := q κ) (m κ)) p))

private theorem uniformEnsemble_map_shiftWord {d q t : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ) :
    (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ).map
        (shiftWord (q κ) (coeffResidues (scalePlain (q := q κ) (m κ)))) =
      ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ := by
  rw [ModuleLWE.uniformEnsemble, PMF.map_comp]
  conv_rhs => rw [← uniform_map_shiftSample (scalePlain (q := q κ) (m κ)), PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun p => shiftWord_encodeSample _ p)

/-- **Finite-control concrete BFV single-ciphertext transfer from word-level Module-LWE.**
Lifts concrete rank-1 `DecisionModuleLWEWith` bounds against `WithinDistinguisherControl` to
concrete BFV single-ciphertext indistinguishability without constructed-reduction premises. -/
theorem oneTime_controlWithin_of_moduleLWEWord (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₀ κ)
          (W κ))
        (fun W κ => distinguishingGame
          (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₁ κ)
          (W κ))
        WithinDistinguisherControl
        fun κ B => 2 * ε κ (prepareControlProfile kGlue sGlue c dGlue B) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hprof⟩ :=
    exists_withinDistinguisherControl_bfvOneTime d q t m₀ m₁ hq hm₀ hm₁
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W hW =>
    bfvTwoHop_advantage_le (W κ) (realEnsemble_map_shiftWord secret error m₀ κ)
      (realEnsemble_map_shiftWord secret error m₁ κ) (uniformEnsemble_map_shiftWord m₀ κ)
      (uniformEnsemble_map_shiftWord m₁ κ)
      (hLWE κ _ (bfvOneTimeWordDistinguisher d q t m₀ W) (hprof κ B W false hW))
      (hLWE κ _ (bfvOneTimeWordDistinguisher d q t m₁ W) (hprof κ B W true hW))⟩

/-- **Finite-control concrete BFV single-ciphertext transfer from typed rank-1 Module-LWE.** -/
theorem oneTime_controlWithin_of_moduleLWEWith (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₀ κ)
          (W κ))
        (fun W κ => distinguishingGame
          (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₁ κ)
          (W κ))
        WithinDistinguisherControl
        fun κ B => 2 * ε κ (prepareControlProfile kGlue sGlue c dGlue B) := by
  refine oneTime_controlWithin_of_moduleLWEWord d q t m₀ m₁ hq hm₀ hm₁ fun κ B W hW => ?_
  dsimp only
  rw [ModuleLWE.distinguishingGame_realEnsemble, ModuleLWE.distinguishingGame_uniformEnsemble]
  exact hLWE κ B (ModuleLWE.Distinguisher.ofWords W) (withinModuleLWEControl_ofWords hW)

/-- Word-level reduction distinguisher from joint `(rlk, ct)` BFV ciphertexts to `CircularSecure`
samples `(rlk, sampleWord)`. -/
@[expose] def bfvRelinWordDistinguisher (d q t : ℕ → ℕ)
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (W : Crypto.Distinguisher) :
    Crypto.Distinguisher :=
  fun κ word => W κ (relinPost d q t m κ word)

/-- Finite-control preparation bound for `bfvRelinWordDistinguisher` across both challenge bits
`false`/`true` (`m₀`/`m₁`), with machine-dimension overheads `(kGlue, sGlue, c, dGlue)`
independent of `W`, `B`, and `κ`. -/
theorem exists_withinDistinguisherControl_bfvRelin (d q t : ℕ → ℕ)
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat)) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ : ℕ) (B : ControlProfile) (W : Crypto.Distinguisher) (bit : Bool),
        WithinDistinguisherControl κ B W →
        WithinDistinguisherControl κ (prepareControlProfile kGlue sGlue c dGlue B)
          (bfvRelinWordDistinguisher d q t (bif bit then m₁ else m₀) W) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, h, _⟩ := exists_withinDistinguisherControl_pairMap
    (computableInPolyTime_relinPost hq hm₀) (computableInPolyTime_relinPost hq hm₁)
  exact ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W bit hW =>
    bit.casesOn (h κ B W hW).1 (h κ B W hW).2⟩

/-- **Finite-control concrete BFV relinearization transfer.** Lifts concrete finite-control
circular-security bounds (`circularRealEnsemble` vs `circularIdealEnsemble`) to concrete
single-ciphertext `(rlk, ct)` indistinguishability for `relinEncodedEnsemble`. -/
theorem relin_controlWithin_of_circularControlWithin (d q t b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q b ℓ secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame (relinEncodedEnsemble d q t b ℓ secret error m₀ κ) (W κ))
        (fun W κ => distinguishingGame (relinEncodedEnsemble d q t b ℓ secret error m₁ κ) (W κ))
        WithinDistinguisherControl
        fun κ B => 2 * ε κ (prepareControlProfile kGlue sGlue c dGlue B) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hprof⟩ :=
    exists_withinDistinguisherControl_bfvRelin d q t m₀ m₁ hq hm₀ hm₁
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W hW =>
    bfvTwoHop_advantage_le (W κ)
      (circularRealEnsemble_map_relinPost d q t b ℓ secret error m₀ κ)
      (circularRealEnsemble_map_relinPost d q t b ℓ secret error m₁ κ)
      (circularIdealEnsemble_map_relinPost d q t ℓ m₀ κ)
      (circularIdealEnsemble_map_relinPost d q t ℓ m₁ κ)
      (hcirc κ _ (bfvRelinWordDistinguisher d q t m₀ W) (hprof κ B W false hW))
      (hcirc κ _ (bfvRelinWordDistinguisher d q t m₁ W) (hprof κ B W true hW))⟩

/-- Recover asymptotic BFV single-ciphertext symmetric indistinguishability directly from
finite-control rank-1 `WithinModuleLWEControl` concrete bounds. -/
theorem oneTime_indistinguishable_of_controlWithin (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₀)
      (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₁) := by
  obtain ⟨kGlue, sGlue, c, dGlue, -, -, hconc⟩ :=
    oneTime_controlWithin_of_moduleLWEWith d q t m₀ m₁ hq hm₀ hm₁ hLWE
  exact indistinguishable_of_controlWithin hconc fun B hB =>
    (hneg _ (polynomiallyBounded_prepareSteps hB)).const_mul 2

/-- Recover asymptotic joint `(rlk, ct)` BFV single-ciphertext symmetric indistinguishability
directly from finite-control `WithinDistinguisherControl` circular security. -/
theorem relin_oneTime_indistinguishable_of_circularControlWithin (d q t b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q b ℓ secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ComputationallyIndistinguishable
      (relinEncodedEnsemble d q t b ℓ secret error m₀)
      (relinEncodedEnsemble d q t b ℓ secret error m₁) := by
  obtain ⟨kGlue, sGlue, c, dGlue, -, -, hconc⟩ :=
    relin_controlWithin_of_circularControlWithin d q t b ℓ m₀ m₁ hq hm₀ hm₁ hcirc
  exact indistinguishable_of_controlWithin hconc fun B hB =>
    (hneg _ (polynomiallyBounded_prepareSteps hB)).const_mul 2

/-! ### Parameter Degeneracy and Unconditional Concrete Breaks -/

/-- When `q < t`, `BFV.delta q t = 0`, so `scalePlain` vanishes identically on all plaintexts. -/
theorem scalePlain_eq_zero_of_lt {d q t : ℕ} (hqt : q < t) (m : Negacyclic (ZMod t) d) :
    scalePlain (q := q) m = 0 := by
  simp [scalePlain, delta, Nat.div_eq_of_lt hqt]

/-- Degenerate `q < t` scaling collapses `ciphertextLaw` to a plaintext-independent distribution
(`advantage = 0`), while `decrypt_encrypt_collides_of_lt` shows noiseless decryption collides on
`0 ≠ 1`. -/
theorem ciphertextLaw_eq_of_lt {d q t : ℕ} [NeZero q] (hqt : q < t)
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d)) (m₀ m₁ : Negacyclic (ZMod t) d) :
    ciphertextLaw secretLaw errorLaw m₀ = ciphertextLaw secretLaw errorLaw m₁ := by
  simp [ciphertextLaw, scalePlain_eq_zero_of_lt hqt]

/-- When `q < t` (`1 ≤ d`, `2 ≤ t`), encryptions of distinct plaintexts `0 ≠ 1` collide upon
decryption even with zero noise. -/
theorem decrypt_encrypt_collides_of_lt {d q t : ℕ} (hd : 1 ≤ d) (ht : 2 ≤ t) (hqt : q < t)
    (s a : Negacyclic (ZMod q) d) :
    (0 : Negacyclic (ZMod t) d) ≠ 1 ∧
      decrypt t s (encrypt t s a 0 (0 : Negacyclic (ZMod t) d)) =
        decrypt t s (encrypt t s a 0 1) := by
  have : NeZero t := ⟨by omega⟩
  refine ⟨fun h => ?_, by
    simp only [decrypt, Ciphertext.phase, encrypt, delta, Nat.div_eq_of_lt hqt, Nat.cast_zero,
      zero_smul, zero_add]⟩
  have h0 := congrArg (fun p : Negacyclic (ZMod t) d => (p.coeffs ⟨0, hd⟩).val) h
  simp [Negacyclic.coeffs_one, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < t)] at h0

/-- Parameter-free strict-PPT word distinguisher testing whether every decoded sample body
residue equals `0` (`sample.2.all (· == 0)`). -/
@[expose] def bfvZeroBodyDistinguisher : Crypto.Distinguisher :=
  fun _ word =>
    pure (((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word).2.all (· == 0))

/-- `bfvZeroBodyDistinguisher` is uniform strict PPT without parameter-computability hypotheses. -/
theorem isPPT_bfvZeroBodyDistinguisher : IsPPT encBool bfvZeroBodyDistinguisher :=
  (by polytime : ComputableInPolyTime
    (fun word => ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word).2.all
      (· == 0)) encBits encBool).isPPT

private theorem not_controlWithin_of_ppt_adv {G₀ G₁ : Crypto.Distinguisher → ℕ → Game}
    {W : Crypto.Distinguisher} (hW : IsPPT encBool W) {c : ℕ → ℝ≥0}
    (hadv : ∀ κ, Game.advantage (G₀ W κ) (G₁ W κ) = c κ)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hε : ∀ B, PolynomiallyBounded B.profile → ∃ κ, ε κ B < c κ) :
    ¬ Game.IndistinguishableWithin G₀ G₁ WithinDistinguisherControl ε := by
  obtain ⟨B, hpol, hB⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hW
  obtain ⟨κ, hlt⟩ := hε B hpol
  exact Game.IndistinguishableWithin.not_of_lt κ B W (hB κ) (hadv κ ▸ hlt)

private theorem decode_encodeCiphertext {d q : ℕ} (ct : Ciphertext d q) :
    (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode (encodeCiphertext ct) =
      (ModuleSIS.encodeMatrix ((matPolyEquiv d q).symm ct.mask), coeffResidues ct.body) := by
  simp only [encodeCiphertext, ModuleLWE.encodeSample, Decoder.decode_enc]
  rfl

private theorem coeffResidues_scalePlain_zero_all_eq_zero {d q t : ℕ} :
    (coeffResidues (scalePlain (q := q) (0 : Negacyclic (ZMod t) d))).all (· == 0) = true := by
  simp [coeffResidues, flattenPolyVec, scalePlain, plainLift]

private theorem coeffResidues_scalePlain_one_all_eq_zero_false {d q t : ℕ} (hd : 1 ≤ d)
    (ht : 2 ≤ t) (htq : t ≤ q) :
    (coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d))).all (· == 0) = false := by
  have : NeZero t := ⟨by omega⟩
  rw [List.all_eq_false]
  refine ⟨_, List.mem_ofFn.mpr ⟨finProdFinEquiv ((0 : Fin 1), ⟨0, hd⟩), rfl⟩, ?_⟩
  have hΔ_lt : delta q t < q := Nat.div_lt_self (by omega) (by omega)
  simp only [flattenPolyVec, Function.comp_apply, Function.uncurry,
    finProdFinEquiv.symm_apply_apply, scalePlain, Negacyclic.coeffs_smul, coeffs_mapPoly,
    Int.coe_castRingHom, Pi.smul_apply, coeffs_plainLift, Negacyclic.coeffs_one, ↓reduceIte,
    ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < t), Nat.cast_one, Int.cast_one,
    smul_eq_mul, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt hΔ_lt, beq_iff_eq]
  exact (Nat.div_pos htq (by omega)).ne'

/-- **Unconditional zero-secret noiseless ciphertext break (`advantage = 1`).** With `secret = 0`
and `error = 0`, `bfvZeroBodyDistinguisher` achieves exact advantage `1` at `κ` whenever
`1 ≤ d κ`, `2 ≤ t κ`, and `t κ ≤ q κ`. -/
theorem advantage_bfvZeroBody_zeroSecretZeroNoise_eq_one (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (hd : 1 ≤ d κ) (ht : 2 ≤ t κ) (htq : t κ ≤ q κ) :
    Game.advantage
      (distinguishingGame (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 0) κ) (bfvZeroBodyDistinguisher κ))
      (distinguishingGame (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 1) κ) (bfvZeroBodyDistinguisher κ)) = 1 := by
  have heval (m : (k : ℕ) → Negacyclic (ZMod (t k)) (d k)) :
      distinguishingGame (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) m κ)
        (bfvZeroBodyDistinguisher κ) =
        PMF.pure ((coeffResidues (scalePlain (q := q κ) (m κ))).all (· == 0)) := by
    simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, shiftCtLaw,
      bfvZeroBodyDistinguisher, decode_encodeCiphertext, pmf_norm, mul_zero, zero_add,
      ProbComp.eval_pure, PMF.bind_const]
  simp [heval, coeffResidues_scalePlain_zero_all_eq_zero,
    coeffResidues_scalePlain_one_all_eq_zero_false hd ht htq, Game.advantage, Game.succProbability]

/-- No finite-control bound `ε` strictly below `1` on polynomially bounded profiles can hold for
zero-secret noiseless BFV whenever `1 ≤ d κ`, `2 ≤ t κ ≤ q κ`. -/
theorem not_oneTimeControlWithin_zeroSecretZeroNoise_of_lt_one (d q t : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hd : ∀ κ, 1 ≤ d κ) (ht : ∀ κ, 2 ≤ t κ) (htq : ∀ κ, t κ ≤ q κ)
    {ε : ℕ → ControlProfile → ℝ≥0} (hε : ∀ B, PolynomiallyBounded B.profile → ∃ κ, ε κ B < 1) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) κ)
        (W κ))
      (fun W κ => distinguishingGame
        (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) κ)
        (W κ))
      WithinDistinguisherControl ε :=
  not_controlWithin_of_ppt_adv isPPT_bfvZeroBodyDistinguisher
    (fun κ => advantage_bfvZeroBody_zeroSecretZeroNoise_eq_one d q t κ (hd κ) (ht κ) (htq κ)) hε

/-- Zero-secret noiseless BFV is never `ComputationallyIndistinguishable` whenever `1 ≤ d κ` and
`2 ≤ t κ ≤ q κ`. -/
theorem not_oneTime_indistinguishable_zeroSecretZeroNoise (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hd : ∀ κ, 1 ≤ d κ) (ht : ∀ κ, 2 ≤ t κ) (htq : ∀ κ, t κ ≤ q κ) :
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0))
      (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1)) :=
  fun h => not_negligible_const one_ne_zero
    ((h bfvZeroBodyDistinguisher isPPT_bfvZeroBodyDistinguisher).congr
      fun κ => advantage_bfvZeroBody_zeroSecretZeroNoise_eq_one d q t κ (hd κ) (ht κ) (htq κ))

/-- Strict-PPT word distinguisher testing `mat = matTarget κ ∧ b = plainTarget κ` for an arbitrary
secret distribution when encryption noise vanishes (`A = 0` reveals `Δ • m` unconditionally). -/
@[expose] def bfvZeroMaskPlainDistinguisher (matTarget : ℕ → List Bool)
    (plainTarget : ℕ → List ℕ) : Crypto.Distinguisher :=
  fun κ word =>
    let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
    pure (p.1 == matTarget κ && p.2 == plainTarget κ)

/-- `bfvZeroMaskPlainDistinguisher` is uniform strict PPT whenever both target functions are
computable in polynomial time. -/
theorem isPPT_bfvZeroMaskPlainDistinguisher {matTarget : ℕ → List Bool} {plainTarget : ℕ → List ℕ}
    (hm : ComputableInPolyTime matTarget encUnary encBits)
    (hp : ComputableInPolyTime plainTarget encUnary (encList encNat)) :
    IsPPT encBool (bfvZeroMaskPlainDistinguisher matTarget plainTarget) := by
  unfold bfvZeroMaskPlainDistinguisher
  realize_ppt

private theorem card_negacyclic_zmod {d q : ℕ} [NeZero q] :
    Fintype.card (Negacyclic (ZMod q) d) = q ^ d := by
  rw [Fintype.card_congr Negacyclic.coeffsEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- **Arbitrary-secret noiseless concrete break (`advantage = 1 / q ^ d`).** For ANY secret
distribution `secret`, zero encryption error `error = 0` at fixed `(d, q, t)` (`1 ≤ d`, `2 ≤ t`,
`t ≤ q`) yields exact concrete advantage `(q ^ d : ℝ≥0)⁻¹` via `bfvZeroMaskPlainDistinguisher`. -/
theorem advantage_bfvZeroMaskPlain_zeroNoise_eq_inv {d q t : ℕ} [NeZero q]
    (hd : 1 ≤ d) (ht : 2 ≤ t) (htq : t ≤ q)
    (secret : ℕ → PMF (Negacyclic (ZMod q) d)) (κ : ℕ) :
    let zeroMat : List Bool := ModuleSIS.encodeMatrix (0 : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))
    let target : List ℕ := coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d))
    let W := bfvZeroMaskPlainDistinguisher (fun _ => zeroMat) (fun _ => target)
    Game.advantage
      (distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        secret (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        secret (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ)) = (q ^ d : ℝ≥0)⁻¹ := by
  intro zeroMat target W
  have heval (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d) :
      (W κ (encodeCiphertext ⟨a, a * s + scalePlain (q := q) m⟩) : ProbComp Bool) =
        pure (decide (a = 0) && decide (coeffResidues (scalePlain (q := q) m) = target)) := by
    simp only [W, bfvZeroMaskPlainDistinguisher, decode_encodeCiphertext]
    by_cases ha : a = 0
    · subst ha
      simp only [zeroMat,
        show (matPolyEquiv d q).symm 0 = 0 from (matPolyEquiv d q).symm_apply_eq.mpr rfl,
        beq_self_eq_true, Bool.true_and, decide_true, zero_mul, zero_add]
      exact congrArg pure (Bool.eq_iff_iff.mpr (by simp))
    · have hne : ModuleSIS.encodeMatrix ((matPolyEquiv d q).symm a) ≠ zeroMat :=
        fun h => ha ((matPolyEquiv d q).symm.injective (ModuleSIS.encodeMatrix_injective h))
      simp [ha, hne]
  have hne : coeffResidues (scalePlain (q := q) (0 : Negacyclic (ZMod t) d)) ≠ target := fun h =>
    Bool.false_ne_true (by
      dsimp only [target] at h
      rw [← coeffResidues_scalePlain_one_all_eq_zero_false hd ht htq, ← h,
        coeffResidues_scalePlain_zero_all_eq_zero])
  have h0 : distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
      secret (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ) = PMF.pure false := by
    simp [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, shiftCtLaw, pmf_norm,
      heval, ProbComp.eval_pure, hne]
  have h1 : (distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
      secret (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ)) true = (q ^ d : ENNReal)⁻¹ := by
    simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, shiftCtLaw, pmf_norm,
      add_zero, heval, ProbComp.eval_pure,
      show coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d)) = target from rfl,
      decide_true, Bool.and_true, PMF.bind_const, PMF.bind_apply, PMF.uniformOfFintype_apply,
      card_negacyclic_zmod, PMF.pure_apply]
    rw [tsum_eq_single (0 : Negacyclic (ZMod q) d) (fun a ha => by simp [ha])]
    simp
  simp [h0, Game.advantage_pure_false_left, Game.succProbability, h1]

private noncomputable def bfvZeroMaskPlainConstW (d q t : ℕ) : Crypto.Distinguisher :=
  let zeroMat : List Bool := ModuleSIS.encodeMatrix (0 : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))
  let target : List ℕ := coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d))
  bfvZeroMaskPlainDistinguisher (fun _ => zeroMat) (fun _ => target)

private theorem isPPT_bfvZeroMaskPlainConstW (d q t : ℕ) :
    IsPPT encBool (bfvZeroMaskPlainConstW d q t) :=
  isPPT_bfvZeroMaskPlainDistinguisher (ComputableInPolyTime.const _)
    (ComputableInPolyTime.const _)

/-- At fixed parameters `(d, q, t)` (`1 ≤ d`, `2 ≤ t ≤ q`) and ANY secret distribution `secret`,
no finite-control bound `ε` strictly below `(q ^ d)⁻¹` on polynomially bounded profiles can hold
with zero encryption noise. -/
theorem not_oneTimeControlWithin_zeroNoise_of_lt_inv {d q t : ℕ} [NeZero q]
    (hd : 1 ≤ d) (ht : 2 ≤ t) (htq : t ≤ q)
    (secret : ℕ → PMF (Negacyclic (ZMod q) d))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hε : ∀ B, PolynomiallyBounded B.profile → ∃ κ, ε κ B < (q ^ d : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        secret (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        secret (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ))
      WithinDistinguisherControl ε :=
  not_controlWithin_of_ppt_adv (isPPT_bfvZeroMaskPlainConstW d q t)
    (advantage_bfvZeroMaskPlain_zeroNoise_eq_inv hd ht htq secret) hε

/-- Fixed-parameter noiseless BFV (`error = 0`) fails `ComputationallyIndistinguishable` for ANY
secret distribution `secret` whenever `1 ≤ d` and `2 ≤ t ≤ q`. -/
theorem not_oneTime_indistinguishable_zeroNoise_fixedParams {d q t : ℕ} [NeZero q]
    (hd : 1 ≤ d) (ht : 2 ≤ t) (htq : t ≤ q)
    (secret : ℕ → PMF (Negacyclic (ZMod q) d)) :
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t) secret (fun _ => PMF.pure 0)
        (fun _ => 0))
      (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t) secret (fun _ => PMF.pure 0)
        (fun _ => 1)) :=
  fun h => not_negligible_const (inv_ne_zero (pow_ne_zero d (by exact_mod_cast NeZero.ne q)))
    ((h _ (isPPT_bfvZeroMaskPlainConstW d q t)).congr
      (advantage_bfvZeroMaskPlain_zeroNoise_eq_inv hd ht htq secret))

/-- Parameter-free strict-PPT word distinguisher for joint `(rlk, sampleWord)` or `(rlk, ct)`
inputs extracting the second component and applying `bfvZeroBodyDistinguisher`. -/
@[expose] def bfvRelinZeroBodyDistinguisher : Crypto.Distinguisher :=
  fun κ word => bfvZeroBodyDistinguisher κ ((Decoder.pair Decoder.bits Decoder.bits).decode word).2

/-- `bfvRelinZeroBodyDistinguisher` is uniform strict PPT without parameter-computability
hypotheses. -/
theorem isPPT_bfvRelinZeroBodyDistinguisher : IsPPT encBool bfvRelinZeroBodyDistinguisher :=
  (by polytime : ComputableInPolyTime
    (fun word => ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
      ((Decoder.pair Decoder.bits Decoder.bits).decode word).2).2.all (· == 0))
    encBits encBool).isPPT

/-- **Zero-secret noiseless `CircularSecure` concrete break (`advantage = 1 - 1 / q ^ d`).** For
any `d, q, b, ℓ`, zero secret and zero error yield exact advantage `1 - (q κ ^ d κ : ℝ≥0)⁻¹`
between `circularRealEnsemble` and `circularIdealEnsemble`. -/
theorem advantage_bfvRelinZeroBody_circular_eq_one_sub_inv (d q b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (κ : ℕ) :
    Game.advantage
      (distinguishingGame (circularRealEnsemble d q b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) κ) (bfvRelinZeroBodyDistinguisher κ))
      (distinguishingGame (circularIdealEnsemble d q ℓ κ) (bfvRelinZeroBodyDistinguisher κ)) =
      1 - (q κ ^ d κ : ℝ≥0)⁻¹ := by
  have henc (rlk : KeySwitchKey (d κ) (q κ) (ℓ κ))
      (p : Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) × (Fin 1 → Fin (d κ) → ZMod (q κ))) :
      bfvRelinZeroBodyDistinguisher κ (encodeRelinAndSample rlk (ModuleLWE.encodeSample p)) =
        pure (decide (p.2 = 0)) := by
    simp only [bfvRelinZeroBodyDistinguisher, bfvZeroBodyDistinguisher, encodeRelinAndSample,
      ModuleLWE.encodeSample, Decoder.decode_enc]
    congr 1
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
    simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, beq_iff_eq,
      ZMod.val_eq_zero, flattenPolyVec, Function.comp_apply, Function.uncurry]
    rw [← finProdFinEquiv.forall_congr_left (p := fun x => p.2 x.1 x.2 = 0)]
    simp only [Prod.forall, funext_iff, Pi.zero_apply]
  have hreal : distinguishingGame (circularRealEnsemble d q b ℓ
      (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) κ) (bfvRelinZeroBodyDistinguisher κ) =
      PMF.pure true := by
    simp only [distinguishingGame_eq_bind, circularRealEnsemble, pmf_norm, henc,
      ProbComp.eval_pure, ModuleLWE.sample, moduleSISMap_zero, add_zero, decide_true,
      PMF.bind_const]
  have hideal : (distinguishingGame (circularIdealEnsemble d q ℓ κ)
      (bfvRelinZeroBodyDistinguisher κ)) true = (q κ ^ d κ : ENNReal)⁻¹ := by
    simp only [distinguishingGame_eq_bind, circularIdealEnsemble, pmf_norm, henc,
      ProbComp.eval_pure, PMF.bind_const, PMF.bind_apply, PMF.uniformOfFintype_apply,
      tsum_fintype, Fintype.sum_prod_type, PMF.pure_apply]
    have hcard : (Fintype.card (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ))) : ENNReal) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Fintype.card_prod, ZMod.card, Finset.sum_ite_eq',
      ENNReal.mul_inv (Or.inl hcard) (Or.inl (ENNReal.natCast_ne_top _)),
      ← mul_assoc, ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _)]
  rw [hreal, Game.advantage_comm, Game.advantage_pure_true, Game.failProbability_eq,
    Game.succProbability, hideal]
  simp

/-- Refute any finite-control circular-security bound `ε` strictly below `1 - (q κ ^ d κ)⁻¹`
under zero secret and zero noise without parameter-computability hypotheses. -/
theorem not_circularControlWithin_zeroSecretZeroNoise_of_lt (d q b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hε : ∀ B, PolynomiallyBounded B.profile → ∃ κ, ε κ B < 1 - (q κ ^ d κ : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      WithinDistinguisherControl ε :=
  not_controlWithin_of_ppt_adv isPPT_bfvRelinZeroBodyDistinguisher
    (advantage_bfvRelinZeroBody_circular_eq_one_sub_inv d q b ℓ) hε

/-- **Unconditional joint `(rlk, ct)` zero-secret noiseless break (`advantage = 1`).** With an
unscaled relinearization key present, zero secret and zero error distinguish `0` from `1` with
advantage `1` at `κ` whenever `1 ≤ d κ` and `2 ≤ t κ ≤ q κ`. -/
theorem advantage_bfvRelinZeroBody_zeroSecretZeroNoise_eq_one (d q t b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (κ : ℕ) (hd : 1 ≤ d κ) (ht : 2 ≤ t κ) (htq : t κ ≤ q κ) :
    Game.advantage
      (distinguishingGame (relinEncodedEnsemble d q t b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) κ)
        (bfvRelinZeroBodyDistinguisher κ))
      (distinguishingGame (relinEncodedEnsemble d q t b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) κ)
        (bfvRelinZeroBodyDistinguisher κ)) = 1 := by
  have hrelin (m : (k : ℕ) → Negacyclic (ZMod (t k)) (d k)) :
      distinguishingGame (relinEncodedEnsemble d q t b ℓ (fun _ => PMF.pure 0)
        (fun _ => PMF.pure 0) m κ) (bfvRelinZeroBodyDistinguisher κ) =
        distinguishingGame (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) m κ)
          (bfvZeroBodyDistinguisher κ) := by
    simp only [distinguishingGame_eq_bind, relinEncodedEnsemble, withRelinKeyLaw, encodedEnsemble,
      ciphertextLaw, shiftCtLaw, polyLaw, pmf_norm, bfvRelinZeroBodyDistinguisher,
      encodeRelinAndSample, Decoder.decode_enc, Pi.zero_apply,
      show Negacyclic.ofCoeffs (0 : Fin (d κ) → ZMod (q κ)) = 0 from rfl,
      bfvZeroBodyDistinguisher, ProbComp.eval_pure, PMF.bind_const]
  simpa only [hrelin] using advantage_bfvZeroBody_zeroSecretZeroNoise_eq_one d q t κ hd ht htq

/-- No finite-control bound `ε` strictly below `1` on polynomially bounded profiles can hold for
joint `(rlk, ct)` zero-secret noiseless BFV whenever `1 ≤ d κ` and `2 ≤ t κ ≤ q κ`. -/
theorem not_relinOneTimeControlWithin_zeroSecretZeroNoise_of_lt_one (d q t b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hd : ∀ κ, 1 ≤ d κ) (ht : ∀ κ, 2 ≤ t κ) (htq : ∀ κ, t κ ≤ q κ)
    {ε : ℕ → ControlProfile → ℝ≥0} (hε : ∀ B, PolynomiallyBounded B.profile → ∃ κ, ε κ B < 1) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (relinEncodedEnsemble d q t b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame (relinEncodedEnsemble d q t b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ))
      WithinDistinguisherControl ε :=
  not_controlWithin_of_ppt_adv isPPT_bfvRelinZeroBodyDistinguisher
    (fun κ => advantage_bfvRelinZeroBody_zeroSecretZeroNoise_eq_one d q t b ℓ κ
      (hd κ) (ht κ) (htq κ)) hε

/-- Joint `(rlk, ct)` zero-secret noiseless BFV is never `ComputationallyIndistinguishable` when
`1 ≤ d κ` and `2 ≤ t κ ≤ q κ`. -/
theorem not_relinOneTime_indistinguishable_zeroSecretZeroNoise (d q t b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hd : ∀ κ, 1 ≤ d κ) (ht : ∀ κ, 2 ≤ t κ) (htq : ∀ κ, t κ ≤ q κ) :
    ¬ ComputationallyIndistinguishable
      (relinEncodedEnsemble d q t b ℓ (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 0))
      (relinEncodedEnsemble d q t b ℓ (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 1)) :=
  fun h => not_negligible_const one_ne_zero
    ((h bfvRelinZeroBodyDistinguisher isPPT_bfvRelinZeroBodyDistinguisher).congr
      fun κ => advantage_bfvRelinZeroBody_zeroSecretZeroNoise_eq_one d q t b ℓ κ
        (hd κ) (ht κ) (htq κ))

end Cslib.Crypto.RLWE.BFV
