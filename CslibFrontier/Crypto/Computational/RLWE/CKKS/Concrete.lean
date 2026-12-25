/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.Module.Concrete
public import CslibFrontier.Crypto.Computational.RLWE.CKKS

import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete CKKS correctness, scalar `EvalMod` regimes, finite-control security, and sharpness

This module develops concrete, finite-parameter correctness regimes, explicit finite-control
security reductions from rank-1 Module-LWE, and sharpness / break witnesses for CKKS homomorphic
encryption (`CslibFrontier/Crypto/Computational/RLWE/CKKS.lean`).

1. **Approximate encoding, fresh decryption, and leveled circuit regimes**: strict `< ε` bounds
   (`decode_encode_error_lt`, `encrypt_decrypt_approx_error_lt`, `circuit_approx_eval_error_lt`)
   under explicit thresholds `2 ^ m < 2 * Δ * ε`, `2 ^ m / 2 + errBound < Δ * ε`, and
   `c.errorBound P inMag < P.Δ ℓ * ε`, wrapping `decode_encode_error_le`,
   `decrypt_approx_error_le`, and `approx_eval_error_le`.
2. **Real-input scalar `EvalMod` rational regimes**: `evalModRealScalarError` and the `π`-free
   rational-coefficient upper envelope `evalModRealScalarUpperApprox` (using `3 < π < 3.15` via
   `Real.pi_gt_three` and `Real.pi_lt_d2`), giving `< τ` real-input scalar error-budget steps for
   `evalMod_realScalar_error_le` (`x_c2s, y₀ : ℝ` only; no ciphertext or `SlotToCoeff` bridge).
3. **Self-contained finite-control security without constructed-reduction premises**: using
   `WithinModuleLWEControl` (`CslibFrontier.Crypto.Computational.LWE.Module.Concrete`) and
   `ControlTime.prepareControlProfile`
   (`CslibFrontier.Computability.Probabilistic.ControlTime.Composition`), proves
   `ckksOneTime_controlWithin_uniform_of_moduleLWE` and `ckksOneTime_controlWithin_of_moduleLWE`
   directly from `exists_withinControlProfile_prepare` and `computableInPolyTime_shiftWord` with no
   caller-supplied reduction or resource-mapping assumptions, and recovers asymptotic
   `ComputationallyIndistinguishable` (`oneTime_indistinguishable_of_controlWithin`).
4. **Concrete sharpness and break witnesses**:
   * Using `ModuleLWE.parityAtOneWord` / `ModuleLWE.parityAtOneDistinguisher`
     (`a(1) ≡ 0 ∧ b(1) ≡ 0 (mod 2)`), for every `1 ≤ d`, every even modulus `2 ∣ q`
     (`[NeZero q]`), every secret law, and zero noise, achieves exact two-message advantage
     `1 / 2` on CKKS ciphertexts (refuting any `< 1 / 2` concrete bound and asymptotic
     `ComputationallyIndistinguishable` even for growing `d, q`).
   * `coeffZeroEqZeroDistinguisher`: an input-reading `IsPPT` zero-secret zero-noise attacker
     achieving advantage `1` for every `2 ≤ q` (including odd moduli).
   * Sharpness of the `δ ≤ 1 / 2` threshold for `doubleAngleStep_step_error_le`
     (`doubleAngleStep_divergence_gt_one_half`), paired with checked boundary witnesses for encoding
     margin and decryption wrap-around.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.evalModRealScalarError`, `evalModRealScalarUpperApprox`: exact and
  `π`-free rational-coefficient error budgets for the real-input scalar `EvalMod` step.
* `Cslib.Crypto.RLWE.CKKS.coeffZeroEqZeroWord`, `coeffZeroEqZeroDistinguisher`: `IsPPT`
  zero-secret zero-noise coefficient-`0` attacker.

## Main results

* `Cslib.Crypto.RLWE.CKKS.decode_encode_error_lt`, `encrypt_decrypt_approx_error_lt`,
  `circuit_approx_eval_error_lt`, `evalModRealScalarError_le_upperApprox`,
  `evalMod_realScalar_error_lt`: concrete precision and real-input scalar `EvalMod` regimes.
* `Cslib.Crypto.RLWE.CKKS.ckksOneTime_controlWithin_uniform_of_moduleLWE`,
  `ckksOneTime_controlWithin_of_moduleLWE`, `oneTime_indistinguishable_of_controlWithin`:
  self-contained finite-control transfers and asymptotic recovery.
* `Cslib.Crypto.RLWE.CKKS.ckksOneTime_advantage_parityAtOne_eq_half`,
  `not_ckksOneTime_controlWithin_of_evenMod_zeroNoise`,
  `not_ckksOneTime_indistinguishable_of_evenMod_zeroNoise`,
  `not_ckksOneTime_indistinguishable_of_zeroSecret_zeroNoise`: concrete and asymptotic breaks.
* `Cslib.Crypto.RLWE.CKKS.doubleAngleStep_divergence_gt_one_half`: sharpness of the `δ ≤ 1 / 2`
  real double-angle condition.

## References

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of
  Approximate Numbers*, Section 3 & Appendix][CheonKimKimSong2017]
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate
  Homomorphic Encryption*, Section 4][CheonHanKimKimSong2018]
* [A. Langlois and D. Stehlé, *Worst-case to average-case reductions for module lattices*,
  Section 4][LangloisStehle2015]
-/

public section

open scoped NNReal

namespace Cslib.Crypto.RLWE.CKKS

open Probability Probability.PMF Turing.MultiTapeTM Cslib.Encoding
open scoped _root_.Matrix

/-! ### Section 1: Concrete approximate correctness and real-input scalar `EvalMod` regimes -/

section Correctness

/-- Strict slotwise encoding/decoding error bound `< ε` when `(2 ^ m : ℝ) < 2 * Δ * ε`. -/
theorem decode_encode_error_lt {m : ℕ} (hm : 1 ≤ m) {Δ ε : ℝ} (hΔ : 0 < Δ)
    (hreg : (2 ^ m : ℝ) < 2 * Δ * ε) (z : Fin (2 ^ m / 2) → ℂ) (j : Fin (2 ^ m / 2)) :
    ‖decode (pow_ne_zero m two_ne_zero) Δ (encode hm Δ z) j - z j‖ < ε := by
  refine (decode_encode_error_le hm hΔ z j).trans_lt ?_
  rw [div_lt_iff₀ (by positivity), Nat.cast_pow, Nat.cast_ofNat, mul_comm ε (2 * Δ)]
  exact hreg

/-- Fresh encryption/decryption guarantees slotwise approximation error `< ε` under exact
phase, no-wrap modulus bound, and `d / 2 + errBound < Δ * ε`. -/
theorem encrypt_decrypt_approx_error_lt {m q : ℕ} (hm : 1 ≤ m) {Δ errBound ε : ℝ}
    (hΔ : 0 < Δ) (s : Negacyclic (ZMod q) (2 ^ m)) (a : Negacyclic (ZMod q) (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ) (e : Negacyclic ℤ (2 ^ m))
    (hnowrap : ∀ i : Fin (2 ^ m),
      |((encode hm Δ z + e).coeffs i : ℝ)| < (q : ℝ) / 2)
    (herr : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ errBound)
    (hreg : (2 ^ m : ℝ) / 2 + errBound < Δ * ε)
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) Δ s
        (encrypt s a (encode hm Δ z) e) j - z j‖ < ε := by
  have hd : 2 ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hbound : ∀ k : Fin (2 ^ m / 2),
      ‖embedInt hd (encode hm Δ z + e) k - (Δ : ℂ) * z k‖ ≤
        (2 ^ m : ℝ) / 2 + errBound := fun k => by
    have hsplit : embedInt hd (encode hm Δ z + e) k - (Δ : ℂ) * z k =
        (embedInt hd (encode hm Δ z) k - (Δ : ℂ) * z k) + embedInt hd e k := by
      simp only [map_add, Pi.add_apply]
      ring
    rw [hsplit]
    have h1 := norm_embedInt_encode_sub_le hm hΔ z k
    have hcast : ((2 ^ m : ℕ) : ℝ) / 2 = (2 ^ m : ℝ) / 2 := by push_cast; rfl
    rw [hcast] at h1
    exact (norm_add_le _ _).trans (add_le_add h1 (herr k))
  have hdec := decrypt_approx_error_le hd hΔ s (encrypt s a (encode hm Δ z) e)
    (encode hm Δ z + e) z (phase_encrypt s a (encode hm Δ z) e) hnowrap hbound j
  exact hdec.trans_lt ((div_lt_iff₀ hΔ).mpr (by simpa [mul_comm] using hreg))

/-- Strict `< ε` leveled circuit evaluation guarantee under no-wrap and concrete error margin. -/
theorem circuit_approx_eval_error_lt {m ℓ : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (s : Negacyclic ℤ (2 ^ m))
    (rlk rotk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (inputs : ℕ → ℕ → Fin (2 ^ m / 2) → ℂ) (inMag : ℕ → ℕ → ℝ)
    (inCt : (k : ℕ) → ℕ → Ciphertext (2 ^ m) (P.q k))
    (hkeys : P.ValidKeys s rlk rotk) (hinCt : P.ValidInputs hm s inputs inCt)
    (hinMag : ∀ k idx j, ‖inputs k idx j‖ ≤ inMag k idx)
    (c : Circuit m ℓ)
    (hnowrap : P.Δ ℓ * c.plainBound inMag + c.errorBound P inMag < (P.q ℓ : ℝ) / 2)
    {ε : ℝ} (hreg : c.errorBound P inMag < P.Δ ℓ * ε) (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.castPoly s)
        (Circuit.evalCt P rlk rotk inCt c) j -
      Circuit.evalPlain hm inputs c j‖ < ε := by
  refine (approx_eval_error_le hm P s rlk rotk inputs inMag inCt hkeys hinCt hinMag
    c hnowrap j).trans_lt ?_
  rw [div_lt_iff₀ (P.Δ_pos ℓ)]
  simpa only [mul_comm (P.Δ ℓ) ε] using hreg

/-- Exact real-input scalar analytic `EvalMod` modular-reduction error budget (`x_c2s, y₀ : ℝ`). -/
@[expose] noncomputable def evalModRealScalarError (q ε : ℝ) (r : ℕ) (δ₀ ε_c2s ε_eval : ℝ) : ℝ :=
  2 * Real.pi ^ 2 / (3 * q ^ 2) * ε ^ 3 + q / (2 * Real.pi) * (5 ^ r * δ₀) + ε_c2s + ε_eval

/-- A `π`-free rational-coefficient upper envelope on `evalModRealScalarError`, valid for `0 < q`,
`0 ≤ ε`, and `0 ≤ δ₀` via `3 < π < 63 / 20`. -/
@[expose] noncomputable def evalModRealScalarUpperApprox (q ε : ℝ) (r : ℕ)
    (δ₀ ε_c2s ε_eval : ℝ) : ℝ :=
  (1323 : ℝ) / 200 * ε ^ 3 / q ^ 2 + q / 6 * (5 ^ r * δ₀) + ε_c2s + ε_eval

/-- `evalModRealScalarError` is bounded above by the `π`-free rational-coefficient envelope
`evalModRealScalarUpperApprox`. -/
theorem evalModRealScalarError_le_upperApprox {q ε : ℝ} {r : ℕ} {δ₀ ε_c2s ε_eval : ℝ}
    (hq : 0 < q) (hε : 0 ≤ ε) (hδ₀ : 0 ≤ δ₀) :
    evalModRealScalarError q ε r δ₀ ε_c2s ε_eval ≤
      evalModRealScalarUpperApprox q ε r δ₀ ε_c2s ε_eval := by
  unfold evalModRealScalarError evalModRealScalarUpperApprox
  have hpi_le : Real.pi ≤ 63 / 20 := by
    have h : Real.pi < 3.15 := Real.pi_lt_d2
    linarith
  have hpi_ge : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have hterm1 : 2 * Real.pi ^ 2 / (3 * q ^ 2) * ε ^ 3 ≤ 1323 / 200 * ε ^ 3 / q ^ 2 := by
    have hsq : 2 * Real.pi ^ 2 ≤ 3 * (1323 / 200 : ℝ) := by
      have h : Real.pi ^ 2 ≤ (63 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_le 2
      linarith
    have hcoeff : 2 * Real.pi ^ 2 / (3 * q ^ 2) ≤ (1323 / 200 : ℝ) / q ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h := mul_le_mul_of_nonneg_right hsq (sq_nonneg q)
      linarith
    calc 2 * Real.pi ^ 2 / (3 * q ^ 2) * ε ^ 3
        ≤ (1323 / 200 : ℝ) / q ^ 2 * ε ^ 3 := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = 1323 / 200 * ε ^ 3 / q ^ 2 := by ring
  have hterm2 : q / (2 * Real.pi) * (5 ^ r * δ₀) ≤ q / 6 * (5 ^ r * δ₀) := by
    have hcoeff : q / (2 * Real.pi) ≤ q / 6 :=
      div_le_div_of_nonneg_left hq.le (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  linarith

/-- Intermediate strict `< τ` real-input scalar analytic `EvalMod` error-budget step (not a
ciphertext-level bootstrapping theorem: `x_c2s` and `y₀` are real-only, no `Ciphertext`/
`diagLinear`/`SlotToCoeff` bridge is proved, and any complex imaginary-part amplification must be
absorbed into `ε_eval`), checked via `evalModRealScalarUpperApprox`. -/
theorem evalMod_realScalar_error_lt {q m ε x x_c2s ε_c2s y₀ δ₀ ε_eval τ : ℝ}
    {k : ℤ} {r : ℕ} {out_eval : ℂ}
    (hq : 0 < q) (hx : x = m + k * q) (hm : |m| ≤ ε) (hc2s : |x_c2s - x| ≤ ε_c2s)
    (hy : |y₀ - Real.cos ((2 * Real.pi * x_c2s / q - Real.pi / 2) / 2 ^ r)| ≤ δ₀)
    (hδ : r ≠ 0 → 5 ^ (r - 1) * δ₀ ≤ 1 / 2)
    (heval : ‖out_eval - ↑(q / (2 * Real.pi) * doubleAngleStep^[r] y₀)‖ ≤ ε_eval)
    (hreg : evalModRealScalarUpperApprox q ε r δ₀ ε_c2s ε_eval < τ) :
    ‖out_eval - ↑m‖ < τ := by
  have hε : 0 ≤ ε := (abs_nonneg m).trans hm
  have hδ₀ : 0 ≤ δ₀ := (abs_nonneg _).trans hy
  have herr := evalMod_realScalar_error_le hq hx hm hc2s hy hδ heval
  exact herr.trans_lt ((evalModRealScalarError_le_upperApprox hq hε hδ₀).trans_lt hreg)

end Correctness

/-! ### Section 2: Finite-control CKKS security transfers and asymptotic recovery -/

section Security

/-- Rank-1 `ModuleLWE` distinguisher that shifts an encoded RLWE ciphertext by `mCoeffs`
and invokes the ciphertext distinguisher `W`. -/
private def ckksToModuleLWEReduction (d q : ℕ → ℕ) (mCoeffs : ℕ → List ℕ)
    (W : Distinguisher) : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) d q :=
  ModuleLWE.Distinguisher.ofWords fun κ w => W κ (shiftWord (q κ) (mCoeffs κ) w)

/-- Lifting `WithinDistinguisherControl` through `shiftWord` into `WithinModuleLWEControl`
with constants depending only on `(d, q, mCoeffs)`, never on the distinguisher `W`. -/
private lemma exists_withinModuleLWEControl_shiftWord (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ∃ kGlue sGlue c dGlue, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ : ℕ) (B : Probability.ControlTime.ControlProfile) (W : Distinguisher),
        WithinDistinguisherControl κ B W →
          WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q κ
            (Probability.ControlTime.prepareControlProfile kGlue sGlue c dGlue B)
            (ckksToModuleLWEReduction d q mCoeffs W) := by
  let prepare : ModuleLWE.Input (fun _ => 1) (fun _ => 1) d q → ℕ × List Bool :=
    fun x => (x.secParam, shiftWord (q x.secParam) (mCoeffs x.secParam)
      (ModuleLWE.encodeSample (x.matrix, x.target)))
  have hpair : ComputableInPolyTime
      (fun p : ℕ × List Bool => (p.1, shiftWord (q p.1) (mCoeffs p.1) p.2))
      (encProd encUnary encBits) (encProd encUnary encBits) :=
    (ComputableInPolyTime.fst encUnary encBits).prod (computableInPolyTime_shiftWord hq hm)
  have hprep : ComputableInPolyTime prepare
      (ModuleLWE.encInput (fun _ => 1) (fun _ => 1) d q) (encProd encUnary encBits) :=
    hpair.comp (ComputableInPolyTime.of_eq (f := ModuleLWE.Input.words) fun _ => rfl)
  rcases Probability.ControlTime.exists_withinControlProfile_prepare
      (output := encBool) hprep with
    ⟨kGlue, sGlue, c, dGlue, hc, hd, hlift⟩
  exact ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W hW => hlift κ B (fun p => W p.1 p.2) hW⟩

private lemma ckksEncodedGame_eq_moduleLWEReal {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m : Negacyclic ℤ d)
    (W : List Bool → ProbComp Bool) :
    distinguishingGame
        (PMF.map encodeCiphertext
          (ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m)) W =
      ModuleLWE.realGame secretLaw errorLaw fun A b =>
        W (shiftWord q (coeffResidues (Negacyclic.castPoly m : Negacyclic (ZMod q) d))
          (ModuleLWE.encodeSample (A, b))) := by
  rw [distinguishingGame, Game.withSetup, ciphertextLaw_eq]
  change (PMF.map encodeCiphertext (shiftCtLaw (polyLaw secretLaw) (polyLaw errorLaw)
    (Negacyclic.castPoly m : Negacyclic (ZMod q) d))).bind _ = _
  rw [shiftCtLaw_eq_moduleLWE_map]
  simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ModuleLWE.sampleLaw,
    Bind.bind, Pure.pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
  have hsw (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
      encodeCiphertext (shiftCt (Negacyclic.castPoly m : Negacyclic (ZMod q) d)
        (pairToCtEquiv d q p)) =
      shiftWord q (coeffResidues (Negacyclic.castPoly m : Negacyclic (ZMod q) d))
        (ModuleLWE.encodeSample p) :=
    (shiftWord_encodeSample (Negacyclic.castPoly m : Negacyclic (ZMod q) d) p).symm
  simp_rw [hsw]
  exact congrArg secretLaw.bind (funext fun s => PMF.bind_comm _ _ _)

private lemma ckksUniformGame_eq_moduleLWERandom (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (m : (κ : ℕ) → Negacyclic ℤ (d κ)) (κ : ℕ) (W : List Bool → ProbComp Bool) :
    distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) W =
      ModuleLWE.randomGame (m := 1) (d := 1) (n := d κ) (q := q κ) fun A b =>
        W (shiftWord (q κ)
          (coeffResidues (Negacyclic.castPoly (m κ) : Negacyclic (ZMod (q κ)) (d κ)))
          (ModuleLWE.encodeSample (A, b))) := by
  rw [distinguishingGame, Game.withSetup, ModuleLWE.uniformEnsemble,
    ← uniform_map_shiftSample (Negacyclic.castPoly (m κ) : Negacyclic (ZMod (q κ)) (d κ)),
    PMF.map_comp, PMF.bind_map, ModuleLWE.randomGame_eq]
  congr 1
  funext p
  dsimp only [Function.comp_apply]
  rw [shiftWord_encodeSample]

private lemma ckksOneTime_uniform_step (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Negacyclic ℤ (d κ))
    {ε_lwe : ℕ → Probability.ControlTime.ControlProfile → NNReal}
    (hlwe : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) ε_lwe)
    (κ : ℕ) (B' : Probability.ControlTime.ControlProfile) (W : Distinguisher)
    (hlift : WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q κ B'
      (ckksToModuleLWEReduction d q (fun κ =>
        coeffResidues (Negacyclic.castPoly (m κ) : Negacyclic (ZMod (q κ)) (d κ))) W)) :
    Game.advantage
        (distinguishingGame (encodedEnsemble d q
          (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m κ) (W κ))
        (distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ)
          (W κ)) ≤
      ε_lwe κ B' := by
  let D := ckksToModuleLWEReduction d q
    (fun κ => coeffResidues (Negacyclic.castPoly (m κ) : Negacyclic (ZMod (q κ)) (d κ))) W
  have hreal : distinguishingGame (encodedEnsemble d q
      (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m κ) (W κ) =
      ModuleLWE.realGame (secret κ) (error κ) (D κ) := by
    rw [encodedEnsemble_eq]
    exact ckksEncodedGame_eq_moduleLWEReal (secret κ) (error κ) (m κ) (W κ)
  have hrand : distinguishingGame
      (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ) =
      ModuleLWE.randomGame (D κ) :=
    ckksUniformGame_eq_moduleLWERandom d q m κ (W κ)
  rw [hreal, hrand]
  exact hlwe κ B' D hlift

/-- Self-contained finite-control indistinguishability of a single CKKS encoded ciphertext
ensemble against `ModuleLWE.uniformEnsemble`, requiring no constructed-reduction premise. -/
theorem ckksOneTime_controlWithin_uniform_of_moduleLWE (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime
      (fun κ => coeffResidues (Negacyclic.castPoly (m κ) : Negacyclic (ZMod (q κ)) (d κ)))
      encUnary (encList encNat))
    {ε_lwe : ℕ → Probability.ControlTime.ControlProfile → NNReal}
    (hlwe : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) ε_lwe) :
    ∃ kGlue sGlue c dGlue, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (encodedEnsemble d q (fun κ => polyLaw (secret κ))
            (fun κ => polyLaw (error κ)) m κ) (W κ))
        (fun W κ => distinguishingGame
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
        WithinDistinguisherControl
        fun κ B =>
          ε_lwe κ (Probability.ControlTime.prepareControlProfile kGlue sGlue c dGlue B) := by
  rcases exists_withinModuleLWEControl_shiftWord d q hq hm with
    ⟨kGlue, sGlue, c, dGlue, hc, hd, hlift⟩
  exact ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W hW =>
    ckksOneTime_uniform_step d q secret error m hlwe κ _ W (hlift κ B W hW)⟩

/-- Self-contained finite-control two-message one-time CKKS indistinguishability from
rank-1 `ModuleLWE` without constructed-reduction premises. -/
theorem ckksOneTime_controlWithin_of_moduleLWE (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (Negacyclic.castPoly (m₀ κ) : Negacyclic (ZMod (q κ)) (d κ)))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (Negacyclic.castPoly (m₁ κ) : Negacyclic (ZMod (q κ)) (d κ)))
      encUnary (encList encNat))
    {ε_lwe : ℕ → Probability.ControlTime.ControlProfile → NNReal}
    (hlwe : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) ε_lwe) :
    ∃ kGlue sGlue c dGlue, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (encodedEnsemble d q (fun κ => polyLaw (secret κ))
            (fun κ => polyLaw (error κ)) m₀ κ) (W κ))
        (fun W κ => distinguishingGame
          (encodedEnsemble d q (fun κ => polyLaw (secret κ))
            (fun κ => polyLaw (error κ)) m₁ κ) (W κ))
        WithinDistinguisherControl
        fun κ B =>
          2 * ε_lwe κ (Probability.ControlTime.prepareControlProfile kGlue sGlue c dGlue B) := by
  rcases exists_withinModuleLWEControl_shiftWord d q hq hm₀ with
    ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, hlift₀⟩
  rcases exists_withinModuleLWEControl_shiftWord d q hq hm₁ with
    ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hlift₁⟩
  refine ⟨max k₀ k₁, max s₀ s₁, max c₀ c₁, max d₀ d₁,
    le_trans hc₀ (le_max_left _ _), le_trans hd₀ (le_max_left _ _), fun κ B W hW => ?_⟩
  let B' := Probability.ControlTime.prepareControlProfile
    (max k₀ k₁) (max s₀ s₁) (max c₀ c₁) (max d₀ d₁) B
  have hmono : ∀ {k s c dl} (m : (κ : ℕ) → Negacyclic ℤ (d κ)),
      k ≤ max k₀ k₁ → s ≤ max s₀ s₁ → c ≤ max c₀ c₁ → dl ≤ max d₀ d₁ →
      WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q κ
        (Probability.ControlTime.prepareControlProfile k s c dl B)
        (ckksToModuleLWEReduction d q (fun κ =>
          coeffResidues (Negacyclic.castPoly (m κ) : Negacyclic (ZMod (q κ)) (d κ))) W) →
      WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q κ B'
        (ckksToModuleLWEReduction d q (fun κ =>
          coeffResidues (Negacyclic.castPoly (m κ) : Negacyclic (ZMod (q κ)) (d κ))) W) :=
    fun _ hk hs hc_le hd_le h =>
      h.mono (Nat.add_le_add_left hk _) (Nat.add_le_add_left hs _) fun x => by
        have hglue := Probability.ControlTime.gluePoly_mono hc_le hd_le
          (le_refl (ModuleLWE.encInput (fun _ => 1) (fun _ => 1) d q x).length)
        have hstep := Probability.ControlTime.stepEnvelope_mono B.profile hglue
        simp only [B', Probability.ControlTime.prepareControlProfile,
          Probability.ControlTime.prepareSteps]
        omega
  have hliftA := hmono m₀ (le_max_left k₀ k₁) (le_max_left s₀ s₁)
    (le_max_left c₀ c₁) (le_max_left d₀ d₁) (hlift₀ κ B W hW)
  have hliftB := hmono m₁ (le_max_right k₀ k₁) (le_max_right s₀ s₁)
    (le_max_right c₀ c₁) (le_max_right d₀ d₁) (hlift₁ κ B W hW)
  have hadv0 := ckksOneTime_uniform_step d q secret error m₀ hlwe κ B' W hliftA
  have hadv1 := ckksOneTime_uniform_step d q secret error m₁ hlwe κ B' W hliftB
  exact ((Game.advantage_triangle _
    (distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ)) _).trans
    (add_le_add hadv0 ((Game.advantage_comm _ _).trans_le hadv1))).trans_eq (two_mul _).symm

/-- Asymptotic recovery of `ComputationallyIndistinguishable` for CKKS ciphertexts directly
from finite-control `ModuleLWE` security (zero constructed-reduction premises). -/
theorem oneTime_indistinguishable_of_controlWithin (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (Negacyclic.castPoly (m₀ κ) : Negacyclic (ZMod (q κ)) (d κ)))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (Negacyclic.castPoly (m₁ κ) : Negacyclic (ZMod (q κ)) (d κ)))
      encUnary (encList encNat))
    {ε_lwe : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hlwe : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) ε_lwe)
    (hneg : ∀ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun κ => ε_lwe κ B) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q (fun κ => polyLaw (secret κ))
        (fun κ => polyLaw (error κ)) m₀)
      (encodedEnsemble d q (fun κ => polyLaw (secret κ))
        (fun κ => polyLaw (error κ)) m₁) := by
  rcases ckksOneTime_controlWithin_of_moduleLWE d q secret error m₀ m₁ hq hm₀ hm₁ hlwe with
    ⟨kGlue, sGlue, c, dGlue, _, _, hconc⟩
  refine indistinguishable_of_controlWithin hconc fun B hB => ?_
  have hpoly : PolynomiallyBounded
      (Probability.ControlTime.prepareControlProfile kGlue sGlue c dGlue B).profile :=
    Probability.ControlTime.polynomiallyBounded_prepareSteps hB
  exact (hneg _ hpoly).const_mul 2

end Security

/-! ### Section 3: Concrete sharpness and parameter-break witnesses -/

section Sharpness

private lemma encrypt_parityAtOne_word (d q : ℕ) [NeZero q] (hd : 1 ≤ d) (h2 : 2 ∣ q)
    (s a : Negacyclic (ZMod q) d) (m : Negacyclic ℤ d) :
    ModuleLWE.parityAtOneWord (encodeCiphertext (encrypt s a m 0)) =
      (decide (ModuleLWE.evalMod2 q d h2 a = 0) &&
        decide (ModuleLWE.evalMod2 q d h2 (Negacyclic.castPoly m) = 0)) := by
  let A : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) := Matrix.of fun _ _ => a.coeffs
  let b : Fin 1 → Fin d → ZMod q := fun _ => (a * s + Negacyclic.castPoly m).coeffs
  have hpair : encodeCiphertext (encrypt s a m 0) = ModuleLWE.encodeSample (A, b) := by
    rw [encrypt_eq]
    simp only [encodeCiphertext, pairToCtEquiv, map_zero, add_zero]
    rfl
  rw [hpair, ModuleLWE.parityAtOneWord_encodeSample d q hd h2]
  have ha0 : Negacyclic.ofCoeffs (A 0 0) = a := by ext i; simp [A]
  have hb0 : Negacyclic.ofCoeffs (b 0) = a * s + Negacyclic.castPoly m := by ext i; simp [b]
  rw [ha0, hb0, ModuleLWE.evalMod2_add, ModuleLWE.evalMod2_mul]
  by_cases ha : ModuleLWE.evalMod2 q d h2 a = 0 <;> simp [ha]

private lemma distinguishingGame_zeroNoise_pure {d q : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (m : Negacyclic ℤ d)
    (w : List Bool → Bool) :
    distinguishingGame (PMF.map encodeCiphertext (ciphertextLaw secretLaw (PMF.pure 0) m))
        (fun bs => pure (w bs)) true =
      (secretLaw.bind fun s =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          PMF.pure (w (encodeCiphertext (encrypt s a m 0)))) true := by
  have hzero : PMF.pure (0 : Negacyclic (ZMod q) d) =
      (PMF.pure (0 : Negacyclic ℤ d)).map Negacyclic.castPoly := by simp
  rw [distinguishingGame, Game.withSetup, hzero, ciphertextLaw_eq_encrypt]
  simp only [ProbComp.eval_pure]
  simp only [Bind.bind, Pure.pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]

private lemma encrypt_parityAtOne_prob (d q : ℕ) [NeZero q] (hd : 1 ≤ d) (h2 : 2 ∣ q)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (m : Negacyclic ℤ d) (κ : ℕ) :
    distinguishingGame
        (PMF.map encodeCiphertext (ciphertextLaw secretLaw (PMF.pure 0) m))
        (ModuleLWE.parityAtOneDistinguisher κ) true =
      if ModuleLWE.evalMod2 q d h2 (Negacyclic.castPoly m) = 0 then (1 / 2 : ENNReal) else 0 := by
  change distinguishingGame
      (PMF.map encodeCiphertext (ciphertextLaw secretLaw (PMF.pure 0) m))
      (fun bs => pure (ModuleLWE.parityAtOneWord bs)) true = _
  rw [distinguishingGame_zeroNoise_pure]
  have hinner : ∀ s : Negacyclic (ZMod q) d,
      ((uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        PMF.pure (ModuleLWE.parityAtOneWord (encodeCiphertext (encrypt s a m 0)))) true =
      if ModuleLWE.evalMod2 q d h2 (Negacyclic.castPoly m) = 0 then (1 / 2 : ENNReal) else 0 :=
    fun s => by
    have hfun :
        (fun a => PMF.pure (ModuleLWE.parityAtOneWord (encodeCiphertext (encrypt s a m 0)))) =
        fun a => PMF.pure (decide (ModuleLWE.evalMod2 q d h2 a = 0) &&
          decide (ModuleLWE.evalMod2 q d h2 (Negacyclic.castPoly m) = 0)) := by
      funext a
      rw [encrypt_parityAtOne_word d q hd h2 s a m]
    rw [hfun]
    by_cases hm : ModuleLWE.evalMod2 q d h2 (Negacyclic.castPoly m) = 0
    · simp only [hm, decide_true, Bool.and_true, ↓reduceIte]
      exact ModuleLWE.uniform_evalMod2_zero_prob d q hd h2
    · simp only [hm, decide_false, Bool.and_false, ↓reduceIte, PMF.bind_apply, PMF.pure_apply,
        mul_ite, mul_one, mul_zero]
      simp
  rw [PMF.bind_apply]
  have hsum : (∑' s : Negacyclic (ZMod q) d,
      secretLaw s * ((uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        PMF.pure (ModuleLWE.parityAtOneWord (encodeCiphertext (encrypt s a m 0)))) true) =
      if ModuleLWE.evalMod2 q d h2 (Negacyclic.castPoly m) = 0 then (1 / 2 : ENNReal) else 0 := by
    simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  exact hsum

/-- Exact `1 / 2` concrete advantage of `ModuleLWE.parityAtOneDistinguisher` on CKKS one-time
encryption with even modulus `2 ∣ q`, `1 ≤ d`, arbitrary secret law, and zero noise. -/
theorem ckksOneTime_advantage_parityAtOne_eq_half (d q : ℕ) [NeZero q] (hd : 1 ≤ d)
    (h2 : 2 ∣ q) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (m₀ m₁ : Negacyclic ℤ d)
    (hm₀ : ModuleLWE.evalMod2 q d h2 (Negacyclic.castPoly m₀) = 0)
    (hm₁ : ModuleLWE.evalMod2 q d h2 (Negacyclic.castPoly m₁) = 1) (κ : ℕ) :
    Game.advantage
      (distinguishingGame
        (PMF.map encodeCiphertext (ciphertextLaw secretLaw (PMF.pure 0) m₀))
        (ModuleLWE.parityAtOneDistinguisher κ))
      (distinguishingGame
        (PMF.map encodeCiphertext (ciphertextLaw secretLaw (PMF.pure 0) m₁))
        (ModuleLWE.parityAtOneDistinguisher κ)) = 1 / 2 := by
  have hp0 := encrypt_parityAtOne_prob d q hd h2 secretLaw m₀ κ
  have hp1 := encrypt_parityAtOne_prob d q hd h2 secretLaw m₁ κ
  simp only [hm₀, ↓reduceIte, hm₁, (by decide : (1 : ZMod 2) ≠ 0)] at hp0 hp1
  have hp0n : (distinguishingGame
      (PMF.map encodeCiphertext (ciphertextLaw secretLaw (PMF.pure 0) m₀))
      (ModuleLWE.parityAtOneDistinguisher κ) true).toNNReal = 1 / 2 := by
    rw [hp0, show (1 / 2 : ENNReal) = ((1 / 2 : ℝ≥0) : ENNReal) by norm_num, ENNReal.toNNReal_coe]
  have hp1n : (distinguishingGame
      (PMF.map encodeCiphertext (ciphertextLaw secretLaw (PMF.pure 0) m₁))
      (ModuleLWE.parityAtOneDistinguisher κ) true).toNNReal = 0 := by
    rw [hp1]; simp
  rw [Game.advantage, Game.succProbability, Game.succProbability, hp0n, hp1n, NNReal.nnDist_eq]
  norm_num

/-- Concrete security break: no concrete `IndistinguishableWithin ... WithinDistinguisherControl`
bound strictly below `1 / 2` can hold when `2 ∣ q`, `1 ≤ d`, and noise is zero, even for arbitrary
secret distributions. -/
theorem not_ckksOneTime_controlWithin_of_evenMod_zeroNoise (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic ℤ (d κ))
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (κ : ℕ) (hd : 1 ≤ d κ) (h2 : 2 ∣ q κ)
    (hm₀ : ModuleLWE.evalMod2 (q κ) (d κ) h2 (Negacyclic.castPoly (m₀ κ)) = 0)
    (hm₁ : ModuleLWE.evalMod2 (q κ) (d κ) h2 (Negacyclic.castPoly (m₁ κ)) = 1)
    (B : Probability.ControlTime.ControlProfile)
    (hB : WithinDistinguisherControl κ B ModuleLWE.parityAtOneDistinguisher)
    (hε : ε κ B < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (encodedEnsemble d q secret (fun _ => PMF.pure 0) m₀ κ) (W κ))
      (fun W κ => distinguishingGame
        (encodedEnsemble d q secret (fun _ => PMF.pure 0) m₁ κ) (W κ))
      WithinDistinguisherControl ε := by
  intro hconc
  have hle := hconc κ B ModuleLWE.parityAtOneDistinguisher hB
  dsimp only at hle
  rw [encodedEnsemble_eq, encodedEnsemble_eq] at hle
  change (distinguishingGame (PMF.map encodeCiphertext _) _).advantage
    (distinguishingGame (PMF.map encodeCiphertext _) _) ≤ _ at hle
  rw [ckksOneTime_advantage_parityAtOne_eq_half (d κ) (q κ) hd h2 (secret κ)
    (m₀ κ) (m₁ κ) hm₀ hm₁ κ] at hle
  exact not_lt_of_ge hle hε

/-- Asymptotic break: with even moduli `2 ∣ q κ`, `1 ≤ d κ`, and zero noise, CKKS one-time
encryption of `0` vs `1` is NOT computationally indistinguishable for any secret distribution
(even as `d κ` and `q κ` grow with `κ`). -/
theorem not_ckksOneTime_indistinguishable_of_evenMod_zeroNoise (d q : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hd : ∀ κ, 1 ≤ d κ) (h2 : ∀ κ, 2 ∣ q κ)
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ))) :
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble d q secret (fun _ => PMF.pure 0) (fun _ => 0))
      (encodedEnsemble d q secret (fun _ => PMF.pure 0) (fun _ => 1)) := by
  intro hind
  have hppt : Probability.IsPPT Encoding.encBool ModuleLWE.parityAtOneDistinguisher :=
    (ModuleLWE.computableInPolyTime_parityAtOneWord.comp
      (ComputableInPolyTime.snd encUnary encBits)).isPPTOn
  have hneg := hind ModuleLWE.parityAtOneDistinguisher hppt
  refine Cslib.Crypto.not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num) ?_
  have hconst : (fun _ : ℕ => (1 / 2 : ℝ≥0)) = fun κ =>
      Game.advantage
        (distinguishingGame (encodedEnsemble d q secret (fun _ => PMF.pure 0) (fun _ => 0) κ)
          (ModuleLWE.parityAtOneDistinguisher κ))
        (distinguishingGame (encodedEnsemble d q secret (fun _ => PMF.pure 0) (fun _ => 1) κ)
          (ModuleLWE.parityAtOneDistinguisher κ)) := by
    funext κ
    rw [encodedEnsemble_eq, encodedEnsemble_eq]
    exact (ckksOneTime_advantage_parityAtOne_eq_half (d κ) (q κ) (hd κ) (h2 κ) (secret κ)
      0 1 (by simp [ModuleLWE.evalMod2])
      (by simpa using ModuleLWE.evalMod2_one (q κ) (d κ) (hd κ) (h2 κ)) κ).symm
  rw [hconst]
  exact hneg

/-- Coefficient-`0` zero-testing word recognizer for odd/general moduli under zero secret and zero
noise: tests whether `(b 0 ⟨0, hd⟩).val = 0` via `(Nat.bits _).isEmpty`. -/
@[expose] def coeffZeroEqZeroWord (w : List Bool) : Bool :=
  let (_, bResidues) := ModuleLWE.sampleDecoder.decode w
  (Nat.bits (bResidues.headD 0)).isEmpty

/-- Input-reading ciphertext distinguisher running `coeffZeroEqZeroWord`. -/
@[expose] def coeffZeroEqZeroDistinguisher : Distinguisher :=
  fun _ w => pure (coeffZeroEqZeroWord w)

private lemma nat_bits_isEmpty_eq_decide_zero (n : ℕ) :
    (Nat.bits n).isEmpty = decide (n = 0) :=
  Bool.eq_iff_iff.mpr (by simp [List.isEmpty_iff, Nat.bits_eq_nil])

private lemma computableInPolyTime_coeffZeroEqZeroWord :
    ComputableInPolyTime coeffZeroEqZeroWord encBits encBool := by
  have hdec := ModuleLWE.sampleDecoder.computableInPolyTime
  have hb : ComputableInPolyTime (fun w => (ModuleLWE.sampleDecoder.decode w).2.headD 0)
      encBits encNat :=
    (ComputableInPolyTime.headD 0).comp
      ((ComputableInPolyTime.snd encBits (encList encNat)).comp hdec)
  have hisEmpty : ComputableInPolyTime (fun bs : List Bool => bs.isEmpty) encBits encBool :=
    (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.id' (encIn := encBits))
      (ComputableInPolyTime.const [])).of_enc_eq fun bs => by cases bs <;> rfl
  have hbits : ComputableInPolyTime Nat.bits encNat encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (hisEmpty.comp hbits).comp hb

private lemma coeffZeroEqZeroWord_encodeSample (d q : ℕ) (hd : 1 ≤ d)
    (A : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q)) (b : Fin 1 → Fin d → ZMod q) :
    coeffZeroEqZeroWord (ModuleLWE.encodeSample (A, b)) = decide ((b 0 ⟨0, hd⟩).val = 0) := by
  have hdec : ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A, b)) =
      (ModuleSIS.encodeMatrix A, List.ofFn fun c => (flattenPolyVec b c).val) :=
    ModuleLWE.sampleDecoder.decode_enc _
  have hhead : (List.ofFn fun i : Fin d => (b 0 i).val).headD 0 = (b 0 ⟨0, hd⟩).val := by
    cases d with
    | zero => omega
    | succ k => simp [List.ofFn_succ]
  unfold coeffZeroEqZeroWord
  rw [hdec, ModuleLWE.flattenPolyVec_list]
  dsimp only
  rw [hhead, nat_bits_isEmpty_eq_decide_zero]

private lemma coeffZeroEqZero_prob_of_bit (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (m : (κ' : ℕ) → Negacyclic ℤ (d κ')) (res : Bool)
    (hstep : ∀ a : Negacyclic (ZMod (q κ)) (d κ),
      coeffZeroEqZeroWord (encodeCiphertext (encrypt 0 a (m κ) 0)) = res) :
    distinguishingGame (encodedEnsemble d q (fun _ => PMF.pure 0)
      (fun _ => PMF.pure 0) m κ) (coeffZeroEqZeroDistinguisher κ) true =
      (PMF.pure res) true := by
  rw [encodedEnsemble_eq]
  change distinguishingGame
      (PMF.map encodeCiphertext (ciphertextLaw (PMF.pure 0) (PMF.pure 0) (m κ)))
      (fun bs => pure (coeffZeroEqZeroWord bs)) true = _
  rw [distinguishingGame_zeroNoise_pure, PMF.pure_bind]
  simp_rw [hstep]
  simp

private lemma coeffZeroEqZero_prob_zero (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hd : ∀ κ, 1 ≤ d κ) (κ : ℕ) :
    distinguishingGame (encodedEnsemble d q (fun _ => PMF.pure 0)
      (fun _ => PMF.pure 0) (fun _ => 0) κ) (coeffZeroEqZeroDistinguisher κ) true = 1 := by
  refine (coeffZeroEqZero_prob_of_bit d q κ (fun _ => 0) true fun a => ?_).trans (by simp)
  let A : Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) := Matrix.of fun _ _ => a.coeffs
  let b : Fin 1 → Fin (d κ) → ZMod (q κ) := fun _ => 0
  have hpair : encodeCiphertext (encrypt 0 a (0 : Negacyclic ℤ (d κ)) 0) =
      ModuleLWE.encodeSample (A, b) := by
    rw [encrypt_eq]
    simp only [encodeCiphertext, pairToCtEquiv, mul_zero, map_zero, add_zero]
    rfl
  rw [hpair, coeffZeroEqZeroWord_encodeSample (d κ) (q κ) (hd κ) A b]
  simp [b]

private lemma coeffZeroEqZero_prob_one (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hd : ∀ κ, 1 ≤ d κ) (hq : ∀ κ, 2 ≤ q κ) (κ : ℕ) :
    distinguishingGame (encodedEnsemble d q (fun _ => PMF.pure 0)
      (fun _ => PMF.pure 0) (fun _ => 1) κ) (coeffZeroEqZeroDistinguisher κ) true = 0 := by
  refine (coeffZeroEqZero_prob_of_bit d q κ (fun _ => 1) false fun a => ?_).trans (by simp)
  let A : Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) := Matrix.of fun _ _ => a.coeffs
  let b : Fin 1 → Fin (d κ) → ZMod (q κ) := fun _ => (1 : Negacyclic (ZMod (q κ)) (d κ)).coeffs
  have hpair : encodeCiphertext (encrypt 0 a (1 : Negacyclic ℤ (d κ)) 0) =
      ModuleLWE.encodeSample (A, b) := by
    rw [encrypt_eq]
    simp only [encodeCiphertext, pairToCtEquiv, mul_zero, zero_add, map_one, map_zero, add_zero]
    rfl
  rw [hpair, coeffZeroEqZeroWord_encodeSample (d κ) (q κ) (hd κ) A b]
  have : Fact (1 < q κ) := ⟨hq κ⟩
  simp [b, Negacyclic.coeffs_one]

/-- Asymptotic break at arbitrary modulus `2 ≤ q κ` (including odd moduli) and `1 ≤ d κ` when
both the secret and noise are identically zero. -/
theorem not_ckksOneTime_indistinguishable_of_zeroSecret_zeroNoise (d q : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hd : ∀ κ, 1 ≤ d κ) (hq : ∀ κ, 2 ≤ q κ) :
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble d q (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0))
      (encodedEnsemble d q (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1)) := by
  intro hind
  have hppt : Probability.IsPPT Encoding.encBool coeffZeroEqZeroDistinguisher :=
    (computableInPolyTime_coeffZeroEqZeroWord.comp
      (ComputableInPolyTime.snd encUnary encBits)).isPPTOn
  have hneg := hind coeffZeroEqZeroDistinguisher hppt
  refine Cslib.Crypto.not_negligible_const (c := (1 : ℝ≥0)) (by norm_num) ?_
  have hconst : (fun _ : ℕ => (1 : ℝ≥0)) = fun κ =>
      Game.advantage
        (distinguishingGame (encodedEnsemble d q (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
          (fun _ => 0) κ) (coeffZeroEqZeroDistinguisher κ))
        (distinguishingGame (encodedEnsemble d q (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
          (fun _ => 1) κ) (coeffZeroEqZeroDistinguisher κ)) := by
    funext κ
    have h0 := coeffZeroEqZero_prob_zero d q hd κ
    have h1 := coeffZeroEqZero_prob_one d q hd hq κ
    rw [Game.advantage, Game.succProbability, Game.succProbability, h0, h1, NNReal.nnDist_eq]
    norm_num
  rw [hconst]
  exact hneg

private lemma canonicalEmbedRealEquiv_symm_const (r : ℝ) :
    (canonicalEmbedRealEquiv (m := 1) le_rfl).symm (fun _ => (r : ℂ)) =
      algebraMap ℝ (Negacyclic ℝ (2 ^ 1)) r := by
  apply (canonicalEmbedRealEquiv (m := 1) le_rfl).injective
  rw [LinearEquiv.apply_symm_apply]
  ext j
  fin_cases j
  rw [canonicalEmbedRealEquiv_apply, canonicalEmbed_apply]
  simp

-- Boundary witness: when `2 ^ m < 2 * Δ` fails (`m = 1`, `Δ = 1 / 4`), `encode` rounds
-- `z := fun _ => (3 / 2 : ℂ)` to `0` and `decode_encode` error exceeds `1`.
example :
    let z : Fin (2 ^ 1 / 2) → ℂ := fun _ => (3 / 2 : ℂ)
    1 < ‖decode (pow_ne_zero 1 two_ne_zero) (1 / 4) (encode (m := 1) le_rfl (1 / 4) z)
        ⟨0, by decide⟩ - z ⟨0, by decide⟩‖ := by
  intro z
  have henc : encode (m := 1) le_rfl (1 / 4) z = 0 := by
    ext k
    rw [coeffs_encode, show z = fun _ => (((3 / 2 : ℝ) : ℂ)) from by norm_num [z],
      canonicalEmbedRealEquiv_symm_const (3 / 2),
      Negacyclic.coeffs_algebraMap, Negacyclic.coeffs_zero, Pi.zero_apply]
    split_ifs
    · have h38 : (1 / 4 : ℝ) * (3 / 2) = 3 / 8 := by norm_num
      rw [h38]
      exact round_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
    · simp
  have hdec : decode (pow_ne_zero 1 two_ne_zero) (1 / 4) 0 ⟨0, by decide⟩ = 0 := by
    rw [decode_apply, map_zero, canonicalEmbed_apply]
    simp
  rw [henc, hdec, zero_sub, norm_neg]
  simp only [z, Complex.norm_div, Complex.norm_ofNat]
  norm_num

-- Boundary witness (`decrypt` no-wrap necessity): at `m = 1`, `q = 6`, `Δ = 4`, encrypting `z = 1`
-- wraps `4 ≡ -2 (mod 6)` and produces decryption error `3 / 2 > 1`.
example :
    let z : Fin (2 ^ 1 / 2) → ℂ := fun _ => (1 : ℂ)
    1 < ‖decrypt (pow_ne_zero 1 two_ne_zero) 4 (0 : Negacyclic (ZMod 6) 2)
        (encrypt 0 0 (encode (m := 1) le_rfl 4 z) 0) ⟨0, by decide⟩ - z ⟨0, by decide⟩‖ := by
  intro z
  have henc : encode (m := 1) le_rfl 4 z = 4 := by
    ext k
    rw [coeffs_encode, show z = fun _ => (((1 : ℝ) : ℂ)) from by norm_num [z],
      canonicalEmbedRealEquiv_symm_const 1,
      Negacyclic.coeffs_algebraMap, Negacyclic.coeffs_ofNat]
    split_ifs <;> norm_num
  have h42 : (Negacyclic.castPoly (4 : Negacyclic ℤ (2 ^ 1)) : Negacyclic (ZMod 6) 2) =
      Negacyclic.castPoly (-2 : Negacyclic ℤ (2 ^ 1)) := by
    rw [map_ofNat, map_neg, map_ofNat]
    ext k
    fin_cases k
    all_goals (simp only [Negacyclic.coeffs_ofNat, Negacyclic.coeffs_neg, Pi.neg_apply]; decide)
  have hv : ∀ i : Fin 2, 2 * |((-2 : Negacyclic ℤ (2 ^ 1)).coeffs i)| < (6 : ℕ) := fun i => by
    fin_cases i <;> simp [Negacyclic.coeffs_ofNat]
  have hcl : centerLiftPoly (Negacyclic.castPoly (4 : Negacyclic ℤ (2 ^ 1)) :
      Negacyclic (ZMod 6) 2) = -2 := by
    rw [h42]
    exact centerLiftPoly_castPoly_eq hv
  have hdec : decrypt (pow_ne_zero 1 two_ne_zero) 4 (0 : Negacyclic (ZMod 6) 2)
      (encrypt 0 0 4 0) ⟨0, by decide⟩ = (-1 / 2 : ℂ) := by
    rw [decrypt_apply, phase_encrypt, add_zero, hcl, decode_apply, canonicalEmbed_apply]
    simp only [Negacyclic.coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_neg,
      Pi.neg_apply, Negacyclic.coeffs_ofNat]
    norm_num
  rw [henc, hdec]
  have hval : ((-1 / 2 : ℂ) - z ⟨0, by decide⟩) = (-3 / 2 : ℂ) := by
    simp only [z]
    ring
  rw [hval]
  have hnorm : ‖(-3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
  linarith

/-- Sharpness of the `δ ≤ 1 / 2` bound in `doubleAngleStep_step_error_le`: whenever `1 / 2 < δ`,
`doubleAngleStep (1 + δ)` exceeds the `5 * δ` envelope around `cos 0 = 1`. -/
theorem doubleAngleStep_divergence_gt_one_half {δ : ℝ} (hδ : 1 / 2 < δ) :
    5 * δ < |doubleAngleStep (1 + δ) - Real.cos 0| := by
  rw [doubleAngleStep_apply, Real.cos_zero]
  have hdiff : 2 * (1 + δ) ^ 2 - 1 - 1 = 2 * δ ^ 2 + 4 * δ := by ring
  have hpos : 0 < δ := by linarith
  have hsq : δ < 2 * δ ^ 2 := by
    have := mul_lt_mul_of_pos_right hδ hpos
    rw [sq]
    linarith
  rw [hdiff, abs_of_pos (by linarith)]
  linarith

end Sharpness

end Cslib.Crypto.RLWE.CKKS
