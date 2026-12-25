/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.Decrypt
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.EvalKeys
public import CslibFrontier.Init

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Public-Key CKKS Phase Extraction and Approximate Decryption Failure Bounds

Extends `CslibFrontier/Crypto/Computational/RLWE/PublicKey.lean`,
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/Decrypt.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/EvalKeys.lean` to approximate public-key CKKS
over `R_q = Negacyclic (ZMod q) d` at noise scale `η = 1` (background:
[CheonKimKimSong2017], [LyubashevskyPeikertRegev2010]):

1. **Word-level CKKS phase extraction and semantic bridge** (`ckksPhaseWord`, `ckksPhaseWord_eq`,
   `computableInPolyTime_ckksPhaseWord`, `ckksDecodePhaseWord`,
   `ckksDecodePhaseWord_ckksPhaseWord`): computes the modular phase `b - a * s mod q` as an
   encoded residue word in uniform polynomial time (reusing `phaseWordResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/PublicKey/Decrypt.lean`) and bridges it via
   `decodePolyResidues`, `centerLiftPoly`, and `CKKS.decode` to exact equality with `CKKS.decrypt`.
2. **Deterministic and probabilistic approximate decryption-error bounds**
   (`ckks_decrypt_encryptDet_error_le`, `ckksPKDecryptErrorGame`,
   `ckksPKDecryptErrorGameWithEvalKeys`, `ckksPKDecryptErrorGameWithEvalKeys_eq`,
   `succProbability_ckksPKDecryptErrorGame_le`, `succProbability_ckksPKDecryptErrorGame_eq_one`):
   proves the fresh public-key CKKS decryption error bound
   `(E_m + d * pkNoiseBound d B_s B_e B_u B_e') / Δ` under the integer no-wrap guard
   `2 * (B_m + pkNoiseBound d B_s B_e B_u B_e') < q`, defines the fresh-encryption approximate
   decryption-failure games both with and without public evaluation keys (proving them
   distributionally equal for arbitrary `k` via `bgvKeyGenWithEvalKeys_map_pk_sk`), bounds the
   failure probability by the five `exceedsBoundRes` sampler tails (via
   `succProbability_pkEncrypt_bind_le`), and proves exact probability `1` failure under a
   target-slot mismatch exceeding the error envelope.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/PublicKey/Decrypt.lean` (word-level exact
  BFV/BGV decryption and failure bounds),
  `CslibFrontier/Crypto/Computational/RLWE/PublicKey/EvalKeys.lean` (general `(rlk, autk)` key
  generation and conditional `IND-CPA`), and
  `CslibFrontier/Crypto/Computational/RLWE/CKKS.lean` (symmetric CKKS encryption, approximate
  decryption, and leveled homomorphic evaluation).
* The executable bit-level algorithm `ckksPhaseWord` outputs the exact modular phase residues
  `b - a * s mod q`; mapping those integer residues to complex slots (`ckksDecodePhaseWord`) uses
  the mathematical `CKKS.decode` over `ℂ` and is not claimed to be bit-level computable.
* Uniform strict PPT key generation and passive `IND-CPA` for `(bgvKeyGenWithEvalKeys,
  encryptWithEvalKey)`—including `η = 1` and conjugation `k κ = 2 * F.d κ - 1`—are already proved
  in `CslibFrontier/Crypto/Computational/RLWE/PublicKey/EvalKeys.lean`
  (`isPPTOn_bgvKeyGenWithEvalKeys`, `bgv_indCPAOf_withEvalKeys_of_circularSecure`) and are not
  wrapped separately here. Multi-key rotation chains, leveled `IND-CPA^D` security, and
  bootstrapping are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.ckksPhaseWord`: executable word-level CKKS phase residue extraction.
* `Cslib.Crypto.RLWE.PublicKey.ckksDecodePhaseWord`: complex slot decoding of a phase residue word
  via `decodePolyResidues`, `centerLiftPoly`, and `CKKS.decode`.
* `Cslib.Crypto.RLWE.PublicKey.ckksPKDecryptErrorGame`: fresh-encryption approximate
  decryption-failure game for public-key CKKS.
* `Cslib.Crypto.RLWE.PublicKey.ckksPKDecryptErrorGameWithEvalKeys`: fresh-encryption approximate
  decryption-failure game with public `(rlk, autk)` evaluation keys from `bgvKeyGenWithEvalKeys`.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.ckksPhaseWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_ckksPhaseWord`,
  `Cslib.Crypto.RLWE.PublicKey.ckksDecodePhaseWord_ckksPhaseWord`: algebraic correctness, uniform
  polynomial-time realizability, and `CKKS.decrypt` semantic bridge for `ckksPhaseWord`.
* `Cslib.Crypto.RLWE.PublicKey.ckks_decrypt_encryptDet_error_le`: deterministic fresh public-key
  CKKS approximate decryption error bound under `η = 1`.
* `Cslib.Crypto.RLWE.PublicKey.ckksPKDecryptErrorGameWithEvalKeys_eq`: distributional equality of
  `ckksPKDecryptErrorGameWithEvalKeys` and `ckksPKDecryptErrorGame`.
* `Cslib.Crypto.RLWE.PublicKey.succProbability_ckksPKDecryptErrorGame_le`: five-tail approximate
  decryption-failure bound for `ckksPKDecryptErrorGame`.
* `Cslib.Crypto.RLWE.PublicKey.succProbability_ckksPKDecryptErrorGame_eq_one`: exact `= 1`
  failure under bounded samplers and a target-slot mismatch exceeding the error budget.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010, LNCS 6110, pp. 1–23, Springer, 2010.
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Negacyclic Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Word-Level CKKS Phase Extraction and Semantic Bridge -/

/-- Executable word-level CKKS phase extraction: computes the modular phase residues
`b - a * s mod q` from encoded secret-key and ciphertext words and encodes them as a residue-list
bit word. -/
def ckksPhaseWord (d q : ℕ) (sk ct : List Bool) : List Bool :=
  encList encNat (phaseWordResidues d q sk ct)

/-- `ckksPhaseWord` agrees with `coeffResidues (ct.phase (decodePolyResidues d q sk))` on encoded
secret-key residues and ciphertexts. -/
theorem ckksPhaseWord_eq {d q : ℕ} [NeZero q] (sk : List ℕ) (ct : Ciphertext d q) :
    ckksPhaseWord d q (encList encNat sk) (encodeCiphertext ct) =
      encList encNat (coeffResidues (ct.phase (decodePolyResidues d q sk))) := by
  rw [ckksPhaseWord, phaseWordResidues_eq, coeffResidues_eq_polyResidues]

/-- `ckksPhaseWord` is computable in uniform polynomial time in `(1^κ, sk, ct)` for unary `d` and
binary `q`. -/
theorem computableInPolyTime_ckksPhaseWord {d q : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      ckksPhaseWord (d p.1) (q p.1) p.2.1 p.2.2) (encKeyedInput encBits) encBits := by
  realize_ppt [ckksPhaseWord, phaseWordResidues]

/-- Decode an encoded modular phase residue word `w` into `d / 2` complex CKKS slots at scale `Δ`
via `decodePolyResidues`, `centerLiftPoly`, and `CKKS.decode`. -/
@[expose] noncomputable def ckksDecodePhaseWord {d : ℕ} (hd : d ≠ 0) (q : ℕ) (Δ : ℝ)
    (w : List Bool) : Fin (d / 2) → ℂ :=
  CKKS.decode hd Δ (centerLiftPoly (decodePolyResidues d q ((Decoder.list Decoder.nat).decode w)))

/-- Semantic bridge tying word-level `ckksPhaseWord` to `CKKS.decrypt`: decoding the bit-word
output of `ckksPhaseWord` recovers `CKKS.decrypt` identically. -/
theorem ckksDecodePhaseWord_ckksPhaseWord {d q : ℕ} [NeZero q] (hd : d ≠ 0) (Δ : ℝ)
    (sk : List ℕ) (ct : Ciphertext d q) :
    ckksDecodePhaseWord hd q Δ (ckksPhaseWord d q (encList encNat sk) (encodeCiphertext ct)) =
      CKKS.decrypt hd Δ (decodePolyResidues d q sk) ct := by
  rw [ckksDecodePhaseWord, ckksPhaseWord_eq, Decoder.decode_enc, decodePolyResidues_coeffResidues]
  funext j
  exact (CKKS.decrypt_apply hd Δ (decodePolyResidues d q sk) ct j).symm

/-! ### 2. Deterministic and Probabilistic Approximate Decryption Bounds -/

/-- Deterministic fresh public-key CKKS approximate decryption bound (`η = 1`): if `m_poly` has
coefficients bounded by `B_m` and canonical-embedding error at most `E_m` relative to `Δ * z j` at
slot `j`, and the integer no-wrap guard `2 * (B_m + pkNoiseBound d B_s B_e B_u B_e') < q` holds,
then decrypting an honest public-key encryption of `castPoly m_poly` recovers `z j` within
`(E_m + d * pkNoiseBound d B_s B_e B_u B_e') / Δ`. -/
theorem ckks_decrypt_encryptDet_error_le {d q B_m B_s B_e B_u B_e' : ℕ} (hd : d ≠ 0) {Δ E_m : ℝ}
    (hΔ : 0 < Δ) (s e_pk u e₀ e₁ m_poly : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d)
    (z : Fin (d / 2) → ℂ)
    (hm_bd : ∀ i : Fin d, |m_poly.coeffs i| ≤ (B_m : ℤ))
    (j : Fin (d / 2))
    (hm_err : ‖CKKS.embedInt hd m_poly j - (Δ : ℂ) * z j‖ ≤ E_m)
    (hs : ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) (he : ∀ i, |e_pk.coeffs i| ≤ (B_e : ℤ))
    (hu : ∀ i, |u.coeffs i| ≤ (B_u : ℤ)) (he₀ : ∀ i, |e₀.coeffs i| ≤ (B_e' : ℤ))
    (he₁ : ∀ i, |e₁.coeffs i| ≤ (B_e' : ℤ))
    (hq : 2 * (B_m + pkNoiseBound d B_s B_e B_u B_e') < q) :
    ‖CKKS.decrypt hd Δ (castPoly s)
        (encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly e_pk)) (castPoly u) (castPoly e₀)
          (castPoly e₁) (castPoly m_poly)) j - z j‖ ≤
      (E_m + (d : ℝ) * (pkNoiseBound d B_s B_e B_u B_e' : ℝ)) / Δ := by
  let noise : Negacyclic ℤ d := e_pk * u + e₁ - e₀ * s
  have hph : (encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly e_pk)) (castPoly u) (castPoly e₀)
      (castPoly e₁) (castPoly m_poly)).phase (castPoly s) = castPoly (q := q) (m_poly + noise) := by
    rw [phase_encryptDet_keyGenDet, Nat.cast_one, one_smul, add_comm]
    simp [noise]
  have hnw (i : Fin d) : 2 * |(m_poly + noise).coeffs i| < (q : ℤ) := by
    have h1 := hm_bd i
    have h2 := abs_pkNoise_le hs he hu he₀ he₁ i
    have htri := abs_add_le (m_poly.coeffs i) (noise.coeffs i)
    have hq' : (2 : ℤ) * ((B_m : ℤ) + (pkNoiseBound d B_s B_e B_u B_e' : ℤ)) < (q : ℤ) := by
      exact_mod_cast hq
    simp only [coeffs_add, Pi.add_apply]
    linarith
  have hnoise_emb : ‖CKKS.embedInt hd noise j‖ ≤ (d : ℝ) * (pkNoiseBound d B_s B_e B_u B_e' : ℝ) :=
    CKKS.norm_embedInt_le hd noise (fun i => by exact_mod_cast abs_pkNoise_le hs he hu he₀ he₁ i) j
  have hdiff : CKKS.decrypt hd Δ (castPoly s)
        (encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly e_pk)) (castPoly u) (castPoly e₀)
          (castPoly e₁) (castPoly m_poly)) j - z j =
      ((Δ : ℂ)⁻¹) * ((CKKS.embedInt hd m_poly j - (Δ : ℂ) * z j) + CKKS.embedInt hd noise j) := by
    rw [CKKS.decrypt_apply, hph, centerLiftPoly_castPoly_eq hnw, CKKS.decode_apply,
      ← CKKS.embedInt_apply, map_add, Pi.add_apply]
    have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    field_simp [hΔC]
    ring
  rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right
    ((norm_add_le _ _).trans (add_le_add hm_err hnoise_emb)) hΔ.le

open Classical in
/-- Fresh-encryption approximate decryption-failure game for public-key CKKS at security parameter
`κ`: evaluates the distribution obtained by sampling `(pk, sk) ← F.keyGen κ` and
`ct ← F.encrypt κ pk msg` and testing whether some slot `j : Fin (F.d κ / 2)` of
`ckksDecodePhaseWord hd (F.q κ) Δ (ckksPhaseWord (F.d κ) (F.q κ) sk ct)` exceeds error `ε_target`
relative to `z j`. -/
@[expose] noncomputable def ckksPKDecryptErrorGame (F : Family) (κ : ℕ) (hd : F.d κ ≠ 0)
    (msg : List Bool) (Δ : ℝ) (z : Fin (F.d κ / 2) → ℂ) (ε_target : ℝ) : Game :=
  ProbComp.eval do
    let (pk, sk) ← F.keyGen κ
    let ct ← F.encrypt κ pk msg
    return decide (∃ j : Fin (F.d κ / 2),
      ε_target < ‖ckksDecodePhaseWord hd (F.q κ) Δ
        (ckksPhaseWord (F.d κ) (F.q κ) sk ct) j - z j‖)

open Classical in
/-- Fresh-encryption approximate decryption-failure game for public-key CKKS with public `(rlk,
autk)` evaluation keys from `bgvKeyGenWithEvalKeys`: evaluates the distribution obtained by
sampling `(epk, sk) ← bgvKeyGenWithEvalKeys F b ℓ k κ` and `ct ← encryptWithEvalKey F κ epk msg`
and testing whether some slot of `ckksDecodePhaseWord hd (F.q κ) Δ (ckksPhaseWord ...)` exceeds
error `ε_target` relative to `z j`. -/
@[expose] noncomputable def ckksPKDecryptErrorGameWithEvalKeys (F : Family) (b ℓ k : ℕ → ℕ)
    (κ : ℕ) (hd : F.d κ ≠ 0) (msg : List Bool) (Δ : ℝ) (z : Fin (F.d κ / 2) → ℂ)
    (ε_target : ℝ) : Game :=
  ProbComp.eval do
    let (epk, sk) ← bgvKeyGenWithEvalKeys F b ℓ k κ
    let ct ← encryptWithEvalKey F κ epk msg
    return decide (∃ j : Fin (F.d κ / 2),
      ε_target < ‖ckksDecodePhaseWord hd (F.q κ) Δ
        (ckksPhaseWord (F.d κ) (F.q κ) sk ct) j - z j‖)

/-- Distributional equality between `ckksPKDecryptErrorGameWithEvalKeys` and
`ckksPKDecryptErrorGame`: publishing `(rlk, autk)` via `bgvKeyGenWithEvalKeys` preserves the
fresh-encryption decryption-error law for arbitrary `k`. -/
theorem ckksPKDecryptErrorGameWithEvalKeys_eq (F : Family) (b ℓ k : ℕ → ℕ) (κ : ℕ)
    (hd : F.d κ ≠ 0) (msg : List Bool) (Δ : ℝ)
    (z : Fin (F.d κ / 2) → ℂ) (ε_target : ℝ) :
    ckksPKDecryptErrorGameWithEvalKeys F b ℓ k κ hd msg Δ z ε_target =
      ckksPKDecryptErrorGame F κ hd msg Δ z ε_target := by
  unfold ckksPKDecryptErrorGameWithEvalKeys ckksPKDecryptErrorGame
  simp only [pmf_norm, encryptWithEvalKey]
  rw [← bgvKeyGenWithEvalKeys_map_pk_sk F b ℓ k κ, PMF.bind_map]
  rfl

/-- Five-tail approximate decryption-failure bound for `ckksPKDecryptErrorGame` (`F.η κ = 1`):
under the no-wrap guard `2 * (B_m + pkNoiseBound ...) < F.q κ` and accuracy budget
`(E_m + F.d κ * pkNoiseBound ...) / Δ ≤ ε_target`, the failure probability is at most
`δ_s + δ_epk + δ_u + δ_e0 + δ_e1`. -/
theorem succProbability_ckksPKDecryptErrorGame_le (F : Family) (κ : ℕ) (hd : F.d κ ≠ 0)
    (m_poly : Negacyclic ℤ (F.d κ)) {Δ E_m ε_target : ℝ} (hΔ : 0 < Δ)
    (z : Fin (F.d κ / 2) → ℂ) (B_m B_s B_epk B_u B_e' : ℕ) (hη : F.η κ = 1)
    (hm_bd : ∀ i : Fin (F.d κ), |m_poly.coeffs i| ≤ (B_m : ℤ))
    (hm_err : ∀ j : Fin (F.d κ / 2), ‖CKKS.embedInt hd m_poly j - (Δ : ℂ) * z j‖ ≤ E_m)
    (hq : 2 * (B_m + pkNoiseBound (F.d κ) B_s B_epk B_u B_e') < F.q κ)
    (hbudget : (E_m + (F.d κ : ℝ) * (pkNoiseBound (F.d κ) B_s B_epk B_u B_e' : ℝ)) / Δ ≤ ε_target)
    (δ_s δ_epk δ_u δ_e0 δ_e1 : ℝ≥0)
    (hδs : Game.succProbability
      ((ProbComp.eval (F.sampleS κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_s)) ≤ δ_s)
    (hδepk : Game.succProbability
      ((ProbComp.eval (F.sampleEPk κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_epk)) ≤ δ_epk)
    (hδu : Game.succProbability
      ((ProbComp.eval (F.sampleU κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_u)) ≤ δ_u)
    (hδe0 : Game.succProbability
      ((ProbComp.eval (F.sampleE0 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e0)
    (hδe1 : Game.succProbability
      ((ProbComp.eval (F.sampleE1 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e1) :
    Game.succProbability (ckksPKDecryptErrorGame F κ hd
      (encList encNat (coeffResidues (castPoly (q := F.q κ) m_poly))) Δ z ε_target) ≤
      δ_s + δ_epk + δ_u + δ_e0 + δ_e1 := by
  classical
  refine succProbability_pkEncrypt_bind_le F κ _ B_s B_epk B_u B_e' B_e'
    (fun sk ct => decide (∃ j : Fin (F.d κ / 2),
      ε_target < ‖ckksDecodePhaseWord hd (F.q κ) Δ (ckksPhaseWord (F.d κ) (F.q κ) sk ct) j - z j‖))
    δ_s δ_epk δ_u δ_e0 δ_e1 hδs hδepk hδu hδe0 hδe1
    fun s e u e₀ e₁ a sL hsL hs he hu he0 he1 => ?_
  simp only [decide_eq_false_iff_not, not_exists, not_lt]
  intro j
  rw [ckksDecodePhaseWord_ckksPhaseWord, hsL, hη, Decoder.decode_enc,
    decodePolyResidues_coeffResidues]
  exact (ckks_decrypt_encryptDet_error_le hd hΔ s e u e₀ e₁ m_poly a z hm_bd
    j (hm_err j) hs he hu he0 he1 hq).trans hbudget

/-- Exact `= 1` failure bound for `ckksPKDecryptErrorGame` (`F.η κ = 1`): when all five samplers
are supported within `(B_s, B_epk, B_u, B_e', B_e')`, `m_poly` approximates `Δ * z_actual j₀`
within `E_m` at slot `j₀` without wrap-around, and `j₀` has mismatch
`ε_target + (E_m + F.d κ * pkNoiseBound ...) / Δ < ‖z_actual j₀ - z j₀‖`, every supported
execution exceeds `ε_target` at slot `j₀`, so `Game.succProbability = 1`. -/
theorem succProbability_ckksPKDecryptErrorGame_eq_one (F : Family) (κ : ℕ) (hd : F.d κ ≠ 0)
    (m_poly : Negacyclic ℤ (F.d κ)) {Δ E_m ε_target : ℝ} (hΔ : 0 < Δ)
    (z_actual z : Fin (F.d κ / 2) → ℂ) (B_m B_s B_epk B_u B_e' : ℕ) (hη : F.η κ = 1)
    (hm_bd : ∀ i : Fin (F.d κ), |m_poly.coeffs i| ≤ (B_m : ℤ))
    (j₀ : Fin (F.d κ / 2))
    (hm_err : ‖CKKS.embedInt hd m_poly j₀ - (Δ : ℂ) * z_actual j₀‖ ≤ E_m)
    (hq : 2 * (B_m + pkNoiseBound (F.d κ) B_s B_epk B_u B_e') < F.q κ)
    (hmismatch : ε_target + (E_m + (F.d κ : ℝ) * (pkNoiseBound (F.d κ) B_s B_epk B_u B_e' : ℝ)) / Δ
      < ‖z_actual j₀ - z j₀‖)
    (hδs : Game.succProbability
      ((ProbComp.eval (F.sampleS κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_s)) ≤ 0)
    (hδepk : Game.succProbability
      ((ProbComp.eval (F.sampleEPk κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_epk)) ≤ 0)
    (hδu : Game.succProbability
      ((ProbComp.eval (F.sampleU κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_u)) ≤ 0)
    (hδe0 : Game.succProbability
      ((ProbComp.eval (F.sampleE0 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ 0)
    (hδe1 : Game.succProbability
      ((ProbComp.eval (F.sampleE1 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ 0) :
    Game.succProbability (ckksPKDecryptErrorGame F κ hd
      (encList encNat (coeffResidues (castPoly (q := F.q κ) m_poly))) Δ z ε_target) = 1 := by
  classical
  let g := ckksPKDecryptErrorGame F κ hd
    (encList encNat (coeffResidues (castPoly (q := F.q κ) m_poly))) Δ z ε_target
  have hfail_eq : g.failProbability = Game.succProbability (ProbComp.eval do
      let (pk, sk) ← F.keyGen κ
      let ct ← F.encrypt κ pk
        (encList encNat (coeffResidues (castPoly (q := F.q κ) m_poly)))
      return !decide (∃ j : Fin (F.d κ / 2),
        ε_target < ‖ckksDecodePhaseWord hd (F.q κ) Δ
          (ckksPhaseWord (F.d κ) (F.q κ) sk ct) j - z j‖)) := by
    rw [Game.failProbability, Game.succProbability]
    congr 1
    simp only [g, ckksPKDecryptErrorGame, pmf_norm, PMF.bind_apply, PMF.pure_apply,
      eq_comm (a := true), eq_comm (a := false), Bool.not_eq_true']
  have hfail : g.failProbability ≤ 0 := by
    rw [hfail_eq]
    refine (succProbability_pkEncrypt_bind_le F κ _ B_s B_epk B_u B_e' B_e'
      (fun sk ct => !decide (∃ j : Fin (F.d κ / 2),
        ε_target < ‖ckksDecodePhaseWord hd (F.q κ) Δ
          (ckksPhaseWord (F.d κ) (F.q κ) sk ct) j - z j‖))
      0 0 0 0 0 hδs hδepk hδu hδe0 hδe1
      fun s e u e₀ e₁ a sL hsL hs he hu he0 he1 => ?_).trans (by simp)
    set w := ckksDecodePhaseWord hd (F.q κ) Δ
      (ckksPhaseWord (F.d κ) (F.q κ) (encList encNat sL)
        (encodeCiphertext (encryptDet (F.η κ) (keyGenDet (F.η κ) (castPoly s) a (castPoly e))
          (castPoly u) (castPoly e₀) (castPoly e₁)
          (decodePolyResidues (F.d κ) (F.q κ) ((Decoder.list Decoder.nat).decode
            (encList encNat (coeffResidues (castPoly (q := F.q κ) m_poly)))))))) j₀
    have hw_eq : w = CKKS.decrypt hd Δ (castPoly s)
        (encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly e)) (castPoly u) (castPoly e₀)
          (castPoly e₁) (castPoly m_poly)) j₀ := by
      simp only [w, ckksDecodePhaseWord_ckksPhaseWord, hsL, hη, Decoder.decode_enc,
        decodePolyResidues_coeffResidues]
    have herr := hw_eq ▸ ckks_decrypt_encryptDet_error_le hd hΔ s e u e₀ e₁ m_poly a z_actual
      hm_bd j₀ hm_err hs he hu he0 he1 hq
    have htri : ‖z_actual j₀ - z j₀‖ ≤ ‖w - z_actual j₀‖ + ‖w - z j₀‖ := by
      rw [norm_sub_rev w (z_actual j₀)]
      exact norm_sub_le_norm_sub_add_norm_sub (z_actual j₀) w (z j₀)
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    exact ⟨j₀, by linarith⟩
  exact le_antisymm (Game.succProbability_le_one g)
    (by simpa only [tsub_zero] using Game.one_sub_le_succProbability_of_failProbability_le hfail)

/-! ### 3. Concrete Boundary and PPT Witnesses -/

private noncomputable def witCkksFamily : Family where
  d _ := 4
  q _ := 307
  η _ := 1
  sampleS _ := OracleComp.replicate 4 (ProbComp.sampleModNat 1 2)
  sampleEPk _ := OracleComp.replicate 4 (ProbComp.sampleModNat 1 2)
  sampleU _ := OracleComp.replicate 4 (ProbComp.sampleModNat 1 2)
  sampleE0 _ := OracleComp.replicate 4 (ProbComp.sampleModNat 1 2)
  sampleE1 _ := OracleComp.replicate 4 (ProbComp.sampleModNat 1 2)

private theorem witCkksFamily_d_ne : witCkksFamily.d 0 ≠ 0 := by decide

private theorem witSample_exceeds_le_zero :
    Game.succProbability ((ProbComp.eval (OracleComp.replicate 4
      (ProbComp.sampleModNat 1 2))).map (exceedsBoundRes 4 307 1)) ≤ 0 := by
  rw [Game.succProbability_map_le_iff_toOuterMeasure_le]
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun l hl => ?_).le
  obtain ⟨hlen, hmem⟩ := (ProbComp.mem_support_replicate_iff 4 _ l).mp hl
  have hfalse : exceedsBoundRes 4 307 1 l = false := by
    simp only [exceedsBoundRes, List.any_eq_false, List.mem_range, decide_eq_true_eq, not_lt]
    intro i hi
    have hlt : i < l.length := hlen ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    have hm := hmem l[i] (List.getElem_mem hlt)
    rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hm
    obtain ⟨x, -, hx⟩ := hm
    rw [← hx]
    fin_cases x <;> decide
  simp [hfalse]

private theorem witEncode_bounds :
    let z : Fin (4 / 2) → ℂ := ![(1 / 2 : ℂ), -(1 / 2 : ℂ)]
    let m_poly : Negacyclic ℤ 4 := CKKS.encode (m := 2) (by decide) 256 z
    (∀ i : Fin 4, |m_poly.coeffs i| ≤ (130 : ℤ)) ∧
    (∀ j : Fin (4 / 2), ‖CKKS.embedInt (by decide) m_poly j - (256 : ℂ) * z j‖ ≤ 2) := by
  intro z m_poly
  have herr (j : Fin (4 / 2)) : ‖CKKS.embedInt (by decide) m_poly j - (256 : ℂ) * z j‖ ≤ 2 :=
    (CKKS.norm_embedInt_encode_sub_le (m := 2) (by decide) (by norm_num : (0 : ℝ) < 256) z j).trans
      (by norm_num)
  refine ⟨fun i => Int.cast_le (R := ℝ) |>.mp ?_, herr⟩
  simpa only [Int.cast_abs, Int.cast_ofNat] using
    CKKS.abs_coeffs_int_le_of_embedInt (m := 2) (by decide) m_poly (fun j => by
      have hnz : ‖(256 : ℂ) * z j‖ = 128 := by
        fin_cases j <;> simp [z] <;> norm_num
      exact (norm_le_norm_sub_add _ ((256 : ℂ) * z j)).trans
        ((add_le_add (herr j) hnz.le).trans (by norm_num))) i

-- Witness 1: non-collapsed 2-slot (`m = 2, d = 4`) `< 1` instantiation at `q = 307, η = 1,
-- Δ = 256` with random masks, random `{0, 1}` secrets/ephemerals/errors, distinct nonzero slots
-- `z = ![1 / 2, -(1 / 2)]`, and `ε_target = 1 / 4`, for both `ckksPKDecryptErrorGame` and
-- `ckksPKDecryptErrorGameWithEvalKeys` (with conjugation `k = 7 = 2 * 4 - 1`).
private example :
    let z : Fin (witCkksFamily.d 0 / 2) → ℂ := ![(1 / 2 : ℂ), -(1 / 2 : ℂ)]
    let msg := encList encNat (coeffResidues (castPoly (q := 307)
      (CKKS.encode (m := 2) (by decide) 256 z)))
    Game.succProbability (ckksPKDecryptErrorGame witCkksFamily 0 witCkksFamily_d_ne msg 256 z
        (1 / 4)) < 1 ∧
    Game.succProbability (ckksPKDecryptErrorGameWithEvalKeys witCkksFamily (fun _ => 1)
        (fun _ => 9) (fun _ => 7) 0 witCkksFamily_d_ne msg 256 z (1 / 4)) < 1 := by
  intro z msg
  obtain ⟨hbd, herr⟩ := witEncode_bounds
  have h0 := witSample_exceeds_le_zero
  have hle := succProbability_ckksPKDecryptErrorGame_le witCkksFamily 0 witCkksFamily_d_ne
    (CKKS.encode (m := 2) (by decide) 256 z) (ε_target := 1 / 4) (by norm_num : (0 : ℝ) < 256) z
    130 1 1 1 1 rfl hbd herr (by decide) (by norm_num [witCkksFamily, pkNoiseBound]) 0 0 0 0 0
    h0 h0 h0 h0 h0
  rw [ckksPKDecryptErrorGameWithEvalKeys_eq]
  exact ⟨hle.trans_lt (by norm_num), hle.trans_lt (by norm_num)⟩

-- Witness 2a (negative witness for `ckksPKDecryptErrorGame`): 2-slot random-mask `{0, 1}` family
-- encoding `z_actual = ![1 / 2, -(1 / 2)]` while checking single-slot mismatch target
-- `z = ![3 / 2, -(1 / 2)]` at non-negative `ε_target = 1 / 2`, giving exact probability `1`.
private theorem witCkks_mismatch_eq_one :
    let z_act : Fin (witCkksFamily.d 0 / 2) → ℂ := ![(1 / 2 : ℂ), -(1 / 2 : ℂ)]
    let z_bad : Fin (witCkksFamily.d 0 / 2) → ℂ := ![(3 / 2 : ℂ), -(1 / 2 : ℂ)]
    let msg := encList encNat (coeffResidues (castPoly (q := 307)
      (CKKS.encode (m := 2) (by decide) 256 z_act)))
    Game.succProbability (ckksPKDecryptErrorGame witCkksFamily 0 witCkksFamily_d_ne msg 256 z_bad
      (1 / 2)) = 1 := by
  intro z_act z_bad msg
  obtain ⟨hbd, herr⟩ := witEncode_bounds
  have h0 := witSample_exceeds_le_zero
  have hmis : (1 / 2 : ℝ) + (2 + (4 : ℝ) * (pkNoiseBound 4 1 1 1 1 : ℝ)) / 256 <
      ‖z_act ⟨0, by decide⟩ - z_bad ⟨0, by decide⟩‖ := by
    have hsub : z_act ⟨0, by decide⟩ - z_bad ⟨0, by decide⟩ = -1 := by
      change (1 / 2 : ℂ) - (3 / 2 : ℂ) = -1
      norm_num
    rw [hsub, norm_neg, norm_one]
    norm_num [pkNoiseBound]
  exact succProbability_ckksPKDecryptErrorGame_eq_one witCkksFamily 0 witCkksFamily_d_ne
    (CKKS.encode (m := 2) (by decide) 256 z_act) (by norm_num : (0 : ℝ) < 256) z_act z_bad
    130 1 1 1 1 rfl hbd ⟨0, by decide⟩ (herr ⟨0, by decide⟩) (by decide) hmis h0 h0 h0 h0 h0

-- Witness 2b (negative witness for `ckksPKDecryptErrorGameWithEvalKeys`): exact probability `1`
-- with public relinearization and conjugation (`k = 7`) keys at non-negative `ε_target = 1 / 2`.
private example :
    let z_act : Fin (witCkksFamily.d 0 / 2) → ℂ := ![(1 / 2 : ℂ), -(1 / 2 : ℂ)]
    let z_bad : Fin (witCkksFamily.d 0 / 2) → ℂ := ![(3 / 2 : ℂ), -(1 / 2 : ℂ)]
    let msg := encList encNat (coeffResidues (castPoly (q := 307)
      (CKKS.encode (m := 2) (by decide) 256 z_act)))
    Game.succProbability (ckksPKDecryptErrorGameWithEvalKeys witCkksFamily (fun _ => 1)
      (fun _ => 9) (fun _ => 7) 0 witCkksFamily_d_ne msg 256 z_bad (1 / 2)) = 1 := by
  intro z_act z_bad msg
  rw [ckksPKDecryptErrorGameWithEvalKeys_eq]
  exact witCkks_mismatch_eq_one

-- Witness 3 (growing PPT family): instantiates `computableInPolyTime_ckksPhaseWord` on
-- `d κ = 2 * (κ + 1)` and `q κ = 6 * κ + 5`.
private example :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      ckksPhaseWord (2 * (p.1 + 1)) (6 * p.1 + 5) p.2.1 p.2.2)
      (encKeyedInput encBits) encBits := by
  have hd : ComputableInPolyTime (fun κ => 2 * (κ + 1)) encUnary encUnary := by realize_ppt
  have hq : ComputableInPolyTime (fun κ => 6 * κ + 5) encUnary encNat := by realize_ppt
  exact computableInPolyTime_ckksPhaseWord hd hq

end Cslib.Crypto.RLWE.PublicKey
