/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance
public import CslibFrontier.Crypto.Computational.RLWE.SchemeSwitch
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Encoding
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Game and Sub-Gaussian Tails for CKKS ↔ TFHE Scheme Switching

Probabilistic decoding-error game, generic tail union bound, independent sub-Gaussian `ℓ_∞` tail
specialization, and exact `= 1` target-mismatch theorem for end-to-end slotwise negacyclic LUT
evaluation `ckksEvalLUT` (`CslibFrontier.Crypto.Computational.RLWE.SchemeSwitch`; background:
[ChenDaiKimSong2021], [CheonHanKimKimSong2018], [CheonKimKimSong2017],
[ChillottiGamaGeorgievaIzabachene2016], [Hoeffding1963], [Vershynin2018]):

1. **Key bundle and sampling law** (`SchemeSwitchKeys`, `schemeSwitchKeysLaw`): packages the
   six key families consumed by `ckksEvalLUT` (`rotS2C`, `bk`, `ksk`, `kb`, `rotC2S`, `ck`) and
   samples them conditional on `(s, s_in)` by reusing `RLWE.kskLaw`, `Probability.PMF.pi`, and
   `TFHE.tfheEvalKeyLaw` (`TFHE.bkLaw` and `TFHE.lweKskLaw`).
2. **Decoding-error game** (`ckksEvalLUTDecodeErrorGame`): samples `(s, s_in)`, fresh uniform
   input masks `(aLo, aHi)`, integer input errors `(errLo, errHi)`, and evaluation keys
   `keys ← schemeSwitchKeysLaw`, executes `ckksEvalLUT`, decrypts both output halves with
   `CKKS.decrypt` at scale `Δ_c2s * 2 ^ m`, and returns `true` iff some lower or upper slot
   deviates from `fVal` by strictly more than `ε_target`.
3. **Union bound, sub-Gaussian specialization, and target mismatch**
   (`succProbability_ckksEvalLUTDecodeErrorGame_le`,
   `succProbability_ckksEvalLUTDecodeErrorGame_le_of_subgaussian`,
   `succProbability_ckksEvalLUTDecodeErrorGame_eq_one`): bounds the game probability by a sum of
   separately bounded entrywise tails across `(errLo, errHi)` and all six key-error families,
   specializes to independent sub-Gaussian coefficient laws without requiring positivity on the
   variance proxies `σ : ℝ≥0`, and establishes exact probability `1` when a supported target slot
   deviates beyond `ε_target + E_out / (Δ_c2s * 2 ^ m)`.

## Scope

* **Conditioning structure:** conditional on the sampled secrets `(s, s_in)`, the uniform input
  masks, input errors, and six evaluation-key error families are sampled independently. Every tail
  bound is a union bound (sum of separately bounded entrywise `ℓ_∞` tails) propagated through the
  deterministic worst-case envelope of `ckksEvalLUT_phase_and_error_le` and
  `CKKS.decrypt_approx_error_le`; variance-based propagation across switching stages is outside
  scope.
* **Parameter constraints:** `ckksEvalLUTDecodeErrorGame` takes only structural key-switch
  parameters (`b_*`, `ℓ_*`), keeping analysis-only `KeySwitchSpec.noiseBound` fields out of the
  game expression. Inheriting `ckksEvalLUT_phase_and_error_le`, the main theorems
  assume `1 ≤ m` and `Odd q` (deriving `NeZero q` from `Odd q`, and ensuring `2 ^ m` is invertible
  modulo `q` for `InspiRING.Pack`). Decryption correctness requires `0 < Δ_c2s` and the
  no-wraparound guard `Δ_c2s * 2 ^ m * B_f + E_out < q / 2` (for `q > 0`, `centerLiftPoly` maps
  into `(-q / 2, q / 2]`). Modulus-switch approximation is quantified modulo `2 * 2 ^ m` (`∃ k : ℤ`)
  to accommodate negative centered slots.
* **Zero-proxy convention:** sub-Gaussian theorems take `σ_* : ℝ≥0` with no positivity side
  condition; at `σ = 0`, division by zero gives `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`,
  yielding a valid trivial upper bound.
* **Exact `= 1` theorem:** `succProbability_ckksEvalLUTDecodeErrorGame_eq_one` establishes
  sharpness for a target-slot mismatch where an actual LUT output `fVal_actual` on the laws'
  supports differs from the declared target `fVal` by more than
  `ε_target + E_out / (Δ_c2s * 2 ^ m)`.
* No computational hardness assumptions, concrete deployment parameters, or runtime certificates
  are included.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SchemeSwitch.SchemeSwitchKeys`: bundle of the six evaluation-key families
  passed to `ckksEvalLUT`.
* `Cslib.Crypto.RLWE.SchemeSwitch.schemeSwitchKeysLaw`: conditional sampling distribution over
  `SchemeSwitchKeys` reusing `RLWE.kskLaw` and `TFHE.tfheEvalKeyLaw`.
* `Cslib.Crypto.RLWE.SchemeSwitch.ckksEvalLUTDecodeErrorGame`: probabilistic approximate
  decoding-error game for `ckksEvalLUT`.

## Main results

* `Cslib.Crypto.RLWE.SchemeSwitch.succProbability_ckksEvalLUTDecodeErrorGame_le`: generic tail
  union bound on `ckksEvalLUTDecodeErrorGame`.
* `Cslib.Crypto.RLWE.SchemeSwitch.succProbability_ckksEvalLUTDecodeErrorGame_le_of_subgaussian`:
  exponential `ℓ_∞` tail bound under independent sub-Gaussian coefficient error laws.
* `Cslib.Crypto.RLWE.SchemeSwitch.succProbability_ckksEvalLUTDecodeErrorGame_eq_one`: exact
  probability `1` under support bounds and a target-slot mismatch exceeding the error budget.

## References

Background references only.

* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021, LNCS vol. 12726, pp. 460--479, Springer, 2021
  (full version: Cryptology ePrint Archive, Paper 2020/015).
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], EUROCRYPT 2018, LNCS, pp. 360--384, Springer International
  Publishing, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS vol. 10624, pp. 409--437, Springer, 2017.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016,
  LNCS vol. 10031, pp. 3--33, Springer, 2016.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics,
  vol. 47, Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.SchemeSwitch

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.Crypto.RLWE.TFHE
open Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Evaluation-Key Bundle, Sampling Law, and Decoding-Error Game -/

/-- Bundle of the six evaluation-key families consumed by `ckksEvalLUT`: `SlotToCoeff` rotation
keys, TFHE bootstrapping key, LWE key-switching key, InspiRING packing key bundle, `CoeffToSlot`
rotation keys, and `CoeffToSlot` conjugation key. -/
@[ext] structure SchemeSwitchKeys (m q ℓ_s2c ℓ_g ℓ_ks ℓ_pk ℓ_c2s n : ℕ) where
  /-- `SlotToCoeff` rotation key-switching keys. -/
  rotS2C : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ_s2c
  /-- TFHE bootstrapping key (vector of RGSW ciphertexts). -/
  bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g
  /-- LWE key-switching key from `s.coeffs` to `binarySecret q s_in`. -/
  ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks
  /-- InspiRING two-KSK automorphism key bundle. -/
  kb : InspiRING.KeyBundle (2 ^ m) q ℓ_pk
  /-- `CoeffToSlot` rotation key-switching keys. -/
  rotC2S : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ_c2s
  /-- `CoeffToSlot` complex-conjugation key-switching key. -/
  ck : KeySwitchKey (2 ^ m) q ℓ_c2s

/-- Conditional sampling law for `SchemeSwitchKeys` given `(s, s_in)`: draws `rotS2C`, `rotC2S`,
`kb.ksk5`, `kb.kskNeg`, and `ck` independently via `Probability.PMF.pi` and `RLWE.kskLaw`, and
draws `(bk, ksk)` via `TFHE.tfheEvalKeyLaw` (`TFHE.bkLaw` and `TFHE.lweKskLaw`). -/
@[expose] noncomputable def schemeSwitchKeysLaw
    {m q ℓ_s2c ℓ_g ℓ_ks ℓ_pk ℓ_c2s n : ℕ} [NeZero q]
    (b_s2c b_g b_ks b_pk b_c2s : ℕ)
    (s : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → Bool)
    (rotS2CErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (kb5ErrLaw kbNegErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2SErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckErrLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    PMF (SchemeSwitchKeys m q ℓ_s2c ℓ_g ℓ_ks ℓ_pk ℓ_c2s n) := do
  let rotS2C ← Probability.PMF.pi fun j : Fin (2 ^ m / 2) =>
    kskLaw ℓ_s2c b_s2c ((rotS2CErrLaw j).map (castPoly (q := q))) s
      (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s)
  let rotC2S ← Probability.PMF.pi fun j : Fin (2 ^ m / 2) =>
    kskLaw ℓ_c2s b_c2s ((rotC2SErrLaw j).map (castPoly (q := q))) s
      (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s)
  let ksk5 ← kskLaw ℓ_pk b_pk (kb5ErrLaw.map (castPoly (q := q))) s
    (galoisAutomorph 5 odd_five s)
  let kskNeg ← kskLaw ℓ_pk b_pk (kbNegErrLaw.map (castPoly (q := q))) s
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s)
  let ck ← kskLaw ℓ_c2s b_c2s (ckErrLaw.map (castPoly (q := q))) s
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_sub_one (pow_ne_zero m two_ne_zero)) s)
  let tfhe ← tfheEvalKeyLaw b_g b_ks s s_in bkErrLaw kskErrLaw
  pure ⟨rotS2C, tfhe.bk, tfhe.ksk, ⟨ksk5, kskNeg⟩, rotC2S, ck⟩

open Classical in
/-- Probabilistic approximate decoding-error game for `ckksEvalLUT`: samples `(s, s_in)`, fresh
uniform masks `(aLo, aHi)`, integer input errors `(errLo, errHi)`, and evaluation keys from
`schemeSwitchKeysLaw`; forms ciphertexts with phases `castPoly (msgLo + errLo)` and
`castPoly (msgHi + errHi)`; runs `ckksEvalLUT`; decrypts both output halves at scale
`Δ_c2s * 2 ^ m`; and returns `true` iff some lower or upper slot differs from `fVal` by strictly
more than `ε_target`. -/
@[expose] noncomputable def ckksEvalLUTDecodeErrorGame
    {m q ℓ_g ℓ_ks n : ℕ} [NeZero q]
    (b_s2c ℓ_s2c b_c2s ℓ_c2s b_g b_ks b_pk ℓ_pk : ℕ)
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (sInLaw : PMF (Fin n → Bool))
    (rotS2CErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (kb5ErrLaw kbNegErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2SErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckErrLaw errLoLaw errHiLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msgLo msgHi : Negacyclic ℤ (2 ^ m))
    (diagLoS2C diagHiS2C : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (f : ZMod (2 * 2 ^ m) → ZMod q)
    (diagLoC2S diagHiC2S : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (Δ_c2s : ℝ) (fVal : Fin (2 ^ m) → ℤ) (ε_target : ℝ) : Game := do
  let s ← sRLWELaw
  let s_in ← sInLaw
  let aLo ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let aHi ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let errLo ← errLoLaw
  let errHi ← errHiLaw
  let keys : SchemeSwitchKeys m q ℓ_s2c ℓ_g ℓ_ks ℓ_pk ℓ_c2s n ←
    schemeSwitchKeysLaw b_s2c b_g b_ks b_pk b_c2s s s_in
      rotS2CErrLaw bkErrLaw kskErrLaw kb5ErrLaw kbNegErrLaw rotC2SErrLaw ckErrLaw
  let ctLo : Ciphertext (2 ^ m) q := ⟨aLo, aLo * s + castPoly (msgLo + errLo)⟩
  let ctHi : Ciphertext (2 ^ m) q := ⟨aHi, aHi * s + castPoly (msgHi + errHi)⟩
  let out := ckksEvalLUT b_s2c b_g b_ks b_pk b_c2s keys.rotS2C diagLoS2C diagHiS2C
    keys.bk keys.ksk f keys.kb keys.rotC2S keys.ck diagLoC2S diagHiC2S ctLo ctHi
  let Δ_out := Δ_c2s * ((2 ^ m : ℕ) : ℝ)
  pure (decide (∃ j : Fin (2 ^ m / 2),
    ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) Δ_out s out.1 j -
      (fVal ⟨j.val, lt_of_lt_of_le j.isLt (Nat.div_le_self _ 2)⟩ : ℂ)‖ ∨
    ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) Δ_out s out.2 j -
      (fVal ⟨2 ^ m / 2 + j.val,
        lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
          (by simpa only [two_mul] using Nat.mul_div_le (2 ^ m) 2)⟩ : ℂ)‖))

/-! ### Shared Private Key-Law and Decryption-Error Helpers -/

private def ValidKeys {m q ℓ_g ℓ_ks ℓ_pk n : ℕ}
    (ksS2C ksC2S : KeySwitchSpec) (b_g b_ks b_pk B_rgsw B_lweks B_pk : ℕ)
    (s : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → Bool)
    (keys : SchemeSwitchKeys m q ksS2C.ℓ ℓ_g ℓ_ks ℓ_pk ksC2S.ℓ n) : Prop :=
  ksS2C.ValidRotKeys s keys.rotS2C ∧
  ksC2S.ValidRotKeys s keys.rotC2S ∧
  ksC2S.ValidConjKey (pow_ne_zero m two_ne_zero) s keys.ck ∧
  (∃ e5 eNeg : Fin ℓ_pk → Negacyclic ℤ (2 ^ m),
    InspiRING.IsKeyBundle b_pk s keys.kb e5 eNeg ∧
    (∀ j i, |(e5 j).coeffs i| ≤ (B_pk : ℤ)) ∧
    (∀ j i, |(eNeg j).coeffs i| ≤ (B_pk : ℤ))) ∧
  (∃ e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m),
    IsBootstrappingKey b_g s s_in keys.bk e₀ e₁ ∧
    (∀ k j i, |(e₀ k j).coeffs i| ≤ (B_rgsw : ℤ)) ∧
    (∀ k j i, |(e₁ k j).coeffs i| ≤ (B_rgsw : ℤ))) ∧
  (∃ e_ksk : Fin (2 ^ m) → Fin ℓ_ks → ℤ,
    IsLWEKeySwitchKey b_ks (binarySecret q s_in) s.coeffs keys.ksk e_ksk ∧
    ∀ j r, |e_ksk j r| ≤ (B_lweks : ℤ))

private theorem toOuterMeasure_schemeSwitchKeysLaw_bind_le
    {m q ℓ_g ℓ_ks ℓ_pk n : ℕ} [NeZero q]
    (ksS2C ksC2S : KeySwitchSpec) (b_g b_ks b_pk B_rgsw B_lweks B_pk : ℕ)
    (hq_s2c : q ≤ 2 ^ (ksS2C.ℓ * ksS2C.b)) (hq_c2s : q ≤ 2 ^ (ksC2S.ℓ * ksC2S.b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → Bool)
    (rotS2CErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (kb5ErrLaw kbNegErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2SErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (δ_rotS2C : Fin (2 ^ m / 2) → ℝ≥0) (δ_bk δ_ksk δ_kb5 δ_kbNeg : ℝ≥0)
    (δ_rotC2S : Fin (2 ^ m / 2) → ℝ≥0) (δ_ck : ℝ≥0)
    (hrotS2C : ∀ j, (rotS2CErrLaw j).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (ksS2C.noiseBound : ℤ)} ≤ δ_rotS2C j)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i, |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk)
    (hkb5 : kb5ErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_pk : ℤ)} ≤ δ_kb5)
    (hkbNeg : kbNegErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_pk : ℤ)} ≤ δ_kbNeg)
    (hrotC2S : ∀ j, (rotC2SErrLaw j).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (ksC2S.noiseBound : ℤ)} ≤ δ_rotC2S j)
    (hck : ckErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (ksC2S.noiseBound : ℤ)} ≤ δ_ck)
    (ev : Set Bool)
    (cont : SchemeSwitchKeys m q ksS2C.ℓ ℓ_g ℓ_ks ℓ_pk ksC2S.ℓ n → PMF Bool)
    (hgood : ∀ keys, ValidKeys ksS2C ksC2S b_g b_ks b_pk B_rgsw B_lweks B_pk s s_in keys →
      (cont keys).toOuterMeasure ev ≤ 0) :
    ((schemeSwitchKeysLaw ksS2C.b b_g b_ks b_pk ksC2S.b s s_in rotS2CErrLaw bkErrLaw kskErrLaw
      kb5ErrLaw kbNegErrLaw rotC2SErrLaw ckErrLaw).bind cont).toOuterMeasure ev ≤
      (((∑ j : Fin (2 ^ m / 2), (ksS2C.ℓ : ℝ≥0) * δ_rotS2C j) +
        (∑ j : Fin (2 ^ m / 2), (ksC2S.ℓ : ℝ≥0) * δ_rotC2S j) +
        (ℓ_pk : ℝ≥0) * δ_kb5 + (ℓ_pk : ℝ≥0) * δ_kbNeg + (ksC2S.ℓ : ℝ≥0) * δ_ck +
        δ_bk + δ_ksk : ℝ≥0) : ℝ≥0∞) := by
  simp only [schemeSwitchKeysLaw, tfheEvalKeyLaw, bkLaw, pmf_norm]
  refine (toOuterMeasure_pi_kskLaw_bind_le (q := fun _ => q) (ℓ := fun _ => ksS2C.ℓ)
      ksS2C.b ksS2C.noiseBound rotS2CErrLaw (fun _ => s) _ δ_rotS2C hrotS2C ev _
    fun rotS2C hRS =>
    toOuterMeasure_pi_kskLaw_bind_le (q := fun _ => q) (ℓ := fun _ => ksC2S.ℓ)
      ksC2S.b ksC2S.noiseBound rotC2SErrLaw (fun _ => s) _ δ_rotC2S hrotC2S ev _
    fun rotC2S hRC =>
    toOuterMeasure_kskLaw_bind_le kb5ErrLaw s _ hkb5 ev _
    fun ksk5 ⟨e5, he5_ph, he5_bd⟩ =>
    toOuterMeasure_kskLaw_bind_le kbNegErrLaw s _ hkbNeg ev _
    fun kskNeg ⟨eNeg, heNeg_ph, heNeg_bd⟩ =>
    toOuterMeasure_kskLaw_bind_le ckErrLaw s _ hck ev _
    fun ck hCK =>
    toOuterMeasure_rgswVec_bind_le b_g B_rgsw s (fun i => if s_in i then 1 else 0) bkErrLaw
      δ_bk δ_ksk ev _ hbk fun bk hBK =>
    toOuterMeasure_lweKskLaw_bind_le b_ks B_lweks (binarySecret q s_in) s.coeffs kskErrLaw
      δ_ksk ev _ hksk fun ksk hKSK =>
    hgood ⟨rotS2C, bk, ksk, ⟨ksk5, kskNeg⟩, rotC2S, ck⟩
      ⟨⟨hq_s2c, hRS⟩, ⟨hq_c2s, hRC⟩, ⟨hq_c2s, hCK⟩,
        ⟨e5, eNeg, ⟨he5_ph, heNeg_ph⟩, he5_bd, heNeg_bd⟩, hBK, hKSK⟩).trans ?_
  push_cast
  simp only [add_assoc, le_rfl]

private theorem ckksEvalLUT_decrypt_error_le
    {m q ℓ_g ℓ_ks ℓ_pk n B_err : ℕ} (hm : 1 ≤ m) (hq_odd : Odd q)
    (ksS2C ksC2S : KeySwitchSpec) (b_g b_ks b_pk B_rgsw B_lweks B_pk : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk))
    (s : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → Bool)
    (keys : SchemeSwitchKeys m q ksS2C.ℓ ℓ_g ℓ_ks ℓ_pk ksC2S.ℓ n)
    (hkeys : ValidKeys ksS2C ksC2S b_g b_ks b_pk B_rgsw B_lweks B_pk s s_in keys)
    (diagLoS2C diagHiS2C : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (Δ_s2c : ℝ)
    (zLo zHi : Fin (2 ^ m / 2) → ℝ) {ε_s2c ε_in B_lo B_hi : ℝ}
    (happroxLoS2C : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagLoS2C k) j -
        (Δ_s2c : ℂ) * slotToCoeffMat m false j (j + k)‖ ≤ ε_s2c)
    (happroxHiS2C : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagHiS2C k) j -
        (Δ_s2c : ℂ) * slotToCoeffMat m true j (j + k)‖ ≤ ε_s2c)
    (aLo aHi : Negacyclic (ZMod q) (2 ^ m)) (msgLo errLo msgHi errHi : Negacyclic ℤ (2 ^ m))
    (hmsgLo : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msgLo j‖ ≤ B_lo)
    (hmsgHi : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msgHi j‖ ≤ B_hi)
    (hencLo : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) msgLo j - (zLo j : ℂ)‖ ≤ ε_in)
    (hencHi : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) msgHi j - (zHi j : ℂ)‖ ≤ ε_in)
    (herrLo : ∀ i, |errLo.coeffs i| ≤ (B_err : ℤ)) (herrHi : ∀ i, |errHi.coeffs i| ≤ (B_err : ℤ))
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : Fin (2 ^ m) → ZMod (2 * 2 ^ m)) (fVal : Fin (2 ^ m) → ℤ) (B_f tol : ℝ)
    (hfVal : ∀ r : Fin (2 ^ m), f (mSlot r) = (fVal r : ZMod q))
    (hBf : ∀ r : Fin (2 ^ m), |(fVal r : ℝ)| ≤ B_f)
    (htol : ∀ r : Fin (2 ^ m), ∃ k : ℤ,
      |(2 * (2 ^ m : ℕ) : ℝ) / q * (Δ_s2c * (joinHalves hm zLo zHi).coeffs r) -
        (((mSlot r).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ))| ≤ tol)
    (hflat : ∀ (r : Fin (2 ^ m)) (δ : ℤ),
      |(δ : ℝ)| ≤ tol +
        (2 * (2 ^ m : ℕ) : ℝ) / q *
          (ckksToLWEError m ksS2C Δ_s2c ε_s2c ε_in B_lo B_hi
              (((2 ^ m : ℕ) : ℝ) * (B_err : ℝ)) (((2 ^ m : ℕ) : ℝ) * (B_err : ℝ)) +
            ((2 ^ m * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) : ℝ)) +
        (1 + (n : ℝ)) / 2 →
      f (mSlot r + (δ : ZMod (2 * 2 ^ m))) = f (mSlot r))
    (diagLoC2S diagHiC2S : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) {Δ_c2s ε_c2s : ℝ}
    (hΔ_c2s : 0 < Δ_c2s)
    (happroxLoC2S : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagLoC2S k) j -
        (Δ_c2s : ℂ) * (slotToCoeffMat m false).conjTranspose j (j + k)‖ ≤ ε_c2s)
    (happroxHiC2S : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagHiC2S k) j -
        (Δ_c2s : ℂ) * (slotToCoeffMat m true).conjTranspose j (j + k)‖ ≤ ε_c2s)
    (hnowrap : Δ_c2s * ((2 ^ m : ℕ) : ℝ) * B_f +
      (lweToCKKSError m b_pk ℓ_pk B_pk ksC2S Δ_c2s ε_c2s
          (B_f + (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)) +
        |Δ_c2s| * ((2 ^ m : ℕ) : ℝ) * (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)) <
      (q : ℝ) / 2) :
    let out := ckksEvalLUT ksS2C.b b_g b_ks b_pk ksC2S.b keys.rotS2C diagLoS2C diagHiS2C
      keys.bk keys.ksk f keys.kb keys.rotC2S keys.ck diagLoC2S diagHiC2S
      ⟨aLo, aLo * s + castPoly (msgLo + errLo)⟩ ⟨aHi, aHi * s + castPoly (msgHi + errHi)⟩
    let E_out := lweToCKKSError m b_pk ℓ_pk B_pk ksC2S Δ_c2s ε_c2s
        (B_f + (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)) +
      |Δ_c2s| * ((2 ^ m : ℕ) : ℝ) * (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)
    let Δ_out := Δ_c2s * ((2 ^ m : ℕ) : ℝ)
    ∀ j : Fin (2 ^ m / 2),
      ‖decrypt (pow_ne_zero m two_ne_zero) Δ_out s out.1 j -
          (fVal ⟨j.val, lt_of_lt_of_le j.isLt (Nat.div_le_self _ 2)⟩ : ℂ)‖ ≤ E_out / Δ_out ∧
      ‖decrypt (pow_ne_zero m two_ne_zero) Δ_out s out.2 j -
          (fVal ⟨2 ^ m / 2 + j.val,
            lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
              (by simpa only [two_mul] using Nat.mul_div_le (2 ^ m) 2)⟩ : ℂ)‖ ≤
        E_out / Δ_out := by
  intro out E_out Δ_out j
  obtain ⟨hrkS2C, hrkC2S, hckC2S, ⟨e5, eNeg, hkb, he5, heNeg⟩,
    ⟨e₀, e₁, hbk, he₀, he₁⟩, ⟨e_ksk, hksk, he_ksk⟩⟩ := hkeys
  have hwt : (BitString.weight s_in : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast BitString.weight_le_length s_in
  have hflat' : ∀ (r : Fin (2 ^ m)) (δ : ℤ), |(δ : ℝ)| ≤ tol + (2 * (2 ^ m : ℕ) : ℝ) / q *
      (ckksToLWEError m ksS2C Δ_s2c ε_s2c ε_in B_lo B_hi
          (((2 ^ m : ℕ) : ℝ) * (B_err : ℝ)) (((2 ^ m : ℕ) : ℝ) * (B_err : ℝ)) +
        ((2 ^ m * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) : ℝ)) +
      (1 + (BitString.weight s_in : ℝ)) / 2 → f (mSlot r + (δ : ZMod (2 * 2 ^ m))) = f (mSlot r) :=
    fun r δ hδ => hflat r δ (by linarith)
  obtain ⟨vLo, vHi, hphLo, hphHi, hbdLo, hbdHi⟩ := ckksEvalLUT_phase_and_error_le hm hq_odd
    ksS2C ksC2S b_g b_ks b_pk B_rgsw B_lweks B_pk hq_g hq_ks hq_pk s s_in
    keys.rotS2C hrkS2C diagLoS2C diagHiS2C Δ_s2c zLo zHi happroxLoS2C happroxHiS2C
    ⟨aLo, aLo * s + castPoly (msgLo + errLo)⟩ ⟨aHi, aHi * s + castPoly (msgHi + errHi)⟩
    msgLo errLo msgHi errHi
    (by
      simp only [Ciphertext.phase]
      ring)
    (by
      simp only [Ciphertext.phase]
      ring)
    hmsgLo hmsgHi
    (fun r => norm_embedInt_le _ errLo (B := (B_err : ℝ))
      (fun i => by simpa only [Int.cast_abs, Int.cast_natCast] using
        (Int.cast_le (R := ℝ)).mpr (herrLo i)) r)
    (fun r => norm_embedInt_le _ errHi (B := (B_err : ℝ))
      (fun i => by simpa only [Int.cast_abs, Int.cast_natCast] using
        (Int.cast_le (R := ℝ)).mpr (herrHi i)) r)
    hencLo hencHi keys.bk e₀ e₁ hbk he₀ he₁ keys.ksk e_ksk hksk he_ksk f hf mSlot fVal B_f tol
    hfVal hBf htol hflat' keys.kb e5 eNeg hkb he5 heNeg keys.rotC2S keys.ck hrkC2S hckC2S
    diagLoC2S diagHiC2S Δ_c2s ε_c2s happroxLoC2S happroxHiC2S
  have hΔ_out : 0 < Δ_out := by positivity
  have hcast_eq (r : Fin (2 ^ m)) :
      (Δ_c2s : ℂ) * ((2 ^ m : ℕ) : ℂ) * (fVal r : ℂ) = (Δ_out : ℂ) * (fVal r : ℂ) := by
    simp only [Δ_out]
    push_cast
    ring
  have hbdLo' (r : Fin (2 ^ m / 2)) :
      ‖embedInt (pow_ne_zero m two_ne_zero) vLo r -
        (Δ_out : ℂ) * (fVal ⟨r.val, lt_of_lt_of_le r.isLt (Nat.div_le_self _ 2)⟩ : ℂ)‖ ≤ E_out :=
    by simpa only [hcast_eq] using hbdLo r
  have hbdHi' (r : Fin (2 ^ m / 2)) :
      ‖embedInt (pow_ne_zero m two_ne_zero) vHi r -
        (Δ_out : ℂ) * (fVal ⟨2 ^ m / 2 + r.val,
          lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _)
            (by simpa only [two_mul] using Nat.mul_div_le (2 ^ m) 2)⟩ : ℂ)‖
        ≤ E_out :=
    by simpa only [hcast_eq] using hbdHi r
  exact ⟨decrypt_approx_error_le _ hΔ_out s out.1 vLo _ hphLo
      (fun i => (abs_coeffs_int_le_of_approx hm hΔ_out.le vLo _
        (fun r => by simpa only [Complex.norm_intCast] using hBf _) hbdLo' i).trans_lt hnowrap)
      hbdLo' j,
    decrypt_approx_error_le _ hΔ_out s out.2 vHi _ hphHi
      (fun i => (abs_coeffs_int_le_of_approx hm hΔ_out.le vHi _
        (fun r => by simpa only [Complex.norm_intCast] using hBf _) hbdHi' i).trans_lt hnowrap)
      hbdHi' j⟩

/-! ### Generic Union Bound, Target Mismatch, and Sub-Gaussian Specialization -/

/-- Generic tail union bound for `ckksEvalLUTDecodeErrorGame` (`1 ≤ m`, odd `q`, `0 < Δ_c2s`):
under the modulo-`2 * 2 ^ m` slot approximation, flatness covering `ckksToLWEError` and
`lweKeySwitch` noise, no-wraparound margin `Δ_c2s * 2 ^ m * B_f + E_out < q / 2`, and error budget
`E_out / (Δ_c2s * 2 ^ m) ≤ ε_target`, the decoding-error probability is at most the sum of the
separately bounded entrywise `ℓ_∞` tails of `errLo`, `errHi`, and the six key-error families. -/
theorem succProbability_ckksEvalLUTDecodeErrorGame_le
    {m q ℓ_g ℓ_ks ℓ_pk n B_err : ℕ} (hm : 1 ≤ m) (hq_odd : Odd q)
    (ksS2C ksC2S : KeySwitchSpec) (b_g b_ks b_pk B_rgsw B_lweks B_pk : ℕ)
    (hq_s2c : q ≤ 2 ^ (ksS2C.ℓ * ksS2C.b)) (hq_c2s : q ≤ 2 ^ (ksC2S.ℓ * ksC2S.b))
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m))) (sInLaw : PMF (Fin n → Bool))
    (rotS2CErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (kb5ErrLaw kbNegErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2SErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckErrLaw errLoLaw errHiLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msgLo msgHi : Negacyclic ℤ (2 ^ m))
    (diagLoS2C diagHiS2C : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (Δ_s2c : ℝ)
    (zLo zHi : Fin (2 ^ m / 2) → ℝ) {ε_s2c ε_in B_lo B_hi : ℝ}
    (happroxLoS2C : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagLoS2C k) j -
        (Δ_s2c : ℂ) * slotToCoeffMat m false j (j + k)‖ ≤ ε_s2c)
    (happroxHiS2C : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagHiS2C k) j -
        (Δ_s2c : ℂ) * slotToCoeffMat m true j (j + k)‖ ≤ ε_s2c)
    (hmsgLo : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msgLo j‖ ≤ B_lo)
    (hmsgHi : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msgHi j‖ ≤ B_hi)
    (hencLo : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) msgLo j - (zLo j : ℂ)‖ ≤ ε_in)
    (hencHi : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) msgHi j - (zHi j : ℂ)‖ ≤ ε_in)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : Fin (2 ^ m) → ZMod (2 * 2 ^ m)) (fVal : Fin (2 ^ m) → ℤ) (B_f tol : ℝ)
    (hfVal : ∀ r : Fin (2 ^ m), f (mSlot r) = (fVal r : ZMod q))
    (hBf : ∀ r : Fin (2 ^ m), |(fVal r : ℝ)| ≤ B_f)
    (htol : ∀ r : Fin (2 ^ m), ∃ k : ℤ,
      |(2 * (2 ^ m : ℕ) : ℝ) / q * (Δ_s2c * (joinHalves hm zLo zHi).coeffs r) -
        (((mSlot r).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ))| ≤ tol)
    (hflat : ∀ (r : Fin (2 ^ m)) (δ : ℤ),
      |(δ : ℝ)| ≤ tol +
        (2 * (2 ^ m : ℕ) : ℝ) / q *
          (ckksToLWEError m ksS2C Δ_s2c ε_s2c ε_in B_lo B_hi
              (((2 ^ m : ℕ) : ℝ) * (B_err : ℝ)) (((2 ^ m : ℕ) : ℝ) * (B_err : ℝ)) +
            ((2 ^ m * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) : ℝ)) +
        (1 + (n : ℝ)) / 2 →
      f (mSlot r + (δ : ZMod (2 * 2 ^ m))) = f (mSlot r))
    (diagLoC2S diagHiC2S : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) {Δ_c2s ε_c2s ε_target : ℝ}
    (hΔ_c2s : 0 < Δ_c2s)
    (happroxLoC2S : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagLoC2S k) j -
        (Δ_c2s : ℂ) * (slotToCoeffMat m false).conjTranspose j (j + k)‖ ≤ ε_c2s)
    (happroxHiC2S : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagHiC2S k) j -
        (Δ_c2s : ℂ) * (slotToCoeffMat m true).conjTranspose j (j + k)‖ ≤ ε_c2s)
    (hnowrap : Δ_c2s * ((2 ^ m : ℕ) : ℝ) * B_f +
      (lweToCKKSError m b_pk ℓ_pk B_pk ksC2S Δ_c2s ε_c2s
          (B_f + (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)) +
        |Δ_c2s| * ((2 ^ m : ℕ) : ℝ) * (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)) <
      (q : ℝ) / 2)
    (hbudget :
      (lweToCKKSError m b_pk ℓ_pk B_pk ksC2S Δ_c2s ε_c2s
          (B_f + (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)) +
        |Δ_c2s| * ((2 ^ m : ℕ) : ℝ) * (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)) /
        (Δ_c2s * ((2 ^ m : ℕ) : ℝ)) ≤ ε_target)
    (δ_errLo δ_errHi : ℝ≥0) (δ_rotS2C : Fin (2 ^ m / 2) → ℝ≥0)
    (δ_bk δ_ksk δ_kb5 δ_kbNeg : ℝ≥0) (δ_rotC2S : Fin (2 ^ m / 2) → ℝ≥0) (δ_ck : ℝ≥0)
    (herrLo : errLoLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_err : ℤ)} ≤ δ_errLo)
    (herrHi : errHiLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_err : ℤ)} ≤ δ_errHi)
    (hrotS2C : ∀ j, (rotS2CErrLaw j).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (ksS2C.noiseBound : ℤ)} ≤ δ_rotS2C j)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i, |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk)
    (hkb5 : kb5ErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_pk : ℤ)} ≤ δ_kb5)
    (hkbNeg : kbNegErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_pk : ℤ)} ≤ δ_kbNeg)
    (hrotC2S : ∀ j, (rotC2SErrLaw j).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (ksC2S.noiseBound : ℤ)} ≤ δ_rotC2S j)
    (hck : ckErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (ksC2S.noiseBound : ℤ)} ≤ δ_ck) :
    letI : NeZero q := ⟨hq_odd.pos.ne'⟩
    (ckksEvalLUTDecodeErrorGame ksS2C.b ksS2C.ℓ ksC2S.b ksC2S.ℓ b_g b_ks b_pk ℓ_pk sRLWELaw sInLaw
      rotS2CErrLaw bkErrLaw kskErrLaw kb5ErrLaw kbNegErrLaw rotC2SErrLaw ckErrLaw errLoLaw errHiLaw
      msgLo msgHi diagLoS2C diagHiS2C f diagLoC2S diagHiC2S Δ_c2s fVal ε_target).succProbability ≤
      δ_errLo + δ_errHi +
        (∑ j : Fin (2 ^ m / 2), (ksS2C.ℓ : ℝ≥0) * δ_rotS2C j) +
        (∑ j : Fin (2 ^ m / 2), (ksC2S.ℓ : ℝ≥0) * δ_rotC2S j) +
        (ℓ_pk : ℝ≥0) * δ_kb5 + (ℓ_pk : ℝ≥0) * δ_kbNeg + (ksC2S.ℓ : ℝ≥0) * δ_ck +
        δ_bk + δ_ksk := by
  let : NeZero q := ⟨hq_odd.pos.ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  rw [ckksEvalLUTDecodeErrorGame]
  simp only [pmf_norm]
  refine (Probability.PMF.toOuterMeasure_bind_le _ _ _ fun s =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun s_in =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun aLo =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun aHi =>
    (Probability.PMF.toOuterMeasure_bind_le_add errLoLaw _
      {e | ¬ ∀ i, |e.coeffs i| ≤ (B_err : ℤ)} {true} _ fun errLo _ hlo =>
      (Probability.PMF.toOuterMeasure_bind_le_add errHiLaw _
        {e | ¬ ∀ i, |e.coeffs i| ≤ (B_err : ℤ)} {true} _ fun errHi _ hhi =>
        toOuterMeasure_schemeSwitchKeysLaw_bind_le ksS2C ksC2S b_g b_ks b_pk B_rgsw B_lweks B_pk
          hq_s2c hq_c2s s s_in rotS2CErrLaw bkErrLaw kskErrLaw kb5ErrLaw kbNegErrLaw
          rotC2SErrLaw ckErrLaw δ_rotS2C δ_bk δ_ksk δ_kb5 δ_kbNeg δ_rotC2S δ_ck
          hrotS2C hbk hksk hkb5 hkbNeg hrotC2S hck {true} _ fun keys hkeys => by
            have hdec := ckksEvalLUT_decrypt_error_le hm hq_odd ksS2C ksC2S b_g b_ks b_pk
              B_rgsw B_lweks B_pk hq_g hq_ks hq_pk s s_in keys hkeys diagLoS2C diagHiS2C
              Δ_s2c zLo zHi happroxLoS2C happroxHiS2C aLo aHi msgLo errLo msgHi errHi
              hmsgLo hmsgHi hencLo hencHi (not_not.mp hlo) (not_not.mp hhi) f hf mSlot fVal
              B_f tol hfVal hBf htol hflat diagLoC2S diagHiC2S hΔ_c2s happroxLoC2S happroxHiC2S
              hnowrap
            refine (le_of_eq ?_)
            have hno : ¬ ∃ j : Fin (2 ^ m / 2),
                ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_c2s * ((2 ^ m : ℕ) : ℝ)) s
                  (ckksEvalLUT ksS2C.b b_g b_ks b_pk ksC2S.b keys.rotS2C diagLoS2C diagHiS2C
                    keys.bk keys.ksk f keys.kb keys.rotC2S keys.ck diagLoC2S diagHiC2S
                    ⟨aLo, aLo * s + castPoly (msgLo + errLo)⟩
                    ⟨aHi, aHi * s + castPoly (msgHi + errHi)⟩).1 j -
                  (fVal ⟨j.val, lt_of_lt_of_le j.isLt (Nat.div_le_self _ 2)⟩ : ℂ)‖ ∨
                ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_c2s * ((2 ^ m : ℕ) : ℝ)) s
                  (ckksEvalLUT ksS2C.b b_g b_ks b_pk ksC2S.b keys.rotS2C diagLoS2C diagHiS2C
                    keys.bk keys.ksk f keys.kb keys.rotC2S keys.ck diagLoC2S diagHiC2S
                    ⟨aLo, aLo * s + castPoly (msgLo + errLo)⟩
                    ⟨aHi, aHi * s + castPoly (msgHi + errHi)⟩).2 j -
                  (fVal ⟨2 ^ m / 2 + j.val,
                    lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
                      (by simpa only [two_mul] using Nat.mul_div_le (2 ^ m) 2)⟩ : ℂ)‖ :=
              fun ⟨j, hj⟩ => by
                cases hj with
                | inl h => exact not_le_of_gt h ((hdec j).1.trans hbudget)
                | inr h => exact not_le_of_gt h ((hdec j).2.trans hbudget)
            rw [decide_eq_false hno]
            simp).trans
        (add_le_add herrHi le_rfl)).trans (add_le_add herrLo le_rfl)).trans_eq ?_
  push_cast
  ring

/-- Sub-Gaussian specialization of `succProbability_ckksEvalLUTDecodeErrorGame_le`: when
`errLo`, `errHi`, and all six key-error families have independent finite-support coefficient laws
satisfying `HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_* ^ 2)` (with no positivity assumption on
`σ_* : ℝ≥0`), the decoding-error probability is bounded by the explicit sum of exponential `ℓ_∞`
tails. -/
theorem succProbability_ckksEvalLUTDecodeErrorGame_le_of_subgaussian
    {m q ℓ_g ℓ_ks ℓ_pk n B_err : ℕ} (hm : 1 ≤ m) (hq_odd : Odd q)
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (ksS2C ksC2S : KeySwitchSpec) (b_g b_ks b_pk B_rgsw B_lweks B_pk : ℕ)
    (hq_s2c : q ≤ 2 ^ (ksS2C.ℓ * ksS2C.b)) (hq_c2s : q ≤ 2 ^ (ksC2S.ℓ * ksC2S.b))
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m))) (sInLaw : PMF (Fin n → Bool))
    (val : Ω → ℤ)
    (μ_rotS2C : Fin (2 ^ m / 2) → Fin (2 ^ m) → PMF Ω)
    (μ_bk : Fin n → RGSWCoeffIdx (2 ^ m) ℓ_g → PMF Ω)
    (μ_ksk : Fin (2 ^ m) × Fin ℓ_ks → PMF Ω)
    (μ_kb5 μ_kbNeg : Fin (2 ^ m) → PMF Ω)
    (μ_rotC2S : Fin (2 ^ m / 2) → Fin (2 ^ m) → PMF Ω)
    (μ_ck μ_errLo μ_errHi : Fin (2 ^ m) → PMF Ω)
    (σ_s2c σ_bk σ_ksk σ_pk σ_c2s σ_err : ℝ≥0)
    (hsub_rotS2C : ∀ j i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_s2c ^ 2)
      (μ_rotS2C j i).toMeasure)
    (hsub_bk : ∀ k idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_bk ^ 2)
      (μ_bk k idx).toMeasure)
    (hsub_ksk : ∀ p, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_ksk ^ 2) (μ_ksk p).toMeasure)
    (hsub_kb5 : ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_pk ^ 2) (μ_kb5 i).toMeasure)
    (hsub_kbNeg : ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_pk ^ 2) (μ_kbNeg i).toMeasure)
    (hsub_rotC2S : ∀ j i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_c2s ^ 2)
      (μ_rotC2S j i).toMeasure)
    (hsub_ck : ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_c2s ^ 2) (μ_ck i).toMeasure)
    (hsub_errLo : ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_err ^ 2) (μ_errLo i).toMeasure)
    (hsub_errHi : ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_err ^ 2) (μ_errHi i).toMeasure)
    (msgLo msgHi : Negacyclic ℤ (2 ^ m))
    (diagLoS2C diagHiS2C : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (Δ_s2c : ℝ)
    (zLo zHi : Fin (2 ^ m / 2) → ℝ) {ε_s2c ε_in B_lo B_hi : ℝ}
    (happroxLoS2C : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagLoS2C k) j -
        (Δ_s2c : ℂ) * slotToCoeffMat m false j (j + k)‖ ≤ ε_s2c)
    (happroxHiS2C : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagHiS2C k) j -
        (Δ_s2c : ℂ) * slotToCoeffMat m true j (j + k)‖ ≤ ε_s2c)
    (hmsgLo : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msgLo j‖ ≤ B_lo)
    (hmsgHi : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msgHi j‖ ≤ B_hi)
    (hencLo : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) msgLo j - (zLo j : ℂ)‖ ≤ ε_in)
    (hencHi : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) msgHi j - (zHi j : ℂ)‖ ≤ ε_in)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : Fin (2 ^ m) → ZMod (2 * 2 ^ m)) (fVal : Fin (2 ^ m) → ℤ) (B_f tol : ℝ)
    (hfVal : ∀ r : Fin (2 ^ m), f (mSlot r) = (fVal r : ZMod q))
    (hBf : ∀ r : Fin (2 ^ m), |(fVal r : ℝ)| ≤ B_f)
    (htol : ∀ r : Fin (2 ^ m), ∃ k : ℤ,
      |(2 * (2 ^ m : ℕ) : ℝ) / q * (Δ_s2c * (joinHalves hm zLo zHi).coeffs r) -
        (((mSlot r).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ))| ≤ tol)
    (hflat : ∀ (r : Fin (2 ^ m)) (δ : ℤ),
      |(δ : ℝ)| ≤ tol +
        (2 * (2 ^ m : ℕ) : ℝ) / q *
          (ckksToLWEError m ksS2C Δ_s2c ε_s2c ε_in B_lo B_hi
              (((2 ^ m : ℕ) : ℝ) * (B_err : ℝ)) (((2 ^ m : ℕ) : ℝ) * (B_err : ℝ)) +
            ((2 ^ m * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) : ℝ)) +
        (1 + (n : ℝ)) / 2 →
      f (mSlot r + (δ : ZMod (2 * 2 ^ m))) = f (mSlot r))
    (diagLoC2S diagHiC2S : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) {Δ_c2s ε_c2s ε_target : ℝ}
    (hΔ_c2s : 0 < Δ_c2s)
    (happroxLoC2S : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagLoC2S k) j -
        (Δ_c2s : ℂ) * (slotToCoeffMat m false).conjTranspose j (j + k)‖ ≤ ε_c2s)
    (happroxHiC2S : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagHiC2S k) j -
        (Δ_c2s : ℂ) * (slotToCoeffMat m true).conjTranspose j (j + k)‖ ≤ ε_c2s)
    (hnowrap : Δ_c2s * ((2 ^ m : ℕ) : ℝ) * B_f +
      (lweToCKKSError m b_pk ℓ_pk B_pk ksC2S Δ_c2s ε_c2s
          (B_f + (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)) +
        |Δ_c2s| * ((2 ^ m : ℕ) : ℝ) * (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)) <
      (q : ℝ) / 2)
    (hbudget :
      (lweToCKKSError m b_pk ℓ_pk B_pk ksC2S Δ_c2s ε_c2s
          (B_f + (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)) +
        |Δ_c2s| * ((2 ^ m : ℕ) : ℝ) * (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)) /
        (Δ_c2s * ((2 ^ m : ℕ) : ℝ)) ≤ ε_target) :
    letI : NeZero q := ⟨hq_odd.pos.ne'⟩
    let polyLaw (μ : Fin (2 ^ m) → PMF Ω) :=
      (Probability.PMF.pi μ).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i)
    let errTail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))
    (ckksEvalLUTDecodeErrorGame ksS2C.b ksS2C.ℓ ksC2S.b ksC2S.ℓ b_g b_ks b_pk ℓ_pk sRLWELaw sInLaw
      (fun j => polyLaw (μ_rotS2C j))
      (bkErrLawOfCoeff val μ_bk)
      ((Probability.PMF.pi μ_ksk).map fun ω j r => val (ω (j, r)))
      (polyLaw μ_kb5) (polyLaw μ_kbNeg) (fun j => polyLaw (μ_rotC2S j)) (polyLaw μ_ck)
      (polyLaw μ_errLo) (polyLaw μ_errHi)
      msgLo msgHi diagLoS2C diagHiS2C f diagLoC2S diagHiC2S Δ_c2s fVal ε_target).succProbability ≤
      (2 * 2 ^ m : ℕ) * errTail B_err σ_err +
        ((2 ^ m / 2) * ksS2C.ℓ * 2 ^ m : ℕ) * errTail ksS2C.noiseBound σ_s2c +
        ((2 ^ m / 2) * ksC2S.ℓ * 2 ^ m : ℕ) * errTail ksC2S.noiseBound σ_c2s +
        (2 * ℓ_pk * 2 ^ m : ℕ) * errTail B_pk σ_pk +
        (ksC2S.ℓ * 2 ^ m : ℕ) * errTail ksC2S.noiseBound σ_c2s +
        (2 * n * ℓ_g * 2 ^ m : ℕ) * errTail B_rgsw σ_bk +
        (2 ^ m * ℓ_ks : ℕ) * errTail B_lweks σ_ksk := by
  refine (succProbability_ckksEvalLUTDecodeErrorGame_le hm hq_odd ksS2C ksC2S b_g b_ks b_pk
    B_rgsw B_lweks B_pk hq_s2c hq_c2s hq_g hq_ks hq_pk sRLWELaw sInLaw _ _ _ _ _ _ _ _ _
    msgLo msgHi diagLoS2C diagHiS2C Δ_s2c zLo zHi happroxLoS2C happroxHiS2C hmsgLo hmsgHi
    hencLo hencHi f hf mSlot fVal B_f tol hfVal hBf htol hflat diagLoC2S diagHiC2S hΔ_c2s
    happroxLoC2S happroxHiC2S hnowrap hbudget _ _ _ _ _ _ _ _ _
    (toOuterMeasure_polyOfCoeffLaw_le μ_errLo val σ_err B_err hsub_errLo)
    (toOuterMeasure_polyOfCoeffLaw_le μ_errHi val σ_err B_err hsub_errHi)
    (fun j => toOuterMeasure_polyOfCoeffLaw_le (μ_rotS2C j) val σ_s2c ksS2C.noiseBound
      (hsub_rotS2C j))
    (bkErrLawOfCoeff_tail_subgaussian_le val μ_bk σ_bk B_rgsw hsub_bk)
    (kskErrLaw_tail_subgaussian_le val μ_ksk σ_ksk B_lweks hsub_ksk)
    (toOuterMeasure_polyOfCoeffLaw_le μ_kb5 val σ_pk B_pk hsub_kb5)
    (toOuterMeasure_polyOfCoeffLaw_le μ_kbNeg val σ_pk B_pk hsub_kbNeg)
    (fun j => toOuterMeasure_polyOfCoeffLaw_le (μ_rotC2S j) val σ_c2s ksC2S.noiseBound
      (hsub_rotC2S j))
    (toOuterMeasure_polyOfCoeffLaw_le μ_ck val σ_c2s ksC2S.noiseBound hsub_ck)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply NNReal.coe_injective
  push_cast
  simp only [Real.coe_toNNReal']
  repeat rw [max_eq_left (by positivity)]
  ring

/-- Exact probability `1` for `ckksEvalLUTDecodeErrorGame` under a target-slot mismatch: when
`errLo`, `errHi`, and all six key-error laws are supported within the deterministic bounds,
`f (mSlot r) = (fVal_actual r : ZMod q)` with `|fVal_actual r| ≤ B_f`, and at some slot `(hi, j₀)`
the declared target `fVal` differs from `fVal_actual` by strictly more than
`ε_target + E_out / (Δ_c2s * 2 ^ m)`, the game succeeds with probability exactly `1`. -/
theorem succProbability_ckksEvalLUTDecodeErrorGame_eq_one
    {m q ℓ_g ℓ_ks ℓ_pk n B_err : ℕ} (hm : 1 ≤ m) (hq_odd : Odd q)
    (ksS2C ksC2S : KeySwitchSpec) (b_g b_ks b_pk B_rgsw B_lweks B_pk : ℕ)
    (hq_s2c : q ≤ 2 ^ (ksS2C.ℓ * ksS2C.b)) (hq_c2s : q ≤ 2 ^ (ksC2S.ℓ * ksC2S.b))
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m))) (sInLaw : PMF (Fin n → Bool))
    (rotS2CErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (kb5ErrLaw kbNegErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2SErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckErrLaw errLoLaw errHiLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msgLo msgHi : Negacyclic ℤ (2 ^ m))
    (diagLoS2C diagHiS2C : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (Δ_s2c : ℝ)
    (zLo zHi : Fin (2 ^ m / 2) → ℝ) {ε_s2c ε_in B_lo B_hi : ℝ}
    (happroxLoS2C : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagLoS2C k) j -
        (Δ_s2c : ℂ) * slotToCoeffMat m false j (j + k)‖ ≤ ε_s2c)
    (happroxHiS2C : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagHiS2C k) j -
        (Δ_s2c : ℂ) * slotToCoeffMat m true j (j + k)‖ ≤ ε_s2c)
    (hmsgLo : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msgLo j‖ ≤ B_lo)
    (hmsgHi : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msgHi j‖ ≤ B_hi)
    (hencLo : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) msgLo j - (zLo j : ℂ)‖ ≤ ε_in)
    (hencHi : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) msgHi j - (zHi j : ℂ)‖ ≤ ε_in)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : Fin (2 ^ m) → ZMod (2 * 2 ^ m)) (fVal_actual fVal : Fin (2 ^ m) → ℤ) (B_f tol : ℝ)
    (hfVal : ∀ r : Fin (2 ^ m), f (mSlot r) = (fVal_actual r : ZMod q))
    (hBf : ∀ r : Fin (2 ^ m), |(fVal_actual r : ℝ)| ≤ B_f)
    (htol : ∀ r : Fin (2 ^ m), ∃ k : ℤ,
      |(2 * (2 ^ m : ℕ) : ℝ) / q * (Δ_s2c * (joinHalves hm zLo zHi).coeffs r) -
        (((mSlot r).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ))| ≤ tol)
    (hflat : ∀ (r : Fin (2 ^ m)) (δ : ℤ),
      |(δ : ℝ)| ≤ tol +
        (2 * (2 ^ m : ℕ) : ℝ) / q *
          (ckksToLWEError m ksS2C Δ_s2c ε_s2c ε_in B_lo B_hi
              (((2 ^ m : ℕ) : ℝ) * (B_err : ℝ)) (((2 ^ m : ℕ) : ℝ) * (B_err : ℝ)) +
            ((2 ^ m * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) : ℝ)) +
        (1 + (n : ℝ)) / 2 →
      f (mSlot r + (δ : ZMod (2 * 2 ^ m))) = f (mSlot r))
    (diagLoC2S diagHiC2S : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) {Δ_c2s ε_c2s ε_target : ℝ}
    (hΔ_c2s : 0 < Δ_c2s)
    (happroxLoC2S : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagLoC2S k) j -
        (Δ_c2s : ℂ) * (slotToCoeffMat m false).conjTranspose j (j + k)‖ ≤ ε_c2s)
    (happroxHiC2S : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagHiC2S k) j -
        (Δ_c2s : ℂ) * (slotToCoeffMat m true).conjTranspose j (j + k)‖ ≤ ε_c2s)
    (hnowrap : Δ_c2s * ((2 ^ m : ℕ) : ℝ) * B_f +
      (lweToCKKSError m b_pk ℓ_pk B_pk ksC2S Δ_c2s ε_c2s
          (B_f + (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)) +
        |Δ_c2s| * ((2 ^ m : ℕ) : ℝ) * (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)) <
      (q : ℝ) / 2)
    (hi₀ : Bool) (j₀ : Fin (2 ^ m / 2))
    (hmis : ε_target +
      (lweToCKKSError m b_pk ℓ_pk B_pk ksC2S Δ_c2s ε_c2s
          (B_f + (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)) +
        |Δ_c2s| * ((2 ^ m : ℕ) : ℝ) * (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)) /
        (Δ_c2s * ((2 ^ m : ℕ) : ℝ)) <
      ‖(fVal_actual ⟨if hi₀ then 2 ^ m / 2 + j₀.val else j₀.val, by
          cases hi₀
          · exact lt_of_lt_of_le j₀.isLt (Nat.div_le_self _ 2)
          · exact lt_of_lt_of_le (Nat.add_lt_add_left j₀.isLt _)
              (by simpa only [two_mul] using Nat.mul_div_le (2 ^ m) 2)⟩ : ℂ) -
        (fVal ⟨if hi₀ then 2 ^ m / 2 + j₀.val else j₀.val, by
          cases hi₀
          · exact lt_of_lt_of_le j₀.isLt (Nat.div_le_self _ 2)
          · exact lt_of_lt_of_le (Nat.add_lt_add_left j₀.isLt _)
              (by simpa only [two_mul] using Nat.mul_div_le (2 ^ m) 2)⟩ : ℂ)‖)
    (herrLo_supp : ∀ e ∈ errLoLaw.support, ∀ i, |e.coeffs i| ≤ (B_err : ℤ))
    (herrHi_supp : ∀ e ∈ errHiLaw.support, ∀ i, |e.coeffs i| ≤ (B_err : ℤ))
    (hrotS2C_supp : ∀ j, ∀ e ∈ (rotS2CErrLaw j).support, ∀ i,
      |e.coeffs i| ≤ (ksS2C.noiseBound : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support, ∀ k j i,
      |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
    (hksk_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (hkb5_supp : ∀ e ∈ kb5ErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_pk : ℤ))
    (hkbNeg_supp : ∀ e ∈ kbNegErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_pk : ℤ))
    (hrotC2S_supp : ∀ j, ∀ e ∈ (rotC2SErrLaw j).support, ∀ i,
      |e.coeffs i| ≤ (ksC2S.noiseBound : ℤ))
    (hck_supp : ∀ e ∈ ckErrLaw.support, ∀ i, |e.coeffs i| ≤ (ksC2S.noiseBound : ℤ)) :
    letI : NeZero q := ⟨hq_odd.pos.ne'⟩
    (ckksEvalLUTDecodeErrorGame ksS2C.b ksS2C.ℓ ksC2S.b ksC2S.ℓ b_g b_ks b_pk ℓ_pk sRLWELaw sInLaw
      rotS2CErrLaw bkErrLaw kskErrLaw kb5ErrLaw kbNegErrLaw rotC2SErrLaw ckErrLaw errLoLaw errHiLaw
      msgLo msgHi diagLoS2C diagHiS2C f diagLoC2S diagHiC2S Δ_c2s fVal ε_target).succProbability =
      1 := by
  let : NeZero q := ⟨hq_odd.pos.ne'⟩
  have z0 {α : Type} (μ : PMF α) {p : α → Prop} (h : ∀ x ∈ μ.support, p x) :
      μ.toOuterMeasure {x | ¬ p x} ≤ 0 :=
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun x hx => not_not.mpr (h x hx)).le
  have hgt {a b c : ℂ} {e1 e2 : ℝ} (h1 : ‖c - a‖ ≤ e1) (h2 : e2 + e1 < ‖a - b‖) :
      e2 < ‖c - b‖ := by
    have ht := norm_add_le (a - c) (c - b)
    rw [sub_add_sub_cancel] at ht
    rw [norm_sub_rev] at h1
    linarith
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  rw [ckksEvalLUTDecodeErrorGame]
  simp only [pmf_norm]
  refine (Probability.PMF.toOuterMeasure_bind_le _ _ _ fun s =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun s_in =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun aLo =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun aHi =>
    (Probability.PMF.toOuterMeasure_bind_le_add errLoLaw _
      {e | ¬ ∀ i, |e.coeffs i| ≤ (B_err : ℤ)} {false} 0 fun errLo hlo_s _ =>
      (Probability.PMF.toOuterMeasure_bind_le_add errHiLaw _
        {e | ¬ ∀ i, |e.coeffs i| ≤ (B_err : ℤ)} {false} 0 fun errHi hhi_s _ =>
        (toOuterMeasure_schemeSwitchKeysLaw_bind_le (ℓ_pk := ℓ_pk) ksS2C ksC2S b_g b_ks b_pk
          B_rgsw B_lweks B_pk hq_s2c hq_c2s s s_in rotS2CErrLaw bkErrLaw kskErrLaw kb5ErrLaw
          kbNegErrLaw rotC2SErrLaw ckErrLaw (fun _ => 0) 0 0 0 0 (fun _ => 0) 0
          (fun j => z0 _ (hrotS2C_supp j)) (z0 _ hbk_supp) (z0 _ hksk_supp)
          (z0 _ hkb5_supp) (z0 _ hkbNeg_supp) (fun j => z0 _ (hrotC2S_supp j)) (z0 _ hck_supp)
          {false} _ fun keys hkeys => by
            let out := ckksEvalLUT ksS2C.b b_g b_ks b_pk ksC2S.b keys.rotS2C diagLoS2C diagHiS2C
              keys.bk keys.ksk f keys.kb keys.rotC2S keys.ck diagLoC2S diagHiC2S
              ⟨aLo, aLo * s + castPoly (msgLo + errLo)⟩ ⟨aHi, aHi * s + castPoly (msgHi + errHi)⟩
            have hdec := ckksEvalLUT_decrypt_error_le hm hq_odd ksS2C ksC2S b_g b_ks b_pk
              B_rgsw B_lweks B_pk hq_g hq_ks hq_pk s s_in keys hkeys diagLoS2C diagHiS2C
              Δ_s2c zLo zHi happroxLoS2C happroxHiS2C aLo aHi msgLo errLo msgHi errHi
              hmsgLo hmsgHi hencLo hencHi (herrLo_supp errLo hlo_s) (herrHi_supp errHi hhi_s)
              f hf mSlot fVal_actual B_f tol hfVal hBf htol hflat diagLoC2S diagHiC2S hΔ_c2s
              happroxLoC2S happroxHiC2S hnowrap
            have hyes : ∃ j : Fin (2 ^ m / 2),
                ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_c2s * ((2 ^ m : ℕ) : ℝ)) s
                  out.1 j -
                  (fVal ⟨j.val, lt_of_lt_of_le j.isLt (Nat.div_le_self _ 2)⟩ : ℂ)‖ ∨
                ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_c2s * ((2 ^ m : ℕ) : ℝ)) s
                  out.2 j -
                  (fVal ⟨2 ^ m / 2 + j.val,
                    lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
                      (by simpa only [two_mul] using Nat.mul_div_le (2 ^ m) 2)⟩ : ℂ)‖ := by
              refine ⟨j₀, ?_⟩
              cases hi₀ with
              | false => exact Or.inl (hgt (hdec j₀).1 (by simpa using hmis))
              | true => exact Or.inr (hgt (hdec j₀).2 (by simpa using hmis))
            refine (le_of_eq ?_)
            rw [decide_eq_true hyes]
            simp).trans_eq (by simp)).trans
        ((add_le_add (z0 _ herrHi_supp) le_rfl).trans_eq (add_zero 0))).trans
      ((add_le_add (z0 _ herrLo_supp) le_rfl).trans_eq (add_zero 0)))

/-! ### Concrete `m = 2` (`d = 4`, 2 Complex Slots) Witnesses -/

private def witCoinVal (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witCoinPolyLaw : PMF (Negacyclic ℤ (2 ^ 2)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => witCoinVal (ω i)

private theorem abs_coeffs_witCoinPolyLaw {p : Negacyclic ℤ (2 ^ 2)}
    (hp : p ∈ witCoinPolyLaw.support) (i : Fin (2 ^ 2)) : |p.coeffs i| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  simp only [witCoinVal]
  cases ω i <;> decide

private def witQ : ℕ := 2 ^ 48 + 1
private def witKS : KeySwitchSpec := ⟨1, 49, 100⟩
private def witScale : ℕ := witQ / 8000
private def witZLo : Fin (2 ^ 2 / 2) → ℝ := ![(witScale : ℝ), (2 * witScale : ℕ)]
private def witZHi : Fin (2 ^ 2 / 2) → ℝ := ![(-(3 * witScale : ℕ) : ℝ), (-(2 * witScale : ℕ) : ℝ)]
private def witLUT (x : ZMod (2 * 2 ^ 2)) : ZMod witQ :=
  if x.val < 4 then (100000000 : ZMod witQ) else -100000000
private def witMSlot : Fin (2 ^ 2) → ZMod (2 * 2 ^ 2) := ![1, 2, 5, 6]
private def witFVal : Fin (2 ^ 2) → ℤ := ![100000000, 100000000, -100000000, -100000000]
private def witFValBad : Fin (2 ^ 2) → ℤ := ![-100000000, 100000000, -100000000, -100000000]

private theorem witQ_odd : Odd witQ := ⟨2 ^ 47, by norm_num [witQ]⟩

private theorem witLUT_negacyclic : IsNegacyclicLUT (2 ^ 2) witQ witLUT := fun x => by
  have hx : (x + (2 ^ 2 : ℕ)).val < 4 ↔ ¬ x.val < 4 := by
    fin_cases x <;> decide
  simp only [witLUT, hx]
  split_ifs <;> simp

private theorem witEnc_bd (M : Fin (2 ^ 2 / 2) → ℂ) (j : Fin (2 ^ 2 / 2)) :
    ‖embedInt (pow_ne_zero 2 two_ne_zero) (encode (by decide : 1 ≤ 2) 1000 M) j -
      (1000 : ℂ) * M j‖ ≤ 2 := by
  simpa only [show ((2 ^ 2 : ℕ) : ℝ) / 2 = 2 by norm_num, Complex.ofReal_ofNat] using
    norm_embedInt_encode_sub_le (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1000) M j

private theorem witMsg_bd (z : Fin (2 ^ 2 / 2) → ℝ) {B : ℝ} (hz : ∀ j, |z j| ≤ B)
    (j : Fin (2 ^ 2 / 2)) :
    ‖embedInt (pow_ne_zero 2 two_ne_zero) (encode (by decide : 1 ≤ 2) 1 fun k => (z k : ℂ)) j -
        (z j : ℂ)‖ ≤ 2 ∧
      ‖embedInt (pow_ne_zero 2 two_ne_zero) (encode (by decide : 1 ≤ 2) 1 fun k => (z k : ℂ)) j‖ ≤
        B + 2 := by
  have he : ‖embedInt (pow_ne_zero 2 two_ne_zero)
      (encode (by decide : 1 ≤ 2) 1 fun k => (z k : ℂ)) j - (z j : ℂ)‖ ≤ 2 := by
    simpa only [show ((2 ^ 2 : ℕ) : ℝ) / 2 = 2 by norm_num, Complex.ofReal_one, one_mul] using
      norm_embedInt_encode_sub_le (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1)
        (fun k => (z k : ℂ)) j
  refine ⟨he, ?_⟩
  have htri := norm_le_norm_sub_add
    (embedInt (pow_ne_zero 2 two_ne_zero) (encode (by decide : 1 ≤ 2) 1 fun k => (z k : ℂ)) j)
    (z j : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at htri
  linarith [hz j]

private theorem witTol (r : Fin (2 ^ 2)) : ∃ k : ℤ,
    |(2 * (2 ^ 2 : ℕ) : ℝ) / witQ *
        (1000 * (joinHalves (by decide : 1 ≤ 2) witZLo witZHi).coeffs r) -
      (((witMSlot r).val : ℝ) + (k : ℝ) * (2 * (2 ^ 2 : ℕ) : ℝ))| ≤ (1 / 4 : ℝ) := by
  fin_cases r
  · refine ⟨0, ?_⟩
    dsimp only
    rw [show (witMSlot ⟨0, by decide⟩).val = 1 by decide]
    simp only [joinHalves, Negacyclic.coeffs_ofCoeffs, witZLo,
      show (2 ^ 2 / 2 : ℕ) = 2 by norm_num]
    rw [dite_eq_left (by decide : 0 < 2)]
    rw [show (![(witScale : ℝ), (2 * witScale : ℕ)] : Fin 2 → ℝ) ⟨0, by decide⟩ =
      (witScale : ℝ) from rfl]
    norm_num [witScale, witQ]
  · refine ⟨0, ?_⟩
    dsimp only
    rw [show (witMSlot ⟨1, by decide⟩).val = 2 by decide]
    simp only [joinHalves, Negacyclic.coeffs_ofCoeffs, witZLo,
      show (2 ^ 2 / 2 : ℕ) = 2 by norm_num]
    rw [dite_eq_left (by decide : 1 < 2)]
    rw [show (![(witScale : ℝ), (2 * witScale : ℕ)] : Fin 2 → ℝ) ⟨1, by decide⟩ =
      ((2 * witScale : ℕ) : ℝ) from rfl]
    norm_num [witScale, witQ]
  · refine ⟨-1, ?_⟩
    dsimp only
    rw [show (witMSlot ⟨2, by decide⟩).val = 5 by decide]
    simp only [joinHalves, Negacyclic.coeffs_ofCoeffs, witZHi,
      show (2 ^ 2 / 2 : ℕ) = 2 by norm_num, show ¬ ((2 : ℕ) < 2) by decide,
      ↓reduceDIte, Nat.sub_self]
    change |(2 * (2 ^ 2 : ℕ) : ℝ) / witQ * (1000 * (-(3 * witScale : ℕ) : ℝ)) -
      ((5 : ℝ) + (-1 : ℤ) * _)| ≤ 1 / 4
    norm_num [witScale, witQ]
  · refine ⟨-1, ?_⟩
    dsimp only
    rw [show (witMSlot ⟨3, by decide⟩).val = 6 by decide]
    simp only [joinHalves, Negacyclic.coeffs_ofCoeffs, witZHi,
      show (2 ^ 2 / 2 : ℕ) = 2 by norm_num, show ¬ ((3 : ℕ) < 2) by decide,
      ↓reduceDIte, show (3 - 2 : ℕ) = 1 by decide]
    change |(2 * (2 ^ 2 : ℕ) : ℝ) / witQ * (1000 * (-(2 * witScale : ℕ) : ℝ)) -
      ((6 : ℝ) + (-1 : ℤ) * _)| ≤ 1 / 4
    norm_num [witScale, witQ]

private theorem witFlat (r : Fin (2 ^ 2)) (δ : ℤ)
    (hδ : |(δ : ℝ)| ≤ (1 / 4 : ℝ) + (2 * (2 ^ 2 : ℕ) : ℝ) / witQ *
      (ckksToLWEError 2 witKS 1000 2 2 (2 * witScale + 2 : ℕ) (3 * witScale + 2 : ℕ)
          (((2 ^ 2 : ℕ) : ℝ) * ((100 : ℕ) : ℝ)) (((2 ^ 2 : ℕ) : ℝ) * ((100 : ℕ) : ℝ)) +
        ((2 ^ 2 * 49 * (2 ^ 1 - 1 : ℕ) * 100 : ℕ) : ℝ)) + (1 + ((1 : ℕ) : ℝ)) / 2) :
    witLUT (witMSlot r + (δ : ZMod (2 * 2 ^ 2))) = witLUT (witMSlot r) := by
  have hle : |(δ : ℝ)| ≤ (3 / 2 : ℝ) := hδ.trans (by
    norm_num [ckksToLWEError, ckksKsNoise, witKS, witScale, witQ])
  have ⟨hlo, hhi⟩ := abs_le.mp hle
  have hδ_int : -1 ≤ δ ∧ δ ≤ 1 := by
    constructor
    · by_contra h
      have h2 : (δ : ℝ) ≤ -2 := by
        simpa only [Int.cast_neg, Int.cast_ofNat] using (Int.cast_le (R := ℝ)).mpr
          (show δ ≤ -2 by omega)
      linarith
    · by_contra h
      have h2 : (2 : ℝ) ≤ (δ : ℝ) := by
        simpa only [Int.cast_ofNat] using (Int.cast_le (R := ℝ)).mpr (show 2 ≤ δ by omega)
      linarith
  have hfin : ∀ k : Fin 3,
      ((1 : ZMod 8) + (((k.val : ℤ) - 1 : ℤ) : ZMod 8)).val < 4 ∧
      ((2 : ZMod 8) + (((k.val : ℤ) - 1 : ℤ) : ZMod 8)).val < 4 ∧
      ¬ ((5 : ZMod 8) + (((k.val : ℤ) - 1 : ℤ) : ZMod 8)).val < 4 ∧
      ¬ ((6 : ZMod 8) + (((k.val : ℤ) - 1 : ℤ) : ZMod 8)).val < 4 := by decide
  have hk := hfin ⟨(δ + 1).toNat, by omega⟩
  dsimp only at hk
  rw [show ((δ + 1).toNat : ℤ) - 1 = δ by omega] at hk
  fin_cases r
  · simp [witMSlot, witLUT, show (1 : ZMod (2 * 2 ^ 2)).val = 1 by decide, hk.1]
  · simp [witMSlot, witLUT, show (2 : ZMod (2 * 2 ^ 2)).val = 2 by decide, hk.2.1]
  · simp [witMSlot, witLUT, show (5 : ZMod (2 * 2 ^ 2)).val = 5 by decide, hk.2.2.1]
  · simp [witMSlot, witLUT, show (6 : ZMod (2 * 2 ^ 2)).val = 6 by decide, hk.2.2.2]

private theorem witParams_ok :
    witQ ≤ 2 ^ (49 * 1) ∧
    (1000 : ℝ) * ((2 ^ 2 : ℕ) : ℝ) * 100000000 +
      (lweToCKKSError 2 1 49 100 witKS 1000 2 (100000000 + (brNoiseBound 1 (2 ^ 2) 1 49 100 : ℝ)) +
        |(1000 : ℝ)| * ((2 ^ 2 : ℕ) : ℝ) * (brNoiseBound 1 (2 ^ 2) 1 49 100 : ℝ)) <
      (witQ : ℝ) / 2 ∧
    (lweToCKKSError 2 1 49 100 witKS 1000 2 (100000000 + (brNoiseBound 1 (2 ^ 2) 1 49 100 : ℝ)) +
        |(1000 : ℝ)| * ((2 ^ 2 : ℕ) : ℝ) * (brNoiseBound 1 (2 ^ 2) 1 49 100 : ℝ)) /
      ((1000 : ℝ) * ((2 ^ 2 : ℕ) : ℝ)) < (10000000 : ℝ) := by
  refine ⟨by norm_num [witQ], ?_, ?_⟩ <;>
    norm_num [lweToCKKSError, ckksKsNoise, InspiRING.packNoiseBound, brNoiseBound, witKS, witQ]

private theorem witFVal_vals (r : Fin (2 ^ 2)) :
    witLUT (witMSlot r) = (witFVal r : ZMod witQ) ∧
    |(witFVal r : ℝ)| ≤ (100000000 : ℝ) ∧
    (10000000 : ℝ) < ‖(witFVal r : ℂ)‖ ∧
    (10000000 : ℝ) < ‖(witFValBad r : ℂ)‖ := by
  have hvals : (1 : ZMod 8).val = 1 ∧ (2 : ZMod 8).val = 2 ∧
      (5 : ZMod 8).val = 5 ∧ (6 : ZMod 8).val = 6 := by decide
  fin_cases r <;>
    simp [witLUT, witMSlot, witFVal, witFValBad, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2] <;>
    norm_num

private theorem witMsgLo_bd (j : Fin (2 ^ 2 / 2)) :
    ‖embedInt (pow_ne_zero 2 two_ne_zero)
        (encode (by decide : 1 ≤ 2) 1 fun k => (witZLo k : ℂ)) j - (witZLo j : ℂ)‖ ≤ 2 ∧
      ‖embedInt (pow_ne_zero 2 two_ne_zero)
        (encode (by decide : 1 ≤ 2) 1 fun k => (witZLo k : ℂ)) j‖ ≤
        ((2 * witScale + 2 : ℕ) : ℝ) :=
  by
    have h := witMsg_bd witZLo (B := ((2 * witScale : ℕ) : ℝ)) (fun k => by
      fin_cases k
      · simp [witZLo]
        norm_num [witScale, witQ]
      · simp [witZLo]) j
    exact ⟨h.1, h.2.trans_eq (by
      push_cast
      rfl)⟩

private theorem witMsgHi_bd (j : Fin (2 ^ 2 / 2)) :
    ‖embedInt (pow_ne_zero 2 two_ne_zero)
        (encode (by decide : 1 ≤ 2) 1 fun k => (witZHi k : ℂ)) j - (witZHi j : ℂ)‖ ≤ 2 ∧
      ‖embedInt (pow_ne_zero 2 two_ne_zero)
        (encode (by decide : 1 ≤ 2) 1 fun k => (witZHi k : ℂ)) j‖ ≤
        ((3 * witScale + 2 : ℕ) : ℝ) :=
  by
    have h := witMsg_bd witZHi (B := ((3 * witScale : ℕ) : ℝ)) (fun k => by
      fin_cases k
      · simp [witZHi]
      · simp [witZHi]
        norm_num [witScale, witQ]) j
    exact ⟨h.1, h.2.trans_eq (by
      push_cast
      rfl)⟩

-- Witness 1: non-degenerate `< 1` sub-Gaussian instantiation at `m = 2` (`d = 4`, 2 complex
-- slots per half), nonzero non-constant `±1` coin RLWE secret, nonzero binary LWE secret
-- `![true]`, fair `±1` coin input and key errors (`σ = 1`, `B = 100`), distinct `witZLo`/`witZHi`
-- slot vectors, and `ε_target = 10^7 < 10^8 = ‖witFVal r‖` for all `r` (ruling out zero output).
private example :
    letI : NeZero witQ := ⟨witQ_odd.pos.ne'⟩
    let hm : (1 : ℕ) ≤ 2 := by decide
    let dLoS := fun k => encode hm 1000 fun j => slotToCoeffMat 2 false j (j + k)
    let dHiS := fun k => encode hm 1000 fun j => slotToCoeffMat 2 true j (j + k)
    let dLoC := fun k => encode hm 1000 fun j => (slotToCoeffMat 2 false).conjTranspose j (j + k)
    let dHiC := fun k => encode hm 1000 fun j => (slotToCoeffMat 2 true).conjTranspose j (j + k)
    let msgLo := encode hm 1 fun j => (witZLo j : ℂ)
    let msgHi := encode hm 1 fun j => (witZHi j : ℂ)
    let sRLWELaw := witCoinPolyLaw.map (castPoly (q := witQ))
    let u := PMF.uniformOfFintype Bool
    (∀ r, (10000000 : ℝ) < ‖(witFVal r : ℂ)‖) ∧
    (ckksEvalLUTDecodeErrorGame 1 49 1 49 1 1 1 49 sRLWELaw (PMF.pure ![true])
      (fun _ => witCoinPolyLaw) (bkErrLawOfCoeff (ℓ := 49) witCoinVal fun _ _ => u)
      ((Probability.PMF.pi fun _ : Fin (2 ^ 2) × Fin 49 => u).map
        fun ω j r => witCoinVal (ω (j, r)))
      witCoinPolyLaw witCoinPolyLaw (fun _ => witCoinPolyLaw) witCoinPolyLaw
      witCoinPolyLaw witCoinPolyLaw msgLo msgHi dLoS dHiS witLUT dLoC dHiC
      1000 witFVal 10000000).succProbability < 1 := by
  intro hm dLoS dHiS dLoC dHiC msgLo msgHi sRLWELaw u
  obtain ⟨hq_cov, hnw, hE_lt⟩ := witParams_ok
  have hsg := Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hbd := succProbability_ckksEvalLUTDecodeErrorGame_le_of_subgaussian
    (B_err := 100) (B_rgsw := 100) (B_lweks := 100) (B_pk := 100)
    (ℓ_g := 49) (ℓ_ks := 49) (ℓ_pk := 49) (n := 1) hm witQ_odd witKS witKS 1 1 1
    hq_cov hq_cov hq_cov hq_cov hq_cov sRLWELaw (PMF.pure ![true]) witCoinVal
    (fun _ _ => u) (fun _ _ => u) (fun _ => u) (fun _ => u) (fun _ => u)
    (fun _ _ => u) (fun _ => u) (fun _ => u) (fun _ => u) 1 1 1 1 1 1
    (fun _ _ => hsg) (fun _ _ => hsg) (fun _ => hsg) (fun _ => hsg) (fun _ => hsg)
    (fun _ _ => hsg) (fun _ => hsg) (fun _ => hsg) (fun _ => hsg)
    msgLo msgHi dLoS dHiS 1000 witZLo witZHi (ε_s2c := 2) (ε_in := 2)
    (B_lo := (2 * witScale + 2 : ℕ)) (B_hi := (3 * witScale + 2 : ℕ))
    (fun j _ => witEnc_bd _ j) (fun j _ => witEnc_bd _ j)
    (fun j => (witMsgLo_bd j).2) (fun j => (witMsgHi_bd j).2)
    (fun j => (witMsgLo_bd j).1) (fun j => (witMsgHi_bd j).1)
    witLUT witLUT_negacyclic witMSlot witFVal 100000000 (1 / 4)
    (fun r => (witFVal_vals r).1) (fun r => (witFVal_vals r).2.1) witTol witFlat
    dLoC dHiC (by norm_num) (fun j _ => witEnc_bd _ j) (fun j _ => witEnc_bd _ j) hnw hE_lt.le
  refine ⟨fun r => (witFVal_vals r).2.2.1, lt_of_le_of_lt hbd ?_⟩
  simp only [witKS, Nat.reducePow, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  rw [← NNReal.coe_lt_coe]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity),
    show -((101 : ℝ) ^ 2) / (2 * 1 ^ 2) = -((101 : ℝ) ^ 2 / 2) by norm_num, Real.exp_neg]
  have hpos := Real.exp_pos ((101 : ℝ) ^ 2 / 2)
  have hexp : (101 : ℝ) ^ 2 / 2 + 1 < Real.exp ((101 : ℝ) ^ 2 / 2) :=
    Real.add_one_lt_exp (x := (101 : ℝ) ^ 2 / 2) (by norm_num)
  have hmul : 3936 * (Real.exp ((101 : ℝ) ^ 2 / 2))⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hpos]
    linarith
  linarith

-- Witness 2: non-degenerate `= 1` target-mismatch instantiation at `m = 2` (`d = 4`, 2 complex
-- slots per half), same random `±1` coin laws, flipped slot `0` target `witFValBad`, and
-- `ε_target = 10^7 < 10^8 = ‖witFValBad r‖` for all `r` (ruling out zero output).
private example :
    letI : NeZero witQ := ⟨witQ_odd.pos.ne'⟩
    let hm : (1 : ℕ) ≤ 2 := by decide
    let dLoS := fun k => encode hm 1000 fun j => slotToCoeffMat 2 false j (j + k)
    let dHiS := fun k => encode hm 1000 fun j => slotToCoeffMat 2 true j (j + k)
    let dLoC := fun k => encode hm 1000 fun j => (slotToCoeffMat 2 false).conjTranspose j (j + k)
    let dHiC := fun k => encode hm 1000 fun j => (slotToCoeffMat 2 true).conjTranspose j (j + k)
    let msgLo := encode hm 1 fun j => (witZLo j : ℂ)
    let msgHi := encode hm 1 fun j => (witZHi j : ℂ)
    let sRLWELaw := witCoinPolyLaw.map (castPoly (q := witQ))
    let u := PMF.uniformOfFintype Bool
    (∀ r, (10000000 : ℝ) < ‖(witFValBad r : ℂ)‖) ∧
    (ckksEvalLUTDecodeErrorGame 1 49 1 49 1 1 1 49 sRLWELaw (PMF.pure ![true])
      (fun _ => witCoinPolyLaw) (bkErrLawOfCoeff (ℓ := 49) witCoinVal fun _ _ => u)
      ((Probability.PMF.pi fun _ : Fin (2 ^ 2) × Fin 49 => u).map
        fun ω j r => witCoinVal (ω (j, r)))
      witCoinPolyLaw witCoinPolyLaw (fun _ => witCoinPolyLaw) witCoinPolyLaw
      witCoinPolyLaw witCoinPolyLaw msgLo msgHi dLoS dHiS witLUT dLoC dHiC
      1000 witFValBad 10000000).succProbability = 1 := by
  intro hm dLoS dHiS dLoC dHiC msgLo msgHi sRLWELaw u
  obtain ⟨hq_cov, hnw, hE_lt⟩ := witParams_ok
  refine ⟨fun r => (witFVal_vals r).2.2.2,
    succProbability_ckksEvalLUTDecodeErrorGame_eq_one
      (B_err := 100) (B_rgsw := 100) (B_lweks := 100) (B_pk := 100)
      (ℓ_g := 49) (ℓ_ks := 49) (ℓ_pk := 49) (n := 1) hm witQ_odd witKS witKS 1 1 1
      hq_cov hq_cov hq_cov hq_cov hq_cov sRLWELaw (PMF.pure ![true]) _ _ _ _ _ _ _ _ _
      msgLo msgHi dLoS dHiS 1000 witZLo witZHi (ε_s2c := 2) (ε_in := 2)
      (B_lo := (2 * witScale + 2 : ℕ)) (B_hi := (3 * witScale + 2 : ℕ))
      (fun j _ => witEnc_bd _ j) (fun j _ => witEnc_bd _ j)
      (fun j => (witMsgLo_bd j).2) (fun j => (witMsgHi_bd j).2)
      (fun j => (witMsgLo_bd j).1) (fun j => (witMsgHi_bd j).1)
      witLUT witLUT_negacyclic witMSlot witFVal witFValBad 100000000 (1 / 4)
      (fun r => (witFVal_vals r).1) (fun r => (witFVal_vals r).2.1) witTol witFlat
      dLoC dHiC (by norm_num) (fun j _ => witEnc_bd _ j) (fun j _ => witEnc_bd _ j) hnw
      false ⟨0, by decide⟩ ?_
      (fun _ hp i => (abs_coeffs_witCoinPolyLaw hp i).trans (by norm_num))
      (fun _ hp i => (abs_coeffs_witCoinPolyLaw hp i).trans (by norm_num))
      (fun _ _ hp i => (abs_coeffs_witCoinPolyLaw hp i).trans (by norm_num [witKS]))
      (fun _ hp k j i => by
        obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
        simp only [witCoinVal, rgswErrPoly₀, rgswErrPoly₁, Negacyclic.coeffs_ofCoeffs]
        constructor <;> cases ω k _ <;> norm_num)
      (fun _ hp j r => by
        obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
        simp only [witCoinVal]
        cases ω (j, r) <;> norm_num)
      (fun _ hp i => (abs_coeffs_witCoinPolyLaw hp i).trans (by norm_num))
      (fun _ hp i => (abs_coeffs_witCoinPolyLaw hp i).trans (by norm_num))
      (fun _ _ hp i => (abs_coeffs_witCoinPolyLaw hp i).trans (by norm_num [witKS]))
      (fun _ hp i => (abs_coeffs_witCoinPolyLaw hp i).trans (by norm_num [witKS]))⟩
  have hnorm : ‖(witFVal ⟨0, by decide⟩ : ℂ) - (witFValBad ⟨0, by decide⟩ : ℂ)‖ = 200000000 := by
    change ‖((100000000 : ℤ) : ℂ) - ((-100000000 : ℤ) : ℂ)‖ = 200000000
    rw [show ((100000000 : ℤ) : ℂ) - ((-100000000 : ℤ) : ℂ) = (200000000 : ℂ) by norm_num,
      Complex.norm_ofNat]
  simp only [Bool.false_eq_true, ↓reduceIte, hnorm]
  linarith

end Cslib.Crypto.RLWE.SchemeSwitch
