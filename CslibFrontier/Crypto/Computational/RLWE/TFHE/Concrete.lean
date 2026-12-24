/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.LWE.Module.Concrete
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Encoding

import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Computational.LWE.Module.ControlUpTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Finite-Control Security, Circular Security, and Breaks for TFHE

Establishes concrete finite-control `(t, ε)` reductions, asymptotic joint evaluation-key security
under explicit novel circular-security assumptions, and exact `= 1` / `= 1 / 2` boundary breaks
for TFHE over scalar `LWECiphertext`, rank-1 `Negacyclic` accumulator ciphertexts, and `(bk, ksk)`
evaluation keys (`CslibFrontier.Crypto.Computational.RLWE.TFHE`):

1. **Single-parameter bounds & joint evaluation-key ensembles**: establishes
   `lweCt_real_uniform_advantage_eq` and `lweCt_oneTime_advantage_le` for single-ciphertext,
   fixed-two-message symmetric indistinguishability, together with the real/hybrid/uniform
   ensembles for `(bk, ksk)` paired with scalar LWE or `testPoly` RLWE ciphertexts.
2. **Novel 2-cycle TFHE circular-security assumptions**: defines `LweCircularSecure` and
   `RlweCircularSecure` packaging joint `(bk, ksk)` key decoupling in the presence of a real
   binary-secret scalar LWE sample (respectively, a rank-1 RLWE sample), without implying
   `DecisionModuleLWEWith`.
3. **Finite-control transfers & asymptotic recoveries**: proves self-contained
   `WithinModuleLWEControl` and `ControlProfile` transfers using
   `ControlTime.exists_withinControlProfile_prepare` and
   `ControlTime.exists_withinControlProfile_samplePrepare` (no constructed-reduction premises),
   ciphertext-only asymptotic recoveries via `DecisionModuleLWEWith` (including binary-secret LWE),
   4-hop `(bk, ksk, ct)` finite-control transfers
   (`tfheLweWithKey_controlWithin_of_circularControlWithin`,
   `tfheRlweWithKey_controlWithin_of_circularControlWithin`), and asymptotic recoveries both from
   concrete finite-control bounds and from `LweCircularSecure` / `RlweCircularSecure` paired with
   `DecisionModuleLWEWith`.
4. **Concrete PPT security breaks**: constructs `q`-independent polynomial-time distinguishers
   achieving exact `advantage = 1` at zero dimension (`n = 0`, `2 ≤ q`, zero noise) and exact
   `advantage = 1 / 2` at `n = 1, q = 2` with uniform binary secret and zero noise.

## Scope

This module formalizes original concrete finite-control bounds, 4-hop `(bk, ksk, ct)` simulation
reductions, single-ciphertext fixed-two-message symmetric (eavesdropping) indistinguishability, and
boundary counterexamples over `CslibFrontier.Crypto.Computational.RLWE.TFHE`. Joint security with
evaluation keys `(bk, ksk)` rests on the explicit **novel** circular-security assumptions
`LweCircularSecure` (paired with binary-secret rank-`n`, degree-`1` `DecisionModuleLWEWith`) and
`RlweCircularSecure` (paired with rank-`1`, degree-`d` `DecisionModuleLWEWith`). The RLWE test-
polynomial laws (`rlweTestPolyLaw`, `tfheRlweWithKeyLaw`) encrypt `testPoly f` with a fresh
uniform mask under `S`, distinct from `TFHE.blindRotate` / `TFHE.pbs`'s deterministic zero-mask
accumulator. Bootstrapping noise-margin regimes and `< 1` / `= 1` decoding-error games live in
`TFHE.Noise`, and scalar LWE / `TFHEEvalKey` encodings live in `TFHE.Encoding`. No primary-source
theorem/page locators are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.lweCtEnsemble`, `Cslib.Crypto.RLWE.TFHE.rlweTestPolyLaw`,
  `Cslib.Crypto.RLWE.TFHE.rlweTestPolyEnsemble`: scalar LWE and `testPoly` RLWE ciphertext
  ensembles.
* `Cslib.Crypto.RLWE.TFHE.tfheLweWithKeyLaw`, `Cslib.Crypto.RLWE.TFHE.tfheLweKeyRealBaseEnsemble`,
  `Cslib.Crypto.RLWE.TFHE.tfheLweKeyHybridBaseEnsemble`,
  `Cslib.Crypto.RLWE.TFHE.tfheLweWithKeyEnsemble`,
  `Cslib.Crypto.RLWE.TFHE.tfheLweUniformViewEnsemble`: joint scalar-LWE and `(bk, ksk)` view laws.
* `Cslib.Crypto.RLWE.TFHE.tfheRlweWithKeyLaw`,
  `Cslib.Crypto.RLWE.TFHE.tfheRlweKeyRealBaseEnsemble`,
  `Cslib.Crypto.RLWE.TFHE.tfheRlweKeyHybridBaseEnsemble`,
  `Cslib.Crypto.RLWE.TFHE.tfheRlweWithKeyEnsemble`,
  `Cslib.Crypto.RLWE.TFHE.tfheRlweUniformViewEnsemble`: joint `testPoly`-RLWE and `(bk, ksk)`
  view laws.
* `Cslib.Crypto.RLWE.TFHE.LweCircularSecure`, `Cslib.Crypto.RLWE.TFHE.RlweCircularSecure`: explicit
  novel 2-cycle TFHE circular-security assumptions.
* `Cslib.Crypto.RLWE.TFHE.shiftWordDistinguisher`,
  `Cslib.Crypto.RLWE.TFHE.secondShiftWordDistinguisher`,
  `Cslib.Crypto.RLWE.TFHE.evalShiftDistinguisher`: word-level plaintext-shift and key-simulation
  reductions.
* `Cslib.Crypto.RLWE.TFHE.zeroDimWordDistinguisher`,
  `Cslib.Crypto.RLWE.TFHE.zeroMaskZeroNoiseWordDistinguisher`: `q`-independent PPT break
  distinguishers.

## Main results

* `Cslib.Crypto.RLWE.TFHE.lweCt_real_uniform_advantage_eq`,
  `Cslib.Crypto.RLWE.TFHE.lweCt_oneTime_advantage_le`: single-ciphertext scalar LWE advantage
  equality and fixed-two-message bound.
* `Cslib.Crypto.RLWE.TFHE.lweCt_controlWithin_of_moduleLWE`,
  `Cslib.Crypto.RLWE.TFHE.lweCt_indistinguishable_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.TFHE.rlweTestPoly_controlWithin_of_moduleLWE`: ciphertext-only finite-control
  transfers and scalar LWE `DecisionModuleLWEWith` recovery (RLWE asymptotic recovery delegates
  directly to `RLWE.shiftCtLaw_indistinguishable_of_moduleLWEWith`).
* `Cslib.Crypto.RLWE.TFHE.tfheLweWithKey_controlWithin_of_circularControlWithin`,
  `Cslib.Crypto.RLWE.TFHE.tfheRlweWithKey_controlWithin_of_circularControlWithin`,
  `Cslib.Crypto.RLWE.TFHE.tfheLweWithKey_indistinguishable_of_circularControlWithin`,
  `Cslib.Crypto.RLWE.TFHE.tfheRlweWithKey_indistinguishable_of_circularControlWithin`: 4-hop
  concrete finite-control circular-security transfers and recoveries with `(bk, ksk)`.
* `Cslib.Crypto.RLWE.TFHE.tfheLweWithKey_indistinguishable_of_lweCircularSecure`,
  `Cslib.Crypto.RLWE.TFHE.tfheRlweWithKey_indistinguishable_of_rlweCircularSecure`: asymptotic
  joint confidentiality steps under `LweCircularSecure` / `RlweCircularSecure` and
  `DecisionModuleLWEWith`.
* `Cslib.Crypto.RLWE.TFHE.advantage_zeroDimWordDistinguisher_eq_one`,
  `Cslib.Crypto.RLWE.TFHE.not_lweCt_indistinguishable_zeroDim`,
  `Cslib.Crypto.RLWE.TFHE.not_lweCt_controlWithin_zeroDim`,
  `Cslib.Crypto.RLWE.TFHE.advantage_zeroMaskZeroNoiseWordDistinguisher_eq_half`,
  `Cslib.Crypto.RLWE.TFHE.not_lweCt_indistinguishable_zeroNoiseBinary`,
  `Cslib.Crypto.RLWE.TFHE.not_lweCt_controlWithin_zeroNoiseBinary`: exact `1` and `1 / 2` PPT
  distinguishing breaks.

## References

Background context on TFHE, LWE, and RLWE (original concrete finite-control, circular-security,
and sharpness results):

* [I. Chillotti, N. Gama, M. Georgieva, M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016]
* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete `(t, ε)` Reductions, Circular Security, and Recovery -/

private def shiftLWECtEquiv (n q : ℕ) (m : ZMod q) : LWECiphertext n q ≃ LWECiphertext n q where
  toFun := shiftLWECt m
  invFun := shiftLWECt (-m)
  left_inv ct := by cases ct; simp [shiftLWECt]
  right_inv ct := by cases ct; simp [shiftLWECt]

private theorem moduleLWE_realGame_eq_bind {m d n q : ℕ} [NeZero q]
    (sLaw : PMF (Fin d → Fin n → ZMod q)) (eLaw : PMF (Fin m → Fin n → ZMod q))
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → ProbComp Bool) :
    ModuleLWE.realGame sLaw eLaw D =
      (ModuleLWE.sampleLaw sLaw eLaw).bind fun p => ProbComp.eval (D p.1 p.2) := by
  unfold ModuleLWE.realGame ModuleLWE.realExperiment ModuleLWE.sampleLaw
  simp only [pmf_norm, ProbComp.eval_uniform]
  refine congrArg sLaw.bind (funext fun s => PMF.bind_comm _ _ _)

/-- Single-parameter concrete advantage equality comparing real scalar LWE encryption `lweCtLaw`
of `m` against `uniformLWECtLaw n q` via one rank-`n`, degree-`1` `ModuleLWE` distinguisher call. -/
theorem lweCt_real_uniform_advantage_eq {n q : ℕ} [NeZero q] (sLaw : PMF (Fin n → ZMod q))
    (eLaw : PMF (ZMod q)) (m : ZMod q) (D : LWECiphertext n q → ProbComp Bool) :
    Game.advantage
        ((lweCtLaw sLaw eLaw m).bind fun ct => ProbComp.eval (D ct))
        ((uniformLWECtLaw n q).bind fun ct => ProbComp.eval (D ct)) =
      ModuleLWE.advantage (lweSecretLaw sLaw) (lweErrorLaw eLaw)
        fun A b => D (shiftLWECt m (lwePairToCtEquiv n q (A, b))) := by
  let eShift :
      (Matrix (Fin 1) (Fin n) (Fin 1 → ZMod q) × (Fin 1 → Fin 1 → ZMod q)) ≃
        (Matrix (Fin 1) (Fin n) (Fin 1 → ZMod q) × (Fin 1 → Fin 1 → ZMod q)) :=
    (lwePairToCtEquiv n q).trans ((shiftLWECtEquiv n q m).trans (lwePairToCtEquiv n q).symm)
  have hunif :
      uniformLWECtLaw n q =
        (PMF.uniformOfFintype
          (Matrix (Fin 1) (Fin n) (Fin 1 → ZMod q) × (Fin 1 → Fin 1 → ZMod q))).map
          fun p => shiftLWECt m (lwePairToCtEquiv n q p) := by
    unfold uniformLWECtLaw
    calc
      (PMF.uniformOfFintype _).map (lwePairToCtEquiv n q)
          = ((PMF.uniformOfFintype _).map eShift).map (lwePairToCtEquiv n q) := by
              rw [PMF.uniformOfFintype_map_equiv eShift]
      _ = (PMF.uniformOfFintype _).map fun p => shiftLWECt m (lwePairToCtEquiv n q p) := by
              rw [PMF.map_comp]; rfl
  rw [lweCtLaw_eq_moduleLWE_map, hunif, PMF.bind_map, PMF.bind_map,
    ModuleLWE.advantage, moduleLWE_realGame_eq_bind, ModuleLWE.randomGame_eq]
  rfl

/-- Concrete single-ciphertext, fixed-two-message symmetric advantage bound for scalar TFHE LWE
encryption of `m₀` vs `m₁`, reducing to two rank-`n`, degree-`1` `ModuleLWE` calls. -/
theorem lweCt_oneTime_advantage_le {n q : ℕ} [NeZero q] (sLaw : PMF (Fin n → ZMod q))
    (eLaw : PMF (ZMod q)) (m₀ m₁ : ZMod q) (D : LWECiphertext n q → ProbComp Bool) :
    Game.advantage
        ((lweCtLaw sLaw eLaw m₀).bind fun ct => ProbComp.eval (D ct))
        ((lweCtLaw sLaw eLaw m₁).bind fun ct => ProbComp.eval (D ct)) ≤
      ModuleLWE.advantage (lweSecretLaw sLaw) (lweErrorLaw eLaw)
          (fun A b => D (shiftLWECt m₀ (lwePairToCtEquiv n q (A, b)))) +
        ModuleLWE.advantage (lweSecretLaw sLaw) (lweErrorLaw eLaw)
          fun A b => D (shiftLWECt m₁ (lwePairToCtEquiv n q (A, b))) := by
  have h0 := (lweCt_real_uniform_advantage_eq sLaw eLaw m₀ D).le
  have h1 := (lweCt_real_uniform_advantage_eq sLaw eLaw m₁ D).le
  rw [Game.advantage_comm] at h1
  exact (Game.advantage_triangle _
    ((uniformLWECtLaw n q).bind fun ct => ProbComp.eval (D ct)) _).trans (add_le_add h0 h1)

/-- Distribution of fresh RLWE test-polynomial accumulators encrypting `testPoly f` with a uniform
mask under rank-`1`, degree-`d` secret and error laws (distinct from `TFHE.blindRotate` /
`TFHE.pbs`'s deterministic zero-mask accumulator). -/
@[expose] noncomputable def rlweTestPolyLaw {d q : ℕ} [NeZero q]
    (sLaw eLaw : PMF (Fin 1 → Fin d → ZMod q)) (f : ZMod (2 * d) → ZMod q) :
    PMF (Ciphertext d q) :=
  shiftCtLaw (polyLaw sLaw) (polyLaw eLaw) (testPoly f)

/-- Encoded ensemble of scalar TFHE LWE ciphertexts encrypting `m κ`. -/
@[expose] noncomputable def lweCtEnsemble (n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (sLaw : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))) (eLaw : (κ : ℕ) → PMF (ZMod (q κ)))
    (m : (κ : ℕ) → ZMod (q κ)) (κ : ℕ) : PMF (List Bool) :=
  (lweCtLaw (sLaw κ) (eLaw κ) (m κ)).map encodeLWECt

/-- Encoded ensemble of fresh RLWE test-polynomial accumulator ciphertexts encrypting
`testPoly (f κ)` with a uniform mask under `sLaw κ`. -/
@[expose] noncomputable def rlweTestPolyEnsemble (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (sLaw eLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (f : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)) (κ : ℕ) : PMF (List Bool) :=
  (rlweTestPolyLaw (sLaw κ) (eLaw κ) (f κ)).map encodeCiphertext

/-- Joint TFHE real view with scalar LWE ciphertext `(ek, ct)`: samples `(s_in, S)`, evaluation
key `(bk, ksk)` via `tfheEvalKeyLaw` under `(s_in, S)`, and scalar LWE ciphertext encrypting `m`
under `binarySecret q s_in`. -/
@[expose] noncomputable def tfheLweWithKeyLaw {d q ℓ ℓ_ks n : ℕ} [NeZero q] (b_g b_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (ctErrLaw : PMF (ZMod q))
    (m : ZMod q) : PMF (TFHEEvalKey d n q ℓ ℓ_ks × LWECiphertext n q) := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
  let a ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e ← ctErrLaw
  pure (ek, shiftLWECt m (lweEncrypt (binarySecret q s_in) a e))

/-- Key-decoupling base law pairing real `TFHEEvalKey` (from `tfheEvalKeyLaw`) with raw rank-`n`,
degree-`1` `ModuleLWE` sample `(A, A · binarySecret s_in + e_ct)`. -/
@[expose] noncomputable def tfheLweKeyRealBaseEnsemble (d q ℓ ℓ_ks n b_g b_ks : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool))
    (sRLWELaw : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ))))
    (kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ))
    (ctErrLaw : (κ : ℕ) → PMF (ZMod (q κ))) (κ : ℕ) : PMF (List Bool) :=
  (do
    let s_in ← sInLaw κ
    let S ← sRLWELaw κ
    let ek ← tfheEvalKeyLaw (b_g κ) (b_ks κ) S s_in (bkErrLaw κ) (kskErrLaw κ)
    let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin (n κ)) (Fin 1 → ZMod (q κ)))
    let e ← lweErrorLaw (ctErrLaw κ)
    let sample := (A, ModuleLWE.sample A (fun j _ => binarySecret (q κ) s_in j) e)
    pure (encodeEvalAndWord ek (ModuleLWE.encodeSample sample)))

/-- Hybrid key-decoupling base law pairing `uniformTFHEEvalKeyLaw` with raw rank-`n`, degree-`1`
`ModuleLWE` sample `(A, A · binarySecret s_in + e_ct)`. -/
@[expose] noncomputable def tfheLweKeyHybridBaseEnsemble (d q ℓ ℓ_ks n : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool))
    (ctErrLaw : (κ : ℕ) → PMF (ZMod (q κ))) (κ : ℕ) : PMF (List Bool) :=
  (uniformTFHEEvalKeyLaw (d κ) (n κ) (q κ) (ℓ κ) (ℓ_ks κ)).bind fun ek =>
    (ModuleLWE.realEnsemble (fun _ => 1) n (fun _ => 1) q
      (fun κ => lweSecretLaw ((sInLaw κ).map (binarySecret (q κ))))
      (fun κ => lweErrorLaw (ctErrLaw κ)) κ).map fun ctWord =>
      encodeEvalAndWord ek ctWord

/-- Encoded joint TFHE real view `(ek(s_in, S), lweEncrypt(s_in, m))`. -/
@[expose] noncomputable def tfheLweWithKeyEnsemble (d q ℓ ℓ_ks n b_g b_ks : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool))
    (sRLWELaw : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ))))
    (kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ))
    (ctErrLaw : (κ : ℕ) → PMF (ZMod (q κ)))
    (m : (κ : ℕ) → ZMod (q κ)) (κ : ℕ) : PMF (List Bool) :=
  (tfheLweWithKeyLaw (b_g κ) (b_ks κ) (sInLaw κ) (sRLWELaw κ) (bkErrLaw κ) (kskErrLaw κ)
    (ctErrLaw κ) (m κ)).map fun p => encodeEvalAndWord p.1 (encodeLWECt p.2)

/-- Encoded ideal uniform view `(ek_unif, ModuleLWE_unif)` for scalar TFHE with evaluation key. -/
@[expose] noncomputable def tfheLweUniformViewEnsemble (d q ℓ ℓ_ks n : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (κ : ℕ) : PMF (List Bool) :=
  (uniformTFHEEvalKeyLaw (d κ) (n κ) (q κ) (ℓ κ) (ℓ_ks κ)).bind fun ek =>
    (ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ).map fun ctWord =>
      encodeEvalAndWord ek ctWord

/-- Joint TFHE real view with a fresh RLWE test-polynomial accumulator `(ek, ct)`: samples
`(s_in, S)`, evaluation key `(bk, ksk)` via `tfheEvalKeyLaw` under `(s_in, S)`, and a fresh RLWE
ciphertext encrypting `testPoly f` with a uniform mask under `S` (distinct from `TFHE.blindRotate` /
`TFHE.pbs`'s zero-mask accumulator). -/
@[expose] noncomputable def tfheRlweWithKeyLaw {d q ℓ ℓ_ks n : ℕ} [NeZero q] (b_g b_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Fin 1 → Fin d → ZMod q))
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (rlweErrLaw : PMF (Fin 1 → Fin d → ZMod q))
    (f : ZMod (2 * d) → ZMod q) : PMF (TFHEEvalKey d n q ℓ ℓ_ks × Ciphertext d q) := do
  let s_in ← sInLaw
  let s_vec ← sRLWELaw
  let S := Negacyclic.ofCoeffs (s_vec 0)
  let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
  let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))
  let e ← rlweErrLaw
  pure (ek, shiftCt (testPoly f) (pairToCtEquiv d q (A, ModuleLWE.sample A s_vec e)))

/-- Key-decoupling base law pairing real `TFHEEvalKey` (from `tfheEvalKeyLaw`) with raw rank-`1`,
degree-`d` `ModuleLWE` sample `(A, A · S + e_rlwe)`. -/
@[expose] noncomputable def tfheRlweKeyRealBaseEnsemble (d q ℓ ℓ_ks n b_g b_ks : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool))
    (sRLWELaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ))))
    (kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ))
    (rlweErrLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) (κ : ℕ) : PMF (List Bool) :=
  (do
    let s_in ← sInLaw κ
    let s_vec ← sRLWELaw κ
    let S := Negacyclic.ofCoeffs (s_vec 0)
    let ek ← tfheEvalKeyLaw (b_g κ) (b_ks κ) S s_in (bkErrLaw κ) (kskErrLaw κ)
    let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)))
    let e ← rlweErrLaw κ
    pure (encodeEvalAndWord ek (ModuleLWE.encodeSample (A, ModuleLWE.sample A s_vec e))))

/-- Hybrid key-decoupling base law pairing `uniformTFHEEvalKeyLaw` with raw rank-`1`, degree-`d`
`ModuleLWE` sample `(A, A · S + e_rlwe)`. -/
@[expose] noncomputable def tfheRlweKeyHybridBaseEnsemble (d q ℓ ℓ_ks n : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (sRLWELaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (rlweErrLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) (κ : ℕ) : PMF (List Bool) :=
  (uniformTFHEEvalKeyLaw (d κ) (n κ) (q κ) (ℓ κ) (ℓ_ks κ)).bind fun ek =>
    (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q sRLWELaw rlweErrLaw κ).map
      fun ctWord => encodeEvalAndWord ek ctWord

/-- Encoded joint TFHE real view `(ek(s_in, S), rlweEncrypt(S, testPoly f))`. -/
@[expose] noncomputable def tfheRlweWithKeyEnsemble (d q ℓ ℓ_ks n b_g b_ks : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool))
    (sRLWELaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ))))
    (kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ))
    (rlweErrLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (f : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)) (κ : ℕ) : PMF (List Bool) :=
  (tfheRlweWithKeyLaw (b_g κ) (b_ks κ) (sInLaw κ) (sRLWELaw κ) (bkErrLaw κ) (kskErrLaw κ)
    (rlweErrLaw κ) (f κ)).map fun p => encodeEvalAndWord p.1 (encodeCiphertext p.2)

/-- Encoded ideal uniform view `(ek_unif, ModuleLWE_unif)` for RLWE accumulators with evaluation
key. -/
@[expose] noncomputable def tfheRlweUniformViewEnsemble (d q ℓ ℓ_ks n : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (κ : ℕ) : PMF (List Bool) :=
  (uniformTFHEEvalKeyLaw (d κ) (n κ) (q κ) (ℓ κ) (ℓ_ks κ)).bind fun ek =>
    (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ).map fun ctWord =>
      encodeEvalAndWord ek ctWord

/-- Explicit TFHE 2-cycle circular-security assumption paired with scalar binary-secret LWE:
states `ComputationallyIndistinguishable` between `tfheLweKeyRealBaseEnsemble` (a TFHE evaluation
key `(bk(s_in → S), ksk(S → binarySecret q s_in))` together with a real binary-secret rank-`n`,
degree-`1` `ModuleLWE` sample `(A, A · binarySecret q s_in + e_ct)`) and
`tfheLweKeyHybridBaseEnsemble` (an independent `uniformTFHEEvalKeyLaw` paired with the same real
binary-secret `ModuleLWE` sample), against uniform strict-PPT word distinguishers.

This assumption is novel to this library. Unlike `Encryption.CircularSecure` (single-key bitwise
self-encryption) and `BGV.CircularSecure` / `BFV.CircularSecure` (quadratic/automorphism single-key
RLWE self-loops), TFHE key generation creates a 2-cycle mutually encrypting binary `s_in` as RGSW
ciphertexts under RLWE `S` and `S.coeffs` as scalar LWE ciphertexts under `binarySecret q s_in`.
Because the scalar binary-secret `ModuleLWE` sample remains real in the hybrid ensemble, neither
`LweCircularSecure` nor binary-secret `DecisionModuleLWEWith` implies the other. The assumption
is parameterized over arbitrary secret laws (`sInLaw`, `sRLWELaw`) and arbitrary joint, possibly
correlated error laws (`bkErrLaw`, `kskErrLaw`, `ctErrLaw`); plausibility rests on standard
LWE/RLWE circular security for nondegenerate growing parameters and nonzero errors, and zero-noise
degenerate parameters violate it directly. -/
@[expose] def LweCircularSecure (d q ℓ ℓ_ks n b_g b_ks : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool))
    (sRLWELaw : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ))))
    (kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ))
    (ctErrLaw : (κ : ℕ) → PMF (ZMod (q κ))) : Prop :=
  ComputationallyIndistinguishable
    (tfheLweKeyRealBaseEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw ctErrLaw)
    (tfheLweKeyHybridBaseEnsemble d q ℓ ℓ_ks n sInLaw ctErrLaw)

/-- Explicit TFHE 2-cycle circular-security assumption paired with rank-`1` RLWE: states
`ComputationallyIndistinguishable` between `tfheRlweKeyRealBaseEnsemble` (a TFHE evaluation key
`(bk(s_in → S), ksk(S → binarySecret q s_in))` together with a real rank-`1`, degree-`d`
`ModuleLWE` sample `(A, A · S + e_rlwe)`) and `tfheRlweKeyHybridBaseEnsemble` (an independent
`uniformTFHEEvalKeyLaw` paired with the same real rank-`1` `ModuleLWE` sample), against uniform
strict-PPT word distinguishers.

This assumption is novel to this library. It captures the RLWE-paired 2-cycle circular-security
assumption analogous to `LweCircularSecure` (distinct from `Encryption.CircularSecure` and
`BGV.CircularSecure` / `InspiRING.AutomorphCircularSecure`). Because the rank-`1` `ModuleLWE` sample
remains real in the hybrid ensemble, neither `RlweCircularSecure` nor rank-`1`
`DecisionModuleLWEWith` implies the other. It is parameterized over arbitrary secret laws (`sInLaw`,
`sRLWELaw`) and arbitrary joint, possibly correlated error laws (`bkErrLaw`, `kskErrLaw`,
`rlweErrLaw`); plausibility rests on standard LWE/RLWE circular security for nondegenerate growing
parameters and nonzero errors, and zero-noise degenerate parameters violate it directly. -/
@[expose] def RlweCircularSecure (d q ℓ ℓ_ks n b_g b_ks : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool))
    (sRLWELaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ))))
    (kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ))
    (rlweErrLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) : Prop :=
  ComputationallyIndistinguishable
    (tfheRlweKeyRealBaseEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw
      rlweErrLaw)
    (tfheRlweKeyHybridBaseEnsemble d q ℓ ℓ_ks n sRLWELaw rlweErrLaw)

/-- Word-level `Distinguisher` reduction shifting a `ModuleLWE` sample word by `mCoeffs κ`
modulo `q κ` using `RLWE.shiftWord`. -/
def shiftWordDistinguisher (q : ℕ → ℕ) (mCoeffs : ℕ → List ℕ) (W : Distinguisher) :
    Distinguisher :=
  fun κ word => W κ (shiftWord (q κ) (mCoeffs κ) word)

/-- Deterministic word-level shift acting on the second component of an `encProd encBits encBits`
encoded pair `(ekWord, ctWord)`. -/
def shiftSecondWord (q : ℕ) (mCoeffs : List ℕ) (jointWord : List Bool) : List Bool :=
  let p := (Decoder.bits.pair Decoder.bits).decode jointWord
  encProd encBits encBits (p.1, shiftWord q mCoeffs p.2)

/-- Word-level `Distinguisher` reduction shifting the ciphertext component of `(ekWord, ctWord)`
via `shiftSecondWord`. -/
def secondShiftWordDistinguisher (q : ℕ → ℕ) (mCoeffs : ℕ → List ℕ)
    (W : Distinguisher) : Distinguisher :=
  fun κ word => W κ (shiftSecondWord (q κ) (mCoeffs κ) word)

/-- Word-level `Distinguisher` reduction sampling an evaluation key word from `samp κ`, shifting the
ciphertext sample word by `mCoeffs κ`, and forwarding `(ekWord, shiftedWord)` to `W κ`. -/
def evalShiftDistinguisher (samp : ℕ → ProbComp (List Bool)) (q : ℕ → ℕ)
    (mCoeffs : ℕ → List ℕ) (W : Distinguisher) : Distinguisher :=
  fun κ ctWord => do
    let ekWord ← samp κ
    W κ (encProd encBits encBits (ekWord, shiftWord (q κ) (mCoeffs κ) ctWord))

/-- Polynomial-time computability of `shiftSecondWord`. -/
theorem computableInPolyTime_shiftSecondWord {q : ℕ → ℕ} {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => shiftSecondWord (q p.1) (mCoeffs p.1) p.2)
      (encProd encUnary encBits) encBits := by
  have hdec := (Decoder.bits.pair Decoder.bits).computableInPolyTime.comp
    (ComputableInPolyTime.snd encUnary encBits)
  have hsh := computableInPolyTime_shiftWord hq hm
  have h := (hdec.fst'.prod (hsh.comp ((ComputableInPolyTime.fst encUnary encBits).prod
    hdec.snd'))).encoding_comp
  exact h.of_enc_eq fun _ => congrArg (encProd encBits encBits) rfl

/-- `shiftWordDistinguisher` preserves uniform strict PPT. -/
theorem isPPT_shiftWordDistinguisher {q : ℕ → ℕ} {mCoeffs : ℕ → List ℕ} {W : Distinguisher}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat))
    (hW : IsPPT encBool W) :
    IsPPT encBool (shiftWordDistinguisher q mCoeffs W) :=
  IsPPTOn.preprocess hW.on
    ((ComputableInPolyTime.fst _ _).prod (computableInPolyTime_shiftWord hq hm))

/-- `secondShiftWordDistinguisher` preserves uniform strict PPT. -/
theorem isPPT_secondShiftWordDistinguisher {q : ℕ → ℕ} {mCoeffs : ℕ → List ℕ} {W : Distinguisher}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat))
    (hW : IsPPT encBool W) :
    IsPPT encBool (secondShiftWordDistinguisher q mCoeffs W) :=
  IsPPTOn.preprocess hW.on
    ((ComputableInPolyTime.fst _ _).prod (computableInPolyTime_shiftSecondWord hq hm))

private theorem computableInPolyTime_evalShiftPre {q : ℕ → ℕ} {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        (p.1.1, encProd encBits encBits (p.2, shiftWord (q p.1.1) (mCoeffs p.1.1) p.1.2)))
      (encProd (encProd encUnary encBits) encBits) (encProd encUnary encBits) := by
  let E := encProd encUnary encBits
  have hfst := ComputableInPolyTime.fst E encBits
  have hsh := (computableInPolyTime_shiftWord hq hm).comp hfst
  have hpair := ((ComputableInPolyTime.snd E encBits).prod hsh).encoding_comp
  exact ((ComputableInPolyTime.fst encUnary encBits).comp hfst).prod hpair

/-- `evalShiftDistinguisher` preserves uniform strict PPT whenever `samp` is `IsPPTOn`. -/
theorem isPPT_evalShiftDistinguisher {samp : ℕ → ProbComp (List Bool)} {q : ℕ → ℕ}
    {mCoeffs : ℕ → List ℕ} {W : Distinguisher}
    (hsamp : IsPPTOn encUnary encBits samp)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat))
    (hW : IsPPT encBool W) :
    IsPPT encBool (evalShiftDistinguisher samp q mCoeffs W) := by
  have hs : IsPPTOn (encProd encUnary encBits) encBits fun x => samp x.1 :=
    IsPPTOn.preprocess hsamp (ComputableInPolyTime.fst _ _)
  exact IsPPTOn.bind_pair hs (IsPPTOn.preprocess hW.on (computableInPolyTime_evalShiftPre hq hm))

/-- Fixed finite-control preparation overhead for `secondShiftWordDistinguisher`,
independent of `κ`, `B`, and `W`. -/
theorem exists_withinControl_secondShiftWord {q : ℕ → ℕ} {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ∃ kGlue sGlue c dGlue, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ : ℕ) (B : ControlTime.ControlProfile) (W : Distinguisher),
        WithinDistinguisherControl κ B W →
          WithinDistinguisherControl κ
            (ControlTime.prepareControlProfile kGlue sGlue c dGlue B)
            (secondShiftWordDistinguisher q mCoeffs W) := by
  rcases exists_withinDistinguisherControl_map (computableInPolyTime_shiftSecondWord hq hm) with
    ⟨kGlue, sGlue, c, dGlue, hc, hd, hlift, _⟩
  exact ⟨kGlue, sGlue, c, dGlue, hc, hd, hlift⟩

/-- Fixed finite-control preparation overhead lifting `WithinDistinguisherControl` across
`shiftWordDistinguisher` to `WithinModuleLWEControl`, independent of `m`, `d`, `n`, `κ`, `B`,
and `W`. -/
theorem exists_withinModuleLWEControl_shiftWord {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ∃ kGlue sGlue c dGlue, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (m d n : ℕ → ℕ) (κ : ℕ) (B : ControlTime.ControlProfile) (W : Distinguisher),
        WithinDistinguisherControl κ B W →
          WithinModuleLWEControl m d n q κ
            (ControlTime.prepareControlProfile kGlue sGlue c dGlue B)
            (ModuleLWE.Distinguisher.ofWords (shiftWordDistinguisher q mCoeffs W)) := by
  rcases exists_withinDistinguisherControl_map (computableInPolyTime_shiftWord hq hm) with
    ⟨kGlue, sGlue, c, dGlue, hc, hd, hlift, _⟩
  exact ⟨kGlue, sGlue, c, dGlue, hc, hd, fun _ _ _ κ B W hW =>
    withinModuleLWEControl_ofWords (hlift κ B W hW)⟩

/-- Fixed finite-control `samplePrepare` overhead lifting `WithinDistinguisherControl` across
`evalShiftDistinguisher` to `WithinModuleLWEControl`, independent of `m`, `d`, `n`, `κ`, `B`,
and `W`. -/
theorem exists_withinModuleLWEControl_evalShift {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {samp : ℕ → ProbComp (List Bool)} {mCoeffs : ℕ → List ℕ}
    (hsamp : IsPPTOn encUnary encBits samp)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ∃ kGlue sGlue c dGlue, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (m d n : ℕ → ℕ) (κ : ℕ) (B : ControlTime.ControlProfile) (W : Distinguisher),
        WithinDistinguisherControl κ B W →
          WithinModuleLWEControl m d n q κ
            (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B)
            (ModuleLWE.Distinguisher.ofWords (evalShiftDistinguisher samp q mCoeffs W)) := by
  have hs : IsPPTOn (encProd encUnary encBits) encBits fun p => samp p.1 :=
    IsPPTOn.preprocess hsamp (ComputableInPolyTime.fst _ _)
  rcases ControlTime.exists_withinControlProfile_samplePrepare (output := encBool) hs
      (computableInPolyTime_evalShiftPre hq hm) with
    ⟨kGlue, sGlue, c, dGlue, hc, hd, hlift⟩
  exact ⟨kGlue, sGlue, c, dGlue, hc, hd, fun _ _ _ κ B W hW =>
    withinModuleLWEControl_ofWords (hlift κ B (fun p => W p.1 p.2) hW)⟩

private theorem tfhe_distinguishingGame_map {α : Type} (μ : PMF α) (f : α → List Bool)
    (w : List Bool → ProbComp Bool) :
    distinguishingGame (μ.map f) w = Game.withSetup μ fun a => w (f a) := by
  unfold distinguishingGame Game.withSetup
  rw [PMF.bind_map]
  rfl

private theorem lweCtEnsemble_eq_map_shiftWord {n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (sLaw : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))) (eLaw : (κ : ℕ) → PMF (ZMod (q κ)))
    (m : (κ : ℕ) → ZMod (q κ)) (κ : ℕ) :
    lweCtEnsemble n q sLaw eLaw m κ =
      (ModuleLWE.realEnsemble (fun _ => 1) n (fun _ => 1) q
        (fun κ => lweSecretLaw (sLaw κ)) (fun κ => lweErrorLaw (eLaw κ)) κ).map
        (shiftWord (q κ) [(m κ).val]) := by
  unfold lweCtEnsemble ModuleLWE.realEnsemble
  rw [lweCtLaw_eq_moduleLWE_map, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun p => ?_)
  dsimp only [Function.comp_apply]
  have henc : encodeLWECt (lwePairToCtEquiv (n κ) (q κ) p) = ModuleLWE.encodeSample p := by
    simp [encodeLWECt]
  rw [← henc, shiftWord_encodeLWECt]

private theorem moduleLWE_uniformEnsemble_map_shiftWord_lwe {n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (m : (κ : ℕ) → ZMod (q κ)) (κ : ℕ) :
    (ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ).map
        (shiftWord (q κ) [(m κ).val]) =
      ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ := by
  let eShift := (lwePairToCtEquiv (n κ) (q κ)).trans
    ((shiftLWECtEquiv (n κ) (q κ) (m κ)).trans (lwePairToCtEquiv (n κ) (q κ)).symm)
  unfold ModuleLWE.uniformEnsemble
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv eShift, PMF.map_comp]
  rw [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun p => ?_)
  dsimp only [Function.comp_apply]
  have henc : encodeLWECt (lwePairToCtEquiv (n κ) (q κ) p) = ModuleLWE.encodeSample p := by
    simp [encodeLWECt]
  rw [← henc, shiftWord_encodeLWECt]
  simp [encodeLWECt, eShift, shiftLWECtEquiv]

private theorem rlweTestPolyEnsemble_eq_map_shiftWord {d q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (sLaw eLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (f : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)) (κ : ℕ) :
    rlweTestPolyEnsemble d q sLaw eLaw f κ =
      (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q sLaw eLaw κ).map
        (shiftWord (q κ) (coeffResidues (testPoly (f κ)))) := by
  unfold rlweTestPolyEnsemble rlweTestPolyLaw ModuleLWE.realEnsemble
  rw [shiftCtLaw_eq_moduleLWE_map, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun p => ?_)
  dsimp only [Function.comp_apply]
  have heq :
      encodeCiphertext (shiftCt (testPoly (f κ)) (pairToCtEquiv (d κ) (q κ) p)) =
        ModuleLWE.encodeSample (shiftSample (testPoly (f κ)) p) := by
    simp [encodeCiphertext, shiftCt, shiftSample, pairToCtEquiv]
  rw [heq, ← shiftWord_encodeSample]

private theorem controlWithin_of_shiftWord {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {c₀ c₁ : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hc₀ : ComputableInPolyTime c₀ encUnary (encList encNat))
    (hc₁ : ComputableInPolyTime c₁ encUnary (encList encNat)) :
    ∃ k₀ s₀ c₀' d₀ k₁ s₁ c₁' d₁,
      1 ≤ c₀' ∧ 1 ≤ d₀ ∧ 1 ≤ c₁' ∧ 1 ≤ d₁ ∧
      ∀ {m d n : ℕ → ℕ}
        {sLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))}
        {eLaw : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ))}
        {realE₀ realE₁ : ℕ → PMF (List Bool)}
        {εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0},
        (∀ κ, realE₀ κ =
          (ModuleLWE.realEnsemble m d n q sLaw eLaw κ).map (shiftWord (q κ) (c₀ κ))) →
        (∀ κ, realE₁ κ =
          (ModuleLWE.realEnsemble m d n q sLaw eLaw κ).map (shiftWord (q κ) (c₁ κ))) →
        (∀ κ, (ModuleLWE.uniformEnsemble m d n q κ).map (shiftWord (q κ) (c₀ κ)) =
          ModuleLWE.uniformEnsemble m d n q κ) →
        (∀ κ, (ModuleLWE.uniformEnsemble m d n q κ).map (shiftWord (q κ) (c₁ κ)) =
          ModuleLWE.uniformEnsemble m d n q κ) →
        Game.IndistinguishableWithin
          (fun D κ => ModuleLWE.realGame (sLaw κ) (eLaw κ) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControl m d n q) εLWE →
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame (realE₀ κ) (W κ))
          (fun W κ => distinguishingGame (realE₁ κ) (W κ))
          WithinDistinguisherControl
          fun κ B =>
            εLWE κ (ControlTime.prepareControlProfile k₀ s₀ c₀' d₀ B) +
            εLWE κ (ControlTime.prepareControlProfile k₁ s₁ c₁' d₁ B) := by
  obtain ⟨k₀, s₀, c₀', d₀, hc₀', hd₀, hwrap₀⟩ :=
    exists_withinModuleLWEControl_shiftWord hq hc₀
  obtain ⟨k₁, s₁, c₁', d₁, hc₁', hd₁, hwrap₁⟩ :=
    exists_withinModuleLWEControl_shiftWord hq hc₁
  refine ⟨k₀, s₀, c₀', d₀, k₁, s₁, c₁', d₁, hc₀', hd₀, hc₁', hd₁,
    fun {m d n sLaw eLaw realE₀ realE₁ εLWE} heq₀ heq₁ hunif₀ hunif₁ hLWE κ B W hW => ?_⟩
  have hadv (realE : ℕ → PMF (List Bool)) (c : ℕ → List ℕ)
      (heq : ∀ κ, realE κ =
        (ModuleLWE.realEnsemble m d n q sLaw eLaw κ).map (shiftWord (q κ) (c κ)))
      (hunif : ∀ κ, (ModuleLWE.uniformEnsemble m d n q κ).map (shiftWord (q κ) (c κ)) =
        ModuleLWE.uniformEnsemble m d n q κ)
      {k s cc dd : ℕ}
      (hlift : WithinModuleLWEControl m d n q κ (ControlTime.prepareControlProfile k s cc dd B)
        (ModuleLWE.Distinguisher.ofWords (shiftWordDistinguisher q c W))) :
      Game.advantage (distinguishingGame (realE κ) (W κ))
          (distinguishingGame (ModuleLWE.uniformEnsemble m d n q κ) (W κ)) ≤
        εLWE κ (ControlTime.prepareControlProfile k s cc dd B) := by
    rw [heq κ, tfhe_distinguishingGame_map, ← hunif κ, tfhe_distinguishingGame_map]
    change Game.advantage
      (distinguishingGame (ModuleLWE.realEnsemble m d n q sLaw eLaw κ)
        (shiftWordDistinguisher q c W κ))
      (distinguishingGame (ModuleLWE.uniformEnsemble m d n q κ)
        (shiftWordDistinguisher q c W κ)) ≤ _
    rw [ModuleLWE.distinguishingGame_realEnsemble, ModuleLWE.distinguishingGame_uniformEnsemble]
    exact hLWE κ _ _ hlift
  have h0 := hadv realE₀ c₀ heq₀ hunif₀ (hwrap₀ m d n κ B W hW)
  have h1 := hadv realE₁ c₁ heq₁ hunif₁ (hwrap₁ m d n κ B W hW)
  rw [Game.advantage_comm] at h1
  exact (Game.advantage_triangle _
    (distinguishingGame (ModuleLWE.uniformEnsemble m d n q κ) (W κ)) _).trans (add_le_add h0 h1)

/-- Self-contained finite-control `(t, ε)` transfer from rank-`n`, degree-`1`
`WithinModuleLWEControl` to single-ciphertext, fixed-two-message symmetric indistinguishability for
scalar TFHE LWE ciphertexts encrypting `m₀` vs `m₁`, with fixed machine overheads independent of
`n`, `sLaw`, `eLaw`, `εLWE`, `B`, and `W`. -/
theorem lweCt_controlWithin_of_moduleLWE {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {m₀ m₁ : (κ : ℕ) → ZMod (q κ)}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => [(m₀ κ).val]) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => [(m₁ κ).val]) encUnary (encList encNat)) :
    ∃ k₀ s₀ c₀ d₀ k₁ s₁ c₁ d₁,
      1 ≤ c₀ ∧ 1 ≤ d₀ ∧ 1 ≤ c₁ ∧ 1 ≤ d₁ ∧
      ∀ {n : ℕ → ℕ}
        {sLaw : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))}
        {eLaw : (κ : ℕ) → PMF (ZMod (q κ))}
        {εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun D κ => ModuleLWE.realGame (lweSecretLaw (sLaw κ)) (lweErrorLaw (eLaw κ)) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControl (fun _ => 1) n (fun _ => 1) q) εLWE →
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame (lweCtEnsemble n q sLaw eLaw m₀ κ) (W κ))
          (fun W κ => distinguishingGame (lweCtEnsemble n q sLaw eLaw m₁ κ) (W κ))
          WithinDistinguisherControl
          fun κ B =>
            εLWE κ (ControlTime.prepareControlProfile k₀ s₀ c₀ d₀ B) +
            εLWE κ (ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B) := by
  obtain ⟨k₀, s₀, c₀, d₀, k₁, s₁, c₁, d₁, hc₀, hd₀, hc₁, hd₁, htr⟩ :=
    controlWithin_of_shiftWord hq hm₀ hm₁
  exact ⟨k₀, s₀, c₀, d₀, k₁, s₁, c₁, d₁, hc₀, hd₀, hc₁, hd₁, fun {n sLaw eLaw εLWE} hLWE =>
    htr (fun κ => lweCtEnsemble_eq_map_shiftWord sLaw eLaw m₀ κ)
      (fun κ => lweCtEnsemble_eq_map_shiftWord sLaw eLaw m₁ κ)
      (fun κ => moduleLWE_uniformEnsemble_map_shiftWord_lwe m₀ κ)
      (fun κ => moduleLWE_uniformEnsemble_map_shiftWord_lwe m₁ κ) hLWE⟩

/-- Direct asymptotic recovery from `DecisionModuleLWEWith` (`(1, n, 1, q)`) to single-ciphertext,
fixed-two-message symmetric indistinguishability of scalar TFHE LWE ciphertexts. -/
theorem lweCt_indistinguishable_of_moduleLWEWith {n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {sLaw : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))} {eLaw : (κ : ℕ) → PMF (ZMod (q κ))}
    {m₀ m₁ : (κ : ℕ) → ZMod (q κ)}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => [(m₀ κ).val]) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => [(m₁ κ).val]) encUnary (encList encNat))
    (hLWE : DecisionModuleLWEWith (fun _ => 1) n (fun _ => 1) q
      (fun κ => lweSecretLaw (sLaw κ)) (fun κ => lweErrorLaw (eLaw κ))) :
    ComputationallyIndistinguishable
      (lweCtEnsemble n q sLaw eLaw m₀) (lweCtEnsemble n q sLaw eLaw m₁) := by
  rw [decisionModuleLWEWith_iff_encoded] at hLWE
  intro W hW
  have hadv (m : (κ : ℕ) → ZMod (q κ))
      (hm : ComputableInPolyTime (fun κ => [(m κ).val]) encUnary (encList encNat)) :
      Negligible fun κ =>
        Game.advantage (distinguishingGame (lweCtEnsemble n q sLaw eLaw m κ) (W κ))
          (distinguishingGame
            (ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ) (W κ)) := by
    refine negligible_of_le (hLWE (shiftWordDistinguisher q (fun κ => [(m κ).val]) W)
      (isPPT_shiftWordDistinguisher hq hm hW)) fun κ => ?_
    rw [lweCtEnsemble_eq_map_shiftWord, tfhe_distinguishingGame_map,
      ← moduleLWE_uniformEnsemble_map_shiftWord_lwe m κ, tfhe_distinguishingGame_map]
    exact le_rfl
  refine negligible_of_le ((hadv m₀ hm₀).add (hadv m₁ hm₁)) fun κ => ?_
  have htri := Game.advantage_triangle
    (distinguishingGame (lweCtEnsemble n q sLaw eLaw m₀ κ) (W κ))
    (distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ) (W κ))
    (distinguishingGame (lweCtEnsemble n q sLaw eLaw m₁ κ) (W κ))
  rw [Game.advantage_comm
    (distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ) (W κ))]
    at htri
  exact htri

/-- Self-contained finite-control `(t, ε)` transfer from rank-`1`, degree-`d`
`WithinModuleLWEControl` to single-ciphertext, fixed-two-message symmetric indistinguishability for
fresh RLWE test-polynomial accumulators encrypting `testPoly (f₀ κ)` vs `testPoly (f₁ κ)`, with
fixed machine overheads independent of `sLaw`, `eLaw`, `εLWE`, `B`, and `W`. -/
theorem rlweTestPoly_controlWithin_of_moduleLWE {d q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {f₀ f₁ : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hf₀ : ComputableInPolyTime (fun κ => coeffResidues (testPoly (f₀ κ))) encUnary
      (encList encNat))
    (hf₁ : ComputableInPolyTime (fun κ => coeffResidues (testPoly (f₁ κ))) encUnary
      (encList encNat)) :
    ∃ k₀ s₀ c₀ d₀ k₁ s₁ c₁ d₁,
      1 ≤ c₀ ∧ 1 ≤ d₀ ∧ 1 ≤ c₁ ∧ 1 ≤ d₁ ∧
      ∀ {sLaw eLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
        {εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun D κ => ModuleLWE.realGame (sLaw κ) (eLaw κ) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) εLWE →
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame (rlweTestPolyEnsemble d q sLaw eLaw f₀ κ) (W κ))
          (fun W κ => distinguishingGame (rlweTestPolyEnsemble d q sLaw eLaw f₁ κ) (W κ))
          WithinDistinguisherControl
          fun κ B =>
            εLWE κ (ControlTime.prepareControlProfile k₀ s₀ c₀ d₀ B) +
            εLWE κ (ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B) := by
  obtain ⟨k₀, s₀, c₀, d₀, k₁, s₁, c₁, d₁, hc₀, hd₀, hc₁, hd₁, htr⟩ :=
    controlWithin_of_shiftWord hq hf₀ hf₁
  exact ⟨k₀, s₀, c₀, d₀, k₁, s₁, c₁, d₁, hc₀, hd₀, hc₁, hd₁, fun {sLaw eLaw εLWE} hLWE =>
    htr (fun κ => rlweTestPolyEnsemble_eq_map_shiftWord sLaw eLaw f₀ κ)
      (fun κ => rlweTestPolyEnsemble_eq_map_shiftWord sLaw eLaw f₁ κ)
      (fun κ => RLWE.uniformEnsemble_map_shiftWord d q κ (testPoly (f₀ κ)))
      (fun κ => RLWE.uniformEnsemble_map_shiftWord d q κ (testPoly (f₁ κ))) hLWE⟩

private theorem fourHop_approx_swap {d n q ℓ ℓ_ks prec : ℕ} (mCoeffs : List ℕ)
    (src : PMF (List Bool)) (w : List Bool → ProbComp Bool) :
    distinguishingGame
        ((ProbComp.eval (sampleApproxEvalKeyWord q prec d n ℓ ℓ_ks)).bind fun ekW =>
          src.map fun ctW => encProd encBits encBits (ekW, shiftWord q mCoeffs ctW)) w =
      distinguishingGame src (fun ctW => do
        let ekW ← sampleApproxEvalKeyWord q prec d n ℓ ℓ_ks
        w (encProd encBits encBits (ekW, shiftWord q mCoeffs ctW))) := by
  unfold distinguishingGame Game.withSetup
  simp only [pmf_norm, ProbComp.eval_bind]
  exact PMF.bind_comm _ _ _

private theorem fourHop_exact_approx_le {d n q ℓ ℓ_ks prec : ℕ} [NeZero q] (mCoeffs : List ℕ)
    (src : PMF (List Bool)) (w : List Bool → ProbComp Bool) :
    Game.advantage
      (distinguishingGame (((uniformTFHEEvalKeyLaw d n q ℓ ℓ_ks).map encodeTFHEEvalKey).bind
        fun ekW => src.map fun ctW => encProd encBits encBits (ekW, shiftWord q mCoeffs ctW)) w)
      (distinguishingGame
        ((ProbComp.eval (sampleApproxEvalKeyWord q prec d n ℓ ℓ_ks)).bind fun ekW =>
          src.map fun ctW => encProd encBits encBits (ekW, shiftWord q mCoeffs ctW)) w) ≤
      (evalKeyResidueCount d n ℓ ℓ_ks : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ prec) := by
  have hclose := closeTo_uniformTFHEEvalKey_sampleApproxEvalKeyWord d n q ℓ ℓ_ks prec
  have hcoe :
      ((evalKeyResidueCount d n ℓ ℓ_ks : ℕ) * ((1 : ENNReal) / 2 ^ prec)) =
        (((evalKeyResidueCount d n ℓ ℓ_ks : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ prec) : ℝ≥0) : ENNReal) := by
    push_cast; simp [one_div, ENNReal.inv_pow]
  simpa only [distinguishingGame, Game.withSetup, PMF.bind_bind] using
    Game.advantage_bind_le_of_closeTo (hclose.mono hcoe.le) fun ekW =>
      Game.withSetup (src.map fun ctW => encProd encBits encBits (ekW, shiftWord q mCoeffs ctW)) w

private theorem fourHop_evalKey_advantage_le
    {d n q ℓ ℓ_ks prec : ℕ} [NeZero q] (mCoeffs : List ℕ)
    (keyRealBase keyHybridBase mReal mUnif realView unifView : PMF (List Bool))
    (hReal : realView = keyRealBase.map (shiftSecondWord q mCoeffs))
    (hHybrid : keyHybridBase =
      (uniformTFHEEvalKeyLaw d n q ℓ ℓ_ks).bind fun ek =>
        mReal.map fun w => encodeEvalAndWord ek w)
    (hUnif : unifView =
      (uniformTFHEEvalKeyLaw d n q ℓ ℓ_ks).bind fun ek =>
        mUnif.map fun w => encodeEvalAndWord ek w)
    (hmUnifShift : mUnif.map (shiftWord q mCoeffs) = mUnif)
    (w : List Bool → ProbComp Bool) :
    Game.advantage (distinguishingGame realView w) (distinguishingGame unifView w) ≤
      Game.advantage
          (distinguishingGame keyRealBase fun x => w (shiftSecondWord q mCoeffs x))
          (distinguishingGame keyHybridBase fun x => w (shiftSecondWord q mCoeffs x)) +
        Game.advantage
          (distinguishingGame mReal (fun ctW => do
            let ekW ← sampleApproxEvalKeyWord q prec d n ℓ ℓ_ks
            w (encProd encBits encBits (ekW, shiftWord q mCoeffs ctW))))
          (distinguishingGame mUnif (fun ctW => do
            let ekW ← sampleApproxEvalKeyWord q prec d n ℓ ℓ_ks
            w (encProd encBits encBits (ekW, shiftWord q mCoeffs ctW)))) +
        2 * (evalKeyResidueCount d n ℓ ℓ_ks : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ prec) := by
  let hybridView := keyHybridBase.map (shiftSecondWord q mCoeffs)
  let exactEkW := (uniformTFHEEvalKeyLaw d n q ℓ ℓ_ks).map encodeTFHEEvalKey
  let approxSamp := ProbComp.eval (sampleApproxEvalKeyWord q prec d n ℓ ℓ_ks)
  let approxView (src : PMF (List Bool)) : PMF (List Bool) :=
    approxSamp.bind fun ekW => src.map fun ctW =>
      encProd encBits encBits (ekW, shiftWord q mCoeffs ctW)
  have h1 : Game.advantage (distinguishingGame realView w) (distinguishingGame hybridView w) =
      Game.advantage
        (distinguishingGame keyRealBase fun x => w (shiftSecondWord q mCoeffs x))
        (distinguishingGame keyHybridBase fun x => w (shiftSecondWord q mCoeffs x)) := by
    rw [hReal, tfhe_distinguishingGame_map, tfhe_distinguishingGame_map]; rfl
  have hhyb_eq : hybridView = exactEkW.bind fun ekW =>
      mReal.map fun ctW => encProd encBits encBits (ekW, shiftWord q mCoeffs ctW) := by
    simp only [hybridView, hHybrid, exactEkW, PMF.map_bind, PMF.bind_map, PMF.map_comp]
    refine congrArg (uniformTFHEEvalKeyLaw _ _ _ _ _).bind (funext fun ek => ?_)
    refine congrArg mReal.map (funext fun ctW => ?_)
    dsimp only [Function.comp_apply, shiftSecondWord, encodeEvalAndWord]
    rw [Decoder.decode_enc]
  have hunif_eq : unifView = exactEkW.bind fun ekW =>
      mUnif.map fun ctW => encProd encBits encBits (ekW, shiftWord q mCoeffs ctW) := by
    simp only [hUnif, exactEkW, PMF.bind_map]
    refine congrArg (uniformTFHEEvalKeyLaw _ _ _ _ _).bind (funext fun ek => ?_)
    conv_lhs => rw [← hmUnifShift, PMF.map_comp]
    rfl
  have h2 : Game.advantage (distinguishingGame hybridView w)
      (distinguishingGame (approxView mReal) w) ≤
      (evalKeyResidueCount d n ℓ ℓ_ks : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ prec) := by
    dsimp only [approxView]
    rw [hhyb_eq]
    exact fourHop_exact_approx_le mCoeffs mReal w
  have h4 : Game.advantage (distinguishingGame (approxView mUnif) w)
      (distinguishingGame unifView w) ≤
      (evalKeyResidueCount d n ℓ ℓ_ks : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ prec) := by
    dsimp only [approxView]
    rw [hunif_eq, Game.advantage_comm]
    exact fourHop_exact_approx_le mCoeffs mUnif w
  have h3 := congrArg₂ Game.advantage (fourHop_approx_swap (d := d) (n := n) (q := q)
      (ℓ := ℓ) (ℓ_ks := ℓ_ks) (prec := prec) mCoeffs mReal w)
    (fourHop_approx_swap (d := d) (n := n) (q := q) (ℓ := ℓ) (ℓ_ks := ℓ_ks) (prec := prec)
      mCoeffs mUnif w)
  refine ((Game.advantage_triangle (distinguishingGame realView w)
      (distinguishingGame hybridView w) (distinguishingGame unifView w)).trans
    (add_le_add le_rfl
      ((Game.advantage_triangle _ (distinguishingGame (approxView mReal) w) _).trans
        (add_le_add h2
          ((Game.advantage_triangle _ (distinguishingGame (approxView mUnif) w) _).trans
            (add_le_add le_rfl h4)))))).trans_eq ?_
  rw [h1, h3]
  ring

private theorem tfheLweWithKeyEnsemble_eq_map_shiftSecondWord {d q ℓ ℓ_ks n b_g b_ks : ℕ → ℕ}
    [∀ κ, NeZero (q κ)]
    (sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool))
    (sRLWELaw : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ))))
    (kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ))
    (ctErrLaw : (κ : ℕ) → PMF (ZMod (q κ)))
    (m : (κ : ℕ) → ZMod (q κ)) (κ : ℕ) :
    tfheLweWithKeyEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw ctErrLaw m κ =
      (tfheLweKeyRealBaseEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw
        ctErrLaw κ).map (shiftSecondWord (q κ) [(m κ).val]) := by
  unfold tfheLweWithKeyEnsemble tfheLweWithKeyLaw tfheLweKeyRealBaseEnsemble lweErrorLaw
  simp only [pmf_norm]
  refine congrArg (sInLaw κ).bind (funext fun s_in => ?_)
  refine congrArg (sRLWELaw κ).bind (funext fun S => ?_)
  refine congrArg (tfheEvalKeyLaw (b_g κ) (b_ks κ) S s_in (bkErrLaw κ) (kskErrLaw κ)).bind
    (funext fun ek => ?_)
  rw [← PMF.uniformOfFintype_map_equiv (Equiv.mk
      (fun (A : Matrix (Fin 1) (Fin (n κ)) (Fin 1 → ZMod (q κ))) j => A 0 j 0)
      (fun a _ j _ => a j) (fun A => by ext; simp [Fin.eq_zero]) (fun _ => rfl)),
    PMF.bind_map]
  refine congrArg (PMF.uniformOfFintype _).bind (funext fun A => ?_)
  refine congrArg (ctErrLaw κ).bind (funext fun e => ?_)
  dsimp only [Function.comp_apply, shiftSecondWord, encodeEvalAndWord]
  rw [Decoder.decode_enc]
  refine congrArg (fun x => PMF.pure (encProd encBits encBits (encodeTFHEEvalKey ek, x))) ?_
  have hsample := lwePairToCtEquiv_sample A (fun j _ => binarySecret (q κ) s_in j) (fun _ _ => e)
  have hct : encodeLWECt (lwePairToCtEquiv (n κ) (q κ) (A, ModuleLWE.sample A
      (fun j _ => binarySecret (q κ) s_in j) (fun _ _ => e))) =
      ModuleLWE.encodeSample (A, ModuleLWE.sample A (fun j _ => binarySecret (q κ) s_in j)
        (fun _ _ => e)) := by
    simp [encodeLWECt]
  rw [← hct, shiftWord_encodeLWECt, hsample]
  rfl

private theorem tfheRlweWithKeyEnsemble_eq_map_shiftSecondWord {d q ℓ ℓ_ks n b_g b_ks : ℕ → ℕ}
    [∀ κ, NeZero (q κ)]
    (sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool))
    (sRLWELaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ))))
    (kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ))
    (rlweErrLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (f : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)) (κ : ℕ) :
    tfheRlweWithKeyEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw rlweErrLaw
        f κ =
      (tfheRlweKeyRealBaseEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw
        rlweErrLaw κ).map (shiftSecondWord (q κ) (coeffResidues (testPoly (f κ)))) := by
  unfold tfheRlweWithKeyEnsemble tfheRlweWithKeyLaw tfheRlweKeyRealBaseEnsemble
  simp only [pmf_norm]
  refine congrArg (sInLaw κ).bind (funext fun s_in => ?_)
  refine congrArg (sRLWELaw κ).bind (funext fun s_vec => ?_)
  refine congrArg (tfheEvalKeyLaw (b_g κ) (b_ks κ) (Negacyclic.ofCoeffs (s_vec 0)) s_in
    (bkErrLaw κ) (kskErrLaw κ)).bind (funext fun ek => ?_)
  refine congrArg (PMF.uniformOfFintype _).bind (funext fun A => ?_)
  refine congrArg (rlweErrLaw κ).bind (funext fun e => ?_)
  dsimp only [shiftSecondWord, encodeEvalAndWord]
  rw [Decoder.decode_enc]
  refine congrArg (fun x => PMF.pure (encProd encBits encBits (encodeTFHEEvalKey ek, x))) ?_
  have heq :
      encodeCiphertext (shiftCt (testPoly (f κ))
        (pairToCtEquiv (d κ) (q κ) (A, ModuleLWE.sample A s_vec e))) =
        ModuleLWE.encodeSample (shiftSample (testPoly (f κ)) (A, ModuleLWE.sample A s_vec e)) := by
    simp only [encodeCiphertext, shiftSample]
  rw [heq, ← shiftWord_encodeSample]

private theorem polynomiallyBounded_evalKeyResidueCount {d n ℓ ℓ_ks : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary) :
    PolynomiallyBounded fun κ => evalKeyResidueCount (d κ) (n κ) (ℓ κ) (ℓ_ks κ) :=
  (hn.polynomiallyBounded.mul ((PolynomiallyBounded.const 2).mul
    (hℓ.polynomiallyBounded.mul ((PolynomiallyBounded.const 2).mul hd.polynomiallyBounded)))).add
    (hd.polynomiallyBounded.mul (hℓks.polynomiallyBounded.mul
      (hn.polynomiallyBounded.add (PolynomiallyBounded.const 1))))

private theorem negligible_two_mul_evalKeyResidueCount_inv_two_pow {d n ℓ ℓ_ks : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary) :
    Negligible fun κ =>
      2 * (evalKeyResidueCount (d κ) (n κ) (ℓ κ) (ℓ_ks κ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ κ) := by
  have hpoly : PolynomiallyBounded
      fun κ => 2 * evalKeyResidueCount (d κ) (n κ) (ℓ κ) (ℓ_ks κ) :=
    (PolynomiallyBounded.const 2).mul (polynomiallyBounded_evalKeyResidueCount hd hn hℓ hℓks)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, one_div, inv_pow] using
    hpoly.negligible_mul_inv_two_pow

private theorem fourHop_controlWithin_of_circularControlWithin
    {d q ℓ ℓ_ks n prec : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ∃ kKey sKey cKey dKey kLWE sLWE cLWE dLWE,
      1 ≤ cKey ∧ 1 ≤ dKey ∧ 1 ≤ cLWE ∧ 1 ≤ dLWE ∧
      ∀ {mDim dDim nDim : ℕ → ℕ}
        {sLaw : (κ : ℕ) → PMF (Fin (dDim κ) → Fin (nDim κ) → ZMod (q κ))}
        {eLaw : (κ : ℕ) → PMF (Fin (mDim κ) → Fin (nDim κ) → ZMod (q κ))}
        {keyRealBase keyHybridBase realView unifView : ℕ → PMF (List Bool)}
        {εKey εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0},
        (∀ κ, realView κ = (keyRealBase κ).map (shiftSecondWord (q κ) (mCoeffs κ))) →
        (∀ κ, keyHybridBase κ =
          (uniformTFHEEvalKeyLaw (d κ) (n κ) (q κ) (ℓ κ) (ℓ_ks κ)).bind fun ek =>
            (ModuleLWE.realEnsemble mDim dDim nDim q sLaw eLaw κ).map fun w =>
              encodeEvalAndWord ek w) →
        (∀ κ, unifView κ =
          (uniformTFHEEvalKeyLaw (d κ) (n κ) (q κ) (ℓ κ) (ℓ_ks κ)).bind fun ek =>
            (ModuleLWE.uniformEnsemble mDim dDim nDim q κ).map fun w =>
              encodeEvalAndWord ek w) →
        (∀ κ, (ModuleLWE.uniformEnsemble mDim dDim nDim q κ).map
          (shiftWord (q κ) (mCoeffs κ)) = ModuleLWE.uniformEnsemble mDim dDim nDim q κ) →
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame (keyRealBase κ) (W κ))
          (fun W κ => distinguishingGame (keyHybridBase κ) (W κ))
          WithinDistinguisherControl εKey →
        Game.IndistinguishableWithin
          (fun D κ => ModuleLWE.realGame (sLaw κ) (eLaw κ) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControl mDim dDim nDim q) εLWE →
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame (realView κ) (W κ))
          (fun W κ => distinguishingGame (unifView κ) (W κ))
          WithinDistinguisherControl
          fun κ B =>
            εKey κ (ControlTime.prepareControlProfile kKey sKey cKey dKey B) +
            εLWE κ (ControlTime.samplePrepareControlProfile kLWE sLWE cLWE dLWE B) +
            2 * (evalKeyResidueCount (d κ) (n κ) (ℓ κ) (ℓ_ks κ) : ℝ≥0) *
              ((1 / 2 : ℝ≥0) ^ prec κ) := by
  obtain ⟨kKey, sKey, cKey, dKey, hcKey, hdKey, hwrapKey⟩ :=
    exists_withinControl_secondShiftWord hq hm
  obtain ⟨kLWE, sLWE, cLWE, dLWE, hcLWE, hdLWE, hwrapLWE⟩ :=
    exists_withinModuleLWEControl_evalShift
      (isPPTOn_sampleApproxEvalKeyWord hq hprec hd hn hℓ hℓks) hq hm
  refine ⟨kKey, sKey, cKey, dKey, kLWE, sLWE, cLWE, dLWE, hcKey, hdKey, hcLWE, hdLWE,
    fun {mDim dDim nDim sLaw eLaw keyRealBase keyHybridBase realView unifView εKey εLWE}
      hReal hHybrid hUnif hmUnifShift hKey hLWE κ B W hW => ?_⟩
  have h4 := fourHop_evalKey_advantage_le (d := d κ) (n := n κ) (q := q κ) (ℓ := ℓ κ)
    (ℓ_ks := ℓ_ks κ) (prec := prec κ) (mCoeffs κ) (keyRealBase κ) (keyHybridBase κ)
    (ModuleLWE.realEnsemble mDim dDim nDim q sLaw eLaw κ)
    (ModuleLWE.uniformEnsemble mDim dDim nDim q κ) (realView κ) (unifView κ)
    (hReal κ) (hHybrid κ) (hUnif κ) (hmUnifShift κ) (W κ)
  have hLWE' := hLWE κ _ _ (hwrapLWE mDim dDim nDim κ B W hW)
  dsimp only at hLWE'
  rw [← ModuleLWE.distinguishingGame_realEnsemble sLaw eLaw,
    ← ModuleLWE.distinguishingGame_uniformEnsemble] at hLWE'
  exact h4.trans (add_le_add (add_le_add
    (hKey κ _ (secondShiftWordDistinguisher q mCoeffs W) (hwrapKey κ B W hW)) hLWE') le_rfl)

/-- 4-hop concrete finite-control circular-security transfer for TFHE evaluation key `(bk, ksk)`
paired with a scalar LWE ciphertext encrypting `m κ`: combines the finite-control circular-security
hypothesis (`hKey`, the finite-control form of the novel 2-cycle `LweCircularSecure` assumption
over `WithinDistinguisherControl`), binary-secret rank-`n` degree-`1` `ModuleLWE` (`hLWE` over
`WithinModuleLWEControl`), and `sampleModNat` key simulation precision `prec`, with fixed machine
overheads independent of `b_g`, `b_ks`, the secret/error laws, `εKey`, `εLWE`, `B`, and `W`. -/
theorem tfheLweWithKey_controlWithin_of_circularControlWithin
    {d q ℓ ℓ_ks n prec : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {m : (κ : ℕ) → ZMod (q κ)}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hm : ComputableInPolyTime (fun κ => [(m κ).val]) encUnary (encList encNat)) :
    ∃ kKey sKey cKey dKey kLWE sLWE cLWE dLWE,
      1 ≤ cKey ∧ 1 ≤ dKey ∧ 1 ≤ cLWE ∧ 1 ≤ dLWE ∧
      ∀ {b_g b_ks : ℕ → ℕ}
        {sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool)}
        {sRLWELaw : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ))}
        {bkErrLaw : (κ : ℕ) →
          PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
            (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)))}
        {kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ)}
        {ctErrLaw : (κ : ℕ) → PMF (ZMod (q κ))}
        {εKey εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame (tfheLweKeyRealBaseEnsemble d q ℓ ℓ_ks n b_g b_ks
            sInLaw sRLWELaw bkErrLaw kskErrLaw ctErrLaw κ) (W κ))
          (fun W κ => distinguishingGame (tfheLweKeyHybridBaseEnsemble d q ℓ ℓ_ks n
            sInLaw ctErrLaw κ) (W κ))
          WithinDistinguisherControl εKey →
        Game.IndistinguishableWithin
          (fun D κ => ModuleLWE.realGame (lweSecretLaw ((sInLaw κ).map (binarySecret (q κ))))
            (lweErrorLaw (ctErrLaw κ)) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControl (fun _ => 1) n (fun _ => 1) q) εLWE →
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame (tfheLweWithKeyEnsemble d q ℓ ℓ_ks n b_g b_ks
            sInLaw sRLWELaw bkErrLaw kskErrLaw ctErrLaw m κ) (W κ))
          (fun W κ => distinguishingGame (tfheLweUniformViewEnsemble d q ℓ ℓ_ks n κ) (W κ))
          WithinDistinguisherControl
          fun κ B =>
            εKey κ (ControlTime.prepareControlProfile kKey sKey cKey dKey B) +
            εLWE κ (ControlTime.samplePrepareControlProfile kLWE sLWE cLWE dLWE B) +
            2 * (evalKeyResidueCount (d κ) (n κ) (ℓ κ) (ℓ_ks κ) : ℝ≥0) *
              ((1 / 2 : ℝ≥0) ^ prec κ) := by
  obtain ⟨kKey, sKey, cKey, dKey, kLWE, sLWE, cLWE, dLWE, hcKey, hdKey, hcLWE, hdLWE, htr⟩ :=
    fourHop_controlWithin_of_circularControlWithin hq hprec hd hn hℓ hℓks hm
  exact ⟨kKey, sKey, cKey, dKey, kLWE, sLWE, cLWE, dLWE, hcKey, hdKey, hcLWE, hdLWE,
    fun {b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw ctErrLaw εKey εLWE} hKey hLWE =>
      htr (tfheLweWithKeyEnsemble_eq_map_shiftSecondWord sInLaw sRLWELaw bkErrLaw kskErrLaw
          ctErrLaw m)
        (fun _ => rfl) (fun _ => rfl) (moduleLWE_uniformEnsemble_map_shiftWord_lwe m) hKey hLWE⟩

/-- 4-hop concrete finite-control circular-security transfer for TFHE evaluation key `(bk, ksk)`
paired with a fresh RLWE test-polynomial accumulator `testPoly (f κ)`: combines the finite-control
circular-security hypothesis (`hKey`, the finite-control form of the novel 2-cycle
`RlweCircularSecure` assumption over `WithinDistinguisherControl`), rank-`1` degree-`d`
`ModuleLWE` (`hLWE` over `WithinModuleLWEControl`), and `sampleModNat` key simulation precision
`prec`, with fixed machine overheads independent of `b_g`, `b_ks`, the secret/error laws, `εKey`,
`εLWE`, `B`, and `W`. -/
theorem tfheRlweWithKey_controlWithin_of_circularControlWithin
    {d q ℓ ℓ_ks n prec : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {f : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hf : ComputableInPolyTime (fun κ => coeffResidues (testPoly (f κ))) encUnary
      (encList encNat)) :
    ∃ kKey sKey cKey dKey kLWE sLWE cLWE dLWE,
      1 ≤ cKey ∧ 1 ≤ dKey ∧ 1 ≤ cLWE ∧ 1 ≤ dLWE ∧
      ∀ {b_g b_ks : ℕ → ℕ}
        {sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool)}
        {sRLWELaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
        {bkErrLaw : (κ : ℕ) →
          PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
            (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)))}
        {kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ)}
        {rlweErrLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
        {εKey εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame (tfheRlweKeyRealBaseEnsemble d q ℓ ℓ_ks n b_g b_ks
            sInLaw sRLWELaw bkErrLaw kskErrLaw rlweErrLaw κ) (W κ))
          (fun W κ => distinguishingGame (tfheRlweKeyHybridBaseEnsemble d q ℓ ℓ_ks n
            sRLWELaw rlweErrLaw κ) (W κ))
          WithinDistinguisherControl εKey →
        Game.IndistinguishableWithin
          (fun D κ => ModuleLWE.realGame (sRLWELaw κ) (rlweErrLaw κ) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) εLWE →
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame (tfheRlweWithKeyEnsemble d q ℓ ℓ_ks n b_g b_ks
            sInLaw sRLWELaw bkErrLaw kskErrLaw rlweErrLaw f κ) (W κ))
          (fun W κ => distinguishingGame (tfheRlweUniformViewEnsemble d q ℓ ℓ_ks n κ) (W κ))
          WithinDistinguisherControl
          fun κ B =>
            εKey κ (ControlTime.prepareControlProfile kKey sKey cKey dKey B) +
            εLWE κ (ControlTime.samplePrepareControlProfile kLWE sLWE cLWE dLWE B) +
            2 * (evalKeyResidueCount (d κ) (n κ) (ℓ κ) (ℓ_ks κ) : ℝ≥0) *
              ((1 / 2 : ℝ≥0) ^ prec κ) := by
  obtain ⟨kKey, sKey, cKey, dKey, kLWE, sLWE, cLWE, dLWE, hcKey, hdKey, hcLWE, hdLWE, htr⟩ :=
    fourHop_controlWithin_of_circularControlWithin hq hprec hd hn hℓ hℓks hf
  exact ⟨kKey, sKey, cKey, dKey, kLWE, sLWE, cLWE, dLWE, hcKey, hdKey, hcLWE, hdLWE,
    fun {b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw rlweErrLaw εKey εLWE} hKey hLWE =>
      htr (tfheRlweWithKeyEnsemble_eq_map_shiftSecondWord sInLaw sRLWELaw bkErrLaw kskErrLaw
          rlweErrLaw f)
        (fun _ => rfl) (fun _ => rfl)
        (fun κ => RLWE.uniformEnsemble_map_shiftWord d q κ (testPoly (f κ))) hKey hLWE⟩

/-- Asymptotic recovery for joint TFHE evaluation key paired with scalar LWE encryption from
negligible finite-control circular-security (`hKey`, the finite-control form of the novel 2-cycle
`LweCircularSecure` assumption) and binary-secret `WithinModuleLWEControl` bounds (using internal
`prec := id`). -/
theorem tfheLweWithKey_indistinguishable_of_circularControlWithin
    {d q ℓ ℓ_ks n b_g b_ks : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool)}
    {sRLWELaw : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ))}
    {bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)))}
    {kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ)}
    {ctErrLaw : (κ : ℕ) → PMF (ZMod (q κ))}
    {m : (κ : ℕ) → ZMod (q κ)}
    {εKey εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hm : ComputableInPolyTime (fun κ => [(m κ).val]) encUnary (encList encNat))
    (hKey : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (tfheLweKeyRealBaseEnsemble d q ℓ ℓ_ks n b_g b_ks
        sInLaw sRLWELaw bkErrLaw kskErrLaw ctErrLaw κ) (W κ))
      (fun W κ => distinguishingGame (tfheLweKeyHybridBaseEnsemble d q ℓ ℓ_ks n
        sInLaw ctErrLaw κ) (W κ))
      WithinDistinguisherControl εKey)
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (lweSecretLaw ((sInLaw κ).map (binarySecret (q κ))))
        (lweErrorLaw (ctErrLaw κ)) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) n (fun _ => 1) q) εLWE)
    (hnegKey : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εKey κ B)
    (hnegLWE : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εLWE κ B) :
    ComputationallyIndistinguishable
      (tfheLweWithKeyEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw ctErrLaw m)
      (tfheLweUniformViewEnsemble d q ℓ ℓ_ks n) := by
  obtain ⟨kKey, sKey, cKey, dKey, kLWE, sLWE, cLWE, dLWE, _, _, _, _, htr⟩ :=
    tfheLweWithKey_controlWithin_of_circularControlWithin hq
      (ComputableInPolyTime.id' (encIn := encUnary)) hd hn hℓ hℓks hm
  refine indistinguishable_of_controlWithin (htr hKey hLWE) fun B hB =>
    ((hnegKey _ ?_).add (hnegLWE _ ?_)).add ?_
  · exact ControlTime.polynomiallyBounded_prepareSteps hB
  · exact ControlTime.polynomiallyBounded_samplePrepareSteps hB
  · exact negligible_two_mul_evalKeyResidueCount_inv_two_pow hd hn hℓ hℓks

/-- Asymptotic recovery for joint TFHE evaluation key paired with fresh RLWE test-polynomial
accumulators from negligible finite-control circular-security (`hKey`, the finite-control form of
the novel 2-cycle `RlweCircularSecure` assumption) and rank-`1` `WithinModuleLWEControl` bounds
(using internal `prec := id`). -/
theorem tfheRlweWithKey_indistinguishable_of_circularControlWithin
    {d q ℓ ℓ_ks n b_g b_ks : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool)}
    {sRLWELaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)))}
    {kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ)}
    {rlweErrLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {f : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)}
    {εKey εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hf : ComputableInPolyTime (fun κ => coeffResidues (testPoly (f κ))) encUnary
      (encList encNat))
    (hKey : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (tfheRlweKeyRealBaseEnsemble d q ℓ ℓ_ks n b_g b_ks
        sInLaw sRLWELaw bkErrLaw kskErrLaw rlweErrLaw κ) (W κ))
      (fun W κ => distinguishingGame (tfheRlweKeyHybridBaseEnsemble d q ℓ ℓ_ks n
        sRLWELaw rlweErrLaw κ) (W κ))
      WithinDistinguisherControl εKey)
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (sRLWELaw κ) (rlweErrLaw κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) εLWE)
    (hnegKey : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εKey κ B)
    (hnegLWE : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εLWE κ B) :
    ComputationallyIndistinguishable
      (tfheRlweWithKeyEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw
        rlweErrLaw f)
      (tfheRlweUniformViewEnsemble d q ℓ ℓ_ks n) := by
  obtain ⟨kKey, sKey, cKey, dKey, kLWE, sLWE, cLWE, dLWE, _, _, _, _, htr⟩ :=
    tfheRlweWithKey_controlWithin_of_circularControlWithin hq
      (ComputableInPolyTime.id' (encIn := encUnary)) hd hn hℓ hℓks hf
  refine indistinguishable_of_controlWithin (htr hKey hLWE) fun B hB =>
    ((hnegKey _ ?_).add (hnegLWE _ ?_)).add ?_
  · exact ControlTime.polynomiallyBounded_prepareSteps hB
  · exact ControlTime.polynomiallyBounded_samplePrepareSteps hB
  · exact negligible_two_mul_evalKeyResidueCount_inv_two_pow hd hn hℓ hℓks

private theorem fourHop_indistinguishable_of_circularSecure
    {mDim dDim nDim d q ℓ ℓ_ks n : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {sLaw : (κ : ℕ) → PMF (Fin (dDim κ) → Fin (nDim κ) → ZMod (q κ))}
    {eLaw : (κ : ℕ) → PMF (Fin (mDim κ) → Fin (nDim κ) → ZMod (q κ))}
    {keyRealBase keyHybridBase realView unifView : ℕ → PMF (List Bool)}
    {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat))
    (hReal : ∀ κ, realView κ = (keyRealBase κ).map (shiftSecondWord (q κ) (mCoeffs κ)))
    (hHybrid : ∀ κ, keyHybridBase κ =
      (uniformTFHEEvalKeyLaw (d κ) (n κ) (q κ) (ℓ κ) (ℓ_ks κ)).bind fun ek =>
        (ModuleLWE.realEnsemble mDim dDim nDim q sLaw eLaw κ).map fun w => encodeEvalAndWord ek w)
    (hUnif : ∀ κ, unifView κ =
      (uniformTFHEEvalKeyLaw (d κ) (n κ) (q κ) (ℓ κ) (ℓ_ks κ)).bind fun ek =>
        (ModuleLWE.uniformEnsemble mDim dDim nDim q κ).map fun w => encodeEvalAndWord ek w)
    (hmUnifShift : ∀ κ, (ModuleLWE.uniformEnsemble mDim dDim nDim q κ).map
      (shiftWord (q κ) (mCoeffs κ)) = ModuleLWE.uniformEnsemble mDim dDim nDim q κ)
    (hcirc : ComputationallyIndistinguishable keyRealBase keyHybridBase)
    (hLWE : DecisionModuleLWEWith mDim dDim nDim q sLaw eLaw) :
    ComputationallyIndistinguishable realView unifView := by
  rw [decisionModuleLWEWith_iff_encoded] at hLWE
  intro W hW
  have h1 := hcirc (secondShiftWordDistinguisher q mCoeffs W)
    (isPPT_secondShiftWordDistinguisher hq hm hW)
  have h2 := hLWE
    (evalShiftDistinguisher
      (fun κ => sampleApproxEvalKeyWord (q κ) κ (d κ) (n κ) (ℓ κ) (ℓ_ks κ)) q mCoeffs W)
    (isPPT_evalShiftDistinguisher
      (isPPTOn_sampleApproxEvalKeyWord hq (ComputableInPolyTime.id' (encIn := encUnary)) hd hn hℓ
        hℓks) hq hm hW)
  have h3 := negligible_two_mul_evalKeyResidueCount_inv_two_pow hd hn hℓ hℓks
  refine negligible_of_le ((h1.add h2).add h3) fun κ => ?_
  exact fourHop_evalKey_advantage_le (d := d κ) (n := n κ) (q := q κ) (ℓ := ℓ κ)
    (ℓ_ks := ℓ_ks κ) (prec := κ) (mCoeffs κ) (keyRealBase κ) (keyHybridBase κ)
    (ModuleLWE.realEnsemble mDim dDim nDim q sLaw eLaw κ)
    (ModuleLWE.uniformEnsemble mDim dDim nDim q κ) (realView κ) (unifView κ)
    (hReal κ) (hHybrid κ) (hUnif κ) (hmUnifShift κ) (W κ)

/-- Asymptotic joint confidentiality step for TFHE scalar LWE ciphertexts under the novel
`LweCircularSecure` assumption and binary-secret rank-`n`, degree-`1` `DecisionModuleLWEWith`. -/
theorem tfheLweWithKey_indistinguishable_of_lweCircularSecure {d q ℓ ℓ_ks n b_g b_ks : ℕ → ℕ}
    [∀ κ, NeZero (q κ)]
    {sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool)}
    {sRLWELaw : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ))}
    {bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)))}
    {kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ)}
    {ctErrLaw : (κ : ℕ) → PMF (ZMod (q κ))}
    {m : (κ : ℕ) → ZMod (q κ)}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hm : ComputableInPolyTime (fun κ => [(m κ).val]) encUnary (encList encNat))
    (hcirc : LweCircularSecure d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw ctErrLaw)
    (hLWE : DecisionModuleLWEWith (fun _ => 1) n (fun _ => 1) q
      (fun κ => lweSecretLaw ((sInLaw κ).map (binarySecret (q κ))))
      (fun κ => lweErrorLaw (ctErrLaw κ))) :
    ComputationallyIndistinguishable
      (tfheLweWithKeyEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw ctErrLaw m)
      (tfheLweUniformViewEnsemble d q ℓ ℓ_ks n) :=
  fourHop_indistinguishable_of_circularSecure hq hd hn hℓ hℓks hm
    (tfheLweWithKeyEnsemble_eq_map_shiftSecondWord sInLaw sRLWELaw bkErrLaw kskErrLaw ctErrLaw m)
    (fun _ => rfl) (fun _ => rfl) (moduleLWE_uniformEnsemble_map_shiftWord_lwe m) hcirc hLWE

/-- Asymptotic joint confidentiality step for TFHE fresh RLWE test-polynomial accumulators under
the novel `RlweCircularSecure` assumption and rank-`1`, degree-`d` `DecisionModuleLWEWith`. -/
theorem tfheRlweWithKey_indistinguishable_of_rlweCircularSecure {d q ℓ ℓ_ks n b_g b_ks : ℕ → ℕ}
    [∀ κ, NeZero (q κ)]
    {sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool)}
    {sRLWELaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)))}
    {kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ)}
    {rlweErrLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {f : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hf : ComputableInPolyTime (fun κ => coeffResidues (testPoly (f κ))) encUnary
      (encList encNat))
    (hcirc : RlweCircularSecure d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw
      rlweErrLaw)
    (hLWE : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q sRLWELaw rlweErrLaw) :
    ComputationallyIndistinguishable
      (tfheRlweWithKeyEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw
        rlweErrLaw f)
      (tfheRlweUniformViewEnsemble d q ℓ ℓ_ks n) :=
  fourHop_indistinguishable_of_circularSecure hq hd hn hℓ hℓks hf
    (tfheRlweWithKeyEnsemble_eq_map_shiftSecondWord sInLaw sRLWELaw bkErrLaw kskErrLaw rlweErrLaw f)
    (fun _ => rfl) (fun _ => rfl)
    (fun κ => RLWE.uniformEnsemble_map_shiftWord d q κ (testPoly (f κ))) hcirc hLWE

/-! ### Concrete PPT Security Break Witnesses -/

/-- `q`-independent word-level PPT distinguisher for zero-dimension LWE (`n = 0`, `q ≥ 2`): checks
whether `body = 0` (separating `0` from `q / 2` for every `2 ≤ q κ` under zero noise). -/
def zeroDimWordDistinguisher : Distinguisher :=
  fun _ word =>
    let p := (Decoder.bits.pair Decoder.nat.list).decode word
    pure (decide (p.2.getD 0 0 = 0))

private theorem computableInPolyTime_decodeSecondHead :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => ((Decoder.bits.pair Decoder.nat.list).decode p.2).2.getD 0 0)
      (encProd encUnary encBits) encNat :=
  ComputableInPolyTime.listGetDWithInput
    ((Decoder.bits.pair Decoder.nat.list).computableInPolyTime.comp
      (ComputableInPolyTime.snd encUnary encBits)).snd'
    (ComputableInPolyTime.const 0) 0

/-- `zeroDimWordDistinguisher` is unconditionally uniform strict PPT. -/
theorem isPPT_zeroDimWordDistinguisher : IsPPT encBool zeroDimWordDistinguisher :=
  ComputableInPolyTime.isPPTOn <|
    ComputableInPolyTime.decide_eq' computableInPolyTime_decodeSecondHead
      (ComputableInPolyTime.const 0)

private theorem zeroDimWordDistinguisher_encodeLWECt {q : ℕ} (κ : ℕ) (ct : LWECiphertext 0 q) :
    zeroDimWordDistinguisher κ (encodeLWECt ct) = pure (decide (ct.body.val = 0)) := by
  unfold zeroDimWordDistinguisher encodeLWECt ModuleLWE.encodeSample
  rw [Decoder.decode_enc]
  dsimp only
  have hhead : (List.ofFn fun c : Fin (1 * 1) =>
      (flattenPolyVec ((lwePairToCtEquiv 0 q).symm ct).2 c).val).getD 0 0 = ct.body.val := by
    simp [lwePairToCtEquiv, flattenPolyVec, List.ofFn_succ, Function.uncurry]
  rw [hhead]

/-- Exact `advantage = 1` PPT break at dimension `n = 0` (`2 ≤ q κ`, zero ciphertext noise)
between `m₀ = 0` and `m₁ = q / 2`. -/
theorem advantage_zeroDimWordDistinguisher_eq_one {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (sLaw : (κ : ℕ) → PMF (Fin 0 → ZMod (q κ))) {κ : ℕ} (hq : 2 ≤ q κ) :
    Game.advantage
      (distinguishingGame
        (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0) (fun _ => 0) κ)
        (zeroDimWordDistinguisher κ))
      (distinguishingGame
        (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0)
          (fun κ => ((q κ / 2 : ℕ) : ZMod (q κ))) κ)
        (zeroDimWordDistinguisher κ)) = 1 := by
  have heval (m : (κ' : ℕ) → ZMod (q κ')) :
      distinguishingGame
          (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0) m κ)
          (zeroDimWordDistinguisher κ) = PMF.pure (decide ((m κ).val = 0)) := by
    unfold distinguishingGame Game.withSetup lweCtEnsemble lweCtLaw
    simp only [pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ => ?_
    have hbody : (shiftLWECt (m κ) (lweEncrypt s a 0)).body = m κ := by
      simp [shiftLWECt, lweEncrypt, dotProduct]
    change ProbComp.eval (zeroDimWordDistinguisher κ (encodeLWECt _)) = _
    rw [zeroDimWordDistinguisher_encodeLWECt, hbody]
    rfl
  rw [heval (fun _ => 0), heval (fun κ => ((q κ / 2 : ℕ) : ZMod (q κ))), ZMod.val_zero,
    ZMod.val_natCast_of_lt (by omega), Game.advantage]
  simp only [Game.succProbability, PMF.pure_apply, decide_true,
    decide_eq_false (show q κ / 2 ≠ 0 by omega)]
  rw [NNReal.nnDist_eq]
  norm_num

/-- At dimension `n = 0` with zero ciphertext noise and `2 ≤ q κ`, scalar TFHE LWE cannot satisfy
asymptotic `ComputationallyIndistinguishable`. -/
theorem not_lweCt_indistinguishable_zeroDim {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (sLaw : (κ : ℕ) → PMF (Fin 0 → ZMod (q κ))) (hq : ∀ κ, 2 ≤ q κ) :
    ¬ ComputationallyIndistinguishable
      (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0) (fun _ => 0))
      (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0)
        (fun κ => ((q κ / 2 : ℕ) : ZMod (q κ)))) := by
  intro hind
  have hneg := hind zeroDimWordDistinguisher isPPT_zeroDimWordDistinguisher
  have h1 : ∀ κ,
      Game.advantage
        (distinguishingGame
          (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0) (fun _ => 0) κ)
          (zeroDimWordDistinguisher κ))
        (distinguishingGame
          (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0)
            (fun κ => ((q κ / 2 : ℕ) : ZMod (q κ))) κ)
          (zeroDimWordDistinguisher κ)) = 1 := fun κ =>
    advantage_zeroDimWordDistinguisher_eq_one sLaw (hq κ)
  simp_rw [h1] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- No `Game.IndistinguishableWithin` bound with `ε κ B < 1` holds at dimension `n = 0` with zero
ciphertext noise and `2 ≤ q κ`. -/
theorem not_lweCt_controlWithin_zeroDim {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (sLaw : (κ : ℕ) → PMF (Fin 0 → ZMod (q κ)))
    {κ : ℕ} (hq : 2 ≤ q κ) {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hε : ∀ B, PolynomiallyBounded B.profile → ε κ B < 1) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0)
          (fun κ => ((q κ / 2 : ℕ) : ZMod (q κ))) κ) (W κ))
      WithinDistinguisherControl ε := by
  intro hind
  obtain ⟨B, hB, hw⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn
    isPPT_zeroDimWordDistinguisher
  have hle := hind κ B zeroDimWordDistinguisher (hw κ)
  rw [advantage_zeroDimWordDistinguisher_eq_one sLaw hq] at hle
  exact not_lt_of_ge hle (hε B hB)

/-- `q`-independent word-level PPT distinguisher for zero-noise binary-secret LWE at `n = 1, q = 2`:
accepts iff `mask 0 = 0 ∧ body = 1`. -/
def zeroMaskZeroNoiseWordDistinguisher : Distinguisher :=
  fun _ word =>
    let p := (Decoder.bits.pair Decoder.nat.list).decode word
    let mat := Decoder.nat.list.list.decode p.1
    pure (decide ((mat.getD 0 []).getD 0 1 = 0) && decide (p.2.getD 0 0 = 1))

/-- `zeroMaskZeroNoiseWordDistinguisher` is unconditionally uniform strict PPT. -/
theorem isPPT_zeroMaskZeroNoiseWordDistinguisher :
    IsPPT encBool zeroMaskZeroNoiseWordDistinguisher := by
  refine ComputableInPolyTime.isPPTOn ?_
  have hmat := Decoder.nat.list.list.computableInPolyTime.comp
    ((Decoder.bits.pair Decoder.nat.list).computableInPolyTime.comp
      (ComputableInPolyTime.snd encUnary encBits)).fst'
  have hent := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput hmat (ComputableInPolyTime.const 0) [])
    (ComputableInPolyTime.const 0) 1
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.decide_eq' hent (ComputableInPolyTime.const 0)).prod
      (ComputableInPolyTime.decide_eq' computableInPolyTime_decodeSecondHead
        (ComputableInPolyTime.const 1)))

private theorem zeroMaskZeroNoiseWordDistinguisher_encodeLWECt (κ : ℕ) (ct : LWECiphertext 1 2) :
    zeroMaskZeroNoiseWordDistinguisher κ (encodeLWECt ct) =
      pure (decide (ct.mask 0 = 0) && decide (ct.body = 1)) := by
  unfold zeroMaskZeroNoiseWordDistinguisher encodeLWECt ModuleLWE.encodeSample
  rw [Decoder.decode_enc]
  dsimp only
  unfold ModuleSIS.encodeMatrix SIS.encodeMatrix
  rw [Decoder.decode_enc]
  have hmat : (((List.ofFn fun r : Fin (1 * 1) =>
      List.ofFn fun c : Fin (1 * 1) =>
        (expandModuleMatrix ((lwePairToCtEquiv 1 2).symm ct).1 r c).val).getD 0 []).getD 0 1) =
      (ct.mask 0).val := by
    simp [lwePairToCtEquiv, expandModuleMatrix, rotMatrix, List.ofFn_succ, Fin.eq_zero]
  have hbody : (List.ofFn fun c : Fin (1 * 1) =>
      (flattenPolyVec ((lwePairToCtEquiv 1 2).symm ct).2 c).val).getD 0 0 = ct.body.val := by
    simp [lwePairToCtEquiv, flattenPolyVec, List.ofFn_succ, Function.uncurry]
  rw [hmat, hbody]
  refine congrArg pure (congrArg₂ (· && ·) ?_ ?_)
  · exact (by decide : ∀ x : ZMod 2, decide (x.val = 0) = decide (x = 0)) (ct.mask 0)
  · exact (by decide : ∀ y : ZMod 2, decide (y.val = 1) = decide (y = 1)) ct.body

/-- Exact `advantage = 1 / 2` PPT distinguishing break at `n = 1, q = 2` with uniform binary
secret `uniformBinarySecretLaw 1 2` and zero noise, distinguishing `m₀ = 0` from `m₁ = 1`. -/
theorem advantage_zeroMaskZeroNoiseWordDistinguisher_eq_half (κ : ℕ) :
    Game.advantage
      (distinguishingGame
        (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
          (fun _ => PMF.pure 0) (fun _ => 0) κ)
        (zeroMaskZeroNoiseWordDistinguisher κ))
      (distinguishingGame
        (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
          (fun _ => PMF.pure 0) (fun _ => 1) κ)
        (zeroMaskZeroNoiseWordDistinguisher κ)) = 1 / 2 := by
  let D := zeroMaskZeroNoiseWordDistinguisher κ
  have h0_eq :
      distinguishingGame
          (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
            (fun _ => PMF.pure 0) (fun _ => 0) κ) D = PMF.pure false := by
    unfold distinguishingGame Game.withSetup lweCtEnsemble lweCtLaw
    simp only [pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ => ?_
    change ProbComp.eval (zeroMaskZeroNoiseWordDistinguisher κ (encodeLWECt _)) = PMF.pure false
    rw [zeroMaskZeroNoiseWordDistinguisher_encodeLWECt]
    simp only [shiftLWECt, lweEncrypt, add_zero]
    by_cases hm : a 0 = 0 <;> simp [dotProduct, hm]
  have h1_succ :
      (distinguishingGame
          (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
            (fun _ => PMF.pure 0) (fun _ => 1) κ) D).succProbability = 1 / 2 := by
    unfold distinguishingGame Game.withSetup Game.succProbability lweCtEnsemble lweCtLaw
    simp only [pmf_norm, PMF.bind_apply]
    have hinner (s : Fin 1 → ZMod 2) :
        (∑' a : Fin 1 → ZMod 2, (PMF.uniformOfFintype (Fin 1 → ZMod 2)) a *
          (ProbComp.eval (D (encodeLWECt (shiftLWECt 1 (lweEncrypt s a 0))))) true) =
          (1 / 2 : ENNReal) := by
      have hev (a : Fin 1 → ZMod 2) :
          (ProbComp.eval (zeroMaskZeroNoiseWordDistinguisher κ
            (encodeLWECt (shiftLWECt 1 (lweEncrypt s a 0))))) true =
            if a = 0 then 1 else 0 := by
        rw [zeroMaskZeroNoiseWordDistinguisher_encodeLWECt]
        by_cases ha : a = 0
        · simp [ha, shiftLWECt, lweEncrypt, dotProduct]
        · have ha0 : a 0 ≠ 0 := fun h0 => ha (funext fun i => by fin_cases i; exact h0)
          simp [ha, ha0, shiftLWECt, lweEncrypt]
      simp_rw [D, hev, tsum_fintype, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, PMF.uniformOfFintype_apply, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]
      norm_num
    simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [show (1 / 2 : ENNReal) = ((1 / 2 : ℝ≥0) : ENNReal) by norm_num, ENNReal.toNNReal_coe]
  have h0_succ :
      (distinguishingGame
          (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
            (fun _ => PMF.pure 0) (fun _ => 0) κ) D).succProbability = 0 := by
    rw [h0_eq]; simp [Game.succProbability]
  rw [Game.advantage, h0_succ, h1_succ, NNReal.nnDist_eq]
  norm_num

/-- At `n = 1, q = 2`, uniform binary secret, and zero noise, scalar TFHE LWE cannot satisfy
asymptotic `ComputationallyIndistinguishable`. -/
theorem not_lweCt_indistinguishable_zeroNoiseBinary :
    ¬ ComputationallyIndistinguishable
      (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
        (fun _ => PMF.pure 0) (fun _ => 0))
      (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
        (fun _ => PMF.pure 0) (fun _ => 1)) := by
  intro hind
  have hneg := hind zeroMaskZeroNoiseWordDistinguisher isPPT_zeroMaskZeroNoiseWordDistinguisher
  simp_rw [advantage_zeroMaskZeroNoiseWordDistinguisher_eq_half] at hneg
  exact not_negligible_const (by norm_num) hneg

/-- No `Game.IndistinguishableWithin` bound with `ε κ B < 1 / 2` holds at `n = 1, q = 2`, uniform
binary secret, and zero noise. -/
theorem not_lweCt_controlWithin_zeroNoiseBinary {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    {κ : ℕ} (hε : ∀ B, PolynomiallyBounded B.profile → ε κ B < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
          (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
          (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ))
      WithinDistinguisherControl ε := by
  intro hind
  obtain ⟨B, hB, hw⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn
    isPPT_zeroMaskZeroNoiseWordDistinguisher
  have hle := hind κ B zeroMaskZeroNoiseWordDistinguisher (hw κ)
  rw [advantage_zeroMaskZeroNoiseWordDistinguisher_eq_half κ] at hle
  exact not_lt_of_ge hle (hε B hB)

end Cslib.Crypto.RLWE.TFHE
