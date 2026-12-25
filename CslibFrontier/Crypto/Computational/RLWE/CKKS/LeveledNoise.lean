/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games and Sub-Gaussian Tails for Leveled CKKS Circuits

Probabilistic approximate decoding-error companion to
`CslibFrontier.Crypto.Computational.RLWE.CKKS`, defining active-support `Finset` extractors, the
evaluation-key law, the leveled-circuit decoding-error game, a four-source tail union bound, an
independent sub-Gaussian specialization, and exact `= 1` noise-shift failure sharpness for leveled
`CKKS.Circuit` evaluation (background: [CheonKimKimSong2017], [Hoeffding1963], [Vershynin2018]):

1. **Exact active-support `Finset` scoping** (`Circuit.usedRelinLevels`, `Circuit.usedRotLevels`,
   `Circuit.usedInputs`): extracts the exact finite sets of relinearization levels, rotation levels,
   and `(level, index)` input leaves actually referenced by a circuit `c : Circuit m ℓ_out`,
   eliminating dead keys, dead inputs, and phantom tail terms.
2. **Evaluation-key law and decoding-error game** (`ckksCircuitEvalKeyLaw`,
   `ckksCircuitErrorGame`): samples an integer RLWE secret `s_key`, active relinearization keys on
   `c.usedRelinLevels` and active rotation keys on `c.usedRotLevels` via `Probability.PMF.pi` and
   `kskLaw` (padding inactive levels with noiseless `kskEncrypt`), and fresh encrypted inputs on
   `c.usedInputs` with uniform masks and sampled integer errors (padding inactive `(ℓ, idx)` with
   noiseless zero encryption); evaluates `c.evalCt`, decrypts at `ℓ_out`, and checks whether any
   slot exceeds `ε_target` from `expected r`.
3. **Four-source union bound and sub-Gaussian specialization**
   (`succProbability_ckksCircuitErrorGame_le`,
   `succProbability_ckksCircuitErrorGame_le_of_subgaussian`): bounds failure probability by
   `(if c.usedRelinLevels.Nonempty then δ_s else 0) + ∑ ℓ : c.usedRelinLevels, P.ksLen ℓ * δ_rlk ℓ +
   ∑ ℓ : c.usedRotLevels, P.ksLen ℓ * δ_rot ℓ + ∑ p : c.usedInputs, δ_in p` via
   `RLWE.toOuterMeasure_pi_kskLaw_bind_le`, `Probability.PMF.toOuterMeasure_pi_exists_le`, and
   `CKKS.approx_eval_error_le`; specializes all four error sources to independent sub-Gaussian
   coordinate laws via `RLWE.toOuterMeasure_polyOfCoeffLaw_le`.
4. **Exact `= 1` noise-shift failure sharpness**
   (`succProbability_ckksCircuitErrorGame_noiseShift_eq_one`): shifting active input errors by
   constant-term integer noise `(k p) • 1` shifts the encoded plaintext slotwise by
   `(k p : ℂ) / P.Δ p.1.1` (exact via `encode hm Δ (z + k / Δ) = encode hm Δ z + k • 1`), forcing
   `succProbability = 1` whenever some slot `r₀` deviates beyond `ε_target + c.errorBound / P.Δ`
   from `expected r₀` (witnessing genuine noise-overflow failure at the true circuit output
   `expected = c.evalPlain hm inputs` when `k ≠ 0`, and recovering target-mismatch at `k = 0`).

## Scope

* **Active `Finset` scoping:** `ckksCircuitEvalKeyLaw` samples only `c.usedRelinLevels` and
  `c.usedRotLevels`, filling inactive levels deterministically with noiseless `kskEncrypt ... 0 0`;
  `ckksCircuitErrorGame` samples only `c.usedInputs`, filling inactive `(ℓ, idx)` deterministically
  with noiseless `encrypt (castPoly s_key) 0 (encode hm (P.Δ ℓ) 0) 0`. Magnitude bounds `hinMag`
  are required only on active inputs `p : c.usedInputs`, and `0 ≤ P.freshBound` is derived
  automatically from `c.usedInputs.Nonempty`.
* **Parameter record and multiplicative-depth-0 sharpness:** both `ckksCircuitEvalKeyLaw` and
  `ckksCircuitErrorGame` are `noncomputable` and take `P : LeveledParams m` as required by
  `Circuit.evalCt`; the game bodies read only the structural/runtime fields (`q`, `Δ`, `b`,
  `ksLen`), while `secretBound`, `kskBound`, and `freshBound` appear only in the tail theorems.
  Because `P.secretBound` enters `Circuit.errorBound` only at `.mulRescale` nodes, the secret-norm
  hypotheses (`hs`, `hsub_s`) and the secret tail term are gated on `c.usedRelinLevels.Nonempty`:
  for multiplicative-depth-0 circuits (`c.usedRelinLevels = ∅`), `secretLaw` is completely
  arbitrary and contributes `0` to the failure bound.
* **Worst-case error propagation with probabilistic tails:** randomness across active keys, input
  masks, and input errors is independent conditional on `s_key`. All bounds feed entrywise `ℓ_∞`
  tail events into the deterministic `CKKS.approx_eval_error_le` envelope; variance-based noise
  propagation, computational security (see `CKKS.LeveledINDCPAD`), and runtime certificates are out
  of scope.
* **Zero-proxy convention:** `succProbability_ckksCircuitErrorGame_le_of_subgaussian` imposes no
  positivity guard on `(σ_s, σ_rlk, σ_rot, σ_in : ℝ≥0)`. At `σ = 0`, Lean's division gives
  `-B ^ 2 / 0 = 0`, yielding the valid trivial per-coordinate tail `2 * exp 0 = 2`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.Circuit.usedRelinLevels`: exact finite set of relinearization levels
  accessed by a leveled `CKKS.Circuit`.
* `Cslib.Crypto.RLWE.CKKS.Circuit.usedRotLevels`: exact finite set of rotation levels accessed by a
  leveled `CKKS.Circuit`.
* `Cslib.Crypto.RLWE.CKKS.Circuit.usedInputs`: exact finite set of `(level, index)` input leaves
  referenced by a leveled `CKKS.Circuit`.
* `Cslib.Crypto.RLWE.CKKS.ckksCircuitEvalKeyLaw`: active-level evaluation-key sampling law
  `(rlk, rotk)` for a `CKKS.Circuit`, extending inactive levels with noiseless `kskEncrypt`.
* `Cslib.Crypto.RLWE.CKKS.ckksCircuitErrorGame`: probabilistic approximate decoding-error game for
  leveled `CKKS.Circuit` evaluation.

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksCircuitErrorGame_le`: four-source tail union bound on
  `ckksCircuitErrorGame` scoped to `c.usedRelinLevels`, `c.usedRotLevels`, and `c.usedInputs`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksCircuitErrorGame_le_of_subgaussian`: independent
  sub-Gaussian specialization of `succProbability_ckksCircuitErrorGame_le` across secret (when
  `c.usedRelinLevels.Nonempty`), active relinearization-key errors, active rotation-key errors, and
  active input errors.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksCircuitErrorGame_noiseShift_eq_one`: exact `= 1`
  failure of `ckksCircuitErrorGame` under constant-term integer input-noise shifts `(k p) • 1`
  (witnessing genuine noise-overflow failure at the true circuit output when `k ≠ 0`).

## References

Background references only.

* [Jung Hee Cheon, Andrey Kim, Miran Kim, and Yongsoo Song, *Homomorphic Encryption for Arithmetic
  of Approximate Numbers*, Advances in Cryptology -- ASIACRYPT 2017, Lecture Notes in Computer
  Science, vol. 10624, pp. 409--437, Springer, 2017][CheonKimKimSong2017].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Active-Support Extractors, Key Law, and Decoding-Error Game -/

/-- Exact finite set of relinearization levels `ℓ + 1` accessed by `mulRescale` nodes of `c`. -/
@[expose] def Circuit.usedRelinLevels {m : ℕ} : {ℓ : ℕ} → Circuit m ℓ → Finset ℕ
  | _, .input _ _ => ∅
  | _, .add c₁ c₂ => c₁.usedRelinLevels ∪ c₂.usedRelinLevels
  | ℓ, .mulRescale c₁ c₂ => insert (ℓ + 1) (c₁.usedRelinLevels ∪ c₂.usedRelinLevels)
  | _, .rotate c => c.usedRelinLevels

/-- Exact finite set of rotation levels `ℓ` accessed by `rotate` nodes of `c`. -/
@[expose] def Circuit.usedRotLevels {m : ℕ} : {ℓ : ℕ} → Circuit m ℓ → Finset ℕ
  | _, .input _ _ => ∅
  | _, .add c₁ c₂ => c₁.usedRotLevels ∪ c₂.usedRotLevels
  | _, .mulRescale c₁ c₂ => c₁.usedRotLevels ∪ c₂.usedRotLevels
  | ℓ, .rotate c => insert ℓ c.usedRotLevels

/-- Exact finite set of `(level, index)` input leaves referenced by `c`. -/
@[expose] def Circuit.usedInputs {m : ℕ} : {ℓ : ℕ} → Circuit m ℓ → Finset (ℕ × ℕ)
  | _, .input ℓ idx => {(ℓ, idx)}
  | _, .add c₁ c₂ => c₁.usedInputs ∪ c₂.usedInputs
  | _, .mulRescale c₁ c₂ => c₁.usedInputs ∪ c₂.usedInputs
  | _, .rotate c => c.usedInputs

/-- Active-level evaluation-key sampling law for a leveled `CKKS.Circuit`: samples relinearization
keys only on `c.usedRelinLevels` and rotation keys only on `c.usedRotLevels` via
`Probability.PMF.pi` and `kskLaw`, padding inactive levels deterministically with noiseless
`kskEncrypt`. -/
@[expose] noncomputable def ckksCircuitEvalKeyLaw {m ℓ_out : ℕ} (P : LeveledParams m)
    (c : Circuit m ℓ_out) (s_key : Negacyclic ℤ (2 ^ m))
    (rlkErrLaw : c.usedRelinLevels → PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : c.usedRotLevels → PMF (Negacyclic ℤ (2 ^ m))) :
    PMF (((k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) ×
      ((k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))) :=
  let _ : ∀ k : ℕ, NeZero (P.q k) := fun k => ⟨(P.q_pos k).ne'⟩
  do
    let rlkAct ← Probability.PMF.pi fun k : c.usedRelinLevels =>
      let sk : Negacyclic (ZMod (P.q k.val)) (2 ^ m) := castPoly s_key
      kskLaw (P.ksLen k.val) P.b ((rlkErrLaw k).map (castPoly (q := P.q k.val))) sk (sk ^ 2)
    let rotAct ← Probability.PMF.pi fun k : c.usedRotLevels =>
      let sk : Negacyclic (ZMod (P.q k.val)) (2 ^ m) := castPoly s_key
      kskLaw (P.ksLen k.val) P.b ((rotErrLaw k).map (castPoly (q := P.q k.val))) sk
        (galoisAutomorph 5 odd_five sk)
    let rlk (k : ℕ) : KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k) :=
      if hk : k ∈ c.usedRelinLevels then rlkAct ⟨k, hk⟩
      else kskEncrypt P.b (castPoly (q := P.q k) s_key) ((castPoly (q := P.q k) s_key) ^ 2) 0 0
    let rotk (k : ℕ) : KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k) :=
      if hk : k ∈ c.usedRotLevels then rotAct ⟨k, hk⟩
      else kskEncrypt P.b (castPoly (q := P.q k) s_key)
        (galoisAutomorph 5 odd_five (castPoly (q := P.q k) s_key)) 0 0
    pure (rlk, rotk)

open Classical in
/-- Probabilistic approximate decoding-error game for leveled `CKKS.Circuit` evaluation: samples
integer secret `s_key`, active evaluation keys `(rlk, rotk)` from `ckksCircuitEvalKeyLaw`, and
fresh encrypted input ciphertexts on `c.usedInputs` with uniform masks and sampled integer errors
(padding inactive `(ℓ, idx)` with noiseless zero encryption); evaluates `c.evalCt`, decrypts at
level `ℓ_out`, and returns `true` iff some slot exceeds `ε_target` from `expected r`. -/
@[expose] noncomputable def ckksCircuitErrorGame {m ℓ_out : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (c : Circuit m ℓ_out) (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : c.usedRelinLevels → PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : c.usedRotLevels → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw : c.usedInputs → PMF (Negacyclic ℤ (2 ^ m)))
    (inputs : (ℓ : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ)
    (expected : Fin (2 ^ m / 2) → ℂ) (ε_target : ℝ) : Game :=
  let _ : ∀ k : ℕ, NeZero (P.q k) := fun k => ⟨(P.q_pos k).ne'⟩
  do
    let s_key ← secretLaw
    let keys ← ckksCircuitEvalKeyLaw P c s_key rlkErrLaw rotErrLaw
    let inCtAct ← Probability.PMF.pi fun p : c.usedInputs => do
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q p.val.1)) (2 ^ m))
      let e ← inErrLaw p
      pure (encrypt (castPoly (q := P.q p.val.1) s_key) a
        (encode hm (P.Δ p.val.1) (inputs p.val.1 p.val.2)) e)
    let inCt (ℓ idx : ℕ) : Ciphertext (2 ^ m) (P.q ℓ) :=
      if hp : (ℓ, idx) ∈ c.usedInputs then inCtAct ⟨(ℓ, idx), hp⟩
      else encrypt (castPoly (q := P.q ℓ) s_key) 0 (encode hm (P.Δ ℓ) 0) 0
    let ct := c.evalCt P keys.1 keys.2 inCt
    pure (decide (∃ r : Fin (2 ^ m / 2),
      ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ_out)
        (castPoly (q := P.q ℓ_out) s_key) ct r - expected r‖))

/-! ### 2. Shared Structural and Outer-Measure Helpers -/

private theorem usedInputs_nonempty {m : ℕ} : ∀ {ℓ : ℕ} (c : Circuit m ℓ), c.usedInputs.Nonempty
  | _, .input ℓ idx => ⟨(ℓ, idx), Finset.mem_singleton_self _⟩
  | _, .add c₁ _ => (usedInputs_nonempty c₁).mono Finset.subset_union_left
  | _, .mulRescale c₁ _ => (usedInputs_nonempty c₁).mono Finset.subset_union_left
  | _, .rotate c => usedInputs_nonempty c

private theorem circuit_congr_used_and_secretBound {m : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (B : ℕ) (rlk rotk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (inCt : (ℓ : ℕ) → ℕ → Ciphertext (2 ^ m) (P.q ℓ))
    {inputs₁ inputs₂ : (ℓ : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ} {inMag₁ inMag₂ : ℕ → ℕ → ℝ} :
    ∀ {ℓ : ℕ} (c : Circuit m ℓ),
      (∀ p ∈ c.usedInputs, inputs₁ p.1 p.2 = inputs₂ p.1 p.2) →
      (∀ p ∈ c.usedInputs, inMag₁ p.1 p.2 = inMag₂ p.1 p.2) →
      (c.usedRelinLevels.Nonempty → B = P.secretBound) →
      c.evalPlain hm inputs₁ = c.evalPlain hm inputs₂ ∧
      c.plainBound inMag₁ = c.plainBound inMag₂ ∧
      c.evalCt { P with secretBound := B } rlk rotk inCt = c.evalCt P rlk rotk inCt ∧
      c.errorBound { P with secretBound := B } inMag₁ = c.errorBound P inMag₂
  | _, .input ℓ idx, hi, hm', _ =>
      ⟨hi (ℓ, idx) (Finset.mem_singleton_self _), hm' (ℓ, idx) (Finset.mem_singleton_self _),
        rfl, rfl⟩
  | _, .add c₁ c₂, hi, hm', hB => by
      have h₁ := circuit_congr_used_and_secretBound hm P B rlk rotk inCt c₁
        (fun p hp => hi p (Finset.mem_union_left _ hp))
        (fun p hp => hm' p (Finset.mem_union_left _ hp))
        (fun hne => hB (hne.mono Finset.subset_union_left))
      have h₂ := circuit_congr_used_and_secretBound hm P B rlk rotk inCt c₂
        (fun p hp => hi p (Finset.mem_union_right _ hp))
        (fun p hp => hm' p (Finset.mem_union_right _ hp))
        (fun hne => hB (hne.mono Finset.subset_union_right))
      refine ⟨funext fun _ => by simp only [Circuit.evalPlain, h₁.1, h₂.1], ?_⟩
      simp only [Circuit.plainBound, Circuit.evalCt, Circuit.errorBound,
        h₁.2.1, h₁.2.2.1, h₁.2.2.2, h₂.2.1, h₂.2.2.1, h₂.2.2.2, and_self]
  | _, .mulRescale c₁ c₂, hi, hm', hB => by
      have hBeq : B = P.secretBound := hB (Finset.insert_nonempty _ _)
      have h₁ := circuit_congr_used_and_secretBound hm P B rlk rotk inCt c₁
        (fun p hp => hi p (Finset.mem_union_left _ hp))
        (fun p hp => hm' p (Finset.mem_union_left _ hp)) (fun _ => hBeq)
      have h₂ := circuit_congr_used_and_secretBound hm P B rlk rotk inCt c₂
        (fun p hp => hi p (Finset.mem_union_right _ hp))
        (fun p hp => hm' p (Finset.mem_union_right _ hp)) (fun _ => hBeq)
      refine ⟨funext fun _ => by simp only [Circuit.evalPlain, h₁.1, h₂.1], ?_⟩
      simp only [Circuit.plainBound, Circuit.evalCt, mulRescale, Circuit.errorBound, mulRescaleErr,
        rescaleNoise, h₁.2.1, h₁.2.2.1, h₁.2.2.2, h₂.2.1, h₂.2.2.1, h₂.2.2.2]
      simp only [hBeq, and_self]
  | _, .rotate c, hi, hm', hB => by
      have hc := circuit_congr_used_and_secretBound hm P B rlk rotk inCt c hi hm' hB
      refine ⟨funext fun _ => by simp only [Circuit.evalPlain, hc.1], ?_⟩
      simp only [Circuit.plainBound, Circuit.evalCt, Circuit.errorBound,
        hc.2.1, hc.2.2.1, hc.2.2.2, and_self]

open Classical in
private theorem toOuterMeasure_ckksCircuitErrorGame_le {m ℓ_out : ℕ} (hm : 1 ≤ m)
    (P : LeveledParams m) (c : Circuit m ℓ_out) (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : c.usedRelinLevels → PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : c.usedRotLevels → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw : c.usedInputs → PMF (Negacyclic ℤ (2 ^ m)))
    (inputs : (ℓ : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ)
    (expected : Fin (2 ^ m / 2) → ℂ) (ε_target : ℝ)
    (badIn : c.usedInputs → Set (Negacyclic ℤ (2 ^ m))) (ev : Set Bool)
    (δ_s : ℝ≥0) (δ_rlk : c.usedRelinLevels → ℝ≥0) (δ_rot : c.usedRotLevels → ℝ≥0)
    (δ_in : c.usedInputs → ℝ≥0)
    (hs : c.usedRelinLevels.Nonempty →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hrlk : ∀ k, (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rlk k)
    (hrot : ∀ k, (rotErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rot k)
    (hin : ∀ p, (inErrLaw p).toOuterMeasure (badIn p) ≤ δ_in p)
    (hgood : ∀ s_key rlk rotk inCt,
      ({ P with secretBound := if c.usedRelinLevels.Nonempty then P.secretBound
          else Finset.univ.sup fun i => (s_key.coeffs i).natAbs }).ValidKeys s_key rlk rotk →
      (∀ p : c.usedInputs, ∃ e, (inCt p.val.1 p.val.2).phase (castPoly (q := P.q p.val.1) s_key) =
        castPoly (q := P.q p.val.1) (encode hm (P.Δ p.val.1) (inputs p.val.1 p.val.2) + e) ∧
        e ∉ badIn p) →
      (∀ ℓ idx, (ℓ, idx) ∉ c.usedInputs →
        inCt ℓ idx = encrypt (castPoly (q := P.q ℓ) s_key) 0 (encode hm (P.Δ ℓ) 0) 0) →
      decide (∃ r : Fin (2 ^ m / 2),
        ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ_out)
          (castPoly (q := P.q ℓ_out) s_key) (c.evalCt P rlk rotk inCt) r - expected r‖) ∉ ev) :
    (ckksCircuitErrorGame hm P c secretLaw rlkErrLaw rotErrLaw inErrLaw inputs expected
      ε_target).toOuterMeasure ev ≤
      (((if c.usedRelinLevels.Nonempty then δ_s else 0) +
        (∑ k : c.usedRelinLevels, (P.ksLen k.val : ℝ≥0) * δ_rlk k) +
        (∑ k : c.usedRotLevels, (P.ksLen k.val : ℝ≥0) * δ_rot k) +
        (∑ p : c.usedInputs, δ_in p) : ℝ≥0) : ℝ≥0∞) := by
  let _ : ∀ k : ℕ, NeZero (P.q k) := fun k => ⟨(P.q_pos k).ne'⟩
  simp only [ckksCircuitErrorGame, ckksCircuitEvalKeyLaw, pmf_norm, ENNReal.coe_add]
  let badS : Set (Negacyclic ℤ (2 ^ m)) :=
    if c.usedRelinLevels.Nonempty then {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)}
    else ∅
  refine (Probability.PMF.toOuterMeasure_bind_le_add secretLaw _ badS ev
    (((∑ k : c.usedRelinLevels, (P.ksLen k.val : ℝ≥0) * δ_rlk k) +
      ((∑ k : c.usedRotLevels, (P.ksLen k.val : ℝ≥0) * δ_rot k) +
        ∑ p : c.usedInputs, δ_in p) : ℝ≥0) : ℝ≥0∞)
    fun s_key _ hs_ok => ?_).trans ((add_le_add
      (if hrel : c.usedRelinLevels.Nonempty then by
        simpa only [badS, ite_eq_left hrel] using hs hrel
      else by simp [badS, hrel] :
        secretLaw.toOuterMeasure badS ≤
          ((if c.usedRelinLevels.Nonempty then δ_s else 0 : ℝ≥0) : ℝ≥0∞))
      le_rfl).trans_eq (by simp only [ENNReal.coe_add, add_assoc]))
  refine toOuterMeasure_pi_kskLaw_bind_le P.b P.kskBound rlkErrLaw _ _ δ_rlk hrlk ev _
    fun rlkAct hrlk_ok => ?_
  refine toOuterMeasure_pi_kskLaw_bind_le P.b P.kskBound rotErrLaw _ _ δ_rot hrot ev _
    fun rotAct hrot_ok => ?_
  let badCt (p : c.usedInputs) : Set (Ciphertext (2 ^ m) (P.q p.val.1)) :=
    {ct | ¬ ∃ e, ct.phase (castPoly (q := P.q p.val.1) s_key) =
      castPoly (q := P.q p.val.1) (encode hm (P.Δ p.val.1) (inputs p.val.1 p.val.2) + e) ∧
      e ∉ badIn p}
  refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ {f | ¬ ∀ p, f p ∉ badCt p} ev 0
    fun inCtAct _ hin_ok => ?_).trans ?_
  · rw [PMF.toOuterMeasure_pure_apply]
    refine (ite_eq_right ?_).le
    refine hgood s_key _ _ _
      ⟨⟨fun i => if hrel : c.usedRelinLevels.Nonempty then by
            simp only [badS, ite_eq_left hrel, Set.mem_ofPred_eq, not_not] at hs_ok ⊢
            exact hs_ok i
          else by
            simpa only [ite_eq_right hrel, Int.abs_eq_natAbs] using
              Int.ofNat_le.mpr (Finset.le_sup (f := fun j => (s_key.coeffs j).natAbs)
                (Finset.mem_univ i)),
        fun k => by
          by_cases hk : k ∈ c.usedRelinLevels
          · simpa only [dite_eq_left hk] using hrlk_ok ⟨k, hk⟩
          · simp only [dite_eq_right hk]
            exact ⟨0, isKSK_kskEncrypt P.b _ _ 0 0, fun _ _ => by simp⟩⟩,
        fun k => by
          by_cases hk : k ∈ c.usedRotLevels
          · simpa only [dite_eq_left hk] using hrot_ok ⟨k, hk⟩
          · simp only [dite_eq_right hk]
            exact ⟨0, isKSK_kskEncrypt P.b _ _ 0 0, fun _ _ => by simp⟩⟩
      (fun p => by simpa only [dite_eq_left p.property] using not_not.mp (not_not.mp hin_ok p))
      (fun ℓ idx hnot => by simp only [dite_eq_right hnot])
  · rw [add_zero]
    refine (MeasureTheory.OuterMeasure.mono _ (fun f hf => Classical.not_forall_not.mp hf)).trans
      ((Probability.PMF.toOuterMeasure_pi_exists_le _ badCt).trans ?_)
    push_cast
    refine Finset.sum_le_sum fun p _ => Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      (Probability.PMF.toOuterMeasure_bind_le_add (inErrLaw p) _ (badIn p) (badCt p) 0
        fun e _ he => by
          rw [PMF.toOuterMeasure_pure_apply]
          exact (ite_eq_right (not_not.mpr ⟨e, phase_encrypt _ _ _ _, he⟩)).le).trans
        (by simpa only [add_zero] using hin p)

private theorem encode_add_const_div {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ} (hΔ : 0 < Δ)
    (z : Fin (2 ^ m / 2) → ℂ) (k : ℤ) :
    encode hm Δ (fun r => z r + (k : ℂ) / (Δ : ℂ)) =
      encode hm Δ z + k • (1 : Negacyclic ℤ (2 ^ m)) := by
  have hsymm : (canonicalEmbedRealEquiv hm).symm (fun r => z r + (k : ℂ) / (Δ : ℂ)) =
      (canonicalEmbedRealEquiv hm).symm z + ((k : ℝ) / Δ) • 1 :=
    (canonicalEmbedRealEquiv hm).injective (by
      rw [LinearEquiv.apply_symm_apply, map_add, LinearEquiv.apply_symm_apply]
      funext r
      simp [canonicalEmbedRealEquiv_apply])
  ext i
  simp only [coeffs_encode, hsymm, Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_add, Negacyclic.coeffs_one]
  split_ifs
  · rw [mul_one, mul_one, mul_div_cancel₀ _ hΔ.ne', round_add_intCast]
  · simp

private theorem decrypt_sub_evalPlain_noiseShift_le {m ℓ_out : ℕ} (hm : 1 ≤ m)
    (P : LeveledParams m) (c : Circuit m ℓ_out) (s_key : Negacyclic ℤ (2 ^ m))
    (rlk rotk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (inCt : (ℓ : ℕ) → ℕ → Ciphertext (2 ^ m) (P.q ℓ))
    (inputs : (ℓ : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ) (k : c.usedInputs → ℤ) (inMag' : ℕ → ℕ → ℝ)
    (hkeys : ({ P with secretBound := if c.usedRelinLevels.Nonempty then P.secretBound
        else Finset.univ.sup fun i => (s_key.coeffs i).natAbs }).ValidKeys s_key rlk rotk)
    (hin_ok : ∀ p : c.usedInputs, ∃ e,
      (inCt p.val.1 p.val.2).phase (castPoly (q := P.q p.val.1) s_key) =
        castPoly (q := P.q p.val.1) (encode hm (P.Δ p.val.1) (inputs p.val.1 p.val.2) + e) ∧
      ∀ r : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) (e - k p • 1) r‖ ≤ P.freshBound)
    (hin_pad : ∀ ℓ idx, (ℓ, idx) ∉ c.usedInputs →
      inCt ℓ idx = encrypt (castPoly (q := P.q ℓ) s_key) 0 (encode hm (P.Δ ℓ) 0) 0)
    (hinMag' : ∀ p : c.usedInputs, ∀ r : Fin (2 ^ m / 2),
      ‖inputs p.val.1 p.val.2 r + (k p : ℂ) / (P.Δ p.val.1 : ℂ)‖ ≤ inMag' p.val.1 p.val.2)
    (hnowrap : P.Δ ℓ_out * c.plainBound inMag' + c.errorBound P inMag' < (P.q ℓ_out : ℝ) / 2)
    (r : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ_out) (castPoly (q := P.q ℓ_out) s_key)
        (c.evalCt P rlk rotk inCt) r -
      c.evalPlain hm (fun ℓ idx j =>
        if h : (ℓ, idx) ∈ c.usedInputs then
          inputs ℓ idx j + (k ⟨(ℓ, idx), h⟩ : ℂ) / (P.Δ ℓ : ℂ) else inputs ℓ idx j) r‖ ≤
      c.errorBound P inMag' / P.Δ ℓ_out := by
  let P' : LeveledParams m := { P with secretBound :=
    if c.usedRelinLevels.Nonempty then P.secretBound
    else (Finset.univ.sup fun i => (s_key.coeffs i).natAbs) }
  let inputs' (ℓ idx : ℕ) : Fin (2 ^ m / 2) → ℂ :=
    if h : (ℓ, idx) ∈ c.usedInputs then
      fun j => inputs ℓ idx j + (k ⟨(ℓ, idx), h⟩ : ℂ) / (P.Δ ℓ : ℂ)
    else 0
  let inMagAct (ℓ idx : ℕ) : ℝ := if (ℓ, idx) ∈ c.usedInputs then inMag' ℓ idx else 0
  have hfb : 0 ≤ P.freshBound := by
    obtain ⟨p₀, hp₀⟩ := usedInputs_nonempty c
    obtain ⟨e₀, _, he₀⟩ := hin_ok ⟨p₀, hp₀⟩
    exact (norm_nonneg _).trans (he₀ r)
  have hvalidIn : P'.ValidInputs hm s_key inputs' inCt := fun ℓ idx => by
    by_cases hp : (ℓ, idx) ∈ c.usedInputs
    · obtain ⟨e, hph, he⟩ := hin_ok ⟨(ℓ, idx), hp⟩
      refine ⟨e - k ⟨(ℓ, idx), hp⟩ • 1, ?_, he⟩
      rw [hph]
      simp only [P', inputs', dite_eq_left hp, encode_add_const_div hm (P.Δ_pos ℓ)]
      exact congrArg castPoly (by abel)
    · refine ⟨0, ?_, fun _ => by simpa only [map_zero, Pi.zero_apply, norm_zero] using hfb⟩
      rw [hin_pad ℓ idx hp, phase_encrypt]
      simp only [P', inputs', dite_eq_right hp]
  have hmagAct : ∀ ℓ idx j, ‖inputs' ℓ idx j‖ ≤ inMagAct ℓ idx := fun ℓ idx j => by
    by_cases hp : (ℓ, idx) ∈ c.usedInputs
    · simpa only [inputs', inMagAct, dite_eq_left hp, ite_eq_left hp] using hinMag' ⟨(ℓ, idx), hp⟩ j
    · simp only [inputs', inMagAct, dite_eq_right hp, ite_eq_right hp, Pi.zero_apply, norm_zero,
        le_rfl]
  have ⟨hpe, hpb, hctEq, herrEq⟩ :=
    circuit_congr_used_and_secretBound hm P P'.secretBound rlk rotk inCt c
      (inputs₁ := inputs')
      (inputs₂ := fun ℓ idx j => if h : (ℓ, idx) ∈ c.usedInputs then
        inputs ℓ idx j + (k ⟨(ℓ, idx), h⟩ : ℂ) / (P.Δ ℓ : ℂ) else inputs ℓ idx j)
      (inMag₁ := inMagAct) (inMag₂ := inMag')
      (fun _ hp => funext fun _ => by simp only [inputs', dite_eq_left hp])
      (fun _ hp => ite_eq_left hp) fun hrel => ite_eq_left hrel
  have hdec := approx_eval_error_le hm P' s_key rlk rotk inputs' inMagAct inCt hkeys hvalidIn
    hmagAct c (by
      dsimp only [P']
      rw [hpb, herrEq]
      exact hnowrap) r
  dsimp only [P'] at hdec
  rwa [hpe, hctEq, herrEq] at hdec

/-! ### 3. Union Bound, Sub-Gaussian Specialization, and Exact `= 1` Noise-Shift Sharpness -/

/-- Four-source tail union bound on `ckksCircuitErrorGame`: under active-input magnitude bounds
`hinMag`, the no-wrap-around budget `hnowrap`, and the per-slot accuracy budget `hbudget`, the
probability that any decrypted slot of `c.evalCt` exceeds `ε_target` from `expected r` is at most
`(if c.usedRelinLevels.Nonempty then δ_s else 0) + ∑ k : c.usedRelinLevels, P.ksLen k * δ_rlk k +
∑ k : c.usedRotLevels, P.ksLen k * δ_rot k + ∑ p : c.usedInputs, δ_in p`. When
`c.usedRelinLevels = ∅` (multiplicative depth 0), `secretLaw` is arbitrary and `δ_s` drops out. -/
theorem succProbability_ckksCircuitErrorGame_le {m ℓ_out : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (c : Circuit m ℓ_out) (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : c.usedRelinLevels → PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : c.usedRotLevels → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw : c.usedInputs → PMF (Negacyclic ℤ (2 ^ m)))
    (inputs : (ℓ : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ) (inMag : ℕ → ℕ → ℝ)
    (expected : Fin (2 ^ m / 2) → ℂ) {ε_target : ℝ}
    (hinMag : ∀ p : c.usedInputs, ∀ r : Fin (2 ^ m / 2),
      ‖inputs p.val.1 p.val.2 r‖ ≤ inMag p.val.1 p.val.2)
    (hnowrap : P.Δ ℓ_out * c.plainBound inMag + c.errorBound P inMag < (P.q ℓ_out : ℝ) / 2)
    (hbudget : ∀ r : Fin (2 ^ m / 2),
      ‖c.evalPlain hm inputs r - expected r‖ + c.errorBound P inMag / P.Δ ℓ_out ≤ ε_target)
    (δ_s : ℝ≥0) (δ_rlk : c.usedRelinLevels → ℝ≥0) (δ_rot : c.usedRotLevels → ℝ≥0)
    (δ_in : c.usedInputs → ℝ≥0)
    (hs : c.usedRelinLevels.Nonempty →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hrlk : ∀ k, (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rlk k)
    (hrot : ∀ k, (rotErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rot k)
    (hin : ∀ p, (inErrLaw p).toOuterMeasure
      {e | ¬ ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e r‖ ≤ P.freshBound} ≤
      δ_in p) :
    (ckksCircuitErrorGame hm P c secretLaw rlkErrLaw rotErrLaw inErrLaw inputs expected
      ε_target).succProbability ≤
      (if c.usedRelinLevels.Nonempty then δ_s else 0) +
        (∑ k : c.usedRelinLevels, (P.ksLen k.val : ℝ≥0) * δ_rlk k) +
        (∑ k : c.usedRotLevels, (P.ksLen k.val : ℝ≥0) * δ_rot k) +
        (∑ p : c.usedInputs, δ_in p) := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  refine toOuterMeasure_ckksCircuitErrorGame_le hm P c secretLaw rlkErrLaw rotErrLaw inErrLaw
    inputs expected ε_target _ {true} δ_s δ_rlk δ_rot δ_in hs hrlk hrot hin
    fun s_key rlk rotk inCt hkeys hin_ok hin_pad => ?_
  rw [Set.mem_singleton_iff, decide_eq_true_eq]
  rintro ⟨r, hr⟩
  have hdec := decrypt_sub_evalPlain_noiseShift_le hm P c s_key rlk rotk inCt inputs
    (fun _ => 0) inMag hkeys
    (fun p => match hin_ok p with | ⟨e, hph, he⟩ => ⟨e, hph, by simpa using not_not.mp he⟩)
    hin_pad (fun p r => by simpa using hinMag p r) hnowrap r
  simp only [Int.cast_zero, zero_div, add_zero, dite_eq_ite, ite_self] at hdec
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ_out) (castPoly (q := P.q ℓ_out) s_key)
      (c.evalCt P rlk rotk inCt) r) (c.evalPlain hm inputs r) (expected r)
  linarith [hbudget r]

/-- Independent sub-Gaussian specialization of `succProbability_ckksCircuitErrorGame_le`:
specializes the secret (when `c.usedRelinLevels.Nonempty`), active relinearization-key errors,
active rotation-key errors, and active fresh input errors to independent coordinate-product
sub-Gaussian laws over distinct `[Finite]` carriers with variance proxies
`(σ_s ^ 2, σ_rlk ^ 2, σ_rot ^ 2, σ_in ^ 2)` (with no positivity assumption on the proxies). -/
theorem succProbability_ckksCircuitErrorGame_le_of_subgaussian {m ℓ_out : ℕ} (hm : 1 ≤ m)
    (P : LeveledParams m) (c : Circuit m ℓ_out) {Ω_s Ω_rlk Ω_rot Ω_in : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    [Finite Ω_rot] [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    (B_in : ℕ) (hB_in : ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ) ≤ P.freshBound)
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : c.usedRelinLevels → Fin (2 ^ m) → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (val_rot : Ω_rot → ℤ) (μ_rot : c.usedRotLevels → Fin (2 ^ m) → PMF Ω_rot) (σ_rot : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : c.usedInputs → Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (hsub_s : c.usedRelinLevels.Nonempty →
      ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_rlk : ∀ k i,
      HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk k i).toMeasure)
    (hsub_rot : ∀ k i,
      HasSubgaussianMGF (fun y => (val_rot y : ℝ)) (σ_rot ^ 2) (μ_rot k i).toMeasure)
    (hsub_in : ∀ p i,
      HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in p i).toMeasure)
    (inputs : (ℓ : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ) (inMag : ℕ → ℕ → ℝ)
    (expected : Fin (2 ^ m / 2) → ℂ) {ε_target : ℝ}
    (hinMag : ∀ p : c.usedInputs, ∀ r : Fin (2 ^ m / 2),
      ‖inputs p.val.1 p.val.2 r‖ ≤ inMag p.val.1 p.val.2)
    (hnowrap : P.Δ ℓ_out * c.plainBound inMag + c.errorBound P inMag < (P.q ℓ_out : ℝ) / 2)
    (hbudget : ∀ r : Fin (2 ^ m / 2),
      ‖c.evalPlain hm inputs r - expected r‖ + c.errorBound P inMag / P.Δ ℓ_out ≤ ε_target) :
    (ckksCircuitErrorGame hm P c
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      (fun k => (Probability.PMF.pi (μ_rot k)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rot (ω i))
      (fun p => (Probability.PMF.pi (μ_in p)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_in (ω i))
      inputs expected ε_target).succProbability ≤
      (if c.usedRelinLevels.Nonempty then
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))
      else 0) +
      ((∑ ℓ ∈ c.usedRelinLevels, P.ksLen ℓ) * 2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) +
      ((∑ ℓ ∈ c.usedRotLevels, P.ksLen ℓ) * 2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rot : ℝ) ^ 2))) +
      (c.usedInputs.card * 2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) := by
  have hsub_in_set :
      {e : Negacyclic ℤ (2 ^ m) | ¬ ∀ r : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) e r‖ ≤ P.freshBound} ⊆
      {e : Negacyclic ℤ (2 ^ m) | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} := fun e he hall =>
    he fun r => (norm_embedInt_le (pow_ne_zero m two_ne_zero) e
      (fun i => by exact_mod_cast hall i) r).trans hB_in
  refine (succProbability_ckksCircuitErrorGame_le hm P c _ _ _ _ inputs inMag expected hinMag
    hnowrap hbudget _ _ _ _
    (fun hrel => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s P.secretBound (hsub_s hrel))
    (fun k => toOuterMeasure_polyOfCoeffLaw_le (μ_rlk k) val_rlk σ_rlk P.kskBound (hsub_rlk k))
    (fun k => toOuterMeasure_polyOfCoeffLaw_le (μ_rot k) val_rot σ_rot P.kskBound (hsub_rot k))
    (fun p => (MeasureTheory.OuterMeasure.mono _ hsub_in_set).trans
      (toOuterMeasure_polyOfCoeffLaw_le (μ_in p) val_in σ_in B_in (hsub_in p)))).trans_eq ?_
  simp only [Real.toNNReal_mul (Nat.cast_nonneg _), Real.toNNReal_natCast]
  simp only [← mul_assoc, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum]
  rw [Finset.sum_coe_sort c.usedRelinLevels (fun x => (P.ksLen x : ℝ≥0)),
    Finset.sum_coe_sort c.usedRotLevels (fun x => (P.ksLen x : ℝ≥0))]

/-- Exact `= 1` noise-shift decoding failure for `ckksCircuitErrorGame`: adding constant-term
integer noise shifts `(k p) • 1` to the active input errors shifts each active input `p = (ℓ, idx)`
slotwise to `inputs ℓ idx r + (k p : ℂ) / P.Δ ℓ`. Whenever the secret (when
`c.usedRelinLevels.Nonempty`), active keys, and shifted active input errors have zero-mass
bad-event tails, the shifted inputs satisfy `hinMag'` and `hnowrap`, and some slot `r₀` (which
entails `1 ≤ m`) satisfies
`ε_target + c.errorBound P inMag' / P.Δ ℓ_out < ‖c.evalPlain hm inputs' r₀ - expected r₀‖`,
every supported trace exceeds `ε_target` at `r₀`, forcing failure probability `1`. Setting
`expected := c.evalPlain hm inputs` with `k ≠ 0` witnesses genuine noise-overflow failure at the
true circuit output; setting `k = 0` recovers target-mismatch failure. -/
theorem succProbability_ckksCircuitErrorGame_noiseShift_eq_one {m ℓ_out : ℕ}
    (P : LeveledParams m) (c : Circuit m ℓ_out) (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : c.usedRelinLevels → PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : c.usedRotLevels → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw : c.usedInputs → PMF (Negacyclic ℤ (2 ^ m)))
    (inputs : (ℓ : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ) (k : c.usedInputs → ℤ)
    (inMag' : ℕ → ℕ → ℝ) (expected : Fin (2 ^ m / 2) → ℂ) {ε_target : ℝ}
    (hinMag' : ∀ p : c.usedInputs, ∀ r : Fin (2 ^ m / 2),
      ‖inputs p.val.1 p.val.2 r + (k p : ℂ) / (P.Δ p.val.1 : ℂ)‖ ≤ inMag' p.val.1 p.val.2)
    (hnowrap : P.Δ ℓ_out * c.plainBound inMag' + c.errorBound P inMag' < (P.q ℓ_out : ℝ) / 2)
    (r₀ : Fin (2 ^ m / 2))
    (hdev : ε_target + c.errorBound P inMag' / P.Δ ℓ_out <
      ‖c.evalPlain (Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0)
        (fun ℓ idx r => if h : (ℓ, idx) ∈ c.usedInputs then
          inputs ℓ idx r + (k ⟨(ℓ, idx), h⟩ : ℂ) / (P.Δ ℓ : ℂ) else inputs ℓ idx r) r₀ -
        expected r₀‖)
    (hs : c.usedRelinLevels.Nonempty →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ 0)
    (hrlk : ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ 0)
    (hrot : ∀ j, (rotErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ 0)
    (hin : ∀ p, (inErrLaw p).toOuterMeasure
      {e | ¬ ∀ r : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) (e - k p • 1) r‖ ≤ P.freshBound} ≤ 0) :
    (ckksCircuitErrorGame
      (Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0)
      P c secretLaw rlkErrLaw rotErrLaw inErrLaw inputs expected ε_target).succProbability = 1 := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  refine (toOuterMeasure_ckksCircuitErrorGame_le hm P c secretLaw rlkErrLaw rotErrLaw inErrLaw
    inputs expected ε_target _ {false} 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) hs hrlk hrot hin
    fun s_key rlk rotk inCt hkeys hin_ok hin_pad => ?_).trans_eq (by simp)
  have hdec := decrypt_sub_evalPlain_noiseShift_le hm P c s_key rlk rotk inCt inputs k inMag'
    hkeys (fun p => match hin_ok p with | ⟨e, hph, he⟩ => ⟨e, hph, not_not.mp he⟩)
    hin_pad hinMag' hnowrap r₀
  set w := decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ_out) (castPoly (q := P.q ℓ_out) s_key)
    (c.evalCt P rlk rotk inCt) r₀
  have htri : ‖c.evalPlain hm (fun ℓ idx r =>
      if h : (ℓ, idx) ∈ c.usedInputs then
        inputs ℓ idx r + (k ⟨(ℓ, idx), h⟩ : ℂ) / (P.Δ ℓ : ℂ) else inputs ℓ idx r) r₀ -
      expected r₀‖ ≤
      ‖w - c.evalPlain hm (fun ℓ idx r =>
        if h : (ℓ, idx) ∈ c.usedInputs then
          inputs ℓ idx r + (k ⟨(ℓ, idx), h⟩ : ℂ) / (P.Δ ℓ : ℂ) else inputs ℓ idx r) r₀‖ +
      ‖w - expected r₀‖ := by
    rw [norm_sub_rev w]
    exact norm_sub_le_norm_sub_add_norm_sub _ w (expected r₀)
  rw [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  exact ⟨r₀, by linarith⟩

/-! ### 4. Closed Non-Degenerate Four-Op Leveled Circuit Witnesses -/

private def witCoinVal (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witCoinPolyLaw : PMF (Negacyclic ℤ (2 ^ 2)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => witCoinVal (ω i)

private noncomputable def witParams : LeveledParams 2 where
  q k := 2 ^ (40 + 30 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 30
  Δ_pos _ := by positivity
  scale_step k := by
    have hpow : (2 : ℝ) ^ (40 + 30 * (k + 1)) = (2 : ℝ) ^ (40 + 30 * k) * (2 : ℝ) ^ 30 := by
      rw [← pow_add]
      congr 1
    push_cast
    rw [hpow, div_mul_eq_div_div, div_self (by positivity), one_div]
    ring
  b := 10
  ksLen k := 4 + 3 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by omega)
  kskBound := 7
  secretBound := 7
  freshBound := 28

private def witCircuit : Circuit 2 0 :=
  .add (.mulRescale (.input 1 0) (.rotate (.input 1 1))) (.input 0 0)

private noncomputable def witInputs : (ℓ : ℕ) → ℕ → Fin (2 ^ 2 / 2) → ℂ
  | 1, 0, r => if r.val = 0 then 1 else 2
  | 1, 1, r => if r.val = 0 then 3 else 1
  | 0, 0, r => if r.val = 0 then 1 else -1
  | _, _, _ => 0

private def witInMag : ℕ → ℕ → ℝ
  | 1, 0 => 2
  | 1, 1 => 3
  | 0, 0 => 1
  | _, _ => 0

private theorem witErr_and_nowrap (inMag : ℕ → ℕ → ℝ) (h10 : inMag 1 0 = 2) (h11 : inMag 1 1 = 3)
    (h00 : inMag 0 0 ≤ 2) :
    witCircuit.errorBound witParams inMag < (2 : ℝ) ^ 21 ∧
    witParams.Δ 0 * witCircuit.plainBound inMag + witCircuit.errorBound witParams inMag <
      (witParams.q 0 : ℝ) / 2 := by
  have herr : witCircuit.errorBound witParams inMag < (2 : ℝ) ^ 21 := by
    simp only [witCircuit, Circuit.errorBound, Circuit.plainBound, mulRescaleErr, rescaleNoise,
      witParams, h10, h11, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceSub,
      Nat.cast_ofNat]
    norm_num
  have hpb : witCircuit.plainBound inMag ≤ 8 := by
    simp only [witCircuit, Circuit.plainBound, h10, h11]
    linarith
  have hq0 : (witParams.q 0 : ℝ) = (2 : ℝ) ^ 40 := by
    simp only [witParams, Nat.cast_pow, Nat.cast_ofNat]
  have hΔ0 : witParams.Δ 0 = (2 : ℝ) ^ 30 := rfl
  exact ⟨herr, by
    rw [hq0, hΔ0]
    linarith⟩

private theorem witEval_vals :
    witCircuit.evalPlain (by decide) witInputs ⟨0, by decide⟩ = 2 ∧
    witCircuit.evalPlain (by decide) witInputs ⟨1, by decide⟩ = 5 := by
  constructor <;> simp [witCircuit, Circuit.evalPlain, witInputs] <;> norm_num

-- Witness 1 (joint-satisfiability instantiation): strictly `< 1` sub-Gaussian error bound
-- (`144 / exp 32 < 1`) for `m = 2` (2 slots) exercising all 4 `Circuit` constructors
-- (`input`, `rotate`, `mulRescale`, `add`), with true output `(2, 5)`, `ε_target = 1/2`,
-- active sets `usedRelinLevels = {1}`, `usedRotLevels = {1}`, and
-- `usedInputs = {(1, 0), (1, 1), (0, 0)}`, and randomized fair `±1` coin secret, keys, and
-- input errors (`σ = 1, B = 7`).
private example :
    (ckksCircuitErrorGame (by decide) witParams witCircuit witCoinPolyLaw
      (fun _ => witCoinPolyLaw) (fun _ => witCoinPolyLaw) (fun _ => witCoinPolyLaw)
      witInputs (witCircuit.evalPlain (by decide) witInputs) (1 / 2)).succProbability < 1 ∧
    (1 / 2 : ℝ) < ‖witCircuit.evalPlain (by decide) witInputs ⟨0, by decide⟩‖ ∧
    (1 / 2 : ℝ) < ‖witCircuit.evalPlain (by decide) witInputs ⟨1, by decide⟩‖ := by
  have ⟨herr, hnw⟩ := witErr_and_nowrap witInMag rfl rfl (by norm_num [witInMag])
  have hbud : ∀ r : Fin (2 ^ 2 / 2),
      ‖witCircuit.evalPlain (by decide) witInputs r -
        witCircuit.evalPlain (by decide) witInputs r‖ +
      witCircuit.errorBound witParams witInMag / witParams.Δ 0 ≤ 1 / 2 := fun _ => by
    have hΔ0 : witParams.Δ 0 = (2 : ℝ) ^ 30 := rfl
    rw [sub_self, norm_zero, zero_add, hΔ0]
    linarith
  have hinMag : ∀ p : witCircuit.usedInputs, ∀ r : Fin (2 ^ 2 / 2),
      ‖witInputs p.val.1 p.val.2 r‖ ≤ witInMag p.val.1 p.val.2 := by
    rintro ⟨⟨ℓ, idx⟩, hp⟩ r
    have hmem : (ℓ, idx) = (1, 0) ∨ (ℓ, idx) = (1, 1) ∨ (ℓ, idx) = (0, 0) := by
      simpa [witCircuit, Circuit.usedInputs, or_assoc] using hp
    rcases hmem with h | h | h <;> cases h <;> fin_cases r <;> simp [witInputs, witInMag]
  have hsg := Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hle := succProbability_ckksCircuitErrorGame_le_of_subgaussian (by decide) witParams
    witCircuit 7 (by norm_num [witParams])
    witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
    witCoinVal (fun _ _ => PMF.uniformOfFintype Bool) 1
    witCoinVal (fun _ _ => PMF.uniformOfFintype Bool) 1
    witCoinVal (fun _ _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg)
    witInputs witInMag (witCircuit.evalPlain (by decide) witInputs) hinMag hnw hbud
  refine ⟨lt_of_le_of_lt hle ?_,
    by
      rw [witEval_vals.1]
      norm_num,
    by
      rw [witEval_vals.2]
      norm_num⟩
  have hrel : witCircuit.usedRelinLevels.Nonempty := by decide
  have hrlk : ∑ ℓ ∈ witCircuit.usedRelinLevels, witParams.ksLen ℓ = 7 := by decide
  have hrot : ∑ ℓ ∈ witCircuit.usedRotLevels, witParams.ksLen ℓ = 7 := by decide
  have hcard : witCircuit.usedInputs.card = 3 := by decide
  rw [ite_eq_left hrel, hrlk, hrot, hcard]
  simp only [witParams, Nat.reduceAdd, Nat.reducePow]
  rw [← NNReal.coe_lt_coe]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity),
    show -(8 : ℝ) ^ 2 / (2 * 1 ^ 2) = -(32 : ℝ) by norm_num, Real.exp_neg, ← div_eq_mul_inv]
  have hexp : (144 : ℝ) < Real.exp 32 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero]
    have hpow : (2 : ℝ) ^ 32 < Real.exp 1 ^ 32 := pow_lt_pow_left₀ h2 (by norm_num) (by decide)
    rw [← Real.exp_natCast_mul, mul_one] at hpow
    norm_num at hpow
    linarith
  rw [show (4 : ℝ) * (2 / Real.exp 32) + 28 * (2 / Real.exp 32) + 28 * (2 / Real.exp 32) +
      12 * (2 / Real.exp 32) = 144 / Real.exp 32 by ring, div_lt_one (Real.exp_pos 32)]
  exact hexp

-- Witness 2 (genuine noise-overflow witness at the true circuit output): exact same four-op
-- `witCircuit`, `witParams`, `witInputs`, true output `expected = witCircuit.evalPlain ...`,
-- `ε_target = 1/2`, and fair `±1` coin secret/key/input laws as Witness 1, shifting active input
-- `(0, 0)` by constant-term integer noise `(2 ^ 30 : ℤ) • 1` (shifting slot 0 from `2` to `3`,
-- exceeding `ε_target = 1/2`), forcing `succProbability = 1` via
-- `succProbability_ckksCircuitErrorGame_noiseShift_eq_one`.
private example :
    let k : witCircuit.usedInputs → ℤ := fun p => if p.val = (0, 0) then 2 ^ 30 else 0
    (ckksCircuitErrorGame (by decide) witParams witCircuit witCoinPolyLaw
      (fun _ => witCoinPolyLaw) (fun _ => witCoinPolyLaw)
      (fun p => witCoinPolyLaw.map (· + k p • (1 : Negacyclic ℤ (2 ^ 2))))
      witInputs (witCircuit.evalPlain (by decide) witInputs) (1 / 2)).succProbability = 1 := by
  intro k
  let inMag' : ℕ → ℕ → ℝ := fun ℓ idx => if (ℓ, idx) = (0, 0) then 2 else witInMag ℓ idx
  have ⟨herr, hnw⟩ := witErr_and_nowrap inMag' rfl rfl (by norm_num [inMag'])
  have hinMag' : ∀ p : witCircuit.usedInputs, ∀ r : Fin (2 ^ 2 / 2),
      ‖witInputs p.val.1 p.val.2 r + (k p : ℂ) / (witParams.Δ p.val.1 : ℂ)‖ ≤
        inMag' p.val.1 p.val.2 := by
    rintro ⟨⟨ℓ, idx⟩, hp⟩ r
    have hmem : (ℓ, idx) = (1, 0) ∨ (ℓ, idx) = (1, 1) ∨ (ℓ, idx) = (0, 0) := by
      simpa [witCircuit, Circuit.usedInputs, or_assoc] using hp
    rcases hmem with h | h | h <;> cases h <;> fin_cases r <;>
      simp [k, inMag', witInputs, witInMag, witParams] <;> norm_num
  have hzero : witCoinPolyLaw.toOuterMeasure {p | ¬ ∀ i, |p.coeffs i| ≤ (7 : ℤ)} ≤ 0 :=
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun p hp => not_not.mpr <| by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
      intro i
      simp only [witCoinVal]
      cases ω i <;> decide).le
  have hin (p : witCircuit.usedInputs) :
      (witCoinPolyLaw.map (· + k p • (1 : Negacyclic ℤ (2 ^ 2)))).toOuterMeasure
        {e | ¬ ∀ r : Fin (2 ^ 2 / 2),
          ‖embedInt (pow_ne_zero 2 two_ne_zero) (e - k p • 1) r‖ ≤ witParams.freshBound} ≤ 0 := by
    rw [PMF.toOuterMeasure_map_apply]
    have hsub : (· + k p • (1 : Negacyclic ℤ (2 ^ 2))) ⁻¹'
        {e | ¬ ∀ r : Fin (2 ^ 2 / 2),
          ‖embedInt (pow_ne_zero 2 two_ne_zero) (e - k p • 1) r‖ ≤ witParams.freshBound} ⊆
        {e | ¬ ∀ i, |e.coeffs i| ≤ (7 : ℤ)} := fun e he hall =>
      he fun r => by
        simpa only [add_sub_cancel_right] using (norm_embedInt_le (pow_ne_zero 2 two_ne_zero) e
          (B := 7) (fun i => by exact_mod_cast hall i) r).trans (by norm_num [witParams])
    exact (MeasureTheory.OuterMeasure.mono _ hsub).trans hzero
  have hval : witCircuit.evalPlain (by decide)
      (fun ℓ idx r => if h : (ℓ, idx) ∈ witCircuit.usedInputs then
        witInputs ℓ idx r + (k ⟨(ℓ, idx), h⟩ : ℂ) / (witParams.Δ ℓ : ℂ)
        else witInputs ℓ idx r) ⟨0, by decide⟩ = 3 := by
    simp only [witCircuit, Circuit.evalPlain, Circuit.usedInputs, Finset.mem_union,
      Finset.mem_singleton, k, witInputs, witParams]
    norm_num
  have hdev : (1 / 2 : ℝ) + witCircuit.errorBound witParams inMag' / witParams.Δ 0 <
      ‖witCircuit.evalPlain (by decide)
          (fun ℓ idx r => if h : (ℓ, idx) ∈ witCircuit.usedInputs then
            witInputs ℓ idx r + (k ⟨(ℓ, idx), h⟩ : ℂ) / (witParams.Δ ℓ : ℂ)
            else witInputs ℓ idx r) ⟨0, by decide⟩ -
        witCircuit.evalPlain (by decide) witInputs ⟨0, by decide⟩‖ := by
    have hΔ0 : witParams.Δ 0 = (2 : ℝ) ^ 30 := rfl
    rw [hval, witEval_vals.1, hΔ0]
    norm_num
    linarith
  exact succProbability_ckksCircuitErrorGame_noiseShift_eq_one witParams witCircuit
    witCoinPolyLaw (fun _ => witCoinPolyLaw) (fun _ => witCoinPolyLaw) _ witInputs k inMag'
    (witCircuit.evalPlain (by decide) witInputs) hinMag' hnw ⟨0, by decide⟩ hdev (fun _ => hzero)
    (fun _ => hzero) (fun _ => hzero) hin

end Cslib.Crypto.RLWE.CKKS
