/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Automorphic
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Probability.StatisticalDistance.BoxSmudging
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Decoding-Error Game and Sub-Gaussian Tails for Automorphic TFHE Bootstrapping

Probabilistic decoding-error bounds for the two-automorphism-key programmable bootstrapping
`autPBS` of `CslibFrontier.Crypto.Computational.RLWE.TFHE.Automorphic` (background:
[ChillottiGamaGeorgievaIzabachene2016]) with arbitrary integer LWE secrets `s_in : Fin n → ℤ`:

1. **Key laws and game** (`AutEvalKey`, `autBootKeyLaw`, `autEvalKeyLaw`,
   `autPBSDecodeErrorGame`): uniform masks with errors drawn from arbitrary laws for the `n`
   monomial RGSW keys (via `rgswVecLaw`), the two automorphism key-switching keys, and the LWE
   key-switching key (sampled by `lweKskLaw`), followed by a decoding-failure experiment for
   `autPBS`.
2. **Union bounds** (`succProbability_autPBSDecodeErrorGame_le`): for `1 ≤ m`, under gadget
   coverage (`hq_g`, `hq_ak`, `hq_ks`), a negacyclic lookup table `f` encoding `outMsg` at `mSlot`
   (`hfout`), flatness `htol` on radius
   `2 * 2 ^ m / q * B_in + mSlot.val * (q % (2 * 2 ^ m)) / q + 1 / 2 + S₁`, and the strict
   noise budget `hbudget`, the decoding-failure probability is at most the sum of five separately
   bounded tails (secret `ℓ₁` norm, input error, RGSW errors, automorphism-key
   errors, key-switching errors); under `1 ≤ m`, `2 * 2 ^ m ∣ q`, gadget coverage,
   `IsNegacyclicLUT`, `hfout`, flatness `htol` on radius `1 / 2 + S₁`, `outMsg ≠ -outMsg`, support
   bounds, and `hbudget`, the half-modulus input shift makes decoding fail with probability exactly
   `1` (`succProbability_autPBSDecodeErrorGame_halfModulus_eq_one`).
3. **Sub-Gaussian key errors** (`succProbability_autPBSDecodeErrorGame_le_of_subgaussian`):
   independent coefficient errors that are sub-Gaussian (background: [Vershynin2018]) give
   exponential `ℓ_∞` tails by a union bound over all coefficients; centered (mean-`0`) bounded
   errors such as fair `±1` coins qualify by Hoeffding's lemma (background: [Hoeffding1963]).

## Scope

* The bounds feed the deterministic worst-case budget of `autPBS_decode_correct`: each key-error
  family is controlled entrywise in `ℓ_∞`, and the tails of the secret, the input error, and the
  three key-error families are added. `autBlindRotate` reuses the single automorphism key `ak5` in
  every `τ_5` step of both coset walks, so its errors recur across steps; the entrywise approach
  needs no independence across steps and does not give a variance-based blind-rotation bound
  scaling with `countOdd`.
* The sampled secret, mask, input error, and evaluation-key randomness are independent conditional
  on the secrets `(s_in, S)`; the key laws reuse `S` and `s_in`.
* In the bounds, the integer secret enters only through the `ℓ₁` threshold `S₁` on `∑ i, |s_in i|`
  (and the flatness condition `htol`); the key laws themselves encrypt the actual coefficients of
  `s_in`. The uniform law on `[-B, B]^n` is `ProbComp.eval (sampleBox (Fin n) B)` (ternary for
  `B = 1`), whose `ℓ₁` norm is at most `n * B` on its support.
* **Zero-proxy convention.** As in `CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian`, the
  sub-Gaussian tails take no positivity hypothesis on the proxy: at `σ = 0` Lean's division gives
  `-t ^ 2 / 0 = 0`, so each coefficient tail bound is the trivial `2 * exp 0 = 2`.
* No computational hardness assumptions are involved. No theorem of a cited paper is claimed.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.AutEvalKey`: automorphic bootstrapping key bundle with an LWE
  key-switching key.
* `Cslib.Crypto.RLWE.TFHE.autBootKeyLaw`, `Cslib.Crypto.RLWE.TFHE.autEvalKeyLaw`: key sampling
  distributions given the secrets `(s_in, S)`.
* `Cslib.Crypto.RLWE.TFHE.autPBSDecodeErrorGame`: decoding-failure experiment for `autPBS`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_autPBSDecodeErrorGame_le`:
  `δ_s + δ_in + δ_bk + δ_ak + δ_ksk` decoding-failure bound.
* `Cslib.Crypto.RLWE.TFHE.succProbability_autPBSDecodeErrorGame_halfModulus_eq_one`: exact `= 1`
  failure under the half-modulus input shift.
* `Cslib.Crypto.RLWE.TFHE.succProbability_autPBSDecodeErrorGame_le_of_subgaussian`: exponential
  decoding-failure bound under sub-Gaussian key errors.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016:
  TFHE programmable bootstrapping.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 1963: sub-Gaussian bounds for bounded errors.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press 2018: sub-Gaussian tails.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open MeasureTheory ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Negacyclic Cslib.Probability
open Cslib.Crypto.RLWE.CKKSAndTFHE
open scoped NNReal ENNReal

/-! ### Key laws and the decoding-error game -/

/-- Automorphic TFHE evaluation key: the automorphic bootstrapping key bundle `abk` and the LWE
key-switching key `ksk` from the coefficients of the RLWE secret back to the input LWE secret. -/
structure AutEvalKey (m n q ℓ_g ℓ_ak ℓ_ks : ℕ) where
  /-- Automorphic bootstrapping key bundle (`n` monomial RGSW keys plus `ak5`, `akNeg`). -/
  abk : AutBootKey m q ℓ_g ℓ_ak n
  /-- LWE key-switching key from the RLWE secret coefficients to the input LWE secret. -/
  ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks

/-- Sampling distribution of `AutBootKey` under RLWE secret `S` and integer LWE secret `s_in`: the
`n` monomial RGSW keys encrypt `X^{(s_in i : ZMod (2 * 2 ^ m)).val}` via `rgswVecLaw` with errors
from `bkErrLaw`; the automorphism key-switching keys for `τ_5` and `τ_{2 * 2 ^ m - 1}` use uniform
masks `(a₅, a_neg)` and integer errors from `akErrLaw`. -/
@[expose] noncomputable def autBootKeyLaw {m q ℓ_g ℓ_ak n : ℕ} [NeZero q] (b_g b_ak : ℕ)
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (akErrLaw : PMF ((Fin ℓ_ak → Negacyclic ℤ (2 ^ m)) × (Fin ℓ_ak → Negacyclic ℤ (2 ^ m)))) :
    PMF (AutBootKey m q ℓ_g ℓ_ak n) := do
  let bk ← rgswVecLaw b_g S (fun i => negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val) bkErrLaw
  let a₅ ← PMF.uniformOfFintype (Fin ℓ_ak → Negacyclic (ZMod q) (2 ^ m))
  let a_neg ← PMF.uniformOfFintype (Fin ℓ_ak → Negacyclic (ZMod q) (2 ^ m))
  let akErr ← akErrLaw
  pure
    { bk := bk
      ak5 := kskEncrypt b_ak S (galoisAutomorph 5 odd_five S) a₅ akErr.1
      akNeg := kskEncrypt b_ak S
        (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) S) a_neg akErr.2 }

/-- Joint sampling distribution of `AutEvalKey` given `(s_in, S)`: `abk` from `autBootKeyLaw` and
an independent LWE key-switching key from `lweKskLaw` encrypting `S.coeffs` under
`fun i => (s_in i : ZMod q)`. -/
@[expose] noncomputable def autEvalKeyLaw {m q ℓ_g ℓ_ak ℓ_ks n : ℕ} [NeZero q]
    (b_g b_ak b_ks : ℕ) (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (akErrLaw : PMF ((Fin ℓ_ak → Negacyclic ℤ (2 ^ m)) × (Fin ℓ_ak → Negacyclic ℤ (2 ^ m))))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ)) : PMF (AutEvalKey m n q ℓ_g ℓ_ak ℓ_ks) := do
  let abk ← autBootKeyLaw b_g b_ak S s_in bkErrLaw akErrLaw
  let ksk ← lweKskLaw b_ks (fun i => (s_in i : ZMod q)) S.coeffs kskErrLaw
  pure ⟨abk, ksk⟩

/-- Decoding-error game for automorphic TFHE bootstrapping: samples the integer LWE secret `s_in`,
the RLWE secret `S`, a uniform input mask, an input error `e_in`, and the evaluation key from
`autEvalKeyLaw`; encrypts slot `mSlot` scaled by `q / (2 * 2 ^ m)` with error `e_in`, runs
`autPBS`, and reports whether `ZMod.modulusSwitch p` of the output phase differs from `outMsg`. -/
@[expose] noncomputable def autPBSDecodeErrorGame {m q ℓ_g ℓ_ak ℓ_ks n p : ℕ} [NeZero q]
    (b_g b_ak b_ks : ℕ) (sInLaw : PMF (Fin n → ℤ))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m))) (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (akErrLaw : PMF ((Fin ℓ_ak → Negacyclic ℤ (2 ^ m)) × (Fin ℓ_ak → Negacyclic ℤ (2 ^ m))))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * 2 ^ m) → ZMod q) (mSlot : ZMod (2 * 2 ^ m)) (outMsg : ZMod p) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e_in ← inErrLaw
  let ek ← autEvalKeyLaw b_g b_ak b_ks S s_in bkErrLaw akErrLaw kskErrLaw
  let ct_in := lweEncrypt (fun i => (s_in i : ZMod q)) a_in
    (((mSlot.val : ℤ) * (q / (2 * 2 ^ m) : ℕ) + e_in : ℤ) : ZMod q)
  let ct_out := autPBS b_g b_ak b_ks ek.abk ek.ksk f ct_in
  pure (decide (ZMod.modulusSwitch p (ct_out.phase (fun i => (s_in i : ZMod q))) ≠ outMsg))

/-! ### Union bounds -/

/-- Five-tail union bound for experiments that sample an integer secret `s_in`, an RLWE secret
`S`, a uniform mask, an input error `e_in`, and an evaluation key from `autEvalKeyLaw`: if the bad
secret event, the bad input event, and the three key-error tail events have probabilities at most
`δ_s`, `δ_in`, `δ_bk`, `δ_ak`, and `δ_ksk`, and the continuation avoids `ev` whenever
`s_in ∉ badS`, `e_in ∉ badIn`, and the key admits bounded-error witnesses, then the probability of
`ev` is at most the sum of these five separately bounded tails. -/
private theorem toOuterMeasure_autEvalKey_bind_le {m q ℓ_g ℓ_ak ℓ_ks n : ℕ} [NeZero q]
    {α_mask α_in : Type} [Fintype α_mask] [Nonempty α_mask]
    (b_g b_ak b_ks B_rgsw B_ak B_lweks : ℕ)
    (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF α_in)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (akErrLaw : PMF ((Fin ℓ_ak → Negacyclic ℤ (2 ^ m)) × (Fin ℓ_ak → Negacyclic ℤ (2 ^ m))))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (badS : Set (Fin n → ℤ)) (badIn : Set α_in) (δ_s δ_in δ_bk δ_ak δ_ksk : ℝ≥0) (ev : Set Bool)
    (cont : (Fin n → ℤ) → Negacyclic (ZMod q) (2 ^ m) → α_mask → α_in →
      AutEvalKey m n q ℓ_g ℓ_ak ℓ_ks → PMF Bool)
    (hs : sInLaw.toOuterMeasure badS ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hak : akErrLaw.toOuterMeasure
      {err | ¬ ∀ j i, |(err.1 j).coeffs i| ≤ B_ak ∧ |(err.2 j).coeffs i| ≤ B_ak} ≤ δ_ak)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk)
    (hgood : ∀ s_in S a_in e_in ek, s_in ∉ badS → e_in ∉ badIn →
      (∃ (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
        (e₅ e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m)),
        IsAutBootKey b_g b_ak S s_in ek.abk e₀ e₁ e₅ e_neg ∧
        (∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw) ∧ (∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw) ∧
        (∀ j i, |(e₅ j).coeffs i| ≤ B_ak) ∧ (∀ j i, |(e_neg j).coeffs i| ≤ B_ak)) →
      (∃ e_ksk : Fin (2 ^ m) → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) S.coeffs ek.ksk e_ksk ∧
        ∀ j r, |e_ksk j r| ≤ B_lweks) →
      (cont s_in S a_in e_in ek).toOuterMeasure ev ≤ 0) :
    ((do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_in ← PMF.uniformOfFintype α_mask
      let e_in ← inErrLaw
      let ek ← autEvalKeyLaw b_g b_ak b_ks S s_in bkErrLaw akErrLaw kskErrLaw
      cont s_in S a_in e_in ek).toOuterMeasure ev).toNNReal ≤
      δ_s + δ_in + δ_bk + δ_ak + δ_ksk := by
  refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq rfl
  simp only [ENNReal.coe_add]
  have hinner (s_in : Fin n → ℤ) (S : Negacyclic (ZMod q) (2 ^ m)) (a_in : α_mask) (e_in : α_in)
      (hs_in : s_in ∉ badS) (he_in : e_in ∉ badIn) :
      ((autEvalKeyLaw b_g b_ak b_ks S s_in bkErrLaw akErrLaw kskErrLaw).bind
        (cont s_in S a_in e_in)).toOuterMeasure ev ≤ (δ_bk : ℝ≥0∞) + δ_ak + δ_ksk := by
    simp only [autEvalKeyLaw, autBootKeyLaw, pmf_norm]
    refine (toOuterMeasure_rgswVec_bind_le b_g B_rgsw S
      (fun i => negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val) bkErrLaw δ_bk (δ_ak + δ_ksk)
      ev _ hbk fun bk ⟨e₀, e₁, hbk_ek, he₀, he₁⟩ => ?_).trans_eq
      (by rw [ENNReal.coe_add, ENNReal.coe_add, add_assoc])
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a₅ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_neg =>
      (PMF.toOuterMeasure_bind_le_add akErrLaw _ _ ev (δ_ksk : ℝ≥0∞) fun akErr _ hakErr =>
        toOuterMeasure_lweKskLaw_bind_le b_ks B_lweks (fun i => (s_in i : ZMod q)) S.coeffs
          kskErrLaw δ_ksk ev _ hksk fun ksk hksk_ek =>
          hgood s_in S a_in e_in _ hs_in he_in
            ⟨e₀, e₁, akErr.1, akErr.2,
              ⟨hbk_ek, isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩,
              he₀, he₁, fun j i => (not_not.mp hakErr j i).1,
              fun j i => (not_not.mp hakErr j i).2⟩
            hksk_ek).trans
        (add_le_add hak le_rfl)
  simp only [pmf_norm]
  refine (PMF.toOuterMeasure_bind_le_add sInLaw _ badS ev
      ((δ_in : ℝ≥0∞) + δ_bk + δ_ak + δ_ksk) fun s_in _ hs_in =>
    PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun S =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
    (PMF.toOuterMeasure_bind_le_add inErrLaw _ badIn ev ((δ_bk : ℝ≥0∞) + δ_ak + δ_ksk)
        fun e_in _ he_in => hinner s_in S a_in e_in hs_in he_in).trans
      ((add_le_add hin le_rfl).trans_eq (by ring))).trans
    ((add_le_add hs le_rfl).trans_eq (by ring))

/-- Decoding-failure bound for automorphic TFHE bootstrapping: for `1 ≤ m`, under the gadget
conditions (`hq_g`, `hq_ak`, `hq_ks`), a negacyclic lookup table `f` with `f mSlot` encoding
`outMsg`, flatness of `f` within radius
`2 * 2 ^ m / q * B_in + mSlot.val * (q % (2 * 2 ^ m)) / q + 1 / 2 + S₁` around `mSlot`, and the
strict noise budget `2 * p * autPBSNoiseBound ... + 2 * (p - 1) * (q % p) < q` (unsatisfiable once
the worst-case bound reaches `q / (2 * p)`), the success probability of `autPBSDecodeErrorGame` is
at most `δ_s + δ_in + δ_bk + δ_ak + δ_ksk`, where these bound the probabilities that
`∑ i, |s_in i| > S₁`, `|e_in| > B_in`, or some key error coefficient exceeds `B_rgsw`, `B_ak`, or
`B_lweks`. The budget uses the bound values, not the realized noise. -/
theorem succProbability_autPBSDecodeErrorGame_le {m q ℓ_g ℓ_ak ℓ_ks n p : ℕ} [NeZero q]
    [NeZero p] (hm : 1 ≤ m) (b_g b_ak b_ks B_in S₁ B_rgsw B_ak B_lweks : ℕ)
    (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (akErrLaw : PMF ((Fin ℓ_ak → Negacyclic ℤ (2 ^ m)) × (Fin ℓ_ak → Negacyclic ℤ (2 ^ m))))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : ZMod (2 * 2 ^ m)) (outMsg : ZMod p)
    (hfout : f mSlot = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (htol : ∀ δ : ℤ, |(δ : ℚ)| ≤ 2 * (2 ^ m : ℚ) / q * B_in +
        (mSlot.val : ℚ) * ((q % (2 * 2 ^ m) : ℕ) : ℚ) / q + (1 / 2 + S₁) →
      f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot)
    (hbudget : 2 * p * autPBSNoiseBound m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_lweks +
      2 * (p - 1) * (q % p) < q)
    (δ_s δ_in δ_bk δ_ak δ_ksk : ℝ≥0)
    (hs : sInLaw.toOuterMeasure {s | ¬ ∑ i, |s i| ≤ (S₁ : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hak : akErrLaw.toOuterMeasure
      {err | ¬ ∀ j i, |(err.1 j).coeffs i| ≤ B_ak ∧ |(err.2 j).coeffs i| ≤ B_ak} ≤ δ_ak)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (autPBSDecodeErrorGame b_g b_ak b_ks sInLaw sRLWELaw inErrLaw bkErrLaw akErrLaw kskErrLaw f
      mSlot outMsg).succProbability ≤ δ_s + δ_in + δ_bk + δ_ak + δ_ksk := by
  change ((autPBSDecodeErrorGame b_g b_ak b_ks sInLaw sRLWELaw inErrLaw bkErrLaw akErrLaw
    kskErrLaw f mSlot outMsg) true).toNNReal ≤ _
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine toOuterMeasure_autEvalKey_bind_le b_g b_ak b_ks B_rgsw B_ak B_lweks sInLaw sRLWELaw
    inErrLaw bkErrLaw akErrLaw kskErrLaw _ _ δ_s δ_in δ_bk δ_ak δ_ksk {true} _ hs hin hbk hak hksk
    fun s_in S a_in e_in ek hs_in he_in ⟨e₀, e₁, e₅, e_neg, habk, he₀, he₁, he₅, he_neg⟩
      ⟨e_ksk, hksk_ek, he_ksk⟩ => ?_
  have hS : ∑ i, |(s_in i : ℚ)| ≤ S₁ := by exact_mod_cast not_not.mp hs_in
  have hE : |(e_in : ℚ)| ≤ B_in := by exact_mod_cast not_not.mp he_in
  have hk : ∃ k : ℤ,
      |(2 * 2 ^ m : ℚ) / q * (((mSlot.val : ℤ) * (q / (2 * 2 ^ m) : ℕ) + e_in : ℤ) : ℚ) -
        ((mSlot.val : ℚ) + (k : ℚ) * (2 * 2 ^ m : ℚ))| ≤
      2 * (2 ^ m : ℚ) / q * B_in + (mSlot.val : ℚ) * ((q % (2 * 2 ^ m) : ℕ) : ℚ) / q := by
    refine ⟨0, ?_⟩
    have h := abs_scaled_div_sub_le (q := q) (p := 2 * 2 ^ m) mSlot.val e_in
    push_cast at h ⊢
    rw [zero_mul, add_zero]
    refine h.trans ?_
    gcongr
  have hdec := autPBS_decode_correct hm b_g b_ak b_ks B_rgsw B_ak B_lweks hq_g hq_ak hq_ks S s_in
    ek.abk e₀ e₁ e₅ e_neg habk he₀ he₁ he₅ he_neg ek.ksk e_ksk hksk_ek he_ksk f hf _ mSlot _ _
    outMsg (phase_lweEncrypt (fun i => (s_in i : ZMod q)) a_in _) hk
    (fun δ hδ => htol δ (by linarith)) hfout hbudget
  dsimp only
  rw [hdec, show (pure (decide (outMsg ≠ outMsg)) : PMF Bool) = PMF.pure _ from rfl,
    PMF.toOuterMeasure_pure_apply]
  simp

/-- With `2 * 2 ^ m ∣ q`, the scaled phase `2 * 2 ^ m / q * μ` of slot `mSlot` shifted by `q / 2`
equals the canonical residue of `mSlot + 2 ^ m` up to a multiple of `2 * 2 ^ m`. -/
private theorem exists_halfModulus_scaled_eq {m q : ℕ} [NeZero q] (hdq : 2 * 2 ^ m ∣ q)
    (mSlot : ZMod (2 * 2 ^ m)) :
    ∃ k : ℤ,
      |(2 * 2 ^ m : ℚ) / q * (((mSlot.val : ℤ) * (q / (2 * 2 ^ m) : ℕ) + (q / 2 : ℕ) : ℤ) : ℚ) -
        (((mSlot + ((2 ^ m : ℕ) : ZMod (2 * 2 ^ m))).val : ℚ) + (k : ℚ) * (2 * 2 ^ m : ℚ))| ≤
        0 := by
  obtain ⟨c, hc⟩ := hdq
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (mSlot + ((2 ^ m : ℕ) : ZMod (2 * 2 ^ m))).val +
      2 * 2 ^ m * K = mSlot.val + 2 ^ m := by
    rw [ZMod.val_add, ZMod.val_natCast,
      Nat.mod_eq_of_lt (lt_mul_of_one_lt_left (Nat.two_pow_pos m) one_lt_two)]
    exact ⟨_, Nat.mod_add_div _ _⟩
  refine ⟨K, ?_⟩
  have hKq : ((mSlot + ((2 ^ m : ℕ) : ZMod (2 * 2 ^ m))).val : ℚ) + 2 * 2 ^ m * K =
      mSlot.val + 2 ^ m := by exact_mod_cast hK
  have hc0 : (c : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr fun h => NeZero.ne q (by rw [hc, h, mul_zero])
  subst hc
  rw [Nat.mul_div_cancel_left _ (by positivity), show 2 * 2 ^ m * c / 2 = 2 ^ m * c by
    rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos], abs_nonpos_iff, sub_eq_zero]
  push_cast at hKq ⊢
  field_simp
  linarith

/-- Exact `= 1` decoding failure under the half-modulus input shift: when `1 ≤ m`,
`2 * 2 ^ m ∣ q`, the gadget conditions (`hq_g`, `hq_ak`, `hq_ks`) hold, `f` is a negacyclic LUT
(`IsNegacyclicLUT`) with `hfout : f mSlot = outMsg.val * (q / p)` and flatness `htol` on radius
`1 / 2 + S₁` around `mSlot`, `hne : outMsg ≠ -outMsg`, `inErrLaw` is the point mass at `q / 2`,
the secret and key-error laws are supported within the thresholds `S₁`, `B_rgsw`, `B_ak`,
`B_lweks`, and the noise budget `hbudget` holds, the shifted slot `mSlot + 2 ^ m` evaluates to
`-f mSlot`, which decodes to `-outMsg`, so `autPBSDecodeErrorGame` fails for every sample. -/
theorem succProbability_autPBSDecodeErrorGame_halfModulus_eq_one {m q ℓ_g ℓ_ak ℓ_ks n p : ℕ}
    [NeZero q] [NeZero p] (hm : 1 ≤ m) (b_g b_ak b_ks S₁ B_rgsw B_ak B_lweks : ℕ)
    (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (akErrLaw : PMF ((Fin ℓ_ak → Negacyclic ℤ (2 ^ m)) × (Fin ℓ_ak → Negacyclic ℤ (2 ^ m))))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ)) (hdq : 2 * 2 ^ m ∣ q)
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hs_supp : ∀ s ∈ sInLaw.support, ∑ i, |s i| ≤ (S₁ : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ k j i, |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
    (hak_supp : ∀ err ∈ akErrLaw.support,
      ∀ j i, |(err.1 j).coeffs i| ≤ B_ak ∧ |(err.2 j).coeffs i| ≤ B_ak)
    (hksk_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ B_lweks)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : ZMod (2 * 2 ^ m)) (outMsg : ZMod p)
    (hfout : f mSlot = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q)) (hne : outMsg ≠ -outMsg)
    (hbudget : 2 * p * autPBSNoiseBound m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_lweks +
      2 * (p - 1) * (q % p) < q)
    (htol : ∀ δ : ℤ, |(δ : ℚ)| ≤ 1 / 2 + S₁ → f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot) :
    (autPBSDecodeErrorGame b_g b_ak b_ks sInLaw sRLWELaw (PMF.pure ((q / 2 : ℕ) : ℤ)) bkErrLaw
      akErrLaw kskErrLaw f mSlot outMsg).succProbability = 1 := by
  let g := autPBSDecodeErrorGame b_g b_ak b_ks sInLaw sRLWELaw (PMF.pure ((q / 2 : ℕ) : ℤ))
    bkErrLaw akErrLaw kskErrLaw f mSlot outMsg
  have hnn : (g.toOuterMeasure {false}).toNNReal ≤ 0 + 0 + 0 + 0 + 0 := by
    let z {α : Type} {μ : PMF α} {P : α → Prop} (h : ∀ x ∈ μ.support, P x) :
        μ.toOuterMeasure {x | ¬ P x} ≤ 0 :=
      (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hx => not_not.mpr (h _ hx)).le
    refine toOuterMeasure_autEvalKey_bind_le b_g b_ak b_ks B_rgsw B_ak B_lweks sInLaw sRLWELaw _
      bkErrLaw akErrLaw kskErrLaw {s | ¬ ∑ i, |s i| ≤ (S₁ : ℤ)} {e | e ≠ ((q / 2 : ℕ) : ℤ)}
      0 0 0 0 0 {false} _ (z hs_supp) (by simp) (z hbk_supp) (z hak_supp) (z hksk_supp)
      fun s_in S a_in e_in ek hs_in he_in ⟨e₀, e₁, e₅, e_neg, habk, he₀, he₁, he₅, he_neg⟩
        ⟨e_ksk, hksk_ek, he_ksk⟩ => ?_
    obtain rfl := not_ne_iff.mp he_in
    have hS : ∑ i, |(s_in i : ℚ)| ≤ S₁ := by exact_mod_cast not_not.mp hs_in
    have hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ 0 + (1 / 2 + ∑ i, |(s_in i : ℚ)|) →
        f (mSlot + ((2 ^ m : ℕ) : ZMod (2 * 2 ^ m)) + (δ : ZMod (2 * 2 ^ m))) =
          f (mSlot + ((2 ^ m : ℕ) : ZMod (2 * 2 ^ m))) := fun δ hδ => by
      rw [add_right_comm, hf, hf, htol δ (by linarith)]
    obtain ⟨e_out, hph, hbd⟩ := autPBS_correct hm b_g b_ak b_ks B_rgsw B_ak B_lweks hq_g hq_ak
      hq_ks S s_in ek.abk e₀ e₁ e₅ e_neg habk he₀ he₁ he₅ he_neg ek.ksk e_ksk hksk_ek he_ksk f hf
      _ _ _ 0 (phase_lweEncrypt _ _ _) (exists_halfModulus_scaled_eq hdq mSlot) hflat
    have hM : |-((outMsg.val : ℕ) : ℤ)| ≤ ((p - 1 : ℕ) : ℤ) := by
      rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
      exact Int.ofNat_le.mpr (Nat.le_sub_one_of_lt (ZMod.val_lt outMsg))
    have hdec : ZMod.modulusSwitch p ((autPBS b_g b_ak b_ks ek.abk ek.ksk f
        (lweEncrypt (fun i => (s_in i : ZMod q)) a_in
          (((mSlot.val : ℤ) * (q / (2 * 2 ^ m) : ℕ) + ((q / 2 : ℕ) : ℤ) : ℤ) : ZMod q))).phase
        (fun i => (s_in i : ZMod q))) = -outMsg := by
      rw [hph, hf, hfout, show -((((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q)) + (e_out : ZMod q)
        = ((((q / p : ℕ) : ℤ) * -((outMsg.val : ℕ) : ℤ) + e_out : ℤ) : ZMod q) by
          push_cast
          ring,
        ZMod.modulusSwitch_scale_add_eq hM hbd (by linarith [mul_comm (q % p) (p - 1)])]
      push_cast
      rw [ZMod.natCast_zmod_val]
    dsimp only
    rw [hdec]
    simp [hne.symm]
  have hfail : g.failProbability ≤ 0 := by
    rw [Game.failProbability, ← PMF.toOuterMeasure_apply_singleton]
    exact hnn.trans (by simp)
  exact le_antisymm (Game.succProbability_le_one g)
    (by simpa only [tsub_zero] using Game.one_sub_le_succProbability_of_failProbability_le hfail)

/-! ### Sub-Gaussian key errors -/

/-- Exponential decoding-failure bound for automorphic TFHE bootstrapping under sub-Gaussian key
errors: the RGSW, automorphism-key, and key-switching errors are independent coefficients
`val x` with `x` drawn from finite laws that are sub-Gaussian with variance proxies `σ_bk ^ 2`,
`σ_ak ^ 2`, and `σ_ksk ^ 2` (the automorphism-key coefficients of `(ak5, akNeg)` are indexed by
`RGSWCoeffIdx (2 ^ m) ℓ_ak`, with `isBody = false` for `ak5`). Under the hypotheses of
`succProbability_autPBSDecodeErrorGame_le`, the success probability of `autPBSDecodeErrorGame` is
at most `δ_s + δ_in` plus, for each key family with `N` coefficients and threshold `B`,
`N * (2 * exp (-(B + 1)² / (2 * σ²)))`. -/
theorem succProbability_autPBSDecodeErrorGame_le_of_subgaussian {m q ℓ_g ℓ_ak ℓ_ks n p : ℕ}
    [NeZero q] [NeZero p] {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (hm : 1 ≤ m) (b_g b_ak b_ks B_in S₁ B_rgsw B_ak B_lweks : ℕ)
    (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF ℤ) (val : Ω → ℤ) (μ_bk : Fin n → RGSWCoeffIdx (2 ^ m) ℓ_g → PMF Ω)
    (μ_ak : RGSWCoeffIdx (2 ^ m) ℓ_ak → PMF Ω) (μ_ksk : Fin (2 ^ m) × Fin ℓ_ks → PMF Ω)
    (σ_bk σ_ak σ_ksk : ℝ≥0)
    (hsub_bk : ∀ k idx,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_bk ^ 2) (μ_bk k idx).toMeasure)
    (hsub_ak : ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_ak ^ 2) (μ_ak idx).toMeasure)
    (hsub_ksk : ∀ jr,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_ksk ^ 2) (μ_ksk jr).toMeasure)
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : ZMod (2 * 2 ^ m)) (outMsg : ZMod p)
    (hfout : f mSlot = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (htol : ∀ δ : ℤ, |(δ : ℚ)| ≤ 2 * (2 ^ m : ℚ) / q * B_in +
        (mSlot.val : ℚ) * ((q % (2 * 2 ^ m) : ℕ) : ℚ) / q + (1 / 2 + S₁) →
      f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot)
    (hbudget : 2 * p * autPBSNoiseBound m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_lweks +
      2 * (p - 1) * (q % p) < q)
    (δ_s δ_in : ℝ≥0)
    (hs : sInLaw.toOuterMeasure {s | ¬ ∑ i, |s i| ≤ (S₁ : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    (autPBSDecodeErrorGame b_g b_ak b_ks sInLaw sRLWELaw inErrLaw (bkErrLawOfCoeff val μ_bk)
      ((Probability.PMF.pi μ_ak).map fun ω => (rgswErrPoly₀ val ω, rgswErrPoly₁ val ω))
      ((Probability.PMF.pi μ_ksk).map fun ω j r => val (ω (j, r))) f mSlot
      outMsg).succProbability ≤
      δ_s + δ_in +
        Real.toNNReal ((2 * n * ℓ_g * 2 ^ m : ℝ) *
          (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal ((2 * ℓ_ak * 2 ^ m : ℝ) *
          (2 * Real.exp (-((B_ak + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ak : ℝ) ^ 2)))) +
        Real.toNNReal ((2 ^ m * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2)))) := by
  refine succProbability_autPBSDecodeErrorGame_le hm b_g b_ak b_ks B_in S₁ B_rgsw B_ak B_lweks
    sInLaw sRLWELaw inErrLaw _ _ _ hq_g hq_ak hq_ks f hf mSlot outMsg hfout htol hbudget δ_s δ_in
    _ _ _ hs hin ?_ ?_ ?_
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      bkErrLawOfCoeff_tail_subgaussian_le val μ_bk σ_bk B_rgsw hsub_bk
  · refine (Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ_ak val σ_ak B_ak hsub_ak _ _
      fun ω hω hall => absurd (fun j i => ⟨hall ⟨false, j, i⟩, hall ⟨true, j, i⟩⟩) hω).trans_eq ?_
    simp only [card_rgswCoeffIdx, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  · refine (Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ_ksk val σ_ksk B_lweks
      hsub_ksk _ _ fun ω hω hall => absurd (fun j r => hall (j, r)) hω).trans_eq ?_
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-! ### Witnesses -/

/-- Every secret in the support of the uniform law on `[-B, B]^n` has `ℓ₁` norm at most `n * B`. -/
private theorem sum_abs_le_of_mem_support_sampleBox {n B : ℕ} {s : Fin n → ℤ}
    (hs : s ∈ (ProbComp.eval (sampleBox (Fin n) B)).support) :
    ∑ i, |s i| ≤ ((n * B : ℕ) : ℤ) := by
  have h := mem_support_eval_sampleBox_iff.mp hs
  calc ∑ i, |s i| ≤ ∑ _i : Fin n, (B : ℤ) := Finset.sum_le_sum fun i _ => h i
    _ = ((n * B : ℕ) : ℤ) := by simp

/-- Negacyclic lookup table on `ZMod 16` with values in `ZMod (2 ^ 24)`: `q / 4` on `[1, 7]`,
`-(q / 4)` on `[9, 15]`, and `0` at `0` and `8`. -/
private def witLUT (k : ZMod (2 * 2 ^ 3)) : ZMod 16777216 :=
  if k.val = 0 ∨ k.val = 8 then 0 else if k.val < 8 then 4194304 else -4194304

private theorem isNegacyclicLUT_witLUT : IsNegacyclicLUT (2 ^ 3) 16777216 witLUT := by
  intro k
  fin_cases k <;> decide

private theorem witLUT_flat (δ : ℤ) (hδ : |(δ : ℚ)| < 3) :
    witLUT (4 + (δ : ZMod (2 * 2 ^ 3))) = witLUT 4 := by
  have h : |δ| < 3 := by exact_mod_cast hδ
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  interval_cases δ <;> decide

/-- `±1` fair-coin coefficient value. -/
private def coinVal (x : Bool) : ℤ := if x then 1 else -1

-- Joint-satisfiability instantiation of the sub-Gaussian bound (`m = 3`, `n = 1`, `p = 4`,
-- `q = 2 ^ 24`, base-`2` gadgets of length `24`, uniform ternary secret, uniform `{-1, 0, 1}`
-- input error, `±1` coin key errors with `σ = 1`, thresholds `61`): yields a closed PMF tail
-- bound strictly below `1` (the actual failure probability here is `0`, since `±1` errors stay
-- within `61`).
private example :
    (autPBSDecodeErrorGame 1 1 1 (ProbComp.eval (sampleBox (Fin 1) 1))
      (PMF.uniformOfFintype (Negacyclic (ZMod 16777216) (2 ^ 3)))
      ((ProbComp.eval (sampleBox (Fin 1) 1)).map fun e => e 0)
      (bkErrLawOfCoeff coinVal fun (_ : Fin 1) (_ : RGSWCoeffIdx (2 ^ 3) 24) =>
        PMF.uniformOfFintype Bool)
      ((Probability.PMF.pi fun _ : RGSWCoeffIdx (2 ^ 3) 24 => PMF.uniformOfFintype Bool).map
        fun ω => (rgswErrPoly₀ coinVal ω, rgswErrPoly₁ coinVal ω))
      ((Probability.PMF.pi fun _ : Fin (2 ^ 3) × Fin 24 => PMF.uniformOfFintype Bool).map
        fun ω j r => coinVal (ω (j, r)))
      witLUT 4 (1 : ZMod 4)).succProbability < 1 := by
  refine lt_of_le_of_lt (succProbability_autPBSDecodeErrorGame_le_of_subgaussian (by norm_num)
    1 1 1 1 (1 * 1) 61 61 61 _ _ _ coinVal _ _ _ 1 1 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) (by norm_num)
    (by norm_num) (by norm_num) witLUT isNegacyclicLUT_witLUT 4 1 (by decide)
    (fun δ hδ => witLUT_flat δ (hδ.trans_lt (by norm_num))) (by decide) 0 0
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ h => not_not.mpr (sum_abs_le_of_mem_support_sampleBox h)).le
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ he =>
      not_not.mpr <| by
        obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
        exact mem_support_eval_sampleBox_iff.mp hs 0).le) ?_
  have hexp : (1923 : ℝ) < Real.exp 1922 := by
    linarith [Real.add_one_lt_exp (x := 1922) (by norm_num)]
  rw [← NNReal.coe_lt_coe]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity)]
  rw [show -(62 : ℝ) ^ 2 / (2 * 1 ^ 2) = -1922 by norm_num, Real.exp_neg]
  have hpos := Real.exp_pos 1922
  rw [← div_eq_mul_inv]
  field_simp
  nlinarith

-- Negative instantiation of the half-modulus theorem (`m = 3`, `n = 1`, `p = 4`, `q = 2 ^ 24`,
-- uniform ternary secret, noiseless keys): the input shift `q / 2` moves slot `4` to slot `12`,
-- where `witLUT` encodes `-1 ≠ 1`, so decoding fails with probability exactly `1`.
private example :
    (autPBSDecodeErrorGame (ℓ_g := 24) (ℓ_ak := 24) (ℓ_ks := 24) 1 1 1
      (ProbComp.eval (sampleBox (Fin 1) 1))
      (PMF.uniformOfFintype (Negacyclic (ZMod 16777216) (2 ^ 3)))
      (PMF.pure ((16777216 / 2 : ℕ) : ℤ)) (PMF.pure (0, 0)) (PMF.pure (0, 0)) (PMF.pure 0)
      witLUT 4 (1 : ZMod 4)).succProbability = 1 :=
  succProbability_autPBSDecodeErrorGame_halfModulus_eq_one (by norm_num) 1 1 1 (1 * 1) 0 0 0 _ _
    _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hs => sum_abs_le_of_mem_support_sampleBox hs)
    (fun _ he => by simp_all) (fun _ he => by simp_all) (fun _ he => by simp_all)
    witLUT isNegacyclicLUT_witLUT 4 1 (by decide) (by decide) (by decide)
    (fun δ hδ => witLUT_flat δ (hδ.trans_lt (by norm_num)))

end Cslib.Crypto.RLWE.TFHE
