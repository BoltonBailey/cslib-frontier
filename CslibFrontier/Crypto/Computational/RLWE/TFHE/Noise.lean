/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Encoding
public import CslibFrontier.Crypto.Game

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.PMFSwap

/-!
# Bootstrapping Noise-Margin Regimes, Refresh Invariants, and Error Bounds for TFHE

Establishes concrete decoding-margin regimes, depth-independent refresh invariance, and `< 1` /
`= 1` probabilistic decoding-error bounds over `CslibFrontier.Crypto.Computational.RLWE.TFHE`:

1. **Scaled decoding and iterated refresh**: `pbsNoiseMarginOK`, `pbs_decode_correct_of_scaled`,
   and the depth-independent iterated bootstrapping invariant `pbsIter` / `pbs_iter_correct`.
2. **Probabilistic decoding-error game**: `pbsDecodeErrorGame` (wired with `tfheEvalKeyLaw`),
   the union-bound upper bound `succProbability_pbsDecodeErrorGame_le` (`< 1` regime whenever tail
   probabilities sum below `1`), and exact `= 1` half-modulus overflow sharpness
   `succProbability_pbsDecodeErrorGame_halfModulus_eq_one` (paired with
   `ZMod.modulusSwitch_halfStep_eq_one` / `ZMod.modulusSwitch_halfStep_ne_zero` in
   `CslibFrontier.Foundations.Data.ZMod.ModulusSwitch`).

## Scope

Purely correctness and noise-overflow probability bounds for the TFHE primitives in `RLWE.TFHE`.
No computational hardness assumptions or primary-source locators are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.pbsNoiseMarginOK`: decidable `2 * p * B + 2 * (p - 1) * (q % p) < q`
  modulus-switching noise margin predicate.
* `Cslib.Crypto.RLWE.TFHE.pbsIter`: iterated programmable bootstrapping state transition.
* `Cslib.Crypto.RLWE.TFHE.pbsDecodeErrorGame`: probabilistic decoding-failure experiment under
  arbitrary input, bootstrapping-key, and key-switching-key error distributions.

## Main results

* `Cslib.Crypto.RLWE.TFHE.pbs_decode_correct_of_scaled`: post-PBS `ZMod.modulusSwitch` recovery
  under `pbsNoiseMarginOK`.
* `Cslib.Crypto.RLWE.TFHE.exists_abs_scaled_div_sub_le`: `k_wrap = 0` existential corollary of
  `abs_scaled_div_sub_le` for bounded integer input error.
* `Cslib.Crypto.RLWE.TFHE.pbs_iter_correct`: depth-independent `pbsNoiseBound` refresh invariant.
* `Cslib.Crypto.RLWE.TFHE.toOuterMeasure_lweKskLaw_bind_le`: tail union bound for sampling an
  LWE key-switching key from `lweKskLaw`.
* `Cslib.Crypto.RLWE.TFHE.toOuterMeasure_rgswVec_bind_le`: tail union bound for sampling a vector
  of `RGSWCiphertext`s from `rgswVecLaw`.
* `Cslib.Crypto.RLWE.TFHE.toOuterMeasure_tfheEvalKey_secret_bind_le`,
  `Cslib.Crypto.RLWE.TFHE.toOuterMeasure_tfheEvalKey_bind_le`: four-tail and three-tail union bounds
  over `(s_in, S, mask, inErr, ek)` sampling via `tfheEvalKeyLaw`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_pbsDecodeErrorGame_le`: `δ_in + δ_bk + δ_ksk` tail
  union bound.
* `Cslib.Crypto.RLWE.TFHE.halfModulus_lwe_phase`,
  `Cslib.Crypto.RLWE.TFHE.exists_halfModulus_scaled_eq`,
  `Cslib.Crypto.RLWE.TFHE.modulusSwitch_neg_scaled_add_eq`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_pbsDecodeErrorGame_halfModulus_eq_one`: half-modulus
  phase-shift identities, negated scaled-message recovery, and exact `= 1` half-modulus
  input-overflow failure.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability
open scoped NNReal ENNReal

/-- Decidability margin predicate guaranteeing deterministic `ZMod.modulusSwitch p` decoding after
TFHE bootstrapping under bounded `RGSW` and `LWEKeySwitchKey` error
(`2 * p * B + 2 * (p - 1) * (q % p) < q`). -/
@[expose] def pbsNoiseMarginOK (n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q : ℕ) : Prop :=
  2 * p * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks + 2 * (p - 1) * (q % p) < q

/-- Scaled-phase bootstrapping decoding correctness: combines `pbs_correct_of_scaled` with
`ZMod.modulusSwitch_scale_add_eq` whenever `pbsNoiseMarginOK` holds. -/
theorem pbs_decode_correct_of_scaled {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero p]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool) (bk : Fin n → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (heksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct_in : LWECiphertext n q) (m : ZMod (2 * d)) (e_in : ℤ)
    (hph : ct_in.phase (binarySecret q s_in) = ↑(↑m.val * ↑(q / (2 * d)) + e_in))
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑d / ↑q * |(e_in : ℚ)| + ↑m.val * ↑(q % (2 * d)) / ↑q +
        (1 + ↑(BitString.weight s_in)) / 2 →
      f (m + ↑δ) = f m)
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q) :
    ZMod.modulusSwitch p ((pbs b_g b_ks bk ksk f ct_in).phase (binarySecret q s_in)) = outMsg ∧
      ∃ e_out : ℤ,
        (pbs b_g b_ks bk ksk f ct_in).phase (binarySecret q s_in) = f m + ↑e_out ∧
        |e_out| ≤ ↑(pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) := by
  have : NeZero q := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hmargin)⟩
  exact ⟨pbs_decode_correct b_g b_ks B_rgsw B_lweks hq_bg hq_ks S s_in bk e₀ e₁ hbk he₀ he₁ ksk
      e_ksk hksk heksk f hf ct_in m _ _ outMsg hph (by
        simpa only [Nat.cast_mul, Nat.cast_ofNat, Int.cast_add, Int.cast_mul, Int.cast_natCast]
          using abs_scaled_div_sub_le (q := q) (p := 2 * d) m.val e_in) htol hfout hmargin,
    pbs_correct_of_scaled b_g b_ks B_rgsw B_lweks hq_bg hq_ks S s_in bk e₀ e₁ hbk he₀ he₁ ksk
      e_ksk hksk heksk f hf ct_in m e_in hph htol⟩

/-- Apply `t` sequential TFHE programmable bootstrapping steps driven by lookup tables `funs`. -/
@[expose] def pbsIter {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (funs : ℕ → ZMod (2 * d) → ZMod q) : ℕ → LWECiphertext n q → LWECiphertext n q
  | 0, ct => ct
  | t + 1, ct => pbs b_g b_ks bk ksk (funs t) (pbsIter b_g b_ks bk ksk funs t ct)

/-- Depth-independent refresh invariant for iterated TFHE bootstrapping: if every intermediate
lookup table outputs a scaled `ZMod (2 * d)` plaintext within the `max B_init pbsNoiseBound` drift
window, then after `t ≥ 1` steps the phase noise remains bounded by `pbsNoiseBound` (independent
of `t`). -/
theorem pbs_iter_correct {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks B_init : ℕ)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool) (bk : Fin n → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (heksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (funs : ℕ → ZMod (2 * d) → ZMod q) (msgs : ℕ → ZMod (2 * d))
    (hf_lut : ∀ r, IsNegacyclicLUT d q (funs r))
    (hf_next : ∀ r, funs r (msgs r) = (↑(↑(msgs (r + 1)).val * ↑(q / (2 * d)) : ℤ) : ZMod q))
    (htol : ∀ r (e_cur : ℤ),
      |e_cur| ≤ max (B_init : ℤ) ↑(pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) →
      ∀ δ : ℤ,
        |(δ : ℚ)| ≤ 2 * ↑d / ↑q * |(e_cur : ℚ)| + ↑(msgs r).val * ↑(q % (2 * d)) / ↑q +
          (1 + ↑(BitString.weight s_in)) / 2 →
        funs r (msgs r + ↑δ) = funs r (msgs r))
    (ct₀ : LWECiphertext n q) (e₀_in : ℤ)
    (hph₀ : ct₀.phase (binarySecret q s_in) = ↑(↑(msgs 0).val * ↑(q / (2 * d)) + e₀_in))
    (he₀_bd : |e₀_in| ≤ B_init) (t : ℕ) :
    ∃ e_t : ℤ,
      (pbsIter b_g b_ks bk ksk funs t ct₀).phase (binarySecret q s_in) =
        ↑(↑(msgs t).val * ↑(q / (2 * d)) + e_t) ∧
      |e_t| ≤ max (B_init : ℤ) ↑(pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) ∧
      (0 < t → |e_t| ≤ ↑(pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) := by
  induction t with
  | zero => exact ⟨e₀_in, hph₀, he₀_bd.trans (le_max_left _ _), fun h => (Nat.not_lt_zero 0 h).elim⟩
  | succ r ih =>
    obtain ⟨e_r, hph_r, hbd_r, _⟩ := ih
    obtain ⟨e_next, hph_next, hbd_next⟩ := pbs_correct_of_scaled b_g b_ks B_rgsw B_lweks
      hq_bg hq_ks S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk heksk (funs r) (hf_lut r)
      (pbsIter b_g b_ks bk ksk funs r ct₀) (msgs r) e_r hph_r (htol r e_r hbd_r)
    exact ⟨e_next, by simpa only [pbsIter, hf_next r, Int.cast_add] using hph_next,
      hbd_next.trans (le_max_right _ _), fun _ => hbd_next⟩

/-- Probabilistic TFHE bootstrapping decoding-error game: samples secret keys `(s_in, S)`,
input mask and error, and joint `(bk, ksk)` via `tfheEvalKeyLaw`, runs `pbs`, and checks whether
`ZMod.modulusSwitch p` fails to decode `outMsg`. -/
@[expose] noncomputable def pbsDecodeErrorGame {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e_in ← inErrLaw
  let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
  let ct_in := lweEncrypt (binarySecret q s_in) a_in ↑(↑m.val * ↑(q / (2 * d)) + e_in)
  let ct_out := pbs b_g b_ks ek.bk ek.ksk f ct_in
  pure (decide (ZMod.modulusSwitch p (ct_out.phase (binarySecret q s_in)) ≠ outMsg))

/-- Tail union bound for continuations that sample an LWE key-switching key from `lweKskLaw`. -/
theorem toOuterMeasure_lweKskLaw_bind_le {d n q ℓ_ks : ℕ} [NeZero q]
    (b_ks B_lweks : ℕ) (s_out : Fin n → ZMod q) (S_in : Fin d → ZMod q)
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (δ_ksk : ℝ≥0) (ev : Set Bool)
    (cont : LWEKeySwitchKey d n q ℓ_ks → PMF Bool)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk)
    (hgood : ∀ ksk,
      (∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks s_out S_in ksk e_ksk ∧ ∀ j r, |e_ksk j r| ≤ B_lweks) →
      (cont ksk).toOuterMeasure ev ≤ 0) :
    ((lweKskLaw b_ks s_out S_in kskErrLaw).bind cont).toOuterMeasure ev ≤ δ_ksk := by
  simp only [lweKskLaw, pmf_norm]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a_ksk => ?_
  exact (PMF.toOuterMeasure_bind_le_add kskErrLaw _ _ ev 0 fun e_ksk _ he_ksk =>
    hgood _ ⟨e_ksk, fun _ _ => phase_lweEncrypt _ _ _, not_not.mp he_ksk⟩).trans
    (by simpa only [add_zero] using hksk)

/-- Tail union bound for continuations that sample a vector of `RGSWCiphertext`s from
`rgswVecLaw`. -/
theorem toOuterMeasure_rgswVec_bind_le {d q ℓ n : ℕ} [NeZero q]
    (b_g B_rgsw : ℕ) (S : Negacyclic (ZMod q) d) (pt : Fin n → Negacyclic (ZMod q) d)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (δ_bk δ_rest : ℝ≥0) (ev : Set Bool)
    (cont : (Fin n → RGSWCiphertext d q ℓ) → PMF Bool)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hgood : ∀ bk,
      (∃ e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d,
        (∀ i, IsRGSW b_g S (pt i) (bk i) (e₀ i) (e₁ i)) ∧
        (∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw) ∧
        (∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)) →
      (cont bk).toOuterMeasure ev ≤ δ_rest) :
    ((rgswVecLaw b_g S pt bkErrLaw).bind cont).toOuterMeasure ev ≤ ↑(δ_bk + δ_rest) := by
  rw [ENNReal.coe_add]
  simp only [rgswVecLaw, pmf_norm]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a₀ =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a₁ => ?_
  exact (PMF.toOuterMeasure_bind_le_add bkErrLaw _ _ ev (δ_rest : ℝ≥0∞) fun bkErr _ hbkErr =>
    hgood _ ⟨bkErr.1, bkErr.2, fun i => isRGSW_rgswEncrypt _ _ _ (a₀ i) (a₁ i) _ _,
      fun k j i => (not_not.mp hbkErr k j i).1,
      fun k j i => (not_not.mp hbkErr k j i).2⟩).trans (add_le_add hbk le_rfl)

/-- Four-tail union bound for experiments that sample `(s_in, S)`, a uniform mask `a_in`, an input
error `e_in`, and a TFHE evaluation key `ek` from `tfheEvalKeyLaw`: if the bad secret, bad input,
and two key-error tail events have probabilities at most `δ_s`, `δ_in`, `δ_bk`, and `δ_ksk`, and the
continuation avoids `ev` whenever `s_in ∉ badS`, `e_in ∉ badIn`, and `ek` admits bounded-error
bootstrapping and key-switching witnesses, then the probability of `ev` is at most
`δ_s + δ_in + δ_bk + δ_ksk`. -/
theorem toOuterMeasure_tfheEvalKey_secret_bind_le {d q ℓ ℓ_ks n : ℕ} [NeZero q]
    {α_mask α_in : Type} [Fintype α_mask] [Nonempty α_mask]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF α_in)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (badS : Set (Fin n → Bool)) (badIn : Set α_in) (δ_s δ_in δ_bk δ_ksk : ℝ≥0) (ev : Set Bool)
    (cont : (Fin n → Bool) → Negacyclic (ZMod q) d → α_mask → α_in →
      TFHEEvalKey d n q ℓ ℓ_ks → PMF Bool)
    (hs : sInLaw.toOuterMeasure badS ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk)
    (hgood : ∀ s_in S a_in e_in ek, s_in ∉ badS → e_in ∉ badIn →
      (∃ e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d,
        IsBootstrappingKey b_g S s_in ek.bk e₀ e₁ ∧
        (∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw) ∧
        (∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)) →
      (∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ek.ksk e_ksk ∧
        ∀ j r, |e_ksk j r| ≤ B_lweks) →
      (cont s_in S a_in e_in ek).toOuterMeasure ev ≤ 0) :
    ((do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_in ← PMF.uniformOfFintype α_mask
      let e_in ← inErrLaw
      let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
      cont s_in S a_in e_in ek).toOuterMeasure ev).toNNReal ≤
      δ_s + δ_in + δ_bk + δ_ksk := by
  refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq (ENNReal.toNNReal_coe _)
  rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add]
  simp only [tfheEvalKeyLaw, bkLaw, pmf_norm]
  refine (PMF.toOuterMeasure_bind_le_add sInLaw _ badS ev
      ((δ_in : ℝ≥0∞) + δ_bk + δ_ksk) fun s_in _ hs_in =>
    PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun S =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
    (PMF.toOuterMeasure_bind_le_add inErrLaw _ badIn ev ((δ_bk : ℝ≥0∞) + δ_ksk) fun e_in _ he_in =>
      toOuterMeasure_rgswVec_bind_le b_g B_rgsw S (fun i => if s_in i then 1 else 0) bkErrLaw
        δ_bk δ_ksk ev _ hbk fun bk hbk_ek =>
      toOuterMeasure_lweKskLaw_bind_le b_ks B_lweks (binarySecret q s_in) S.coeffs kskErrLaw
        δ_ksk ev _ hksk fun ksk hksk_ek =>
      hgood s_in S a_in e_in ⟨bk, ksk⟩ hs_in he_in hbk_ek hksk_ek).trans
      ((add_le_add hin le_rfl).trans_eq (add_assoc _ _ _).symm)).trans
    ((add_le_add hs le_rfl).trans_eq (by rw [← add_assoc, ← add_assoc]))

/-- Three-tail union bound for experiments that sample `(s_in, S)`, a uniform mask `a_in`, an
input error `e_in`, and a TFHE evaluation key `ek` from `tfheEvalKeyLaw`: if the bad input event
and the two key-error tail events have probabilities at most `δ_in`, `δ_bk`, and `δ_ksk`, and the
continuation avoids `ev` whenever `e_in ∉ badIn` and `ek` admits bounded-error bootstrapping and
key-switching witnesses, then the probability of `ev` is at most `δ_in + δ_bk + δ_ksk`. -/
theorem toOuterMeasure_tfheEvalKey_bind_le {d q ℓ ℓ_ks n : ℕ} [NeZero q]
    {α_mask α_in : Type} [Fintype α_mask] [Nonempty α_mask]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF α_in)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (badIn : Set α_in) (δ_in δ_bk δ_ksk : ℝ≥0) (ev : Set Bool)
    (cont : (Fin n → Bool) → Negacyclic (ZMod q) d → α_mask → α_in →
      TFHEEvalKey d n q ℓ ℓ_ks → PMF Bool)
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk)
    (hgood : ∀ s_in S a_in e_in ek, e_in ∉ badIn →
      (∃ e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d,
        IsBootstrappingKey b_g S s_in ek.bk e₀ e₁ ∧
        (∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw) ∧
        (∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)) →
      (∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ek.ksk e_ksk ∧
        ∀ j r, |e_ksk j r| ≤ B_lweks) →
      (cont s_in S a_in e_in ek).toOuterMeasure ev ≤ 0) :
    ((do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_in ← PMF.uniformOfFintype α_mask
      let e_in ← inErrLaw
      let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
      cont s_in S a_in e_in ek).toOuterMeasure ev).toNNReal ≤ δ_in + δ_bk + δ_ksk := by
  simpa only [zero_add] using
    toOuterMeasure_tfheEvalKey_secret_bind_le b_g b_ks B_rgsw B_lweks sInLaw sRLWELaw inErrLaw
      bkErrLaw kskErrLaw ∅ badIn 0 δ_in δ_bk δ_ksk ev cont (by simp) hin hbk hksk
      fun s_in S a_in e_in ek _ => hgood s_in S a_in e_in ek

private theorem pbsDecodeErrorGame_toOuterMeasure_le {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q]
    [NeZero p] {b_g b_ks B_rgsw B_lweks : ℕ}
    {sInLaw : PMF (Fin n → Bool)} {sRLWELaw : PMF (Negacyclic (ZMod q) d)} {inErrLaw : PMF ℤ}
    {bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d))}
    {kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)}
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    {f : ZMod (2 * d) → ZMod q} (hf : IsNegacyclicLUT d q f) {m m' : ZMod (2 * d)}
    {outMsg outMsg' : ZMod p} (hfout' : f m' = (↑(↑outMsg'.val * ↑(q / p) : ℤ) : ZMod q))
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q)
    {badIn : Set ℤ} {δ_in δ_bk δ_ksk : ℝ≥0} {ev : Set Bool}
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk)
    (he' : ℤ → ℤ)
    (hph' : ∀ (s_in : Fin n → Bool) (a_in : Fin n → ZMod q) (e_in : ℤ), e_in ∉ badIn →
      (lweEncrypt (binarySecret q s_in) a_in ↑(↑m.val * ↑(q / (2 * d)) + e_in)).phase
        (binarySecret q s_in) = ↑(↑m'.val * ↑(q / (2 * d)) + he' e_in))
    (htol' : ∀ (s_in : Fin n → Bool) (e_in : ℤ), e_in ∉ badIn → ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑d / ↑q * |(he' e_in : ℚ)| + ↑m'.val * ↑(q % (2 * d)) / ↑q +
        (1 + ↑(BitString.weight s_in)) / 2 →
      f (m' + ↑δ) = f m')
    (hev : decide (outMsg' ≠ outMsg) ∉ ev) :
    ((pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw f m
      outMsg).toOuterMeasure ev).toNNReal ≤ δ_in + δ_bk + δ_ksk := by
  refine toOuterMeasure_tfheEvalKey_bind_le b_g b_ks B_rgsw B_lweks sInLaw sRLWELaw inErrLaw
    bkErrLaw kskErrLaw badIn δ_in δ_bk δ_ksk ev _ hin hbk hksk
    fun s_in S a_in e_in ek he_in ⟨e₀, e₁, hbk_ek, he₀, he₁⟩ ⟨e_ksk, hksk_ek, he_ksk⟩ => ?_
  dsimp only
  rw [(pbs_decode_correct_of_scaled b_g b_ks B_rgsw B_lweks hq_bg hq_ks S s_in ek.bk e₀ e₁
      hbk_ek he₀ he₁ ek.ksk e_ksk hksk_ek he_ksk f hf _ m' (he' e_in)
      (hph' s_in a_in e_in he_in) (htol' s_in e_in he_in) outMsg' hfout' hmargin).1,
    show (pure (decide (outMsg' ≠ outMsg)) : PMF Bool) = PMF.pure _ from rfl,
    PMF.toOuterMeasure_pure_apply]
  simp only [hev, ↓reduceIte, le_rfl]

/-- Union-bound upper bound on `pbsDecodeErrorGame`: decoding failure probability is at most
`δ_in + δ_bk + δ_ksk` whenever `inErrLaw`, `bkErrLaw`, and `kskErrLaw` tail events have
probabilities at most `δ_in`, `δ_bk`, and `δ_ksk`. -/
theorem succProbability_pbsDecodeErrorGame_le {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q]
    [NeZero p] (b_g b_ks B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q)
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑d / ↑q * ↑B_in + ↑m.val * ↑(q % (2 * d)) / ↑q + (1 + ↑n) / 2 →
      f (m + ↑δ) = f m)
    (δ_in δ_bk δ_ksk : ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw f m
      outMsg).succProbability ≤ δ_in + δ_bk + δ_ksk := by
  change ((pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw f m
    outMsg) true).toNNReal ≤ _
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine pbsDecodeErrorGame_toOuterMeasure_le hq_bg hq_ks hf hfout hmargin hin hbk hksk (fun e => e)
    (fun _ _ _ _ => phase_lweEncrypt _ _ _) (fun s_in e_in he_in δ hδ => htol δ ?_) (by simp)
  have h1 : |(e_in : ℚ)| ≤ B_in := by exact_mod_cast not_not.mp he_in
  have h2 : (BitString.weight s_in : ℚ) ≤ n := by exact_mod_cast BitString.weight_le_length s_in
  exact hδ.trans (by gcongr)

/-- Half-modulus shift identity for an LWE ciphertext phase: when `2 * d ∣ q`, adding `q / 2` to
the scaled message `m * (q / (2 * d))` produces the noiseless scaled phase of `m + d`. -/
theorem halfModulus_lwe_phase {d q n : ℕ} [NeZero d] (hdq : 2 * d ∣ q)
    (m : ZMod (2 * d)) (a : Fin n → ZMod q) (s_in : Fin n → Bool) :
    (lweEncrypt (binarySecret q s_in) a ↑(↑m.val * ↑(q / (2 * d)) + ((q / 2 : ℕ) : ℤ))).phase
      (binarySecret q s_in) = ↑(↑(m + d).val * ↑(q / (2 * d)) + (0 : ℤ)) := by
  obtain ⟨k, rfl⟩ := hdq
  have hmod : (((m + (d : ZMod (2 * d))).val * k : ℕ) : ZMod (2 * d * k)) =
      (((m.val + d) * k : ℕ) : ZMod (2 * d * k)) := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, ← Nat.mul_mod_mul_right, ZMod.natCast_mod]
  rw [phase_lweEncrypt, Nat.mul_div_cancel_left _ (Nat.mul_pos two_pos (NeZero.pos d)),
    show 2 * d * k / 2 = d * k by rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos], add_zero]
  simpa [add_mul] using hmod.symm

/-- With `2 * d ∣ q`, the scaled phase `(2 * d / q) * (m.val * (q / (2 * d)) + q / 2)` of slot
`m` shifted by `q / 2` lands exactly on `m + d` up to a multiple of `2 * d`. -/
theorem exists_halfModulus_scaled_eq {d q : ℕ} [NeZero q] (hdq : 2 * d ∣ q)
    (m : ZMod (2 * d)) :
    ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * (((m.val : ℤ) * (q / (2 * d) : ℕ) + (q / 2 : ℕ) : ℤ) : ℚ) -
        (((m + (d : ZMod (2 * d))).val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤ 0 := by
  have hdpos : 0 < d :=
    Nat.pos_of_ne_zero fun h => NeZero.ne q (zero_dvd_iff.mp (by simpa [h] using hdq))
  have : NeZero (2 * d) := ⟨(Nat.mul_pos two_pos hdpos).ne'⟩
  obtain ⟨c, rfl⟩ := hdq
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (m + (d : ZMod (2 * d))).val + 2 * d * K = m.val + d := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_mul_of_one_lt_left hdpos one_lt_two)]
    exact ⟨_, Nat.mod_add_div _ _⟩
  have hKq : ((m + (d : ZMod (2 * d))).val : ℚ) + (K : ℚ) * (2 * d : ℚ) = (m.val : ℚ) + d := by
    have hKq' : ((m + (d : ZMod (2 * d))).val : ℚ) + 2 * d * K = m.val + d := by exact_mod_cast hK
    simpa [mul_comm (K : ℚ)] using hKq'
  have hq0 : ((2 * d * c : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (2 * d * c))
  refine ⟨K, ?_⟩
  rw [Nat.mul_div_cancel_left _ (Nat.mul_pos two_pos hdpos),
    show 2 * d * c / 2 = d * c by rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos],
    abs_nonpos_iff, sub_eq_zero]
  push_cast at hq0 ⊢
  rw [← add_mul, div_mul_eq_mul_div, ← mul_assoc (2 * (d : ℚ)),
    mul_comm (2 * (d : ℚ)) ((m.val : ℚ) + d), mul_assoc ((m.val : ℚ) + d),
    mul_div_cancel_right₀ _ hq0, hKq]

/-- Negated scaled-message recovery under `ZMod.modulusSwitch`: if `|e| ≤ B` and
`2 * p * B + 2 * (p - 1) * (q % p) < q`, then switching `-((outMsg.val : ℤ) * (q / p : ℕ)) + e`
from modulus `q` to modulus `p` recovers `-outMsg`. -/
theorem modulusSwitch_neg_scaled_add_eq {q p B : ℕ} [NeZero p] {e : ℤ}
    (outMsg : ZMod p) (he : |e| ≤ B) (hmargin : 2 * p * B + 2 * (p - 1) * (q % p) < q) :
    ZMod.modulusSwitch p (-((((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q)) + (e : ZMod q)) =
      -outMsg := by
  have hM : |-(outMsg.val : ℤ)| ≤ ((p - 1 : ℕ) : ℤ) :=
    (abs_neg _).trans_le ((abs_of_nonneg (Int.natCast_nonneg _)).trans_le
      (Int.ofNat_le.mpr (Nat.le_sub_one_of_lt (ZMod.val_lt outMsg))))
  have hcast : -((((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q)) + (e : ZMod q) =
      ((((q / p : ℕ) : ℤ) * -(outMsg.val : ℤ) + e : ℤ) : ZMod q) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, mul_neg, mul_comm]
  have hnoise : 2 * (p * B + (q % p) * (p - 1)) < q := by
    simpa only [mul_add, ← mul_assoc, mul_comm (q % p) (p - 1)] using hmargin
  rw [hcast, ZMod.modulusSwitch_scale_add_eq hM he hnoise, Int.cast_neg, Int.cast_natCast,
    ZMod.natCast_zmod_val]

/-- Existential `k_wrap = 0` corollary of `abs_scaled_div_sub_le`: when `|(e_in : ℚ)| ≤ B_in`,
the scaled phase `(2 * d / q) * (m.val * (q / (2 * d)) + e_in)` lies within
`2 * d / q * B_in + m.val * (q % (2 * d)) / q` of `m.val + k_wrap * (2 * d)` for `k_wrap = 0`. -/
theorem exists_abs_scaled_div_sub_le {d q : ℕ} [NeZero q] (m : ZMod (2 * d)) {e_in : ℤ} {B_in : ℚ}
    (hE : |(e_in : ℚ)| ≤ B_in) :
    ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ℚ) -
        ((m.val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤
      2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, by simp⟩
  · have : NeZero (2 * d) := ⟨by omega⟩
    have h := exists_abs_scaled_div_sub_le_of_dvd (B := d) (d := d) (q := q) (v := m.val)
      dvd_rfl (fun _ => hE)
    simpa only [Nat.div_self hd, mul_one, ZMod.val_natCast_of_lt (ZMod.val_lt m), Nat.cast_mul,
      mul_div_assoc', Nat.cast_one] using h

private theorem neg_mul_div_zmod {d q p : ℕ} [NeZero p] (hpq : p ∣ q)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q)) :
    f (m + d) = (↑(↑(-outMsg).val * ↑(q / p) : ℤ) : ZMod q) := by
  obtain ⟨t, rfl⟩ := hpq
  rw [hf m, hfout, Nat.mul_div_cancel_left _ (NeZero.pos p)]
  obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff ((-outMsg).val + outMsg.val) p).mp (by simp)
  refine (eq_neg_of_add_eq_zero_left ?_).symm
  simpa [Nat.cast_add, Nat.cast_mul] using
    (ZMod.natCast_eq_zero_iff ((-outMsg).val * t + outMsg.val * t) (p * t)).mpr
      ⟨u, by rw [← add_mul, hu, mul_right_comm]⟩

/-- Exact `= 1` bootstrapping input-overflow break: when `2 * d ∣ q`, `p ∣ q`, `outMsg ≠ -outMsg`,
and `inErrLaw` injects the half-modulus shift `q / 2`, `pbsDecodeErrorGame` outputs failure
with probability `1` for every mask and key in support. -/
theorem succProbability_pbsDecodeErrorGame_halfModulus_eq_one {d q ℓ ℓ_ks n p : ℕ} [NeZero d]
    [NeZero q] (b_g b_ks B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hdq : 2 * d ∣ q) (hpq : p ∣ q)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hbk_supp : ∀ bkErr ∈ bkErrLaw.support,
      ∀ k j i, |(bkErr.1 k j).coeffs i| ≤ B_rgsw ∧ |(bkErr.2 k j).coeffs i| ≤ B_rgsw)
    (hksk_supp : ∀ e_ksk ∈ kskErrLaw.support, ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hne : outMsg ≠ -outMsg)
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q)
    (htol : ∀ δ : ℤ, |(δ : ℚ)| ≤ (1 + ↑n) / 2 → f (m + ↑δ) = f m) :
    (pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw (PMF.pure ((q / 2 : ℕ) : ℤ)) bkErrLaw
      kskErrLaw f m outMsg).succProbability = 1 := by
  have : NeZero p := ⟨fun hp => NeZero.ne q (zero_dvd_iff.mp (hp ▸ hpq))⟩
  let g := pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw (PMF.pure ((q / 2 : ℕ) : ℤ)) bkErrLaw
    kskErrLaw f m outMsg
  have hnn : (g.toOuterMeasure {false}).toNNReal ≤ 0 := by
    refine (pbsDecodeErrorGame_toOuterMeasure_le hq_bg hq_ks hf
      (neg_mul_div_zmod hpq f hf m outMsg hfout) hmargin (badIn := {e | e ≠ ((q / 2 : ℕ) : ℤ)})
      (δ_in := 0) (δ_bk := 0) (δ_ksk := 0) (by simp)
      (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hbk_supp _ h)).le
      (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hksk_supp _ h)).le (fun _ => 0)
      (fun s_in a_in _ he => not_ne_iff.mp he ▸ halfModulus_lwe_phase hdq m a_in s_in)
      (fun s_in _ _ δ hδ => ?_) (by simp [hne.symm])).trans (by simp)
    rw [Nat.mod_eq_zero_of_dvd hdq] at hδ
    simp only [Int.cast_zero, abs_zero, mul_zero, zero_div, add_zero, zero_add,
      Nat.cast_zero] at hδ
    rw [add_right_comm, hf, hf]
    have hwt : (BitString.weight s_in : ℚ) ≤ n := by
      exact_mod_cast BitString.weight_le_length s_in
    exact congrArg Neg.neg (htol δ (by linarith))
  have hfail : g.failProbability ≤ 0 := by
    rwa [Game.failProbability, ← PMF.toOuterMeasure_apply_singleton]
  exact le_antisymm (Game.succProbability_le_one g)
    (by simpa only [tsub_zero] using Game.one_sub_le_succProbability_of_failProbability_le hfail)

end Cslib.Crypto.RLWE.TFHE
