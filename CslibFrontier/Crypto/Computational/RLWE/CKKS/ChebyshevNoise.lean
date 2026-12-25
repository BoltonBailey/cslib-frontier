/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Chebyshev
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
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games and Sub-Gaussian Tails for CKKS Chebyshev BSGS

Probabilistic approximate decoding-error companion to
`CslibFrontier.Crypto.Computational.RLWE.CKKS.Chebyshev`, defining the active-level relinearization
key law, decoding-error game, three-source tail union bound, independent sub-Gaussian
specialization, and exact `= 1` target-mismatch theorem for leveled baby-step / giant-step
Chebyshev polynomial evaluation (`ckksChebBSGS`) over real slot inputs in `[-1, 1]` (background:
[CheonHanKimKimSong2018], [CheonKimKimSong2017], [Hoeffding1963], [Vershynin2018]):

1. **Relinearization-key law and decoding-error game** (`ckksChebRelinKeyLaw`,
   `ckksChebBSGSErrorGame`): samples an integer RLWE secret `s_key`, the `b + s + 1` active
   relinearization keys at levels `ℓ + 1, ..., ℓ + b + s + 1` via `Probability.PMF.pi` and
   `kskLaw` (with deterministic noiseless `kskEncrypt` extension on inactive levels), a uniform
   mask `a` modulo `P.q (ℓ + b + s + 1)`, and an integer input error `e_in`; encrypts
   `encode hm (P.Δ (ℓ + b + s + 1)) (fun r => (x r : ℂ))`, evaluates `ckksChebBSGS`, decrypts at
   level `ℓ`, and checks whether any slot `r : Fin (2 ^ m / 2)` exceeds `ε_target` from `target r`.
2. **Three-source union bound and sub-Gaussian specialization**
   (`succProbability_ckksChebBSGSErrorGame_le`,
   `succProbability_ckksChebBSGSErrorGame_le_of_subgaussian`): bounds decoding failure by
   `δ_s + δ_in + ∑ k, P.ksLen (ℓ + 1 + k.val) * δ_rlk k` via
   `RLWE.toOuterMeasure_pi_kskLaw_bind_le` and `decrypt_ckksChebBSGS_error_le`, handling both exact
   Chebyshev targets and approximate target vectors `target`; specializes all three error sources
   (secret, input error, and active relinearization keys) to independent sub-Gaussian coordinate
   laws via `RLWE.toOuterMeasure_polyOfCoeffLaw_le`.
3. **Exact `= 1` noise-shift failure sharpness**
   (`succProbability_ckksChebBSGSErrorGame_noiseShift_eq_one`): adding a constant-term integer
   noise shift `k • 1` to any `E_in`-bounded input error law shifts every input slot `x r` to
   `x r + (k : ℝ) / P.Δ (ℓ + b + s + 1)`; whenever the bad-event tails have mass `≤ 0` and some
   slot `r₀` satisfies
   `ε_target + ckksChebBSGSErr ... / P.Δ ℓ < ‖chebSum c (x r₀ + k / Δ) - target r₀‖`, every
   supported sample exceeds `ε_target` at `r₀`, forcing failure probability `1` (in particular at
   the true Chebyshev target `target r = chebSum c (x r)` when `k ≠ 0`, and recovering
   target-mismatch failure at `k = 0`).

## Scope

* **Active-level relinearization sampling:** `ckksChebBSGS P rlk b s ℓ` accesses `mulRescale` only
  at relinearization levels `k ∈ [ℓ + 1, ℓ + b + s + 1]` (and calls no `mulRescale` at all when
  `b = 0` and `s = 0`). `ckksChebRelinKeyLaw` samples the finite active window `Fin (b + s + 1)`
  via `Probability.PMF.pi` and `kskLaw` and fills inactive levels `k < ℓ + 1` or
  `k > ℓ + b + s + 1` deterministically with noiseless `kskEncrypt` so `P.ValidRelinKeys` holds
  across all `k : ℕ` without wasting tail mass on unaccessed levels.
* **Worst-case error propagation with probabilistic tails:** randomness across the input mask,
  input error, and active relinearization keys is independent conditional on `s_key`. All bounds
  feed entrywise `ℓ_∞` tail events into the deterministic `decrypt_ckksChebBSGS_error_le`
  envelope. Variance-based noise propagation, computational hardness assumptions, circular
  security, and runtime certificates are out of scope.
* **Parameter record:** both `ckksChebRelinKeyLaw` and `ckksChebBSGSErrorGame` are `noncomputable`
  and take `P : LeveledParams m` as required by `ckksChebBSGS`; the game bodies read only the
  structural/runtime fields (`q`, `Δ`, `b`, `ksLen`), while `secretBound` and `kskBound` appear
  only in the tail theorems and `freshBound` is unused.
* **Zero-proxy convention:** `succProbability_ckksChebBSGSErrorGame_le_of_subgaussian` imposes no
  positivity guard on `(σ_s, σ_in, σ_rlk : ℝ≥0)`. At `σ = 0`, Lean's division gives
  `-t ^ 2 / 0 = 0`, yielding the valid trivial per-coordinate tail `2 * exp 0 = 2`.
* **Relation to sibling CKKS modules:** `CKKS.Chebyshev` proves the deterministic worst-case
  bounds `ckksChebBSGS_phase_and_error_le` and `decrypt_ckksChebBSGS_error_le` consumed here;
  `CKKS.BootstrapNoise` covers the full four-stage bootstrapping pipeline; `CKKS.RNSNoise` covers
  RNS-representation CKKS without Chebyshev BSGS.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksChebRelinKeyLaw`: active-level relinearization-key sampling law for
  `ckksChebBSGS`, extending inactive levels deterministically with noiseless `kskEncrypt`.
* `Cslib.Crypto.RLWE.CKKS.ckksChebBSGSErrorGame`: probabilistic approximate decoding-error game
  for leveled baby-step / giant-step CKKS Chebyshev polynomial evaluation.

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksChebBSGSErrorGame_le`: three-source tail union bound
  on `ckksChebBSGSErrorGame`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksChebBSGSErrorGame_le_of_subgaussian`: independent
  sub-Gaussian specialization of `succProbability_ckksChebBSGSErrorGame_le` across secret, input
  error, and active relinearization keys.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksChebBSGSErrorGame_noiseShift_eq_one`: exact `= 1`
  failure of `ckksChebBSGSErrorGame` under a constant-term integer input-noise shift `k • 1`
  (witnessing genuine noise-induced failure at the true target `target r = chebSum c (x r)` for
  `k ≠ 0`, and recovering target-mismatch failure at `k = 0`).

## References

Background references only.

* [Jung Hee Cheon, Kyoohyung Han, Andrey Kim, Miran Kim, and Yongsoo Song, *Bootstrapping for
  Approximate Homomorphic Encryption*, Advances in Cryptology -- EUROCRYPT 2018, Lecture Notes in
  Computer Science, pp. 360--384, Springer International Publishing,
  2018][CheonHanKimKimSong2018].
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

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability
open Cslib.ForMathlib.Polynomial.Chebyshev ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Relinearization-Key Law, Decoding-Error Game, and Shared Helpers -/

/-- Sampling distribution of per-level relinearization keys for `ckksChebBSGS P _ b s ℓ`: draws
the `b + s + 1` active levels `ℓ + 1, ..., ℓ + b + s + 1` independently via `Probability.PMF.pi`
and `kskLaw` with uniform masks and integer errors reduced modulo each level modulus, and fills
inactive levels `k < ℓ + 1` or `k > ℓ + b + s + 1` deterministically with noiseless
`kskEncrypt`. -/
@[expose] noncomputable def ckksChebRelinKeyLaw {m : ℕ} (P : LeveledParams m) (b s ℓ : ℕ)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlkErrLaw : Fin (b + s + 1) → PMF (Negacyclic ℤ (2 ^ m))) :
    PMF ((k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :=
  let _ : ∀ k : ℕ, NeZero (P.q k) := fun k => ⟨(P.q_pos k).ne'⟩
  (Probability.PMF.pi fun j : Fin (b + s + 1) =>
    let sk : Negacyclic (ZMod (P.q (ℓ + 1 + j.val))) (2 ^ m) := castPoly s_key
    kskLaw (P.ksLen (ℓ + 1 + j.val)) P.b
      ((rlkErrLaw j).map (castPoly (q := P.q (ℓ + 1 + j.val)))) sk (sk ^ 2)).map
    fun rlkFin k =>
      if hk : ℓ + 1 ≤ k ∧ k ≤ ℓ + b + s + 1 then
        (show ℓ + 1 + (k - (ℓ + 1)) = k by omega) ▸ rlkFin ⟨k - (ℓ + 1), by omega⟩
      else
        kskEncrypt P.b (castPoly (q := P.q k) s_key) ((castPoly (q := P.q k) s_key) ^ 2) 0 0

open Classical in
/-- Probabilistic approximate decoding-error game for leveled baby-step / giant-step CKKS Chebyshev
evaluation: samples an integer secret `s_key`, active relinearization keys `rlk` from
`ckksChebRelinKeyLaw`, a uniform input mask `a` modulo `P.q (ℓ + b + s + 1)`, and an integer input
error `e_in`; encrypts `encode hm (P.Δ (ℓ + b + s + 1)) (fun r => (x r : ℂ))` with `(a, e_in)`,
evaluates `ckksChebBSGS P rlk b s ℓ c`, decrypts at level `ℓ`, and returns `true` iff some slot
`r : Fin (2 ^ m / 2)` exceeds `ε_target` from `target r`. -/
@[expose] noncomputable def ckksChebBSGSErrorGame {m : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (b s ℓ : ℕ)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (b + s + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (c : Fin (2 ^ (b + s)) → ℝ)
    (x : Fin (2 ^ m / 2) → ℝ) (target : Fin (2 ^ m / 2) → ℂ) (ε_target : ℝ) : Game :=
  let _ : NeZero (P.q (ℓ + b + s + 1)) := ⟨(P.q_pos _).ne'⟩
  do
    let s_key ← secretLaw
    let rlk ← ckksChebRelinKeyLaw P b s ℓ s_key rlkErrLaw
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + b + s + 1))) (2 ^ m))
    let e_in ← inErrLaw
    let ct_x := encrypt (castPoly (q := P.q (ℓ + b + s + 1)) s_key) a
      (encode hm (P.Δ (ℓ + b + s + 1)) (fun r => (x r : ℂ))) e_in
    let ct_out := ckksChebBSGS P rlk b s ℓ c ct_x
    pure (decide (∃ r : Fin (2 ^ m / 2),
      ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
        (castPoly (q := P.q ℓ) s_key) ct_out r - target r‖))

private theorem norm_embedInt_encode_add_sub_le {m : ℕ} (hm : 1 ≤ m) {Δ E_in : ℝ} (hΔ : 0 < Δ)
    (x : Fin (2 ^ m / 2) → ℝ) (e_in : Negacyclic ℤ (2 ^ m))
    (he : ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e_in r‖ ≤ E_in)
    (r : Fin (2 ^ m / 2)) :
    ‖embedInt (pow_ne_zero m two_ne_zero) (encode hm Δ (fun j => (x j : ℂ)) + e_in) r -
      (Δ : ℂ) * (x r : ℂ)‖ ≤ ((2 ^ m : ℕ) : ℝ) / 2 + E_in := by
  rw [map_add, Pi.add_apply, add_sub_right_comm]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_embedInt_encode_sub_le hm hΔ (fun j => (x j : ℂ)) r) (he r))

private theorem toOuterMeasure_ckksChebGame_bind_le {m : ℕ} (P : LeveledParams m) (b s ℓ : ℕ)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (b + s + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (badIn : Set (Negacyclic ℤ (2 ^ m))) (ev : Set Bool)
    (cont : Negacyclic ℤ (2 ^ m) → ((k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) →
      Negacyclic (ZMod (P.q (ℓ + b + s + 1))) (2 ^ m) → Negacyclic ℤ (2 ^ m) → PMF Bool)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (b + s + 1) → ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_in)
    (hrlk : ∀ k, (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rlk k)
    (hgood : ∀ s_key rlk a e_in, P.ValidRelinKeys s_key rlk → e_in ∉ badIn →
      (cont s_key rlk a e_in).toOuterMeasure ev ≤ 0) :
    let _ : NeZero (P.q (ℓ + b + s + 1)) := ⟨(P.q_pos _).ne'⟩
    (do
      let s_key ← secretLaw
      let rlk ← ckksChebRelinKeyLaw P b s ℓ s_key rlkErrLaw
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + b + s + 1))) (2 ^ m))
      let e_in ← inErrLaw
      cont s_key rlk a e_in).toOuterMeasure ev ≤
      ((δ_s + δ_in + ∑ k : Fin (b + s + 1), (P.ksLen (ℓ + 1 + k.val) : ℝ≥0) * δ_rlk k : ℝ≥0) :
        ℝ≥0∞) := by
  let _ : ∀ k : ℕ, NeZero (P.q k) := fun k => ⟨(P.q_pos k).ne'⟩
  simp only [ckksChebRelinKeyLaw, pmf_norm, PMF.bind_map, ENNReal.coe_add]
  set S_rlk : ℝ≥0 := ∑ k : Fin (b + s + 1), (P.ksLen (ℓ + 1 + k.val) : ℝ≥0) * δ_rlk k
  refine (Probability.PMF.toOuterMeasure_bind_le_add secretLaw _ _ ev
    (((S_rlk + δ_in : ℝ≥0) : ℝ≥0∞)) fun s_key _ hs_ok => ?_).trans
    ((add_le_add hs le_rfl).trans_eq (by
      push_cast
      ac_rfl))
  refine toOuterMeasure_pi_kskLaw_bind_le P.b P.kskBound rlkErrLaw _ _ δ_rlk hrlk ev _
    fun rlkFin hrlk_ok => ?_
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    (Probability.PMF.toOuterMeasure_bind_le_add inErrLaw _ badIn ev 0
      fun e_in _ he_ok => ?_).trans (by simpa only [add_zero] using hin)
  have hcast : ∀ {k₁ k₂ : ℕ} (h : k₁ = k₂) (ksk : KeySwitchKey (2 ^ m) (P.q k₁) (P.ksLen k₁)),
      (∃ e, IsKSK P.b (castPoly (q := P.q k₁) s_key) ((castPoly (q := P.q k₁) s_key) ^ 2) ksk e ∧
        ∀ j i, |(e j).coeffs i| ≤ (P.kskBound : ℤ)) →
      ∃ e, IsKSK P.b (castPoly (q := P.q k₂) s_key) ((castPoly (q := P.q k₂) s_key) ^ 2)
        (h ▸ ksk : KeySwitchKey (2 ^ m) (P.q k₂) (P.ksLen k₂)) e ∧
        ∀ j i, |(e j).coeffs i| ≤ (P.kskBound : ℤ) := by
    rintro k₁ _ rfl ksk h
    exact h
  have hkeys : P.ValidRelinKeys s_key fun k =>
      if hk : ℓ + 1 ≤ k ∧ k ≤ ℓ + b + s + 1 then
        (show ℓ + 1 + (k - (ℓ + 1)) = k by omega) ▸ rlkFin ⟨k - (ℓ + 1), by omega⟩
      else
        kskEncrypt P.b (castPoly (q := P.q k) s_key) ((castPoly (q := P.q k) s_key) ^ 2) 0 0 := by
    refine ⟨not_not.mp hs_ok, fun k => ?_⟩
    by_cases hk : ℓ + 1 ≤ k ∧ k ≤ ℓ + b + s + 1
    · rw [dite_eq_left hk]
      exact hcast (show ℓ + 1 + (k - (ℓ + 1)) = k by omega) (rlkFin ⟨k - (ℓ + 1), by omega⟩)
        (hrlk_ok ⟨k - (ℓ + 1), by omega⟩)
    · rw [dite_eq_right hk]
      refine ⟨0, ?_, fun _ _ => by simp⟩
      exact isKSK_kskEncrypt P.b (castPoly (q := P.q k) s_key)
        ((castPoly (q := P.q k) s_key) ^ 2) 0 0
  exact hgood s_key _ a e_in hkeys he_ok

/-! ### 2. Union Bound, Sub-Gaussian Specialization, and Exact `= 1` Sharpness -/

/-- Three-source tail union bound on `ckksChebBSGSErrorGame`: under real inputs `|x r| ≤ 1`, the
no-wrap-around budget `hnowrap`, and the per-slot accuracy budget `hbudget` combining target
approximation error and `ckksChebBSGSErr ... / P.Δ ℓ`, the probability that any decrypted slot
exceeds `ε_target` from `target r` is at most
`δ_s + δ_in + ∑ k, P.ksLen (ℓ + 1 + k.val) * δ_rlk k`. -/
theorem succProbability_ckksChebBSGSErrorGame_le {m b s ℓ : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (b + s + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (c : Fin (2 ^ (b + s)) → ℝ) (x : Fin (2 ^ m / 2) → ℝ) (target : Fin (2 ^ m / 2) → ℂ)
    {E_in ε_target : ℝ} (hx : ∀ r, |x r| ≤ 1)
    (hnowrap : P.Δ ℓ * (∑ i : Fin (2 ^ (b + s)), |c i|) +
        ckksChebBSGSErr P b s ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) c < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ r : Fin (2 ^ m / 2),
      ‖((chebSum c (x r) : ℝ) : ℂ) - target r‖ +
        ckksChebBSGSErr P b s ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) c / P.Δ ℓ ≤ ε_target)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (b + s + 1) → ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure
      {e | ¬ ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e r‖ ≤ E_in} ≤ δ_in)
    (hrlk : ∀ k, (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rlk k) :
    (ckksChebBSGSErrorGame hm P b s ℓ secretLaw inErrLaw rlkErrLaw c x target
      ε_target).succProbability ≤
      δ_s + δ_in + ∑ k : Fin (b + s + 1), (P.ksLen (ℓ + 1 + k.val) : ℝ≥0) * δ_rlk k := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold ckksChebBSGSErrorGame
  refine toOuterMeasure_ckksChebGame_bind_le P b s ℓ secretLaw inErrLaw rlkErrLaw _ {true} _
    δ_s δ_in δ_rlk hs hin hrlk fun s_key rlk a e_in hkeys he_ok => ?_
  have hE := norm_embedInt_encode_add_sub_le hm (P.Δ_pos (ℓ + b + s + 1)) x e_in (not_not.mp he_ok)
  have hno : ¬ ∃ r : Fin (2 ^ m / 2),
      ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksChebBSGS P rlk b s ℓ c (encrypt (castPoly (q := P.q (ℓ + b + s + 1)) s_key) a
          (encode hm (P.Δ (ℓ + b + s + 1)) (fun r => (x r : ℂ))) e_in)) r - target r‖ := by
    rintro ⟨r, hr⟩
    let ct_x := encrypt (castPoly (q := P.q (ℓ + b + s + 1)) s_key) a
      (encode hm (P.Δ (ℓ + b + s + 1)) (fun r => (x r : ℂ))) e_in
    have hdec := decrypt_ckksChebBSGS_error_le P s_key rlk hkeys c ct_x _ x
      (phase_encrypt _ _ _ _) hx hE hnowrap r
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksChebBSGS P rlk b s ℓ c ct_x) r)
      ((chebSum c (x r) : ℝ) : ℂ) (target r)
    linarith [hbudget r]
  simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
    hno, ↓reduceIte, le_rfl]

private theorem toOuterMeasure_polyOfCoeffLaw_mul_le {d : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (val : Ω → ℤ) (μ : Fin d → PMF Ω) (σ : ℝ≥0) (B : ℕ)
    (hsub : ∀ i, HasSubgaussianMGF (fun y => (val y : ℝ)) (σ ^ 2) (μ i).toMeasure) :
    ((Probability.PMF.pi μ).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i)).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} ≤
      (((d : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))) : ℝ≥0) :
        ℝ≥0∞) :=
  (toOuterMeasure_polyOfCoeffLaw_le μ val σ B hsub).trans_eq (by
    rw [Real.toNNReal_mul (Nat.cast_nonneg _), Real.toNNReal_natCast])

/-- Independent sub-Gaussian specialization of `succProbability_ckksChebBSGSErrorGame_le`:
specializes the secret, fresh input error, and active relinearization-key error laws to
independent coordinate-product sub-Gaussian laws over distinct `[Finite]` carriers with variance
proxies `(σ_s ^ 2, σ_in ^ 2, σ_rlk ^ 2)` (with no positivity assumption on the proxies). -/
theorem succProbability_ckksChebBSGSErrorGame_le_of_subgaussian {m b s ℓ : ℕ} (hm : 1 ≤ m)
    (P : LeveledParams m) {Ω_s Ω_in Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (B_in : ℕ)
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin (b + s + 1) → Fin (2 ^ m) → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (hsub_s : ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : ∀ i, HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_rlk : ∀ k i,
      HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk k i).toMeasure)
    (c : Fin (2 ^ (b + s)) → ℝ) (x : Fin (2 ^ m / 2) → ℝ) (target : Fin (2 ^ m / 2) → ℂ)
    {ε_target : ℝ} (hx : ∀ r, |x r| ≤ 1)
    (hnowrap : P.Δ ℓ * (∑ i : Fin (2 ^ (b + s)), |c i|) +
        ckksChebBSGSErr P b s ℓ (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) c <
      (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ r : Fin (2 ^ m / 2),
      ‖((chebSum c (x r) : ℝ) : ℂ) - target r‖ +
        ckksChebBSGSErr P b s ℓ (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) c /
          P.Δ ℓ ≤ ε_target) :
    (ckksChebBSGSErrorGame hm P b s ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      c x target ε_target).succProbability ≤
      (2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
      (2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
      ((∑ k : Fin (b + s + 1), P.ksLen (ℓ + 1 + k.val)) * 2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) := by
  have hsub_in_set :
      {e : Negacyclic ℤ (2 ^ m) | ¬ ∀ r : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) e r‖ ≤ ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)} ⊆
      {e : Negacyclic ℤ (2 ^ m) | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} := fun e he hall =>
    he fun r => norm_embedInt_le (pow_ne_zero m two_ne_zero) e
      (fun i => by exact_mod_cast hall i) r
  have hin : ((Probability.PMF.pi μ_in).map fun ω =>
      Negacyclic.ofCoeffs fun i => val_in (ω i)).toOuterMeasure
      {e | ¬ ∀ r : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) e r‖ ≤ ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)} ≤
      (((2 ^ m : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) : ℝ≥0) :=
    (MeasureTheory.OuterMeasure.mono _ hsub_in_set).trans
      (toOuterMeasure_polyOfCoeffLaw_mul_le val_in μ_in σ_in B_in hsub_in)
  refine (succProbability_ckksChebBSGSErrorGame_le hm P _ _ _ c x target hx hnowrap hbudget
    _ _ _ (toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound hsub_s) hin
    (fun k => toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk k) σ_rlk P.kskBound
      (hsub_rlk k))).trans_eq ?_
  simp only [← mul_assoc, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-- Exact `= 1` noise-shift decoding failure for `ckksChebBSGSErrorGame`: adding a constant-term
integer noise shift `k • 1` to any `E_in`-bounded input error law shifts each input slot `x r` to
`x r + (k : ℝ) / P.Δ (ℓ + b + s + 1)`. Whenever `∀ r, |x r + k / Δ| ≤ 1`, the no-wrap-around
budget holds, the secret, base input error, and active relinearization-key bad-event tails have
mass `≤ 0`, and some slot `r₀` (which automatically entails `1 ≤ m`) satisfies
`ε_target + ckksChebBSGSErr ... / P.Δ ℓ < ‖chebSum c (x r₀ + k / Δ) - target r₀‖`, every
supported sample exceeds `ε_target` at `r₀`, forcing failure probability `1`. Setting
`target r := ((chebSum c (x r) : ℝ) : ℂ)` with `k ≠ 0` witnesses genuine noise-induced failure at
the true Chebyshev target; setting `k = 0` recovers target-mismatch failure. -/
theorem succProbability_ckksChebBSGSErrorGame_noiseShift_eq_one {m b s ℓ : ℕ}
    (P : LeveledParams m) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (b + s + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (c : Fin (2 ^ (b + s)) → ℝ) (x : Fin (2 ^ m / 2) → ℝ) (target : Fin (2 ^ m / 2) → ℂ)
    (k : ℤ) {E_in ε_target : ℝ}
    (hx' : ∀ r, |x r + (k : ℝ) / P.Δ (ℓ + b + s + 1)| ≤ 1)
    (hnowrap : P.Δ ℓ * (∑ i : Fin (2 ^ (b + s)), |c i|) +
        ckksChebBSGSErr P b s ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) c < (P.q ℓ : ℝ) / 2)
    (r₀ : Fin (2 ^ m / 2))
    (hdev : ε_target +
        ckksChebBSGSErr P b s ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) c / P.Δ ℓ <
      ‖((chebSum c (x r₀ + (k : ℝ) / P.Δ (ℓ + b + s + 1)) : ℝ) : ℂ) - target r₀‖)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure
      {e | ¬ ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e r‖ ≤ E_in} ≤ 0)
    (hrlk : ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ 0) :
    (ckksChebBSGSErrorGame
      (Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0)
      P b s ℓ secretLaw (inErrLaw.map (· + k • (1 : Negacyclic ℤ (2 ^ m)))) rlkErrLaw
      c x target ε_target).succProbability = 1 := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold ckksChebBSGSErrorGame
  let badIn : Set (Negacyclic ℤ (2 ^ m)) :=
    {e | ¬ ∃ e₀, (∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e₀ r‖ ≤ E_in) ∧
      e = e₀ + k • 1}
  have hin' : (inErrLaw.map (· + k • (1 : Negacyclic ℤ (2 ^ m)))).toOuterMeasure badIn ≤ 0 := by
    rw [PMF.toOuterMeasure_map_apply]
    have hsub : (· + k • (1 : Negacyclic ℤ (2 ^ m))) ⁻¹' badIn ⊆
        {e | ¬ ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e r‖ ≤ E_in} :=
      fun e₀ he₀ hall => he₀ ⟨e₀, hall, rfl⟩
    exact (MeasureTheory.OuterMeasure.mono _ hsub).trans hin
  refine (toOuterMeasure_ckksChebGame_bind_le P b s ℓ secretLaw
    (inErrLaw.map (· + k • (1 : Negacyclic ℤ (2 ^ m)))) rlkErrLaw badIn {false} _
    0 0 (fun _ => 0) hs hin' hrlk fun s_key rlk a e_in hkeys he_ok => ?_).trans_eq (by simp)
  obtain ⟨e₀, he₀, rfl⟩ := not_not.mp he_ok
  have hE (r : Fin (2 ^ m / 2)) :
      ‖embedInt (pow_ne_zero m two_ne_zero)
          (encode hm (P.Δ (ℓ + b + s + 1)) (fun j => (x j : ℂ)) + (e₀ + k • 1)) r -
        (P.Δ (ℓ + b + s + 1) : ℂ) * ((x r + (k : ℝ) / P.Δ (ℓ + b + s + 1) : ℝ) : ℂ)‖ ≤
        ((2 ^ m : ℕ) : ℝ) / 2 + E_in := by
    have hΔ : (P.Δ (ℓ + b + s + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (P.Δ_pos _).ne'
    have hcancel : embedInt (pow_ne_zero m two_ne_zero)
          (encode hm (P.Δ (ℓ + b + s + 1)) (fun j => (x j : ℂ)) + (e₀ + k • 1)) r -
        (P.Δ (ℓ + b + s + 1) : ℂ) * ((x r + (k : ℝ) / P.Δ (ℓ + b + s + 1) : ℝ) : ℂ) =
        embedInt (pow_ne_zero m two_ne_zero)
          (encode hm (P.Δ (ℓ + b + s + 1)) (fun j => (x j : ℂ)) + e₀) r -
        (P.Δ (ℓ + b + s + 1) : ℂ) * (x r : ℂ) := by
      simp only [map_add, Pi.add_apply, zsmul_eq_mul, mul_one, map_intCast, Pi.intCast_apply]
      push_cast
      rw [mul_add, mul_div_cancel₀ _ hΔ]
      ring
    rw [hcancel]
    exact norm_embedInt_encode_add_sub_le hm (P.Δ_pos (ℓ + b + s + 1)) x e₀ he₀ r
  let ct_x := encrypt (castPoly (q := P.q (ℓ + b + s + 1)) s_key) a
    (encode hm (P.Δ (ℓ + b + s + 1)) (fun r => (x r : ℂ))) (e₀ + k • 1)
  have hdec := decrypt_ckksChebBSGS_error_le P s_key rlk hkeys c ct_x _
    (fun r => x r + (k : ℝ) / P.Δ (ℓ + b + s + 1)) (phase_encrypt _ _ _ _) hx' hE hnowrap r₀
  set w := decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
    (ckksChebBSGS P rlk b s ℓ c ct_x) r₀
  have htri : ‖((chebSum c (x r₀ + (k : ℝ) / P.Δ (ℓ + b + s + 1)) : ℝ) : ℂ) - target r₀‖ ≤
      ‖w - ((chebSum c (x r₀ + (k : ℝ) / P.Δ (ℓ + b + s + 1)) : ℝ) : ℂ)‖ +
      ‖w - target r₀‖ := by
    rw [norm_sub_rev w]
    exact norm_sub_le_norm_sub_add_norm_sub _ w (target r₀)
  have hex : ∃ r : Fin (2 ^ m / 2),
      ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksChebBSGS P rlk b s ℓ c (encrypt (castPoly (q := P.q (ℓ + b + s + 1)) s_key) a
          (encode hm (P.Δ (ℓ + b + s + 1)) (fun r => (x r : ℂ))) (e₀ + k • 1))) r - target r‖ :=
    ⟨r₀, by linarith⟩
  simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
    decide_eq_false_iff_not, hex, not_true_eq_false, ↓reduceIte, le_rfl]

/-! ### 3. Closed Non-Degenerate Degree-3 BSGS Witnesses -/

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

private noncomputable def witCoeffs : Fin (2 ^ (1 + 1)) → ℝ :=
  fun i => if i.val = 2 ∨ i.val = 3 then 1 / 2 else 0

private noncomputable def witInput : Fin (2 ^ 2 / 2) → ℝ :=
  fun r => if r.val = 0 then 1 / 2 else -(1 / 2)

private theorem witInput_abs (r : Fin (2 ^ 2 / 2)) : |witInput r| ≤ 1 := by
  simp only [witInput]
  split_ifs <;> norm_num

private theorem witErr_and_nowrap :
    ckksChebBSGSErr witParams 1 1 0 (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (7 : ℕ))
      witCoeffs < (2 : ℝ) ^ 12 ∧
    witParams.Δ 0 * (∑ i : Fin (2 ^ (1 + 1)), |witCoeffs i|) +
      ckksChebBSGSErr witParams 1 1 0 (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (7 : ℕ))
        witCoeffs < (witParams.q 0 : ℝ) / 2 := by
  have herr : ckksChebBSGSErr witParams 1 1 0
      (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (7 : ℕ)) witCoeffs < (2 : ℝ) ^ 12 := by
    simp only [ckksChebBSGSErr, bsgsRecErr, linCombErr, babyTableErr, giantHeadErr, dropErr,
      mulRescaleErr, rescaleNoise, chebQuot, chebRem, witParams, witCoeffs,
      Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd,
      Nat.reduceMul, Nat.reducePow, Nat.reduceSub, Nat.cast_ofNat]
    norm_num
  have hc : ∑ i : Fin (2 ^ (1 + 1)), |witCoeffs i| = 1 := by
    simp only [witCoeffs, Finset.sum_fin_eq_sum_range, Nat.reduceAdd, Nat.reducePow,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hq0 : (witParams.q 0 : ℝ) = (2 : ℝ) ^ 40 := by
    simp only [witParams, Nat.cast_pow, Nat.cast_ofNat]
  have hΔ0 : witParams.Δ 0 = (2 : ℝ) ^ 30 := rfl
  refine ⟨herr, ?_⟩
  rw [hc, hq0, hΔ0]
  linarith

open Polynomial.Chebyshev in
private theorem witCheb_eval :
    chebSum witCoeffs (witInput ⟨0, by decide⟩) = -(3 / 4 : ℝ) ∧
    chebSum witCoeffs (witInput ⟨1, by decide⟩) = (1 / 4 : ℝ) ∧
    chebSum witCoeffs 0 = -(1 / 2 : ℝ) := by
  have hT3 (u : ℝ) : (T ℝ (3 : ℤ)).eval u = 4 * u ^ 3 - 3 * u := by
    have h := congrArg (Polynomial.eval u) (T_add_two (R := ℝ) 1)
    rw [show (1 + 2 : ℤ) = 3 by norm_num, show (1 + 1 : ℤ) = 2 by norm_num] at h
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      T_one, T_two, Polynomial.eval_pow, Polynomial.eval_one] at h
    linarith
  have hsum (u : ℝ) : chebSum witCoeffs u = (1 / 2) * (2 * u ^ 2 - 1) +
      (1 / 2) * (4 * u ^ 3 - 3 * u) := by
    change ∑ i : Fin 4, witCoeffs i * (T ℝ (i.val : ℤ)).eval u = _
    simp only [Fin.sum_univ_four, witCoeffs, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, Nat.cast_ofNat, T_two, hT3, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum]
    simp only [witInput]
    norm_num
  · rw [hsum]
    simp only [witInput]
    norm_num
  · rw [hsum]
    norm_num

-- Witness 1 (joint-satisfiability instantiation): strictly `< 1` sub-Gaussian bound for degree-3
-- BSGS evaluation (`m = 2`, 2 distinct nonzero slots `witInput = (1/2, -1/2)`, `b = s = 1, ℓ = 0`,
-- nonlinear `p(x) = (1/2) T_2(x) + (1/2) T_3(x)` evaluating to `(-3/4, 1/4)`, `ε_target = 1/8`
-- strictly smaller than `min |target r| = 1/4`, fair `±1` coin secret, input error, and active
-- relinearization keys with `σ = 1`, `B = 7`).
private example :
    (ckksChebBSGSErrorGame (by decide) witParams 1 1 0 witCoinPolyLaw witCoinPolyLaw
      (fun _ => witCoinPolyLaw) witCoeffs witInput
      (fun r => ((chebSum witCoeffs (witInput r) : ℝ) : ℂ)) (1 / 8)).succProbability < 1 ∧
    (1 / 8 : ℝ) < ‖((chebSum witCoeffs (witInput ⟨0, by decide⟩) : ℝ) : ℂ)‖ ∧
    (1 / 8 : ℝ) < ‖((chebSum witCoeffs (witInput ⟨1, by decide⟩) : ℝ) : ℂ)‖ := by
  obtain ⟨herr, hnw⟩ := witErr_and_nowrap
  obtain ⟨he0, he1, -⟩ := witCheb_eval
  have hbud : ∀ r : Fin (2 ^ 2 / 2),
      ‖((chebSum witCoeffs (witInput r) : ℝ) : ℂ) -
        ((chebSum witCoeffs (witInput r) : ℝ) : ℂ)‖ +
        ckksChebBSGSErr witParams 1 1 0 (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (7 : ℕ))
          witCoeffs / witParams.Δ 0 ≤ 1 / 8 := fun _ => by
    simp only [sub_self, norm_zero, zero_add, witParams] at herr ⊢
    linarith
  have hsg := Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hle := succProbability_ckksChebBSGSErrorGame_le_of_subgaussian (by decide) witParams 7
    witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
    witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
    witCoinVal (fun _ _ => PMF.uniformOfFintype Bool) 1
    (fun _ => hsg) (fun _ => hsg) (fun _ _ => hsg) witCoeffs witInput
    (fun r => ((chebSum witCoeffs (witInput r) : ℝ) : ℂ)) witInput_abs hnw hbud
  refine ⟨lt_of_le_of_lt hle ?_, ?_, ?_⟩
  · have hsum : ∑ k : Fin 3, (4 + 3 * (0 + 1 + k.val)) = 30 := by decide
    simp only [witParams, Nat.reduceAdd, Nat.reducePow]
    rw [hsum, ← NNReal.coe_lt_coe]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity),
      show -(8 : ℝ) ^ 2 / (2 * 1 ^ 2) = -(32 : ℝ) by norm_num, Real.exp_neg, ← div_eq_mul_inv]
    have hexp : (256 : ℝ) < Real.exp 32 := by
      have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero]
      have hpow : (2 : ℝ) ^ 32 < Real.exp 1 ^ 32 := pow_lt_pow_left₀ h2 (by norm_num) (by decide)
      rw [← Real.exp_natCast_mul, mul_one] at hpow
      norm_num at hpow
      linarith
    have hpos := Real.exp_pos 32
    rw [show (4 : ℝ) * (2 / Real.exp 32) + 4 * (2 / Real.exp 32) +
        120 * (2 / Real.exp 32) = 256 / Real.exp 32 by ring, div_lt_one hpos]
    exact hexp
  · rw [he0, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  · rw [he1, Complex.norm_real, Real.norm_eq_abs]
    norm_num

-- Witness 2 (genuine noise-overflow witness at the true Chebyshev target): exact same degree-3
-- BSGS parameters, polynomial `witCoeffs`, input `witInput = (1/2, -1/2)`, true target
-- `fun r => (chebSum witCoeffs (witInput r) : ℂ)`, `ε_target = 1/8`, and fair `±1` coin
-- secret/RLK laws as Witness 1, adding constant-term input noise `-(2 ^ 29) • 1` (perturbing
-- `(1/2, -1/2)` to `(0, -1)` so `p(0) = -1/2` deviates by `1/4 > 1/8 + err` from true
-- `p(1/2) = -3/4`), forcing `succProbability = 1` via
-- `succProbability_ckksChebBSGSErrorGame_noiseShift_eq_one`.
private example :
    (ckksChebBSGSErrorGame (by decide) witParams 1 1 0 witCoinPolyLaw
      (witCoinPolyLaw.map (· + (-(2 ^ 29 : ℤ)) • (1 : Negacyclic ℤ (2 ^ 2))))
      (fun _ => witCoinPolyLaw) witCoeffs witInput
      (fun r => ((chebSum witCoeffs (witInput r) : ℝ) : ℂ)) (1 / 8)).succProbability = 1 := by
  obtain ⟨herr, hnw⟩ := witErr_and_nowrap
  obtain ⟨he0, -, heZero⟩ := witCheb_eval
  have hcoin (p : Negacyclic ℤ (2 ^ 2)) (hp : p ∈ witCoinPolyLaw.support) (i : Fin (2 ^ 2)) :
      |p.coeffs i| ≤ (7 : ℤ) := by
    obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    simp only [witCoinVal]
    cases ω i <;> decide
  have hzero : witCoinPolyLaw.toOuterMeasure {p | ¬ ∀ i, |p.coeffs i| ≤ (7 : ℤ)} ≤ 0 :=
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun p hp => not_not.mpr (hcoin p hp)).le
  have hsub :
      {e : Negacyclic ℤ (2 ^ 2) | ¬ ∀ r : Fin (2 ^ 2 / 2),
        ‖embedInt (pow_ne_zero 2 two_ne_zero) e r‖ ≤ ((2 ^ 2 : ℕ) : ℝ) * (7 : ℕ)} ⊆
      {e : Negacyclic ℤ (2 ^ 2) | ¬ ∀ i, |e.coeffs i| ≤ (7 : ℤ)} := fun e he hall =>
    he fun r => norm_embedInt_le (pow_ne_zero 2 two_ne_zero) e
      (fun i => by exact_mod_cast hall i) r
  have hin : witCoinPolyLaw.toOuterMeasure
      {e | ¬ ∀ r : Fin (2 ^ 2 / 2),
        ‖embedInt (pow_ne_zero 2 two_ne_zero) e r‖ ≤ ((2 ^ 2 : ℕ) : ℝ) * (7 : ℕ)} ≤ 0 :=
    (MeasureTheory.OuterMeasure.mono _ hsub).trans hzero
  have hx' (r : Fin (2 ^ 2 / 2)) :
      |witInput r + ((-(2 ^ 29 : ℤ) : ℤ) : ℝ) / witParams.Δ (0 + 1 + 1 + 1)| ≤ 1 := by
    simp only [witInput, witParams]
    split_ifs <;> norm_num
  have hdev : (1 / 8 : ℝ) + ckksChebBSGSErr witParams 1 1 0
      (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (7 : ℕ)) witCoeffs / witParams.Δ 0 <
      ‖((chebSum witCoeffs (witInput ⟨0, by decide⟩ +
          ((-(2 ^ 29 : ℤ) : ℤ) : ℝ) / witParams.Δ (0 + 1 + 1 + 1)) : ℝ) : ℂ) -
        ((chebSum witCoeffs (witInput ⟨0, by decide⟩) : ℝ) : ℂ)‖ := by
    have hpt : witInput ⟨0, by decide⟩ +
        ((-(2 ^ 29 : ℤ) : ℤ) : ℝ) / witParams.Δ (0 + 1 + 1 + 1) = 0 := by
      simp only [witInput, witParams]
      norm_num
    rw [hpt, heZero, he0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hΔ0 : witParams.Δ 0 = (2 : ℝ) ^ 30 := rfl
    rw [hΔ0]
    norm_num
    linarith
  exact succProbability_ckksChebBSGSErrorGame_noiseShift_eq_one witParams witCoinPolyLaw
    witCoinPolyLaw (fun _ => witCoinPolyLaw) witCoeffs witInput
    (fun r => ((chebSum witCoeffs (witInput r) : ℝ) : ℂ)) (-(2 ^ 29 : ℤ))
    hx' hnw ⟨0, by decide⟩ hdev hzero hin (fun _ => hzero)

end Cslib.Crypto.RLWE.CKKS
