/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.InspiRING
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
# Probabilistic Decoding-Error Games and Sub-Gaussian Tails for InspiRING Ring Packing

Probabilistic BFV decoding-error companion to
`CslibFrontier.Crypto.Computational.RLWE.InspiRING` and
`CslibFrontier.Crypto.Computational.RLWE.InspiRING.Pack`, defining the packing decoding-error game,
two-source tail union bound, independent sub-Gaussian specialization, and exact `= 1` query
noise-shift sharpness for InspiRING 2-KSK LWE-to-RLWE ring packing over
`Negacyclic (ZMod q) (2 ^ m)` (background: [AkhavanMahdaviPatelSeoYeo2026], [ChenDaiKimSong2021],
[FanVercauteren2012], [Hoeffding1963], [Vershynin2018]):

1. **Packing decoding-error game** (`packDecodeErrorGame`): samples an arbitrary secret `s`, draws
   the 2-KSK key bundle `(ksk5, kskNeg)` from `keyBundleLaw`, draws uniform LWE masks `a` and
   integer query errors `e`, encrypts BFV-scaled `msg` via `encryptLWEQueries`, runs offline
   `preprocessPack` and single-addition online `pack`, and checks whether
   `BFV.decrypt t s ct ≠ expected`.
2. **Union bound and sub-Gaussian specialization** (`succProbability_packDecodeErrorGame_le`,
   `succProbability_packDecodeErrorGame_le_of_subgaussian`): under `1 ≤ m`, `Odd q`,
   `q ≤ 2 ^ (ℓ * b)`, and the BFV decoding margin
   `2 * (t * (B_e + packNoiseBound m b ℓ B_ksk) + (q % t) * (t - 1)) < q`, bounds decoding failure
   at `expected = msg` by `2 * ℓ * δ_ksk + δ_q` for any secret distribution `secretLaw` via
   `RLWE.toOuterMeasure_kskLaw_bind_le` (applied to `ksk5` and `kskNeg`),
   `pack_phase_encryptLWEQueries`, and `BFV.decrypt_correct_of_nat_bound`; specializes both KSK
   and query error laws to independent sub-Gaussian coordinate products via
   `RLWE.toOuterMeasure_polyOfCoeffLaw_le` and
   `Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian`.
3. **Exact `= 1` noise-shift failure sharpness**
   (`succProbability_packDecodeErrorGame_noiseShift_eq_one`): shifting query errors by the BFV
   plaintext difference
   `δ_plain i := (BFV.delta q t : ℤ) * ((msg'.coeffs i).val - (msg.coeffs i).val)`
   with `msg' ≠ expected` shifts the packed phase to `msg'` modulo `q`, forcing
   `BFV.decrypt t s ct = msg' ≠ expected` and `succProbability = 1` (witnessing genuine query
   noise-overflow failure at the true plaintext `expected = msg` when `msg' ≠ msg`, and recovering
   target-mismatch failure at `msg' = msg`).

## Scope

* **Arbitrary secret law and uniform masks:** `packNoiseBound` does not depend on `‖s‖`, so all
  three theorems hold for an arbitrary `secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m))` without any
  secret-norm tail event. `packDecodeErrorGame` samples uniform LWE masks `a` matching
  `clientViewLaw` (and every bound holds pointwise for each mask `a`, so fixed-CRS masks satisfy
  the same deterministic noise envelope via `pack_phase_encryptLWEQueries`).
* **Worst-case noise propagation with probabilistic tails:** randomness across `ksk5`, `kskNeg`,
  `a`, and `e` is independent conditional on `s`. All bounds feed entrywise `ℓ_∞` tail events into
  the deterministic worst-case `abs_packNoise_le` and `BFV.decrypt_correct_of_nat_bound` envelope;
  variance-based packing noise bounds, full PIR protocols, adaptive chosen-query privacy, and
  runtime certificates are out of scope.
* **Zero-proxy convention:** `succProbability_packDecodeErrorGame_le_of_subgaussian` imposes no
  positivity guard on `(σ_ksk, σ_q : ℝ≥0)`. At `σ = 0`, Lean's division gives `-B ^ 2 / 0 = 0`,
  reducing each per-coordinate tail to the valid trivial bound `2 * exp 0 = 2`.
* **Relation to sibling modules:** `InspiRING.Pack` proves the deterministic
  `pack_phase_encryptLWEQueries` and `abs_packNoise_le` bounds consumed here; `InspiRING` proves
  fixed-query and seeded pseudorandomness of `(kb, queries)` under `AutomorphCircularSecure` and
  `DecisionModuleLWEWith`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.InspiRING.packDecodeErrorGame`: probabilistic BFV decoding-error game for
  InspiRING 2-KSK LWE-to-RLWE ring packing.

## Main results

* `Cslib.Crypto.RLWE.InspiRING.succProbability_packDecodeErrorGame_le`: two-source tail union
  bound `(2 * ℓ) * δ_ksk + δ_q` on `packDecodeErrorGame` for arbitrary `secretLaw`.
* `Cslib.Crypto.RLWE.InspiRING.succProbability_packDecodeErrorGame_le_of_subgaussian`: independent
  sub-Gaussian specialization of `succProbability_packDecodeErrorGame_le` across KSK and query
  errors.
* `Cslib.Crypto.RLWE.InspiRING.succProbability_packDecodeErrorGame_noiseShift_eq_one`: exact `= 1`
  failure of `packDecodeErrorGame` under a BFV plaintext-difference query-noise shift (witnessing
  genuine noise-overflow failure at the true plaintext `expected = msg` when `msg' ≠ msg`).

## References

Background references only.

* [Rasoul Akhavan Mahdavi, Sarvar Patel, Joon Young Seo, and Kevin Yeo, *InsPIRe:
  Communication-Efficient PIR with Server-Side Preprocessing*, 2026 IEEE Symposium on Security and
  Privacy (SP), pp. 1463--1482, IEEE, 2026][AkhavanMahdaviPatelSeoYeo2026].
* [Hao Chen, Wei Dai, Miran Kim, and Yongsoo Song, *Efficient Homomorphic Conversion Between
  (Ring) LWE Ciphertexts*, Applied Cryptography and Network Security (ACNS 2021), Lecture Notes in
  Computer Science, vol. 12726, pp. 460--479, Springer, 2021][ChenDaiKimSong2021].
* [Junfeng Fan and Frederik Vercauteren, *Somewhat Practical Fully Homomorphic Encryption*,
  Cryptology ePrint Archive, Paper 2012/144, 2012][FanVercauteren2012].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.InspiRING

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Packing Decoding-Error Game and Shared Helpers -/

/-- Probabilistic BFV decoding-error game for InspiRING 2-KSK ring packing: samples secret `s`
from `secretLaw`, 2-KSK key bundle `kb` from `keyBundleLaw`, uniform LWE masks `a`, and integer
query errors `e` from `queryErrLaw`; encrypts BFV-scaled `msg` via `encryptLWEQueries`, packs via
`preprocessPack` and `pack`, and returns `true` iff `BFV.decrypt t s ct ≠ expected`. -/
@[expose] noncomputable def packDecodeErrorGame (m q t ℓ b : ℕ) [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (kskErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (queryErrLaw : PMF (Fin (2 ^ m) → ℤ))
    (msg expected : Negacyclic (ZMod t) (2 ^ m)) : Game := do
  let s ← secretLaw
  let kb ← keyBundleLaw b ℓ (kskErrLaw.map (castPoly (q := q))) s
  let a ← PMF.uniformOfFintype (Fin (2 ^ m) → Fin (2 ^ m) → ZMod q)
  let e ← queryErrLaw
  let qs := encryptLWEQueries s a (fun i => (e i : ZMod q))
    (fun i => (BFV.delta q t : ZMod q) * ((msg.coeffs i).val : ZMod q))
  let ct := pack (preprocessPack b qs.masks kb) qs.bodies
  pure (decide (BFV.decrypt t s ct ≠ expected))

private theorem pack_decrypt_eq_of_noiseShift {m q t ℓ b B_ksk B_e : ℕ}
    (hm : 1 ≤ m) [NeZero t] (hq_odd : Odd q) (hq_decomp : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (kb : KeyBundle (2 ^ m) q ℓ)
    (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m)) (hkb : IsKeyBundle b s kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ (B_ksk : ℤ))
    (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ (B_ksk : ℤ))
    (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q) (e : Fin (2 ^ m) → ℤ)
    (msg msg' : Negacyclic (ZMod t) (2 ^ m))
    (he : ∀ i : Fin (2 ^ m),
      |e i - (BFV.delta q t : ℤ) * (((msg'.coeffs i).val : ℤ) - ((msg.coeffs i).val : ℤ))| ≤
        (B_e : ℤ))
    (hdec : 2 * (t * (B_e + packNoiseBound m b ℓ B_ksk) + (q % t) * (t - 1)) < q) :
    let qs := encryptLWEQueries s a (fun i => (e i : ZMod q))
      (fun i => (BFV.delta q t : ZMod q) * ((msg.coeffs i).val : ZMod q))
    BFV.decrypt t s (pack (preprocessPack b qs.masks kb) qs.bodies) = msg' := by
  let r_e : Fin (2 ^ m) → ℤ := fun i =>
    e i - (BFV.delta q t : ℤ) * (((msg'.coeffs i).val : ℤ) - ((msg.coeffs i).val : ℤ))
  let v : Negacyclic ℤ (2 ^ m) := Negacyclic.ofCoeffs r_e + packNoise b a kb e5 eNeg
  have hph : (pack (preprocessPack b
      (encryptLWEQueries s a (fun i => (e i : ZMod q))
        (fun i => (BFV.delta q t : ZMod q) * ((msg.coeffs i).val : ZMod q))).masks kb)
      (encryptLWEQueries s a (fun i => (e i : ZMod q))
        (fun i => (BFV.delta q t : ZMod q) * ((msg.coeffs i).val : ZMod q))).bodies).phase s =
      castPoly (q := q) ((BFV.delta q t : ℤ) • BFV.plainLift msg' + v) := by
    rw [pack_phase_encryptLWEQueries hm hq_odd b hq_decomp s kb e5 eNeg hkb]
    ext i
    simp only [v, r_e, castPoly, Negacyclic.coeffs_add, Negacyclic.coeffs_smul, coeffs_mapPoly,
      BFV.coeffs_plainLift, Int.coe_castRingHom, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    ring
  have hv (i : Fin (2 ^ m)) : |v.coeffs i| ≤ (B_e + packNoiseBound m b ℓ B_ksk : ℕ) := by
    simp only [v, Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add]
    have h1 := he i
    have h2 : |(packNoise b a kb e5 eNeg).coeffs i| ≤ (packNoiseBound m b ℓ B_ksk : ℤ) :=
      abs_packNoise_le hm b a kb e5 eNeg he5 heNeg i
    linarith [abs_add_le (r_e i) ((packNoise b a kb e5 eNeg).coeffs i)]
  exact BFV.decrypt_correct_of_nat_bound s _ msg' v hph hv hdec

private theorem toOuterMeasure_packGame_bind_le {m q ℓ b B_ksk : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (kskErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (queryErrLaw : PMF (Fin (2 ^ m) → ℤ))
    (badQ : Set (Fin (2 ^ m) → ℤ)) (ev : Set Bool)
    (cont : Negacyclic (ZMod q) (2 ^ m) → KeyBundle (2 ^ m) q ℓ →
      (Fin (2 ^ m) → Fin (2 ^ m) → ZMod q) → (Fin (2 ^ m) → ℤ) → PMF Bool)
    (δ_ksk δ_q : ℝ≥0)
    (hksk : kskErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (hq_err : queryErrLaw.toOuterMeasure badQ ≤ δ_q)
    (hgood : ∀ s kb a e e5 eNeg, IsKeyBundle b s kb e5 eNeg →
      (∀ j i, |(e5 j).coeffs i| ≤ (B_ksk : ℤ)) → (∀ j i, |(eNeg j).coeffs i| ≤ (B_ksk : ℤ)) →
      e ∉ badQ → (cont s kb a e).toOuterMeasure ev ≤ 0) :
    (do
      let s ← secretLaw
      let kb ← keyBundleLaw b ℓ (kskErrLaw.map (castPoly (q := q))) s
      let a ← PMF.uniformOfFintype (Fin (2 ^ m) → Fin (2 ^ m) → ZMod q)
      let e ← queryErrLaw
      cont s kb a e).toOuterMeasure ev ≤
      (((2 * ℓ : ℝ≥0) * δ_ksk + δ_q : ℝ≥0) : ℝ≥0∞) := by
  simp only [keyBundleLaw, pmf_norm]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun s => ?_
  refine (toOuterMeasure_kskLaw_bind_le kskErrLaw s (galoisAutomorph 5 odd_five s) hksk ev _
    (errRest := (ℓ : ℝ≥0) * δ_ksk + δ_q) fun ksk5 ⟨e5, hk5, he5⟩ => ?_).trans_eq (by
      congr 1
      ring)
  refine toOuterMeasure_kskLaw_bind_le kskErrLaw s
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s) hksk ev _
    (errRest := δ_q) fun kskNeg ⟨eNeg, hkNeg, heNeg⟩ => ?_
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    (Probability.PMF.toOuterMeasure_bind_le_add queryErrLaw _ badQ ev 0
      fun e _ he => hgood s ⟨ksk5, kskNeg⟩ a e e5 eNeg ⟨hk5, hkNeg⟩ he5 heNeg he).trans
      (by simpa only [add_zero] using hq_err)

/-! ### 2. Union Bound, Sub-Gaussian Specialization, and Exact `= 1` Sharpness -/

/-- Two-source tail union bound on `packDecodeErrorGame`: for `1 ≤ m`, `[NeZero t]`, `Odd q`,
`q ≤ 2 ^ (ℓ * b)`, the BFV decoding margin
`2 * (t * (B_e + packNoiseBound m b ℓ B_ksk) + (q % t) * (t - 1)) < q`, and arbitrary secret
distribution `secretLaw`, the probability that InspiRING ring packing fails to recover `msg` is at
most `(2 * ℓ) * δ_ksk + δ_q`. -/
theorem succProbability_packDecodeErrorGame_le {m q t ℓ b B_ksk B_e : ℕ}
    (hm : 1 ≤ m) [NeZero t] (hq_odd : Odd q) (hq_decomp : q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (kskErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (queryErrLaw : PMF (Fin (2 ^ m) → ℤ))
    (msg : Negacyclic (ZMod t) (2 ^ m))
    (hdec : 2 * (t * (B_e + packNoiseBound m b ℓ B_ksk) + (q % t) * (t - 1)) < q)
    (δ_ksk δ_q : ℝ≥0)
    (hksk : kskErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (hq_err : queryErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_e : ℤ)} ≤ δ_q) :
    let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
    (packDecodeErrorGame m q t ℓ b secretLaw kskErrLaw queryErrLaw msg msg).succProbability ≤
      (2 * ℓ : ℝ≥0) * δ_ksk + δ_q := by
  let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold packDecodeErrorGame
  refine toOuterMeasure_packGame_bind_le (B_ksk := B_ksk) secretLaw kskErrLaw queryErrLaw
    {e | ¬ ∀ i, |e i| ≤ (B_e : ℤ)} {true} _ δ_ksk δ_q hksk hq_err
    fun s kb a e e5 eNeg hkb he5 heNeg he_ok => ?_
  have hok : BFV.decrypt t s (pack (preprocessPack b
      (encryptLWEQueries s a (fun i => (e i : ZMod q))
        (fun i => (BFV.delta q t : ZMod q) * ((msg.coeffs i).val : ZMod q))).masks kb)
      (encryptLWEQueries s a (fun i => (e i : ZMod q))
        (fun i => (BFV.delta q t : ZMod q) * ((msg.coeffs i).val : ZMod q))).bodies) = msg :=
    pack_decrypt_eq_of_noiseShift hm hq_odd hq_decomp s kb e5 eNeg hkb he5 heNeg a e msg msg
      (fun i => by simpa only [sub_self, mul_zero, sub_zero] using not_not.mp he_ok i) hdec
  simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
    hok, ne_eq, not_true_eq_false, ↓reduceIte, le_rfl]

/-- Independent sub-Gaussian specialization of `succProbability_packDecodeErrorGame_le`:
specializes `kskErrLaw` and `queryErrLaw` to independent coordinate-product sub-Gaussian laws over
distinct `[Finite]` carriers with variance proxies `(σ_ksk ^ 2, σ_q ^ 2)` (with no positivity
assumption on the proxies) for arbitrary `secretLaw`. -/
theorem succProbability_packDecodeErrorGame_le_of_subgaussian {m q t ℓ b B_ksk B_e : ℕ}
    {Ω_ksk Ω_q : Type*}
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    [Finite Ω_q] [MeasurableSpace Ω_q] [MeasurableSingletonClass Ω_q]
    (hm : 1 ≤ m) [NeZero t] (hq_odd : Odd q) (hq_decomp : q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin (2 ^ m) → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (val_q : Ω_q → ℤ) (μ_q : Fin (2 ^ m) → PMF Ω_q) (σ_q : ℝ≥0)
    (hsub_ksk : ∀ i, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (hsub_q : ∀ i, HasSubgaussianMGF (fun x => (val_q x : ℝ)) (σ_q ^ 2) (μ_q i).toMeasure)
    (msg : Negacyclic (ZMod t) (2 ^ m))
    (hdec : 2 * (t * (B_e + packNoiseBound m b ℓ B_ksk) + (q % t) * (t - 1)) < q) :
    let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
    (packDecodeErrorGame m q t ℓ b secretLaw
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      ((Probability.PMF.pi μ_q).map fun ω i => val_q (ω i))
      msg msg).succProbability ≤
      (2 * ℓ * 2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2))) +
      (2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_q : ℝ) ^ 2))) := by
  let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
  have hksk := (toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk hsub_ksk).trans_eq (by
    rw [Real.toNNReal_mul (Nat.cast_nonneg _), Real.toNNReal_natCast])
  have hq_err : ((Probability.PMF.pi μ_q).map fun ω i => val_q (ω i)).toOuterMeasure
      {e | ¬ ∀ i, |e i| ≤ (B_e : ℤ)} ≤
      (((2 ^ m : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_q : ℝ) ^ 2))) : ℝ≥0) := by
    simpa only [Fintype.card_fin, Real.toNNReal_mul (Nat.cast_nonneg _), Real.toNNReal_natCast]
      using Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ_q val_q σ_q B_e hsub_q
        (fun ω i => val_q (ω i)) {e | ¬ ∀ i, |e i| ≤ (B_e : ℤ)} (fun _ h => h)
  refine (succProbability_packDecodeErrorGame_le hm hq_odd hq_decomp secretLaw _ _ msg hdec
    _ _ hksk hq_err).trans_eq ?_
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, mul_assoc]

/-- Exact `= 1` noise-shift decoding failure of `packDecodeErrorGame`: shifting query errors by
`δ_plain i := (BFV.delta q t : ℤ) * ((msg'.coeffs i).val - (msg.coeffs i).val)` with
`msg' ≠ expected` shifts the packed decryption output to `msg' ≠ expected`, forcing failure
probability `1` whenever the KSK and shifted query-error bad-event tails have mass `≤ 0` and the
BFV decoding margin holds. Setting `expected = msg` with `msg' ≠ msg` witnesses genuine query
noise-overflow failure at the true plaintext `msg`; setting `msg' = msg` recovers target-mismatch
failure. -/
theorem succProbability_packDecodeErrorGame_noiseShift_eq_one {m q t ℓ b B_ksk B_e : ℕ}
    (hm : 1 ≤ m) [NeZero t] (hq_odd : Odd q) (hq_decomp : q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (kskErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (queryErrLaw : PMF (Fin (2 ^ m) → ℤ))
    (msg msg' expected : Negacyclic (ZMod t) (2 ^ m)) (hne : msg' ≠ expected)
    (hdec : 2 * (t * (B_e + packNoiseBound m b ℓ B_ksk) + (q % t) * (t - 1)) < q)
    (hksk : kskErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0)
    (hq_err : queryErrLaw.toOuterMeasure
      {e | ¬ ∀ i : Fin (2 ^ m),
        |e i - (BFV.delta q t : ℤ) * (((msg'.coeffs i).val : ℤ) - ((msg.coeffs i).val : ℤ))| ≤
          (B_e : ℤ)} ≤ 0) :
    let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
    (packDecodeErrorGame m q t ℓ b secretLaw kskErrLaw queryErrLaw msg expected).succProbability =
      1 := by
  let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold packDecodeErrorGame
  refine (toOuterMeasure_packGame_bind_le (B_ksk := B_ksk) secretLaw kskErrLaw queryErrLaw
    _ {false} _ 0 0 hksk hq_err fun s kb a e e5 eNeg hkb he5 heNeg he_ok => ?_).trans_eq (by simp)
  have hdec' : BFV.decrypt t s (pack (preprocessPack b
      (encryptLWEQueries s a (fun i => (e i : ZMod q))
        (fun i => (BFV.delta q t : ZMod q) * ((msg.coeffs i).val : ZMod q))).masks kb)
      (encryptLWEQueries s a (fun i => (e i : ZMod q))
        (fun i => (BFV.delta q t : ZMod q) * ((msg.coeffs i).val : ZMod q))).bodies) = msg' :=
    pack_decrypt_eq_of_noiseShift hm hq_odd hq_decomp s kb e5 eNeg hkb he5 heNeg a e msg msg'
      (not_not.mp he_ok) hdec
  simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
    decide_eq_false_iff_not, hdec', ne_eq, not_not, hne, ↓reduceIte, le_rfl]

/-! ### 3. Closed Non-Degenerate Witnesses -/

private def witCoinVal (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witCoinPolyLaw : PMF (Negacyclic ℤ (2 ^ 2)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => witCoinVal (ω i)

private noncomputable def witCoinVecLaw : PMF (Fin (2 ^ 2) → ℤ) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map fun ω i =>
    witCoinVal (ω i)

private def witMsg : Negacyclic (ZMod 2) (2 ^ 2) :=
  Negacyclic.ofCoeffs fun i => if i.val = 0 then 0 else 1

private theorem wit_params_ok :
    Odd 1073741823 ∧ 1073741823 ≤ 2 ^ (3 * 10) ∧
    2 * (2 * (7 + packNoiseBound 2 10 3 7) + (1073741823 % 2) * (2 - 1)) < 1073741823 :=
  ⟨⟨536870911, by decide⟩, by decide, by decide⟩

-- Witness 1 (joint-satisfiability instantiation): strictly `< 1` sub-Gaussian decoding-error
-- bound (`56 / exp 32 < 1`) at `m = 2` (`d = 4`, exercising both `ksk5` via `fiveChainSteps` and
-- `kskNeg`), `t = 2`, odd `q = 1073741823`, `b = 10, ℓ = 3`, uniform secret `s`, nonzero plaintext
-- `witMsg = (0, 1, 1, 1)`, and randomized fair `±1` coin KSK and query errors
-- (`σ = 1, B_ksk = B_e = 7`).
private example :
    (packDecodeErrorGame 2 1073741823 2 3 10 (PMF.uniformOfFintype _) witCoinPolyLaw witCoinVecLaw
      witMsg witMsg).succProbability < 1 := by
  obtain ⟨hq_odd, hq_decomp, hdec⟩ := wit_params_ok
  have hsg := Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hle := succProbability_packDecodeErrorGame_le_of_subgaussian
    (B_ksk := 7) (B_e := 7) (by decide) hq_odd hq_decomp
    (PMF.uniformOfFintype (Negacyclic (ZMod 1073741823) (2 ^ 2)))
    witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
    witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ => hsg) (fun _ => hsg) witMsg hdec
  refine lt_of_le_of_lt hle ?_
  rw [← NNReal.coe_lt_coe]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity),
    show -(8 : ℝ) ^ 2 / (2 * 1 ^ 2) = -(32 : ℝ) by norm_num, Real.exp_neg, ← div_eq_mul_inv]
  have hexp : (56 : ℝ) < Real.exp 32 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero]
    have hpow : (2 : ℝ) ^ 32 < Real.exp 1 ^ 32 := pow_lt_pow_left₀ h2 (by norm_num) (by decide)
    rw [← Real.exp_natCast_mul, mul_one] at hpow
    norm_num at hpow
    linarith
  have hpos := Real.exp_pos 32
  rw [show (24 : ℝ) * (2 / Real.exp 32) + 4 * (2 / Real.exp 32) = 56 / Real.exp 32 by ring,
    div_lt_one hpos]
  exact hexp

-- Witness 2 (genuine query noise-overflow witness at the true plaintext): exact same `m = 2`
-- parameters (exercising both `ksk5` and `kskNeg`), uniform secret `s`, fair `±1` coin KSK errors,
-- and true plaintext `expected = witMsg = (0, 1, 1, 1)` as Witness 1, shifting query error
-- coordinate `0` by `BFV.delta 1073741823 2 = 536870911` (so the packed ciphertext decrypts to
-- `(1, 1, 1, 1) ≠ witMsg`), forcing `succProbability = 1` via
-- `succProbability_packDecodeErrorGame_noiseShift_eq_one`.
private example :
    (packDecodeErrorGame 2 1073741823 2 3 10 (PMF.uniformOfFintype _) witCoinPolyLaw
      (witCoinVecLaw.map fun e i => e i + if i.val = 0 then (BFV.delta 1073741823 2 : ℤ) else 0)
      witMsg witMsg).succProbability = 1 := by
  obtain ⟨hq_odd, hq_decomp, hdec⟩ := wit_params_ok
  let msg' : Negacyclic (ZMod 2) (2 ^ 2) := Negacyclic.ofCoeffs fun _ => 1
  have hne : msg' ≠ witMsg := fun h => by
    have h0 := congrArg (fun p : Negacyclic (ZMod 2) (2 ^ 2) => p.coeffs ⟨0, by decide⟩) h
    simp [msg', witMsg] at h0
  have hksk : witCoinPolyLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (7 : ℤ)} ≤ 0 :=
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he => not_not.mpr <| by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      intro i
      simp only [witCoinVal]
      cases ω i <;> decide).le
  have hq_err : (witCoinVecLaw.map fun e i =>
      e i + if i.val = 0 then (BFV.delta 1073741823 2 : ℤ) else 0).toOuterMeasure
      {e | ¬ ∀ i : Fin (2 ^ 2),
        |e i - (BFV.delta 1073741823 2 : ℤ) *
          (((msg'.coeffs i).val : ℤ) - ((witMsg.coeffs i).val : ℤ))| ≤ (7 : ℤ)} ≤ 0 :=
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he => not_not.mpr <| by
      obtain ⟨e₀, he₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he₀
      intro i
      have hshift :
          (if i.val = 0 then (BFV.delta 1073741823 2 : ℤ) else 0) =
            (BFV.delta 1073741823 2 : ℤ) *
              (((msg'.coeffs i).val : ℤ) - ((witMsg.coeffs i).val : ℤ)) := by
        fin_cases i <;> decide
      rw [← hshift, add_sub_cancel_right]
      simp only [witCoinVal]
      cases ω i <;> decide).le
  exact succProbability_packDecodeErrorGame_noiseShift_eq_one (B_ksk := 7) (B_e := 7)
    (by decide) hq_odd hq_decomp (PMF.uniformOfFintype _) witCoinPolyLaw _ witMsg msg' witMsg hne
    hdec hksk hq_err

end Cslib.Crypto.RLWE.InspiRING
