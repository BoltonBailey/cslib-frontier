/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.AsymModSwitch
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith

/-!
# Probabilistic BFV Decoding-Error Games for Asymmetric Modulus Switching

Extends the deterministic asymmetric `(qA, qB)` ciphertext modulus-switch error bound
`asymModSwitch_phase_error_le` (`CslibFrontier/Crypto/Computational/RLWE/AsymModSwitch.lean`) with
probabilistic BFV decoding-error games, sub-Gaussian tail bounds, and exact `= 1` noise-shift
failure sharpness (background: [AkhavanMahdaviPatelSeoYeo2026], [Brakerski2012],
[FanVercauteren2012], [Hoeffding1963], [Vershynin2018]):

1. **Decoding-error game** (`bfvAsymModSwitchDecodeErrorGame`): samples an integer RLWE secret
   `s_int` from `secretLaw`, a uniform ciphertext mask `a`, and an integer encryption error `v` from
   `errLaw`; encrypts `msg` via `BFV.encrypt t (castPoly s_int) a v msg`, compresses and rescales
   via `asymModRescale q (asymModSwitch qA qB ct)`, decrypts with `BFV.decrypt t (castPoly s_int)`,
   and outputs `true` iff the decrypted plaintext differs from `expected`.
2. **General two-source tail bound** (`succProbability_bfvAsymModSwitchDecodeErrorGame_le`): under
   `0 < qA`, `0 < qB`, and `2 * (t * (B_v + asymModSwitchNoiseBound q qA qB d B_s) + (q % t) *
   (t - 1)) < q`, failure to recover `msg` has probability at most `δ_s + δ_v`.
3. **Sub-Gaussian specialization**
   (`succProbability_bfvAsymModSwitchDecodeErrorGame_le_of_subgaussian`): bounds `δ_s` and `δ_v`
   via `RLWE.toOuterMeasure_polyOfCoeffLaw_le` when secret and error coefficients are drawn
   independently from finite sub-Gaussian laws with variance proxies `σ_s ^ 2` and `σ_v ^ 2`.
4. **Noise-shift failure sharpness**
   (`succProbability_bfvAsymModSwitchDecodeErrorGame_noiseShift_eq_one`): whenever `secretLaw` stays
   within `B_s` and `errLaw` stays within `B_v` of
   `shift := BFV.delta q t • (plainLift msg' - plainLift msg)` with `msg' ≠ expected`, every
   supported execution decrypts to `msg' ≠ expected` and yields exact failure probability `1`
   (setting `expected := msg` witnesses genuine noise-overflow failure at the true plaintext;
   setting `msg' := msg` recovers target-mismatch as the `shift = 0` special case).

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/AsymModSwitch.lean` (deterministic
  `asymModSwitch`, `asymModRescale`, and `asymModSwitch_phase_error_le`) and directly reuses
  `BFV.decrypt_correct_of_nat_bound` and `RLWE.toOuterMeasure_polyOfCoeffLaw_le`.
* Asymmetric parameters `qA ≠ qB` reflect the mask-vs-body rounding tradeoff in
  `asymModSwitchNoiseBound q qA qB d B_s = asymModSwitchCoordErr q qB + d *
  asymModSwitchCoordErr q qA * B_s`, where mask rounding is amplified by `d * B_s` while body
  rounding is unamplified; at `qA = qB = q`, `asymModSwitchNoiseBound` vanishes identically.
* `succProbability_bfvAsymModSwitchDecodeErrorGame_le_of_subgaussian` takes `σ_s, σ_v : ℝ≥0` with no
  positivity side condition: at `σ = 0`, Lean's division-by-zero convention yields
  `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a valid trivial upper bound matching
  `HasSubgaussianMGF`.
* Computational security (IND-CPA / RLWE hiding), BGV/CKKS rescaling, and post-switch homomorphic
  operations are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.bfvAsymModSwitchDecodeErrorGame`: probabilistic BFV decoding-error game for
  asymmetric `(qA, qB)` ciphertext modulus switching and rescaling against target `expected`.

## Main results

* `Cslib.Crypto.RLWE.succProbability_bfvAsymModSwitchDecodeErrorGame_le`: general two-source tail
  union bound on decoding failure.
* `Cslib.Crypto.RLWE.succProbability_bfvAsymModSwitchDecodeErrorGame_le_of_subgaussian`: exponential
  tail bound under independent sub-Gaussian secret and encryption-error coefficients.
* `Cslib.Crypto.RLWE.succProbability_bfvAsymModSwitchDecodeErrorGame_noiseShift_eq_one`: exact `= 1`
  failure probability under a `BFV.delta`-scaled input-error shift (or target mismatch).

## References

Background references only.

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], 2026 IEEE Symposium on Security and
  Privacy (SP), pp. 1463--1482, IEEE, 2026.
* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012, Lecture Notes in Computer Science, vol. 7417, pp. 868--886,
  Springer, 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13--30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto
open Probability ProbabilityTheory
open scoped NNReal

/-! ### 1. Decoding-Error Game -/

/-- Probabilistic BFV decoding-error game for asymmetric `(qA, qB)` ciphertext modulus switching:
samples an integer secret `s_int` from `secretLaw`, a uniform mask `a`, and an integer error `v`
from `errLaw`; encrypts `msg` via `BFV.encrypt`, applies `asymModRescale q (asymModSwitch qA qB ·)`,
decrypts with `BFV.decrypt t (castPoly s_int)`, and outputs `true` iff the result differs from
`expected`. -/
@[expose] noncomputable def bfvAsymModSwitchDecodeErrorGame {d q t : ℕ} [NeZero q] (qA qB : ℕ)
    (secretLaw errLaw : PMF (Negacyclic ℤ d))
    (msg expected : Negacyclic (ZMod t) d) : Game := do
  let s_int ← secretLaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let v ← errLaw
  let ct := BFV.encrypt t (castPoly s_int) a v msg
  let ct' := asymModRescale q (asymModSwitch qA qB ct)
  pure (decide (BFV.decrypt t (castPoly s_int) ct' ≠ expected))

/-! ### 2. Shared Private Tail Helper -/

private theorem toOuterMeasure_bfvAsymModSwitchGame_le {d q t : ℕ} [NeZero t]
    (qA qB B_s B_v : ℕ) (hqa : 0 < qA) (hqb : 0 < qB)
    (secretLaw errLaw : PMF (Negacyclic ℤ d))
    (msg msg' expected : Negacyclic (ZMod t) d) (ev : Set Bool) (δ_s δ_v : ℝ≥0)
    (hsec : secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (herr : errLaw.toOuterMeasure
      {v | ¬ ∀ i, |(v - (BFV.delta q t : ℤ) • (BFV.plainLift msg' - BFV.plainLift msg)).coeffs i| ≤
        (B_v : ℤ)} ≤ δ_v)
    (hdec : 2 * (t * (B_v + asymModSwitchNoiseBound q qA qB d B_s) + (q % t) * (t - 1)) < q)
    (hev : decide (msg' ≠ expected) ∉ ev) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (bfvAsymModSwitchDecodeErrorGame (q := q) qA qB secretLaw errLaw msg
        expected).toOuterMeasure ev ≤
      ((δ_s + δ_v : ℝ≥0) : ENNReal) := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  dsimp only
  rw [bfvAsymModSwitchDecodeErrorGame, ENNReal.coe_add]
  simp only [pmf_norm]
  refine (PMF.toOuterMeasure_bind_le_add secretLaw _ {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ev
      (δ_v : ENNReal) fun s_int _ hs =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    (PMF.toOuterMeasure_bind_le_add errLaw _ _ ev 0 fun v _ hv => ?_).trans
      (by simpa only [add_zero] using herr)).trans (add_le_add hsec le_rfl)
  let ct := BFV.encrypt t (castPoly s_int) a v msg
  obtain ⟨hph_ms, hbd_ms⟩ := asymModSwitch_phase_error_le (Nat.zero_lt_of_lt hdec) hqa hqb s_int
    (not_not.mp hs) ct
  let shift : Negacyclic ℤ d := (BFV.delta q t : ℤ) • (BFV.plainLift msg' - BFV.plainLift msg)
  have hph : (asymModRescale q (asymModSwitch qA qB ct)).phase (castPoly s_int) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift msg' +
        ((v - shift) + asymModSwitchPhaseError qA qB s_int ct)) := by
    rw [hph_ms, BFV.phase_encrypt, ← map_add]
    congr 1
    dsimp only [shift]
    rw [smul_sub]
    abel
  have hbd (i : Fin d) :
      |((v - shift) + asymModSwitchPhaseError qA qB s_int ct).coeffs i| ≤
        ((B_v + asymModSwitchNoiseBound q qA qB d B_s : ℕ) : ℤ) := by
    rw [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (not_not.mp hv i) (hbd_ms i))
  have hdec_eq := BFV.decrypt_correct_of_nat_bound (castPoly s_int) _ msg' _ hph hbd hdec
  dsimp only [ct] at hdec_eq
  rw [PMF.toOuterMeasure_pure_apply, hdec_eq, ite_eq_right hev]

/-! ### 3. General, Sub-Gaussian, and Noise-Shift Theorems -/

/-- General two-source tail bound for `bfvAsymModSwitchDecodeErrorGame`: under `0 < qA`, `0 < qB`,
and `2 * (t * (B_v + asymModSwitchNoiseBound q qA qB d B_s) + (q % t) * (t - 1)) < q`, the
probability of failing to recover `msg` is at most `δ_s + δ_v`. -/
theorem succProbability_bfvAsymModSwitchDecodeErrorGame_le {d q t : ℕ} [NeZero t]
    (qA qB B_s B_v : ℕ) (hqa : 0 < qA) (hqb : 0 < qB)
    (secretLaw errLaw : PMF (Negacyclic ℤ d)) (msg : Negacyclic (ZMod t) d)
    (hdec : 2 * (t * (B_v + asymModSwitchNoiseBound q qA qB d B_s) + (q % t) * (t - 1)) < q)
    (δ_s δ_v : ℝ≥0)
    (hsec : secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (herr : errLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ≤ δ_v) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (bfvAsymModSwitchDecodeErrorGame (q := q) qA qB secretLaw errLaw msg msg).succProbability ≤
      δ_s + δ_v :=
  Game.succProbability_le_of_toOuterMeasure_true_le
    (toOuterMeasure_bfvAsymModSwitchGame_le qA qB B_s B_v hqa hqb secretLaw errLaw msg msg msg
      {true} δ_s δ_v hsec (by simpa only [sub_self, smul_zero, sub_zero] using herr) hdec
      (by simp))

/-- Sub-Gaussian specialization for `bfvAsymModSwitchDecodeErrorGame`: when secret and error
coefficients are drawn independently from finite sub-Gaussian laws with variance proxies `σ_s ^ 2`
and `σ_v ^ 2`, failure probability is at most
`d * (2 * exp (-(B_s + 1)² / (2 * σ_s²))) + d * (2 * exp (-(B_v + 1)² / (2 * σ_v²)))`. -/
theorem succProbability_bfvAsymModSwitchDecodeErrorGame_le_of_subgaussian
    {d q t : ℕ} [NeZero t] {Ω_s Ω_v : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_v] [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v]
    (qA qB B_s B_v : ℕ) (hqa : 0 < qA) (hqb : 0 < qB)
    (μ_s : Fin d → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (hsub_s : ∀ r, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s r).toMeasure)
    (μ_v : Fin d → PMF Ω_v) (val_v : Ω_v → ℤ) (σ_v : ℝ≥0)
    (hsub_v : ∀ r, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v r).toMeasure)
    (msg : Negacyclic (ZMod t) d)
    (hdec : 2 * (t * (B_v + asymModSwitchNoiseBound q qA qB d B_s) + (q % t) * (t - 1)) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (bfvAsymModSwitchDecodeErrorGame (q := q) qA qB
        ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun r => val_s (ω r))
        ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun r => val_v (ω r))
        msg msg).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) :=
  succProbability_bfvAsymModSwitchDecodeErrorGame_le qA qB B_s B_v hqa hqb _ _ msg hdec _ _
    (toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s hsub_s)
    (toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v hsub_v)

/-- Exact `= 1` failure sharpness under a `BFV.delta`-scaled input-error shift (or target mismatch):
when `msg' ≠ expected`, `secretLaw` stays within `B_s`, and `errLaw` stays within `B_v` of
`BFV.delta q t • (plainLift msg' - plainLift msg)`, every supported execution decrypts to
`msg' ≠ expected` and yields failure probability `1`. -/
theorem succProbability_bfvAsymModSwitchDecodeErrorGame_noiseShift_eq_one {d q t : ℕ} [NeZero t]
    (qA qB B_s B_v : ℕ) (hqa : 0 < qA) (hqb : 0 < qB)
    (secretLaw errLaw : PMF (Negacyclic ℤ d))
    (msg msg' expected : Negacyclic (ZMod t) d) (hne : msg' ≠ expected)
    (hdec : 2 * (t * (B_v + asymModSwitchNoiseBound q qA qB d B_s) + (q % t) * (t - 1)) < q)
    (hsec : secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ 0)
    (herr : errLaw.toOuterMeasure
      {v | ¬ ∀ i, |(v - (BFV.delta q t : ℤ) • (BFV.plainLift msg' - BFV.plainLift msg)).coeffs i| ≤
        (B_v : ℤ)} ≤ 0) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (bfvAsymModSwitchDecodeErrorGame (q := q) qA qB secretLaw errLaw msg
        expected).succProbability = 1 :=
  Game.succProbability_eq_one_of_toOuterMeasure_false_zero <| by
    simpa only [add_zero, ENNReal.coe_zero] using
      toOuterMeasure_bfvAsymModSwitchGame_le qA qB B_s B_v hqa hqb secretLaw errLaw msg msg'
        expected {false} 0 0 hsec herr hdec (by simp [hne])

/-! ### 4. Concrete Truly Asymmetric (`qB < qA < q`) Non-Degenerate Witnesses -/

private def witCoinVal (x : Bool) : ℤ := if x then 1 else -1

private theorem wit_margin :
    2 * (4 * (8 + asymModSwitchNoiseBound 65537 2048 512 4 8) + (65537 % 4) * (4 - 1)) < 65537 := by
  unfold asymModSwitchNoiseBound asymModSwitchCoordErr
  decide

private theorem wit_coin_tail_zero :
    ((Probability.PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun r => witCoinVal (ω r)).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (8 : ℤ)} ≤ 0 := by
  rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he hbad => ?_]
  rw [PMF.mem_support_map_iff] at he
  obtain ⟨ω, _, rfl⟩ := he
  refine hbad fun i => ?_
  dsimp only [witCoinVal, Negacyclic.coeffs_ofCoeffs]
  cases ω i
  · norm_num
  · norm_num

/-- Non-degenerate strictly `< 1` sub-Gaussian witness for truly asymmetric compression
`qB = 512 < qA = 2048 < q = 65537` at `d = 4, t = 4, B_s = B_v = 8, σ_s = σ_v = 1` (`q % t = 1`,
`asymModSwitchNoiseBound = 576`, fair `±1` coin secret and encryption error, nonzero non-constant
plaintext `1 + 2X + 3X³`, and tail `16 * exp (-81 / 2) ≤ 16 / 41 < 1`). -/
private example :
    let coinLaw := (Probability.PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map fun ω =>
      Negacyclic.ofCoeffs fun r => witCoinVal (ω r)
    let msg : Negacyclic (ZMod 4) 4 := Negacyclic.ofCoeffs ![1, 2, 0, 3]
    512 < 2048 ∧ 2048 < 65537 ∧
      (bfvAsymModSwitchDecodeErrorGame (q := 65537) 2048 512 coinLaw coinLaw msg
        msg).succProbability < 1 := by
  have hle := succProbability_bfvAsymModSwitchDecodeErrorGame_le_of_subgaussian
    (d := 4) (q := 65537) (t := 4) 2048 512 8 8 (by decide) (by decide)
    (fun _ => PMF.uniformOfFintype Bool) witCoinVal 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.uniformOfFintype Bool) witCoinVal 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (Negacyclic.ofCoeffs ![1, 2, 0, 3]) wit_margin
  refine ⟨by decide, by decide, lt_of_le_of_lt hle ?_⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity)]
  have hexp : (41 : ℝ) ≤ Real.exp 40 := by linarith [Real.add_one_le_exp (40 : ℝ)]
  have hinv : Real.exp (-((8 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 41 := by
    refine (Real.exp_le_exp.mpr (by norm_num : _ ≤ (-40 : ℝ))).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp
  push_cast
  linarith

/-- Non-degenerate exact `= 1` genuine noise-overflow failure witness evaluated at the true
plaintext `msg = 1 + 2X + 3X³` on the same truly asymmetric parameters (`qB = 512 < qA = 2048 <
q = 65537`, `d = 4, t = 4`, randomized fair `±1` coin secret and residual error): adding the
constant-term shift `(BFV.delta 65537 4 : ℤ) • 1 = 16384 • 1` flips decryption to
`msg' = 2 + 2X + 3X³ ≠ msg`. -/
private example :
    let coinLaw := (Probability.PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map fun ω =>
      Negacyclic.ofCoeffs fun r => witCoinVal (ω r)
    let msg : Negacyclic (ZMod 4) 4 := Negacyclic.ofCoeffs ![1, 2, 0, 3]
    let shift : Negacyclic ℤ 4 := (BFV.delta 65537 4 : ℤ) • (1 : Negacyclic ℤ 4)
    (bfvAsymModSwitchDecodeErrorGame (q := 65537) 2048 512 coinLaw (coinLaw.map (shift + ·)) msg
      msg).succProbability = 1 := by
  let msg : Negacyclic (ZMod 4) 4 := Negacyclic.ofCoeffs ![1, 2, 0, 3]
  let msg' : Negacyclic (ZMod 4) 4 := Negacyclic.ofCoeffs ![2, 2, 0, 3]
  have hdiff : BFV.plainLift msg' - BFV.plainLift msg = (1 : Negacyclic ℤ 4) := by
    ext i
    fin_cases i
    · decide
    · decide
    · decide
    · decide
  have hne : msg' ≠ msg := by
    intro h0
    have h2 : (2 : ZMod 4) = 1 := by
      simpa only [msg, msg', Negacyclic.coeffs_ofCoeffs, Matrix.cons_val_zero] using
        congrArg (fun p => p.coeffs 0) h0
    exact absurd h2 (by decide)
  refine succProbability_bfvAsymModSwitchDecodeErrorGame_noiseShift_eq_one (d := 4) (q := 65537)
    (t := 4) 2048 512 8 8 (by decide) (by decide) _ _ msg msg' msg hne wit_margin
    wit_coin_tail_zero ?_
  rw [hdiff, PMF.toOuterMeasure_map_apply]
  simpa only [Set.preimage_ofPred_eq, add_sub_cancel_left, Nat.cast_ofNat] using wit_coin_tail_zero

end Cslib.Crypto.RLWE
