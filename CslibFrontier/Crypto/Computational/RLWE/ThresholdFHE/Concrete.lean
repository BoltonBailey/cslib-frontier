/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Concrete.Smudging
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging
public import CslibFrontier.Crypto.Game.StatisticalIndistinguishability
public import CslibFrontier.Languages.Probabilistic.Sharing

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Decryption Margin, Finite-Control Transfers, and PPT Breaks for Threshold RLWE FHE

Complements `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Concrete.Smudging` with:

1. **Decryption error games and margin boundary breaks**: defines probabilistic 1-round threshold
   decoding-error games (`bfvThresholdDecodeErrorGame`, `bgvThresholdDecodeErrorGame`) with
   `≤ δ_e` tail-probability bounds (`< 1` when `δ_e < 1`), exact half-step margin-boundary breaks
   (`bfvThreshold_halfStep_decrypt_ne_zero`, `bgvThreshold_halfStep_decrypt_ne`), and exact
   full-step `Δ • 1` overflow failure (`succProbability_bfvThresholdDecodeErrorGame_shift_eq_one`).
2. **Word encodings, asymptotic `DecisionModuleLWEWith` confidentiality, and finite-control
   transfers**: proves `StatisticallyIndistinguishable` and `ComputationallyIndistinguishable` for
   `Q`-ciphertext smudged transcripts, proves asymptotic single-ciphertext corrupt-share +
   ciphertext confidentiality directly from `DecisionModuleLWEWith`
   (`corruptShareCt_indistinguishable_of_moduleLWEWith`), and lifts rank-1 `ModuleLWE` hardness into
   concrete `WithinDistinguisherControl` bounds (`corruptShareCt_controlWithin_of_moduleLWE`) with
   asymptotic recovery (`corruptShareCt_indistinguishable_of_controlWithin`).
3. **Concrete PPT word distinguishers and typed `advantage = 1` breaks**: constructs
   polynomial-time TM word distinguishers (`zeroSmudgingWordDistinguisher` at `Q = 1, ct.mask = 0`,
   `zeroSmudgingMaskWordDistinguisher` at `d = 1, 0 < Q` and arbitrary `ct.mask`, including
   `ct.mask ≠ 0`, and `fullCorruptWordDistinguisher` at `n = 1, d = 1, zero error`) refuting
   `ComputationallyIndistinguishable` and concrete bounds satisfying
   `∀ B, PolynomiallyBounded B.profile → ∃ κ, ε κ B < 1`, alongside typed `PMF.map` coalition
   breaks (`bfv_fullCorrupt_advantage_eq_one`, `bgv_fullCorrupt_advantage_eq_one`,
   `bfv_authorizedCorrupt_advantage_eq_one`).

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.bfvThresholdDecodeErrorGame`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bgvThresholdDecodeErrorGame`: 1-round threshold decryption
  error games under random ciphertext noise and coalition smudging.
* `Cslib.Crypto.RLWE.ThresholdFHE.coalitionResidueEquiv`,
  `Cslib.Crypto.RLWE.ThresholdFHE.coalitionSharesEquiv`,
  `Cslib.Crypto.RLWE.ThresholdFHE.encCoalitionResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.encodeMultiAdditiveView`,
  `Cslib.Crypto.RLWE.ThresholdFHE.encodeMultiAdditiveTranscript`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiAdditiveRealEnsemble`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiAdditiveSimEnsemble`: flat coalition-residue equivalences
  and word-encoded full `Q`-ciphertext shared-key additive threshold transcript ensembles (pairing
  public `(q, cts, targets)` with the adversary view).
* `Cslib.Crypto.RLWE.ThresholdFHE.corruptShareCtLaw`,
  `Cslib.Crypto.RLWE.ThresholdFHE.replicatedCorruptShareCtLaw`,
  `Cslib.Crypto.RLWE.ThresholdFHE.encodeCorruptShareAndCt`,
  `Cslib.Crypto.RLWE.ThresholdFHE.corruptShareCtEnsemble`: additive/replicated corrupt-share and
  rank-1 ciphertext distributions and word ensembles.
* `Cslib.Crypto.RLWE.ThresholdFHE.corruptShareShiftDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.zeroSmudgingWordDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.zeroSmudgingMaskWordDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.fullCorruptWordDistinguisher`: word-level reduction and PPT
  break distinguishers.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bfvThresholdDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bgvThresholdDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvThreshold_halfStep_decrypt_ne_zero`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bgvThreshold_halfStep_decrypt_ne`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bfvThresholdDecodeErrorGame_shift_eq_one`: error
  game tail bounds, exact half-step margin-boundary breaks, and full-step `Δ • 1` overflow.
* `Cslib.Crypto.RLWE.ThresholdFHE.multiAdditive_controlWithin`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiAdditive_statisticallyIndistinguishable`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiAdditive_indistinguishable_of_negligible_smudging`:
  information-theoretic concrete and asymptotic `Q`-ciphertext full-transcript simulation.
* `Cslib.Crypto.RLWE.ThresholdFHE.corruptShareCtLaw_eq_prod`,
  `Cslib.Crypto.RLWE.ThresholdFHE.replicatedCorruptShareCtLaw_eq_prod`,
  `Cslib.Crypto.RLWE.ThresholdFHE.isPPT_corruptShareShiftDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.corruptShareCt_indistinguishable_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.ThresholdFHE.corruptShareCt_controlWithin_of_moduleLWE`,
  `Cslib.Crypto.RLWE.ThresholdFHE.corruptShareCt_indistinguishable_of_controlWithin`: asymptotic
  `DecisionModuleLWEWith` and finite-control corrupt-share ciphertext confidentiality.
* `Cslib.Crypto.RLWE.ThresholdFHE.not_multiAdditive_indistinguishable_zeroSmudging`,
  `Cslib.Crypto.RLWE.ThresholdFHE.not_multiAdditive_controlWithin_zeroSmudging`,
  `Cslib.Crypto.RLWE.ThresholdFHE.not_multiAdditive_indistinguishable_zeroSmudging_of_phase_ne`,
  `Cslib.Crypto.RLWE.ThresholdFHE.not_multiAdditive_controlWithin_zeroSmudging_of_phase_ne`,
  `Cslib.Crypto.RLWE.ThresholdFHE.not_corruptShareCt_indistinguishable_fullCorrupt`,
  `Cslib.Crypto.RLWE.ThresholdFHE.not_corruptShareCt_controlWithin_fullCorrupt`: exact
  zero-smudging (`Q = 1, ct.mask = 0` for arbitrary `d`, and `d = 1, 0 < Q` for arbitrary
  `ct.mask` including `ct.mask ≠ 0`) and full-corruption (`n = 1, d = 1, zero error`) breaks.

## Scope

The computational ciphertext confidentiality results
(`corruptShareCt_indistinguishable_of_moduleLWEWith`, `corruptShareCt_controlWithin_of_moduleLWE`,
and `corruptShareCt_indistinguishable_of_controlWithin`) are proved in the **standard model** for
**single-ciphertext (one-time), fixed-two-message, symmetric-key, static-corruption, additive
`n`-of-`n`** only; they do not model partial-decryption transcripts, public keys, or
evaluation/relinearization keys. In the smudging and decoding games (`multiAdditive_*` and
threshold decoding-error games), `cts`, `S`, and `C` are static/non-adaptive and passive,
`multiAdditiveRealEnsemble` and `multiAdditiveSimEnsemble` include the public transcript context
`(q κ, cts κ, targets κ)` alongside `encodeMultiAdditiveView (C κ) v` so uniform distinguishers
receive the modulus, ciphertexts, and public targets directly, `multiAdditiveSim` is a
`noncomputable` ideal `PMF`, and `multiAdditive_controlWithin` is information-theoretic (it
ignores `WithinDistinguisherControl`). Concrete finite-control wrappers, word-encoding bridges,
and break distinguishers are original formalization infrastructure; primary paper PDFs were not
locally inspected for internal theorem or section locators, and no `CslibFrontierResults/` entries
are claimed.

## References

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 3.11 (concrete game-based security framework).
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 1: Decryption Margin Error Games (`< 1`) and `= 1` Boundary Breaks -/

/-- Probabilistic 1-round threshold BFV decoding-error game: draws ciphertext noise `e ← errLaw`
and smudging polynomials `e_sm ← piFintype (polyUniformPMF d B_sm)` over coalition `S`, returning
`true` iff `bfvDecrypt` fails to recover `m`. -/
@[expose] noncomputable def bfvThresholdDecodeErrorGame {d t q : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (B_sm : ℕ) (s : Negacyclic (ZMod q) d)
    (s_share : ι → Negacyclic (ZMod q) d) (a : Negacyclic (ZMod q) d)
    (errLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) : Game :=
  errLaw.bind fun e =>
    (piFintype fun _ : S => polyUniformPMF d B_sm).map fun e_sm =>
      decide (bfvDecrypt t S (BFV.encrypt t s a e m)
        (fun i => bfvPartial (BFV.encrypt t s a e m) (s_share i)
          (if h : i ∈ S then e_sm ⟨i, h⟩ else 0)) ≠ m)

/-- Probabilistic 1-round threshold BGV decoding-error game: draws ciphertext noise `e ← errLaw`
and smudging polynomials `e_sm ← piFintype (polyUniformPMF d B_sm)` over coalition `S`, returning
`true` iff `bgvDecrypt` fails to recover `m`. -/
@[expose] noncomputable def bgvThresholdDecodeErrorGame {d t q : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (B_sm : ℕ) (s : Negacyclic (ZMod q) d)
    (s_share : ι → Negacyclic (ZMod q) d) (a : Negacyclic (ZMod q) d)
    (errLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) : Game :=
  errLaw.bind fun e =>
    (piFintype fun _ : S => polyUniformPMF d B_sm).map fun e_sm =>
      decide (bgvDecrypt t S (BGV.encrypt t s a e m)
        (fun i => bgvPartial t (BGV.encrypt t s a e m) (s_share i)
          (if h : i ∈ S then e_sm ⟨i, h⟩ else 0)) ≠ m)

private theorem mem_support_piFintype_coord {E α : Type*} [Fintype E] {μ : E → PMF α}
    {w : E → α} (hw : w ∈ (piFintype μ).support) (x : E) : w x ∈ (μ x).support := by
  rw [PMF.mem_support_iff, piFintype_apply, Finset.prod_ne_zero_iff] at hw
  exact (PMF.mem_support_iff _ _).mpr (hw x (Finset.mem_univ x))

private theorem succProbability_thresholdDecode_le_of_clean {d B_e B_sm : ℕ} {E : Type*}
    [Fintype E] {errLaw : PMF (Negacyclic ℤ d)}
    (fail : Negacyclic ℤ d → (E → Negacyclic ℤ d) → Bool)
    (hclean : ∀ e : Negacyclic ℤ d, (∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)) →
      ∀ e_sm : E → Negacyclic ℤ d,
        (∀ i : E, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ)) →
        fail e e_sm = false)
    {δ_e : ℝ≥0}
    (htail : errLaw.toOuterMeasure {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)} ≤ δ_e) :
    Game.succProbability (errLaw.bind fun e =>
      (piFintype fun _ : E => polyUniformPMF d B_sm).map fun e_sm => fail e e_sm) ≤ δ_e := by
  have houter : (errLaw.bind fun e =>
      (piFintype fun _ : E => polyUniformPMF d B_sm).map fun e_sm =>
        fail e e_sm).toOuterMeasure {true} ≤ (δ_e : ℝ≥0∞) := by
    refine (PMF.toOuterMeasure_bind_le_add errLaw _ {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)}
      {true} 0 fun e _ he => ?_).trans (by simpa only [add_zero] using htail)
    have hfalse : ((piFintype fun _ : E => polyUniformPMF d B_sm).map fun e_sm =>
        fail e e_sm) = PMF.pure false := by
      rw [← PMF.bind_pure_comp]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun e_sm hsm => ?_
      have hsm' : ∀ i : E, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ) := fun i k =>
        (mem_support_polyUniformPMF d B_sm _).mp (mem_support_piFintype_coord hsm i) k
      simp [hclean e (not_not.mp he) e_sm hsm']
    rw [hfalse]
    simp
  rw [PMF.toOuterMeasure_apply_singleton] at houter
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top houter).trans_eq (ENNReal.toNNReal_coe δ_e)

/-- Tail-probability upper bound for `bfvThresholdDecodeErrorGame`: whenever
`2 * (t * (B_e + S.card * B_sm) + (q % t) * (t - 1)) < q` and `Pr[‖e‖_∞ > B_e] ≤ δ_e`, decoding
failure probability is at most `δ_e`. -/
theorem succProbability_bfvThresholdDecodeErrorGame_le {d t q B_e B_sm : ℕ} [NeZero t]
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (s : Negacyclic (ZMod q) d)
    (s_share : ι → Negacyclic (ZMod q) d) (hs : ∑ i ∈ S, s_share i = s)
    (a : Negacyclic (ZMod q) d) (errLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hmargin : 2 * (t * (B_e + S.card * B_sm) + (q % t) * (t - 1)) < q)
    {δ_e : ℝ≥0}
    (htail : errLaw.toOuterMeasure {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)} ≤ δ_e) :
    (bfvThresholdDecodeErrorGame S B_sm s s_share a errLaw m).succProbability ≤ δ_e := by
  unfold bfvThresholdDecodeErrorGame
  refine succProbability_thresholdDecode_le_of_clean (E := S) _ (fun e he' e_sm hsm' => ?_) htail
  have hdec := bfv_decrypt_correct_of_sum S s s_share hs (BFV.encrypt t s a e m) m e
    (fun i => if h : i ∈ S then e_sm ⟨i, h⟩ else 0) (BFV.phase_encrypt t s a e m)
    he' (fun i hi k => by simp only [hi, ↓reduceDIte]; exact hsm' ⟨i, hi⟩ k) hmargin
  simp [hdec]

/-- Tail-probability upper bound for `bgvThresholdDecodeErrorGame`: whenever
`2 * ((t / 2 + t * B_e) + S.card * t * B_sm) < q` and `Pr[‖e‖_∞ > B_e] ≤ δ_e`, decoding
failure probability is at most `δ_e`. -/
theorem succProbability_bgvThresholdDecodeErrorGame_le {d t q B_e B_sm : ℕ} [NeZero t]
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (s : Negacyclic (ZMod q) d)
    (s_share : ι → Negacyclic (ZMod q) d) (hs : ∑ i ∈ S, s_share i = s)
    (a : Negacyclic (ZMod q) d) (errLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hmargin : 2 * ((t / 2 + t * B_e) + S.card * t * B_sm) < q)
    {δ_e : ℝ≥0}
    (htail : errLaw.toOuterMeasure {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)} ≤ δ_e) :
    (bgvThresholdDecodeErrorGame S B_sm s s_share a errLaw m).succProbability ≤ δ_e := by
  unfold bgvThresholdDecodeErrorGame
  refine succProbability_thresholdDecode_le_of_clean (E := S) _ (fun e he' e_sm hsm' => ?_) htail
  have hv : ∀ k : Fin d, |(centerLiftPoly m + (t : ℤ) • e).coeffs k| ≤
      ((t / 2 + t * B_e : ℕ) : ℤ) := fun k => by
    have hm := abs_centerLiftPoly_le m k
    have htri : |(centerLiftPoly m + (t : ℤ) • e).coeffs k| ≤
        |(centerLiftPoly m).coeffs k| + (t : ℤ) * |e.coeffs k| := by
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
        smul_eq_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg t)] using
        abs_add_le ((centerLiftPoly m).coeffs k) ((t : ℤ) * e.coeffs k)
    have hmul := mul_le_mul_of_nonneg_left (he' k) (Int.natCast_nonneg t)
    rw [Nat.cast_add, Nat.cast_mul]
    exact htri.trans (add_le_add hm hmul)
  have hmod : castPoly (q := t) (centerLiftPoly m + (t : ℤ) • e) = m := by
    rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]
  have hdec := bgv_decrypt_correct_of_sum S s s_share hs (BGV.encrypt t s a e m)
    (centerLiftPoly m + (t : ℤ) • e) m (fun i => if h : i ∈ S then e_sm ⟨i, h⟩ else 0)
    (BGV.phase_encrypt t s a e m) hmod hv
    (fun i hi k => by simp only [hi, ↓reduceDIte]; exact hsm' ⟨i, hi⟩ k) hmargin
  simp [hdec]

/-- Exact boundary sharpness of the BFV threshold margin guard: at
`q = 2 * t * (B_e + S.card * B_sm)` (`q % t = 0`, where the strict inequality becomes equality),
worst-case noise `e = B_e` and smudging `e_sm = -B_sm` cause `bfvDecrypt` to fail on `m = 0`. -/
theorem bfvThreshold_halfStep_decrypt_ne_zero {d t B_e B_sm : ℕ} [NeZero d]
    {ι : Type*} (S : Finset ι) (ht : 1 < t) (hM : 0 < B_e + S.card * B_sm)
    (s : Negacyclic (ZMod (2 * t * (B_e + S.card * B_sm))) d)
    (s_share : ι → Negacyclic (ZMod (2 * t * (B_e + S.card * B_sm))) d)
    (hs : ∑ i ∈ S, s_share i = s)
    (a : Negacyclic (ZMod (2 * t * (B_e + S.card * B_sm))) d) :
    let e : Negacyclic ℤ d := Negacyclic.ofCoeffs fun _ => (B_e : ℤ)
    let e_sm : ι → Negacyclic ℤ d := fun _ => Negacyclic.ofCoeffs fun _ => -(B_sm : ℤ)
    bfvDecrypt t S (BFV.encrypt t s a e (0 : Negacyclic (ZMod t) d))
      (fun i => bfvPartial (BFV.encrypt t s a e (0 : Negacyclic (ZMod t) d))
        (s_share i) (e_sm i)) ≠ 0 := by
  intro e e_sm
  let q := 2 * t * (B_e + S.card * B_sm)
  let M := B_e + S.card * B_sm
  have hcomb : combine S (BFV.encrypt t s a e 0)
      (fun i => bfvPartial (BFV.encrypt t s a e 0) (s_share i) (e_sm i)) =
      castPoly (e - ∑ i ∈ S, e_sm i) := by
    have hc := combine_scaled_eq S 1 s s_share hs (BFV.encrypt t s a e 0) e_sm
    have hplain : BFV.plainLift (0 : Negacyclic (ZMod t) d) = 0 := by
      ext i; simp [BFV.plainLift]
    have hps : (fun i => partialScaled 1 (BFV.encrypt t s a e 0) (s_share i) (e_sm i)) =
        (fun i => bfvPartial (BFV.encrypt t s a e 0) (s_share i) (e_sm i)) :=
      funext fun i => by simp [partialScaled, bfvPartial]
    rw [← hps, hc, BFV.phase_encrypt, hplain, smul_zero, zero_add, one_smul, ← map_sub]
  have hcoeff0 : (combine S (BFV.encrypt t s a e 0)
      (fun i => bfvPartial (BFV.encrypt t s a e 0) (s_share i) (e_sm i))).coeffs ⟨0, NeZero.pos d⟩ =
      ((M : ℕ) : ZMod q) := by
    rw [hcomb, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_sub, Pi.sub_apply,
      Negacyclic.coeffs_sum, Finset.sum_apply]
    simp only [e, e_sm, Finset.sum_const, nsmul_eq_mul, mul_neg, sub_neg_eq_add, M]
    push_cast
    rfl
  intro hzero
  have h0 := congrArg (fun p : Negacyclic (ZMod t) d => p.coeffs ⟨0, NeZero.pos d⟩) hzero
  simp only [bfvDecrypt, BFV.decrypt, Ciphertext.phase, mul_zero, sub_zero,
    Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_zero, Pi.zero_apply, hcoeff0] at h0
  exact ZMod.modulusSwitch_halfStep_ne_zero ht hM
    (by simpa only [q, M, Int.cast_natCast] using h0)

/-- Exact boundary sharpness of the BGV threshold margin guard: at
`q = 2 * (B_v + S.card * t * B_sm)` with `¬ t ∣ q` (automatic when `1 < t` and
`Nat.Coprime t q`), boundary phase `v = -B_v` and smudging `e_sm = +B_sm` cause `bgvDecrypt` to
fail (`bgvDecrypt ... ≠ castPoly v`). -/
theorem bgvThreshold_halfStep_decrypt_ne {d t B_v B_sm : ℕ} [NeZero d]
    {ι : Type*} (S : Finset ι) (hdvd : ¬ t ∣ 2 * (B_v + S.card * t * B_sm))
    (s : Negacyclic (ZMod (2 * (B_v + S.card * t * B_sm))) d)
    (s_share : ι → Negacyclic (ZMod (2 * (B_v + S.card * t * B_sm))) d)
    (hs : ∑ i ∈ S, s_share i = s)
    (a : Negacyclic (ZMod (2 * (B_v + S.card * t * B_sm))) d) :
    let q := 2 * (B_v + S.card * t * B_sm)
    let v : Negacyclic ℤ d := Negacyclic.ofCoeffs fun _ => -(B_v : ℤ)
    let ct : Ciphertext d q := ⟨a, a * s + castPoly v⟩
    let e_sm : ι → Negacyclic ℤ d := fun _ => Negacyclic.ofCoeffs fun _ => (B_sm : ℤ)
    bgvDecrypt t S ct (fun i => bgvPartial t ct (s_share i) (e_sm i)) ≠ castPoly (q := t) v := by
  intro q v ct e_sm
  let M := B_v + S.card * t * B_sm
  have hM : 0 < M := Nat.pos_of_ne_zero fun h => hdvd (by simp [M, h])
  have hq_pos : 0 < q := Nat.mul_pos (by decide) hM
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hcomb : combine S ct (fun i => bgvPartial t ct (s_share i) (e_sm i)) =
      castPoly (v - (t : ℤ) • ∑ i ∈ S, e_sm i) := by
    have hph : ct.phase s = castPoly v := by simp [Ciphertext.phase, ct]
    have hps : (fun i => partialScaled (t : ℤ) ct (s_share i) (e_sm i)) =
        (fun i => bgvPartial t ct (s_share i) (e_sm i)) := rfl
    have hc := combine_scaled_eq S (t : ℤ) s s_share hs ct e_sm
    rw [hps] at hc
    rw [hc, hph, ← map_sub]
  have hcoeff0 : (combine S ct (fun i => bgvPartial t ct (s_share i) (e_sm i))).coeffs
      ⟨0, NeZero.pos d⟩ = ((M : ℕ) : ZMod q) := by
    rw [hcomb, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_sub, Pi.sub_apply,
      Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_sum, Finset.sum_apply]
    simp only [v, e_sm, Finset.sum_const, nsmul_eq_mul]
    have hneg : ((-(B_v : ℤ) - (t : ℤ) * ((S.card : ℤ) * (B_sm : ℤ)) : ℤ) : ZMod q) =
        -((M : ℕ) : ZMod q) := by
      push_cast [M]
      rw [sub_eq_add_neg, neg_add, mul_left_comm (t : ZMod q), mul_assoc]
    rw [hneg]
    have h2m : ((M : ℕ) : ZMod q) + ((M : ℕ) : ZMod q) = 0 := by
      rw [← Nat.cast_add, ← two_mul, show 2 * M = q from rfl, ZMod.natCast_self]
    exact (eq_neg_of_add_eq_zero_left h2m).symm
  intro heq
  have h0 := congrArg (fun p : Negacyclic (ZMod t) d => p.coeffs ⟨0, NeZero.pos d⟩) heq
  simp only [bgvDecrypt, BGV.decrypt, Ciphertext.phase, mul_zero, sub_zero, coeffs_mapPoly,
    Int.coe_castRingHom, coeffs_centerLiftPoly, hcoeff0] at h0
  have hval : ((M : ℕ) : ZMod q).valMinAbs = M :=
    (ZMod.valMinAbs_natCast_eq_self (n := q) (a := M)).mpr (by change M ≤ (2 * M) / 2; omega)
  rw [hval] at h0
  have hv0 : (v.coeffs ⟨0, NeZero.pos d⟩ : ZMod t) = -((M : ℕ) : ZMod t) := by
    simp only [v, M]
    push_cast
    simp
  rw [hv0] at h0
  have hzero : ((2 * M : ℕ) : ZMod t) = 0 := by
    rw [two_mul, Nat.cast_add]
    exact eq_neg_iff_add_eq_zero.mp (by simpa only [Int.cast_natCast] using h0)
  exact hdvd ((ZMod.natCast_eq_zero_iff (2 * M) t).mp hzero)

/-- Exact `= 1` threshold BFV decoding failure under single-step plaintext overflow
`e_shift = Δ • (Negacyclic.ofCoeffs fun _ => 1)`: when `t ∣ q`, `1 < t`, `0 < d`, and
`2 * (t * (S.card * B_sm)) < q` holds, `bfvThresholdDecodeErrorGame` outputs failure with
probability `1`. -/
theorem succProbability_bfvThresholdDecodeErrorGame_shift_eq_one {d t q B_sm : ℕ}
    [NeZero d] {ι : Type*} [DecidableEq ι] (S : Finset ι) (ht : 1 < t) (htq : t ∣ q)
    (s : Negacyclic (ZMod q) d) (s_share : ι → Negacyclic (ZMod q) d)
    (hs : ∑ i ∈ S, s_share i = s) (a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (hmargin : 2 * (t * (S.card * B_sm)) < q) :
    let e_shift : Negacyclic ℤ d := (BFV.delta q t : ℤ) • Negacyclic.ofCoeffs fun _ => (1 : ℤ)
    (bfvThresholdDecodeErrorGame S B_sm s s_share a (PMF.pure e_shift) m).succProbability = 1 := by
  have : NeZero t := ⟨by omega⟩
  intro e_shift
  have hfail : bfvThresholdDecodeErrorGame S B_sm s s_share a (PMF.pure e_shift) m =
      PMF.pure true := by
    unfold bfvThresholdDecodeErrorGame
    rw [PMF.pure_bind, ← PMF.bind_pure_comp]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun e_sm hsm => ?_
    let oneT : Negacyclic (ZMod t) d := Negacyclic.ofCoeffs fun _ => (1 : ZMod t)
    have hplain_one : BFV.plainLift oneT = Negacyclic.ofCoeffs fun _ => (1 : ℤ) := by
      have : Fact (1 < t) := ⟨ht⟩
      ext k
      rw [BFV.coeffs_plainLift, Negacyclic.coeffs_ofCoeffs, ZMod.val_one]
      rfl
    have hphase : (BFV.encrypt t s a e_shift m).phase s =
        castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m + oneT) + (0 : Negacyclic ℤ d)) := by
      have hadd := (BFV.phase_add_noise_le (B₁ := 0) (B₂ := 0) s (BFV.encrypt t s a 0 m)
        (BFV.trivialCt t (BFV.plainLift oneT)) m oneT 0 0 (BFV.phase_encrypt t s a 0 m)
        (by simp) (fun _ => by simp) (fun _ => by simp)).1
      have hcomb : (BFV.encrypt t s a e_shift m).phase s =
          (BFV.encrypt t s a 0 m + BFV.trivialCt t (BFV.plainLift oneT)).phase s := by
        rw [BFV.phase_encrypt, Ciphertext.phase_add, BFV.phase_encrypt, BFV.phase_trivialCt,
          add_zero, ← map_add, hplain_one]
      simpa only [Nat.mod_eq_zero_of_dvd htq, Nat.cast_zero, zero_smul, zero_add, sub_zero] using
        hcomb.trans hadd
    have hsm' : ∀ i ∈ S, ∀ k : Fin d,
        |(if h : i ∈ S then e_sm ⟨i, h⟩ else 0).coeffs k| ≤ (B_sm : ℤ) := fun i hi k => by
      simp only [hi, ↓reduceDIte]
      exact (mem_support_polyUniformPMF d B_sm _).mp (mem_support_piFintype_coord hsm ⟨i, hi⟩) k
    have hdec := bfv_decrypt_correct_of_sum (B_e := 0) S s s_share hs
      (BFV.encrypt t s a e_shift m) (m + oneT) 0 (fun i => if h : i ∈ S then e_sm ⟨i, h⟩ else 0)
      hphase (fun _ => by simp) hsm'
      (by simpa only [zero_add, Nat.mod_eq_zero_of_dvd htq, zero_mul, add_zero] using hmargin)
    have hne : m + oneT ≠ m := by
      intro h
      have h0 := congrArg (fun p : Negacyclic (ZMod t) d => p.coeffs ⟨0, NeZero.pos d⟩) h
      simp only [Negacyclic.coeffs_add, Pi.add_apply, oneT, add_eq_left,
        ZMod.one_eq_zero_iff] at h0
      exact ht.ne' h0
    simp [hdec, hne]
  rw [hfail]
  simp [Game.succProbability]

/-! ### Section 2: Canonical Word Encodings, Finite-Control Transfers, and Asymptotic Security -/

/-- Canonical flat residue index equivalence `Fin (C.card * d) ≃ C × Fin d` ordered by
`C.orderIsoOfFin rfl`. -/
@[expose] def coalitionResidueEquiv {n d : ℕ} (C : Finset (Fin n)) :
    Fin (C.card * d) ≃ C × Fin d :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (C.orderIsoOfFin rfl).toEquiv (Equiv.refl (Fin d)))

/-- Flat residue-vector equivalence identifying `((i : C) → Negacyclic (ZMod q) d)` with
`Fin (C.card * d) → ZMod q`. -/
@[expose] def coalitionSharesEquiv {n d q : ℕ} (C : Finset (Fin n)) :
    ((i : C) → Negacyclic (ZMod q) d) ≃ (Fin (C.card * d) → ZMod q) where
  toFun sh idx := (sh (coalitionResidueEquiv C idx).1).coeffs (coalitionResidueEquiv C idx).2
  invFun v i := Negacyclic.ofCoeffs fun k => v ((coalitionResidueEquiv C).symm (i, k))
  left_inv sh := by
    funext i
    ext k
    simp
  right_inv v := by
    funext idx
    simp

/-- Canonical residue list of a coalition share tuple `sh : (i : C) → Negacyclic (ZMod q) d` of
exact length `C.card * d`. -/
@[expose] def encCoalitionResidues {n d q : ℕ} (C : Finset (Fin n))
    (sh : (i : C) → Negacyclic (ZMod q) d) : List ℕ :=
  List.ofFn fun idx : Fin (C.card * d) => (coalitionSharesEquiv C sh idx).val

/-- `encCoalitionResidues C` is injective whenever `q ≠ 0`. -/
theorem encCoalitionResidues_injective {n d q : ℕ} [NeZero q] (C : Finset (Fin n)) :
    Function.Injective (encCoalitionResidues (d := d) (q := q) C) := by
  intro sh₁ sh₂ h
  have hfn := List.ofFn_injective h
  exact (coalitionSharesEquiv C).injective (funext fun idx =>
    ZMod.val_injective q (congrFun hfn idx))

/-- Canonical word encoding of `MultiAdditiveView d q Q C` as corrupt share residues paired with
the list of `Q` honest partial-decryption residue lists. -/
@[expose] def encodeMultiAdditiveView {d q n Q : ℕ} (C : Finset (Fin n))
    (v : MultiAdditiveView d q Q C) : List Bool :=
  encProd (encList encNat) (encList (encList encNat))
    (encCoalitionResidues C v.1,
      List.ofFn fun k : Fin Q => encCoalitionResidues (Finset.univ \ C) (v.2 k))

/-- `encodeMultiAdditiveView C` is injective whenever `q ≠ 0`. -/
theorem encodeMultiAdditiveView_injective {d q n Q : ℕ} [NeZero q] (C : Finset (Fin n)) :
    Function.Injective (encodeMultiAdditiveView (d := d) (q := q) (Q := Q) C) := by
  intro v₁ v₂ h
  have hp := (encProd (encList encNat) (encList (encList encNat))).injective h
  refine Prod.ext (encCoalitionResidues_injective C (congrArg Prod.fst hp)) (funext fun k => ?_)
  exact encCoalitionResidues_injective (Finset.univ \ C)
    (congrFun (List.ofFn_injective (congrArg Prod.snd hp)) k)

/-- Canonical word encoding of the full `Q`-ciphertext shared-key additive threshold decryption
transcript, pairing the public context `(q, cts, targets)` (modulus `q` in binary, ciphertexts via
`encodeCiphertext`, and targets via `coeffResidues`) with the adversary view
`encodeMultiAdditiveView C v`. -/
@[expose] def encodeMultiAdditiveTranscript {d q n Q : ℕ} (C : Finset (Fin n))
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (v : MultiAdditiveView d q Q C) : List Bool :=
  encProd
    (encProd encNat (encProd (encList encBits) (encList (encList encNat))))
    encBits
    ((q,
      (List.ofFn fun k : Fin Q => encodeCiphertext (cts k),
       List.ofFn fun k : Fin Q => coeffResidues (targets k))),
      encodeMultiAdditiveView C v)

/-- `encodeMultiAdditiveTranscript C cts targets` is injective in the adversary view whenever
`q ≠ 0`. -/
theorem encodeMultiAdditiveTranscript_injective {d q n Q : ℕ} [NeZero q] (C : Finset (Fin n))
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d) :
    Function.Injective (encodeMultiAdditiveTranscript C cts targets) := by
  intro v₁ v₂ h
  have hp := (encProd
    (encProd encNat (encProd (encList encBits) (encList (encList encNat))))
    encBits).injective h
  exact encodeMultiAdditiveView_injective C (congrArg Prod.snd hp)

/-- Encoded full-transcript word ensemble for real `Q`-ciphertext shared-key additive `n`-of-`n`
threshold decryption, pairing public `(q κ, cts κ, targets κ)` with the adversary view
`encodeMultiAdditiveView (C κ) v`. -/
@[expose] noncomputable def multiAdditiveRealEnsemble (d q n Q B_sm : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (cts : (κ : ℕ) → Fin (Q κ) → Ciphertext (d κ) (q κ))
    (targets : (κ : ℕ) → Fin (Q κ) → Negacyclic (ZMod (q κ)) (d κ))
    (C : (κ : ℕ) → Finset (Fin (n κ))) (κ : ℕ) : PMF (List Bool) :=
  (multiAdditiveReal (scale κ) (B_sm κ) (s κ) (cts κ) (C κ)).map
    (encodeMultiAdditiveTranscript (C κ) (cts κ) (targets κ))

/-- Encoded full-transcript word ensemble for simulated `Q`-ciphertext shared-key additive
`n`-of-`n` threshold decryption, pairing public `(q κ, cts κ, targets κ)` with the simulated
adversary view `encodeMultiAdditiveView (C κ) v`. -/
@[expose] noncomputable def multiAdditiveSimEnsemble (d q n Q B_sm : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (scale : ℕ → ℤ) (cts : (κ : ℕ) → Fin (Q κ) → Ciphertext (d κ) (q κ))
    (targets : (κ : ℕ) → Fin (Q κ) → Negacyclic (ZMod (q κ)) (d κ))
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ) (κ : ℕ) : PMF (List Bool) :=
  (multiAdditiveSim (scale κ) (B_sm κ) (cts κ) (targets κ) (C κ) (hC κ)).map
    (encodeMultiAdditiveTranscript (C κ) (cts κ) (targets κ))

/-- Information-theoretic finite-control (`WithinDistinguisherControl`) simulation bound for
`Q`-ciphertext shared-key additive threshold decryption full-transcript word ensembles (static /
non-adaptive passive `cts`, `targets`, `C`, with `noncomputable` ideal simulator
`multiAdditiveSim`; holds unconditionally across all distinguishers regardless of
`WithinDistinguisherControl`). -/
theorem multiAdditive_controlWithin (d q n Q B_e B_sm : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (cts : (κ : ℕ) → Fin (Q κ) → Ciphertext (d κ) (q κ))
    (targets : (κ : ℕ) → Fin (Q κ) → Negacyclic (ZMod (q κ)) (d κ))
    (errs : (κ : ℕ) → Fin (Q κ) → Negacyclic ℤ (d κ))
    (hphase : ∀ κ (k : Fin (Q κ)),
      (cts κ k).phase (s κ) = targets κ k + castPoly (scale κ • errs κ k))
    (he : ∀ κ (k : Fin (Q κ)) (j : Fin (d κ)), |(errs κ k).coeffs j| ≤ (B_e κ : ℤ))
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ) :
    Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (multiAdditiveRealEnsemble d q n Q B_sm scale s cts targets C κ) (W κ))
      (fun W κ => distinguishingGame
        (multiAdditiveSimEnsemble d q n Q B_sm scale cts targets C hC κ) (W κ))
      WithinDistinguisherControl
      (fun κ _ => (Q κ : ℝ≥0) * smudgingError (d κ) (B_e κ) (B_sm κ)) := by
  intro κ _ W _
  exact Game.advantage_bind_le_of_closeTo
    ((multiAdditive_closeTo (scale κ) (s κ) (cts κ) (targets κ) (errs κ) (hphase κ) (he κ)
      (C κ) (hC κ)).map (encodeMultiAdditiveTranscript (C κ) (cts κ) (targets κ))) _

/-- Asymptotic statistical indistinguishability for `Q`-ciphertext shared-key additive threshold
decryption full transcripts: polynomially bounded query count `Q` and negligible smudging error
yield `StatisticallyIndistinguishable`. -/
theorem multiAdditive_statisticallyIndistinguishable
    (d q n Q B_e B_sm : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (cts : (κ : ℕ) → Fin (Q κ) → Ciphertext (d κ) (q κ))
    (targets : (κ : ℕ) → Fin (Q κ) → Negacyclic (ZMod (q κ)) (d κ))
    (errs : (κ : ℕ) → Fin (Q κ) → Negacyclic ℤ (d κ))
    (hphase : ∀ κ (k : Fin (Q κ)),
      (cts κ k).phase (s κ) = targets κ k + castPoly (scale κ • errs κ k))
    (he : ∀ κ (k : Fin (Q κ)) (j : Fin (d κ)), |(errs κ k).coeffs j| ≤ (B_e κ : ℤ))
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ)
    (hQ : PolynomiallyBounded Q)
    (hneg : Negligible fun κ => smudgingError (d κ) (B_e κ) (B_sm κ)) :
    StatisticallyIndistinguishable
      (multiAdditiveRealEnsemble d q n Q B_sm scale s cts targets C)
      (multiAdditiveSimEnsemble d q n Q B_sm scale cts targets C hC) :=
  ⟨fun κ => (Q κ : ℝ≥0) * smudgingError (d κ) (B_e κ) (B_sm κ),
    Negligible.polynomiallyBoundedNNReal_mul (.natCast hQ) hneg, fun κ =>
    (multiAdditive_closeTo (scale κ) (s κ) (cts κ) (targets κ) (errs κ) (hphase κ) (he κ)
      (C κ) (hC κ)).map (encodeMultiAdditiveTranscript (C κ) (cts κ) (targets κ))⟩

/-- Asymptotic computational indistinguishability for `Q`-ciphertext shared-key additive threshold
decryption full transcripts (including public `(q κ, cts κ, targets κ)`), obtained from
`multiAdditive_statisticallyIndistinguishable`. -/
theorem multiAdditive_indistinguishable_of_negligible_smudging (d q n Q B_e B_sm : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (cts : (κ : ℕ) → Fin (Q κ) → Ciphertext (d κ) (q κ))
    (targets : (κ : ℕ) → Fin (Q κ) → Negacyclic (ZMod (q κ)) (d κ))
    (errs : (κ : ℕ) → Fin (Q κ) → Negacyclic ℤ (d κ))
    (hphase : ∀ κ (k : Fin (Q κ)),
      (cts κ k).phase (s κ) = targets κ k + castPoly (scale κ • errs κ k))
    (he : ∀ κ (k : Fin (Q κ)) (j : Fin (d κ)), |(errs κ k).coeffs j| ≤ (B_e κ : ℤ))
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ)
    (hQ : PolynomiallyBounded Q)
    (hneg : Negligible fun κ => smudgingError (d κ) (B_e κ) (B_sm κ)) :
    ComputationallyIndistinguishable
      (multiAdditiveRealEnsemble d q n Q B_sm scale s cts targets C)
      (multiAdditiveSimEnsemble d q n Q B_sm scale cts targets C hC) :=
  (multiAdditive_statisticallyIndistinguishable d q n Q B_e B_sm scale s cts
    targets errs hphase he C hC hQ hneg).computationallyIndistinguishable

/-! #### Corrupt-Share Ciphertext Confidentiality: Exact Independence & MLWE -/

/-- Joint distribution of additive `n`-of-`n` corrupt shares `(s_i)_{i ∈ C}` paired with a rank-1
RLWE ciphertext encrypting modular plaintext `m_q` under secret `s`. -/
@[expose] noncomputable def corruptShareCtLaw {d q n : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m_q : Negacyclic (ZMod q) d) (C : Finset (Fin n)) :
    PMF (((i : C) → Negacyclic (ZMod q) d) × Ciphertext d q) := do
  let s ← secretLaw
  let shares ← ProbComp.eval (ProbComp.sampleAdditiveShares n s)
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let e ← errorLaw
  return (fun i : C => shares i.val, ⟨a, a * s + e + m_q⟩)

/-- Joint distribution of replicated-SS corrupt shares `(share_i)_{i ∈ C}` paired with a rank-1
RLWE ciphertext encrypting modular plaintext `m_q` under secret `s`. -/
@[expose] noncomputable def replicatedCorruptShareCtLaw {Party : Type*} [Fintype Party]
    [DecidableEq Party] {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m_q : Negacyclic (ZMod q) d) (C : Finset Party) :
    PMF (((i : C) → ReplicatedShare A (Negacyclic (ZMod q) d) i.val) × Ciphertext d q) :=
  secretLaw.bind fun s =>
    (PMF.uniformOfFintype (ReplicatedKey A (Negacyclic (ZMod q) d))).bind fun r =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        errorLaw.bind fun e =>
          PMF.pure (fun i : C =>
            (replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.val,
            ⟨a, a * s + e + m_q⟩)

/-- Exact statistical independence of proper additive corrupt shares from the RLWE ciphertext:
for `C ≠ Finset.univ`, `corruptShareCtLaw` factors as uniform corrupt shares times `shiftCtLaw`. -/
theorem corruptShareCtLaw_eq_prod {d q n : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m_q : Negacyclic (ZMod q) d) (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    corruptShareCtLaw secretLaw errorLaw m_q C =
      (PMF.uniformOfFintype ((i : C) → Negacyclic (ZMod q) d)).bind fun s_C =>
        (shiftCtLaw secretLaw errorLaw m_q).map (s_C, ·) := by
  have : NeZero n := ⟨fun h => by subst h; exact hC (Finset.eq_univ_of_forall fun i => i.elim0)⟩
  unfold corruptShareCtLaw shiftCtLaw
  have hsub (s : Negacyclic (ZMod q) d) :
      ((ProbComp.eval (ProbComp.sampleAdditiveShares n s)).bind fun shares =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          errorLaw.bind fun e => PMF.pure
            (fun i : C => shares i.val, (⟨a, a * s + e + m_q⟩ : Ciphertext d q))) =
      (PMF.uniformOfFintype ((i : C) → Negacyclic (ZMod q) d)).bind fun s_C =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          errorLaw.bind fun e => PMF.pure (s_C, (⟨a, a * s + e + m_q⟩ : Ciphertext d q)) := by
    rw [← ProbComp.eval_restrict_sampleAdditiveShares C hC s, PMF.bind_map]
    rfl
  simp only [pmf_norm]
  simp_rw [hsub]
  exact PMF.bind_comm _ _ _

/-- Exact statistical independence of unauthorized replicated-SS corrupt shares from the RLWE
ciphertext: for `¬ A.authorized C`, `replicatedCorruptShareCtLaw` factors as the secret-independent
corrupt-view law times `shiftCtLaw`. -/
theorem replicatedCorruptShareCtLaw_eq_prod {Party : Type*} [Fintype Party] [DecidableEq Party]
    {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m_q : Negacyclic (ZMod q) d) (C : Finset Party) (hC : ¬ A.authorized C) :
    replicatedCorruptShareCtLaw A hempty secretLaw errorLaw m_q C =
      ((PMF.uniformOfFintype ((T : visibleShares A C) → Negacyclic (ZMod q) d)).map
          (replicateView A C)).bind fun s_C =>
        (shiftCtLaw secretLaw errorLaw m_q).map (s_C, ·) := by
  unfold replicatedCorruptShareCtLaw shiftCtLaw
  have hsub (s : Negacyclic (ZMod q) d) :
      ((PMF.uniformOfFintype (ReplicatedKey A (Negacyclic (ZMod q) d))).bind fun r =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          errorLaw.bind fun e => PMF.pure
            (fun i : C => (replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.val,
              (⟨a, a * s + e + m_q⟩ : Ciphertext d q))) =
      ((PMF.uniformOfFintype ((T : visibleShares A C) → Negacyclic (ZMod q) d)).map
          (replicateView A C)).bind fun s_C =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          errorLaw.bind fun e => PMF.pure (s_C, (⟨a, a * s + e + m_q⟩ : Ciphertext d q)) := by
    have hdist :
        (PMF.uniformOfFintype (ReplicatedKey A (Negacyclic (ZMod q) d))).map
            (fun r (i : C) =>
              (replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.val) =
          (PMF.uniformOfFintype ((T : visibleShares A C) → Negacyclic (ZMod q) d)).map
            (replicateView A C) :=
      replicatedUniform_viewDist_eq A (Negacyclic (ZMod q) d) hempty hC s
    have hbind :
        ((PMF.uniformOfFintype (ReplicatedKey A (Negacyclic (ZMod q) d))).bind fun r =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
            errorLaw.bind fun e => PMF.pure
              (fun i : C => (replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s
                i.val, (⟨a, a * s + e + m_q⟩ : Ciphertext d q))) =
        ((PMF.uniformOfFintype (ReplicatedKey A (Negacyclic (ZMod q) d))).map
            (fun r (i : C) =>
              (replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.val)).bind
          fun s_C => (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
            errorLaw.bind fun e => PMF.pure (s_C, (⟨a, a * s + e + m_q⟩ : Ciphertext d q)) := by
      simp only [PMF.bind_map, Function.comp_def]
    rw [hbind, hdist, PMF.bind_map]
  simp only [pmf_norm]
  simp_rw [hsub, PMF.bind_map]
  exact PMF.bind_comm _ _ _

/-- Canonical word encoding of `(corruptShares, ct)` pairing `encCoalitionResidues C s_C` with
`encodeCiphertext ct`. -/
@[expose] def encodeCorruptShareAndCt {d q n : ℕ} (C : Finset (Fin n))
    (s_C : (i : C) → Negacyclic (ZMod q) d) (ct : Ciphertext d q) : List Bool :=
  encProd (encList encNat) encBits (encCoalitionResidues C s_C, encodeCiphertext ct)

/-- `encodeCorruptShareAndCt C` is injective whenever `q ≠ 0`. -/
theorem encodeCorruptShareAndCt_injective {d q n : ℕ} [NeZero q] (C : Finset (Fin n)) :
    Function.Injective (fun p : ((i : C) → Negacyclic (ZMod q) d) × Ciphertext d q =>
      encodeCorruptShareAndCt C p.1 p.2) := by
  intro ⟨s₁, ct₁⟩ ⟨s₂, ct₂⟩ h
  have hp := (encProd (encList encNat) encBits).injective h
  have hs := encCoalitionResidues_injective C (congrArg Prod.fst hp)
  have hct : encodeCiphertext ct₁ = encodeCiphertext ct₂ := congrArg Prod.snd hp
  have hpair := ModuleLWE.encodeSample_injective hct
  exact Prod.ext hs ((pairToCtEquiv d q).symm.injective hpair)

/-- Encoded word ensemble of additive corrupt shares paired with an RLWE encryption of `m_q`. -/
@[expose] noncomputable def corruptShareCtEnsemble (d q n : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m_q : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (C : (κ : ℕ) → Finset (Fin (n κ))) (κ : ℕ) : PMF (List Bool) :=
  (corruptShareCtLaw (polyLaw (secret κ)) (polyLaw (error κ)) (m_q κ) (C κ)).map fun p =>
    encodeCorruptShareAndCt (C κ) p.1 p.2

private noncomputable def approxResidues (count q prec : ℕ) : ProbComp (List ℕ) :=
  OracleComp.replicate count (ProbComp.sampleModNat (prec + count + q.size) q)

private theorem isPPTOn_approxResidues {count q prec : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary) :
    IsPPTOn encUnary (encList encNat)
      (fun κ => approxResidues (count κ) (q κ) (prec κ)) := by
  have hwidth :
      ComputableInPolyTime (fun κ => prec κ + count κ + (q κ).size) encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hprec hcount)
      (ComputableInPolyTime.binary_size.comp hq)
  exact (isPPTOn_sampleModNat hwidth hq).replicate hcount

private theorem closeTo_uniformResidues_approxResidues (count q prec : ℕ) [NeZero q] :
    CloseTo
      ((PMF.uniformOfFintype (Fin count → ZMod q)).map fun v => List.ofFn fun i => (v i).val)
      (ProbComp.eval (approxResidues count q prec))
      (((1 / 2 : ℝ≥0) ^ prec : ℝ≥0) : ℝ≥0∞) := by
  refine (ProbComp.closeTo_replicate_sampleModNat_add_size count prec q).mono (le_of_eq ?_)
  rw [ENNReal.coe_pow, ENNReal.coe_div two_ne_zero, ENNReal.coe_one, ENNReal.coe_ofNat, one_div,
    one_div, ENNReal.inv_pow]

/-- Word-level `Distinguisher` reduction sampling approximate corrupt-share residues via
`ProbComp.sampleModNat`, shifting the RLWE sample word by `mCoeffs κ`, and invoking `W κ`. -/
noncomputable def corruptShareShiftDistinguisher (count q prec : ℕ → ℕ)
    (mCoeffs : ℕ → List ℕ) (W : Distinguisher) : Distinguisher :=
  fun κ sampleWord => do
    let res ← approxResidues (count κ) (q κ) (prec κ)
    W κ (encProd (encList encNat) encBits (res, shiftWord (q κ) (mCoeffs κ) sampleWord))

/-- Finite-control overhead transfer for `corruptShareShiftDistinguisher`: there exist constants
`(kGlue, sGlue, c, d)` (fixed once for `count, q, prec, mCoeffs`, independent of `B`, `W`, `κ`)
that lift `WithinDistinguisherControl κ B W` via
`ControlTime.exists_withinControlProfile_samplePrepare` (the profile constructor shape is explicit;
the numerical constants `(kGlue, sGlue, c, d)` are existentially quantified). -/
theorem exists_withinDistinguisherControl_corruptShareShift {count q prec : ℕ → ℕ}
    {mCoeffs : ℕ → List ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (κ : ℕ) (B : ControlTime.ControlProfile) (W : Distinguisher),
        WithinDistinguisherControl κ B W →
        WithinDistinguisherControl κ
          (ControlTime.samplePrepareControlProfile kGlue sGlue c d B)
          (corruptShareShiftDistinguisher count q prec mCoeffs W) := by
  have hs : IsPPTOn (encProd encUnary encBits) (encList encNat)
      (fun x => approxResidues (count x.1) (q x.1) (prec x.1)) :=
    (isPPTOn_approxResidues hcount hq hprec).preprocess (ComputableInPolyTime.fst encUnary encBits)
  let E := encProd encUnary encBits
  have hfst := ComputableInPolyTime.fst E (encList encNat)
  have hsh := (computableInPolyTime_shiftWord hq hm).comp hfst
  have hpair := ((ComputableInPolyTime.snd E (encList encNat)).prod hsh).encoding_comp
  have hprep : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List ℕ =>
        (p.1.1, encProd (encList encNat) encBits
          (p.2, shiftWord (q p.1.1) (mCoeffs p.1.1) p.1.2)))
      (encProd E (encList encNat)) E :=
    ((ComputableInPolyTime.fst encUnary encBits).comp hfst).prod hpair
  obtain ⟨k, s, c, d, hc, hd, hwrap⟩ :=
    ControlTime.exists_withinControlProfile_samplePrepare hs hprep
  exact ⟨k, s, c, d, hc, hd, fun κ B W hW => hwrap κ B (fun x => W x.1 x.2) hW⟩

/-- `corruptShareShiftDistinguisher count q prec mCoeffs W` is uniform strict PPT whenever `W`
is uniform strict PPT and `count, q, prec, mCoeffs` are polynomial-time computable. -/
theorem isPPT_corruptShareShiftDistinguisher {count q prec : ℕ → ℕ}
    {mCoeffs : ℕ → List ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat))
    {W : Distinguisher} (hW : IsPPT encBool W) :
    IsPPT encBool (corruptShareShiftDistinguisher count q prec mCoeffs W) := by
  obtain ⟨k, s, c, d, _, _, hctrl⟩ :=
    exists_withinDistinguisherControl_corruptShareShift hcount hq hprec hm
  obtain ⟨B, hB, hBW⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hW
  exact ControlTime.isPPTOn_of_withinControlProfile
    (ControlTime.polynomiallyBounded_samplePrepareSteps hB) (hctrl 0 B W (hBW 0))

private theorem corruptShareCt_real_vs_uniform_hop (d q n prec : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m_q : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ)
    (W : Distinguisher) (κ : ℕ) :
    let W_red := corruptShareShiftDistinguisher (fun j => (C j).card * d j) q prec
      (fun j => coeffResidues (m_q j)) W κ
    let Pair := Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) ×
      (Fin 1 → Fin (d κ) → ZMod (q κ))
    let approxView : PMF (List Bool) :=
      (ProbComp.eval (approxResidues ((C κ).card * d κ) (q κ) (prec κ))).bind fun res =>
        (PMF.uniformOfFintype Pair).map fun p =>
          encProd (encList encNat) encBits (res, ModuleLWE.encodeSample p)
    Game.advantage
        (distinguishingGame (corruptShareCtEnsemble d q n secret error m_q C κ) (W κ))
        (distinguishingGame approxView (W κ)) ≤
      Game.advantage
        (distinguishingGame
          (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ) W_red)
        (distinguishingGame
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) W_red) +
      (1 / 2 : ℝ≥0) ^ prec κ := by
  intro W_red Pair approxView
  let approxReal : PMF (List Bool) :=
    (ProbComp.eval (approxResidues ((C κ).card * d κ) (q κ) (prec κ))).bind fun res =>
      (shiftCtLaw (polyLaw (secret κ)) (polyLaw (error κ)) (m_q κ)).map fun ct =>
        encProd (encList encNat) encBits (res, encodeCiphertext ct)
  have hreal_eq : corruptShareCtEnsemble d q n secret error m_q C κ =
      ((PMF.uniformOfFintype (Fin ((C κ).card * d κ) → ZMod (q κ))).map fun v =>
        List.ofFn fun i => (v i).val).bind fun res =>
          (shiftCtLaw (polyLaw (secret κ)) (polyLaw (error κ)) (m_q κ)).map fun ct =>
            encProd (encList encNat) encBits (res, encodeCiphertext ct) := by
    unfold corruptShareCtEnsemble
    rw [corruptShareCtLaw_eq_prod _ _ (m_q κ) (C κ) (hC κ), PMF.map_bind,
      ← PMF.uniformOfFintype_map_equiv (coalitionSharesEquiv (C κ)), PMF.bind_map, PMF.bind_map]
    simp only [PMF.map_comp]
    rfl
  have hhop1 : Game.advantage
      (distinguishingGame (corruptShareCtEnsemble d q n secret error m_q C κ) (W κ))
      (distinguishingGame approxReal (W κ)) ≤
      (1 / 2 : ℝ≥0) ^ prec κ := by
    rw [hreal_eq]
    exact Game.advantage_bind_le_of_closeTo
      ((closeTo_uniformResidues_approxResidues ((C κ).card * d κ) (q κ) (prec κ)).bind_left _) _
  have hreal_red : distinguishingGame approxReal (W κ) =
      distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ) W_red := by
    unfold distinguishingGame Game.withSetup approxReal W_red corruptShareShiftDistinguisher
      ModuleLWE.realEnsemble
    rw [shiftCtLaw_eq_moduleLWE_map]
    simp only [pmf_norm, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun s => congrArg _ (funext fun res => ?_))
    rw [shiftWord_encodeSample (m_q κ) s]
    rfl
  have hunif_red : distinguishingGame approxView (W κ) =
      distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) W_red := by
    unfold distinguishingGame Game.withSetup approxView W_red corruptShareShiftDistinguisher
      ModuleLWE.uniformEnsemble
    conv_lhs =>
      arg 1; arg 2; ext res
      rw [← uniform_map_shiftSample (m_q κ)]
    simp only [pmf_norm, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun p => congrArg _ (funext fun res => ?_))
    rw [shiftWord_encodeSample (m_q κ) _]
  have hhop2 : Game.advantage (distinguishingGame approxReal (W κ))
      (distinguishingGame approxView (W κ)) ≤
      Game.advantage
        (distinguishingGame
          (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ) W_red)
        (distinguishingGame
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) W_red) := by
    rw [hreal_red, hunif_red]
  rw [add_comm]
  exact (Game.advantage_triangle _ (distinguishingGame approxReal (W κ)) _).trans
    (add_le_add hhop1 hhop2)

/-- **Asymptotic single-ciphertext threshold confidentiality from rank-1 `DecisionModuleLWEWith`**:
in the standard model, for single-ciphertext (one-time), fixed-two-message `(m₀, m₁)`,
symmetric-key, static proper additive corruption `C κ ≠ Finset.univ` (without partial-decryption
transcripts, public keys, or evaluation/relinearization keys), rank-1 `DecisionModuleLWEWith`
implies `ComputationallyIndistinguishable` for `(corruptShares, ct(m₀))` vs
`(corruptShares, ct(m₁))`. -/
theorem corruptShareCt_indistinguishable_of_moduleLWEWith (d q n : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ)
    (hcount : ComputableInPolyTime (fun κ => (C κ).card * d κ) encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => coeffResidues (m₀ κ)) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => coeffResidues (m₁ κ)) encUnary (encList encNat))
    (hLWE : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error) :
    ComputationallyIndistinguishable
      (corruptShareCtEnsemble d q n secret error m₀ C)
      (corruptShareCtEnsemble d q n secret error m₁ C) := by
  intro W hW
  let count : ℕ → ℕ := fun κ => (C κ).card * d κ
  let W₀ := corruptShareShiftDistinguisher count q id (fun κ => coeffResidues (m₀ κ)) W
  let W₁ := corruptShareShiftDistinguisher count q id (fun κ => coeffResidues (m₁ κ)) W
  have hLWE₀ := hLWE.encoded W₀
    (isPPT_corruptShareShiftDistinguisher hcount hq ComputableInPolyTime.id' hm₀ hW)
  have hLWE₁ := hLWE.encoded W₁
    (isPPT_corruptShareShiftDistinguisher hcount hq ComputableInPolyTime.id' hm₁ hW)
  have hprec : Negligible fun κ => (1 / 2 : ℝ≥0) ^ κ := negligible_geometric (by norm_num)
  refine negligible_of_le ((hLWE₀.add hprec).add (hLWE₁.add hprec)) fun κ => ?_
  have h0 := corruptShareCt_real_vs_uniform_hop d q n id secret error m₀ C hC W κ
  have h1 := corruptShareCt_real_vs_uniform_hop d q n id secret error m₁ C hC W κ
  exact (Game.advantage_triangle _ _ _).trans
    (add_le_add h0 ((Game.advantage_comm _ _).trans_le h1))

/-- **Concrete finite-control `(t, ε)` threshold confidentiality transfer from rank-1 `ModuleLWE`**:
in the standard model, for single-ciphertext (one-time), fixed-two-message `(m₀, m₁)`,
symmetric-key, static proper additive corruption `C κ ≠ Finset.univ` (without partial-decryption
transcripts, public keys, or evaluation/relinearization keys), there exist constants
`(kGlue, sGlue, c, dGlue)` (`1 ≤ c, dGlue`) independent of `secret, error, ε` such that
finite-control rank-1 `ModuleLWE` hardness `ε` implies concrete `WithinDistinguisherControl`
indistinguishability of `(corruptShares, ct(m₀))` vs `(corruptShares, ct(m₁))` with
`ControlTime.samplePrepareControlProfile` overhead shape and `sampleModNat` key-precision error
`2 * (1 / 2) ^ prec κ`. -/
theorem corruptShareCt_controlWithin_of_moduleLWE (d q n prec : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ)
    (hcount : ComputableInPolyTime (fun κ => (C κ).card * d κ) encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hm₀ : ComputableInPolyTime (fun κ => coeffResidues (m₀ κ)) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => coeffResidues (m₁ κ)) encUnary (encList encNat)) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
        (ε : ℕ → ControlTime.ControlProfile → ℝ≥0),
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame
            (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ) (W κ))
          (fun W κ => distinguishingGame
            (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
          WithinDistinguisherControl ε →
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame (corruptShareCtEnsemble d q n secret error m₀ C κ) (W κ))
          (fun W κ => distinguishingGame (corruptShareCtEnsemble d q n secret error m₁ C κ) (W κ))
          WithinDistinguisherControl
          (fun κ B =>
            2 * ε κ (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B) +
            2 * (1 / 2 : ℝ≥0) ^ prec κ) := by
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, hctrl₀⟩ :=
    exists_withinDistinguisherControl_corruptShareShift hcount hq hprec hm₀
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hctrl₁⟩ :=
    exists_withinDistinguisherControl_corruptShareShift hcount hq hprec hm₁
  let kGlue := max k₀ k₁
  let sGlue := max s₀ s₁
  let c := max c₀ c₁
  let dGlue := max d₀ d₁
  refine ⟨kGlue, sGlue, c, dGlue, le_trans hc₀ (le_max_left _ _), le_trans hd₀ (le_max_left _ _),
    fun secret error ε hLWE κ B W hW => ?_⟩
  have hmono (k' s' c' d' : ℕ) (hk : k' ≤ kGlue) (hs : s' ≤ sGlue) (hc : c' ≤ c) (hd : d' ≤ dGlue)
      {W' : Distinguisher}
      (h : WithinDistinguisherControl κ
        (ControlTime.samplePrepareControlProfile k' s' c' d' B) W') :
      WithinDistinguisherControl κ
        (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B) W' := by
    refine h.mono (Nat.add_le_add_left hk _) (Nat.add_le_add_left hs _) fun x => ?_
    dsimp only [ControlTime.samplePrepareControlProfile, ControlTime.samplePrepareSteps]
    refine ControlTime.seqTime_le (fun m => Nat.mul_le_mul_left 2
        (ControlTime.gluePoly_mono hc hd le_rfl))
      (ControlTime.prepareSteps_le hc hd fun _ => le_rfl)
      (ControlTime.prepareSteps_mono c dGlue B.profile) _
  have hB₀ := hLWE κ _ _ (hmono k₀ s₀ c₀ d₀ (le_max_left _ _) (le_max_left _ _)
    (le_max_left _ _) (le_max_left _ _) (hctrl₀ κ B W hW))
  have hB₁ := hLWE κ _ _ (hmono k₁ s₁ c₁ d₁ (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) (le_max_right _ _) (hctrl₁ κ B W hW))
  have h0 := (corruptShareCt_real_vs_uniform_hop d q n prec secret error m₀ C hC W κ).trans
    (add_le_add hB₀ le_rfl)
  have h1 := (corruptShareCt_real_vs_uniform_hop d q n prec secret error m₁ C hC W κ).trans
    (add_le_add hB₁ le_rfl)
  exact ((Game.advantage_triangle _ _ _).trans
    (add_le_add h0 ((Game.advantage_comm _ _).trans_le h1))).trans_eq
    (by dsimp only; rw [two_mul, two_mul, add_add_add_comm])

/-- Asymptotic recovery: negligible finite-control rank-1 `ModuleLWE` bounds imply
`ComputationallyIndistinguishable` for `(corruptShares, ct)` under static proper additive
corruption `C κ ≠ Finset.univ` (instantiating `corruptShareCt_controlWithin_of_moduleLWE` at
`prec := id`). -/
theorem corruptShareCt_indistinguishable_of_controlWithin (d q n : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ)}
    {C : (κ : ℕ) → Finset (Fin (n κ))} (hC : ∀ κ, C κ ≠ Finset.univ)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hcount : ComputableInPolyTime (fun κ => (C κ).card * d κ) encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => coeffResidues (m₀ κ)) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => coeffResidues (m₁ κ)) encUnary (encList encNat))
    (hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
      WithinDistinguisherControl ε)
    (hnegLWE : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => ε κ B) :
    ComputationallyIndistinguishable
      (corruptShareCtEnsemble d q n secret error m₀ C)
      (corruptShareCtEnsemble d q n secret error m₁ C) := by
  obtain ⟨kGlue, sGlue, c, dGlue, _, _, hconc⟩ := corruptShareCt_controlWithin_of_moduleLWE
    d q n id m₀ m₁ C hC hcount hq ComputableInPolyTime.id' hm₀ hm₁
  refine indistinguishable_of_controlWithin (hconc secret error ε hLWE) fun B hB => ?_
  have h1 := hnegLWE (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B)
    (ControlTime.polynomiallyBounded_samplePrepareSteps hB)
  have h2 : Negligible fun κ => (1 / 2 : ℝ≥0) ^ κ := negligible_geometric (by norm_num)
  exact (h1.const_mul 2).add (h2.const_mul 2)


/-! ### Section 3: Concrete PPT Break Witnesses (`advantage = 1`) -/

private theorem encodeCiphertext_one_mask_body {q : ℕ} (ct : Ciphertext 1 q) :
    ((((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
          (encodeCiphertext ct)).1 |>
        (Decoder.list (Decoder.list Decoder.nat)).decode |>.getD 0 []).getD 0 0 =
      (ct.mask.coeffs 0).val) ∧
      ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
        (encodeCiphertext ct)).2.getD 0 0 = (ct.body.coeffs 0).val := by
  simp only [encodeCiphertext, ModuleLWE.encodeSample, ModuleSIS.encodeMatrix, SIS.encodeMatrix,
    Decoder.decode_enc, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.zero_lt_one, mul_one,
    ↓reduceDIte, Option.getD_some]
  refine ⟨?_, ?_⟩
  · change (expandModuleMatrix ((pairToCtEquiv 1 q).symm ct).1
      (finProdFinEquiv (0, 0)) (finProdFinEquiv (0, 0))).val = (ct.mask.coeffs 0).val
    rw [expandModuleMatrix_apply]
    simp [pairToCtEquiv, matPolyEquiv, rotMatrix]
  · change (flattenPolyVec ((pairToCtEquiv 1 q).symm ct).2
      (finProdFinEquiv (0, 0))).val = (ct.body.coeffs 0).val
    simp [flattenPolyVec, pairToCtEquiv]

private theorem natCast_sum_encCoalitionResidues_one {n q : ℕ} [NeZero q]
    (S : Finset (Fin n)) (sh : (i : S) → Negacyclic (ZMod q) 1) :
    (((encCoalitionResidues S sh).sum : ℕ) : ZMod q) = ∑ i : S, (sh i).coeffs 0 := by
  rw [encCoalitionResidues, List.sum_ofFn, Nat.cast_sum]
  simp_rw [ZMod.natCast_zmod_val, coalitionSharesEquiv, Equiv.coe_fn_mk]
  rw [Fintype.sum_equiv (coalitionResidueEquiv S) _ (fun p : S × Fin 1 => (sh p.1).coeffs p.2)
    fun _ => rfl, Fintype.sum_prod_type]
  simp

/-- Concrete word-level PPT distinguisher for the zero-smudging break on
`encodeMultiAdditiveTranscript` (arbitrary `d`, `Q = 1, ct.mask = 0`): decodes the adversary view
`(corrupt, honestRows)` and returns `true` iff every residue in the first honest
partial-decryption row is `0`. -/
def zeroSmudgingWordDistinguisher : Distinguisher :=
  fun _ word =>
    let outer := (Decoder.pair
      (Decoder.pair Decoder.nat
        (Decoder.pair (Decoder.list Decoder.bits) (Decoder.list (Decoder.list Decoder.nat))))
      Decoder.bits).decode word
    let pair := (Decoder.pair (Decoder.list Decoder.nat)
      (Decoder.list (Decoder.list Decoder.nat))).decode outer.2
    pure ((pair.2.getD 0 []).all fun x => decide (x = 0))

/-- `zeroSmudgingWordDistinguisher` is uniform strict PPT. -/
theorem isPPT_zeroSmudgingWordDistinguisher : IsPPT encBool zeroSmudgingWordDistinguisher := by
  have houter := (Decoder.pair
    (Decoder.pair Decoder.nat
      (Decoder.pair (Decoder.list Decoder.bits) (Decoder.list (Decoder.list Decoder.nat))))
    Decoder.bits).computableInPolyTime.comp (ComputableInPolyTime.snd encUnary encBits)
  have hrow := ComputableInPolyTime.listGetDWithInput
    ((Decoder.pair (Decoder.list Decoder.nat)
      (Decoder.list (Decoder.list Decoder.nat))).computableInPolyTime.comp houter.snd').snd'
    (ComputableInPolyTime.const 0) []
  have htest := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.snd encUnit encNat) (ComputableInPolyTime.const 0)
  exact (ComputableInPolyTime.allWith htest (ComputableInPolyTime.const ()) hrow).isPPTOn

/-- Exact `Game.advantage = 1` of `zeroSmudgingWordDistinguisher` at `Q = 1, B_sm = 0`,
`ct = ⟨0, target_pub + castPoly (scale • e)⟩` whenever `castPoly (scale • e) ≠ 0`, for any
party count `n κ`, any proper corrupt coalition `C κ ≠ Finset.univ`, and any secret `s κ`. -/
theorem advantage_zeroSmudgingWordDistinguisher_eq_one (d q n : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (target_pub : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (e : (κ : ℕ) → Negacyclic ℤ (d κ))
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ) (κ : ℕ)
    (hne : castPoly (q := q κ) (scale κ • e κ) ≠ 0) :
    let cts : (j : ℕ) → Fin 1 → Ciphertext (d j) (q j) :=
      fun j _ => ⟨0, target_pub j + castPoly (scale j • e j)⟩
    Game.advantage
        (distinguishingGame
          (multiAdditiveRealEnsemble d q n (fun _ => 1) (fun _ => 0) scale s cts
            (fun j _ => target_pub j) C κ)
          (zeroSmudgingWordDistinguisher κ))
        (distinguishingGame
          (multiAdditiveSimEnsemble d q n (fun _ => 1) (fun _ => 0) scale cts
            (fun j _ => target_pub j) C hC κ)
          (zeroSmudgingWordDistinguisher κ)) = 1 := by
  intro cts
  let rowPred : (↥(Finset.univ \ C κ) → Negacyclic (ZMod (q κ)) (d κ)) → Bool := fun row =>
    decide (∀ i : ↥(Finset.univ \ C κ), ∀ k : Fin (d κ), (row i).coeffs k = 0)
  let pred : MultiAdditiveView (d κ) (q κ) 1 (C κ) → Bool := fun v => rowPred (v.2 0)
  have hdist (D : PMF (MultiAdditiveView (d κ) (q κ) 1 (C κ))) :
      distinguishingGame
          (D.map (encodeMultiAdditiveTranscript (C κ) (cts κ) (fun _ => target_pub κ)))
          (zeroSmudgingWordDistinguisher κ) =
        D.map pred := by
    unfold distinguishingGame Game.withSetup
    rw [PMF.bind_map]
    refine congrArg (D.bind ·) (funext fun v => ?_)
    simp only [zeroSmudgingWordDistinguisher, ProbComp.eval_pure, encodeMultiAdditiveTranscript,
      encodeMultiAdditiveView, Decoder.decode_enc, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      Nat.zero_lt_one, ↓reduceDIte, Option.getD_some, Function.comp_apply]
    refine congrArg PMF.pure (Bool.eq_iff_iff.mpr ?_)
    rw [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro hall i k
      have h0 := decide_eq_true_eq.mp (hall _ (List.mem_ofFn.mpr
        ⟨(coalitionResidueEquiv (Finset.univ \ C κ)).symm (i, k), rfl⟩))
      simp only [coalitionSharesEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply] at h0
      exact (ZMod.val_eq_zero _).mp h0
    · intro hall x hx
      obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hx
      simp [coalitionSharesEquiv, hall]
  have hproj (a : (i : C κ) → Negacyclic (ZMod (q κ)) (d κ))
      (μ : Fin 1 → PMF (↥(Finset.univ \ C κ) → Negacyclic (ZMod (q κ)) (d κ))) :
      ((PMF.piFin μ).map (a, ·)).map pred = (μ 0).map rowPred := by
    rw [PMF.map_comp, show pred ∘ (a, ·) = rowPred ∘ (fun f => f 0) from rfl,
      ← PMF.map_comp, PMF.piFin_map_eval]
  have hreal : (multiAdditiveReal (scale κ) 0 (s κ) (cts κ) (C κ)).map pred = PMF.pure true := by
    unfold multiAdditiveReal
    rw [PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    rw [hproj, PMF.map_comp, ← PMF.bind_pure_comp]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun e_sm hsm =>
      congrArg PMF.pure (decide_eq_true_eq.mpr fun i k => ?_)
    have h0 : e_sm i = 0 := Negacyclic.ext (funext fun j => abs_nonpos_iff.mp
      ((mem_support_polyUniformPMF (d κ) 0 _).mp (mem_support_piFintype_coord hsm i) j))
    simp [cts, partialScaled, h0]
  have hsim : (multiAdditiveSim (scale κ) 0 (cts κ) (fun _ => target_pub κ) (C κ) (hC κ)).map
      pred = PMF.pure false := by
    unfold multiAdditiveSim
    simp only [PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    rw [hproj, PMF.map_comp, ← PMF.bind_pure_comp]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun e_sm hsm =>
      congrArg PMF.pure (decide_eq_false fun hall => hne (Negacyclic.ext (funext fun k => ?_)))
    have h0 : e_sm ⟨canonicalHonest (C κ) (hC κ), canonicalHonest_mem_sdiff (C κ) (hC κ)⟩ = 0 :=
      Negacyclic.ext (funext fun j => abs_nonpos_iff.mp
        ((mem_support_polyUniformPMF (d κ) 0 _).mp (mem_support_piFintype_coord hsm _) j))
    simpa [cts, h0] using
      hall ⟨canonicalHonest (C κ) (hC κ), canonicalHonest_mem_sdiff (C κ) (hC κ)⟩ k
  dsimp only [multiAdditiveRealEnsemble, multiAdditiveSimEnsemble]
  rw [hdist, hdist, hreal, hsim]
  simp [Game.advantage, Game.succProbability]

/-- Zero smudging (`B_sm = 0`) at `Q = 1, ct.mask = 0` with `castPoly (scale κ • e κ) ≠ 0`
holding infinitely often refutes asymptotic `ComputationallyIndistinguishable` for
`multiAdditiveRealEnsemble` vs `multiAdditiveSimEnsemble`. -/
theorem not_multiAdditive_indistinguishable_zeroSmudging (d q n : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (target_pub : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (e : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hne : ∃ᶠ κ in Filter.atTop, castPoly (q := q κ) (scale κ • e κ) ≠ 0)
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ) :
    let cts : (j : ℕ) → Fin 1 → Ciphertext (d j) (q j) :=
      fun j _ => ⟨0, target_pub j + castPoly (scale j • e j)⟩
    ¬ ComputationallyIndistinguishable
      (multiAdditiveRealEnsemble d q n (fun _ => 1) (fun _ => 0) scale s cts
        (fun j _ => target_pub j) C)
      (multiAdditiveSimEnsemble d q n (fun _ => 1) (fun _ => 0) scale cts
        (fun j _ => target_pub j) C hC) := by
  intro cts hind
  have hneg := hind zeroSmudgingWordDistinguisher isPPT_zeroSmudgingWordDistinguisher
  refine not_negligible_of_frequently_ge one_ne_zero (hne.mono fun κ hκ => ?_) hneg
  rw [advantage_zeroSmudgingWordDistinguisher_eq_one d q n scale s target_pub e C hC κ hκ]

/-- Zero smudging (`B_sm = 0`) at `Q = 1, ct.mask = 0` refutes every concrete bound `ε` satisfying
`∀ B, PolynomiallyBounded B.profile → ∃ κ, ε κ B < 1` on `multiAdditiveRealEnsemble` vs
`multiAdditiveSimEnsemble`. -/
theorem not_multiAdditive_controlWithin_zeroSmudging (d q n : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (target_pub : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (e : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hne : ∀ κ, castPoly (q := q κ) (scale κ • e κ) ≠ 0)
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hε : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile → ∃ κ, ε κ B < 1) :
    let cts : (j : ℕ) → Fin 1 → Ciphertext (d j) (q j) :=
      fun j _ => ⟨0, target_pub j + castPoly (scale j • e j)⟩
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (multiAdditiveRealEnsemble d q n (fun _ => 1) (fun _ => 0) scale s cts
          (fun j _ => target_pub j) C κ) (W κ))
      (fun W κ => distinguishingGame
        (multiAdditiveSimEnsemble d q n (fun _ => 1) (fun _ => 0) scale cts
          (fun j _ => target_pub j) C hC κ) (W κ))
      WithinDistinguisherControl ε := by
  intro cts
  obtain ⟨B, hB, hctrl⟩ :=
    ControlTime.exists_withinControlProfile_of_isPPTOn isPPT_zeroSmudgingWordDistinguisher
  obtain ⟨κ, hlt⟩ := hε B hB
  refine Game.IndistinguishableWithin.not_of_lt κ B zeroSmudgingWordDistinguisher (hctrl κ) ?_
  rw [advantage_zeroSmudgingWordDistinguisher_eq_one d q n scale s target_pub e C hC κ (hne κ)]
  exact hlt

/-- Concrete word-level PPT distinguisher for the zero-smudging break on full
`encodeMultiAdditiveTranscript` words at `d = 1`, `0 < Q`, and arbitrary `ct.mask` (including
`ct.mask ≠ 0`): decodes public `(q, cts, targets)` and the adversary view `(corrupt, honestRows)`
and returns `true` iff `(a₀ * ∑ s_C + ∑ p_H + target₀) % q ≠ b₀` on the first ciphertext. -/
def zeroSmudgingMaskWordDistinguisher : Distinguisher :=
  fun _ word =>
    let (pub, viewWord) := (Decoder.pair
      (Decoder.pair Decoder.nat
        (Decoder.pair (Decoder.list Decoder.bits) (Decoder.list (Decoder.list Decoder.nat))))
      Decoder.bits).decode word
    let (qVal, ctTargets) := pub
    let (ctWords, targetLists) := ctTargets
    let (aBits, bList) := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
      (ctWords.getD 0 [])
    let aVal := (((Decoder.list (Decoder.list Decoder.nat)).decode aBits).getD 0 []).getD 0 0
    let bVal := bList.getD 0 0
    let tVal := (targetLists.getD 0 []).getD 0 0
    let (corruptList, honestRows) := (Decoder.pair (Decoder.list Decoder.nat)
      (Decoder.list (Decoder.list Decoder.nat))).decode viewWord
    pure (decide ((aVal * corruptList.sum + (honestRows.getD 0 []).sum + tVal) % qVal ≠ bVal))

/-- `zeroSmudgingMaskWordDistinguisher` is uniform strict PPT (reading `q`, `ct`, and `target`
directly from the transcript word without requiring them to be computable from `1^κ`). -/
theorem isPPT_zeroSmudgingMaskWordDistinguisher :
    IsPPT encBool zeroSmudgingMaskWordDistinguisher := by
  have houter := (Decoder.pair
    (Decoder.pair Decoder.nat
      (Decoder.pair (Decoder.list Decoder.bits) (Decoder.list (Decoder.list Decoder.nat))))
    Decoder.bits).computableInPolyTime.comp (ComputableInPolyTime.snd encUnary encBits)
  have hctPair := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).computableInPolyTime.comp
    (ComputableInPolyTime.listGetDWithInput houter.fst'.snd'.fst' (ComputableInPolyTime.const 0) [])
  have haRows := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp hctPair.fst'
  have haVal := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput haRows (ComputableInPolyTime.const 0) [])
    (ComputableInPolyTime.const 0) 0
  have hbVal := ComputableInPolyTime.listGetDWithInput hctPair.snd' (ComputableInPolyTime.const 0) 0
  have htVal := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput houter.fst'.snd'.snd' (ComputableInPolyTime.const 0) [])
    (ComputableInPolyTime.const 0) 0
  have hview := (Decoder.pair (Decoder.list Decoder.nat)
    (Decoder.list (Decoder.list Decoder.nat))).computableInPolyTime.comp houter.snd'
  have hcorruptSum := ComputableInPolyTime.binary_sum.comp hview.fst'
  have hhonestSum := ComputableInPolyTime.binary_sum.comp
    (ComputableInPolyTime.listGetDWithInput hview.snd' (ComputableInPolyTime.const 0) [])
  have hlhs := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul.comp (haVal.prod hcorruptSum)) hhonestSum)
      htVal)
    houter.fst'.fst'
  exact (ComputableInPolyTime.decide_ne hlhs hbVal).isPPTOn

/-- Exact `Game.advantage = 1` of `zeroSmudgingMaskWordDistinguisher` at `d = 1, B_sm = 0, 0 < Q κ`
for arbitrary ciphertext mask (including `ct.mask ≠ 0`), arbitrary `q κ`, arbitrary `n κ`, and any
proper corrupt coalition `C κ ≠ Finset.univ` whenever
`(cts κ ⟨0, hQ⟩).phase (s κ) ≠ targets κ ⟨0, hQ⟩`. -/
theorem advantage_zeroSmudgingMaskWordDistinguisher_eq_one (q n Q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) 1)
    (cts : (κ : ℕ) → Fin (Q κ) → Ciphertext 1 (q κ))
    (targets : (κ : ℕ) → Fin (Q κ) → Negacyclic (ZMod (q κ)) 1)
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ) (κ : ℕ)
    (hQ : 0 < Q κ) (hne : (cts κ ⟨0, hQ⟩).phase (s κ) ≠ targets κ ⟨0, hQ⟩) :
    Game.advantage
        (distinguishingGame
          (multiAdditiveRealEnsemble (fun _ => 1) q n Q (fun _ => 0) scale s cts targets C κ)
          (zeroSmudgingMaskWordDistinguisher κ))
        (distinguishingGame
          (multiAdditiveSimEnsemble (fun _ => 1) q n Q (fun _ => 0) scale cts targets C hC κ)
          (zeroSmudgingMaskWordDistinguisher κ)) = 1 := by
  let k₀ : Fin (Q κ) := ⟨0, hQ⟩
  let test : MultiAdditiveView 1 (q κ) (Q κ) (C κ) → Bool := fun v =>
    decide ((cts κ k₀).body - (∑ i : C κ, (cts κ k₀).mask * v.1 i) -
      (∑ i : ↥(Finset.univ \ C κ), v.2 k₀ i) ≠ targets κ k₀)
  have hdist (D : PMF (MultiAdditiveView 1 (q κ) (Q κ) (C κ))) :
      distinguishingGame (D.map (encodeMultiAdditiveTranscript (C κ) (cts κ) (targets κ)))
          (zeroSmudgingMaskWordDistinguisher κ) =
        D.map test := by
    unfold distinguishingGame Game.withSetup
    rw [PMF.bind_map]
    refine congrArg (D.bind ·) (funext fun v => ?_)
    have hct := encodeCiphertext_one_mask_body (cts κ k₀)
    have ht0 : (coeffResidues (targets κ k₀)).getD 0 0 = ((targets κ k₀).coeffs 0).val := by
      simp only [coeffResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, mul_one,
        Nat.zero_lt_one, ↓reduceDIte, Option.getD_some, flattenPolyVec, Function.comp_apply,
        Function.uncurry]
      exact congrArg ZMod.val (congrArg (targets κ k₀).coeffs (Fin.eq_zero _))
    have hget {α : Type} (f : Fin (Q κ) → α) (d₀ : α) : (List.ofFn f).getD 0 d₀ = f k₀ := by
      simp [List.getD_eq_getElem?_getD, hQ, k₀]
    simp only [zeroSmudgingMaskWordDistinguisher, ProbComp.eval_pure,
      encodeMultiAdditiveTranscript, encodeMultiAdditiveView, Decoder.decode_enc,
      Function.comp_apply]
    rw [hget (fun k => encodeCiphertext (cts κ k)), hget (fun k => coeffResidues (targets κ k)),
      hget (fun k => encCoalitionResidues (Finset.univ \ C κ) (v.2 k)), hct.1, hct.2, ht0]
    refine congrArg PMF.pure (Bool.eq_iff_iff.mpr ?_)
    simp only [test, decide_eq_true_eq, ne_eq, not_iff_not]
    rw [← ZMod.val_natCast (n := q κ), (ZMod.val_injective (q κ)).eq_iff]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      natCast_sum_encCoalitionResidues_one]
    have hmul (a b : Negacyclic (ZMod (q κ)) 1) : (a * b).coeffs 0 = a.coeffs 0 * b.coeffs 0 := by
      rw [Negacyclic.coeffs_mul, negacyclicMul]
      simp [rotMatrix, Matrix.mulVec, dotProduct]
    constructor <;> intro h
    · ext r; rw [Fin.eq_zero r]
      simp only [Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_sum, Finset.sum_apply,
        hmul, ← Finset.mul_sum]
      exact sub_eq_of_eq_add' (sub_eq_of_eq_add' (by simpa [add_assoc] using h.symm))
    · have h0 := congrArg (fun p : Negacyclic (ZMod (q κ)) 1 => p.coeffs 0) h
      simp only [Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_sum, Finset.sum_apply,
        hmul, ← Finset.mul_sum] at h0
      rw [← h0]; abel
  dsimp only [multiAdditiveRealEnsemble, multiAdditiveSimEnsemble]
  rw [hdist, hdist]
  exact multiAdditive_zeroSmudging_advantage_eq_one (scale κ) (s κ) (cts κ) (targets κ) k₀ hne
    (C κ) (hC κ)

/-- Zero smudging (`B_sm = 0`) at `d = 1` with `0 < Q κ` and `(cts κ ⟨0, hQ κ⟩).phase (s κ) ≠
targets κ ⟨0, hQ κ⟩` holding infinitely often (for arbitrary `ct.mask`, including `ct.mask ≠ 0`)
refutes asymptotic `ComputationallyIndistinguishable` on the full-transcript ensembles. -/
theorem not_multiAdditive_indistinguishable_zeroSmudging_of_phase_ne (q n Q : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) 1)
    (cts : (κ : ℕ) → Fin (Q κ) → Ciphertext 1 (q κ))
    (targets : (κ : ℕ) → Fin (Q κ) → Negacyclic (ZMod (q κ)) 1)
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ)
    (hQ : ∀ κ, 0 < Q κ)
    (hne : ∃ᶠ κ in Filter.atTop, (cts κ ⟨0, hQ κ⟩).phase (s κ) ≠ targets κ ⟨0, hQ κ⟩) :
    ¬ ComputationallyIndistinguishable
      (multiAdditiveRealEnsemble (fun _ => 1) q n Q (fun _ => 0) scale s cts targets C)
      (multiAdditiveSimEnsemble (fun _ => 1) q n Q (fun _ => 0) scale cts targets C hC) := by
  intro hind
  have hneg := hind zeroSmudgingMaskWordDistinguisher isPPT_zeroSmudgingMaskWordDistinguisher
  refine not_negligible_of_frequently_ge one_ne_zero (hne.mono fun κ hκ => ?_) hneg
  rw [advantage_zeroSmudgingMaskWordDistinguisher_eq_one q n Q scale s cts targets C hC κ (hQ κ)
    hκ]

/-- Zero smudging (`B_sm = 0`) at `d = 1` with `0 < Q κ` and `(cts κ ⟨0, hQ κ⟩).phase (s κ) ≠
targets κ ⟨0, hQ κ⟩` (for arbitrary `ct.mask`, including `ct.mask ≠ 0`) refutes every concrete
bound `ε` satisfying `∀ B, PolynomiallyBounded B.profile → ∃ κ, ε κ B < 1` on the full-transcript
ensembles. -/
theorem not_multiAdditive_controlWithin_zeroSmudging_of_phase_ne (q n Q : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) 1)
    (cts : (κ : ℕ) → Fin (Q κ) → Ciphertext 1 (q κ))
    (targets : (κ : ℕ) → Fin (Q κ) → Negacyclic (ZMod (q κ)) 1)
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ)
    (hQ : ∀ κ, 0 < Q κ) (hne : ∀ κ, (cts κ ⟨0, hQ κ⟩).phase (s κ) ≠ targets κ ⟨0, hQ κ⟩)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hε : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile → ∃ κ, ε κ B < 1) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (multiAdditiveRealEnsemble (fun _ => 1) q n Q (fun _ => 0) scale s cts targets C κ) (W κ))
      (fun W κ => distinguishingGame
        (multiAdditiveSimEnsemble (fun _ => 1) q n Q (fun _ => 0) scale cts targets C hC κ) (W κ))
      WithinDistinguisherControl ε := by
  obtain ⟨B, hB, hctrl⟩ :=
    ControlTime.exists_withinControlProfile_of_isPPTOn isPPT_zeroSmudgingMaskWordDistinguisher
  obtain ⟨κ, hlt⟩ := hε B hB
  refine Game.IndistinguishableWithin.not_of_lt κ B zeroSmudgingMaskWordDistinguisher (hctrl κ) ?_
  rw [advantage_zeroSmudgingMaskWordDistinguisher_eq_one q n Q scale s cts targets C hC κ (hQ κ)
    (hne κ)]
  exact hlt

/-! #### Full-Corruption and Authorized-Coalition Breaks (`advantage = 1`) -/

private theorem bfv_decrypt_shift_eq {d t q B_e : ℕ} [NeZero t]
    (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)) (hmargin : 2 * (t * B_e + (q % t) * (t - 1)) < q) :
    BFV.decrypt t s
      ⟨a, a * s + castPoly e + castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)⟩ = m := by
  have hph : (⟨a, a * s + castPoly e +
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)⟩ : Ciphertext d q).phase s =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e) := by
    rw [Ciphertext.phase, map_add, add_assoc, add_sub_cancel_left, add_comm]
  exact BFV.decrypt_correct_of_nat_bound s _ m e hph he hmargin

/-- Typed full-corruption break (`C = Finset.univ`) for threshold BFV: holding all `n` additive
shares reconstructs `s = ∑ i, s_i` and distinguishes `m₀ ≠ m₁` with exact `Game.advantage = 1`. -/
theorem bfv_fullCorrupt_advantage_eq_one {d t q n B_e : ℕ} [NeZero t] [NeZero q] [NeZero n]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errLaw : PMF (Negacyclic ℤ d))
    (herr : ∀ e ∈ errLaw.support, ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (hmargin : 2 * (t * B_e + (q % t) * (t - 1)) < q)
    {m₀ m₁ : Negacyclic (ZMod t) d} (hne : m₀ ≠ m₁) :
    let test : (((i : (Finset.univ : Finset (Fin n))) → Negacyclic (ZMod q) d) ×
        Ciphertext d q) → Bool := fun p =>
      decide (BFV.decrypt t (∑ i : (Finset.univ : Finset (Fin n)), p.1 i) p.2 = m₁)
    Game.advantage
        ((corruptShareCtLaw secretLaw (errLaw.map (castPoly (q := q)))
          (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m₀)) Finset.univ).map test)
        ((corruptShareCtLaw secretLaw (errLaw.map (castPoly (q := q)))
          (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m₁)) Finset.univ).map test) = 1 := by
  intro test
  have heval (m : Negacyclic (ZMod t) d) :
      (corruptShareCtLaw secretLaw (errLaw.map (castPoly (q := q)))
          (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)) Finset.univ).map test =
        PMF.pure (decide (m = m₁)) := by
    unfold corruptShareCtLaw
    simp only [pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun shares hsh =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun e he => ?_
    have hsum : ∑ i : (Finset.univ : Finset (Fin n)), shares i.val = s := by
      rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin n)) shares]
      exact ProbComp.sum_sampleAdditiveShares s hsh
    dsimp only [test]
    simp only [Finset.sum_coe_sort] at hsum ⊢
    rw [hsum, bfv_decrypt_shift_eq s a m e (herr e he) hmargin]
  rw [heval m₀, heval m₁]
  simp [Game.advantage, Game.succProbability, hne]

/-- Typed full-corruption break (`C = Finset.univ`) for threshold BGV: holding all `n` additive
shares reconstructs `s = ∑ i, s_i` and distinguishes `m₀ ≠ m₁` with exact `Game.advantage = 1`. -/
theorem bgv_fullCorrupt_advantage_eq_one {d t q n B_e : ℕ} [NeZero t] [NeZero q] [NeZero n]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errLaw : PMF (Negacyclic ℤ d))
    (herr : ∀ e ∈ errLaw.support, ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (hmargin : 2 * (t / 2 + t * B_e) < q)
    {m₀ m₁ : Negacyclic (ZMod t) d} (hne : m₀ ≠ m₁) :
    let test : (((i : (Finset.univ : Finset (Fin n))) → Negacyclic (ZMod q) d) ×
        Ciphertext d q) → Bool := fun p =>
      decide (BGV.decrypt t (∑ i : (Finset.univ : Finset (Fin n)), p.1 i) p.2 = m₁)
    Game.advantage
        ((corruptShareCtLaw secretLaw (errLaw.map fun e => castPoly (q := q) ((t : ℤ) • e))
          (castPoly (centerLiftPoly m₀)) Finset.univ).map test)
        ((corruptShareCtLaw secretLaw (errLaw.map fun e => castPoly (q := q) ((t : ℤ) • e))
          (castPoly (centerLiftPoly m₁)) Finset.univ).map test) = 1 := by
  intro test
  have heval (m : Negacyclic (ZMod t) d) :
      (corruptShareCtLaw secretLaw (errLaw.map fun e => castPoly (q := q) ((t : ℤ) • e))
          (castPoly (centerLiftPoly m)) Finset.univ).map test =
        PMF.pure (decide (m = m₁)) := by
    unfold corruptShareCtLaw
    simp only [pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun shares hsh =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun e he => ?_
    have hsum : ∑ i : Fin n, shares i = s := ProbComp.sum_sampleAdditiveShares s hsh
    have hct : (⟨a, a * s + castPoly ((t : ℤ) • e) + castPoly (centerLiftPoly m)⟩ :
        Ciphertext d q) = BGV.encrypt t s a e m := by
      simp only [BGV.encrypt, BGV.encryptMod, BGV.castPoly_smul_nat]
    dsimp only [test]
    simp only [Finset.sum_coe_sort]
    rw [hsum, hct, BGV.decrypt_encrypt s a e m (herr e he) hmargin]
  rw [heval m₀, heval m₁]
  simp [Game.advantage, Game.succProbability, hne]

/-- Typed authorized-coalition break (`A.authorized C`) for general monotone access structures:
any authorized corrupt coalition reconstructs `s` via `replicatedEffectiveShare` and breaks BFV
ciphertext confidentiality with exact `Game.advantage = 1`. -/
theorem bfv_authorizedCorrupt_advantage_eq_one {Party : Type*} [Fintype Party] [DecidableEq Party]
    {d t q B_e : ℕ} [NeZero t] [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (C : Finset Party) (hC : A.authorized C)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errLaw : PMF (Negacyclic ℤ d))
    (herr : ∀ e ∈ errLaw.support, ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (hmargin : 2 * (t * B_e + (q % t) * (t - 1)) < q)
    {m₀ m₁ : Negacyclic (ZMod t) d} (hne : m₀ ≠ m₁) :
    let test : (((i : C) → ReplicatedShare A (Negacyclic (ZMod q) d) i.val) ×
        Ciphertext d q) → Bool := fun p =>
      decide (BFV.decrypt t (∑ i : C, replicatedEffectiveShare A C hC i.val (p.1 i)) p.2 = m₁)
    Game.advantage
        ((replicatedCorruptShareCtLaw A hempty secretLaw (errLaw.map (castPoly (q := q)))
          (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m₀)) C).map test)
        ((replicatedCorruptShareCtLaw A hempty secretLaw (errLaw.map (castPoly (q := q)))
          (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m₁)) C).map test) = 1 := by
  intro test
  have heval (m : Negacyclic (ZMod t) d) :
      (replicatedCorruptShareCtLaw A hempty secretLaw (errLaw.map (castPoly (q := q)))
          (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)) C).map test =
        PMF.pure (decide (m = m₁)) := by
    unfold replicatedCorruptShareCtLaw
    simp only [pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun e he => ?_
    have hsum : ∑ i : C, replicatedEffectiveShare A C hC i.val
        ((replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.val) = s := by
      rw [Finset.sum_coe_sort C (fun i => replicatedEffectiveShare A C hC i
        ((replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i))]
      exact sum_replicatedEffectiveShare A hempty C hC r s
    dsimp only [test]
    rw [hsum, bfv_decrypt_shift_eq s a m e (herr e he) hmargin]
  rw [heval m₀, heval m₁]
  simp [Game.advantage, Game.succProbability, hne]

/-- Concrete word-level PPT distinguisher for full corruption (`n = 1, d = 1, C = Finset.univ`) at
zero error: decodes the corrupt secret share `s`, mask `a`, and body `b`, and returns
`decide (b ≠ (a * s) % q κ)`. -/
def fullCorruptWordDistinguisher (q : ℕ → ℕ) : Distinguisher :=
  fun κ word =>
    let outer := (Decoder.pair (Decoder.list Decoder.nat) Decoder.bits).decode word
    let ctPair := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode outer.2
    let aRows := (Decoder.list (Decoder.list Decoder.nat)).decode ctPair.1
    let sVal := outer.1.getD 0 0
    let aVal := (aRows.getD 0 []).getD 0 0
    let bVal := ctPair.2.getD 0 0
    pure (decide (bVal ≠ (aVal * sVal) % q κ))

/-- `fullCorruptWordDistinguisher q` is uniform strict PPT whenever `q` is polynomial-time
computable in binary. -/
theorem isPPT_fullCorruptWordDistinguisher {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encNat) :
    IsPPT encBool (fullCorruptWordDistinguisher q) := by
  have houter := (Decoder.pair (Decoder.list Decoder.nat) Decoder.bits).computableInPolyTime.comp
    (ComputableInPolyTime.snd encUnary encBits)
  have hct := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).computableInPolyTime.comp
    houter.snd'
  have haRows := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp hct.fst'
  have hsVal := ComputableInPolyTime.listGetDWithInput houter.fst' (ComputableInPolyTime.const 0) 0
  have haVal := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput haRows (ComputableInPolyTime.const 0) [])
    (ComputableInPolyTime.const 0) 0
  have hbVal := ComputableInPolyTime.listGetDWithInput hct.snd' (ComputableInPolyTime.const 0) 0
  have hrhs := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul.comp (haVal.prod hsVal))
    (hq.comp (ComputableInPolyTime.fst encUnary encBits))
  exact (ComputableInPolyTime.decide_ne hbVal hrhs).isPPTOn

/-- Exact `Game.advantage = 1` of `fullCorruptWordDistinguisher q` under full corruption
(`n = 1, d = 1, C = Finset.univ`) at zero error between `m₀ = 0` and any `m₁ ≠ 0`, for arbitrary
secret distributions `secret`. -/
theorem advantage_fullCorruptWordDistinguisher_eq_one (q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin 1 → ZMod (q κ)))
    (m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) 1) (κ : ℕ) (hm₁ : m₁ κ ≠ 0) :
    let zeroErr : (j : ℕ) → PMF (Fin 1 → Fin 1 → ZMod (q j)) := fun _ => PMF.pure 0
    Game.advantage
        (distinguishingGame
          (corruptShareCtEnsemble (fun _ => 1) q (fun _ => 1) secret zeroErr (fun _ => 0)
            (fun _ => Finset.univ) κ)
          (fullCorruptWordDistinguisher q κ))
        (distinguishingGame
          (corruptShareCtEnsemble (fun _ => 1) q (fun _ => 1) secret zeroErr m₁
            (fun _ => Finset.univ) κ)
          (fullCorruptWordDistinguisher q κ)) = 1 := by
  intro zeroErr
  have heval (m : Negacyclic (ZMod (q κ)) 1) :
      distinguishingGame
          ((corruptShareCtLaw (polyLaw (secret κ)) (polyLaw (zeroErr κ)) m
              (Finset.univ : Finset (Fin 1))).map
            fun p => encodeCorruptShareAndCt (Finset.univ : Finset (Fin 1)) p.1 p.2)
          (fullCorruptWordDistinguisher q κ) =
        PMF.pure (decide (m ≠ 0)) := by
    unfold distinguishingGame Game.withSetup corruptShareCtLaw polyLaw
    simp only [zeroErr, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun shares hsh =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ => ?_
    have hs0 : shares 0 = Negacyclic.ofCoeffs (s 0) := by
      simpa only [Fin.sum_univ_one] using
        ProbComp.sum_sampleAdditiveShares (Negacyclic.ofCoeffs (s 0)) hsh
    have hmul0 : (a * Negacyclic.ofCoeffs (s 0)).coeffs 0 = a.coeffs 0 * s 0 0 := by
      rw [Negacyclic.coeffs_mul, negacyclicMul]; simp [rotMatrix, Matrix.mulVec, dotProduct]
    have hsVal : (encCoalitionResidues (Finset.univ : Finset (Fin 1))
        (fun i => shares i.val)).getD 0 0 = (s 0 0).val := by
      have hs' : (fun i : ↥(Finset.univ : Finset (Fin 1)) => shares i.val) =
          fun _ => Negacyclic.ofCoeffs (s 0) := funext fun i => by rw [Fin.eq_zero i.val, hs0]
      have h1 : 0 < (Finset.univ : Finset (Fin 1)).card * 1 := by simp
      rw [hs']
      simp only [encCoalitionResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, h1,
        ↓reduceDIte, Option.getD_some, coalitionSharesEquiv, Equiv.coe_fn_mk]
      exact congrArg ZMod.val (congrArg (s 0) (Fin.eq_zero _))
    have hct := encodeCiphertext_one_mask_body
      (⟨a, a * Negacyclic.ofCoeffs (s 0) +
        { coeffs := (0 : Fin 1 → Fin 1 → ZMod (q κ)) 0 } + m⟩ : Ciphertext 1 (q κ))
    have hbody0 : (a * Negacyclic.ofCoeffs (s 0) +
        { coeffs := (0 : Fin 1 → Fin 1 → ZMod (q κ)) 0 } + m).coeffs 0 =
        a.coeffs 0 * s 0 0 + m.coeffs 0 := by
      simp only [Negacyclic.coeffs_add, Pi.add_apply, hmul0, Pi.zero_apply, add_zero]
    simp only [fullCorruptWordDistinguisher, ProbComp.eval_pure, encodeCorruptShareAndCt,
      Decoder.decode_enc]
    rw [hsVal, hct.1, hct.2, hbody0, ← ZMod.val_mul]
    refine congrArg PMF.pure (Bool.eq_iff_iff.mpr ?_)
    simp only [decide_eq_true_eq]
    refine ⟨fun hneq hm0 => hneq (by simp [hm0]), fun hmneq heq => hmneq ?_⟩
    ext i; rw [Fin.eq_zero i]
    exact add_left_cancel ((ZMod.val_injective (q κ) heq).trans (add_zero _).symm)
  unfold corruptShareCtEnsemble
  rw [heval 0, heval (m₁ κ)]
  simp [Game.advantage, Game.succProbability, hm₁]

/-- Full corruption (`n = 1, d = 1, C = Finset.univ`) at zero error (`PMF.pure 0`) with
`m₁ κ ≠ 0` holding infinitely often refutes asymptotic `ComputationallyIndistinguishable` for
`(corruptShares, ct)`. -/
theorem not_corruptShareCt_indistinguishable_fullCorrupt (q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hq : ComputableInPolyTime q encUnary encNat)
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin 1 → ZMod (q κ)))
    (m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) 1) (hm₁ : ∃ᶠ κ in Filter.atTop, m₁ κ ≠ 0) :
    let zeroErr : (j : ℕ) → PMF (Fin 1 → Fin 1 → ZMod (q j)) := fun _ => PMF.pure 0
    ¬ ComputationallyIndistinguishable
      (corruptShareCtEnsemble (fun _ => 1) q (fun _ => 1) secret zeroErr (fun _ => 0)
        (fun _ => Finset.univ))
      (corruptShareCtEnsemble (fun _ => 1) q (fun _ => 1) secret zeroErr m₁
        (fun _ => Finset.univ)) := by
  intro zeroErr hind
  have hneg := hind (fullCorruptWordDistinguisher q) (isPPT_fullCorruptWordDistinguisher hq)
  refine not_negligible_of_frequently_ge one_ne_zero (hm₁.mono fun κ hκ => ?_) hneg
  rw [advantage_fullCorruptWordDistinguisher_eq_one q secret m₁ κ hκ]

/-- Full corruption (`n = 1, d = 1, C = Finset.univ`) at zero error (`PMF.pure 0`) refutes every
concrete bound `ε` satisfying `∀ B, PolynomiallyBounded B.profile → ∃ κ, ε κ B < 1` on
`(corruptShares, ct)`. -/
theorem not_corruptShareCt_controlWithin_fullCorrupt (q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hq : ComputableInPolyTime q encUnary encNat)
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin 1 → ZMod (q κ)))
    (m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) 1) (hm₁ : ∀ κ, m₁ κ ≠ 0)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hε : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile → ∃ κ, ε κ B < 1) :
    let zeroErr : (j : ℕ) → PMF (Fin 1 → Fin 1 → ZMod (q j)) := fun _ => PMF.pure 0
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (corruptShareCtEnsemble (fun _ => 1) q (fun _ => 1) secret zeroErr (fun _ => 0)
          (fun _ => Finset.univ) κ) (W κ))
      (fun W κ => distinguishingGame
        (corruptShareCtEnsemble (fun _ => 1) q (fun _ => 1) secret zeroErr m₁
          (fun _ => Finset.univ) κ) (W κ))
      WithinDistinguisherControl ε := by
  intro zeroErr
  obtain ⟨B, hB, hctrl⟩ :=
    ControlTime.exists_withinControlProfile_of_isPPTOn (isPPT_fullCorruptWordDistinguisher hq)
  obtain ⟨κ, hlt⟩ := hε B hB
  refine Game.IndistinguishableWithin.not_of_lt κ B (fullCorruptWordDistinguisher q) (hctrl κ) ?_
  rw [advantage_fullCorruptWordDistinguisher_eq_one q secret m₁ κ (hm₁ κ)]
  exact hlt

end Cslib.Crypto.RLWE.ThresholdFHE
