/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BFV
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Simulation
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Probabilistic Decoding-Error Games, Sub-Gaussian Tails, and Simulation for Multi-Key BFV

Extends `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BFV.lean` and
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Simulation.lean` with probabilistic
decoding-error games, sub-Gaussian tail bounds, exact `= 1` overflow-shift sharpness, and
multi-query smudging simulation for `n`-party CRS-based multi-key BFV over
`Negacyclic (ZMod q) d` (background: [AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [FanVercauteren2012], [Hoeffding1963],
[Vershynin2018]):

1. **Multi-key BFV relinearization-key sampling law and decoding-error games**
   (`mkBFVRelinKeysLaw`, `mkBFVDecryptErrorGame`, `mkBFVAddDecodeErrorGame`,
   `mkBFVMulDecodeErrorGame`): defines the `η = 1` per-party CRS relinearization-key law using
   `kskEncrypt` and defines probabilistic 1-round smudged decoding-error games for lifted fresh
   multi-key BFV encryption, homomorphic addition (`MKCiphertext.add`), and relinearized
   multiplication (`mkBFVMul`) with fresh uniform masks and independent `PMF.iid` smudging
   polynomials from `ThresholdFHE.polyUniformPMF d B_sm`.
2. **Union-bound and sub-Gaussian decoding-failure bounds**
   (`succProbability_mkBFVDecryptErrorGame_le`,
   `succProbability_mkBFVDecryptErrorGame_le_of_subgaussian`,
   `succProbability_mkBFVAddDecodeErrorGame_le`,
   `succProbability_mkBFVAddDecodeErrorGame_le_of_subgaussian`,
   `succProbability_mkBFVMulDecodeErrorGame_le`,
   `succProbability_mkBFVMulDecodeErrorGame_le_of_subgaussian`): bounds the failure probability of
   each game by the `ℓ_∞` tail probabilities of the sampled secret, auxiliary randomness, input
   error, and relinearization-key error laws, and specializes to independent sub-Gaussian
   coefficient laws via `RLWE.toOuterMeasure_polyOfCoeffLaw_le` and
   `RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le`.
3. **Exact `= 1` overflow-shift sharpness**
   (`succProbability_mkBFVDecryptErrorGame_shift_eq_one`,
   `succProbability_mkBFVAddDecodeErrorGame_shift_eq_one`,
   `succProbability_mkBFVMulDecodeErrorGame_shift_eq_one`): proves that shifting the input noise by
   `(BFV.delta q t : ℤ) • BFV.plainLift δm` for arbitrary bounded error laws produces exact
   decoding-failure probability `1` whenever `δm ≠ 0` (for fresh decryption and addition) or
   `δm * m₂ ≠ 0` (for multiplication), without requiring `t ∣ q`.
4. **Multi-query smudging simulation for homomorphic outputs**
   (`mkBFVAdd_multiCombine_closeTo_of_ne_univ`, `mkBFVMul_multiCombine_closeTo_of_ne_univ`,
   `mkBFVMul_multiPartial_closeTo_singleHonest`): combines `mkBFVAdd_phase_and_noise_le` and
   `mkBFVMul_phase_and_noise_le` with `mkMultiCombine_closeTo_of_ne_univ` and
   `mkMultiPartial_closeTo_singleHonest` from
   `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Simulation.lean` to bound the `Q`-query
   `CloseTo` statistical distance for arbitrary proper corrupt coalitions `C ≠ Finset.univ` and for
   `n - 1` corruptions.

## Scope

* All decoding-error games draw ciphertext masks and CRS vectors uniformly from
  `Negacyclic (ZMod q) d` (requiring `[NeZero q]`), independent per-party smudging polynomials from
  `PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n`, and arbitrary caller-supplied secret,
  randomness, ciphertext-error, and relinearization-key-error `PMF`s.
* Sub-Gaussian corollaries require only `[Finite Ω]` and `HasSubgaussianMGF (fun x => (val x : ℝ))
  (σ ^ 2)` on each coordinate law, with no positivity premise on `σ : ℝ≥0`; at `σ = 0`, Lean's
  real division yields `-((B + 1) : ℝ) ^ 2 / 0 = 0`, so the exponential factor reduces to the
  trivial bound `2 * exp 0 = 2`.
* The `Q`-query simulation theorems are static, non-adaptive statistical `CloseTo` bounds over
  fixed `Q`-tuples of input ciphertexts and fixed party secrets `s` (in `Negacyclic (ZMod q) d`
  for `mkBFVAdd_multiCombine_closeTo_of_ne_univ`, and integer secrets `Fin n → Negacyclic ℤ d`
  for both `mkBFVMul_*` theorems); computational RLWE/CRS key-hiding, adaptive `IND-CPA^D`
  queries, RNS/HPS scaling, and multi-key bootstrapping are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkBFVRelinKeysLaw`: sampling law for `n`-party `η = 1` multi-key BFV
  relinearization keys over shared CRS vectors `(a, a')`.
* `Cslib.Crypto.RLWE.MultiKey.mkBFVDecryptErrorGame`: probabilistic 1-round smudged decoding-error
  game for a lifted fresh multi-key BFV ciphertext.
* `Cslib.Crypto.RLWE.MultiKey.mkBFVAddDecodeErrorGame`: probabilistic 1-round smudged
  decoding-error game for `MKCiphertext.add`.
* `Cslib.Crypto.RLWE.MultiKey.mkBFVMulDecodeErrorGame`: probabilistic 1-round smudged
  decoding-error game for `mkBFVMul`.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBFVDecryptErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBFVDecryptErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBFVDecryptErrorGame_shift_eq_one`: tail bound,
  sub-Gaussian bound, and exact `= 1` overflow-shift sharpness for `mkBFVDecryptErrorGame`.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBFVAddDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBFVAddDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBFVAddDecodeErrorGame_shift_eq_one`: two-tail
  bound, sub-Gaussian bound, and exact `= 1` overflow-shift sharpness for
  `mkBFVAddDecodeErrorGame`.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBFVMulDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBFVMulDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBFVMulDecodeErrorGame_shift_eq_one`: seven-tail
  bound, sub-Gaussian bound, and exact `= 1` overflow-shift sharpness for
  `mkBFVMulDecodeErrorGame`.
* `Cslib.Crypto.RLWE.MultiKey.mkBFVAdd_multiCombine_closeTo_of_ne_univ`,
  `Cslib.Crypto.RLWE.MultiKey.mkBFVMul_multiCombine_closeTo_of_ne_univ`,
  `Cslib.Crypto.RLWE.MultiKey.mkBFVMul_multiPartial_closeTo_singleHonest`: `Q`-query proper-
  coalition combined and single-honest-party partial-decryption smudging simulation bounds for
  multi-key BFV addition and multiplication.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], Advances in Cryptology -- EUROCRYPT 2012,
  Lecture Notes in Computer Science 7237, pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], Advances in Cryptology -- CRYPTO
  2018, Lecture Notes in Computer Science 10991, pp. 565–596, Springer, 2018.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random
  Variables*][Hoeffding1963], Journal of the American Statistical Association 58(301), pp. 13–30,
  1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Multi-Key BFV Sampling Law and Decoding-Error Games -/

/-- Sampling law for `n`-party `η = 1` multi-key BFV relinearization keys over shared CRS vectors
`(a, a')`: draws error tuples `eb ← ebLaw`, `ed ← edLaw`, `ef ← efLaw` and forms each party's
`MKRelinKey` via `kskEncrypt`. -/
@[expose] noncomputable def mkBFVRelinKeysLaw {n d q ℓ : ℕ} (b : ℕ)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (s r : Fin n → Negacyclic ℤ d)
    (ebLaw edLaw efLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) :
    PMF (Fin n → MKRelinKey d q ℓ) :=
  ebLaw.bind fun eb =>
    edLaw.bind fun ed =>
      efLaw.bind fun ef =>
        _root_.PMF.pure fun i =>
          { bVec := fun k => ((kskEncrypt b (castPoly (s i)) 0 a (eb i)).entries k).body
            dVec := fun k =>
              ((kskEncrypt b (castPoly (r i)) (castPoly (s i)) a (ed i)).entries k).body
            fVec := fun k =>
              ((kskEncrypt b (castPoly (s i)) (castPoly (r i)) a' (ef i)).entries k).body }

/-- Probabilistic 1-round smudged decoding-error game for a lifted fresh multi-key BFV ciphertext:
draws party secrets `s ← secretLaw`, a uniform mask `a`, ciphertext error `e ← errLaw`, and `n`
independent smudging polynomials from `PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n`, and tests
whether `bfvDecrypt` fails to recover `m`. -/
@[expose] noncomputable def mkBFVDecryptErrorGame {n d t q : ℕ} [NeZero q] (B_sm : ℕ) (p₀ : Fin n)
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d)) (errLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  secretLaw.bind fun s =>
    (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
      errLaw.bind fun e =>
        (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
          let ct := MKCiphertext.ofSingle p₀ (BFV.encrypt t (s p₀) a e m)
          _root_.PMF.pure (decide (bfvDecrypt t ct (fun i => mkPartial 1 ct i (s i) (e_sm i)) ≠ m))

/-- Probabilistic 1-round smudged decoding-error game for multi-key BFV addition: draws party
secrets `s ← secretLaw`, uniform masks `a₁, a₂`, input errors `e₁ ← errLaw₁`, `e₂ ← errLaw₂`, and
`n` independent smudging polynomials, adds the lifted ciphertexts of `m₁` (party `p₁`) and `m₂`
(party `p₂`), and tests whether `bfvDecrypt` fails to recover `m₁ + m₂`. -/
@[expose] noncomputable def mkBFVAddDecodeErrorGame {n d t q : ℕ} [NeZero q] (B_sm : ℕ)
    (p₁ p₂ : Fin n) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d) : Game :=
  secretLaw.bind fun s =>
    (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₁ =>
      (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₂ =>
        errLaw₁.bind fun e₁ =>
          errLaw₂.bind fun e₂ =>
            (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
              let ct := (MKCiphertext.ofSingle p₁ (BFV.encrypt t (s p₁) a₁ e₁ m₁)).add
                (MKCiphertext.ofSingle p₂ (BFV.encrypt t (s p₂) a₂ e₂ m₂))
              _root_.PMF.pure
                (decide (bfvDecrypt t ct (fun i => mkPartial 1 ct i (s i) (e_sm i)) ≠ m₁ + m₂))

/-- Probabilistic 1-round smudged decoding-error game for multi-key BFV multiplication: draws
integer secrets `s ← secretLaw`, auxiliary randomness `r ← randLaw`, uniform CRS vectors `(a, a')`,
relinearization keys `rks ← mkBFVRelinKeysLaw b a a' s r ebLaw edLaw efLaw`, fresh uniform masks
`(a₁, a₂)`, ciphertext errors `(e₁, e₂)`, and `n` independent smudging polynomials, runs `mkBFVMul`,
and tests whether `bfvDecrypt` fails to recover `m₁ * m₂`. -/
@[expose] noncomputable def mkBFVMulDecodeErrorGame {n d t ℓ : ℕ} (q : ℕ) [NeZero q] (b B_sm : ℕ)
    (p₁ p₂ : Fin n) (secretLaw randLaw : PMF (Fin n → Negacyclic ℤ d))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d))
    (ebLaw edLaw efLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    (m₁ m₂ : Negacyclic (ZMod t) d) : Game :=
  secretLaw.bind fun s =>
    randLaw.bind fun r =>
      (Probability.PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a =>
        (Probability.PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a' =>
          (mkBFVRelinKeysLaw b a a' s r ebLaw edLaw efLaw).bind fun rks =>
            (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₁ =>
              (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₂ =>
                errLaw₁.bind fun e₁ =>
                  errLaw₂.bind fun e₂ =>
                    (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
                      let ct₁ := MKCiphertext.ofSingle p₁
                        (BFV.encrypt t (castPoly (s p₁)) a₁ e₁ m₁)
                      let ct₂ := MKCiphertext.ofSingle p₂
                        (BFV.encrypt t (castPoly (s p₂)) a₂ e₂ m₂)
                      let ct := mkBFVMul t b a' rks ct₁ ct₂
                      _root_.PMF.pure (decide (bfvDecrypt t ct
                        (fun i => mkPartial 1 ct i (castPoly (s i)) (e_sm i)) ≠ m₁ * m₂))

/-! ### 2. Shared Private Tail and Algebra Helpers -/

private theorem isMKRelinKey_of_kskEncrypt {d q ℓ : ℕ} (b : ℕ)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (s r : Negacyclic (ZMod q) d)
    (eb ed ef : Fin ℓ → Negacyclic ℤ d) :
    IsMKRelinKey 1 b a a' s r
      { bVec := fun k => ((kskEncrypt b s 0 a eb).entries k).body
        dVec := fun k => ((kskEncrypt b r s a ed).entries k).body
        fVec := fun k => ((kskEncrypt b s r a' ef).entries k).body } eb ed ef :=
  ⟨fun k => by simpa only [kskEncrypt, Nat.cast_one, one_smul] using isKSK_kskEncrypt b s 0 a eb k,
   fun k => by simpa only [kskEncrypt, Nat.cast_one, one_smul] using isKSK_kskEncrypt b r s a ed k,
   fun k => by
     simpa only [kskEncrypt, Nat.cast_one, one_smul] using isKSK_kskEncrypt b s r a' ef k⟩

private theorem mem_support_iid_polyUniform {n d B_sm : ℕ} {e_sm : Fin n → Negacyclic ℤ d}
    (h : e_sm ∈ (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).support) :
    ∀ i : Fin n, ∀ l : Fin d, |(e_sm i).coeffs l| ≤ (B_sm : ℤ) := fun i l =>
  (ThresholdFHE.mem_support_polyUniformPMF d B_sm (e_sm i)).mp
    ((Probability.PMF.mem_support_iid_iff _ e_sm).mp h i) l

private theorem phase_encrypt_add_shift {d t q B : ℕ} [NeZero t]
    (s a : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d) (he : ∀ l, |e.coeffs l| ≤ (B : ℤ))
    (m δm : Negacyclic (ZMod t) d) :
    ∃ v : Negacyclic ℤ d,
      (BFV.encrypt t s a (e + (BFV.delta q t : ℤ) • BFV.plainLift δm) m).phase s =
        castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m + δm) + v) ∧
      ∀ l, |v.coeffs l| ≤ (B + q % t : ℕ) := by
  have hadd := BFV.phase_add_noise_le (B₂ := 0) s (BFV.encrypt t s a e m)
    (BFV.trivialCt t (BFV.plainLift δm)) m δm e 0 (BFV.phase_encrypt t s a e m)
    (by simp [BFV.phase_trivialCt]) he (fun _ => by simp)
  refine ⟨e + 0 - ((q % t : ℕ) : ℤ) • BFV.addWrap m δm, ?_, fun l => by
    simpa only [add_zero] using hadd.2 l⟩
  have hcomb : (BFV.encrypt t s a (e + (BFV.delta q t : ℤ) • BFV.plainLift δm) m).phase s =
      (BFV.encrypt t s a e m + BFV.trivialCt t (BFV.plainLift δm)).phase s := by
    rw [BFV.phase_encrypt, Ciphertext.phase_add, BFV.phase_encrypt, BFV.phase_trivialCt, ← map_add]
    congr 1
    abel
  exact hcomb.trans hadd.1

private theorem toOuterMeasure_mkBFVDecrypt_bind_le {n d q B_e B_sm : ℕ} [NeZero q]
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d)) (errLaw : PMF (Negacyclic ℤ d))
    (ev : Set Bool) (δ_e : ℝ≥0)
    (hδe : errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e)
    (f : (Fin n → Negacyclic (ZMod q) d) → Negacyclic (ZMod q) d → Negacyclic ℤ d →
      (Fin n → Negacyclic ℤ d) → Bool)
    (hgood : ∀ s a e e_sm, (∀ l, |e.coeffs l| ≤ (B_e : ℤ)) →
      (∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ)) → f s a e e_sm ∉ ev) :
    (secretLaw.bind fun s =>
      (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        errLaw.bind fun e =>
          (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
            _root_.PMF.pure (f s a e e_sm)).toOuterMeasure ev ≤ (δ_e : ℝ≥0∞) := by
  refine Probability.PMF.toOuterMeasure_bind_le secretLaw _ _ fun s =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
  refine (Probability.PMF.toOuterMeasure_bind_le_add errLaw _
    {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ev 0 fun e _ he => ?_).trans
      (by simpa only [add_zero] using hδe)
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun b hb => ?_).le
  rw [_root_.PMF.mem_support_bind_iff] at hb
  obtain ⟨e_sm, hsm, hbe⟩ := hb
  rw [_root_.PMF.mem_support_pure_iff] at hbe
  exact hbe ▸ hgood s a e e_sm (not_not.mp he) (mem_support_iid_polyUniform hsm)

private theorem toOuterMeasure_mkBFVAdd_bind_le {n d q B₁ B₂ B_sm : ℕ} [NeZero q]
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d)) (ev : Set Bool) (δ₁ δ₂ : ℝ≥0)
    (hδ₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hδ₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₂ : ℤ)} ≤ δ₂)
    (f : (Fin n → Negacyclic (ZMod q) d) → Negacyclic (ZMod q) d → Negacyclic (ZMod q) d →
      Negacyclic ℤ d → Negacyclic ℤ d → (Fin n → Negacyclic ℤ d) → Bool)
    (hgood : ∀ s a₁ a₂ e₁ e₂ e_sm, (∀ l, |e₁.coeffs l| ≤ (B₁ : ℤ)) →
      (∀ l, |e₂.coeffs l| ≤ (B₂ : ℤ)) → (∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ)) →
      f s a₁ a₂ e₁ e₂ e_sm ∉ ev) :
    (secretLaw.bind fun s =>
      (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₁ =>
        (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₂ =>
          errLaw₁.bind fun e₁ => errLaw₂.bind fun e₂ =>
            (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
              _root_.PMF.pure (f s a₁ a₂ e₁ e₂ e_sm)).toOuterMeasure ev ≤ (δ₁ : ℝ≥0∞) + δ₂ := by
  refine Probability.PMF.toOuterMeasure_bind_le secretLaw _ _ fun s =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
      Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a₂ => ?_
  refine (Probability.PMF.toOuterMeasure_bind_le_add errLaw₁ _
    {e | ¬ ∀ l, |e.coeffs l| ≤ (B₁ : ℤ)} ev (δ₂ : ℝ≥0∞) fun e₁ _ he₁ => ?_).trans (by gcongr)
  refine (Probability.PMF.toOuterMeasure_bind_le_add errLaw₂ _
    {e | ¬ ∀ l, |e.coeffs l| ≤ (B₂ : ℤ)} ev 0 fun e₂ _ he₂ => ?_).trans
      (by simpa only [add_zero] using hδ₂)
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun b hb => ?_).le
  rw [_root_.PMF.mem_support_bind_iff] at hb
  obtain ⟨e_sm, hsm, hbe⟩ := hb
  rw [_root_.PMF.mem_support_pure_iff] at hbe
  exact hbe ▸ hgood s a₁ a₂ e₁ e₂ e_sm (not_not.mp he₁) (not_not.mp he₂)
    (mem_support_iid_polyUniform hsm)

private theorem toOuterMeasure_mkBFVMul_bind_le {n d q ℓ B_s B_r B_b B_d B_f B₁ B₂ B_sm : ℕ}
    [NeZero q] (secretLaw randLaw : PMF (Fin n → Negacyclic ℤ d))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d))
    (ebLaw edLaw efLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    (ev : Set Bool) (δ_s δ_r δ₁ δ₂ δ_b δ_d δ_f : ℝ≥0)
    (hδs : secretLaw.toOuterMeasure {s | ¬ ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)} ≤ δ_s)
    (hδr : randLaw.toOuterMeasure {r | ¬ ∀ i l, |(r i).coeffs l| ≤ (B_r : ℤ)} ≤ δ_r)
    (hδ₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hδ₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₂ : ℤ)} ≤ δ₂)
    (hδb : ebLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_b : ℤ)} ≤ δ_b)
    (hδd : edLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_d : ℤ)} ≤ δ_d)
    (hδf : efLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_f : ℤ)} ≤ δ_f)
    (f : (Fin n → Negacyclic ℤ d) → (Fin n → Negacyclic ℤ d) →
      (Fin ℓ → Negacyclic (ZMod q) d) → (Fin ℓ → Negacyclic (ZMod q) d) →
      (Fin n → Fin ℓ → Negacyclic ℤ d) → (Fin n → Fin ℓ → Negacyclic ℤ d) →
      (Fin n → Fin ℓ → Negacyclic ℤ d) → Negacyclic (ZMod q) d → Negacyclic (ZMod q) d →
      Negacyclic ℤ d → Negacyclic ℤ d → (Fin n → Negacyclic ℤ d) → Bool)
    (hgood : ∀ s r a a' eb ed ef a₁ a₂ e₁ e₂ e_sm,
      (∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)) → (∀ i l, |(r i).coeffs l| ≤ (B_r : ℤ)) →
      (∀ i k l, |(eb i k).coeffs l| ≤ (B_b : ℤ)) → (∀ i k l, |(ed i k).coeffs l| ≤ (B_d : ℤ)) →
      (∀ i k l, |(ef i k).coeffs l| ≤ (B_f : ℤ)) → (∀ l, |e₁.coeffs l| ≤ (B₁ : ℤ)) →
      (∀ l, |e₂.coeffs l| ≤ (B₂ : ℤ)) → (∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ)) →
      f s r a a' eb ed ef a₁ a₂ e₁ e₂ e_sm ∉ ev) :
    (secretLaw.bind fun s => randLaw.bind fun r =>
      (Probability.PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a =>
        (Probability.PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a' =>
          ebLaw.bind fun eb => edLaw.bind fun ed => efLaw.bind fun ef =>
            (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₁ =>
              (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₂ =>
                errLaw₁.bind fun e₁ => errLaw₂.bind fun e₂ =>
                  (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
                    _root_.PMF.pure (f s r a a' eb ed ef a₁ a₂ e₁ e₂ e_sm)).toOuterMeasure ev ≤
      (δ_s : ℝ≥0∞) + δ_r + δ₁ + δ₂ + δ_b + δ_d + δ_f := by
  refine (Probability.PMF.toOuterMeasure_bind_le_add secretLaw _ _ ev
    ((δ_r : ℝ≥0∞) + δ_b + δ_d + δ_f + δ₁ + δ₂) fun s _ hs => ?_).trans
      ((add_le_add hδs le_rfl).trans_eq (by ac_rfl))
  refine (Probability.PMF.toOuterMeasure_bind_le_add randLaw _ _ ev
    ((δ_b : ℝ≥0∞) + δ_d + δ_f + δ₁ + δ₂) fun r _ hr => ?_).trans
      ((add_le_add hδr le_rfl).trans_eq (by ac_rfl))
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a' => ?_
  refine (Probability.PMF.toOuterMeasure_bind_le_add ebLaw _ _ ev
    ((δ_d : ℝ≥0∞) + δ_f + δ₁ + δ₂) fun eb _ heb => ?_).trans
      ((add_le_add hδb le_rfl).trans_eq (by ac_rfl))
  refine (Probability.PMF.toOuterMeasure_bind_le_add edLaw _ _ ev
    ((δ_f : ℝ≥0∞) + δ₁ + δ₂) fun ed _ hed => ?_).trans
      ((add_le_add hδd le_rfl).trans_eq (by ac_rfl))
  refine (Probability.PMF.toOuterMeasure_bind_le_add efLaw _ _ ev
    ((δ₁ : ℝ≥0∞) + δ₂) fun ef _ hef => ?_).trans
      ((add_le_add hδf le_rfl).trans_eq (by ac_rfl))
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a₂ => ?_
  refine (Probability.PMF.toOuterMeasure_bind_le_add errLaw₁ _ _ ev (δ₂ : ℝ≥0∞)
    fun e₁ _ he₁ => ?_).trans (add_le_add hδ₁ le_rfl)
  refine (Probability.PMF.toOuterMeasure_bind_le_add errLaw₂ _ _ ev 0
    fun e₂ _ he₂ => ?_).trans (by simpa only [add_zero] using hδ₂)
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun b hb => ?_).le
  rw [_root_.PMF.mem_support_bind_iff] at hb
  obtain ⟨e_sm, hsm, hbe⟩ := hb
  rw [_root_.PMF.mem_support_pure_iff] at hbe
  exact hbe ▸ hgood s r a a' eb ed ef a₁ a₂ e₁ e₂ e_sm (not_not.mp hs) (not_not.mp hr)
    (not_not.mp heb) (not_not.mp hed) (not_not.mp hef) (not_not.mp he₁) (not_not.mp he₂)
    (mem_support_iid_polyUniform hsm)

/-! ### 3. Fresh Decryption and Addition Error Bounds and Sharpness -/

/-- Tail-probability upper bound for `mkBFVDecryptErrorGame`: under
`2 * (t * (B_e + n * B_sm) + (q % t) * (t - 1)) < q`, the decoding failure probability is at most
`δ_e` for arbitrary party secrets `s`. -/
theorem succProbability_mkBFVDecryptErrorGame_le {n d t q B_e B_sm : ℕ} [NeZero t] [NeZero q]
    (p₀ : Fin n) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t * (B_e + n * B_sm) + (q % t) * (t - 1)) < q)
    {δ_e : ℝ≥0}
    (hδe : errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e) :
    (mkBFVDecryptErrorGame B_sm p₀ secretLaw errLaw m).succProbability ≤ δ_e := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold mkBFVDecryptErrorGame
  refine toOuterMeasure_mkBFVDecrypt_bind_le (B_e := B_e) (B_sm := B_sm) secretLaw errLaw {true}
    δ_e hδe _ fun s a e e_sm he hsm => ?_
  have hdec := bfvDecrypt_correct s (MKCiphertext.ofSingle p₀ (BFV.encrypt t (s p₀) a e m)) m e
    e_sm (by simp [MKCiphertext.phase_ofSingle, BFV.phase_encrypt]) he hsm hbudget
  simp [hdec]

/-- Sub-Gaussian decoding-failure upper bound for `mkBFVDecryptErrorGame`: under independent
sub-Gaussian coordinate laws with variance proxy `σ ^ 2`, failure probability is at most
`d * (2 * exp (-(B_e + 1)² / (2 * σ²)))`. -/
theorem succProbability_mkBFVDecryptErrorGame_le_of_subgaussian {n d t q B_e B_sm : ℕ}
    [NeZero t] [NeZero q] {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p₀ : Fin n) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (val : Ω → ℤ) (μ : Fin d → PMF Ω) (σ : ℝ≥0)
    (hsub : ∀ l, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ l).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t * (B_e + n * B_sm) + (q % t) * (t - 1)) < q) :
    Game.succProbability (mkBFVDecryptErrorGame B_sm p₀ secretLaw
      ((Probability.PMF.pi μ).map fun ω => Negacyclic.ofCoeffs fun l => val (ω l)) m) ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) :=
  succProbability_mkBFVDecryptErrorGame_le p₀ secretLaw _ m hbudget
    (RLWE.toOuterMeasure_polyOfCoeffLaw_le μ val σ B_e hsub)

/-- Exact `= 1` overflow-shift sharpness for `mkBFVDecryptErrorGame`: shifting any `B_e`-supported
error law by `(BFV.delta q t : ℤ) • BFV.plainLift δm` with `δm ≠ 0` causes every supported sample
to decrypt to `m + δm ≠ m` under `2 * (t * (B_e + q % t + n * B_sm) + (q % t) * (t - 1)) < q`. -/
theorem succProbability_mkBFVDecryptErrorGame_shift_eq_one {n d t q B_e B_sm : ℕ}
    [NeZero t] [NeZero q] (p₀ : Fin n) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (m δm : Negacyclic (ZMod t) d) (hδm : δm ≠ 0)
    (hbudget : 2 * (t * (B_e + q % t + n * B_sm) + (q % t) * (t - 1)) < q)
    (hδe : errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := (BFV.delta q t : ℤ) • BFV.plainLift δm
    (mkBFVDecryptErrorGame B_sm p₀ secretLaw (errLaw.map (· + e_shift)) m).succProbability = 1 := by
  intro e_shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold mkBFVDecryptErrorGame
  simp only [_root_.PMF.bind_map, Function.comp_def]
  refine (toOuterMeasure_mkBFVDecrypt_bind_le (B_e := B_e) (B_sm := B_sm) secretLaw errLaw {false}
    0 hδe _ fun s a e e_sm he hsm => ?_).trans (by simp)
  obtain ⟨v, hv_ph, hv_bd⟩ := phase_encrypt_add_shift (s p₀) a e he m δm
  have hdec := bfvDecrypt_correct s
    (MKCiphertext.ofSingle p₀ (BFV.encrypt t (s p₀) a (e + e_shift) m)) (m + δm) v e_sm
    (by rwa [MKCiphertext.phase_ofSingle]) hv_bd hsm hbudget
  have hne : m + δm ≠ m := fun h => hδm (add_eq_left.mp h)
  simp [hdec, hne]

/-- Two-tail upper bound for `mkBFVAddDecodeErrorGame`: under
`2 * (t * (B₁ + B₂ + q % t + n * B_sm) + (q % t) * (t - 1)) < q`, the decoding failure probability
is at most `δ₁ + δ₂` for arbitrary party secrets `s`. -/
theorem succProbability_mkBFVAddDecodeErrorGame_le {n d t q B₁ B₂ B_sm : ℕ} [NeZero t] [NeZero q]
    (p₁ p₂ : Fin n) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t * (B₁ + B₂ + q % t + n * B_sm) + (q % t) * (t - 1)) < q)
    {δ₁ δ₂ : ℝ≥0}
    (hδ₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hδ₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₂ : ℤ)} ≤ δ₂) :
    (mkBFVAddDecodeErrorGame B_sm p₁ p₂ secretLaw errLaw₁ errLaw₂ m₁ m₂).succProbability ≤
      δ₁ + δ₂ := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold mkBFVAddDecodeErrorGame
  rw [ENNReal.coe_add]
  refine toOuterMeasure_mkBFVAdd_bind_le (B₁ := B₁) (B₂ := B₂) (B_sm := B_sm) secretLaw errLaw₁
    errLaw₂ {true} δ₁ δ₂ hδ₁ hδ₂ _ fun s a₁ a₂ e₁ e₂ e_sm he₁ he₂ hsm => ?_
  have hadd := mkBFVAdd_phase_and_noise_le s
    (MKCiphertext.ofSingle p₁ (BFV.encrypt t (s p₁) a₁ e₁ m₁))
    (MKCiphertext.ofSingle p₂ (BFV.encrypt t (s p₂) a₂ e₂ m₂)) m₁ m₂ e₁ e₂
    (by simp [MKCiphertext.phase_ofSingle, BFV.phase_encrypt])
    (by simp [MKCiphertext.phase_ofSingle, BFV.phase_encrypt]) he₁ he₂
  have hdec := bfvDecrypt_correct s _ (m₁ + m₂) _ e_sm hadd.1 hadd.2 hsm hbudget
  simp [hdec]

/-- Sub-Gaussian decoding-failure upper bound for `mkBFVAddDecodeErrorGame` under independent
sub-Gaussian coordinate laws with variance proxies `σ₁ ^ 2` and `σ₂ ^ 2`. -/
theorem succProbability_mkBFVAddDecodeErrorGame_le_of_subgaussian {n d t q B₁ B₂ B_sm : ℕ}
    [NeZero t] [NeZero q] {Ω₁ Ω₂ : Type*} [Finite Ω₁] [Finite Ω₂]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (p₁ p₂ : Fin n) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (val₁ : Ω₁ → ℤ) (μ₁ : Fin d → PMF Ω₁) (σ₁ : ℝ≥0)
    (hsub₁ : ∀ l, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ l).toMeasure)
    (val₂ : Ω₂ → ℤ) (μ₂ : Fin d → PMF Ω₂) (σ₂ : ℝ≥0)
    (hsub₂ : ∀ l, HasSubgaussianMGF (fun x => (val₂ x : ℝ)) (σ₂ ^ 2) (μ₂ l).toMeasure)
    (m₁ m₂ : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t * (B₁ + B₂ + q % t + n * B_sm) + (q % t) * (t - 1)) < q) :
    Game.succProbability (mkBFVAddDecodeErrorGame B_sm p₁ p₂ secretLaw
      ((Probability.PMF.pi μ₁).map fun ω => Negacyclic.ofCoeffs fun l => val₁ (ω l))
      ((Probability.PMF.pi μ₂).map fun ω => Negacyclic.ofCoeffs fun l => val₂ (ω l)) m₁ m₂) ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) +
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B₂ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₂ : ℝ) ^ 2)))) :=
  succProbability_mkBFVAddDecodeErrorGame_le p₁ p₂ secretLaw _ _ m₁ m₂ hbudget
    (RLWE.toOuterMeasure_polyOfCoeffLaw_le μ₁ val₁ σ₁ B₁ hsub₁)
    (RLWE.toOuterMeasure_polyOfCoeffLaw_le μ₂ val₂ σ₂ B₂ hsub₂)

/-- Exact `= 1` overflow-shift sharpness for `mkBFVAddDecodeErrorGame`: shifting `errLaw₁` by
`(BFV.delta q t : ℤ) • BFV.plainLift δm` with `δm ≠ 0` forces every supported sample to decrypt
to `(m₁ + δm) + m₂ ≠ m₁ + m₂`. -/
theorem succProbability_mkBFVAddDecodeErrorGame_shift_eq_one {n d t q B₁ B₂ B_sm : ℕ}
    [NeZero t] [NeZero q] (p₁ p₂ : Fin n) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d)) (m₁ m₂ δm : Negacyclic (ZMod t) d) (hδm : δm ≠ 0)
    (hbudget : 2 * (t * ((B₁ + q % t) + B₂ + q % t + n * B_sm) + (q % t) * (t - 1)) < q)
    (hδ₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₁ : ℤ)} ≤ 0)
    (hδ₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₂ : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := (BFV.delta q t : ℤ) • BFV.plainLift δm
    Game.succProbability (mkBFVAddDecodeErrorGame B_sm p₁ p₂ secretLaw (errLaw₁.map (· + e_shift))
      errLaw₂ m₁ m₂) = 1 := by
  intro e_shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold mkBFVAddDecodeErrorGame
  simp only [_root_.PMF.bind_map, Function.comp_def]
  refine (toOuterMeasure_mkBFVAdd_bind_le (B₁ := B₁) (B₂ := B₂) (B_sm := B_sm) secretLaw errLaw₁
    errLaw₂ {false} 0 0 hδ₁ hδ₂ _ fun s a₁ a₂ e₁ e₂ e_sm he₁ he₂ hsm => ?_).trans (by simp)
  obtain ⟨v₁, hv₁_ph, hv₁_bd⟩ := phase_encrypt_add_shift (s p₁) a₁ e₁ he₁ m₁ δm
  have hadd := mkBFVAdd_phase_and_noise_le s
    (MKCiphertext.ofSingle p₁ (BFV.encrypt t (s p₁) a₁ (e₁ + e_shift) m₁))
    (MKCiphertext.ofSingle p₂ (BFV.encrypt t (s p₂) a₂ e₂ m₂)) (m₁ + δm) m₂ v₁ e₂
    (by rwa [MKCiphertext.phase_ofSingle])
    (by simp [MKCiphertext.phase_ofSingle, BFV.phase_encrypt]) hv₁_bd he₂
  have hdec := bfvDecrypt_correct s _ ((m₁ + δm) + m₂) _ e_sm hadd.1 hadd.2 hsm hbudget
  have hne : (m₁ + δm) + m₂ ≠ m₁ + m₂ := fun h => hδm (add_eq_left.mp (add_right_cancel h))
  simp [hdec, hne]

/-! ### 4. Multi-Key BFV Multiplication Error Bounds and Sharpness -/

/-- Seven-tail decoding-failure upper bound for `mkBFVMulDecodeErrorGame`: under `q ≤ 2 ^ (ℓ * b)`
and `2 * (t * (mkBFVMulNoiseBound + n * B_sm) + (q % t) * (t - 1)) < q`, the decoding failure
probability is at most `δ_s + δ_r + δ₁ + δ₂ + δ_b + δ_d + δ_f`. -/
theorem succProbability_mkBFVMulDecodeErrorGame_le
    {n d t q ℓ b B_s B_r B_b B_d B_f B₁ B₂ B_sm : ℕ} [NeZero t] [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) (p₁ p₂ : Fin n)
    (secretLaw randLaw : PMF (Fin n → Negacyclic ℤ d))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d))
    (ebLaw edLaw efLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    (m₁ m₂ : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t * (mkBFVMulNoiseBound n d t q b ℓ B_s B_r B_b B_d B_f B₁ B₂ + n * B_sm) +
      (q % t) * (t - 1)) < q)
    {δ_s δ_r δ₁ δ₂ δ_b δ_d δ_f : ℝ≥0}
    (hδs : secretLaw.toOuterMeasure {s | ¬ ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)} ≤ δ_s)
    (hδr : randLaw.toOuterMeasure {r | ¬ ∀ i l, |(r i).coeffs l| ≤ (B_r : ℤ)} ≤ δ_r)
    (hδ₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hδ₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₂ : ℤ)} ≤ δ₂)
    (hδb : ebLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_b : ℤ)} ≤ δ_b)
    (hδd : edLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_d : ℤ)} ≤ δ_d)
    (hδf : efLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_f : ℤ)} ≤ δ_f) :
    Game.succProbability (mkBFVMulDecodeErrorGame q b B_sm p₁ p₂ secretLaw randLaw errLaw₁ errLaw₂
      ebLaw edLaw efLaw m₁ m₂) ≤ δ_s + δ_r + δ₁ + δ₂ + δ_b + δ_d + δ_f := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold mkBFVMulDecodeErrorGame mkBFVRelinKeysLaw
  simp only [pmf_norm, ENNReal.coe_add]
  refine toOuterMeasure_mkBFVMul_bind_le (B_s := B_s) (B_r := B_r) (B_b := B_b) (B_d := B_d)
    (B_f := B_f) (B₁ := B₁) (B₂ := B₂) (B_sm := B_sm) secretLaw randLaw errLaw₁ errLaw₂ ebLaw
    edLaw efLaw {true} δ_s δ_r δ₁ δ₂ δ_b δ_d δ_f hδs hδr hδ₁ hδ₂ hδb hδd hδf _
    fun s r a a' eb ed ef a₁ a₂ e₁ e₂ e_sm hs hr heb hed hef he₁ he₂ hsm => ?_
  have hdec := mkBFVDecrypt_mul hq a a' s r _ eb ed ef
    (fun i => isMKRelinKey_of_kskEncrypt b a a' (castPoly (s i)) (castPoly (r i)) (eb i) (ed i)
      (ef i)) hs hr heb hed hef
    (MKCiphertext.ofSingle p₁ (BFV.encrypt t (castPoly (s p₁)) a₁ e₁ m₁))
    (MKCiphertext.ofSingle p₂ (BFV.encrypt t (castPoly (s p₂)) a₂ e₂ m₂)) m₁ m₂ e₁ e₂
    (by simp [MKCiphertext.phase_ofSingle, BFV.phase_encrypt])
    (by simp [MKCiphertext.phase_ofSingle, BFV.phase_encrypt]) he₁ he₂ e_sm hsm hbudget
  simp [hdec]

private theorem toOuterMeasure_map_curry_eq {α β γ δ : Type*} (p : PMF α) (f : α → β × γ → δ)
    (P : β → γ → δ → Prop) :
    (p.map fun a b c => f a (b, c)).toOuterMeasure {e | ¬ ∀ b c, P b c (e b c)} =
      (p.map f).toOuterMeasure {e | ¬ ∀ bc : β × γ, P bc.1 bc.2 (e bc)} := by
  have hmap : (p.map fun a b c => f a (b, c)) = (p.map f).map Function.curry := by
    rw [_root_.PMF.map_comp]
    rfl
  rw [hmap, _root_.PMF.toOuterMeasure_map_apply]
  refine congrArg _ ?_
  ext e
  simp [Prod.forall]

/-- Sub-Gaussian decoding-failure upper bound for `mkBFVMulDecodeErrorGame` under independent
sub-Gaussian coordinate laws for secrets (`σ_s`), randomness (`σ_r`), input errors (`σ₁, σ₂`), and
relinearization-key errors (`σ_b, σ_d, σ_f`). -/
theorem succProbability_mkBFVMulDecodeErrorGame_le_of_subgaussian
    {n d t q ℓ b B_s B_r B_b B_d B_f B₁ B₂ B_sm : ℕ} [NeZero t] [NeZero q]
    {Ω_s Ω_r Ω₁ Ω₂ Ω_b Ω_d Ω_f : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_r] [MeasurableSpace Ω_r] [MeasurableSingletonClass Ω_r]
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    [Finite Ω_b] [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [Finite Ω_d] [MeasurableSpace Ω_d] [MeasurableSingletonClass Ω_d]
    [Finite Ω_f] [MeasurableSpace Ω_f] [MeasurableSingletonClass Ω_f]
    (hq : q ≤ 2 ^ (ℓ * b)) (p₁ p₂ : Fin n)
    (val_s : Ω_s → ℤ) (μ_s : Fin n × Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (hsub_s : ∀ il, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s il).toMeasure)
    (val_r : Ω_r → ℤ) (μ_r : Fin n × Fin d → PMF Ω_r) (σ_r : ℝ≥0)
    (hsub_r : ∀ il, HasSubgaussianMGF (fun x => (val_r x : ℝ)) (σ_r ^ 2) (μ_r il).toMeasure)
    (val₁ : Ω₁ → ℤ) (μ₁ : Fin d → PMF Ω₁) (σ₁ : ℝ≥0)
    (hsub₁ : ∀ l, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ l).toMeasure)
    (val₂ : Ω₂ → ℤ) (μ₂ : Fin d → PMF Ω₂) (σ₂ : ℝ≥0)
    (hsub₂ : ∀ l, HasSubgaussianMGF (fun x => (val₂ x : ℝ)) (σ₂ ^ 2) (μ₂ l).toMeasure)
    (val_b : Ω_b → ℤ) (μ_b : (Fin n × Fin ℓ) × Fin d → PMF Ω_b) (σ_b : ℝ≥0)
    (hsub_b : ∀ ikl, HasSubgaussianMGF (fun x => (val_b x : ℝ)) (σ_b ^ 2) (μ_b ikl).toMeasure)
    (val_d : Ω_d → ℤ) (μ_d : (Fin n × Fin ℓ) × Fin d → PMF Ω_d) (σ_d : ℝ≥0)
    (hsub_d : ∀ ikl, HasSubgaussianMGF (fun x => (val_d x : ℝ)) (σ_d ^ 2) (μ_d ikl).toMeasure)
    (val_f : Ω_f → ℤ) (μ_f : (Fin n × Fin ℓ) × Fin d → PMF Ω_f) (σ_f : ℝ≥0)
    (hsub_f : ∀ ikl, HasSubgaussianMGF (fun x => (val_f x : ℝ)) (σ_f ^ 2) (μ_f ikl).toMeasure)
    (m₁ m₂ : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t * (mkBFVMulNoiseBound n d t q b ℓ B_s B_r B_b B_d B_f B₁ B₂ + n * B_sm) +
      (q % t) * (t - 1)) < q) :
    Game.succProbability (mkBFVMulDecodeErrorGame q b B_sm p₁ p₂
      ((Probability.PMF.pi μ_s).map fun ω i => Negacyclic.ofCoeffs fun l => val_s (ω (i, l)))
      ((Probability.PMF.pi μ_r).map fun ω i => Negacyclic.ofCoeffs fun l => val_r (ω (i, l)))
      ((Probability.PMF.pi μ₁).map fun ω => Negacyclic.ofCoeffs fun l => val₁ (ω l))
      ((Probability.PMF.pi μ₂).map fun ω => Negacyclic.ofCoeffs fun l => val₂ (ω l))
      ((Probability.PMF.pi μ_b).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_b (ω ((i, k), l)))
      ((Probability.PMF.pi μ_d).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_d (ω ((i, k), l)))
      ((Probability.PMF.pi μ_f).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_f (ω ((i, k), l)))
      m₁ m₂) ≤
      Real.toNNReal ((n * d : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))))
      + Real.toNNReal ((n * d : ℝ) *
        (2 * Real.exp (-((B_r + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_r : ℝ) ^ 2))))
      + Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2))))
      + Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B₂ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₂ : ℝ) ^ 2))))
      + Real.toNNReal ((n * ℓ * d : ℝ) *
        (2 * Real.exp (-((B_b + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2))))
      + Real.toNNReal ((n * ℓ * d : ℝ) *
        (2 * Real.exp (-((B_d + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_d : ℝ) ^ 2))))
      + Real.toNNReal ((n * ℓ * d : ℝ) *
        (2 * Real.exp (-((B_f + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_f : ℝ) ^ 2)))) :=
  succProbability_mkBFVMulDecodeErrorGame_le hq p₁ p₂ _ _ _ _ _ _ _ m₁ m₂ hbudget
    (by simpa only [Fintype.card_fin, Nat.cast_mul] using
      RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le (ι := Fin n) μ_s val_s σ_s B_s hsub_s)
    (by simpa only [Fintype.card_fin, Nat.cast_mul] using
      RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le (ι := Fin n) μ_r val_r σ_r B_r hsub_r)
    (RLWE.toOuterMeasure_polyOfCoeffLaw_le μ₁ val₁ σ₁ B₁ hsub₁)
    (RLWE.toOuterMeasure_polyOfCoeffLaw_le μ₂ val₂ σ₂ B₂ hsub₂)
    (by
      refine (toOuterMeasure_map_curry_eq (Probability.PMF.pi μ_b)
        (fun ω ik => Negacyclic.ofCoeffs fun l => val_b (ω (ik, l)))
        (fun _ _ p => ∀ l, |p.coeffs l| ≤ (B_b : ℤ))).trans_le ?_
      simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using
        RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le (ι := Fin n × Fin ℓ) μ_b val_b σ_b B_b hsub_b)
    (by
      refine (toOuterMeasure_map_curry_eq (Probability.PMF.pi μ_d)
        (fun ω ik => Negacyclic.ofCoeffs fun l => val_d (ω (ik, l)))
        (fun _ _ p => ∀ l, |p.coeffs l| ≤ (B_d : ℤ))).trans_le ?_
      simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using
        RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le (ι := Fin n × Fin ℓ) μ_d val_d σ_d B_d hsub_d)
    (by
      refine (toOuterMeasure_map_curry_eq (Probability.PMF.pi μ_f)
        (fun ω ik => Negacyclic.ofCoeffs fun l => val_f (ω (ik, l)))
        (fun _ _ p => ∀ l, |p.coeffs l| ≤ (B_f : ℤ))).trans_le ?_
      simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using
        RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le (ι := Fin n × Fin ℓ) μ_f val_f σ_f B_f hsub_f)

/-- Exact `= 1` overflow-shift sharpness for `mkBFVMulDecodeErrorGame`: shifting `errLaw₁` by
`(BFV.delta q t : ℤ) • BFV.plainLift δm` with `δm * m₂ ≠ 0` forces every supported sample to
decrypt to `(m₁ + δm) * m₂ ≠ m₁ * m₂` under `mkBFVMulNoiseBound` at input-1 bound `B₁ + q % t`. -/
theorem succProbability_mkBFVMulDecodeErrorGame_shift_eq_one
    {n d t q ℓ b B_s B_r B_b B_d B_f B₁ B₂ B_sm : ℕ} [NeZero t] [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) (p₁ p₂ : Fin n)
    (secretLaw randLaw : PMF (Fin n → Negacyclic ℤ d))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d))
    (ebLaw edLaw efLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    (m₁ m₂ δm : Negacyclic (ZMod t) d) (hδm : δm * m₂ ≠ 0)
    (hbudget : 2 * (t * (mkBFVMulNoiseBound n d t q b ℓ B_s B_r B_b B_d B_f (B₁ + q % t) B₂ +
      n * B_sm) + (q % t) * (t - 1)) < q)
    (hδs : secretLaw.toOuterMeasure {s | ¬ ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)} ≤ 0)
    (hδr : randLaw.toOuterMeasure {r | ¬ ∀ i l, |(r i).coeffs l| ≤ (B_r : ℤ)} ≤ 0)
    (hδ₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₁ : ℤ)} ≤ 0)
    (hδ₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₂ : ℤ)} ≤ 0)
    (hδb : ebLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_b : ℤ)} ≤ 0)
    (hδd : edLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_d : ℤ)} ≤ 0)
    (hδf : efLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_f : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := (BFV.delta q t : ℤ) • BFV.plainLift δm
    Game.succProbability (mkBFVMulDecodeErrorGame q b B_sm p₁ p₂ secretLaw randLaw
      (errLaw₁.map (· + e_shift)) errLaw₂ ebLaw edLaw efLaw m₁ m₂) = 1 := by
  intro e_shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold mkBFVMulDecodeErrorGame mkBFVRelinKeysLaw
  simp only [pmf_norm, Function.comp_def]
  refine (toOuterMeasure_mkBFVMul_bind_le (B_s := B_s) (B_r := B_r) (B_b := B_b) (B_d := B_d)
    (B_f := B_f) (B₁ := B₁) (B₂ := B₂) (B_sm := B_sm) secretLaw randLaw errLaw₁ errLaw₂ ebLaw
    edLaw efLaw {false} 0 0 0 0 0 0 0 hδs hδr hδ₁ hδ₂ hδb hδd hδf _
    fun s r a a' eb ed ef a₁ a₂ e₁ e₂ e_sm hs hr heb hed hef he₁ he₂ hsm => ?_).trans (by simp)
  obtain ⟨v₁, hv₁_ph, hv₁_bd⟩ := phase_encrypt_add_shift (castPoly (s p₁)) a₁ e₁ he₁ m₁ δm
  have hdec := mkBFVDecrypt_mul hq a a' s r _ eb ed ef
    (fun i => isMKRelinKey_of_kskEncrypt b a a' (castPoly (s i)) (castPoly (r i)) (eb i) (ed i)
      (ef i)) hs hr heb hed hef
    (MKCiphertext.ofSingle p₁ (BFV.encrypt t (castPoly (s p₁)) a₁ (e₁ + e_shift) m₁))
    (MKCiphertext.ofSingle p₂ (BFV.encrypt t (castPoly (s p₂)) a₂ e₂ m₂)) (m₁ + δm) m₂ v₁ e₂
    (by rwa [MKCiphertext.phase_ofSingle])
    (by simp [MKCiphertext.phase_ofSingle, BFV.phase_encrypt]) hv₁_bd he₂ e_sm hsm hbudget
  have hne : (m₁ + δm) * m₂ ≠ m₁ * m₂ := fun h =>
    hδm (add_eq_left.mp (by rwa [add_mul] at h))
  simp [hdec, hne]

/-! ### 5. Multi-Query Smudging Simulation for Multi-Key BFV Outputs -/

/-- Multi-query proper-coalition combined simulation for `MKCiphertext.add`: for `C ≠ Finset.univ`
and `Q` pairs of multi-key BFV ciphertexts with noise bounds `(B₁ k, B₂ k)`, the combined
decryption transcript `mkMultiCombineReal` is `CloseTo` `mkMultiCombineSim` within
`∑ k, (d * (B₁ k + B₂ k + q % t)) / (2 * B_sm + 1)`. -/
theorem mkBFVAdd_multiCombine_closeTo_of_ne_univ {n d t q Q B_sm : ℕ} [NeZero t]
    (s : Fin n → Negacyclic (ZMod q) d) (cts₁ cts₂ : Fin Q → MKCiphertext n d q)
    (m₁ m₂ : Fin Q → Negacyclic (ZMod t) d) (v₁ v₂ : Fin Q → Negacyclic ℤ d)
    (B₁ B₂ : Fin Q → ℕ)
    (hph₁ : ∀ k, (cts₁ k).phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m₁ k) + v₁ k))
    (hph₂ : ∀ k, (cts₂ k).phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m₂ k) + v₂ k))
    (hv₁ : ∀ k l, |(v₁ k).coeffs l| ≤ (B₁ k : ℤ))
    (hv₂ : ∀ k l, |(v₂ k).coeffs l| ≤ (B₂ k : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo
      (mkMultiCombineReal 1 B_sm (fun k => (cts₁ k).add (cts₂ k)) s C)
      (mkMultiCombineSim 1 B_sm
        (fun k => castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m₁ k + m₂ k))) C)
      ((∑ k : Fin Q,
        (((d * (B₁ k + B₂ k + q % t) : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) :=
  mkMultiCombine_closeTo_of_ne_univ (B_sm := B_sm) 1 (fun k => (cts₁ k).add (cts₂ k)) s
    (fun k => castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m₁ k + m₂ k)))
    (fun k => v₁ k + v₂ k - ((q % t : ℕ) : ℤ) • BFV.addWrap (m₁ k) (m₂ k))
    (fun k => B₁ k + B₂ k + q % t)
    (fun k => by
      have h := (mkBFVAdd_phase_and_noise_le s (cts₁ k) (cts₂ k) (m₁ k) (m₂ k) (v₁ k) (v₂ k)
        (hph₁ k) (hph₂ k) (hv₁ k) (hv₂ k)).1
      simpa only [map_add, Nat.cast_one, one_smul] using h)
    (fun k l => (mkBFVAdd_phase_and_noise_le s (cts₁ k) (cts₂ k) (m₁ k) (m₂ k) (v₁ k) (v₂ k)
      (hph₁ k) (hph₂ k) (hv₁ k) (hv₂ k)).2 l)
    C hC

/-- Multi-query proper-coalition combined simulation for `mkBFVMul`: for any `C ≠ Finset.univ`,
valid `η = 1` relinearization keys under `q ≤ 2 ^ (ℓ * b)`, and `Q` pairs of multi-key BFV
ciphertexts with input noise bounds `2 * B₁ k < q` and `2 * B₂ k < q`, `mkMultiCombineReal` is
`CloseTo` `mkMultiCombineSim` within `∑ k, (d * mkBFVMulNoiseBound ...) / (2 * B_sm + 1)`. -/
theorem mkBFVMul_multiCombine_closeTo_of_ne_univ
    {n d t q ℓ Q b B_s B_r B_b B_d B_f B_sm : ℕ} [NeZero t]
    (hq : q ≤ 2 ^ (ℓ * b)) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (s r : Fin n → Negacyclic ℤ d) (rks : Fin n → MKRelinKey d q ℓ)
    (eb ed ef : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hrk : ∀ i, IsMKRelinKey 1 b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (ed i) (ef i))
    (hs : ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)) (hr : ∀ i l, |(r i).coeffs l| ≤ (B_r : ℤ))
    (heb : ∀ i k l, |(eb i k).coeffs l| ≤ (B_b : ℤ))
    (hed : ∀ i k l, |(ed i k).coeffs l| ≤ (B_d : ℤ))
    (hef : ∀ i k l, |(ef i k).coeffs l| ≤ (B_f : ℤ))
    (cts₁ cts₂ : Fin Q → MKCiphertext n d q) (m₁ m₂ : Fin Q → Negacyclic (ZMod t) d)
    (v₁ v₂ : Fin Q → Negacyclic ℤ d) (B₁ B₂ : Fin Q → ℕ)
    (hph₁ : ∀ k, (cts₁ k).phase (fun i => castPoly (s i)) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m₁ k) + v₁ k))
    (hph₂ : ∀ k, (cts₂ k).phase (fun i => castPoly (s i)) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m₂ k) + v₂ k))
    (hv₁ : ∀ k l, |(v₁ k).coeffs l| ≤ (B₁ k : ℤ))
    (hv₂ : ∀ k l, |(v₂ k).coeffs l| ≤ (B₂ k : ℤ))
    (hB₁ : ∀ k, 2 * B₁ k < q) (hB₂ : ∀ k, 2 * B₂ k < q)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo
      (mkMultiCombineReal 1 B_sm (fun k => mkBFVMul t b a' rks (cts₁ k) (cts₂ k))
        (fun i => castPoly (s i)) C)
      (mkMultiCombineSim 1 B_sm
        (fun k => castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m₁ k * m₂ k))) C)
      ((∑ k : Fin Q,
        (((d * mkBFVMulNoiseBound n d t q b ℓ B_s B_r B_b B_d B_f (B₁ k) (B₂ k) : ℕ) : ℝ≥0) /
          (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  choose v_out hv_ph hv_bd using fun k =>
    mkBFVMul_phase_and_noise_le hq a a' s r rks eb ed ef hrk hs hr heb hed hef
      (cts₁ k) (cts₂ k) (m₁ k) (m₂ k) (v₁ k) (v₂ k) (hph₁ k) (hph₂ k) (hv₁ k) (hv₂ k)
      (hB₁ k) (hB₂ k)
  exact mkMultiCombine_closeTo_of_ne_univ (B_sm := B_sm) 1
    (fun k => mkBFVMul t b a' rks (cts₁ k) (cts₂ k)) (fun i => castPoly (s i))
    (fun k => castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m₁ k * m₂ k))) v_out
    (fun k => mkBFVMulNoiseBound n d t q b ℓ B_s B_r B_b B_d B_f (B₁ k) (B₂ k))
    (fun k => by simpa only [map_add, Nat.cast_one, one_smul] using hv_ph k) hv_bd C hC

/-- Multi-query single-honest-party partial-decryption simulation for `mkBFVMul`: against `n - 1`
corrupt parties (honest party `h`), `mkMultiPartialReal` is `CloseTo` `mkMultiPartialSim` within
`∑ k, (d * mkBFVMulNoiseBound ...) / (2 * B_sm + 1)`. -/
theorem mkBFVMul_multiPartial_closeTo_singleHonest
    {n d t q ℓ Q b B_s B_r B_b B_d B_f B_sm : ℕ} [NeZero t]
    (hq : q ≤ 2 ^ (ℓ * b)) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (s r : Fin n → Negacyclic ℤ d) (rks : Fin n → MKRelinKey d q ℓ)
    (eb ed ef : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hrk : ∀ i, IsMKRelinKey 1 b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (ed i) (ef i))
    (hs : ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)) (hr : ∀ i l, |(r i).coeffs l| ≤ (B_r : ℤ))
    (heb : ∀ i k l, |(eb i k).coeffs l| ≤ (B_b : ℤ))
    (hed : ∀ i k l, |(ed i k).coeffs l| ≤ (B_d : ℤ))
    (hef : ∀ i k l, |(ef i k).coeffs l| ≤ (B_f : ℤ))
    (cts₁ cts₂ : Fin Q → MKCiphertext n d q) (m₁ m₂ : Fin Q → Negacyclic (ZMod t) d)
    (v₁ v₂ : Fin Q → Negacyclic ℤ d) (B₁ B₂ : Fin Q → ℕ) (h : Fin n)
    (hph₁ : ∀ k, (cts₁ k).phase (fun i => castPoly (s i)) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m₁ k) + v₁ k))
    (hph₂ : ∀ k, (cts₂ k).phase (fun i => castPoly (s i)) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m₂ k) + v₂ k))
    (hv₁ : ∀ k l, |(v₁ k).coeffs l| ≤ (B₁ k : ℤ))
    (hv₂ : ∀ k l, |(v₂ k).coeffs l| ≤ (B₂ k : ℤ))
    (hB₁ : ∀ k, 2 * B₁ k < q) (hB₂ : ∀ k, 2 * B₂ k < q) :
    CloseTo
      (mkMultiPartialReal 1 B_sm (fun k => mkBFVMul t b a' rks (cts₁ k) (cts₂ k)) h
        (fun i => castPoly (s i)))
      (mkMultiPartialSim 1 B_sm (fun k => mkBFVMul t b a' rks (cts₁ k) (cts₂ k))
        (fun k => castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m₁ k * m₂ k))) h
        fun i _ => castPoly (s i))
      ((∑ k : Fin Q,
        (((d * mkBFVMulNoiseBound n d t q b ℓ B_s B_r B_b B_d B_f (B₁ k) (B₂ k) : ℕ) : ℝ≥0) /
          (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  choose v_out hv_ph hv_bd using fun k =>
    mkBFVMul_phase_and_noise_le hq a a' s r rks eb ed ef hrk hs hr heb hed hef
      (cts₁ k) (cts₂ k) (m₁ k) (m₂ k) (v₁ k) (v₂ k) (hph₁ k) (hph₂ k) (hv₁ k) (hv₂ k)
      (hB₁ k) (hB₂ k)
  exact mkMultiPartial_closeTo_singleHonest (B_sm := B_sm) 1
    (fun k => mkBFVMul t b a' rks (cts₁ k) (cts₂ k)) (fun i => castPoly (s i))
    (fun k => castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m₁ k * m₂ k))) v_out
    (fun k => mkBFVMulNoiseBound n d t q b ℓ B_s B_r B_b B_d B_f (B₁ k) (B₂ k)) h
    (fun k => by simpa only [map_add, Nat.cast_one, one_smul] using hv_ph k) hv_bd

/-! ### 6. Concrete Non-Degenerate Witnesses -/

private def witBitVal (x : Bool) : ℤ := if x then 1 else -1

private theorem witExpBound :
    2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) < 1 / 65536 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hpow : (2 : ℝ) ^ 18 < Real.exp 18 := by
    rw [show (18 : ℝ) = (18 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    exact pow_lt_pow_left₀ h2 (by norm_num) (by decide)
  rw [show -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -(18 : ℝ) by norm_num,
    Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos 18) (by norm_num)]
  norm_num at hpow ⊢
  linarith

private theorem witCoinPoly_tail_zero {d : ℕ} :
    ((Probability.PMF.pi fun _ : Fin d => Probability.PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun l => witBitVal (ω l)).toOuterMeasure
        {e | ¬ ∀ l : Fin d, |e.coeffs l| ≤ (1 : ℤ)} ≤ 0 := by
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he => ?_).le
  rw [_root_.PMF.mem_support_map_iff] at he
  obtain ⟨ω, -, rfl⟩ := he
  exact not_not.mpr fun l => by cases h : ω l <;> simp [witBitVal, h]

private theorem witCoinPartyPoly_tail_zero {n d : ℕ} :
    ((Probability.PMF.pi fun _ : Fin n × Fin d => Probability.PMF.uniformOfFintype Bool).map
      fun ω i => Negacyclic.ofCoeffs fun l => witBitVal (ω (i, l))).toOuterMeasure
        {p | ¬ ∀ i l, |(p i).coeffs l| ≤ (1 : ℤ)} ≤ 0 := by
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun p hp => ?_).le
  rw [_root_.PMF.mem_support_map_iff] at hp
  obtain ⟨ω, -, rfl⟩ := hp
  exact not_not.mpr fun i l => by cases h : ω (i, l) <;> simp [witBitVal, h]

private theorem witCoinRkErr_tail_zero {n ℓ d : ℕ} :
    ((Probability.PMF.pi fun _ : (Fin n × Fin ℓ) × Fin d =>
        Probability.PMF.uniformOfFintype Bool).map
      fun ω i k => Negacyclic.ofCoeffs fun l => witBitVal (ω ((i, k), l))).toOuterMeasure
        {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (1 : ℤ)} ≤ 0 := by
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he => ?_).le
  rw [_root_.PMF.mem_support_map_iff] at he
  obtain ⟨ω, -, rfl⟩ := he
  exact not_not.mpr fun i k l => by cases h : ω ((i, k), l) <;> simp [witBitVal, h]

-- Witness 1 (`mkBFVDecryptErrorGame` `< 1` sub-Gaussian & `= 1` shift): `n = 2`, `d = 2`,
-- `t = 3`, `q = 257`, `B_sm = 1`, uniform party secrets, non-constant `m = ![1, 1]`, and fair
-- `±1` coin ciphertext errors (`σ = 1`).
private example :
    let secretLaw := Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod 257) 2)
    let errLaw := (Probability.PMF.pi fun _ : Fin 2 => Probability.PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun l => witBitVal (ω l)
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 1]
    let δm : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 0]
    let e_shift : Negacyclic ℤ 2 := (BFV.delta 257 3 : ℤ) • BFV.plainLift δm
    Game.succProbability (mkBFVDecryptErrorGame 1 (0 : Fin 2) secretLaw errLaw m) < 1 ∧
      Game.succProbability (mkBFVDecryptErrorGame 1 (0 : Fin 2) secretLaw
        (errLaw.map (· + e_shift)) m) = 1 := by
  intro secretLaw errLaw m δm e_shift
  have hle := succProbability_mkBFVDecryptErrorGame_le_of_subgaussian (B_e := 5) (B_sm := 1)
    (0 : Fin 2) secretLaw witBitVal (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m (by decide)
  have hlt : Real.toNNReal ((2 : ℝ) *
      (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
    linarith [witExpBound]
  exact ⟨hle.trans_lt hlt,
    succProbability_mkBFVDecryptErrorGame_shift_eq_one (B_e := 1) (B_sm := 1) (0 : Fin 2)
      secretLaw errLaw m δm (by decide) (by decide) witCoinPoly_tail_zero⟩

-- Witness 2 (`mkBFVAddDecodeErrorGame` `< 1` sub-Gaussian & `= 1` shift): `n = 2` (`p₁ = 0 ≠ 1`),
-- `d = 2`, `t = 3`, `q = 257`, `B_sm = 1`, non-constant `m₁ = ![1, 1]`, `m₂ = ![2, 1]`, and fair
-- `±1` coin errors (`σ = 1`).
private example :
    let secretLaw := Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod 257) 2)
    let errLaw := (Probability.PMF.pi fun _ : Fin 2 => Probability.PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun l => witBitVal (ω l)
    let m₁ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 1]
    let m₂ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    let δm : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 0]
    let e_shift : Negacyclic ℤ 2 := (BFV.delta 257 3 : ℤ) • BFV.plainLift δm
    Game.succProbability (mkBFVAddDecodeErrorGame 1 (0 : Fin 2) 1 secretLaw errLaw errLaw m₁ m₂)
        < 1 ∧
      Game.succProbability (mkBFVAddDecodeErrorGame 1 (0 : Fin 2) 1 secretLaw
        (errLaw.map (· + e_shift)) errLaw m₁ m₂) = 1 := by
  intro secretLaw errLaw m₁ m₂ δm e_shift
  have hle := succProbability_mkBFVAddDecodeErrorGame_le_of_subgaussian (B₁ := 5) (B₂ := 5)
    (B_sm := 1) (0 : Fin 2) 1 secretLaw
    witBitVal (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witBitVal (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m₁ m₂ (by decide)
  have hlt : Real.toNNReal ((2 : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal ((2 : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
    linarith [witExpBound]
  exact ⟨hle.trans_lt hlt,
    succProbability_mkBFVAddDecodeErrorGame_shift_eq_one (B₁ := 1) (B₂ := 1) (B_sm := 1)
      (0 : Fin 2) 1 secretLaw errLaw errLaw m₁ m₂ δm (by decide) (by decide)
      witCoinPoly_tail_zero witCoinPoly_tail_zero⟩

-- Witness 3 (`mkBFVMulDecodeErrorGame` `< 1` sub-Gaussian & `= 1` shift): `n = 2` (`p₁ = 0 ≠ 1`),
-- `d = 2`, `t = 3`, `b = 8`, `ℓ = 4`, `q = 2 ^ 27`, `B_sm = 1`, non-constant `m₁ = ![1, 1]`,
-- `m₂ = ![2, 1]`, and fair `±1` coin secrets/randomness/errors (`σ = 1`).
private example :
    let q := 134217728
    let sLaw := (Probability.PMF.pi fun _ : Fin 2 × Fin 2 =>
      Probability.PMF.uniformOfFintype Bool).map fun ω i =>
        Negacyclic.ofCoeffs fun l => witBitVal (ω (i, l))
    let eLaw := (Probability.PMF.pi fun _ : Fin 2 =>
      Probability.PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun l => witBitVal (ω l)
    let kLaw := (Probability.PMF.pi fun _ : (Fin 2 × Fin 4) × Fin 2 =>
      Probability.PMF.uniformOfFintype Bool).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => witBitVal (ω ((i, k), l))
    let m₁ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 1]
    let m₂ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    let δm : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 0]
    let e_shift : Negacyclic ℤ 2 := (BFV.delta q 3 : ℤ) • BFV.plainLift δm
    Game.succProbability (mkBFVMulDecodeErrorGame q 8 1 (0 : Fin 2) 1 sLaw sLaw eLaw eLaw kLaw
        kLaw kLaw m₁ m₂) < 1 ∧
      Game.succProbability (mkBFVMulDecodeErrorGame q 8 1 (0 : Fin 2) 1 sLaw sLaw
        (eLaw.map (· + e_shift)) eLaw kLaw kLaw kLaw m₁ m₂) = 1 := by
  intro q sLaw eLaw kLaw m₁ m₂ δm e_shift
  have hle := succProbability_mkBFVMulDecodeErrorGame_le_of_subgaussian (q := q) (b := 8) (ℓ := 4)
    (B_s := 5) (B_r := 5) (B_b := 5) (B_d := 5) (B_f := 5) (B₁ := 5) (B₂ := 5) (B_sm := 1)
    (by decide) (0 : Fin 2) 1
    witBitVal _ 1 (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witBitVal _ 1 (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witBitVal _ 1 (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witBitVal _ 1 (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witBitVal _ 1 (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witBitVal _ 1 (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witBitVal _ 1 (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m₁ m₂ (by decide)
  have hlt :
      Real.toNNReal ((2 * 2 : ℝ) *
          (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
      + Real.toNNReal ((2 * 2 : ℝ) *
          (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
      + Real.toNNReal ((2 : ℝ) *
          (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
      + Real.toNNReal ((2 : ℝ) *
          (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
      + Real.toNNReal ((2 * 4 * 2 : ℝ) *
          (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
      + Real.toNNReal ((2 * 4 * 2 : ℝ) *
          (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
      + Real.toNNReal ((2 * 4 * 2 : ℝ) *
          (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    simp only [NNReal.coe_add]
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    linarith [witExpBound]
  have hδm : δm * m₂ ≠ 0 := by decide
  exact ⟨hle.trans_lt hlt,
    succProbability_mkBFVMulDecodeErrorGame_shift_eq_one (q := q) (b := 8) (ℓ := 4)
      (B_s := 1) (B_r := 1) (B_b := 1) (B_d := 1) (B_f := 1) (B₁ := 1) (B₂ := 1) (B_sm := 1)
      (by decide) (0 : Fin 2) 1 sLaw sLaw eLaw eLaw kLaw kLaw kLaw m₁ m₂ δm hδm (by decide)
      witCoinPartyPoly_tail_zero witCoinPartyPoly_tail_zero witCoinPoly_tail_zero
      witCoinPoly_tail_zero witCoinRkErr_tail_zero witCoinRkErr_tail_zero witCoinRkErr_tail_zero⟩

-- Witness 4 (`Q = 2` smudging simulation `< 1` for `mkBFVAdd` and `mkBFVMul`): `n = 2`, `d = 2`,
-- `t = 3`, `b = 4`, `ℓ = 4`, `q = 65536`, `C = {0}` (honest party `1`), `B_sm = 10000`, distinct
-- nonzero secrets `s 0 ≠ s 1`, nonzero CRS `(a, a')`, and non-constant plaintexts across both
-- queries (`9956 / 20001 < 1`).
private example :
    let q := 65536
    let s : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, -1], Negacyclic.ofCoeffs ![1, 0]]
    let r : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![-1, 1], Negacyclic.ofCoeffs ![0, 1]]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let a : Fin 4 → Negacyclic (ZMod q) 2 := fun k => Negacyclic.ofCoeffs ![(k.val + 1 : ℕ), 2]
    let a' : Fin 4 → Negacyclic (ZMod q) 2 := fun k => Negacyclic.ofCoeffs ![3, (k.val + 1 : ℕ)]
    let rks : Fin 2 → MKRelinKey 2 q 4 := fun i =>
      { bVec := fun k => ((kskEncrypt 4 (castPoly (s i)) 0 a (fun _ => e)).entries k).body
        dVec := fun k =>
          ((kskEncrypt 4 (castPoly (r i)) (castPoly (s i)) a (fun _ => e)).entries k).body
        fVec := fun k =>
          ((kskEncrypt 4 (castPoly (s i)) (castPoly (r i)) a' (fun _ => e)).entries k).body }
    let m₁ : Fin 2 → Negacyclic (ZMod 3) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![2, 0]]
    let m₂ : Fin 2 → Negacyclic (ZMod 3) 2 :=
      ![Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![1, 1]]
    let cts₁ : Fin 2 → MKCiphertext 2 2 q := fun k =>
      MKCiphertext.ofSingle 0 (BFV.encrypt 3 (castPoly (s 0)) (a k.castSucc.castSucc) e (m₁ k))
    let cts₂ : Fin 2 → MKCiphertext 2 2 q := fun k =>
      MKCiphertext.ofSingle 1 (BFV.encrypt 3 (castPoly (s 1)) (a' k.castSucc.castSucc) e (m₂ k))
    let C : Finset (Fin 2) := {0}
    let epsMul : ℝ≥0 := ∑ _k : Fin 2,
      (((2 * mkBFVMulNoiseBound 2 2 3 q 4 4 1 1 1 1 1 1 1 : ℕ) : ℝ≥0) /
        (2 * 10000 + 1 : ℝ≥0) : ℝ≥0)
    let epsAdd : ℝ≥0 := ∑ _k : Fin 2, (((2 * (1 + 1 + q % 3) : ℕ) : ℝ≥0) / (2 * 10000 + 1 : ℝ≥0))
    epsMul < 1 ∧
      CloseTo
        (mkMultiCombineReal 1 10000 (fun k => (cts₁ k).add (cts₂ k)) (fun i => castPoly (s i)) C)
        (mkMultiCombineSim 1 10000
          (fun k => castPoly ((BFV.delta q 3 : ℤ) • BFV.plainLift (m₁ k + m₂ k))) C) epsAdd ∧
      CloseTo
        (mkMultiCombineReal 1 10000 (fun k => mkBFVMul 3 4 a' rks (cts₁ k) (cts₂ k))
          (fun i => castPoly (s i)) C)
        (mkMultiCombineSim 1 10000
          (fun k => castPoly ((BFV.delta q 3 : ℤ) • BFV.plainLift (m₁ k * m₂ k))) C) epsMul ∧
      CloseTo
        (mkMultiPartialReal 1 10000 (fun k => mkBFVMul 3 4 a' rks (cts₁ k) (cts₂ k)) 1
          (fun i => castPoly (s i)))
        (mkMultiPartialSim 1 10000 (fun k => mkBFVMul 3 4 a' rks (cts₁ k) (cts₂ k))
          (fun k => castPoly ((BFV.delta q 3 : ℤ) • BFV.plainLift (m₁ k * m₂ k))) 1
          fun i _ => castPoly (s i)) epsMul := by
  intro q s r e a a' rks m₁ m₂ cts₁ cts₂ C epsMul epsAdd
  have hs : ∀ i l, |(s i).coeffs l| ≤ (1 : ℕ) :=
    fun i l => by fin_cases i <;> fin_cases l <;> decide
  have hr : ∀ i l, |(r i).coeffs l| ≤ (1 : ℕ) :=
    fun i l => by fin_cases i <;> fin_cases l <;> decide
  have he : ∀ l, |e.coeffs l| ≤ (1 : ℕ) := fun l => by fin_cases l <;> decide
  have hrk : ∀ i, IsMKRelinKey 1 4 a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (fun _ => e) (fun _ => e) (fun _ => e) := fun i =>
    isMKRelinKey_of_kskEncrypt 4 a a' (castPoly (s i)) (castPoly (r i)) _ _ _
  have hph₁ : ∀ k, (cts₁ k).phase (fun i => castPoly (s i)) =
      castPoly ((BFV.delta q 3 : ℤ) • BFV.plainLift (m₁ k) + e) :=
    fun _ => by simp [cts₁, MKCiphertext.phase_ofSingle, BFV.phase_encrypt]
  have hph₂ : ∀ k, (cts₂ k).phase (fun i => castPoly (s i)) =
      castPoly ((BFV.delta q 3 : ℤ) • BFV.plainLift (m₂ k) + e) :=
    fun _ => by simp [cts₂, MKCiphertext.phase_ofSingle, BFV.phase_encrypt]
  refine ⟨by norm_num [epsMul, q, mkBFVMulNoiseBound, mkBFVTensorNoiseBound, mkRelinNoiseBound],
    mkBFVAdd_multiCombine_closeTo_of_ne_univ (B₁ := fun _ => 1) (B₂ := fun _ => 1)
      (fun i => castPoly (s i)) cts₁ cts₂ m₁ m₂ (fun _ => e) (fun _ => e) hph₁ hph₂
      (fun _ => he) (fun _ => he) C (by decide),
    mkBFVMul_multiCombine_closeTo_of_ne_univ (B₁ := fun _ => 1) (B₂ := fun _ => 1) (by decide)
      a a' s r rks _ _ _ hrk hs hr (fun _ _ => he) (fun _ _ => he) (fun _ _ => he) cts₁ cts₂
      m₁ m₂ (fun _ => e) (fun _ => e) hph₁ hph₂ (fun _ => he) (fun _ => he) (fun _ => by decide)
      (fun _ => by decide) C (by decide),
    mkBFVMul_multiPartial_closeTo_singleHonest (B₁ := fun _ => 1) (B₂ := fun _ => 1) (by decide)
      a a' s r rks _ _ _ hrk hs hr (fun _ _ => he) (fun _ _ => he) (fun _ _ => he) cts₁ cts₂
      m₁ m₂ (fun _ => e) (fun _ => e) 1 hph₁ hph₂ (fun _ => he) (fun _ => he) (fun _ => by decide)
      (fun _ => by decide)⟩

end Cslib.Crypto.RLWE.MultiKey
