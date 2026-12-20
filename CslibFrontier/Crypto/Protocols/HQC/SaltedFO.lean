/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.HQC.INDCPA
public import CslibFrontier.Crypto.Primitives.HQC.Correctness
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Salted.Correctness
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight
import CslibFrontier.Crypto.Primitives.HQC.QROMINDCCA
import CslibFrontier.Crypto.Protocols.PKE.ExplicitCoin.Correctness
import Mathlib.Tactic.NormNum

/-!
# Concrete Finite Salted-FO Bridge Steps for Ideal HQC-PKE

This module records **concrete finite, uncertified bridge steps** connecting the ideal
expanded-value HQC-PKE core (`CslibFrontier.Crypto.Primitives.HQC`) to two distinct salted
Fujisaki--Okamoto interfaces:

1. **Classical salted-FO `CORR` hop (`hqcSaltedCORRScheme`, `hqcSaltedCORR_advantage_le`,
   `hqcSaltedCORR_advantage_eq_zero_of_weight_bound`)**:
   instantiates `FujisakiOkamoto.Salted.Scheme`
   (`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Salted.Correctness`) with
   `HQC.toExplicitCoinPKE P encode decode` and `HQC.pkeDeltaCorrect_fullNoiseFailureProbability`,
   bounding the post-seed-guessing real-to-keyless decapsulation hop by
   `(qRO + qD) * pkeFullNoiseFailureProbability P` (and `0` under `2 * ω * ωᵣ + ωₑ ≤ Δ`).
2. **Plain `FO-notbot` QROM bridge over salted explicit-coin HQC-PKE (`hqcSaltedPKE`,
   `hqcSaltedFOQromScheme`, `hqcSaltedFO_qrom_advantage_le_semiclassical`,
   `hqcSaltedFO_qrom_advantage_le_semiclassical_zero_dfr`)**:
   pairs each plaintext `m : PKEMessage P` with a public salt `salt : Salt` carried verbatim in
   `Salted.Ciphertext`, proves exact preservation of `msgFailProb`, `keyPairMaxFailProb`, and
   `DeltaCorrect`, and applies `FujisakiOkamoto.QROM.advantage_foQrom_le_semiclassical`.
3. **Same-salt `TwoStage` approximation bridge steps
   (`foQromFindProb_hqcSalted_le_cpaAdvantage_of_approx`,
   `foQromFindProb_hqcSalted_le_dqcsd_of_approx`,
   `hqcSaltedFO_qrom_advantage_le_dqcsd_of_approx`)**:
   instantiates `FujisakiOkamoto.QROM.foQromFindProb_prod_le_cpaAdvantage_of_approx` (holding
   `salt` fixed across real and fake challenge plaintexts so the plaintext fiber retains
   `4 * q / 2^(P.k)` fake-hitting probability) and composes with
   `HQC.cpaAdvantage_toExplicitCoinPKE_idealCore_le` for any caller-supplied `TwoStage`
   approximator `B`.

## Scope and model notes

* **Scheme divergence between `hqcSaltedCORRScheme`, `hqcSaltedFOQromScheme`, and `[HQC2026]`'s
  `FO^⊥_salted`**:
  - `hqcSaltedCORRScheme` models `FujisakiOkamoto.Salted.Scheme`, with a fused `(key, coins)`
    oracle `G(jointPrefix pk, m, salt)` and a separate implicit-rejection oracle
    `J(rejectionPrefix pk, σ, ct)`.
  - `hqcSaltedFOQromScheme` instantiates plain `FujisakiOkamoto.Scheme` over `hqcSaltedPKE` with
    product plaintext `PKEMessage P × Salt`. Consequently it (a) queries two unprefixed oracles
    `G(m, salt)` and `H((m, salt), (c_pke, salt))` with no `H(ek)` prefix and no separate `J`, and
    (b) samples the implicit-rejection secret `dk.fallback` from
    `S.sampleMsg = ProbComp.uniform (PKEMessage P × Salt)`, giving fallback entropy `2^k * |Salt|`
    and the term `4 * q / √(2^k * |Salt|)`, whereas `[HQC2026]`'s `FO^⊥_salted` uses a `k`-bit
    rejection secret `σ`.
* **Uncertified concrete finite steps (tracking `#5279`, `#5280`, `#5293`)**: every theorem here is
  an exact concrete finite inequality over the idealized expanded-value HQC-PKE core without
  seed/XOF expansion, biased production sampling, registered native-quantum hardness assumptions
  (`NativeQuantumTwoDQCSDP*` / `NativeQuantumThreeDQCSDPT*`), or PPT / quantum-circuit resource
  certificates. In `foQromFindProb_hqcSalted_le_*_of_approx` and
  `hqcSaltedFO_qrom_advantage_le_dqcsd_of_approx`, the `TwoStage` approximator `B` is
  caller-supplied under explicit approximation hypotheses `(hchoose, hlo, hhi)`.

## Main definitions

* `Cslib.Crypto.Protocols.HQC.hqcSaltedPKE`: salted explicit-coin HQC-PKE over
  `PKEMessage P × Salt`.
* `Cslib.Crypto.Protocols.HQC.hqcSaltedCORRScheme`: `FujisakiOkamoto.Salted.Scheme` instantiation.
* `Cslib.Crypto.Protocols.HQC.hqcSaltedFOQromScheme`: plain `FO-notbot` `Scheme` over
  `hqcSaltedPKE` (see scheme divergence note above).

## Main results

* `Cslib.Crypto.Protocols.HQC.deltaCorrect_hqcSaltedPKE`,
  `.deltaCorrect_hqcSaltedPKE_zero`: exact `DeltaCorrect` preservation for `hqcSaltedPKE`.
* `Cslib.Crypto.Protocols.HQC.hqcSaltedCORR_advantage_le`,
  `.hqcSaltedCORR_advantage_eq_zero_of_weight_bound`: concrete salted-FO `CORR` hop bounds.
* `Cslib.Crypto.Protocols.HQC.hqcSaltedFO_qrom_advantage_le_semiclassical`,
  `.hqcSaltedFO_qrom_advantage_le_semiclassical_zero_dfr`: concrete finite QROM `FO-notbot`
  bridge steps over `hqcSaltedFOQromScheme`.
* `Cslib.Crypto.Protocols.HQC.foQromFindProb_hqcSalted_le_cpaAdvantage_of_approx`,
  `.foQromFindProb_hqcSalted_le_dqcsd_of_approx`,
  `.hqcSaltedFO_qrom_advantage_le_dqcsd_of_approx`: concrete finite same-salt approximation bridge
  steps for caller-supplied `TwoStage` `B`.

## References

* After [HQC specification, version 5.1][HQC2026], §6.2.2–§6.3, Theorems 6.3–6.4, Equation (14).
* After [L. Glabush, K. Hövelmanns, D. Stebila, *Tight Multi-challenge Security Reductions for Key
  Encapsulation Mechanisms*][GlabushHoevelmannsStebila2025], Theorem 11, Figure 11.
* After [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], §§3.1–3.2.2.
* After [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019.
-/

public section

namespace Cslib.Crypto.Protocols.HQC

open Finset BitString Probability Quantum Cslib.Crypto Cslib.Crypto.HQC
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Crypto.Protocols.FujisakiOkamoto.QROM Cslib.Crypto.QROM
open scoped BigOperators NNReal Cslib.Crypto.HQC.FiniteInstances

/-! ### 1. Salted explicit-coin HQC-PKE and exact `δ`-correctness preservation -/

/-- Salted explicit-coin HQC-PKE: pairs each plaintext `m : PKEMessage P` with a public salt
`salt : Salt`, appends `salt` verbatim to the PKE ciphertext (`Salted.Ciphertext`), and preserves
`salt` through decryption. -/
@[expose] noncomputable def hqcSaltedPKE (P : PKEParams) (Salt : Type)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P) :
    ExplicitCoinPKE (PKEPublicKey P) (PKESecretKey P) (PKEMessage P × Salt) (PKECoins P)
      (Salted.Ciphertext (PKECiphertext P) Salt) where
  keyGen := pkeKeyGen P
  sampleCoins := pkeSampleCoins P
  encDet pk ms coins := ⟨pkeEncrypt P encode pk ms.1 coins, ms.2⟩
  dec sk ct := some (pkeDecrypt P decode sk ct.pke, ct.salt)

/-- Carrying an unencrypted public salt does not change the per-message decryption-failure
probability of ideal HQC-PKE. -/
@[simp, scoped grind =]
theorem msgFailProb_hqcSaltedPKE (P : PKEParams) (Salt : Type)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (pk : PKEPublicKey P) (sk : PKESecretKey P) (m : PKEMessage P) (salt : Salt) :
    (hqcSaltedPKE P Salt encode decode).msgFailProb pk sk (m, salt) =
      (toExplicitCoinPKE P encode decode).msgFailProb pk sk m := by
  simp only [ExplicitCoinPKE.msgFailProb, hqcSaltedPKE, toExplicitCoinPKE]
  congr 2
  ext coins
  simp only [Set.mem_ofPred_eq, ne_eq, Option.some.injEq, Prod.mk.injEq, and_true]

/-- Carrying an unencrypted public salt preserves the worst-message decryption-failure probability
for every key pair `(pk, sk)`. -/
@[simp, scoped grind =]
theorem keyPairMaxFailProb_hqcSaltedPKE (P : PKEParams) (Salt : Type) [Fintype Salt] [Nonempty Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (pk : PKEPublicKey P) (sk : PKESecretKey P) :
    (hqcSaltedPKE P Salt encode decode).keyPairMaxFailProb pk sk =
      (toExplicitCoinPKE P encode decode).keyPairMaxFailProb pk sk := by
  apply le_antisymm
  · refine ExplicitCoinPKE.keyPairMaxFailProb_le_of_msgFailProb_le _ pk sk _ fun ms => ?_
    rw [msgFailProb_hqcSaltedPKE]
    exact Finset.le_sup' (fun m => (toExplicitCoinPKE P encode decode).msgFailProb pk sk m)
      (Finset.mem_univ ms.1)
  · obtain ⟨s₀⟩ := ‹Nonempty Salt›
    refine ExplicitCoinPKE.keyPairMaxFailProb_le_of_msgFailProb_le _ pk sk _ fun m => ?_
    rw [← msgFailProb_hqcSaltedPKE P Salt encode decode pk sk m s₀]
    exact Finset.le_sup' (fun ms => (hqcSaltedPKE P Salt encode decode).msgFailProb pk sk ms)
      (Finset.mem_univ (m, s₀))

/-- Concrete `δ`-correctness of `hqcSaltedPKE`: for any decoder satisfying `DecoderCorrects`,
`hqcSaltedPKE P Salt encode decode` is `pkeFullNoiseFailureProbability P`-correct. -/
theorem deltaCorrect_hqcSaltedPKE (P : PKEParams) (Salt : Type) [Fintype Salt] [Nonempty Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode) :
    (hqcSaltedPKE P Salt encode decode).DeltaCorrect (pkeFullNoiseFailureProbability P) := by
  have h := pkeDeltaCorrect_fullNoiseFailureProbability P encode decode hcorrect
  have hkg : (hqcSaltedPKE P Salt encode decode).keyGen =
      (toExplicitCoinPKE P encode decode).keyGen := rfl
  unfold ExplicitCoinPKE.DeltaCorrect at h ⊢
  simpa only [hkg, keyPairMaxFailProb_hqcSaltedPKE] using h

/-- Zero-DFR (`δ = 0`) correctness of `hqcSaltedPKE` whenever `2 * ω * ωᵣ + ωₑ ≤ Δ`. -/
theorem deltaCorrect_hqcSaltedPKE_zero (P : PKEParams) (Salt : Type) [Fintype Salt] [Nonempty Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    (hΔ : 2 * P.omega * P.omegaR + P.omegaE ≤ P.delta) :
    (hqcSaltedPKE P Salt encode decode).DeltaCorrect 0 := by
  have h := pkeDeltaCorrect_zero_of_weight_bound P encode decode hcorrect hΔ
  have hkg : (hqcSaltedPKE P Salt encode decode).keyGen =
      (toExplicitCoinPKE P encode decode).keyGen := rfl
  unfold ExplicitCoinPKE.DeltaCorrect at h ⊢
  simpa only [hkg, keyPairMaxFailProb_hqcSaltedPKE] using h

/-! ### 2. Classical salted-FO `CORR` hop via `FujisakiOkamoto.Salted.Correctness` -/

/-- `FujisakiOkamoto.Salted.Scheme` instantiated with the ideal expanded HQC-PKE core, uniform
session keys `K`, and explicit joint/rejection prefix and fallback-seed projections. Uses the
fused `(key, coins)` oracle `G(jointPrefix pk, m, salt)` and separate rejection oracle
`J(rejectionPrefix pk, σ, ct)` (distinct from `hqcSaltedFOQromScheme` below). -/
@[expose] noncomputable def hqcSaltedCORRScheme (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    {JointPrefix Salt RejectPrefix Sigma K : Type} [Fintype K] [Nonempty K]
    (jointPrefix : PKEPublicKey P → JointPrefix)
    (rejectionPrefix : PKEPublicKey P → RejectPrefix)
    (rejectionSecret : PKESecretKey P → Sigma) :
    Salted.Scheme (PKEPublicKey P) (PKESecretKey P) (PKEMessage P) (PKECoins P)
      (PKECiphertext P) JointPrefix Salt RejectPrefix Sigma K where
  pke := toExplicitCoinPKE P encode decode
  sampleKey := ProbComp.uniform K
  jointPrefix := jointPrefix
  rejectionPrefix := rejectionPrefix
  rejectionSecret := rejectionSecret

/-- Concrete post-seed-guessing classical salted-FO `CORR` hop for ideal HQC-PKE (after
[HQC2026], Theorem 6.4, and [GlabushHoevelmannsStebila2025], Theorem 11): the real
decrypt/re-encrypt handler and the keyless patched-cache handler differ by at most
`(qRO + qD) * pkeFullNoiseFailureProbability P`. -/
theorem hqcSaltedCORR_advantage_le (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    {JointPrefix Salt RejectPrefix Sigma K : Type}
    [Finite JointPrefix] [Finite Salt] [Finite RejectPrefix] [Finite Sigma]
    [Fintype K] [Nonempty K]
    [DecidableEq JointPrefix] [DecidableEq Salt] [DecidableEq RejectPrefix] [DecidableEq Sigma]
    (jointPrefix : PKEPublicKey P → JointPrefix)
    (rejectionPrefix : PKEPublicKey P → RejectPrefix)
    (rejectionSecret : PKESecretKey P → Sigma)
    (challengeSetup : PKEPublicKey P → ProbComp (Salted.Ciphertext (PKECiphertext P) Salt × K))
    (A : Salted.RandomizedAdversary (PKEPublicKey P) JointPrefix (PKEMessage P) Salt
      RejectPrefix Sigma (PKECiphertext P) K (PKECoins P))
    {qRO qD : ℕ} (hbounds : A.QueryBounded qRO qD) :
    let S := hqcSaltedCORRScheme P encode decode jointPrefix rejectionPrefix rejectionSecret
    (Game.advantage
      (S.randomizedRealHandlerGame challengeSetup A)
      (S.randomizedSimHandlerGame challengeSetup A) : ℝ) ≤
      ((qRO + qD : ℕ) : ℝ) * pkeFullNoiseFailureProbability P :=
  Salted.Scheme.advantage_randomizedRealHandler_simHandler_le
    (hqcSaltedCORRScheme P encode decode jointPrefix rejectionPrefix rejectionSecret)
    challengeSetup A hbounds
    (pkeDeltaCorrect_fullNoiseFailureProbability P encode decode hcorrect)

/-- Zero-DFR classical salted-FO `CORR` hop for ideal HQC-PKE: when `2 * ω * ωᵣ + ωₑ ≤ Δ`, the
real and keyless salted-FO handlers have `Game.advantage = 0`. -/
theorem hqcSaltedCORR_advantage_eq_zero_of_weight_bound (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    (hΔ : 2 * P.omega * P.omegaR + P.omegaE ≤ P.delta)
    {JointPrefix Salt RejectPrefix Sigma K : Type}
    [Finite JointPrefix] [Finite Salt] [Finite RejectPrefix] [Finite Sigma]
    [Fintype K] [Nonempty K]
    [DecidableEq JointPrefix] [DecidableEq Salt] [DecidableEq RejectPrefix] [DecidableEq Sigma]
    (jointPrefix : PKEPublicKey P → JointPrefix)
    (rejectionPrefix : PKEPublicKey P → RejectPrefix)
    (rejectionSecret : PKESecretKey P → Sigma)
    (challengeSetup : PKEPublicKey P → ProbComp (Salted.Ciphertext (PKECiphertext P) Salt × K))
    (A : Salted.RandomizedAdversary (PKEPublicKey P) JointPrefix (PKEMessage P) Salt
      RejectPrefix Sigma (PKECiphertext P) K (PKECoins P))
    {qRO qD : ℕ} (hbounds : A.QueryBounded qRO qD) :
    let S := hqcSaltedCORRScheme P encode decode jointPrefix rejectionPrefix rejectionSecret
    Game.advantage
      (S.randomizedRealHandlerGame challengeSetup A)
      (S.randomizedSimHandlerGame challengeSetup A) = 0 := by
  intro S
  have hle : (Game.advantage
      (S.randomizedRealHandlerGame challengeSetup A)
      (S.randomizedSimHandlerGame challengeSetup A) : ℝ) ≤ 0 := by
    simpa only [mul_zero] using Salted.Scheme.advantage_randomizedRealHandler_simHandler_le
      S challengeSetup A hbounds (pkeDeltaCorrect_zero_of_weight_bound P encode decode hcorrect hΔ)
  exact NNReal.coe_eq_zero.mp (le_antisymm hle (NNReal.coe_nonneg _))

/-! ### 3. Concrete finite QROM `FO-notbot` and same-salt approximation bridge steps -/

/-- Plain `FujisakiOkamoto.Scheme` (`FO-notbot`) over `hqcSaltedPKE` with uniform product plaintext
`(m, salt) ← PKEMessage P × Salt` and uniform shared keys `K`.

**Deviation from `hqcSaltedCORRScheme` and `[HQC2026]`'s `FO^⊥_salted`**: this scheme queries two
unprefixed random oracles `G(m, salt)` and `H((m, salt), (c_pke, salt))` (no `H(ek)` prefix and no
separate rejection oracle `J`) and draws `dk.fallback` from `PKEMessage P × Salt` (entropy
`2^k * |Salt|` instead of `2^k`). -/
@[expose] noncomputable def hqcSaltedFOQromScheme (P : PKEParams) (Salt : Type)
    [Fintype Salt] [Nonempty Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (K : Type) [Fintype K] [Nonempty K] :
    FujisakiOkamoto.Scheme (PKEPublicKey P) (PKESecretKey P) (PKEMessage P × Salt)
      (PKECoins P) (Salted.Ciphertext (PKECiphertext P) Salt) K where
  pke := hqcSaltedPKE P Salt encode decode
  sampleMsg := ProbComp.uniform (PKEMessage P × Salt)
  sampleKey := ProbComp.uniform K

/-- Concrete finite QROM `FO-notbot` bridge step for `hqcSaltedFOQromScheme` (uncertified
query-complexity step over the ideal expanded HQC-PKE core; tracking `#5279`, `#5280`, `#5293`).
Because `hqcSaltedFOQromScheme` draws its fallback secret from `PKEMessage P × Salt` (rather than
a `k`-bit `σ` as in `[HQC2026]`'s `FO^⊥_salted`), the fallback-decoupling denominator is
`√(2^k * |Salt|)`. -/
theorem hqcSaltedFO_qrom_advantage_le_semiclassical (P : PKEParams) (Salt : Type)
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P × Salt)
      (Salted.Ciphertext (PKECiphertext P) Salt) V W K) :
    let S := hqcSaltedFOQromScheme P Salt encode decode K
    (Game.advantage (foQromRealGame S step A) (foQromIdealGame S step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (((2 : ℝ) ^ P.k) * (Fintype.card Salt : ℝ)) +
        8 * (A.queryBound : ℝ) * Real.sqrt (pkeFullNoiseFailureProbability P) +
        2 * Real.sqrt ((A.queryBound : ℝ) * foQromFindProb S step A) := by
  intro S
  have hbound := advantage_foQrom_le_semiclassical S
    (by simp only [S, hqcSaltedFOQromScheme, ProbComp.eval_uniform])
    (deltaCorrect_hqcSaltedPKE P Salt encode decode hcorrect) step A
  simpa only [Fintype.card_prod, PKEMessage, BitString, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hbound

/-- Zero-DFR specialization of `hqcSaltedFO_qrom_advantage_le_semiclassical` when
`2 * ω * ωᵣ + ωₑ ≤ Δ`. -/
theorem hqcSaltedFO_qrom_advantage_le_semiclassical_zero_dfr (P : PKEParams) (Salt : Type)
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    (hΔ : 2 * P.omega * P.omegaR + P.omegaE ≤ P.delta)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P × Salt)
      (Salted.Ciphertext (PKECiphertext P) Salt) V W K) :
    let S := hqcSaltedFOQromScheme P Salt encode decode K
    (Game.advantage (foQromRealGame S step A) (foQromIdealGame S step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (((2 : ℝ) ^ P.k) * (Fintype.card Salt : ℝ)) +
        2 * Real.sqrt ((A.queryBound : ℝ) * foQromFindProb S step A) := by
  intro S
  have hbound := advantage_foQrom_le_semiclassical S
    (by simp only [S, hqcSaltedFOQromScheme, ProbComp.eval_uniform])
    (deltaCorrect_hqcSaltedPKE_zero P Salt encode decode hcorrect hΔ) step A
  simpa only [Fintype.card_prod, PKEMessage, BitString, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_zero, mul_zero,
    add_zero] using hbound

/-- Concrete finite same-salt `TwoStage` IND-CPA approximation bridge step (uncertified,
caller-supplied `B`; tracking `#5279`, `#5280`, `#5293`): instantiates
`FujisakiOkamoto.QROM.foQromFindProb_prod_le_cpaAdvantage_of_approx` for `hqcSaltedFOQromScheme`
over `toExplicitCoinPKE P encode decode`, given any caller-supplied `TwoStage` approximator `B`
satisfying `(hchoose, hlo, hhi)`. -/
theorem foQromFindProb_hqcSalted_le_cpaAdvantage_of_approx (P : PKEParams) (Salt : Type)
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P × Salt)
      (Salted.Ciphertext (PKECiphertext P) Salt) V W K)
    (B : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P)) (PKECiphertext P) Bool
      (PKEPublicKey P × PKEMessage P × Salt))
    (ε : ℝ)
    (hchoose : ∀ pk, B.choose pk = do
      let m0 ← ProbComp.uniform (PKEMessage P)
      let m1 ← ProbComp.uniform (PKEMessage P)
      let salt ← ProbComp.uniform Salt
      return (⟨m0, m1⟩, (pk, m1, salt)))
    (hlo : ∀ pk m1 salt cStar,
      foQromKeylessFindProbAt (hqcSaltedFOQromScheme P Salt encode decode K) step A pk (m1, salt)
        ⟨cStar, salt⟩ - ε ≤
        Pr[B.guess (pk, m1, salt) cStar])
    (hhi : ∀ pk m1 salt cStar,
      Pr[B.guess (pk, m1, salt) cStar] ≤
        foQromKeylessFindProbAt (hqcSaltedFOQromScheme P Salt encode decode K) step A pk (m1, salt)
          ⟨cStar, salt⟩) :
    foQromFindProb (hqcSaltedFOQromScheme P Salt encode decode K) step A ≤
      (Experiment.advantage
          ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment (fun _ _ _ => true) B false)
          ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment (fun _ _ _ => true) B true) :
            ℝ) +
        4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.k) + ε := by
  have h := foQromFindProb_prod_le_cpaAdvantage_of_approx
    (hqcSaltedFOQromScheme P Salt encode decode K) (toExplicitCoinPKE P encode decode)
    Salted.Ciphertext.mk rfl rfl (fun _ _ _ _ => rfl)
    (by simp only [hqcSaltedFOQromScheme, ProbComp.eval_uniform]) step A B ε hchoose hlo hhi
  simpa only [PKEMessage, BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] using h

/-- Concrete finite same-salt `2-DQCSD-P` / `3-DQCSD-PT` approximation bridge step for
`foQromFindProb` (uncertified, caller-supplied `TwoStage` `B` under `(hchoose, hlo, hhi)`;
tracking `#5279`, `#5280`, `#5293`): composes `foQromFindProb_hqcSalted_le_cpaAdvantage_of_approx`
with `HQC.cpaAdvantage_toExplicitCoinPKE_idealCore_le` under `P.omegaE = P.omegaR`. No registered
native-quantum hardness assumption or PPT/quantum-circuit certificate is invoked. -/
theorem foQromFindProb_hqcSalted_le_dqcsd_of_approx (P : PKEParams) [NeZero P.n] (Salt : Type)
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hweight : P.omegaE = P.omegaR)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P × Salt)
      (Salted.Ciphertext (PKECiphertext P) Salt) V W K)
    (B : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P)) (PKECiphertext P) Bool
      (PKEPublicKey P × PKEMessage P × Salt))
    (ε : ℝ)
    (hchoose : ∀ pk, B.choose pk = do
      let m0 ← ProbComp.uniform (PKEMessage P)
      let m1 ← ProbComp.uniform (PKEMessage P)
      let salt ← ProbComp.uniform Salt
      return (⟨m0, m1⟩, (pk, m1, salt)))
    (hlo : ∀ pk m1 salt cStar,
      foQromKeylessFindProbAt (hqcSaltedFOQromScheme P Salt encode decode K) step A pk (m1, salt)
        ⟨cStar, salt⟩ - ε ≤
        Pr[B.guess (pk, m1, salt) cStar])
    (hhi : ∀ pk m1 salt cStar,
      Pr[B.guess (pk, m1, salt) cStar] ≤
        foQromKeylessFindProbAt (hqcSaltedFOQromScheme P Salt encode decode K) step A pk (m1, salt)
          ⟨cStar, salt⟩) :
    foQromFindProb (hqcSaltedFOQromScheme P Salt encode decode K) step A ≤
      2 * ((Game.advantage (twoRealGame P encode B) (twoUniformGame P encode B) : ℝ) +
        (Game.advantage (threeRealGame P encode B) (threeUniformGame P encode B) : ℝ)) +
      4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.k) + ε := by
  have h1 := foQromFindProb_hqcSalted_le_cpaAdvantage_of_approx P Salt encode decode step A B ε
    hchoose hlo hhi
  have h2 : (Experiment.advantage
        ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment (fun _ _ _ => true) B false)
        ((toExplicitCoinPKE P encode decode).toPKE.cpaExperiment (fun _ _ _ => true) B true) :
          ℝ) ≤
      2 * ((Game.advantage (twoRealGame P encode B) (twoUniformGame P encode B) : ℝ) +
        (Game.advantage (threeRealGame P encode B) (threeUniformGame P encode B) : ℝ)) := by
    exact_mod_cast cpaAdvantage_toExplicitCoinPKE_idealCore_le P encode decode B hweight
  refine h1.trans ?_
  gcongr

/-- Concrete finite QROM `FO-notbot` + same-salt DQCSD approximation bridge step over
`hqcSaltedFOQromScheme` (uncertified, caller-supplied `TwoStage` `B` under `(hchoose, hlo, hhi)`;
tracking `#5279`, `#5280`, `#5293`). Expresses raw finite `twoRealGame`/`threeRealGame` advantages
without invoking registered native-quantum hardness assumptions or circuit-size certificates, and
inherits the `hqcSaltedFOQromScheme` oracle/fallback-entropy deviation noted in the module
docstring. -/
theorem hqcSaltedFO_qrom_advantage_le_dqcsd_of_approx (P : PKEParams) [NeZero P.n] (Salt : Type)
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    (hweight : P.omegaE = P.omegaR)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P × Salt)
      (Salted.Ciphertext (PKECiphertext P) Salt) V W K)
    (B : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P)) (PKECiphertext P) Bool
      (PKEPublicKey P × PKEMessage P × Salt))
    (ε : ℝ)
    (hchoose : ∀ pk, B.choose pk = do
      let m0 ← ProbComp.uniform (PKEMessage P)
      let m1 ← ProbComp.uniform (PKEMessage P)
      let salt ← ProbComp.uniform Salt
      return (⟨m0, m1⟩, (pk, m1, salt)))
    (hlo : ∀ pk m1 salt cStar,
      foQromKeylessFindProbAt (hqcSaltedFOQromScheme P Salt encode decode K) step A pk (m1, salt)
        ⟨cStar, salt⟩ - ε ≤
        Pr[B.guess (pk, m1, salt) cStar])
    (hhi : ∀ pk m1 salt cStar,
      Pr[B.guess (pk, m1, salt) cStar] ≤
        foQromKeylessFindProbAt (hqcSaltedFOQromScheme P Salt encode decode K) step A pk (m1, salt)
          ⟨cStar, salt⟩) :
    let S := hqcSaltedFOQromScheme P Salt encode decode K
    (Game.advantage (foQromRealGame S step A) (foQromIdealGame S step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (((2 : ℝ) ^ P.k) * (Fintype.card Salt : ℝ)) +
        8 * (A.queryBound : ℝ) * Real.sqrt (pkeFullNoiseFailureProbability P) +
        2 * Real.sqrt ((A.queryBound : ℝ) * (
          2 * ((Game.advantage (twoRealGame P encode B) (twoUniformGame P encode B) : ℝ) +
            (Game.advantage (threeRealGame P encode B) (threeUniformGame P encode B) : ℝ)) +
          4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.k) + ε)) := by
  intro S
  have hfo := hqcSaltedFO_qrom_advantage_le_semiclassical P Salt encode decode hcorrect step A
  have hfind := foQromFindProb_hqcSalted_le_dqcsd_of_approx P Salt encode decode hweight step A B ε
    hchoose hlo hhi
  refine hfo.trans ?_
  gcongr

/-! ### 4. Defensive deterministic / missing-salt witness and `< 1` full-RHS non-vacuity checks -/

/-- **Defensive missing-salt / deterministic-encryption witness**: if `hqcSaltedPKE` is
derandomized with fixed zero coins and a degenerate singleton salt (`Salt = Unit`), any two
distinct messages `m₀ ≠ m₁` whose encodings differ (`encode m₀ ≠ encode m₁`) are distinguished in
the IND-CPA experiment with exact `Experiment.advantage = 1`. -/
theorem hqcDerandNoSalt_indCpa_advantage_one (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (m₀ m₁ : PKEMessage P) (hne : encode m₀ ≠ encode m₁) :
    let derandPKE : ExplicitCoinPKE (PKEPublicKey P) (PKESecretKey P) (PKEMessage P × Unit)
        Unit (Salted.Ciphertext (PKECiphertext P) Unit) :=
      { keyGen := pkeKeyGen P
        sampleCoins := pure ()
        encDet pk ms _ := (hqcSaltedPKE P Unit encode decode).encDet pk ms ⟨0, 0, 0⟩
        dec := (hqcSaltedPKE P Unit encode decode).dec }
    let B : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P × Unit))
        (Salted.Ciphertext (PKECiphertext P) Unit) Bool (PKEPublicKey P) :=
      { choose pk := pure (⟨(m₀, ()), (m₁, ())⟩, pk)
        guess pk ct := pure (decide (ct = derandPKE.encDet pk (m₁, ()) ())) }
    Experiment.advantage
      (derandPKE.toPKE.cpaExperiment (fun _ _ _ => true) B false)
      (derandPKE.toPKE.cpaExperiment (fun _ _ _ => true) B true) = 1 := by
  intro derandPKE B
  have hct_ne : ∀ pk : PKEPublicKey P,
      (hqcSaltedPKE P Unit encode decode).encDet pk (m₀, ()) ⟨0, 0, 0⟩ ≠
        (hqcSaltedPKE P Unit encode decode).encDet pk (m₁, ()) ⟨0, 0, 0⟩ := by
    intro pk h
    apply hne
    have hv : (pkeEncrypt P encode pk m₀ ⟨0, 0, 0⟩).v =
        (pkeEncrypt P encode pk m₁ ⟨0, 0, 0⟩).v :=
      congrArg (fun c => c.pke.v) h
    dsimp only [pkeEncrypt] at hv
    exact add_right_cancel hv
  have htrue : Pr[derandPKE.toPKE.cpaExperiment (fun _ _ _ => true) B true] = 1 := by
    simp only [PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
      derandPKE, B, MessagePair.select, cond_eq_ite, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, Cslib.Probability.PMF.bind_apply_toReal,
      decide_true, PMF.pure_apply_self, ENNReal.toReal_one, mul_one,
      Cslib.Probability.PMF.sum_toReal]
  have hfalse : Pr[derandPKE.toPKE.cpaExperiment (fun _ _ _ => true) B false] = 0 := by
    simp only [PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
      derandPKE, B, MessagePair.select, cond_eq_ite, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      Cslib.Probability.PMF.bind_apply_toReal]
    refine Finset.sum_eq_zero fun keys _ => ?_
    have hdec : decide ((hqcSaltedPKE P Unit encode decode).encDet keys.1 (m₀, ()) ⟨0, 0, 0⟩ =
        (hqcSaltedPKE P Unit encode decode).encDet keys.1 (m₁, ()) ⟨0, 0, 0⟩) = false :=
      decide_eq_false (hct_ne keys.1)
    rw [hdec, PMF.pure_apply_of_ne _ _ (by decide), ENNReal.toReal_zero, mul_zero]
  apply NNReal.coe_injective
  rw [Experiment.advantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    htrue, hfalse]
  norm_num

private def toySaltedParams : PKEParams where
  n := 6
  k := 6
  ell := 0
  omega := 0
  omegaR := 0
  omegaE := 0
  delta := 0
  ell_le_n := by decide
  omega_le_n := by decide
  omegaR_le_n := by decide
  omegaE_le_n := by decide

private theorem decoderCorrects_toySalted :
    DecoderCorrects toySaltedParams id id := by
  intro m e he
  have he0 : e = 0 := by
    have hw : weight e = 0 := Nat.eq_zero_of_le_zero he
    rw [weight_eq_hammingNorm, hammingNorm_eq_zero] at hw
    exact hw
  rw [he0]
  change m + 0 = m
  rw [add_zero]

/-- Concrete `q = 1` non-vacuity witness for both
`hqcSaltedFO_qrom_advantage_le_semiclassical_zero_dfr` (exact full RHS `3 / 8 < 1`) and
`foQromFindProb_hqcSalted_le_cpaAdvantage_of_approx` (jointly discharging `(hchoose, hlo, hhi)` at
`ε = 0` with exact full RHS `1 / 16 < 1`) on `toySaltedParams` (`k = 6`, `Salt = Fin 4`). -/
private example :
    let P := toySaltedParams
    let S := hqcSaltedFOQromScheme P (Fin 4) id id Bool
    let step : FOQromResp (PKECoins P) Bool →
        (EuclideanSpace ℂ Unit ≃ₗᵢ[ℂ] EuclideanSpace ℂ Unit) :=
      fun _ => LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Unit)
    let A : FOQromAdversary (PKEPublicKey P) (PKEMessage P × Fin 4)
        (Salted.Ciphertext (PKECiphertext P) (Fin 4)) Unit Unit Bool :=
      { alg := fun _ =>
          { queries := 1
            init := ket (FOQromQuery.hashG ((0 : PKEMessage P), (0 : Fin 4)), (), ())
            unitary := fun _ => LinearIsometry.id }
        acc := fun _ => ∅
        queryBound := 1
        queries_le := fun _ => le_rfl
        norm_init := fun _ => norm_ket _ }
    let B : TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P)) (PKECiphertext P) Bool
        (PKEPublicKey P × PKEMessage P × Fin 4) :=
      { choose pk := do
          let m0 ← ProbComp.uniform (PKEMessage P)
          let m1 ← ProbComp.uniform (PKEMessage P)
          let salt ← ProbComp.uniform (Fin 4)
          return (⟨m0, m1⟩, (pk, m1, salt))
        guess := fun (_, m1, salt) _ =>
          pure (decide ((m1, salt) = ((0 : PKEMessage P), (0 : Fin 4)))) }
    let qromRhs :=
      4 * (A.queryBound : ℝ) / Real.sqrt (((2 : ℝ) ^ P.k) * (Fintype.card (Fin 4) : ℝ)) +
        2 * Real.sqrt ((A.queryBound : ℝ) * foQromFindProb S step A)
    let cpaRhs :=
      (Experiment.advantage
        ((toExplicitCoinPKE P id id).toPKE.cpaExperiment (fun _ _ _ => true) B false)
        ((toExplicitCoinPKE P id id).toPKE.cpaExperiment (fun _ _ _ => true) B true) : ℝ) +
        4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.k) + 0
    ((Game.advantage (foQromRealGame S step A) (foQromIdealGame S step A) : ℝ) ≤ qromRhs ∧
      qromRhs = 3 / 8 ∧ qromRhs < 1) ∧
    (foQromFindProb S step A ≤ cpaRhs ∧ cpaRhs = 1 / 16 ∧ cpaRhs < 1) := by
  intro P S step A B qromRhs cpaRhs
  have hsc (ch) (O) (ms : PKEMessage P × Fin 4) :
      semiClassicalFindProb step (A.alg ch) O (foTargetSet ms) =
        if ms = (0, 0) then 1 else 0 := by
    rw [semiClassicalFindProb, Finset.range_one, Finset.sum_singleton]
    dsimp only [A, runPunctured, LinearIsometry.id_apply]
    rw [norm_sq_setQueryProj_eq_measureProb, measureProb_ket]
    simp [eq_comm]
  have hkeyless (pk m1 salt cStar) :
      foQromKeylessFindProbAt S step A pk (m1, salt) cStar =
        if (m1, salt) = (0, 0) then 1 else 0 := by
    unfold foQromKeylessFindProbAt
    simp_rw [hsc, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  have hfind : foQromFindProb S step A = (256 : ℝ)⁻¹ := by
    unfold foQromFindProb
    simp_rw [hkeyless, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    simp only [S, hqcSaltedFOQromScheme, ProbComp.eval_uniform]
    rw [Finset.sum_eq_single ((0 : PKEMessage P), (0 : Fin 4))
      (fun _ _ hms => by simp only [ite_eq_right hms, mul_zero])
      (fun h => absurd (mem_univ _) h)]
    have hcard : Fintype.card (PKEMessage P × Fin 4) = 256 := by
      simp [PKEMessage, BitString, P, toySaltedParams]
    simp only [↓reduceIte, mul_one, Cslib.Probability.PMF.uniformOfFintype_apply, hcard,
      ENNReal.toReal_inv]
    norm_num
  have hguess (pk m1 salt cStar) :
      Pr[B.guess (pk, m1, salt) cStar] =
        foQromKeylessFindProbAt S step A pk (m1, salt) ⟨cStar, salt⟩ := by
    rw [hkeyless]
    simp only [B, ProbComp.eval_pure]
    split_ifs with h <;> simp [h]
  have hqrom_val : qromRhs = 3 / 8 := by
    dsimp only [qromRhs]
    rw [hfind]
    dsimp only [A, P, toySaltedParams]
    rw [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat,
      show ((2 : ℝ) ^ (6 : ℕ)) * (4 : ℝ) = 16 ^ 2 by norm_num,
      show (256 : ℝ) = 16 ^ 2 by norm_num, one_mul, Real.sqrt_inv, Real.sqrt_sq (by norm_num)]
    norm_num
  have hcpa_val : cpaRhs = 1 / 16 := by
    dsimp only [cpaRhs]
    rw [Experiment.advantage,
      show ProbComp.eval ((toExplicitCoinPKE P id id).toPKE.cpaExperiment
            (fun _ _ _ => true) B false) =
          ProbComp.eval ((toExplicitCoinPKE P id id).toPKE.cpaExperiment
            (fun _ _ _ => true) B true) from by
        simp only [PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
          B, MessagePair.select, cond_eq_ite, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.bind_bind, PMF.pure_bind, PMF.bind_const],
      Game.advantage_self]
    dsimp only [A, P, toySaltedParams]
    norm_num
  exact ⟨⟨hqcSaltedFO_qrom_advantage_le_semiclassical_zero_dfr P (Fin 4) id id
      decoderCorrects_toySalted (by decide) step A, hqrom_val,
      hqrom_val.symm ▸ (by norm_num : (3 / 8 : ℝ) < 1)⟩,
    ⟨foQromFindProb_hqcSalted_le_cpaAdvantage_of_approx P (Fin 4) id id step A B 0 (fun _ => rfl)
      (fun pk m1 salt cStar => by rw [hguess, sub_zero])
      (fun pk m1 salt cStar => (hguess pk m1 salt cStar).le),
      hcpa_val, hcpa_val.symm ▸ (by norm_num : (1 / 16 : ℝ) < 1)⟩⟩

end Cslib.Crypto.Protocols.HQC
