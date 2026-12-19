/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.HQC.Concrete
public import CslibFrontier.Crypto.Primitives.HQC.Correctness
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight

/-!
# Concrete Semi-Classical FO-QROM IND-CCA Bridge Step for Ideal HQC-KEM

This module records a **concrete finite, uncertified query-complexity bridge step** connecting the
ideal algebraic HQC-PKE core (`CslibFrontier.Crypto.Primitives.HQC.PKE`), its full-noise
Equation-(14) decryption-failure bound (`CslibFrontier.Crypto.Primitives.HQC.Correctness`), its
zero-DFR bounded-weight correctness theorem (`CslibFrontier.Crypto.Computational.HQC.Concrete`),
and the semi-classical O2H `FO-notbot` QROM IND-CCA bound
(`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight`), after [HQC2026],
[HofheinzHoevelmannsKiltz2017], and [AHU2019].

## Scope and model notes

* **Intermediate uncertified bridge step**: This file is not a full certified [HQC2026] endpoint
  (tracking `#5293`, `#4987`, `#5280`, `#5281`, `#5290`). As documented in `HQC.PKE`,
  `HQC.Correctness`, and `HQC.Concrete`, the underlying PKE
  `HQC.toExplicitCoinPKE P encode decode` is the ideal expanded-value algebraic HQC core (without
  seed/XOF expansion, the biased production sampler, or byte-level serialization from [HQC2026]),
  wrapped as `hqcFOScheme P encode decode K`.
* **Adversary model**: `A : FOQromAdversary` makes at most `q = A.queryBound` coherent
  post-challenge queries to `(G, H, Decaps_≠c*)`. The bounds are expressed directly in terms of
  `pkeFullNoiseFailureProbability P` (or `δ = 0` under `2 * ω * ωᵣ + ωₑ ≤ Δ`) and the keyless
  OW-CPA semi-classical finding probability `foQromFindProb`, leaving any certified quantum-circuit
  or PPT reduction to `2-DQCSD-P` / `3-DQCSD-PT` as future work (`#5293`).

## Main definitions

* `Cslib.Crypto.HQC.hqcFOScheme`: implicit-rejection `FO-notbot` KEM over
  `HQC.toExplicitCoinPKE P encode decode`.

## Main results

* `Cslib.Crypto.HQC.hqc_foQrom_advantage_le_semiclassical`: concrete FO-QROM IND-CCA bridge in
  terms of `pkeFullNoiseFailureProbability P` and `foQromFindProb`.
* `Cslib.Crypto.HQC.pkeDeltaCorrect_zero_of_weight_bound`,
  `Cslib.Crypto.HQC.hqc_foQrom_advantage_le_semiclassical_zero_dfr`: zero-failure (`δ = 0`)
  specialization when `2 * P.omega * P.omegaR + P.omegaE ≤ P.delta`.

## References

* After [HQC specification, version 5.1][HQC2026], §3.6, §6.2–§6.3, Theorem 6.3, Equation (14).
* After [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], §§3.1–3.2.2.
* After [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019.
-/

public section

namespace Cslib.Crypto.HQC

open BitString Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto Cslib.Crypto.Protocols.FujisakiOkamoto.QROM
open Cslib.Probability
open scoped NNReal Cslib.Crypto.HQC.FiniteInstances

/-- Implicit-rejection `FO-notbot` KEM over `HQC.toExplicitCoinPKE P encode decode` with uniform
messages `PKEMessage P` and uniform shared keys `K`. -/
@[expose] noncomputable def hqcFOScheme (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (K : Type) [Fintype K] [Nonempty K] :
    FujisakiOkamoto.Scheme (PKEPublicKey P) (PKESecretKey P) (PKEMessage P)
      (PKECoins P) (PKECiphertext P) K where
  pke := toExplicitCoinPKE P encode decode
  sampleMsg := ProbComp.uniform (PKEMessage P)
  sampleKey := ProbComp.uniform K

/-- **HQC FO-QROM IND-CCA bound (semi-classical O2H + HQC full-noise correctness)**:
for any decoder satisfying `DecoderCorrects P encode decode`, the `FO-notbot` QROM IND-CCA
advantage of any `q`-query quantum adversary `A` against `hqcFOScheme P encode decode K` is bounded
in terms of `pkeFullNoiseFailureProbability P` and `foQromFindProb`. -/
theorem hqc_foQrom_advantage_le_semiclassical (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P) (PKECiphertext P) V W K) :
    (Game.advantage
      (foQromRealGame (hqcFOScheme P encode decode K) step A)
      (foQromIdealGame (hqcFOScheme P encode decode K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ P.k) +
        8 * (A.queryBound : ℝ) * Real.sqrt (pkeFullNoiseFailureProbability P) +
        2 * Real.sqrt ((A.queryBound : ℝ) *
          foQromFindProb (hqcFOScheme P encode decode K) step A) := by
  have hbound := advantage_foQrom_le_semiclassical (hqcFOScheme P encode decode K)
    (by simp [hqcFOScheme])
    (pkeDeltaCorrect_fullNoiseFailureProbability P encode decode hcorrect) step A
  simpa only [PKEMessage, BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] using hbound

/-- **Zero-failure (`δ = 0`) correctness of ideal HQC-PKE** whenever the worst-case decryption-noise
weight fits within the decoder radius: `2 * P.omega * P.omegaR + P.omegaE ≤ P.delta`. -/
theorem pkeDeltaCorrect_zero_of_weight_bound (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    (hΔ : 2 * P.omega * P.omegaR + P.omegaE ≤ P.delta) :
    (toExplicitCoinPKE P encode decode).DeltaCorrect 0 :=
  ExplicitCoinPKE.deltaCorrect_zero_of_perfect (toExplicitCoinPKE P encode decode)
    fun pk sk hkeys m coins hcoins =>
      pkeCorrect_of_weight_bound P encode decode hcorrect hΔ (pk, sk) hkeys m
        (pkeEncrypt P encode pk m coins) (by
          simp only [ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt, toExplicitCoinPKE,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff]
          exact ⟨coins, hcoins, rfl⟩)

/-- **Zero-DFR (`δ = 0`) HQC FO-QROM IND-CCA bound (semi-classical O2H)**: when
`2 * P.omega * P.omegaR + P.omegaE ≤ P.delta`, the decryption-failure penalty vanishes
identically. -/
theorem hqc_foQrom_advantage_le_semiclassical_zero_dfr (P : PKEParams)
    (encode : PKEMessage P → Codeword P) (decode : Codeword P → PKEMessage P)
    (hcorrect : DecoderCorrects P encode decode)
    (hΔ : 2 * P.omega * P.omegaR + P.omegaE ≤ P.delta)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P) (PKECiphertext P) V W K) :
    (Game.advantage
      (foQromRealGame (hqcFOScheme P encode decode K) step A)
      (foQromIdealGame (hqcFOScheme P encode decode K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ P.k) +
        2 * Real.sqrt ((A.queryBound : ℝ) *
          foQromFindProb (hqcFOScheme P encode decode K) step A) := by
  have hbound := advantage_foQrom_le_semiclassical (hqcFOScheme P encode decode K)
    (by simp [hqcFOScheme])
    (pkeDeltaCorrect_zero_of_weight_bound P encode decode hcorrect hΔ) step A
  simpa only [PKEMessage, BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_zero, mul_zero, add_zero] using hbound

private def hqcToyParams : PKEParams where
  n := 7
  k := 1
  ell := 0
  omega := 1
  omegaR := 1
  omegaE := 1
  delta := 3
  ell_le_n := by decide
  omega_le_n := by decide
  omegaR_le_n := by decide
  omegaE_le_n := by decide

private def hqcToyEncode (m : PKEMessage hqcToyParams) : Codeword hqcToyParams :=
  fun _ => m ⟨0, by decide⟩

private def hqcToyDecode (w : Codeword hqcToyParams) : PKEMessage hqcToyParams :=
  fun _ => decide (4 ≤ weight w)

private theorem decoderCorrects_hqcToy :
    DecoderCorrects hqcToyParams hqcToyEncode hqcToyDecode := by
  intro m e he
  ext i
  fin_cases i
  unfold hqcToyDecode hqcToyEncode
  cases hm : m ⟨0, by decide⟩
  · have hzero : (fun _ : Fin hqcToyParams.codeLen => false) + e = e := by
      funext j; change xor false (e j) = e j; simp
    have hle : weight e ≤ 3 := he
    rw [hzero]
    simp [show ¬ (4 ≤ weight e) by omega]
  · have hcomp : weight ((fun _ : Fin hqcToyParams.codeLen => true) + e) + weight e = 7 := by
      have hcard := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin hqcToyParams.codeLen))) (p := fun j => e j = true)
      have h1 : weight ((fun _ : Fin hqcToyParams.codeLen => true) + e) =
          (Finset.univ.filter fun j : Fin hqcToyParams.codeLen => ¬ e j = true).card := by
        simp only [weight]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (xor true (e j) = true) ↔ ¬ e j = true
        cases e j <;> simp
      rw [h1, add_comm]
      have h7 : (Finset.univ : Finset (Fin hqcToyParams.codeLen)).card = 7 := by decide
      rw [← h7]
      exact hcard
    have hle : weight e ≤ 3 := he
    simp [show 4 ≤ weight ((fun _ : Fin hqcToyParams.codeLen => true) + e) by omega]

/-- Inline `q = 1` non-vacuity check instantiating `hqc_foQrom_advantage_le_semiclassical_zero_dfr`
on `hqcToyParams` (`n = 7, k = 1, ω = ωᵣ = ωₑ = 1, Δ = 3`). -/
private example :
    let P := hqcToyParams
    let step : FOQromResp (PKECoins P) Bool →
        (EuclideanSpace ℂ Unit ≃ₗᵢ[ℂ] EuclideanSpace ℂ Unit) :=
      fun _ => LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Unit)
    let A : FOQromAdversary (PKEPublicKey P) (PKEMessage P) (PKECiphertext P) Unit Unit Bool :=
      { alg := fun _ =>
          { queries := 1
            init := ket (FOQromQuery.hashG (fun _ => false), (), ())
            unitary := fun _ => LinearIsometry.id }
        acc := fun _ => {(FOQromQuery.hashG (fun _ => false), (), ())}
        queryBound := 1
        queries_le := fun _ => le_rfl
        norm_init := fun _ => norm_ket _ }
    (Game.advantage
      (foQromRealGame (hqcFOScheme P hqcToyEncode hqcToyDecode Bool) step A)
      (foQromIdealGame (hqcFOScheme P hqcToyEncode hqcToyDecode Bool) step A) : ℝ) ≤
      4 * (1 : ℝ) / Real.sqrt ((2 : ℝ) ^ P.k) +
        2 * Real.sqrt ((1 : ℝ) *
          foQromFindProb (hqcFOScheme P hqcToyEncode hqcToyDecode Bool) step A) := by
  intro P step A
  simpa only [A, Nat.cast_one] using
    hqc_foQrom_advantage_le_semiclassical_zero_dfr P hqcToyEncode hqcToyDecode
      decoderCorrects_hqcToy (by decide) step A

end Cslib.Crypto.HQC
