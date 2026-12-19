/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Correctness
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight

/-!
# Concrete Semi-Classical FO-QROM IND-CCA Bridge Step for Idealized ML-KEM

This module records a **concrete finite, uncertified query-complexity bridge step** connecting the
idealized ML-KEM K-PKE core (`CslibFrontier.Crypto.Computational.SIS.MLKEM.KPKE`), its
source-shaped core-noise decryption-failure bound
(`CslibFrontier.Crypto.Computational.SIS.MLKEM.Correctness`), and the semi-classical O2H
`FO-notbot` QROM IND-CCA bound
(`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight`), after [NISTFIPS203],
[AvanziEtAl2021], [AlmeidaEtAl2024], [HofheinzHoevelmannsKiltz2017], and [AHU2019].

## Scope and model notes

* **Intermediate uncertified bridge step**: This file is not a full certified FIPS 203 ML-KEM
  endpoint (tracking `#5293`, `#4987`, `#5280`, `#5281`, `#5290`). The underlying PKE is the
  idealized `MLKEM.toExplicitCoinPKE P` with an explicit uniform public matrix `A` and ideal
  centered-binomial coin sampling (without seed expansion `XOF`/`PRF`, byte-level encodings, or
  implicit-rejection hashing from [NISTFIPS203]), wrapped as `mlkemFOScheme P K`.
* **Adversary model**: `A : FOQromAdversary` makes at most `q = A.queryBound` coherent
  post-challenge queries to `(G, H, Decaps_≠c*)`. The bound is expressed directly in terms of
  `coreNoiseFailureProbability P T` and the keyless OW-CPA semi-classical finding probability
  `foQromFindProb`, leaving any certified quantum-circuit or PPT reduction from `foQromFindProb`
  to Decision Module-LWE as future work (`#5293`).

## Main definitions

* `Cslib.Crypto.MLKEM.mlkemFOScheme`: implicit-rejection `FO-notbot` KEM over `toExplicitCoinPKE P`.

## Main results

* `Cslib.Crypto.MLKEM.mlkem_foQrom_advantage_le_semiclassical`: concrete FO-QROM IND-CCA bridge in
  terms of `coreNoiseFailureProbability P T` and `foQromFindProb`.

## References

* After [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*][NISTFIPS203], §§5–8.
* After [R. Avanzi et al., *CRYSTALS-Kyber: Algorithm Specifications and Supporting Documentation
  (version 3.02)*][AvanziEtAl2021], §§4.3–4.4.
* After [Almeida et al., *Formally Verifying Kyber, Episode V*][AlmeidaEtAl2024], §4.2, Fig. 3.
* After [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], §§3.1–3.2.2.
* After [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019.
-/

public section

namespace Cslib.Crypto.MLKEM

open Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Crypto.Protocols.FujisakiOkamoto.QROM Cslib.Probability
open scoped NNReal

/-- Implicit-rejection `FO-notbot` KEM obtained by applying the Fujisaki–Okamoto transform to
`MLKEM.toExplicitCoinPKE P` with uniform messages `Fin P.n → Bool` and uniform shared keys `K`. -/
@[expose] noncomputable def mlkemFOScheme (P : Params) [NeZero P.q] (K : Type)
    [Fintype K] [Nonempty K] :
    FujisakiOkamoto.Scheme (PublicKey P) (SecretKey P) (Fin P.n → Bool)
      (Coins P) (Ciphertext P) K where
  pke := toExplicitCoinPKE P
  sampleMsg := ProbComp.uniform (Fin P.n → Bool)
  sampleKey := ProbComp.uniform K

/-- **ML-KEM FO-QROM IND-CCA bound (semi-classical O2H + ML-KEM core-noise correctness)**:
for any valid noise budget `(T, B)` with `T + scalarCompressionAllowance P ≤ B` and
`4 * B + 2 < P.q`, the `FO-notbot` QROM IND-CCA advantage of any `q`-query quantum adversary `A`
against `mlkemFOScheme P K` is bounded in terms of `coreNoiseFailureProbability P T` and
`foQromFindProb`. -/
theorem mlkem_foQrom_advantage_le_semiclassical (P : Params) [NeZero P.q] {T B : ℕ}
    (hTB : T + scalarCompressionAllowance P ≤ B) (hB : 4 * B + 2 < P.q)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (Coins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PublicKey P) (Fin P.n → Bool) (Ciphertext P) V W K) :
    (Game.advantage
      (foQromRealGame (mlkemFOScheme P K) step A)
      (foQromIdealGame (mlkemFOScheme P K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ P.n) +
        8 * (A.queryBound : ℝ) * Real.sqrt (coreNoiseFailureProbability P T) +
        2 * Real.sqrt ((A.queryBound : ℝ) * foQromFindProb (mlkemFOScheme P K) step A) := by
  have hbound := advantage_foQrom_le_semiclassical (mlkemFOScheme P K)
    (by simp [mlkemFOScheme])
    (deltaCorrect_coreNoiseFailureProbability P hTB hB) step A
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] using hbound

private local instance : NeZero mlkem512.q := ⟨by decide⟩

/-- Inline `q = 1` non-vacuity check instantiating `mlkem_foQrom_advantage_le_semiclassical` on
FIPS 203 `mlkem512` at noise budget `T = 727, B = 831`. -/
private example :
    open Classical in
    let step : FOQromResp (Coins mlkem512) Bool →
        (EuclideanSpace ℂ Unit ≃ₗᵢ[ℂ] EuclideanSpace ℂ Unit) :=
      fun _ => LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Unit)
    let A : FOQromAdversary (PublicKey mlkem512) (Fin mlkem512.n → Bool)
        (Ciphertext mlkem512) Unit Unit Bool :=
      { alg := fun _ =>
          { queries := 1
            init := ket (FOQromQuery.hashG (fun _ => false), (), ())
            unitary := fun _ => LinearIsometry.id }
        acc := fun _ => {(FOQromQuery.hashG (fun _ => false), (), ())}
        queryBound := 1
        queries_le := fun _ => le_rfl
        norm_init := fun _ => norm_ket _ }
    (Game.advantage
      (foQromRealGame (mlkemFOScheme mlkem512 Bool) step A)
      (foQromIdealGame (mlkemFOScheme mlkem512 Bool) step A) : ℝ) ≤
      4 * (1 : ℝ) / Real.sqrt ((2 : ℝ) ^ mlkem512.n) +
        8 * (1 : ℝ) * Real.sqrt (coreNoiseFailureProbability mlkem512 727) +
        2 * Real.sqrt ((1 : ℝ) * foQromFindProb (mlkemFOScheme mlkem512 Bool) step A) := by
  classical
  intro step A
  have hguards : 727 + scalarCompressionAllowance mlkem512 ≤ 831 ∧ 4 * 831 + 2 < mlkem512.q := by
    decide
  simpa only [A, Nat.cast_one] using
    mlkem_foQrom_advantage_le_semiclassical mlkem512 hguards.1 hguards.2 step A

end Cslib.Crypto.MLKEM
