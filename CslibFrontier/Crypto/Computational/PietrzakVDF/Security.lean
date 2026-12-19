/-
Copyright (c) 2026 Contributors to the cslib-frontier Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PietrzakVDF.Security.LowOrder
public import CslibFrontier.Crypto.Computational.PietrzakVDF.Security.Forking
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible

/-!
# Soundness of word-level Pietrzak VDF in the random-oracle model

This module formalizes the low-order assumption `SignedLowOrderHard` over the full signed-unit
quotient `SignedUnit N := (ZMod N)ˣ ⧸ {±1}` (order `φ(N)/2` for `N ≥ 3`). Boneh–Bünz–Fisch
[2018] explicitly propose this full quotient for RSA and contrast it with the index-two image of
quadratic residues that Pietrzak [2019] uses for safe-prime RSA. The module also proves non-vacuity
and boundary exclusions, deterministic forking extraction from two distinct challenges at the first
dishonest halving round, and the certified strict-PPT Fiat–Shamir soundness reduction
`PietrzakFSSoundness`.

## Main definitions

* `Cslib.Crypto.isSignedLowOrderSolution`, `SignedLowOrderAdversary`, `signedLowOrderGame`,
  `Cslib.Crypto.SignedLowOrderHard`: computational low-order hardness assumption in `SignedUnit N`.
* `Cslib.Crypto.PietrzakVDF.PietrzakFSAdversary`, `pietrzakFSGame`, `PietrzakFSSoundness`:
  adaptive Fiat–Shamir soundness experiment in the word random-oracle model.
* `Cslib.Crypto.PietrzakVDF.pietrzakFSForkingAdversary`: strict-PPT two-pass forking reduction.

## Main results

* `Cslib.Crypto.not_signedLowOrderHard_of_witness`, `not_signedLowOrderHard_const_15`,
  `Cslib.Crypto.signedLowOrderHard_const_le_three`: non-vacuity and boundary exclusions.
* `Cslib.Crypto.PietrzakVDF.isSignedLowOrderSolution_of_fork`: algebraic extraction of a
  `SignedLowOrderHard` witness from two valid verifying transcripts that fork at a dishonest round.
* `Cslib.Crypto.PietrzakVDF.isPPT_pietrzakFSForkingAdversary`: uniform strict PPT certificate
  for the native saved-coin forking reduction.
* `Cslib.Crypto.PietrzakVDF.pietrzakFSGame_succProbability_le`: concrete forking-lemma reduction
  bound connecting `pietrzakFSGame` to `signedLowOrderGame` via `pietrzakFSForkingAdversary`.
* `Cslib.Crypto.SignedLowOrderHard.pietrzakFSSoundness_step_of_signedLowOrderHard`: Fiat–Shamir
  soundness step reducing `PietrzakFSSoundness` to `SignedLowOrderHard`.

## Implementation notes

The proof is organized across two companion submodules under
`CslibFrontier/Crypto/Computational/PietrzakVDF/Security/`:

* `Security.LowOrder`: low-order assumption, algebraic fork extraction, deterministic
  dishonest-round finder, and Fiat–Shamir game definitions.
* `Security.Forking`: strict-PPT two-pass forking reduction `pietrzakFSForkingAdversary`,
  its PPT certificate, and the concrete forking-lemma bound `pietrzakFSGame_succProbability_le`
  (with all internal pass and oracle-bridge scaffolding kept `private`).

## Scope

* VDF sequentiality (parallel-depth lower bounds `< T` / Rivest–Shamir–Wagner time-lock) is out of
  scope because no parallel-depth Turing or circuit complexity model exists in the library yet.

## References

* [K. Pietrzak, *Simple Verifiable Delay Functions*][Pietrzak2019].
* [D. Boneh, B. Bünz, B. Fisch, *A Survey of Two Verifiable Delay Functions*][BonehBunzFisch2018].
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM PietrzakVDF
open scoped ENNReal NNReal

/-- **Fiat–Shamir soundness step for word-level Pietrzak VDF**: under the signed-unit low-order
assumption `SignedLowOrderHard setup`, the non-interactive Fiat–Shamir word scheme is sound whenever
`setup n` emits moduli of polynomially bounded bit-length in `n`, `rounds` is unary polynomial-time
with `2 ^ rounds n` polynomially bounded, and `challengeBits` is unary polynomial-time with
negligible `2 ^ (-challengeBits n)`. -/
theorem SignedLowOrderHard.pietrzakFSSoundness_step_of_signedLowOrderHard
    {setup : ℕ → PMF ℕ} {rounds challengeBits : ℕ → ℕ}
    (hHard : SignedLowOrderHard setup)
    (hsetup : ∃ cN dN : ℕ, ∀ n, ∀ N ∈ (setup n).support, (encNat N).length ≤ cN * (n + 1) ^ dN)
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n))
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary)
    (hchal_neg : Negligible fun n => (1 : ℝ≥0) / 2 ^ challengeBits n) :
    PietrzakFSSoundness setup rounds challengeBits := by
  intro A hA
  obtain ⟨kTM, Control, hfin, machine, c, d, -, hrep⟩ := hA.exists_savedCoins
  let := hfin
  obtain ⟨cN, dN, hsetup_le⟩ := hsetup
  obtain ⟨cr, dr, hr_le⟩ := hrounds.polyBounded.exists_le
  let Qbound : ℕ → ℕ := fun n => c * (2 * n + 2 + cN * (n + 1) ^ dN) ^ d + cr * (n + 1) ^ dr + 1
  have hQ_poly : PolynomiallyBounded Qbound := by
    dsimp only [Qbound]
    fun_prop
  have hA_fork := hHard (pietrzakFSForkingAdversary machine c d rounds challengeBits)
    (isPPT_pietrzakFSForkingAdversary machine c d hrounds hbudget hchal)
  negligible using fun n => pietrzakFSGame_succProbability_le machine setup rounds challengeBits A
    c d (fun n' N' s => hrep (n', N') _ (wordHashHandler (challengeBits n')) s) (Qbound n) n
    fun N hN => by
      have hlenN := hsetup_le n N hN
      have hlenProd : (encProd encUnary encNat (n, N)).length ≤ 2 * n + 1 + cN * (n + 1) ^ dN := by
        enc_len
      have h1 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega :
        (encProd encUnary encNat (n, N)).length + 1 ≤ 2 * n + 2 + cN * (n + 1) ^ dN) d)
      have h2 : rounds n ≤ cr * (n + 1) ^ dr := by simpa [encUnary_apply] using hr_le n
      dsimp only [Qbound]
      omega

end Cslib.Crypto
