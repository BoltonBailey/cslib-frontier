/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.CompositeResiduosity.Nonuniform
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Paillier
public import CslibFrontier.Crypto.Protocols.PIR.Computational.TwoParam
public import CslibFrontier.Foundations.Data.BitString.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Protocols.PIR.Computational.PaillierNonuniform
import Mathlib.Tactic.Linarith

/-!
# Two-Parameter Paillier Block-Matrix cPIR

Instantiates `SingleServerCPIRTwoParam (Fin B → Bool)` with the 2D Paillier block-matrix protocol
`paillierBlockMatrixCPIR` for arbitrary database lengths `N` (not only perfect squares), tracked
under #13761. A database `Fin N → Fin B → Bool` is zero-padded to a `ceilSqrt N × ceilSqrt N`
square matrix of `B`-bit blocks via `padFlatToMatrixDb` and `BitString.equivFin B`. One protocol
parameterized by `(κ, N)` then achieves:

* exact correctness for every `(κ, N)` whenever every modulus generated at `κ` satisfies
  `2 ^ B ≤ d.modulus`;
* worst-case wire bound `(4 * K κ + 1) + (ceilSqrt N + ceilSqrt N) * (8 * K κ + 1)`, which is
  `O(√N · K κ)` and strictly below the `N * B`-bit database size once
  `21 * K κ + 3 < (ceilSqrt N - 1) * B`;
* adaptive chosen-index privacy (`SingleServerCPIRTwoParam.IsChosenIndexPrivate`) across all unary
  polynomial-time size schedules `N` from uniform `DCR`, with no prime-size upper bound;
* nonuniform query privacy (`SingleServerCPIRTwoParam.IsNonuniformPrivate`, hence `IsCompPrivate`)
  across all `PolynomiallyBounded` size schedules `N` (computable or not) directly from
  `NonuniformDCR`, with no prime-size upper bound.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.paillierBlockTwoParam`: the two-parameter 2D Paillier
  block-matrix cPIR protocol over `Fin N → Fin B → Bool`.

## Main results

* `eval_serverQuery_paillierBlockTwoParam`: server-query law on any size schedule `N`.
* `isCorrect_paillierBlockTwoParam`: exact correctness for every `(κ, N)`.
* `hasCommBound_paillierBlockTwoParam`, `paillierBlockTwoParamComm_le_sqrt`,
  `paillierBlockTwoParamComm_lt_dbBits`: `O(√N · K)` worst-case communication and strict
  sublinearity below `N * B`.
* `isChosenIndexPrivate_paillierBlockTwoParam`: two-parameter adaptive chosen-index privacy under
  uniform `DCR`.
* `NonuniformDCR.isNonuniformPrivate_paillierBlockTwoParam`: two-parameter nonuniform query privacy
  across all `PolynomiallyBounded` size schedules directly from `NonuniformDCR`.

## Scope and modeling boundaries

* **Honest-party efficiency**: two-parameter honest-party efficiency certificates (`IsEfficient`
  taking both `1^κ` and `N`) remain open under #12909.
* **Modulus generator**: `gen : ℕ → ProbComp BalancedModulus.Desc` is an abstract zero-error
  balanced-modulus generator parameter (matching `PaillierFamily` and `PaillierNonuniform`).

## References

This module is an **original** two-parameter instantiation extending
`CslibFrontier.Crypto.Protocols.PIR.Computational.Paillier`, motivated by
[KushilevitzOstrovsky1997] and [KatzLindell2020], Construction 15.11.

* [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Construction 15.11.
* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.BalancedModulus Cslib.Probability Turing.MultiTapeTM

/-- Two-parameter 2D Paillier block-matrix single-server cPIR protocol: for any database length `N`,
zero-pad `x : Fin N → Fin B → Bool` to a `ceilSqrt N × ceilSqrt N` square matrix of `B`-bit
integers via `BitString.equivFin B` and run `paillierBlockMatrixCPIR`. -/
@[expose] noncomputable def paillierBlockTwoParam
    (gen : ℕ → ProbComp BalancedModulus.Desc) (B : ℕ) :
    SingleServerCPIRTwoParam (Fin B → Bool) :=
  SingleServerCPIRTwoParam.ofFixed fun N =>
    (paillierBlockMatrixCPIR gen (ceilSqrt N) (ceilSqrt N) B).comap
      (padFlatToMatrixIdx N)
      (fun x p => BitString.equivFin B (padFlatToMatrixDb N (fun _ => false) x p))
      (BitString.equivFin B).symm

/-- The server query of `(paillierBlockTwoParam gen B).toFamily N` at `i : Fin (N κ)` is the
public-key ciphertext query on the one-hot column selector
`oneHotNat (ceilSqrt (N κ)) (i.val % ceilSqrt (N κ))`. -/
theorem eval_serverQuery_paillierBlockTwoParam (gen : ℕ → ProbComp BalancedModulus.Desc) (B : ℕ)
    (N : ℕ → ℕ) (κ : ℕ) (i : Fin (N κ)) :
    ProbComp.eval (((paillierBlockTwoParam gen B).toFamily N).serverQuery κ i) =
      ProbComp.eval (pkCiphertextQuery (Paillier.keyGen gen) paillierEncryptWord κ
        (oneHotNat (ceilSqrt (N κ)) (i.val % ceilSqrt (N κ)))) := by
  rw [SingleServerCPIRTwoParam.serverQuery_toFamily, paillierBlockTwoParam,
    SingleServerCPIRTwoParam.ofFixed, ← SingleServerCPIR.serverQuery_eq,
    SingleServerCPIR.serverQuery_comap, eval_serverQuery_paillierBlockMatrixCPIR,
    oneHotBits_eq_oneHotNat, val_padFlatToMatrixIdx_snd]

/-! ### Correctness -/

/-- Perfect correctness of `paillierBlockTwoParam` for every `(κ, N)` whenever every modulus
generated at security parameter `κ` is at least `2 ^ B`. -/
theorem isCorrect_paillierBlockTwoParam {gen : ℕ → ProbComp BalancedModulus.Desc} {B : ℕ}
    (hB : ∀ κ, ∀ d ∈ (ProbComp.eval (gen κ)).support, 2 ^ B ≤ d.modulus) :
    (paillierBlockTwoParam gen B).IsCorrect :=
  SingleServerCPIRTwoParam.isCorrect_ofFixed fun N =>
    (isCorrect_paillierBlockMatrixCPIR hB).comap fun x i => by simp

/-! ### Communication -/

/-- Worst-case communication bound `(4 * K κ + 1) + (ceilSqrt N + ceilSqrt N) * (8 * K κ + 1)` for
`paillierBlockTwoParam` at every `(κ, N)` whenever generated primes have at most `K κ` bits. -/
theorem hasCommBound_paillierBlockTwoParam {gen : ℕ → ProbComp BalancedModulus.Desc} {K : ℕ → ℕ}
    (B : ℕ) (hupper : ∀ κ, ∀ d ∈ (ProbComp.eval (gen κ)).support, d.p.size ≤ K κ) :
    (paillierBlockTwoParam gen B).HasCommBound fun κ N =>
      (4 * K κ + 1) + (ceilSqrt N + ceilSqrt N) * (8 * K κ + 1) :=
  SingleServerCPIRTwoParam.hasCommBound_ofFixed fun N =>
    (hasCommBound_paillierBlockMatrixCPIR (ceilSqrt N) (ceilSqrt N) B hupper).comap

/-- The two-parameter Paillier wire bound is `O(√N · K)`: for every `N`,
`(4 * K + 1) + (ceilSqrt N + ceilSqrt N) * (8 * K + 1) ≤ 21 * (Nat.sqrt N + 1) * (K + 1)`. -/
theorem paillierBlockTwoParamComm_le_sqrt (N K : ℕ) :
    (4 * K + 1) + (ceilSqrt N + ceilSqrt N) * (8 * K + 1) ≤
      21 * (Nat.sqrt N + 1) * (K + 1) := by
  by_cases h0 : N = 0
  · simp only [h0, ceilSqrt_zero, add_zero, zero_mul, Nat.sqrt_zero, zero_add, mul_one]
    omega
  · have hcs_pos : 1 ≤ ceilSqrt N := by simp [ceilSqrt, h0]
    exact (paillierBlockComm_le_sqrt hcs_pos).trans
      (Nat.mul_le_mul_right (K + 1) (Nat.mul_le_mul_left 21 (ceilSqrt_le_sqrt_add_one N)))

/-- Strict sublinearity of `paillierBlockTwoParam` against total database bit size `N * B` for
arbitrary (including non-square) `N`: whenever `21 * K + 3 < (ceilSqrt N - 1) * B`, the worst-case
wire bound is strictly less than `N * B`. -/
theorem paillierBlockTwoParamComm_lt_dbBits {N B K : ℕ}
    (h : 21 * K + 3 < (ceilSqrt N - 1) * B) :
    (4 * K + 1) + (ceilSqrt N + ceilSqrt N) * (8 * K + 1) < N * B :=
  lt_mul_of_ceilSqrt_sub_one_mul h fun s hcs => by
    rw [hcs]
    have hK : 20 * s ≤ 5 * s ^ 2 + 21 := by rcases s with _ | _ | s <;> nlinarith
    have h1 : 3 * s ≤ s ^ 2 + 3 := by rcases s with _ | _ | s <;> nlinarith
    nlinarith

/-! ### Privacy -/

/-- Two-parameter adaptive chosen-index computational privacy of `paillierBlockTwoParam` across all
unary polynomial-time size schedules `N` under uniform `DCR`, whenever generated primes have at
least `κ` bits (with no prime-size upper bound). -/
theorem isChosenIndexPrivate_paillierBlockTwoParam {gen : ℕ → ProbComp BalancedModulus.Desc}
    (B : ℕ) (hsize : ∀ κ, ∀ d ∈ (ProbComp.eval (gen κ)).support, κ ≤ d.p.size)
    (hDCR : DCR fun κ => ProbComp.eval (gen κ)) :
    (paillierBlockTwoParam gen B).IsChosenIndexPrivate := fun N hN =>
  let hcs := computableInPolyTime_ceilSqrt hN
  SingleServerCPIRFamily.indcpaOn_chosenIndexPrivate_family
    (encodeWord := fun κ w => oneHotNat (ceilSqrt (N κ)) (ofBits w % ceilSqrt (N κ)))
    (encryptWord := paillierEncryptWord)
    ((indcpa_paillierBit (fun κ d hd => ⟨hsize κ d hd, d.property.size_eq ▸ hsize κ d hd⟩)
      hDCR).indcpaOn_bitwiseEncrypt
      (Encryption.computableInPolyTime_validBoundedWords hcs) isPPTOn_paillierEncryptBit hcs
      fun _ _ _ _ _ hv => by
        simpa only [Encryption.validBoundedWords, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] using hv)
    (computableInPolyTime_ceilSqrtOneHot hN)
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords])
    (fun κ i => by
      simpa only [encFinNat_apply, ofBits_encNat] using
        eval_serverQuery_paillierBlockTwoParam gen B N κ i)

namespace NonuniformDCR

/-- Two-parameter nonuniform query privacy of `paillierBlockTwoParam` directly from `NonuniformDCR`,
across every `PolynomiallyBounded` size schedule `N` (computable or not), whenever generated primes
have at least `κ` bits (with no prime-size upper bound). -/
theorem isNonuniformPrivate_paillierBlockTwoParam {gen : ℕ → ProbComp BalancedModulus.Desc}
    (B : ℕ)
    (hsize : ∀ κ, ∀ d ∈ (ProbComp.eval (gen κ)).support, κ ≤ d.p.size)
    (hDCR : Cslib.Crypto.NonuniformDCR fun κ => ProbComp.eval (gen κ)) :
    (paillierBlockTwoParam gen B).IsNonuniformPrivate := fun N hN =>
  SingleServerCPIRFamily.nonuniformINDCPAOn_isNonuniformPrivate
    (encodeIdx := fun κ (i : Fin (N κ)) => oneHotNat (ceilSqrt (N κ)) (i.val % ceilSqrt (N κ)))
    (nonuniformINDCPAOn_validBoundedWords_paillierBit hsize hDCR
      (polynomiallyBounded_ceilSqrt hN))
    (fun i _ => polynomiallyBounded_encSilentOption_ceilSqrtOneHot hN i)
    (fun _ _ _ _ _ => by simp [Encryption.validBoundedWords])
    (eval_serverQuery_paillierBlockTwoParam gen B N)

end NonuniformDCR

end Cslib.Crypto.Protocols.PIR.Computational
