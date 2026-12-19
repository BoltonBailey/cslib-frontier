/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity.Nonuniform
public import CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicali
public import CslibFrontier.Crypto.Protocols.PIR.Computational.TwoParam

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.GoldwasserMicali.Nonuniform

/-!
# Two-Parameter Goldwasser–Micali Matrix cPIR

Instantiates `SingleServerCPIRTwoParam` with the 2D Goldwasser–Micali matrix protocol
`gmMatrixCPIR` for arbitrary database lengths `N` (not only perfect squares), tracked under #13761.
A database `Fin N → Bool` is zero-padded to a `ceilSqrt N × ceilSqrt N` square matrix (`ceilSqrt N
= ⌈√N⌉`, with `ceilSqrt N ≤ Nat.sqrt N + 1`). One protocol parameterized by `(κ, N)` then
simultaneously achieves:

* exact correctness for every `(κ, N)` under `GoldwasserMicali.keyGen` and `blumKeyGen`, and
  `1 / 2 ^ κ`-statistical correctness under `textbookKeyGen`;
* worst-case wire bound `gmMatrixWireBound (ceilSqrt N) (ceilSqrt N) (sizeBound κ)`, which is
  `O(√N · sizeBound κ)` and strictly below `N` once `8 * sizeBound κ + 6 ≤ ceilSqrt N`;
* adaptive chosen-index privacy (`SingleServerCPIRTwoParam.IsChosenIndexPrivate`, hence uniform
  `IsCompPrivate`) across all unary polynomial-time size schedules `N` from standard
  `QuadraticResiduosityHard`;
* nonuniform query privacy (`SingleServerCPIRTwoParam.IsNonuniformPrivate`, hence `IsCompPrivate`)
  across all `PolynomiallyBounded` size schedules `N` (computable or not) directly from
  `NonuniformQuadraticResiduosityHard` (both `blumKeyGen` and `textbookKeyGen`, with no prime
  bit-length bounds), as well as generically from `Encryption.NonuniformWordINDCPA`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixTwoParam`: the two-parameter 2D
  Goldwasser–Micali matrix cPIR protocol over `Fin N → Bool`.

## Main results

* `isCorrect_gmMatrixTwoParam_keyGen`, `isCorrect_gmMatrixTwoParam_blum`,
  `isStatCorrect_gmMatrixTwoParam_textbook`: correctness for every `(κ, N)`.
* `hasCommBound_gmMatrixTwoParam_blum`, `hasCommBound_gmMatrixTwoParam_textbook`,
  `gmMatrixWireBound_ceilSqrt_lt`: `O(√N · K)` worst-case communication and strict sublinearity.
* `isChosenIndexPrivate_gmMatrixTwoParam_blum`, `isChosenIndexPrivate_gmMatrixTwoParam_textbook`:
  two-parameter chosen-index privacy from `QuadraticResiduosityHard`.
* `NonuniformQuadraticResiduosityHard.isNonuniformPrivate_gmMatrixTwoParam_blum`,
  `NonuniformQuadraticResiduosityHard.isNonuniformPrivate_gmMatrixTwoParam_textbook`:
  two-parameter nonuniform query privacy across all `PolynomiallyBounded` size schedules directly
  from `NonuniformQuadraticResiduosityHard`.
* `nonuniformWordINDCPA_isNonuniformPrivate_gmMatrixTwoParam`: generic two-parameter nonuniform
  privacy across all polynomially bounded size schedules from `Encryption.NonuniformWordINDCPA`.

## Scope and modeling boundaries

* **Honest-party efficiency**: two-parameter honest-party efficiency certificates (`IsEfficient`
  taking both `1^κ` and `N`) are not defined or proved here and remain open under #12909.
* **Modulus generator & QR assumption (#5293 §3, #5578)**: correctness, communication, uniform
  chosen-index privacy, and nonuniform privacy are parameterized by a caller-supplied modulus
  generator `gen` under `QuadraticResiduosityHard` or `NonuniformQuadraticResiduosityHard`.
* **Source locators**: full proceedings text of [KushilevitzOstrovsky1997] was not locally
  inspected (`manual/sources.md#kushilevitzostrovsky1997`); no internal theorem numbers are
  claimed.

## References

This module is an **original** two-parameter instantiation extending
`CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicali`, motivated by
[KushilevitzOstrovsky1997], Section 3.1 (no internal theorem numbers are claimed).

* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Strict sublinearity of `gmMatrixWireBound` at side `ceilSqrt N`: whenever
`8 * K + 6 ≤ ceilSqrt N`, the worst-case wire bound is strictly less than `N`. -/
theorem gmMatrixWireBound_ceilSqrt_lt {N K : ℕ} (h : 8 * K + 6 ≤ ceilSqrt N) :
    gmMatrixWireBound (ceilSqrt N) (ceilSqrt N) K < N := by
  have hN : (ceilSqrt N - 1) ^ 2 < N :=
    sq_ceilSqrt_sub_one_lt (lt_of_lt_of_le (by omega) (ceilSqrt_le N))
  set s := ceilSqrt N - 1
  have hs : ceilSqrt N = s + 1 := by omega
  rw [hs] at h ⊢
  simp only [gmMatrixWireBound]
  nlinarith

/-- Two-parameter 2D Goldwasser–Micali matrix single-server cPIR protocol: for any database length
`N`, zero-pad `x : Fin N → Bool` to a `ceilSqrt N × ceilSqrt N` square matrix and run
`gmMatrixCPIR`. -/
@[expose] noncomputable def gmMatrixTwoParam (keyGen : ℕ → ProbComp (List Bool × List Bool)) :
    SingleServerCPIRTwoParam :=
  SingleServerCPIRTwoParam.ofFixed fun N =>
    (gmMatrixCPIR keyGen (ceilSqrt N) (ceilSqrt N)).comap
      (padFlatToMatrixIdx N) (padFlatToMatrixDb N false) id

/-- The server query of `(gmMatrixTwoParam keyGen).toFamily N` at `i : Fin (N κ)` is the public-key
ciphertext query on the one-hot column selector
`oneHotNat (ceilSqrt (N κ)) (i.val % ceilSqrt (N κ))`. -/
theorem eval_serverQuery_gmMatrixTwoParam (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (N : ℕ → ℕ) (κ : ℕ) (i : Fin (N κ)) :
    ProbComp.eval (((gmMatrixTwoParam keyGen).toFamily N).serverQuery κ i) =
      ProbComp.eval (pkCiphertextQuery keyGen GoldwasserMicali.encryptWord κ
        (oneHotNat (ceilSqrt (N κ)) (i.val % ceilSqrt (N κ)))) := by
  rw [SingleServerCPIRTwoParam.serverQuery_toFamily, gmMatrixTwoParam,
    SingleServerCPIRTwoParam.ofFixed, ← SingleServerCPIR.serverQuery_eq,
    SingleServerCPIR.serverQuery_comap, eval_serverQuery_gmMatrixCPIR, oneHotBits_eq_oneHotNat,
    val_padFlatToMatrixIdx_snd]

/-! ### Correctness -/

/-- Perfect correctness of `gmMatrixTwoParam` under `GoldwasserMicali.keyGen` for all `(κ, N)`. -/
theorem isCorrect_gmMatrixTwoParam_keyGen (gen : ℕ → ProbComp GoldwasserMicali.KeyDesc) :
    (gmMatrixTwoParam (GoldwasserMicali.keyGen gen)).IsCorrect :=
  SingleServerCPIRTwoParam.isCorrect_ofFixed fun N =>
    (isCorrect_gmMatrixCPIR_keyGen gen (ceilSqrt N) (ceilSqrt N)).comap
      (padFlatToMatrixDb_padFlatToMatrixIdx N false)

/-- Perfect correctness of `gmMatrixTwoParam` under `GoldwasserMicali.blumKeyGen` for all `(κ, N)`
whenever `gen` draws Blum moduli. -/
theorem isCorrect_gmMatrixTwoParam_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q) :
    (gmMatrixTwoParam (GoldwasserMicali.blumKeyGen gen)).IsCorrect :=
  SingleServerCPIRTwoParam.isCorrect_ofFixed fun N =>
    (isCorrect_gmMatrixCPIR_blum hblum (ceilSqrt N) (ceilSqrt N)).comap
      (padFlatToMatrixDb_padFlatToMatrixIdx N false)

/-- `1 / 2 ^ κ`-statistical correctness of `gmMatrixTwoParam` under
`GoldwasserMicali.textbookKeyGen` for all `(κ, N)`. -/
theorem isStatCorrect_gmMatrixTwoParam_textbook (gen : ℕ → ProbComp ModulusDesc) :
    (gmMatrixTwoParam (GoldwasserMicali.textbookKeyGen gen)).IsStatCorrect fun κ _ =>
      1 / 2 ^ κ :=
  SingleServerCPIRTwoParam.isStatCorrect_ofFixed fun N =>
    (isStatCorrect_gmMatrixCPIR_textbook gen (ceilSqrt N) (ceilSqrt N)).comap
      (padFlatToMatrixDb_padFlatToMatrixIdx N false)

/-! ### Communication -/

/-- Worst-case communication bound `gmMatrixWireBound (ceilSqrt N) (ceilSqrt N) (sizeBound κ)` for
`gmMatrixTwoParam` under `blumKeyGen` for all `(κ, N)`. -/
theorem hasCommBound_gmMatrixTwoParam_blum {gen : ℕ → ProbComp ModulusDesc} {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) :
    (gmMatrixTwoParam (GoldwasserMicali.blumKeyGen gen)).HasCommBound fun κ N =>
      gmMatrixWireBound (ceilSqrt N) (ceilSqrt N) (sizeBound κ) :=
  SingleServerCPIRTwoParam.hasCommBound_ofFixed fun N =>
    (hasCommBound_gmMatrixCPIR_blum hupper (ceilSqrt N) (ceilSqrt N)).comap

/-- Worst-case communication bound `gmMatrixWireBound (ceilSqrt N) (ceilSqrt N) (sizeBound κ)` for
`gmMatrixTwoParam` under `textbookKeyGen` for all `(κ, N)`. -/
theorem hasCommBound_gmMatrixTwoParam_textbook {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) :
    (gmMatrixTwoParam (GoldwasserMicali.textbookKeyGen gen)).HasCommBound fun κ N =>
      gmMatrixWireBound (ceilSqrt N) (ceilSqrt N) (sizeBound κ) :=
  SingleServerCPIRTwoParam.hasCommBound_ofFixed fun N =>
    (hasCommBound_gmMatrixCPIR_textbook hupper (ceilSqrt N) (ceilSqrt N)).comap

/-! ### Privacy -/

private theorem isChosenIndexPrivate_gmMatrixTwoParam_of_indcpaOn
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    (hIND : ∀ s : ℕ → ℕ, ComputableInPolyTime s encUnary encUnary →
      Encryption.INDCPAOn (Encryption.validBoundedWords s) encBits keyGen
        GoldwasserMicali.encryptWord) :
    (gmMatrixTwoParam keyGen).IsChosenIndexPrivate := fun N hN =>
  SingleServerCPIRFamily.indcpaOn_chosenIndexPrivate_family
    (encodeWord := fun κ w => oneHotNat (ceilSqrt (N κ)) (ofBits w % ceilSqrt (N κ)))
    (hIND (fun κ => ceilSqrt (N κ)) (computableInPolyTime_ceilSqrt hN))
    (computableInPolyTime_ceilSqrtOneHot hN)
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords])
    (fun κ i => by
      simpa only [encFinNat_apply, ofBits_encNat] using
        eval_serverQuery_gmMatrixTwoParam keyGen N κ i)

/-- Two-parameter adaptive chosen-index privacy step toward #12909 for `gmMatrixTwoParam`
under `blumKeyGen` across all unary polynomial-time size schedules `N` (after
[KushilevitzOstrovsky1997], Section 3.1; parameterized by a modulus generator `gen` under
`QuadraticResiduosityHard`, #5293 §3 / #5578; uniform strict-PPT privacy model). -/
theorem isChosenIndexPrivate_gmMatrixTwoParam_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    (gmMatrixTwoParam (GoldwasserMicali.blumKeyGen gen)).IsChosenIndexPrivate :=
  isChosenIndexPrivate_gmMatrixTwoParam_of_indcpaOn fun _ hs =>
    GoldwasserMicali.indcpaOn_validBoundedWords_blumGoldwasserMicali hblum hsize hQR hs

/-- Two-parameter adaptive chosen-index privacy step toward #12909 for `gmMatrixTwoParam`
under `textbookKeyGen` across all unary polynomial-time size schedules `N` (after
[KushilevitzOstrovsky1997], Section 3.1; parameterized by a modulus generator `gen` under
`QuadraticResiduosityHard`, #5293 §3 / #5578; uniform strict-PPT privacy model). -/
theorem isChosenIndexPrivate_gmMatrixTwoParam_textbook {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    (gmMatrixTwoParam (GoldwasserMicali.textbookKeyGen gen)).IsChosenIndexPrivate :=
  isChosenIndexPrivate_gmMatrixTwoParam_of_indcpaOn fun _ hs =>
    GoldwasserMicali.indcpaOn_validBoundedWords_textbookGoldwasserMicali hsize hQR hs

private theorem isNonuniformPrivate_gmMatrixTwoParam_of_boundedWords
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    (hIND : ∀ s : ℕ → ℕ, PolynomiallyBounded s →
      Encryption.NonuniformINDCPAOn (Encryption.validBoundedWords s) encBits keyGen
        GoldwasserMicali.encryptWord) :
    (gmMatrixTwoParam keyGen).IsNonuniformPrivate := fun N hN =>
  SingleServerCPIRFamily.nonuniformINDCPAOn_isNonuniformPrivate
    (encodeIdx := fun κ (i : Fin (N κ)) => oneHotNat (ceilSqrt (N κ)) (i.val % ceilSqrt (N κ)))
    (hIND (fun κ => ceilSqrt (N κ)) (polynomiallyBounded_ceilSqrt hN))
    (fun i _ => polynomiallyBounded_encSilentOption_ceilSqrtOneHot hN i)
    (fun _ _ _ _ _ => by simp [Encryption.validBoundedWords])
    (eval_serverQuery_gmMatrixTwoParam keyGen N)

namespace NonuniformQuadraticResiduosityHard

open GoldwasserMicali.NonuniformQuadraticResiduosityHard

/-- Two-parameter nonuniform query privacy for `gmMatrixTwoParam` under `blumKeyGen` directly from
`NonuniformQuadraticResiduosityHard`, across every `PolynomiallyBounded` size schedule `N`
(computable or not), with no prime bit-length bounds. -/
theorem isNonuniformPrivate_gmMatrixTwoParam_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hQR : Cslib.Crypto.NonuniformQuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    (gmMatrixTwoParam (GoldwasserMicali.blumKeyGen gen)).IsNonuniformPrivate :=
  isNonuniformPrivate_gmMatrixTwoParam_of_boundedWords fun _ hs =>
    nonuniformINDCPAOn_validBoundedWords_blum hblum hQR hs

/-- Two-parameter nonuniform query privacy for `gmMatrixTwoParam` under `textbookKeyGen` directly
from `NonuniformQuadraticResiduosityHard`, across every `PolynomiallyBounded` size schedule `N`
(computable or not), with no Blum restriction or prime bit-length bounds. -/
theorem isNonuniformPrivate_gmMatrixTwoParam_textbook {gen : ℕ → ProbComp ModulusDesc}
    (hQR : Cslib.Crypto.NonuniformQuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    (gmMatrixTwoParam (GoldwasserMicali.textbookKeyGen gen)).IsNonuniformPrivate :=
  isNonuniformPrivate_gmMatrixTwoParam_of_boundedWords fun _ hs =>
    nonuniformINDCPAOn_validBoundedWords_textbook hQR hs

end NonuniformQuadraticResiduosityHard

/-- Under `Encryption.NonuniformWordINDCPA keyGen GoldwasserMicali.encryptWord`,
`gmMatrixTwoParam keyGen` satisfies `SingleServerCPIRTwoParam.IsNonuniformPrivate` across every
polynomially bounded size schedule `N` (computable or not). -/
theorem nonuniformWordINDCPA_isNonuniformPrivate_gmMatrixTwoParam
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    (hIND : Encryption.NonuniformWordINDCPA keyGen GoldwasserMicali.encryptWord) :
    (gmMatrixTwoParam keyGen).IsNonuniformPrivate := fun N hN =>
  SingleServerCPIRFamily.nonuniformWordINDCPA_isNonuniformPrivate
    (encodeIdx := fun κ (i : Fin (N κ)) => oneHotNat (ceilSqrt (N κ)) (i.val % ceilSqrt (N κ)))
    hIND
    (fun i _ => polynomiallyBounded_encSilentOption_ceilSqrtOneHot hN i)
    (fun _ _ _ => by simp)
    (eval_serverQuery_gmMatrixTwoParam keyGen N)

/- Concrete sublinearity check at non-square `N = 170` (`ceilSqrt 170 = 14`), prime cap `K = 1`:
`gmMatrixWireBound 14 14 1 = 155 < 170`. -/
private example : gmMatrixWireBound (ceilSqrt 170) (ceilSqrt 170) 1 < 170 :=
  gmMatrixWireBound_ceilSqrt_lt (by
    have h13 : 13 ≤ Nat.sqrt (170 - 1) := Nat.le_sqrt.mpr (by decide)
    simp only [ceilSqrt, show (170 : ℕ) ≠ 0 by decide, ↓reduceIte]
    omega)

end Cslib.Crypto.Protocols.PIR.Computational
