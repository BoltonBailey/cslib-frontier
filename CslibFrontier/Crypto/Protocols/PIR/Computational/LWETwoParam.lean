/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Nonuniform
public import CslibFrontier.Crypto.Protocols.PIR.Computational.LWE
public import CslibFrontier.Crypto.Protocols.PIR.Computational.TwoParam
public import CslibFrontier.Foundations.Data.BitString.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Protocols.PIR.Computational.LWENonuniform
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Parameter LWE / SimplePIR Block-Matrix cPIR

Instantiates `SingleServerCPIRTwoParam (Fin B → Bool)` with the stateless 2D LWE block-matrix
protocol `lweBlockMatrixCPIR` for arbitrary database lengths `N` (not only perfect squares),
tracked under #13761. A database `Fin N → Fin B → Bool` is zero-padded to a
`ceilSqrt N × ceilSqrt N` square matrix of `B`-bit integers via `padFlatToMatrixDb` and
`BitString.equivFin B`.

Because additive row error accumulates across `ceilSqrt N` columns, the LWE dimension `n κ N`,
modulus bit-width `w κ N`, and centered-binomial noise parameter `η κ N` may depend on both the
security parameter `κ` and the database length `N`. Choosing the canonical logarithmic width
`lweTwoParamWidth B N η = B + 1 + (ceilSqrt N * (2 ^ B - 1) * η).size` satisfies the zero-error
correctness inequality globally for every `(κ, N)` while keeping communication
`2 * ceilSqrt N * (n κ N + 1) * w κ N = O(√N · n · (B + log N + log η))`, strictly below the
`N * B`-bit database size once `3 * (n κ N + 1) * w κ N < (ceilSqrt N - 1) * B`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.lweTwoParamWidth`: minimal power-of-two modulus
  bit-width `B + 1 + (ceilSqrt N * (2 ^ B - 1) * η).size` guaranteeing zero-error correctness at
  every `(κ, N)`.
* `Cslib.Crypto.Protocols.PIR.Computational.lweBlockTwoParam`: the two-parameter 2D LWE
  block-matrix cPIR protocol over `Fin N → Fin B → Bool`.

## Main results

* `noise_bound_lt_two_pow_lweTwoParamWidth`, `polynomiallyBounded_lweTwoParamWidth`:
  correctness-margin bound and polynomial growth of `lweTwoParamWidth`.
* `eval_serverQuery_lweBlockTwoParam`: server-query law on any size schedule `N`.
* `isCorrect_lweBlockTwoParam`, `isCorrect_lweBlockTwoParam_canonical`: exact zero-error
  correctness for every `(κ, N)`.
* `hasCommBound_lweBlockTwoParam`, `lweBlockTwoParamComm_le_sqrt`,
  `lweBlockTwoParamComm_lt_dbBits`: worst-case wire bound `2 * ceilSqrt N * (n κ N + 1) * w κ N`
  and strict sublinearity below `N * B`.
* `isChosenIndexPrivate_lweBlockTwoParam`: two-parameter adaptive chosen-index privacy across unary
  polynomial-time schedules under uniform `DecisionLWE`.
* `nonuniformDecisionLWE_isNonuniformPrivate_lweBlockTwoParam`: two-parameter nonuniform query
  privacy across all `PolynomiallyBounded` schedules directly from `NonuniformDecisionLWE`.

## Scope and modeling boundaries

* **Honest-party efficiency**: two-parameter honest-party efficiency certificates (`IsEfficient`
  taking both `1^κ` and `N`) remain open under #12909.
* **Stateless one-round model**: like `lweBlockMatrixCPIR` and `lweBlockFamily`, each query carries
  a fresh public matrix `A` inside the `SingleServerCPIRTwoParam` one-round interface.

## References

This module is an **original** two-parameter instantiation extending
`CslibFrontier.Crypto.Protocols.PIR.Computational.LWE` and `LWEFamily`, motivated by SimplePIR,
Regev, and Kushilevitz–Ostrovsky (no internal theorem numbers from
[HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023] are claimed).

* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023,
  pp. 3889–3905.
* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009], JACM 56(6) (2009), Article 34, pp. 1–40.
* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Canonical Logarithmic Modulus Bit-Width -/

/-- Minimal power-of-two modulus bit-width guaranteeing zero-error correctness of
`lweBlockTwoParam` at block width `B`, database length `N`, and noise bound `η`:
`B + 1 + (ceilSqrt N * (2 ^ B - 1) * η).size`. -/
@[expose] def lweTwoParamWidth (B N η : ℕ) : ℕ :=
  B + 1 + (ceilSqrt N * (2 ^ B - 1) * η).size

/-- For an empty database `N = 0`, `lweTwoParamWidth B 0 η = B + 1`. -/
@[simp, scoped grind =] theorem lweTwoParamWidth_zero_len (B η : ℕ) :
    lweTwoParamWidth B 0 η = B + 1 := by
  simp [lweTwoParamWidth]

/-- For zero noise `η = 0`, `lweTwoParamWidth B N 0 = B + 1`. -/
@[simp, scoped grind =] theorem lweTwoParamWidth_zero_noise (B N : ℕ) :
    lweTwoParamWidth B N 0 = B + 1 := by
  simp [lweTwoParamWidth]

/-- The block width `B` is strictly below `lweTwoParamWidth B N η`. -/
theorem lt_lweTwoParamWidth (B N η : ℕ) : B < lweTwoParamWidth B N η := by
  unfold lweTwoParamWidth
  omega

scoped grind_pattern lt_lweTwoParamWidth => lweTwoParamWidth B N η

/-- The row-error margin `2 ^ (B + 1) * (ceilSqrt N * (2 ^ B - 1) * η)` fits strictly below
`2 ^ lweTwoParamWidth B N η` for every `B, N, η`. -/
theorem noise_bound_lt_two_pow_lweTwoParamWidth (B N η : ℕ) :
    2 ^ (B + 1) * (ceilSqrt N * (2 ^ B - 1) * η) < 2 ^ lweTwoParamWidth B N η := by
  rw [lweTwoParamWidth, pow_add 2 (B + 1)]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (Nat.two_pow_pos _)

/-- `lweTwoParamWidth B (N κ) (η κ)` is polynomially bounded whenever `N` and `η` are. -/
theorem polynomiallyBounded_lweTwoParamWidth (B : ℕ) {N η : ℕ → ℕ}
    (hN : PolynomiallyBounded N) (hη : PolynomiallyBounded η) :
    PolynomiallyBounded fun κ => lweTwoParamWidth B (N κ) (η κ) := by
  refine ((PolynomiallyBounded.const (B + 1)).add
    (((polynomiallyBounded_ceilSqrt hN).mul (.const (2 ^ B - 1))).mul hη)).mono_of_le fun κ => ?_
  simpa only [lweTwoParamWidth] using
    Nat.add_le_add_left (Nat.size_le.mpr Nat.lt_two_pow_self) (B + 1)

/-! ### Protocol Definition -/

/-- Two-parameter 2D LWE block-matrix single-server cPIR protocol: for any database length `N`,
zero-pad `x : Fin N → Fin B → Bool` to a `ceilSqrt N × ceilSqrt N` square matrix of `B`-bit
integers via `BitString.equivFin B` and run `lweBlockMatrixCPIR` with parameters
`(n κ N, w κ N, η κ N)`. -/
@[expose] noncomputable def lweBlockTwoParam (n w η : ℕ → ℕ → ℕ) (B : ℕ) :
    SingleServerCPIRTwoParam (Fin B → Bool) :=
  SingleServerCPIRTwoParam.ofFixed fun N =>
    (lweBlockMatrixCPIR (fun κ => n κ N) (fun κ => w κ N) (fun κ => η κ N)
      (ceilSqrt N) (ceilSqrt N) B).comap
      (padFlatToMatrixIdx N)
      (fun x p => BitString.equivFin B (padFlatToMatrixDb N (fun _ => false) x p))
      (BitString.equivFin B).symm

/-- The server query of `(lweBlockTwoParam n w η B).toFamily N` at `i : Fin (N κ)` is the encoded
real LWE matrix with a scaled unit added to column `0` of row `i.val % ceilSqrt (N κ)`. -/
theorem eval_serverQuery_lweBlockTwoParam (n w η : ℕ → ℕ → ℕ) (B : ℕ) (N : ℕ → ℕ) (κ : ℕ)
    (i : Fin (N κ)) :
    ProbComp.eval (((lweBlockTwoParam n w η B).toFamily N).serverQuery κ i) =
      (LWE.realEnsemble (fun k => n k (N k)) (fun k => ceilSqrt (N k)) (fun k => w k (N k))
        (fun k => LWE.noiseLaw (w k (N k)) (η k (N k))) κ).map
        (addScaleToCol0 (n κ (N κ)) (ceilSqrt (N κ)) (w κ (N κ)) B (i.val % ceilSqrt (N κ))) := by
  rw [SingleServerCPIRTwoParam.serverQuery_toFamily, lweBlockTwoParam,
    SingleServerCPIRTwoParam.ofFixed, ← SingleServerCPIR.serverQuery_eq,
    SingleServerCPIR.serverQuery_comap, eval_serverQuery_lweBlockMatrixCPIR,
    val_padFlatToMatrixIdx_snd]
  rfl

/-! ### Correctness -/

/-- Exact zero-error correctness of `lweBlockTwoParam` for every `(κ, N)` whenever `B < w κ N` and
`2 ^ (B + 1) * (ceilSqrt N * (2 ^ B - 1) * η κ N) < 2 ^ w κ N`. -/
theorem isCorrect_lweBlockTwoParam {n w η : ℕ → ℕ → ℕ} {B : ℕ}
    (h : ∀ κ N, B < w κ N ∧ 2 ^ (B + 1) * (ceilSqrt N * (2 ^ B - 1) * η κ N) < 2 ^ w κ N) :
    (lweBlockTwoParam n w η B).IsCorrect :=
  SingleServerCPIRTwoParam.isCorrect_ofFixed fun N =>
    (isCorrect_lweBlockMatrixCPIR fun κ => h κ N).comap fun x i => by simp

/-- Unconditional exact zero-error correctness of `lweBlockTwoParam` with the canonical logarithmic
modulus bit-width `lweTwoParamWidth B N (η κ N)` for every `(κ, N)` and arbitrary `n, η, B`. -/
theorem isCorrect_lweBlockTwoParam_canonical (n η : ℕ → ℕ → ℕ) (B : ℕ) :
    (lweBlockTwoParam n (fun κ N => lweTwoParamWidth B N (η κ N)) η B).IsCorrect :=
  isCorrect_lweBlockTwoParam fun κ N =>
    ⟨lt_lweTwoParamWidth B N (η κ N), noise_bound_lt_two_pow_lweTwoParamWidth B N (η κ N)⟩

/-! ### Communication -/

/-- Worst-case one-round wire bound `2 * ceilSqrt N * (n κ N + 1) * w κ N` bits for
`lweBlockTwoParam` at every `(κ, N)`. -/
theorem hasCommBound_lweBlockTwoParam (n w η : ℕ → ℕ → ℕ) (B : ℕ) :
    (lweBlockTwoParam n w η B).HasCommBound fun κ N =>
      2 * ceilSqrt N * (n κ N + 1) * w κ N :=
  SingleServerCPIRTwoParam.hasCommBound_ofFixed fun N =>
    ((hasCommBound_lweBlockMatrixCPIR (fun κ => n κ N) (fun κ => w κ N) (fun κ => η κ N)
      (ceilSqrt N) (ceilSqrt N) B).comap).mono fun κ => by linarith

/-- The two-parameter LWE wire bound is `O(√N · n · w)`:
`2 * ceilSqrt N * (n + 1) * w ≤ 2 * (Nat.sqrt N + 1) * (n + 1) * w`. -/
theorem lweBlockTwoParamComm_le_sqrt (N n w : ℕ) :
    2 * ceilSqrt N * (n + 1) * w ≤ 2 * (Nat.sqrt N + 1) * (n + 1) * w :=
  Nat.mul_le_mul_right w (Nat.mul_le_mul_right (n + 1)
    (Nat.mul_le_mul_left 2 (ceilSqrt_le_sqrt_add_one N)))

/-- Strict sublinearity of `lweBlockTwoParam` against total database bit size `N * B` for
arbitrary (including non-square) `N`: whenever `3 * (n + 1) * w < (ceilSqrt N - 1) * B`, the
worst-case wire bound `2 * ceilSqrt N * (n + 1) * w` is strictly less than `N * B`. -/
theorem lweBlockTwoParamComm_lt_dbBits {N n w B : ℕ}
    (h : 3 * (n + 1) * w < (ceilSqrt N - 1) * B) :
    2 * ceilSqrt N * (n + 1) * w < N * B :=
  lt_mul_of_ceilSqrt_sub_one_mul h fun s hcs => by
    rw [hcs]
    have h2 : 2 * (s ^ 2 + s) ≤ 3 * (s ^ 2 + 1) := by rcases s with _ | s <;> nlinarith
    calc s * (2 * (s + 1) * (n + 1) * w) = 2 * (s ^ 2 + s) * ((n + 1) * w) := by ring
      _ ≤ 3 * (s ^ 2 + 1) * ((n + 1) * w) := Nat.mul_le_mul_right _ h2
      _ = (s ^ 2 + 1) * (3 * (n + 1) * w) := by ring

/-! ### Privacy -/

/-- Two-parameter adaptive chosen-index computational privacy of `lweBlockTwoParam` across all
unary polynomial-time size schedules `N` under uniform `DecisionLWE`. -/
theorem isChosenIndexPrivate_lweBlockTwoParam {n w η : ℕ → ℕ → ℕ} (B : ℕ)
    (hLWE : ∀ N : ℕ → ℕ, ComputableInPolyTime N encUnary encUnary →
      DecisionLWE (fun κ => n κ (N κ)) (fun κ => ceilSqrt (N κ)) (fun κ => w κ (N κ))
        (fun κ => LWE.noiseLaw (w κ (N κ)) (η κ (N κ))))
    (hn : ∀ N : ℕ → ℕ, ComputableInPolyTime N encUnary encUnary →
      ComputableInPolyTime (fun κ => n κ (N κ)) encUnary encUnary)
    (hw : ∀ N : ℕ → ℕ, ComputableInPolyTime N encUnary encUnary →
      ComputableInPolyTime (fun κ => w κ (N κ)) encUnary encUnary) :
    (lweBlockTwoParam n w η B).IsChosenIndexPrivate := fun N hN => by
  have hs := computableInPolyTime_ceilSqrt hN
  exact SingleServerCPIRFamily.decisionLWE_chosenIndexPrivate
    (B := fun _ => B) (colOf := fun κ word => ofBits word % ceilSqrt (N κ))
    (hLWE N hN) (hn N hN) hs (hw N hN) (ComputableInPolyTime.const B) (by realize_ppt)
    fun κ i => by
      simpa only [encFinNat_apply, ofBits_encNat] using
        eval_serverQuery_lweBlockTwoParam n w η B N κ i

/-- Two-parameter nonuniform query privacy of `lweBlockTwoParam` directly from
`NonuniformDecisionLWE`, across every `PolynomiallyBounded` size schedule `N` (computable or not),
whenever `n κ (N κ)` and `w κ (N κ)` remain polynomially bounded along `N`. -/
theorem nonuniformDecisionLWE_isNonuniformPrivate_lweBlockTwoParam {n w η : ℕ → ℕ → ℕ} (B : ℕ)
    (hLWE : ∀ N : ℕ → ℕ, PolynomiallyBounded N →
      NonuniformDecisionLWE (fun κ => n κ (N κ)) (fun κ => ceilSqrt (N κ)) (fun κ => w κ (N κ))
        (fun κ => LWE.noiseLaw (w κ (N κ)) (η κ (N κ))))
    (hn : ∀ N : ℕ → ℕ, PolynomiallyBounded N → PolynomiallyBounded fun κ => n κ (N κ))
    (hw : ∀ N : ℕ → ℕ, PolynomiallyBounded N → PolynomiallyBounded fun κ => w κ (N κ)) :
    (lweBlockTwoParam n w η B).IsNonuniformPrivate := fun N hN =>
  SingleServerCPIRFamily.nonuniformDecisionLWE_isNonuniformPrivate
    (colOf := fun κ (i : Fin (N κ)) => i.val % ceilSqrt (N κ))
    (hLWE N hN) (hn N hN) (polynomiallyBounded_ceilSqrt hN) (hw N hN)
    (eval_serverQuery_lweBlockTwoParam n w η B N)

end Cslib.Crypto.Protocols.PIR.Computational
