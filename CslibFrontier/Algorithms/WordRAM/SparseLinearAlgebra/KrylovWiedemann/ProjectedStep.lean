/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.Interface
public import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringSequence

import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.PolyEval
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import Mathlib.Tactic.Ring

/-!
# Deterministic Single-Projection Krylov Step on Word-RAM

This module implements and certifies the **deterministic single-projection Krylov step**
(`projectedKrylovStepCode`, `projectedKrylovStepProgram`), modeled after the scalar
coordinate-recurrence pass of [Wiedemann1986] using Berlekamp–Massey synthesis ([Massey1969];
[Berlekamp1968]).

This is an intermediate deterministic step taking a caller-supplied projection vector `u` and
checking the candidate. Status `1` certifies a solution, `2` a nonzero kernel vector, and
`0` gives no certificate. Wiedemann's randomized solver remains open (random
projection sampling, probabilistic success analysis over general `GF(q)`, and singular/nonsquare
preconditioners are not formalized here; tracked in #13029).

## Main definitions

* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.projectedKrylovStepVec`,
  `projectedKrylovStepStatus`,
  `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.projectedKrylovStepOutput`:
  candidate vector/status helpers and output list `[status, x_0, …, x_{n-1}]` with each `x_i < p`.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.projectedKrylovStepCode`,
  `projectedKrylovStepProgram`: structured and flat `Program .standard 32` realizations running
  from `State.init` in `O((n + 1)(n + m) + (n + 1) log p)` instructions. The structured code
  leaves final memory unchanged outside `10 * n + 24` cells starting at `CSR.dbase`.

## Intermediate deterministic step (not a Wiedemann headline; #13029)

* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.projectedKrylovStepOutput_sol_of_status_eq_one`,
  `decodeProjectedKrylovStatus_projectedKrylovStepOutput`,
  `decodeProjectedKrylovVec_projectedKrylovStepOutput`,
  `projectedKrylovStepOutput_kernel_of_status_eq_two`,
  `projectedKrylovStepOutput_status_eq_one_of_isKrylovSeparating`,
  `projectedKrylovStepOutput_status_eq_two_of_isKrylovSeparating`: output decoding and
  separation-conditional recovery specifications.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.projectedKrylovStepCode_exec`,
  `projectedKrylovStepProgram_executesList`, `projectedKrylovStepProgram_computesListInTime`,
  `not_readsWidth_projectedKrylovStepProgram`, `isRandFree_projectedKrylovStepProgram`:
  execution, `ExecutesList`, `ComputesListInTime`, width-independence, and determinism
  certificates.

## Implementation notes

* The layout reserves `10 * n + 24` cells starting at `CSR.dbase` for three stages:
  1. Generate `2 * n` scalar projections `u ⬝ᵥ (A^k *ᵥ b)` using ping-pong buffers
     (`wiedemannPass1Body`).
  2. Synthesize the reversed scalar minimal polynomial via `berlekampMasseyCode`.
  3. Evaluate `(aeval A h.divX) *ᵥ b` via `hornerRevCode`, scale when `h.coeff 0 ≠ 0`, and
     verify the candidate solution or kernel witness before packing the length-prefixed output.
* `projectedKrylovStepCode` stays unexposed; `projectedKrylovStepOutput`, `projectedKrylovStepVec`,
  `projectedKrylovStepStatus`, and `projectedKrylovStepProgram` carry `@[expose]`, while internal
  subroutine imports (`PolyEval`, `BerlekampMassey`, `Subroutines`) remain plain private imports.

## References

* [D. H. Wiedemann, *Solving sparse linear equations over finite fields*][Wiedemann1986]
* [J. L. Massey, *Shift-register synthesis and BCH decoding*][Massey1969]
* [E. R. Berlekamp, *Algebraic Coding Theory*][Berlekamp1968]
-/

public section

namespace Cslib.Algorithms.WordRAM.SparseLinearAlgebra

open Cslib.WordRAM Matrix Polynomial
open Cslib.LinearRecurringSeq (revPoly revPoly_coeff revPoly_pred_revPoly)
open Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal

/-! ## Output specification and decoding theorems -/

/-- Candidate solution or kernel vector produced by the scalar-recurrence pass on projection
`u`. -/
@[expose] noncomputable def projectedKrylovStepVec (S : SparseModPSystem) [Fact S.modulus.Prime]
    (u : Fin S.dim → ℕ) : Fin S.dim → ZMod S.modulus :=
  let uVec : Fin S.dim → ZMod S.modulus := fun i => (u i : ZMod S.modulus)
  let h := Cslib.LinearRecurringSeq.minpoly (fun k => uVec ⬝ᵥ ((S.toMatrix ^ k) *ᵥ S.toRhs))
  let z := (Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs
  if h.coeff 0 = 0 then z else (-h.coeff 0)⁻¹ • z

/-- Status code (`1` = solution, `2` = nonzero kernel vector, `0` = non-separating failure)
produced by the scalar-recurrence pass on projection `u`. -/
@[expose] noncomputable def projectedKrylovStepStatus (S : SparseModPSystem) [Fact S.modulus.Prime]
    (u : Fin S.dim → ℕ) : ℕ :=
  let uVec : Fin S.dim → ZMod S.modulus := fun i => (u i : ZMod S.modulus)
  let h := Cslib.LinearRecurringSeq.minpoly (fun k => uVec ⬝ᵥ ((S.toMatrix ^ k) *ᵥ S.toRhs))
  let x := projectedKrylovStepVec S u
  if h.coeff 0 = 0 then
    if x ≠ 0 ∧ S.toMatrix *ᵥ x = 0 then 2 else 0
  else
    if S.toMatrix *ᵥ x = S.toRhs then 1 else 0

/-- Canonical output word list `[status, x_0, …, x_{n-1}]` returned by `projectedKrylovStepProgram`
under `Cslib.WordRAM.ExecutesList`, with every vector entry `< S.modulus`. -/
@[expose] noncomputable def projectedKrylovStepOutput (S : SparseModPSystem) [Fact S.modulus.Prime]
    (u : Fin S.dim → ℕ) : List ℕ :=
  projectedKrylovStepStatus S u ::
    (List.finRange S.dim).map fun i => (projectedKrylovStepVec S u i).val

/-- Every vector entry of `projectedKrylovStepOutput S u` is a canonical residue `< S.modulus`. -/
theorem projectedKrylovStepOutput_entries_lt (S : SparseModPSystem) [Fact S.modulus.Prime]
    (u : Fin S.dim → ℕ) (i : Fin S.dim) :
    (projectedKrylovStepOutput S u)[i.val + 1]'(by simp [projectedKrylovStepOutput]) <
      S.modulus := by
  simp only [projectedKrylovStepOutput, List.getElem_cons_succ, List.getElem_map,
    List.getElem_finRange]
  exact ZMod.val_lt _

/-- The output word list `projectedKrylovStepOutput S u` has exact length `S.dim + 1`. -/
theorem projectedKrylovStepOutput_length (S : SparseModPSystem) [Fact S.modulus.Prime]
    (u : Fin S.dim → ℕ) :
    (projectedKrylovStepOutput S u).length = S.dim + 1 := by
  simp [projectedKrylovStepOutput]

/-- Decoding the status word of `projectedKrylovStepOutput S u` recovers
`projectedKrylovStepStatus S u`. -/
theorem decodeProjectedKrylovStatus_projectedKrylovStepOutput (S : SparseModPSystem)
    [Fact S.modulus.Prime] (u : Fin S.dim → ℕ) :
    decodeProjectedKrylovStatus (projectedKrylovStepOutput S u) =
      projectedKrylovStepStatus S u := by
  simp [decodeProjectedKrylovStatus, projectedKrylovStepOutput]

/-- Decoding the vector slice of `projectedKrylovStepOutput S u` recovers
`projectedKrylovStepVec S u`. -/
theorem decodeProjectedKrylovVec_projectedKrylovStepOutput (S : SparseModPSystem)
    [Fact S.modulus.Prime] (u : Fin S.dim → ℕ) :
    decodeProjectedKrylovVec S (projectedKrylovStepOutput S u) = projectedKrylovStepVec S u := by
  funext i
  simp [decodeProjectedKrylovVec, projectedKrylovStepOutput, List.getD_eq_getElem?_getD]

private theorem minpolySeq_eq_minpolyVec_of_isKrylovSeparating (S : SparseModPSystem)
    [Fact S.modulus.Prime] (u : Fin S.dim → ℕ)
    (hsep : IsKrylovSeparating S.toMatrix S.toRhs (fun i => (u i : ZMod S.modulus))) :
    Cslib.LinearRecurringSeq.minpoly
        (fun k => (fun i => (u i : ZMod S.modulus)) ⬝ᵥ ((S.toMatrix ^ k) *ᵥ S.toRhs)) =
      minpolyVec S.toMatrix S.toRhs :=
  eq_minpolyVec_of_isKrylovSeparating
    (Cslib.LinearRecurringSeq.monic_minpoly
      (Cslib.LinearRecurringSeq.minpoly_ne_zero (minpolyVec_monic S.toMatrix S.toRhs).ne_zero
        (aeval_shift_proj_minpolyVec S.toMatrix S.toRhs _)))
    (fun _ => Cslib.LinearRecurringSeq.minpoly_dvd_iff) hsep

/-- The decoded status word of `projectedKrylovStepOutput S u` is one of `0` (separating failure),
`1` (verified solution), or `2` (verified nonzero kernel witness). -/
theorem decodeProjectedKrylovStatus_projectedKrylovStepOutput_cases (S : SparseModPSystem)
    [Fact S.modulus.Prime] (u : Fin S.dim → ℕ) :
    decodeProjectedKrylovStatus (projectedKrylovStepOutput S u) = 0 ∨
      decodeProjectedKrylovStatus (projectedKrylovStepOutput S u) = 1 ∨
      decodeProjectedKrylovStatus (projectedKrylovStepOutput S u) = 2 := by
  rw [decodeProjectedKrylovStatus_projectedKrylovStepOutput]
  unfold projectedKrylovStepStatus
  dsimp only
  split_ifs <;> simp

/-- Whenever `projectedKrylovStepOutput S u` reports status `1`, its decoded vector solves
`S.toMatrix *ᵥ x = S.toRhs`. -/
theorem projectedKrylovStepOutput_sol_of_status_eq_one (S : SparseModPSystem)
    [Fact S.modulus.Prime] (u : Fin S.dim → ℕ)
    (h1 : decodeProjectedKrylovStatus (projectedKrylovStepOutput S u) = 1) :
    S.toMatrix *ᵥ decodeProjectedKrylovVec S (projectedKrylovStepOutput S u) = S.toRhs := by
  rw [decodeProjectedKrylovStatus_projectedKrylovStepOutput] at h1
  rw [decodeProjectedKrylovVec_projectedKrylovStepOutput]
  unfold projectedKrylovStepStatus at h1
  dsimp only at h1
  split_ifs at h1 with hc0 hker hsol <;> first | exact hsol | omega

/-- Whenever `projectedKrylovStepOutput S u` reports status `2`, its decoded vector is a nonzero
kernel witness of `S.toMatrix`. -/
theorem projectedKrylovStepOutput_kernel_of_status_eq_two (S : SparseModPSystem)
    [Fact S.modulus.Prime] (u : Fin S.dim → ℕ)
    (h2 : decodeProjectedKrylovStatus (projectedKrylovStepOutput S u) = 2) :
    decodeProjectedKrylovVec S (projectedKrylovStepOutput S u) ≠ 0 ∧
      S.toMatrix *ᵥ decodeProjectedKrylovVec S (projectedKrylovStepOutput S u) = 0 := by
  rw [decodeProjectedKrylovStatus_projectedKrylovStepOutput] at h2
  rw [decodeProjectedKrylovVec_projectedKrylovStepOutput]
  unfold projectedKrylovStepStatus at h2
  dsimp only at h2
  split_ifs at h2 with hc0 hker hsol <;> first | exact hker | omega

/-- Whenever `S.toMatrix` is invertible and `u` is Krylov-separating for `(S.toMatrix, S.toRhs)`,
`projectedKrylovStepOutput S u` reports status `1`. -/
theorem projectedKrylovStepOutput_status_eq_one_of_isKrylovSeparating (S : SparseModPSystem)
    [Fact S.modulus.Prime] (u : Fin S.dim → ℕ)
    (hdet : IsUnit S.toMatrix.det)
    (hsep : IsKrylovSeparating S.toMatrix S.toRhs (fun i => (u i : ZMod S.modulus))) :
    decodeProjectedKrylovStatus (projectedKrylovStepOutput S u) = 1 := by
  rw [decodeProjectedKrylovStatus_projectedKrylovStepOutput]
  unfold projectedKrylovStepStatus projectedKrylovStepVec
  dsimp only
  rw [minpolySeq_eq_minpolyVec_of_isKrylovSeparating S u hsep]
  have hc0 : (minpolyVec S.toMatrix S.toRhs).coeff 0 ≠ 0 :=
    minpolyVec_coeff_zero_ne_zero_of_isUnit_det S.toMatrix S.toRhs hdet
  have hsol := aeval_divX_sol S.toMatrix S.toRhs hc0
  simp only [hc0, ↓reduceIte, hsol]

/-- Whenever `u` is Krylov-separating for `(S.toMatrix, S.toRhs)` and
`(minpolyVec S.toMatrix S.toRhs).coeff 0 = 0`, `projectedKrylovStepOutput S u` reports
status `2`. -/
theorem projectedKrylovStepOutput_status_eq_two_of_isKrylovSeparating (S : SparseModPSystem)
    [Fact S.modulus.Prime] (u : Fin S.dim → ℕ)
    (hc0 : (minpolyVec S.toMatrix S.toRhs).coeff 0 = 0)
    (hsep : IsKrylovSeparating S.toMatrix S.toRhs (fun i => (u i : ZMod S.modulus))) :
    decodeProjectedKrylovStatus (projectedKrylovStepOutput S u) = 2 := by
  rw [decodeProjectedKrylovStatus_projectedKrylovStepOutput]
  unfold projectedKrylovStepStatus projectedKrylovStepVec
  dsimp only
  rw [minpolySeq_eq_minpolyVec_of_isKrylovSeparating S u hsep]
  have hker := aeval_divX_kernel_of_coeff_zero S.toMatrix S.toRhs hc0
  simp [hc0, hker]

/-! ## Word-RAM program construction -/

private def wiedemannPass1Body : Code .standard 32 :=
  let rP : Fin 32 := 2
  let rN : Fin 32 := 3
  let rU : Fin 32 := 5
  let rSeq : Fin 32 := 6
  let rV : Fin 32 := 7
  let rW : Fin 32 := 8
  let rK : Fin 32 := 9
  let rS0 : Fin 32 := 11
  let rS1 : Fin 32 := 12
  let rS2 : Fin 32 := 13
  let rS3 : Fin 32 := 14
  let rS4 : Fin 32 := 15
  ram[
    rS0 ← rN; rS1 ← rP; rS2 ← rV; rS3 ← rW;
    ⟪spmvCode.rename (embed11 (by decide))⟫;
    rS0 ← rV; rV ← rW; rW ← rS0; rS0 ← rN; rS1 ← rP; rS2 ← rU; rS3 ← rV;
    ⟪dotProdCode.rename (embed11 (by decide))⟫;
    rS0 ← rSeq + rK; *rS0 ← rS4; rS0 ← #1; rK ← rK + rS0
  ]

private def wiedemannPostBMVerify : Code .standard 32 :=
  let rP : Fin 32 := 2
  let rN : Fin 32 := 3
  let rDbase : Fin 32 := 4
  let rX : Fin 32 := 6
  let rV : Fin 32 := 7
  let rS0 : Fin 32 := 11
  let rS1 : Fin 32 := 12
  let rS2 : Fin 32 := 13
  let rS3 : Fin 32 := 14
  ram[
    rS0 ← rN; rS1 ← rP; rS2 ← rX; rS3 ← rV; ⟪spmvCode.rename (embed11 (by decide))⟫;
    rS0 ← rN; rS1 ← rV; rS2 ← rDbase; ⟪vecEqCode.rename (embed11 (by decide))⟫; rStatus ← rS3
  ]

private def wiedemannPostBMKernelVerify : Code .standard 32 :=
  let rP : Fin 32 := 2
  let rN : Fin 32 := 3
  let rX : Fin 32 := 6
  let rV : Fin 32 := 7
  let rS0 : Fin 32 := 11
  let rS1 : Fin 32 := 12
  let rS2 : Fin 32 := 13
  let rS3 : Fin 32 := 14
  ram[
    rS0 ← rN; rS1 ← rX; ⟪findNonzeroCode.rename (embed11 (by decide))⟫;
    if rS2 < rN then [
      rS0 ← rN; rS1 ← rP; rS2 ← rX; rS3 ← rV; ⟪spmvCode.rename (embed11 (by decide))⟫;
      rS0 ← rN; rS1 ← rV; ⟪findNonzeroCode.rename (embed11 (by decide))⟫;
      if rS2 = rN then [ rStatus ← #2 ] else [ rStatus ← #0 ]
    ] else [ rStatus ← #0 ]
  ]

private def wiedemannPostBMNz : Code .standard 32 :=
  ram[ ⟪scaleByNegInvCode⟫; ⟪wiedemannPostBMVerify⟫ ]

private def wiedemannPostBM : Code .standard 32 :=
  let rN : Fin 32 := 3
  let rDbase : Fin 32 := 4
  let rU : Fin 32 := 5
  let rX : Fin 32 := 6
  let rV : Fin 32 := 7
  let rW : Fin 32 := 8
  let rC : Fin 32 := 10
  let rS0 : Fin 32 := 11
  let rS1 : Fin 32 := 12
  let rS2 : Fin 32 := 13
  let rS3 : Fin 32 := 14
  let rS6 : Fin 32 := 17
  ram[
    rS0 ← #0;
    if rS6 = rS0 then [
      rS0 ← rN; rS1 ← rX; ⟪vecZeroCode.rename (embed11 (by decide))⟫;
      rS0 ← rN; rS1 ← rX; rS2 ← rDbase; ⟪vecEqCode.rename (embed11 (by decide))⟫; rStatus ← rS3
    ] else [
      rStatus ← rC; rDeg ← rS6; rS0 ← #1; rW ← rDeg - rS0; rU ← rX; rX ← rV; rV ← rC;
      ⟪hornerRevCode⟫;
      rS0 ← rN + rN; rX ← rDbase + rS0; rV ← rX + rN; rS0 ← rStatus + rDeg; rS0 ← *rS0; rS1 ← #0;
      if rS0 = rS1 then [ ⟪wiedemannPostBMKernelVerify⟫ ] else [ ⟪wiedemannPostBMNz⟫ ]
    ]
  ]

private def packWiedemannOutput : Code .standard 32 :=
  let rN : Fin 32 := 4
  let rDbase : Fin 32 := 5
  let rX : Fin 32 := 6
  let rS0 : Fin 32 := 11
  let rS1 : Fin 32 := 12
  let rS2 : Fin 32 := 13
  ram[
    rS0 ← #1; rN ← *rS0;
    rS1 ← #3; rS1 ← rN + rS1; rS2 ← *rS1;
    rDbase ← rS2 + rS2; rDbase ← rDbase + rN; rS1 ← #4; rDbase ← rDbase + rS1;
    rX ← rDbase + rN; rX ← rX + rN; rOut ← rX + rN;
    rS0 ← #1; rS1 ← rN + rS0; *rOut ← rS1;
    rS1 ← rOut + rS0; *rS1 ← rStatus;
    rS2 ← rS1 + rS0; rS0 ← rN; rS1 ← rX;
    ⟪vecCopyCode.rename (embed11 (by decide))⟫
  ]

private def wiedemannStreamCore : Code .standard 32 :=
  let rP : Fin 32 := 2
  let rN : Fin 32 := 3
  let rDbase : Fin 32 := 4
  let rU : Fin 32 := 5
  let rX : Fin 32 := 6
  let rV : Fin 32 := 7
  let rW : Fin 32 := 8
  let rSeq : Fin 32 := 9
  let rC : Fin 32 := 10
  let rS0 : Fin 32 := 11
  let rS1 : Fin 32 := 12
  let rS2 : Fin 32 := 13
  let rS3 : Fin 32 := 14
  let rS4 : Fin 32 := 15
  let rS5 : Fin 32 := 16
  let rS6 : Fin 32 := 17
  ram[
    rS0 ← #2; rP ← *rS0;
    rStatus ← #0; rS0 ← #1; rN ← *rS0; rS1 ← #0;
    if rN = rS1 then [ rStatus ← #1 ] else [
      rS2 ← #3; rS2 ← rN + rS2; rS3 ← *rS2;
      rDbase ← rS3 + rS3; rDbase ← rDbase + rN; rS2 ← #4; rDbase ← rDbase + rS2;
      rU ← rDbase + rN; rX ← rU + rN; rV ← rX + rN; rW ← rV + rN;
      rS0 ← rN; rS1 ← rDbase; rS2 ← rV; ⟪vecCopyCode.rename (embed11 (by decide))⟫;
      rS0 ← rN; rS1 ← rP; rS2 ← rU; rS3 ← rV; ⟪dotProdCode.rename (embed11 (by decide))⟫;
      rX ← rW + rN; *rX ← rS4; rSeq ← #1; rC ← rN + rN;
      while rSeq < rC do [ ⟪wiedemannPass1Body⟫ ];
      rSeq ← rX; rC ← rSeq + rN; rC ← rC + rN; rX ← rU + rN;
      rS0 ← rN; rS1 ← rP; rS2 ← rSeq; rS3 ← rC; rS6 ← #1; rS4 ← rC + rN; rS4 ← rS4 + rS6;
      rS5 ← rS4 + rN; rS5 ← rS5 + rS6;
      ⟪berlekampMasseyCode.rename (embed11 (by decide))⟫;
      rV ← rX + rN;
      ⟪wiedemannPostBM⟫
    ]
  ]

/-- Deterministic single-projection two-pass Krylov step on `WordRAM` (`Basis.standard`),
modeled after the scalar-recurrence pass of [Wiedemann1986] (not Wiedemann's randomized solver;
tracked in #13029): decodes `n`, `p`, CSR, `rhs`, and the caller-supplied projection `u` from
`Data.init (encodeProjectedKrylovInput S u)` and packs the length-prefixed output list
`[status, x_0, …, x_{n-1}]` at `rOut`. -/
def projectedKrylovStepCode : Code .standard 32 :=
  Code.seq wiedemannStreamCore packWiedemannOutput

/-- Compiled deterministic flat `WordRAM` program for the single-projection two-pass Krylov step
(after [Wiedemann1986], taking a caller-supplied projection vector rather than sampling random
projections; randomized Wiedemann is tracked in #13029), halting with the base address of the
length-prefixed output list in `rOut`. -/
@[expose] def projectedKrylovStepProgram : Program .standard 32 :=
  projectedKrylovStepCode.program rOut

/-! ## Execution and complexity proofs -/

private theorem wiedemann_time_arith {n m d p : ℕ} (hn : 1 ≤ n) (hd : d ≤ n)
    (hlg : 1 ≤ Nat.log 2 p) :
    (n - 1) * (13 * m + 21 * n + 27) + 13 * m + 32 * n + 9 * Nat.log 2 p + 77 + 1 +
      ((31 * d + 24) * n + d * (9 * Nat.log 2 p + 71) + 24) +
      1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
      ((2 * n - 1) * (13 * m + 19 * n + 31) + 2) +
      1 + 1 + 1 + 1 + (9 * n + 5) + 1 + 1 + 1 + 1 + (6 * n + 4) +
      1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 ≤
      projectedKrylovStepTime n m p - (6 * n + 24) := by
  apply Nat.le_sub_of_add_le
  unfold projectedKrylovStepTime spmvTime
  generalize Nat.log 2 p = lg at *
  have hbm_le : (31 * d + 24) * n + d * (9 * lg + 71) + 24 ≤
      (31 * n + 24) * n + n * (9 * lg + 71) + 24 := by
    have ha := Nat.mul_le_mul_right n (show 31 * d + 24 ≤ 31 * n + 24 by omega)
    have hb := Nat.mul_le_mul_right (9 * lg + 71) hd
    omega
  cases n with
  | zero => omega
  | succ n' =>
    have hs1 : 2 * (n' + 1) - 1 = 2 * n' + 1 := by omega
    have hs2 : n' + 1 - 1 = n' := by omega
    rw [hs1, hs2]
    have h3 : (3 * (n' + 1) + 2) * (19 * m + 14 * (n' + 1) + 12) + 92 * (n' + 1) ^ 2 +
        (n' + 1 + 1) * (18 * lg + 29) + 120 =
        (57 * n' + 95) * m + 134 * n' ^ 2 + 361 * n' + 400 + (18 * n' + 36) * lg := by ring
    have h4 : (2 * n' + 1) * (13 * m + 19 * (n' + 1) + 31) +
        n' * (13 * m + 21 * (n' + 1) + 27) +
        ((31 * (n' + 1) + 24) * (n' + 1) + (n' + 1) * (9 * lg + 71) + 24) +
        13 * m + 53 * (n' + 1) + 9 * lg + 157 =
        (39 * n' + 26) * m + 90 * n' ^ 2 + 377 * n' + 410 + (9 * n' + 18) * lg := by ring
    have hlg_ge : 9 * n' + 18 ≤ (9 * n' + 18) * lg := Nat.le_mul_of_pos_right _ hlg
    have hm_le : (39 * n' + 26) * m ≤ (57 * n' + 95) * m := Nat.mul_le_mul_right m (by omega)
    have hn_sq : n' ≤ n' ^ 2 := by
      rw [sq]
      exact Nat.le_mul_self n'
    have hsq_le : 90 * n' ^ 2 + 7 * n' ≤ 134 * n' ^ 2 := by omega
    have hlg_split : (18 * n' + 36) * lg = (9 * n' + 18) * lg + (9 * n' + 18) * lg := by ring
    omega

private theorem wiedemannPass1_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {uVec : Fin S.dim → ZMod S.modulus} (hn_pos : 0 < S.dim)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hu : HoldsVec (CSR.dbase S.dim S.rows + S.dim) S.dim S.modulus x.mem uVec)
    (hv0 : HoldsVec (CSR.dbase S.dim S.rows + 3 * S.dim) S.dim S.modulus x.mem S.toRhs)
    (hs0 : x.mem (CSR.dbase S.dim S.rows + 5 * S.dim) = (uVec ⬝ᵥ S.toRhs).val)
    (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim) (h4 : x.regs 4 = CSR.dbase S.dim S.rows)
    (h5 : x.regs 5 = CSR.dbase S.dim S.rows + S.dim)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 5 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim)
    (h8 : x.regs 8 = CSR.dbase S.dim S.rows + 4 * S.dim)
    (h9 : x.regs 9 = 1) (h10 : x.regs 10 = 2 * S.dim) :
    ∃ y, ExecWithin w (.loop (.lt 9 10) wiedemannPass1Body) x y
        ((2 * S.dim - 1) * (13 * CSR.m S.dim S.rows + 19 * S.dim + 31) + 2) ∧
      HoldsSeq (CSR.dbase S.dim S.rows + 5 * S.dim) (2 * S.dim) S.modulus y.mem
        (fun k => uVec ⬝ᵥ ((S.toMatrix ^ k) *ᵥ S.toRhs)) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + 3 * S.dim) (4 * S.dim)).footprint x.mem y.mem ∧
      y.regs 2 = S.modulus ∧ y.regs 3 = S.dim ∧ y.regs 4 = CSR.dbase S.dim S.rows ∧
      y.regs 5 = CSR.dbase S.dim S.rows + S.dim ∧
      y.regs 6 = CSR.dbase S.dim S.rows + 5 * S.dim := by
  set dbase := CSR.dbase S.dim S.rows
  let F := (Block.mk (dbase + 3 * S.dim) (4 * S.dim)).footprint
  have hu_f : Fits w (dbase + S.dim + S.dim) := hspace.of_le (by omega)
  have hw_f : Fits w (dbase + 3 * S.dim + S.dim + S.dim) := hspace.of_le (by omega)
  let P (k : ℕ) (z : Data 32) : Prop :=
    1 ≤ k ∧
    ((z.regs 7 = dbase + 3 * S.dim ∧ z.regs 8 = dbase + 3 * S.dim + S.dim) ∨
     (z.regs 7 = dbase + 3 * S.dim + S.dim ∧ z.regs 8 = dbase + 3 * S.dim)) ∧
    HoldsVec (z.regs 7) S.dim S.modulus z.mem ((S.toMatrix ^ (k - 1)) *ᵥ S.toRhs) ∧
    HoldsSeq (dbase + 5 * S.dim) k S.modulus z.mem
      (fun j => uVec ⬝ᵥ ((S.toMatrix ^ j) *ᵥ S.toRhs)) ∧
    Modifies F x.mem z.mem
  wram_loop_count P limit (2 * S.dim) cost (13 * CSR.m S.dim S.rows + 19 * S.dim + 29) [h9, h10]
  · refine ⟨Or.inl ⟨h7, by rw [h8]; omega⟩, ?_, ?_, Modifies.refl _ _⟩
    · rw [h7]
      simpa using hv0
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using hs0
  · intro k hk_lt r m hk ⟨hk_lo, hvw, hv_cur, hseq_cur, hzm⟩
    have hcsr_z := holdsCSR_frame hcsr (Block.le_of_mem_footprint (by omega)) hzm
    have hu_z := holdsVec_frame hu (Block.disj_right (by omega)) hzm
    obtain ⟨hf7, hf8, hvw_d, hw_ge, hw_sub, hvw_swap⟩ :=
      pingPong_bounds (bF := dbase + 3 * S.dim) (lF := 4 * S.dim) hvw hw_f le_rfl (by omega)
    wram_exec * [wiedemannPass1Body]
    wram_call (callSpmv S hmod hf7 hf8 (by omega) hvw_d
      (by wram_simp; exact hcsr_z) (by wram_simp; exact hv_cur)
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
      with z1 ⟨hv_next, hmod1, hfr1⟩
    wram_simp at hv_next hmod1
    have hk_sub : k - 1 + 1 = k := by omega
    rw [mulVec_mulVec, ← pow_succ', hk_sub] at hv_next
    have hu_z1 := holdsVec_frame hu_z (Block.disj_right (by omega)) hmod1
    have hseq_z1 := holdsSeq_frame hseq_cur
      (Block.disj_left (by rcases hvw with ⟨-, b⟩ | ⟨-, b⟩ <;> omega)) hmod1
    wram_exec *
    wram_call (callDotProd hmod hu_f hf8 hu_z1 hv_next
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame))
      with z2 ⟨hdot, hmem2, hfr2⟩
    wram_simp at hmem2
    have hfit_seqk : Fits w (dbase + 5 * S.dim + k) := hspace.of_le (by omega)
    have hfit_k1 : Fits w (k + 1) := hspace.of_le (by omega)
    wram_exec * [hk, hdot]
    wram_simp * [hk, hmem2]
    have hw_seq : Modifies F z1.mem (Function.update z1.mem (dbase + 5 * S.dim + k)
        (uVec ⬝ᵥ ((S.toMatrix ^ k) *ᵥ S.toRhs)).val) :=
      Modifies.write_of_owns ⟨by omega, by omega⟩ _
    refine ⟨hvw_swap, fun i => ?_, fun j hj => ?_,
      Modifies.trans_self (Modifies.trans_self hzm (Modifies.mono hw_sub hmod1)) hw_seq⟩
    · rw [Function.update_of_ne (by rcases hvw with ⟨-, b⟩ | ⟨-, b⟩ <;> omega)]
      exact hv_next i
    · by_cases hjk : j = k
      · subst hjk
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by omega)]
        exact hseq_z1 j (by omega)
  · rintro r m - ⟨-, -, -, hyseq, hym⟩
    exact ⟨le_rfl, hyseq, hym, by wram_simp [h2], by wram_simp [h3], by wram_simp [h4],
      by wram_simp [h5], by wram_simp [h6]⟩

private theorem wiedemannPostBMVerify_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {xSol : Fin S.dim → ZMod S.modulus} (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hb : HoldsVec (CSR.dbase S.dim S.rows) S.dim S.modulus x.mem S.toRhs)
    (hx : HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus x.mem xSol)
    (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim) (h4 : x.regs 4 = CSR.dbase S.dim S.rows)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim) :
    ∃ y, ExecWithin w wiedemannPostBMVerify x y
        (13 * CSR.m S.dim S.rows + 19 * S.dim + 22) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + 3 * S.dim) S.dim).footprint x.mem y.mem ∧
      HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus y.mem xSol ∧
      y.regs rStatus = (if S.toMatrix *ᵥ xSol = S.toRhs then 1 else 0) ∧
      (y.regs rStatus = 1 → S.toMatrix *ᵥ decodeVec S y = S.toRhs) ∧
      (y.regs rStatus = 2 → decodeVec S y ≠ 0 ∧ S.toMatrix *ᵥ decodeVec S y = 0) ∧
      (S.toMatrix *ᵥ xSol = S.toRhs → y.regs rStatus = 1) := by
  set dbase := CSR.dbase S.dim S.rows
  have hfit_1 : Fits w 1 := hmod.of_le (by omega)
  wram_exec * [wiedemannPostBMVerify]
  wram_call (callSpmv S (outBase := dbase + 3 * S.dim) hmod
    (hspace.of_le (by omega)) (hspace.of_le (by omega)) (by omega) (Or.inr (by omega)) hcsr hx
    (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
    with z4 ⟨hz4_v, hmod4, hfr4⟩
  wram_simp at hz4_v hmod4
  wram_exec *
  wram_call (callVecEq (n := S.dim) (aBase := dbase + 3 * S.dim) (bBase := dbase) hfit_1
    (hspace.of_le (by omega)) (hspace.of_le (by omega))
    (by wram_simp) (by wram_simp) (by wram_simp)) with z5 ⟨heq_iff, hle1, hz5_mem, hfr5⟩
  wram_simp at heq_iff hz5_mem
  have hz5_x := hz5_mem.symm ▸ holdsVec_frame hx (Block.disj_right (by omega)) hmod4
  have hb_z4 := holdsVec_frame hb (Block.disj_right (by omega)) hmod4
  obtain ⟨hst_iff, hst_eq⟩ := vecEq_of_holdsVec hz4_v hb_z4 heq_iff hle1
  wram_exec *
  exact ⟨by simpa [hz5_mem] using hmod4, by simpa using hz5_x, by wram_simp [hst_eq],
    fun h1 => by
      rw [decodeVec_set, decodeVec_eq_of_holdsVec hz5_x]
      simpa using h1,
    fun h2' => by
      wram_simp at h2'
      split_ifs at h2'
      omega,
    fun hAx => by simp [hAx]⟩

private theorem wiedemannPostBMKernelVerify_exec {w : ℕ} (S : SparseModPSystem)
    [Fact S.modulus.Prime] {zVec : Fin S.dim → ZMod S.modulus}
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hz : HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus x.mem zVec)
    (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim) :
    ∃ y, ExecWithin w wiedemannPostBMKernelVerify x y (13 * CSR.m S.dim S.rows + 25 * S.dim + 32) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + 3 * S.dim) S.dim).footprint x.mem y.mem ∧
      HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus y.mem zVec ∧
      y.regs rStatus = (if zVec ≠ 0 ∧ S.toMatrix *ᵥ zVec = 0 then 2 else 0) := by
  set dbase := CSR.dbase S.dim S.rows
  have hfit_1 : Fits w 1 := hmod.of_le (by omega)
  have hx_f : Fits w (dbase + 2 * S.dim + S.dim) := hspace.of_le (by omega)
  have hv_f : Fits w (dbase + 3 * S.dim + S.dim) := hspace.of_le (by omega)
  wram_exec * [wiedemannPostBMKernelVerify]
  wram_call (callFindNonzero hfit_1 hx_f (by wram_simp) (by wram_simp))
    with z2 ⟨hz2_le, hz2_z, hz2_nz, hz2_mem, hfr2⟩
  wram_simp at hz2_z hz2_nz hz2_mem
  obtain ⟨hz_eq0, hz_ne0⟩ := holdsVec_eq_zero_iff_findNonzero hz hz2_z hz2_nz
  by_cases hnz : z2.regs 13 < S.dim
  · wram_exec * [hnz]
    wram_call (callSpmv S hmod hx_f hv_f (by omega) (Or.inr (by omega))
      (hz2_mem.symm ▸ hcsr) (hz2_mem.symm ▸ hz)
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
      with z3 ⟨hz3_v, hmod3, hfr3⟩
    wram_simp at hz3_v hmod3
    wram_exec *
    wram_call (callFindNonzero hfit_1 hv_f (by wram_simp) (by wram_simp))
      with z4 ⟨hz4_le, hz4_z, hz4_nz, hz4_mem, hfr4⟩
    wram_simp at hz4_z hz4_nz hz4_mem
    obtain ⟨hAz_eq0, hAz_ne0⟩ := holdsVec_eq_zero_iff_findNonzero hz3_v hz4_z hz4_nz
    have hz4_x := hz4_mem.symm ▸ holdsVec_frame (hz2_mem.symm ▸ hz)
      (Block.disj_right (by omega)) hmod3
    wram_exec *
    · exact ⟨by simpa [hz4_mem, hz2_mem] using hmod3, by simpa using hz4_x,
        by simp [hz_ne0 hnz, hAz_eq0 (by omega)]⟩
    · exact ⟨by simpa [hz4_mem, hz2_mem] using hmod3, by simpa using hz4_x,
        by simp [hAz_ne0 (by omega)]⟩
  · wram_exec * [hnz]
    exact ⟨by simpa [hz2_mem] using Modifies.refl _ x.mem, by simpa [hz2_mem] using hz,
      by simp [hz_eq0 (by omega)]⟩

private theorem wiedemannPostBMNz_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {h : Polynomial (ZMod S.modulus)} (hc0 : h.coeff 0 ≠ 0)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hb : HoldsVec (CSR.dbase S.dim S.rows) S.dim S.modulus x.mem S.toRhs)
    (hx : HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus x.mem
      ((Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs))
    (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim) (h4 : x.regs 4 = CSR.dbase S.dim S.rows)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim)
    (h11 : x.regs 11 = (h.coeff 0).val) :
    ∃ y, ExecWithin w wiedemannPostBMNz x y
        (13 * CSR.m S.dim S.rows + 26 * S.dim + 9 * Nat.log 2 S.modulus + 47) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + 2 * S.dim) (2 * S.dim)).footprint x.mem y.mem ∧
      HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus y.mem
        ((-h.coeff 0)⁻¹ • ((Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs)) ∧
      y.regs rStatus =
        (if S.toMatrix *ᵥ ((-h.coeff 0)⁻¹ • ((Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs)) =
          S.toRhs then 1 else 0) ∧
      (y.regs rStatus = 1 → S.toMatrix *ᵥ decodeVec S y = S.toRhs) ∧
      (y.regs rStatus = 2 → decodeVec S y ≠ 0 ∧ S.toMatrix *ᵥ decodeVec S y = 0) ∧
      (h = minpolyVec S.toMatrix S.toRhs → y.regs rStatus = 1) := by
  set dbase := CSR.dbase S.dim S.rows
  obtain ⟨z3, he1, hz3_x, hmod3, hfr3⟩ :=
    scaleByNegInvCode_exec S hc0 hmod hspace hx h2 h3 h6 h11
  obtain ⟨y, he2, hmod4, hy_x, hy_st, hst1, hst2, hst_ok⟩ :=
    wiedemannPostBMVerify_exec S hmod hspace
    (holdsCSR_frame hcsr (Block.le_of_mem_footprint (by omega)) hmod3)
    (holdsVec_frame hb (Block.disj_right (by omega)) hmod3) hz3_x
    ((hfr3 2 (by decide)).trans h2) ((hfr3 3 (by decide)).trans h3)
    ((hfr3 4 (by decide)).trans h4) ((hfr3 6 (by decide)).trans h6)
    ((hfr3 7 (by decide)).trans h7)
  refine ⟨y, (he1.seq he2).mono (by omega),
    Modifies.trans_self (Modifies.of_block_subset le_rfl (by omega) hmod3)
      (Modifies.of_block_subset (by omega) (by omega) hmod4),
    hy_x, hy_st, hst1, hst2, fun hheq => hst_ok ?_⟩
  have hAz := mulVec_aeval_divX_eq S.toMatrix S.toRhs
    (hheq ▸ aeval_minpolyVec_mulVec S.toMatrix S.toRhs)
  rw [mulVec_smul, hAz, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hc0), one_smul]

private theorem wiedemannPostBM_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {uVec : Fin S.dim → ZMod S.modulus} {h : Polynomial (ZMod S.modulus)}
    (hn_pos : 0 < S.dim) (hmon : h.Monic) (hdeg_le : h.natDegree ≤ S.dim)
    (hmin : ∀ g : Polynomial (ZMod S.modulus),
      h ∣ g ↔ Polynomial.aeval Cslib.LinearRecurringSeq.shift g
        (fun k => uVec ⬝ᵥ ((S.toMatrix ^ k) *ᵥ S.toRhs)) = 0)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hb : HoldsVec (CSR.dbase S.dim S.rows) S.dim S.modulus x.mem S.toRhs)
    (hC : HoldsPoly (CSR.dbase S.dim S.rows + 7 * S.dim) h.natDegree S.modulus x.mem
      (revPoly h.natDegree h))
    (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim) (h4 : x.regs 4 = CSR.dbase S.dim S.rows)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim)
    (h10 : x.regs 10 = CSR.dbase S.dim S.rows + 7 * S.dim)
    (h17 : x.regs 17 = h.natDegree) :
    ∃ y, ExecWithin w wiedemannPostBM x y
        ((S.dim - 1) * (13 * CSR.m S.dim S.rows + 21 * S.dim + 27) +
          13 * CSR.m S.dim S.rows + 32 * S.dim + 9 * Nat.log 2 S.modulus + 77) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + 2 * S.dim) (2 * S.dim)).footprint x.mem y.mem ∧
      HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus y.mem
        (if h.coeff 0 = 0 then (Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs
          else (-h.coeff 0)⁻¹ • ((Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs)) ∧
      y.regs rStatus =
        (if h.coeff 0 = 0 then
          (if (Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs ≠ 0 ∧
              S.toMatrix *ᵥ ((Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs) = 0 then 2 else 0)
        else
          (if S.toMatrix *ᵥ ((-h.coeff 0)⁻¹ •
              ((Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs)) = S.toRhs then 1 else 0)) ∧
      (y.regs rStatus = 1 → S.toMatrix *ᵥ decodeVec S y = S.toRhs) ∧
      (y.regs rStatus = 2 → decodeVec S y ≠ 0 ∧ S.toMatrix *ᵥ decodeVec S y = 0) ∧
      (IsUnit S.toMatrix.det → IsKrylovSeparating S.toMatrix S.toRhs uVec →
        y.regs rStatus = 1) := by
  set dbase := CSR.dbase S.dim S.rows
  let F := (Block.mk (dbase + 2 * S.dim) (2 * S.dim)).footprint
  have hfit_1 : Fits w 1 := hmod.of_le (by omega)
  have hb_f : Fits w (dbase + S.dim) := hspace.of_le (by omega)
  have hx_f : Fits w (dbase + 2 * S.dim + S.dim) := hspace.of_le (by omega)
  have hsep_eq := eq_minpolyVec_of_isKrylovSeparating hmon hmin
  by_cases hL0 : h.natDegree = 0
  -- Case 1: degree-0 recurrence (`h = 1`) — candidate solution is `0`, verified against `b`.
  · have hh1 : h = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hL0
    wram_exec * [wiedemannPostBM, h17.trans hL0]
    wram_call (callVecZero hfit_1 hx_f (by wram_simp) (by wram_simp))
      with z1 ⟨hz1_z, hmod1, hfr1⟩
    wram_simp at hz1_z hmod1
    wram_exec *
    wram_call (callVecEq hfit_1 hx_f hb_f (by wram_simp) (by wram_simp) (by wram_simp))
      with z2 ⟨heq_iff, hle1, hmem2, hfr2⟩
    wram_simp at heq_iff hmem2
    have hb_z1 := holdsVec_frame hb (Block.disj_right (by omega)) hmod1
    have hz_vec : HoldsVec (dbase + 2 * S.dim) S.dim S.modulus z1.mem 0 := fun i => by
      simpa using hz1_z i.val i.isLt
    obtain ⟨hst_iff, hst_eq⟩ := vecEq_of_holdsVec hz_vec hb_z1 heq_iff hle1
    wram_exec *
    exact ⟨by simpa [hmem2] using Modifies.of_block_subset le_rfl (by omega) hmod1,
      by simpa [hh1, Polynomial.divX_one, hmem2] using hz_vec,
      by simp [hh1, Polynomial.divX_one],
      fun h1 => by
        rw [decodeVec_eq_of_holdsVec (hmem2.symm ▸ hz_vec), mulVec_zero]
        simpa using h1,
      fun h2' => by
        wram_simp at h2'
        omega,
      fun _ hsep => by
        have h0 := aeval_minpolyVec_mulVec S.toMatrix S.toRhs
        rw [← hsep_eq hsep, hh1, map_one, one_mulVec] at h0
        simpa using h0.symm⟩
  -- Case 2: positive-degree recurrence — evaluate `h.divX(A) *ᵥ b` via Horner, then verify.
  · have hL_pos : 1 ≤ h.natDegree := by omega
    have hfit_Lm1 : Fits w (h.natDegree - 1) := hspace.of_le (by omega)
    wram_exec * [wiedemannPostBM, show x.regs 17 ≠ 0 by omega]
    wram_call (hornerRevCode_exec S (inBase := dbase) (outBase := dbase + 2 * S.dim)
      (tmpBase := dbase + 3 * S.dim) (cBase := dbase + 7 * S.dim) (K := h.natDegree - 1)
      (by simp [hmon.leadingCoeff]) hmod hb_f hx_f
      (hspace.of_le (by omega)) (hspace.of_le (by omega))
      (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) hcsr hb (fun j hj => hC.coeff_mem j (by omega))
      (by regs_frame) (by regs_frame) (by regs_frame) (by wram_simp) (by wram_simp) (by wram_simp)
      (by wram_simp)) with z1 ⟨hz1_x, hmod1, hz1_0, hz1_1, hz1_2, hz1_3, hz1_4⟩
    wram_simp at hz1_0 hz1_1 hz1_4
    have hmod1_F : Modifies F x.mem z1.mem :=
      Modifies.of_union_block_subset le_rfl (by omega) (by omega) (by omega) hmod1
    rw [revPoly_pred_revPoly hL_pos] at hz1_x
    have hcsr_z1 := holdsCSR_frame hcsr (Block.le_of_mem_footprint (by omega)) hmod1_F
    have hcL_val : z1.mem (dbase + 7 * S.dim + h.natDegree) = (h.coeff 0).val := by
      simpa [revPoly_coeff] using
        (hmod1_F _ (Block.notMem_footprint (by omega))).trans (hC.coeff_mem h.natDegree le_rfl)
    have h2N_eq : S.dim + S.dim = 2 * S.dim := by omega
    have h3n_eq : dbase + 2 * S.dim + S.dim = dbase + 3 * S.dim := by omega
    have hmul_le := Nat.mul_le_mul_right (13 * CSR.m S.dim S.rows + 21 * S.dim + 27)
      (show h.natDegree - 1 ≤ S.dim - 1 by omega)
    by_cases hc0 : h.coeff 0 = 0
    · wram_exec * [h2N_eq, h3n_eq, show z1.mem (dbase + 7 * S.dim + h.natDegree) = 0 by
        simpa [hc0] using hcL_val]
      wram_call (wiedemannPostBMKernelVerify_exec S hmod hspace hcsr_z1 hz1_x
        (by wram_simp [hz1_2]) (by wram_simp [hz1_3]) (by wram_simp [dbase]) (by wram_simp [dbase]))
        with z4 ⟨hmod4, hz4_x, hz4_st⟩
      wram_simp at hmod4
      refine ⟨by omega,
        Modifies.trans_self hmod1_F (Modifies.of_block_subset (by omega) (by omega) hmod4),
        by simpa [hc0] using hz4_x, by simpa [hc0] using hz4_st,
        fun h1' => by split_ifs at hz4_st <;> omega,
        fun h2' => by
          simp only [hz4_st, ite_eq_left_iff, OfNat.zero_ne_ofNat, imp_false, not_not] at h2'
          exact decodeVec_eq_of_holdsVec hz4_x ▸ h2',
        fun hdet hsep => False.elim <|
          (hsep_eq hsep ▸ minpolyVec_coeff_zero_ne_zero_of_isUnit_det _ _ hdet) hc0⟩
    · wram_exec * [h2N_eq, h3n_eq, hcL_val, (ZMod.val_ne_zero _).mpr hc0]
      wram_call (wiedemannPostBMNz_exec S hc0 hmod hspace hcsr_z1
        (holdsVec_frame hb (Block.disj_right (by omega)) hmod1_F) hz1_x
        (by wram_simp [hz1_2]) (by wram_simp [hz1_3]) (by wram_simp [hz1_4, dbase])
        (by wram_simp [dbase]) (by wram_simp [dbase]) (by wram_simp [hcL_val]))
        with z5 ⟨hmod5, hz5_x, hz5_st, hst1, hst2, hok⟩
      wram_simp at hmod5
      exact ⟨by omega, Modifies.trans_self hmod1_F hmod5,
        by simpa [hc0] using hz5_x, by simpa [hc0] using hz5_st,
        hst1, hst2, fun _ hsep => hok (hsep_eq hsep)⟩

private theorem packWiedemannOutput_exec {w status : ℕ} (S : SparseModPSystem)
    {xVec : Fin S.dim → ZMod S.modulus}
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hx : HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus x.mem xVec)
    (hst : x.regs rStatus = status) :
    ∃ y, ExecWithin w packWiedemannOutput x y (6 * S.dim + 24) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + 3 * S.dim) (S.dim + 2)).footprint x.mem y.mem ∧
      y.regs rStatus = status ∧ y.regs rOut = CSR.dbase S.dim S.rows + 3 * S.dim ∧
      HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus y.mem xVec ∧
      outputList y.mem (y.regs rOut) =
        status :: (List.finRange S.dim).map fun i => (xVec i).val := by
  obtain ⟨hfit_1, -, hfit_3, hfit_4, hmem1, hmem_m, hdbase_eq, hfit_n3, hfit_2m, hfit_2mn,
    hfit_db⟩ := csr_dbase_layout S hcsr hspace
  set dbase := CSR.dbase S.dim S.rows
  set outBase := dbase + 3 * S.dim
  obtain ⟨hfit_1n, hfit_2n, hfit_3n, -, -, -, -, -, -, -, -, -, h2n_eq, h3n_eq, -, -, -, -, -⟩ :=
    layout_fits_10n dbase S.dim hspace
  wram_exec * [packWiedemannOutput, hmem1, hmem_m, hdbase_eq, h2n_eq, h3n_eq]
  have hw01 : Modifies (Block.mk outBase (S.dim + 2)).footprint x.mem
      (Function.update (Function.update x.mem outBase (S.dim + 1)) (outBase + 1) status) :=
    Modifies.trans_self (Modifies.write_of_owns ⟨by omega, by omega⟩ _)
      (Modifies.write_of_owns ⟨by omega, by omega⟩ _)
  wram_call (callVecCopy (len := S.dim) (srcBase := dbase + 2 * S.dim) (dstBase := outBase + 2)
    hfit_1 hfit_3n (hspace.of_le (by dsimp only [outBase]; omega))
    (Or.inr (by dsimp only [outBase]; omega)) (by wram_simp) (by wram_simp) (by wram_simp; rfl))
    with y ⟨hcop, hmod_c, hfr⟩
  wram_simp at hcop hmod_c
  have hmod_all : Modifies (Block.mk outBase (S.dim + 2)).footprint x.mem y.mem :=
    Modifies.trans_self hw01 (Modifies.of_block_subset (by omega) (by omega) hmod_c)
  have hy_out : y.regs rOut = outBase := by regs_frame
  refine ⟨by wram_simp; omega, hmod_all, by regs_frame, hy_out,
    holdsVec_frame hx (Block.disj_right (by dsimp only [outBase]; omega)) hmod_all, ?_⟩
  rw [hy_out, outputList_eq_iff]
  refine ⟨?_, fun ⟨k, hk⟩ => ?_⟩
  · rw [hmod_c _ (Block.notMem_footprint (by omega)), Function.update_of_ne (by omega),
      Function.update_self]
    simp
  · cases k with
    | zero =>
      dsimp only [Block.read]
      have haddr : outBase + 1 + 0 = outBase + 1 := by omega
      rw [haddr, hmod_c _ (Block.notMem_footprint (by omega)), Function.update_self]
      rfl
    | succ j =>
      have hj : j < S.dim := by
        simp only [List.length_cons, List.length_map, List.length_finRange] at hk
        omega
      dsimp only [Block.read]
      have haddr : outBase + 1 + (j + 1) = outBase + 2 + j := by omega
      rw [haddr, hcop j hj]
      wram_simp
      rw [hx ⟨j, hj⟩]
      simp [List.getElem_cons_succ]

private theorem wiedemannStreamCore_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    (u : Fin S.dim → ℕ) (hcan : S.IsCanonical) (hu_lt : ∀ i : Fin S.dim, u i < S.modulus)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24)) :
    ∃ y, ExecWithin w wiedemannStreamCore (Data.init (encodeProjectedKrylovInput S u)) y
      (projectedKrylovStepTime S.dim (CSR.m S.dim S.rows) S.modulus - (6 * S.dim + 24)) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows) (10 * S.dim + 24)).footprint
        (Data.init (encodeProjectedKrylovInput S u) : Data 32).mem y.mem ∧
      HoldsCSR S y.mem ∧
      HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus y.mem
        (projectedKrylovStepVec S u) ∧
      y.regs rStatus = projectedKrylovStepStatus S u ∧
      (y.regs rStatus = 1 → S.toMatrix *ᵥ decodeVec S y = S.toRhs) ∧
      (y.regs rStatus = 2 → decodeVec S y ≠ 0 ∧ S.toMatrix *ᵥ decodeVec S y = 0) ∧
      (IsUnit S.toMatrix.det →
        IsKrylovSeparating S.toMatrix S.toRhs (fun i => (u i : ZMod S.modulus)) →
        y.regs rStatus = 1) := by
  have hcsr0 := holdsCSR_init_wiedemann S u hcan
  have hb0 := holdsVec_rhs_init_wiedemann S u hcan
  have hu0 := holdsVec_u_init_wiedemann S u hu_lt
  obtain ⟨hfit_1, hfit_2, hfit_3, hfit_4, hmem1, hmem_m, hdbase_eq, hfit_n3, hfit_2m, hfit_2mn,
    hfit_db⟩ := csr_dbase_layout S hcsr0 hspace
  set dbase := CSR.dbase S.dim S.rows with hdbase_def
  set x₀ : Data 32 := Data.init (encodeProjectedKrylovInput S u)
  let uVec : Fin S.dim → ZMod S.modulus := fun i => (u i : ZMod S.modulus)
  by_cases hn0 : S.dim = 0
  -- Trivial `n = 0` case: immediately return `status = 1`.
  · wram_exec * [wiedemannStreamCore, mem_two_init_wiedemann S u, hmem1, hn0]
    exact ⟨by unfold projectedKrylovStepTime spmvTime; omega, by wram_simp [Modifies.refl],
      hcsr0, fun i => Fin.elim0 (hn0 ▸ i),
      by simp [projectedKrylovStepStatus, Cslib.LinearRecurringSeq.minpoly_eq_one_iff.mpr
          (funext fun _ => by simp [dotProduct, hn0] :
            (fun k => (fun i => (u i : ZMod S.modulus)) ⬝ᵥ ((S.toMatrix ^ k) *ᵥ S.toRhs)) = 0),
        (funext fun i => Fin.elim0 (hn0 ▸ i) : S.toMatrix *ᵥ projectedKrylovStepVec S u = S.toRhs)],
      fun _ => funext fun i => Fin.elim0 (hn0 ▸ i),
      fun h2' => by wram_simp at h2', fun _ _ => by wram_simp⟩
  -- Phase 1: generate the `2 * n` projected Krylov sequence terms `u ⬝ᵥ (A^k *ᵥ b)`.
  · have hn_pos : 0 < S.dim := Nat.pos_of_ne_zero hn0
    obtain ⟨hfit_1n, hfit_2n, hfit_3n, hfit_4n, hfit_5n, -, -, -, -, -, -, -,
      h2n_eq, h3n_eq, h4n_eq, -, -, -, -⟩ := layout_fits_10n dbase S.dim hspace
    wram_exec * [wiedemannStreamCore, mem_two_init_wiedemann S u, hmem1, hn0,
      hmem_m, hdbase_eq, h2n_eq, h3n_eq, h4n_eq]
    wram_call (callVecCopy (len := S.dim) (srcBase := dbase) (dstBase := dbase + 3 * S.dim)
      hfit_1 hfit_1n hfit_4n (Or.inr (by omega)) (by wram_simp) (by wram_simp) (by wram_simp))
      with z1 ⟨hcop1, hmod1, hfr1⟩
    wram_simp at hcop1 hmod1
    have hu_z1 := holdsVec_frame hu0 (Block.disj_right (by omega)) hmod1
    have hv_z1 : HoldsVec (dbase + 3 * S.dim) S.dim S.modulus z1.mem S.toRhs := fun i =>
      (hcop1 i.val i.isLt).trans (hb0 i)
    wram_exec *
    wram_call (callDotProd hmod (hspace.of_le (by omega)) hfit_4n hu_z1 hv_z1
      (by wram_simp) (by wram_simp [x₀, mem_two_init_wiedemann S u]) (by wram_simp) (by wram_simp))
      with z2 ⟨hdot0, hz2_mem, hfr2⟩
    wram_simp at hz2_mem
    wram_exec * [show dbase + 4 * S.dim + S.dim = dbase + 5 * S.dim by omega,
      show S.dim + S.dim = 2 * S.dim by omega, hdot0]
    have hw_s0 := Modifies.write_of_owns (base := dbase + 5 * S.dim) (n := 1)
      (a := dbase + 5 * S.dim) ⟨by omega, by omega⟩ (m := z1.mem) (uVec ⬝ᵥ S.toRhs).val
    have hmod10 : Modifies (Block.mk (dbase + 3 * S.dim) (7 * S.dim + 3)).footprint x₀.mem _ :=
      Modifies.trans_self (Modifies.of_block_subset le_rfl (by omega) hmod1)
        (Modifies.of_block_subset (by omega) (by omega) hw_s0)
    wram_call (wiedemannPass1_exec S hn_pos hmod hspace
      (by simpa [hz2_mem] using holdsCSR_frame hcsr0 (Block.le_of_mem_footprint (by omega)) hmod10)
      (by simpa [hz2_mem] using holdsVec_frame hu_z1 (Block.disj_right (by omega)) hw_s0)
      (by simpa [hz2_mem] using holdsVec_frame hv_z1 (Block.disj_right (by omega)) hw_s0)
      (by wram_simp [hz2_mem]) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
      (by wram_simp; rfl) (by regs_frame) (by regs_frame) (by wram_simp) (by wram_simp))
      with z3 ⟨hseq3, hmod3, h3_2, h3_3, h3_4, h3_5, h3_6⟩
    wram_simp [hz2_mem] at hmod3
    rw [← hdbase_def] at h3_4 h3_5 h3_6
    -- Phase 2: synthesize the reversed scalar minimal polynomial via Berlekamp–Massey.
    have hann_mv := aeval_shift_proj_minpolyVec S.toMatrix S.toRhs uVec
    let h := Cslib.LinearRecurringSeq.minpoly (fun k => uVec ⬝ᵥ ((S.toMatrix ^ k) *ᵥ S.toRhs))
    have hmon_h := Cslib.LinearRecurringSeq.monic_minpoly
      (Cslib.LinearRecurringSeq.minpoly_ne_zero (minpolyVec_monic _ _).ne_zero hann_mv)
    have hdeg_le : h.natDegree ≤ S.dim := (Polynomial.natDegree_le_of_dvd
      (Cslib.LinearRecurringSeq.minpoly_dvd_iff.mpr hann_mv)
      (minpolyVec_monic _ _).ne_zero).trans (natDegree_minpolyVec_le _ _)
    obtain ⟨hf6, hf7, hf8, hf81, hf91, hf92⟩ :
        Fits w (dbase + 5 * S.dim + S.dim) ∧ Fits w (dbase + 5 * S.dim + S.dim + S.dim) ∧
        Fits w (dbase + 7 * S.dim + S.dim) ∧ Fits w (dbase + 7 * S.dim + S.dim + 1) ∧
        Fits w (dbase + 8 * S.dim + 1 + S.dim) ∧ Fits w (dbase + 8 * S.dim + 1 + S.dim + 1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact hspace.of_le (by omega)
    wram_exec * [show dbase + 5 * S.dim + S.dim + S.dim = dbase + 7 * S.dim by omega,
      show dbase + 7 * S.dim + S.dim + 1 = dbase + 8 * S.dim + 1 by omega,
      show dbase + 8 * S.dim + 1 + S.dim + 1 = dbase + 9 * S.dim + 2 by omega, h2n_eq]
    wram_call (callBM (seqBase := dbase + 5 * S.dim) (cBase := dbase + 7 * S.dim)
      (bBase := dbase + 8 * S.dim + 1) (tBase := dbase + 9 * S.dim + 2) hmon_h
      (fun _ => Cslib.LinearRecurringSeq.minpoly_dvd_iff) hdeg_le hmod
      (hspace.of_le (by omega)) (by omega) (by omega) (by omega) (by simpa using hseq3)
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
      with z4 ⟨h4_L, h4_C, hmod4, hfr4⟩
    wram_simp at h4_C hmod4
    have hmod_z4 := Modifies.trans_self (Modifies.trans_self hmod10
      (Modifies.of_block_subset le_rfl (by omega) hmod3))
      (Modifies.of_block_subset (by omega) (by omega) hmod4)
    -- Phase 3: evaluate `h.divX(A) *ᵥ b`, scale if `h.coeff 0 ≠ 0`, and verify candidate output.
    wram_exec * [h2n_eq, h3n_eq]
    wram_call (wiedemannPostBM_exec S hn_pos hmon_h hdeg_le
      (fun _ => Cslib.LinearRecurringSeq.minpoly_dvd_iff) hmod hspace
      (holdsCSR_frame hcsr0 (Block.le_of_mem_footprint (by omega)) hmod_z4)
      (holdsVec_frame hb0 (Block.disj_right (by omega)) hmod_z4) h4_C
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by wram_simp [dbase])
      (by regs_frame) (by wram_simp [h4_L])) with y ⟨hmod5, hy_x, hy_st, hst1, hst2, hdet_ok⟩
    wram_simp at hmod5
    have hmod_all := Modifies.trans_self
      (Modifies.of_block_subset (b₂ := dbase) (l₂ := 10 * S.dim + 24) (by omega) (by omega) hmod_z4)
      (Modifies.of_block_subset (by omega) (by omega) hmod5)
    refine ⟨wiedemann_time_arith hn_pos hdeg_le prime_one_le_log2,
      hmod_all, holdsCSR_frame hcsr0 (Block.le_of_mem_footprint le_rfl) hmod_all,
      hy_x, ?_, hst1, hst2, hdet_ok⟩
    by_cases hc0 : h.coeff 0 = 0 <;>
      simpa [projectedKrylovStepStatus, projectedKrylovStepVec, uVec, h, hc0] using hy_st

/-- **Deterministic Single-Projection Krylov Step
(`O((n + 1)(n + m) + (n + 1) log p)` Time).** This is a deterministic step modeled after the
scalar-recurrence pass of [Wiedemann1986], not Wiedemann's randomized sparse linear solver
(randomized projection sampling is tracked in #13029): it takes a caller-supplied projection vector
`u`. If the matrix is invertible and the projection is Krylov-separating, the step returns
status `1`. Starting from `Data.init (encodeProjectedKrylovInput S u)`
under word-width bounds `Fits w (p^2 + p + 4)` and `Fits w (CSR.dbase n rows + 10 * n + 24)`,
the step leaves final memory unchanged outside `[dbase, dbase + 10 * S.dim + 24)`, packs the
length-prefixed output list `projectedKrylovStepOutput S u` at `rOut`, and
unconditionally verifies `A *ᵥ x = b` on `status = 1` and `z ≠ 0 ∧ A *ᵥ z = 0` on `status = 2`. -/
theorem projectedKrylovStepCode_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    (u : Fin S.dim → ℕ) (hcan : S.IsCanonical) (hu_lt : ∀ i : Fin S.dim, u i < S.modulus)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24)) :
    ∃ y, ExecWithin w projectedKrylovStepCode (Data.init (encodeProjectedKrylovInput S u)) y
      (projectedKrylovStepTime S.dim (CSR.m S.dim S.rows) S.modulus) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows) (10 * S.dim + 24)).footprint
        (Data.init (encodeProjectedKrylovInput S u) : Data 32).mem y.mem ∧
      y.regs rOut = CSR.dbase S.dim S.rows + 3 * S.dim ∧
      outputList y.mem (y.regs rOut) = projectedKrylovStepOutput S u ∧
      (∀ i : Fin S.dim, y.mem (CSR.dbase S.dim S.rows + 2 * S.dim + i.val) < S.modulus) ∧
      (y.regs rStatus = 1 → S.toMatrix *ᵥ decodeVec S y = S.toRhs) ∧
      (y.regs rStatus = 2 → decodeVec S y ≠ 0 ∧ S.toMatrix *ᵥ decodeVec S y = 0) ∧
      (IsUnit S.toMatrix.det →
        IsKrylovSeparating S.toMatrix S.toRhs (fun i => (u i : ZMod S.modulus)) →
        y.regs rStatus = 1) := by
  obtain ⟨z, he1, hmod1, hcsr1, hx1, hst1, hok1, hok2, hdet_ok⟩ :=
    wiedemannStreamCore_exec S u hcan hu_lt hmod hspace
  obtain ⟨y, he2, hmod2, hy_st, hy_out, hy_x, hy_list⟩ :=
    packWiedemannOutput_exec S hspace hcsr1 hx1 hst1
  have hge : 6 * S.dim + 24 ≤ projectedKrylovStepTime S.dim (CSR.m S.dim S.rows) S.modulus := by
    unfold projectedKrylovStepTime spmvTime
    have h1 : 6 * S.dim + 24 ≤
        (3 * S.dim + 2) * (19 * CSR.m S.dim S.rows + 14 * S.dim + 12) :=
      Nat.le_trans (by omega) (Nat.mul_le_mul_left _ (by omega : 12 ≤ _))
    omega
  have hdec_eq : decodeVec S y = decodeVec S z := by
    rw [decodeVec_eq_of_holdsVec hy_x, decodeVec_eq_of_holdsVec hx1]
  refine ⟨y, (he1.seq he2).mono (by omega),
    Modifies.trans_self hmod1 (Modifies.of_block_subset (by omega) (by omega) hmod2),
    hy_out, hy_list, fun i => by rw [hy_x i]; exact ZMod.val_lt _,
    fun h1 => hdec_eq ▸ hok1 (by omega),
    fun h2 => hdec_eq ▸ hok2 (by omega),
    fun hdet hsep => by rw [hy_st, ← hst1]; exact hdet_ok hdet hsep⟩

/-- **Compiled Deterministic Single-Projection Krylov Step (`ExecutesList` from `State.init`).**
Deterministic step after [Wiedemann1986] (not Wiedemann's randomized solver; tracked in #13029):
halts within `projectedKrylovStepTime n m p + 1 = O((n + 1)(n + m) + (n + 1) log p)` instructions
(including the final `halt`) returning `projectedKrylovStepOutput S u` for the caller-supplied
projection `u` as a length-prefixed list. Only the vector entries must be below `p`. -/
theorem projectedKrylovStepProgram_executesList {w : ℕ} (S : SparseModPSystem)
    [Fact S.modulus.Prime] (u : Fin S.dim → ℕ) (hcan : S.IsCanonical)
    (hu_lt : ∀ i : Fin S.dim, u i < S.modulus)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24)) :
    ∃ steps ≤ projectedKrylovStepTime S.dim (CSR.m S.dim S.rows) S.modulus + 1,
      ExecutesList w projectedKrylovStepProgram (State.init (encodeProjectedKrylovInput S u))
        (projectedKrylovStepOutput S u) steps := by
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, -, hy_out, hy_list, -, -, -, -⟩ :=
    projectedKrylovStepCode_exec S u hcan hu_lt hmod hspace
  have hfit_out : Fits w (y.regs rOut + (outputList y.mem (y.regs rOut)).length) := by
    rw [hy_list, hy_out]
    simp only [projectedKrylovStepOutput, List.length_cons, List.length_map, List.length_finRange]
    exact hspace.of_le (by omega)
  refine ⟨steps + 1, Nat.add_le_add_right hsteps 1, ?_⟩
  have hex := hexec.executesList rOut hfit_out
  rwa [hy_list] at hex

/-- Deterministic step (not Wiedemann's randomized solver; tracked in #13029): fixed-program
`Program.ComputesListInTime` certificate for `projectedKrylovStepProgram` on caller-supplied
`ProjectedSparseSystem` inputs (`O((n + 1)(n + m) + (n + 1) log p)` time).
For a Krylov-separating projection, invertibility guarantees status `1` and a zero constant
coefficient of `minpolyVec` guarantees status `2`. The reported witnesses are valid for any
projection. -/
theorem projectedKrylovStepProgram_computesListInTime :
    projectedKrylovStepProgram.ComputesListInTime
      (fun _ (inst : ProjectedSparseSystem) => encodeProjectedKrylovInput inst.system inst.proj)
      (fun inst _ =>
        projectedKrylovStepTime inst.system.dim (CSR.m inst.system.dim inst.system.rows)
          inst.system.modulus + 1)
      (fun inst w =>
        inst.system.IsCanonical ∧
        (∀ i : Fin inst.system.dim, inst.proj i < inst.system.modulus) ∧
        Fits w (inst.system.modulus * inst.system.modulus + inst.system.modulus + 4) ∧
        Fits w (CSR.dbase inst.system.dim inst.system.rows + 10 * inst.system.dim + 24))
      (fun inst =>
        haveI : Fact inst.system.modulus.Prime := ⟨inst.modulusPrime⟩
        projectedKrylovStepOutput inst.system inst.proj) := by
  rintro inst w ⟨hcan, hu_lt, hmod, hspace⟩ _
  have : Fact inst.system.modulus.Prime := ⟨inst.modulusPrime⟩
  obtain ⟨steps, hle, hex⟩ :=
    projectedKrylovStepProgram_executesList inst.system inst.proj hcan hu_lt hmod hspace
  exact ⟨steps, hex, hle⟩

/-- `projectedKrylovStepProgram` does not read the machine word width (`width%`). -/
theorem not_readsWidth_projectedKrylovStepProgram : ¬ projectedKrylovStepProgram.ReadsWidth := by
  apply Code.not_readsWidth_program
  decide +kernel

/-- `projectedKrylovStepProgram` is deterministic (`rand`-free). -/
theorem isRandFree_projectedKrylovStepProgram : projectedKrylovStepProgram.IsRandFree := by
  rw [projectedKrylovStepProgram, Code.isRandFree_program]
  decide +kernel

end Cslib.Algorithms.WordRAM.SparseLinearAlgebra
