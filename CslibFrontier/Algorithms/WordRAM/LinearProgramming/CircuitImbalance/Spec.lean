/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
public import CslibFrontier.Init
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Specification of Word-RAM Fraction-Free Gram–Bareiss Kernel Projection

Public input/output types, register layout, and calling-convention predicates for Tardos's
[Tardos1986] unweighted orthogonal kernel projection on `Cslib.WordRAM` (`Basis.standard`).

## Main definitions

* `Cslib.Algorithms.WordRAM.LinearProgramming.ProjectionInstance`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.bareissGramWidth`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.workspaceLen`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.workspaceFootprint`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.ValidProjectionInput`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.ProjectionRegs`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.EncodesKernelProjection`: problem record,
  word-width certificate, workspace layout, register frame, and minor-scaled output certificate.

## References

* [É. Tardos, *A strongly polynomial algorithm to solve combinatorial linear programs*][Tardos1986]
* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986]
-/

public section

namespace Cslib.Algorithms.WordRAM.LinearProgramming

open Matrix
open scoped Matrix

/-- Packed WordRAM problem record for an `m × n` integer matrix `A` (`matEntries` in row-major
order) and `n`-vector objective `c` (`objEntries`); indices past the end of either list default to
`0` via `List.getD`. -/
structure ProjectionInstance where
  /-- Number of constraint rows `m`. -/
  rows : ℕ
  /-- Number of variables / columns `n`. -/
  cols : ℕ
  /-- Row-major integer entries of `A` (entries beyond `matEntries.length` default to `0`). -/
  matEntries : List ℤ
  /-- Integer entries of objective `c` (entries beyond `objEntries.length` default to `0`). -/
  objEntries : List ℤ

/-- Matrix `A : Matrix (Fin inst.rows) (Fin inst.cols) ℤ` decoded from `inst`. -/
@[expose] def ProjectionInstance.toMatrix (inst : ProjectionInstance) :
    Matrix (Fin inst.rows) (Fin inst.cols) ℤ :=
  Matrix.of fun i j => inst.matEntries.getD (i.val * inst.cols + j.val) 0

/-- Objective vector `c : Fin inst.cols → ℤ` decoded from `inst`. -/
@[expose] def ProjectionInstance.objVec (inst : ProjectionInstance) : Fin inst.cols → ℤ :=
  fun j => inst.objEntries.getD j.val 0

/-- Super-logarithmic single-word width certificate
`4 * (d + 2) * (2 * max L 1 + ⌈log₂(d + 3)⌉ + 2) = Θ(d · (L + log d))` for unweighted Gram–Bareiss
kernel projection at dimension budget `d = m + n` and entry bit-length `L` (bounding both `A` and
`c`) so that `m × m` Bareiss subdeterminants fit in single unit-cost `Basis.standard` machine
words. -/
@[expose] def bareissGramWidth (d L : ℕ) : ℕ :=
  4 * (d + 2) * (2 * max L 1 + Nat.clog 2 (d + 3) + 2)

namespace ProjReg

/-- Row count `m = inst.rows` (caller input). -/
abbrev rows : Fin 32 := 9
/-- Column count `n = inst.cols` (caller input). -/
abbrev cols : Fin 32 := 10
/-- Base address of `m * n` encoded entries of `A` (caller input). -/
abbrev matBase : Fin 32 := 11
/-- Base address of `n` encoded entries of `c` (caller input). -/
abbrev objBase : Fin 32 := 12
/-- Base address of contiguous workspace block (caller input; holds `m × (m + 1)` table). -/
abbrev wsBase : Fin 32 := 13
/-- Output sub-array of length `n + 1` storing `p_num[0..n-1]` and `p_den` at `outBase + n`. -/
abbrev outBase : Fin 32 := 16

end ProjReg

/-- Number of workspace words `m * (m + 1) + 2 * m + (n + 1)` used by `bareissKernelProjectCode`. -/
@[expose] def workspaceLen (inst : ProjectionInstance) : ℕ :=
  inst.rows * (inst.rows + 1) + 2 * inst.rows + (inst.cols + 1)

/-- Finite memory footprint owned by the workspace of `bareissKernelProjectCode`. -/
@[expose] def workspaceFootprint (inst : ProjectionInstance) (x : Cslib.WordRAM.Data 32) :
    Finset ℕ :=
  (Cslib.WordRAM.Block.mk (x.regs ProjReg.wsBase) (workspaceLen inst)).footprint

/-- Calling-convention precondition for `bareissKernelProjectCode`: registers hold `(m, n)` and
disjoint input/workspace pointers whose address ranges fit in word size `w`, and input memory holds
the `Signed.encode`d entries of `A` and `c`. -/
@[expose] def ValidProjectionInput (w : ℕ) (inst : ProjectionInstance)
    (x : Cslib.WordRAM.Data 32) : Prop :=
  x.regs ProjReg.rows = inst.rows ∧
    x.regs ProjReg.cols = inst.cols ∧
    Cslib.WordRAM.Fits w (x.regs ProjReg.matBase + inst.rows * inst.cols) ∧
    Cslib.WordRAM.Fits w (x.regs ProjReg.objBase + inst.cols) ∧
    Cslib.WordRAM.Fits w (x.regs ProjReg.wsBase + workspaceLen inst) ∧
    Disjoint
      (Cslib.WordRAM.Block.mk (x.regs ProjReg.matBase) (inst.rows * inst.cols)).footprint
      (workspaceFootprint inst x) ∧
    Disjoint
      (Cslib.WordRAM.Block.mk (x.regs ProjReg.objBase) inst.cols).footprint
      (workspaceFootprint inst x) ∧
    (∀ k < inst.rows * inst.cols,
      x.mem (x.regs ProjReg.matBase + k) =
        Cslib.WordRAM.Signed.encode (inst.matEntries.getD k 0)) ∧
    (∀ j < inst.cols,
      x.mem (x.regs ProjReg.objBase + j) =
        Cslib.WordRAM.Signed.encode (inst.objEntries.getD j 0))

/-- Post-execution caller-register specification for `bareissKernelProjectCode`: input registers
`rows`, `cols`, `matBase`, `objBase`, and `wsBase` are preserved, and `outBase` addresses the
trailing `(cols + 1)`-word output slice inside `workspaceFootprint inst x`. (Registers `0 .. 8` are
scratch for `Cslib.WordRAM.Signed` subroutines, and registers `14, 15, 17 .. 31` are internal
scratch.) -/
structure ProjectionRegs (inst : ProjectionInstance)
    (x y : Cslib.WordRAM.Data 32) : Prop where
  /-- Row count register `ProjReg.rows` holds `inst.rows`. -/
  rows : y.regs ProjReg.rows = inst.rows
  /-- Column count register `ProjReg.cols` holds `inst.cols`. -/
  cols : y.regs ProjReg.cols = inst.cols
  /-- Matrix base pointer `ProjReg.matBase` is preserved. -/
  matBase : y.regs ProjReg.matBase = x.regs ProjReg.matBase
  /-- Objective base pointer `ProjReg.objBase` is preserved. -/
  objBase : y.regs ProjReg.objBase = x.regs ProjReg.objBase
  /-- Workspace base pointer `ProjReg.wsBase` is preserved. -/
  wsBase : y.regs ProjReg.wsBase = x.regs ProjReg.wsBase
  /-- Output pointer `ProjReg.outBase` addresses the trailing `cols + 1` words of workspace. -/
  outBase : y.regs ProjReg.outBase =
    x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + 2 * inst.rows

/-- Postcondition certifying that `y` stores at `y.regs ProjReg.outBase` (within unsigned word
width `w`) an exact integer representation `(p_num, p_den)` (`p_den ≠ 0`) of the unweighted
orthogonal projection of `c` onto `ker(A)` over `ℚ`, with every output integer fitting in signed
range `w - 2` for downstream `Cslib.WordRAM.Signed` arithmetic. -/
@[expose] def EncodesKernelProjection (w : ℕ) (y : Cslib.WordRAM.Data 32)
    (inst : ProjectionInstance) : Prop :=
  Cslib.WordRAM.Fits w (y.regs ProjReg.outBase + (inst.cols + 1)) ∧
    ∃ (pNum : Fin inst.cols → ℤ) (pDen : ℤ),
      pDen ≠ 0 ∧
        (∀ j : Fin inst.cols, Cslib.GenericRAM.Signed.Fits (w - 2) (pNum j)) ∧
        Cslib.GenericRAM.Signed.Fits (w - 2) pDen ∧
        (∀ j : Fin inst.cols,
          y.mem (y.regs ProjReg.outBase + j.val) = Cslib.WordRAM.Signed.encode (pNum j)) ∧
        y.mem (y.regs ProjReg.outBase + inst.cols) = Cslib.WordRAM.Signed.encode pDen ∧
        let p : Fin inst.cols → ℚ := fun j => (pNum j : ℚ) / (pDen : ℚ)
        let AQ : Matrix (Fin inst.rows) (Fin inst.cols) ℚ :=
          inst.toMatrix.map (Int.cast : ℤ → ℚ)
        let cQ : Fin inst.cols → ℚ := fun j => (inst.objVec j : ℚ)
        AQ *ᵥ p = 0 ∧ cQ - p ∈ LinearMap.range AQᵀ.mulVecLin

end Cslib.Algorithms.WordRAM.LinearProgramming
