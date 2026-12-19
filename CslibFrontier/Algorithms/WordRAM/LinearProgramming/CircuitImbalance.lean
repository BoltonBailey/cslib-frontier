/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.LinearProgramming.CircuitImbalance.Spec
import CslibFrontier.Algorithms.WordRAM.LinearProgramming.CircuitImbalance.Internal.BareissPhase
import Mathlib.Tactic.Ring

/-!
# Word-RAM Fraction-Free Gram–Bareiss Kernel Projection

This module formalizes Tardos's unweighted orthogonal kernel projection `(A * Aᵀ) y = A c`,
`p = c - Aᵀ y` on `Cslib.WordRAM` (`Basis.standard`) via fraction-free Sylvester–Bareiss
elimination (`CslibFrontier.Algorithms.LinearAlgebra.BareissElimination`), pairing with the pure
linear-algebra circuit-imbalance and Tardos rounding theory in
`CslibFrontier.Foundations.LinearAlgebra.Matrix.CircuitImbalance`.

**Model and scope boundary:** Zero **layered least-squares (LLS)** scaling layers or weighted
least-squares steps ([VavasisYe1996], [DadushHuibertsNaturaVegh2024]) are formalized here.
Specifically, `bareissKernelProjectCode` implements Tardos's [Tardos1986] **unweighted**
orthogonal kernel projection in the super-logarithmic single-word regime
`w ≥ bareissGramWidth (m + n) L = Θ((m + n) · (L + log(m + n)))`, where `L` bounds the binary
bit-length of *both* `A` and `c` (`|entry| < 2 ^ L`) so that `m × m` Gram–Bareiss
subdeterminants execute in unit-cost `Basis.standard` instructions (not transdichotomous
`O(log N)` words or `L_c`-free word width). Paper-level citations are used; internal theorem and
page locators were not locally verified.

## Main definitions

* `Cslib.Algorithms.WordRAM.LinearProgramming.ProjectionInstance`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.bareissGramWidth`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.workspaceLen`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.workspaceFootprint`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.ValidProjectionInput`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.ProjectionRegs`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.EncodesKernelProjection`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.bareissKernelProjectCode`: input/output
  specifications and structured `Code .standard 32` routine for fraction-free Gram–Bareiss kernel
  projection on `Cslib.WordRAM`.

## Main results

* `Cslib.Algorithms.WordRAM.LinearProgramming.bareissKernelProjectCode_not_readsWidth`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.bareissKernelProjectCode_isRandFree`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.bareissKernelProjectCode_execWithin`: deterministic,
  width-oblivious execution of unweighted Gram–Bareiss kernel projection within
  `184 * (m + n + 1) ^ 3` `Basis.standard` instructions at word width
  `w ≥ bareissGramWidth (m + n) L`, preserving caller registers, framing memory writes to
  `workspaceFootprint`, and certifying `Signed.Fits (w - 2)` on output numerators/denominator.

## Implementation notes

The public input/output specification lives in
`CslibFrontier.Algorithms.WordRAM.LinearProgramming.CircuitImbalance.Spec`, while the algebraic
Gram–Bareiss bridge, polynomial word-width certificates, structured `BareissCode` subroutines,
and Phases 0–3 execution proofs live under `CircuitImbalance/Internal/` and are imported privately
here.

## References

Formalized sources:
* [É. Tardos, *A strongly polynomial algorithm to solve combinatorial linear programs*][Tardos1986]
* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986]

Background literature (context and unformalized extensions):
* [S. A. Vavasis and Y. Ye, *A primal-dual interior point method whose running time depends only on
  the constraint matrix*][VavasisYe1996]
* [D. Dadush, S. Huiberts, B. Natura, and L. A. Végh, *A scaling-invariant algorithm for linear
  programming whose running time depends only on the constraint
  matrix*][DadushHuibertsNaturaVegh2024]
-/

public section

namespace Cslib.Algorithms.WordRAM.LinearProgramming

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.LinearProgramming.Internal

/-- Structured `Basis.standard` WordRAM routine (`¬ReadsWidth`, `IsRandFree`, zero GCD calls)
computing Tardos's (1986) unweighted minor-scaled orthogonal projection `(p_num, p_den)` of `c`
onto `ker(A)` via fraction-free Sylvester–Bareiss elimination of the normal Gram system
`[A * Aᵀ | A *ᵥ c]`. -/
def bareissKernelProjectCode : Cslib.WordRAM.Code .standard 32 :=
  .seq BareissCode.initWorkspaceCode
    (.seq BareissCode.buildGramCode
      (.seq BareissCode.bareissElimCode BareissCode.extractProjCode))

/-- `bareissKernelProjectCode` never queries the ambient word width `w`. -/
theorem bareissKernelProjectCode_not_readsWidth :
    ¬bareissKernelProjectCode.ReadsWidth := by
  decide

/-- `bareissKernelProjectCode` is purely deterministic (`IsRandFree`). -/
theorem bareissKernelProjectCode_isRandFree :
    bareissKernelProjectCode.IsRandFree := by
  decide

/-- **Checked `Cslib.WordRAM` execution of unweighted Gram–Bareiss kernel projection:**
for any `m × n` integer projection instance `inst` with entries of *both* `A` (`matEntries`) and
`c` (`objEntries`) bounded in magnitude by `2 ^ L`, and any super-logarithmic word width
`w ≥ bareissGramWidth (m + n) L = Θ((m + n) · (L + log(m + n)))` (sizing single machine words to
hold `m × m` Gram–Bareiss minors), `bareissKernelProjectCode` terminates within
`184 * (m + n + 1) ^ 3` `Basis.standard` instructions (strictly independent of `L` and `w`, with
zero GCD loops), preserves caller registers and sets `ProjReg.outBase` (`ProjectionRegs`), writes
the exact minor-scaled unweighted orthogonal projection `(p_num, p_den)` onto `ker(A)` with
`Signed.Fits (w - 2)` fit certificates (`EncodesKernelProjection`), and modifies memory only inside
`workspaceFootprint inst x`. -/
theorem bareissKernelProjectCode_execWithin (inst : ProjectionInstance)
    (L w : ℕ) (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (x : Cslib.WordRAM.Data 32)
    (hLayout : ValidProjectionInput w inst x) :
    ∃ y, Cslib.WordRAM.ExecWithin w bareissKernelProjectCode x y
        (184 * (inst.rows + inst.cols + 1) ^ 3) ∧
      ProjectionRegs inst x y ∧
      EncodesKernelProjection w y inst ∧
      Cslib.WordRAM.Modifies (workspaceFootprint inst x) x.mem y.mem := by
  have ctx : ProjCtx w L inst x := ⟨hw, hMagA, hMagC, hLayout⟩
  obtain ⟨hfDet, -, -, -, -, -, hfSum⟩ := extract_signedFits hw hMagA hMagC
  obtain ⟨y0, hy0_exec, hy0_base, hy0_det, hy0_mod, hy0_used⟩ :=
    exec_initWorkspaceCode ctx
  obtain ⟨y1, hy1_exec, hy1_base, hy1_det, hy1_mod, hy1_tbl, hy1_used⟩ :=
    exec_buildGramCode ctx hy0_base hy0_det hy0_mod hy0_used
  obtain ⟨y2, hy2_exec, hy2_base, hy2_det, hy2_mod, hy2_tbl, hy2_piv⟩ :=
    exec_bareissElimCode ctx hy1_base hy1_det hy1_mod hy1_tbl hy1_used
  obtain ⟨y, hy3_exec, hy_base, hy_mod, hy_out_num, hy_out_den⟩ :=
    exec_extractProjCode ctx hy2_base hy2_det hy2_mod hy2_tbl hy2_piv
  have hAll : ExecWithin w bareissKernelProjectCode x y
      (184 * (inst.rows + inst.cols + 1) ^ 3) := by
    unfold bareissKernelProjectCode
    refine (hy0_exec.seq (hy1_exec.seq (hy2_exec.seq hy3_exec))).mono ?_
    ring_nf
    omega
  have hFitOut : Fits w (y.regs ProjReg.outBase + (inst.cols + 1)) := by
    have hFitWs := ctx.fitWs
    rw [hy_base.outBase]
    fits
  obtain ⟨hden_ne, hAp, hcp⟩ := gramBareiss_projection_correct inst
  exact ⟨y, hAll,
    ⟨hy_base.rows, hy_base.cols, hy_base.matBase, hy_base.objBase, hy_base.wsBase, hy_base.outBase⟩,
    ⟨hFitOut, projNumVec inst, projDenVal inst, hden_ne, fun j => hfSum le_rfl j.val,
      hfDet, hy_out_num, hy_out_den, hAp, hcp⟩,
    hy_mod⟩

end Cslib.Algorithms.WordRAM.LinearProgramming
