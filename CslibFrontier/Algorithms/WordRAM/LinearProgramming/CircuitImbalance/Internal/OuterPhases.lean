/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.LinearProgramming.CircuitImbalance.Internal.Algebra
public import CslibFrontier.Algorithms.WordRAM.LinearProgramming.CircuitImbalance.Spec
public import CslibFrontier.Computability.WordRAM.Signed.Arithmetic
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Ring

/-!
# Shared Word-RAM Frame and Phases 0, 1, and 3 (`initWorkspace`, `buildGram`, `extractProj`)

Defines the shared internal scratch registers, workspace frame (`BaseRegs`, `ProjCtx`, memory
predicates, and workspace-write helpers), the `@[expose]` Phase-0/1/3 `BareissCode` routines, and
proves their `Cslib.WordRAM` execution specifications (`exec_initWorkspaceCode`,
`exec_buildGramCode`, `exec_extractProjCode`).
-/

public section

namespace Cslib.Algorithms.WordRAM.LinearProgramming.Internal

open Cslib.WordRAM Cslib.WordRAM.Signed

/-! ### Shared internal scratch registers (`14, 15, 17 .. 24, 27 .. 31`) -/

/-- Pivot-column map sub-array base. -/
abbrev pivColBase : Fin 32 := 14
/-- Used-row flag sub-array base. -/
abbrev rowUsedBase : Fin 32 := 15
/-- Table row stride `m + 1`. -/
abbrev stride : Fin 32 := 17
/-- Constant `1`. -/
abbrev one : Fin 32 := 18
/-- Constant `0` (`= Signed.encode 0`). -/
abbrev zero : Fin 32 := 19
/-- Current Bareiss pivot determinant (`Signed.encode st.pivotDet`). -/
abbrev prevDet : Fin 32 := 20
/-- Loop index `i`. -/
abbrev idxI : Fin 32 := 21
/-- Loop index `j`. -/
abbrev idxJ : Fin 32 := 22
/-- Loop index `k` / column index. -/
abbrev idxK : Fin 32 := 23
/-- Selected pivot row (`rows` if none). -/
abbrev pivRow : Fin 32 := 24
/-- Signed accumulator register. -/
abbrev acc : Fin 32 := 27
/-- Address temporary 1. -/
abbrev addr1 : Fin 32 := 28
/-- Address temporary 2. -/
abbrev addr2 : Fin 32 := 29
/-- Arithmetic temporary 1. -/
abbrev tmp1 : Fin 32 := 30
/-- Arithmetic temporary 2. -/
abbrev tmp2 : Fin 32 := 31

/-! ### Structured `Code .standard 32` subroutines for Phases 0, 1, and 3 -/

namespace BareissCode

/-- Initialize scalar constants, workspace sub-array bases, and `idxI = 0`. -/
@[expose] def initWorkspaceSetup : Code .standard 32 := ram[
  one ← #1; zero ← #0; prevDet ← #2;
  stride ← ProjReg.rows + one;
  tmp1 ← ProjReg.rows * stride;
  pivColBase ← ProjReg.wsBase + tmp1;
  rowUsedBase ← pivColBase + ProjReg.rows;
  ProjReg.outBase ← rowUsedBase + ProjReg.rows;
  idxI ← #0 ]

/-- Clear `pivColBase[i] ← rows` and `rowUsedBase[i] ← 0` for one row `i`. -/
@[expose] def initWorkspaceBody : Code .standard 32 := ram[
  addr1 ← pivColBase + idxI; *addr1 ← ProjReg.rows;
  addr2 ← rowUsedBase + idxI; *addr2 ← zero;
  idxI ← idxI + one ]

/-- Complete workspace initialization phase. -/
@[expose] def initWorkspaceCode : Code .standard 32 :=
  .seq initWorkspaceSetup (.loop (.lt idxI ProjReg.rows) initWorkspaceBody)

/-- Shared multiply-accumulate tail for Phase-1 inner dot-product loops. -/
@[expose] def gramMulAddTail : Code .standard 32 := ram[
  ⟪Signed.multiply (r := 23)⟫;
  Signed.left ← acc;
  Signed.right ← Signed.result;
  ⟪Signed.add (r := 23)⟫;
  acc ← Signed.result;
  idxK ← idxK + one ]

/-- Accumulate `A[i, k] * c[k]` into `acc`. -/
@[expose] def gramRhsInnerBody : Code .standard 32 := ram[
  tmp1 ← idxI * ProjReg.cols; tmp1 ← tmp1 + idxK;
  addr1 ← ProjReg.matBase + tmp1; Signed.left ← *addr1;
  addr2 ← ProjReg.objBase + idxK; Signed.right ← *addr2;
  ⟪gramMulAddTail⟫ ]

/-- Accumulate `A[i, k] * A[j, k]` into `acc`. -/
@[expose] def gramMatInnerBody : Code .standard 32 := ram[
  tmp1 ← idxI * ProjReg.cols; tmp1 ← tmp1 + idxK;
  addr1 ← ProjReg.matBase + tmp1; Signed.left ← *addr1;
  tmp2 ← idxJ * ProjReg.cols; tmp2 ← tmp2 + idxK;
  addr2 ← ProjReg.matBase + tmp2; Signed.right ← *addr2;
  ⟪gramMulAddTail⟫ ]

/-- Compute entry `(i, j)` of `A * Aᵀ` and write to `wsBase + i * stride + j`. -/
@[expose] def gramMatColBody : Code .standard 32 := ram[
  acc ← #0; idxK ← #0;
  while idxK < ProjReg.cols do [ ⟪gramMatInnerBody⟫ ];
  tmp1 ← idxI * stride; tmp1 ← tmp1 + idxJ;
  addr1 ← ProjReg.wsBase + tmp1; *addr1 ← acc;
  idxJ ← idxJ + one ]

/-- Compute row `i` of the augmented Gram matrix `[A * Aᵀ | A *ᵥ c]`. -/
@[expose] def gramRowBody : Code .standard 32 := ram[
  acc ← #0; idxK ← #0;
  while idxK < ProjReg.cols do [ ⟪gramRhsInnerBody⟫ ];
  tmp1 ← idxI * stride; tmp1 ← tmp1 + ProjReg.rows;
  addr1 ← ProjReg.wsBase + tmp1; *addr1 ← acc;
  idxJ ← #0;
  while idxJ < ProjReg.rows do [ ⟪gramMatColBody⟫ ];
  idxI ← idxI + one ]

/-- Build the full `m × (m + 1)` augmented Gram matrix in `wsBase`. -/
@[expose] def buildGramCode : Code .standard 32 := ram[
  idxI ← #0;
  while idxI < ProjReg.rows do [ ⟪gramRowBody⟫ ] ]

/-- Subtract `A[col, j] * y_num[col]` for one pivot column `col = idxI`. -/
@[expose] def extractInnerBody : Code .standard 32 := ram[
  addr1 ← pivColBase + idxI; pivRow ← *addr1;
  if pivRow < ProjReg.rows then [
    tmp1 ← idxI * ProjReg.cols; tmp1 ← tmp1 + idxJ;
    addr1 ← ProjReg.matBase + tmp1; Signed.left ← *addr1;
    tmp2 ← pivRow * stride; tmp2 ← tmp2 + ProjReg.rows;
    addr2 ← ProjReg.wsBase + tmp2; Signed.right ← *addr2;
    ⟪Signed.multiply (r := 23)⟫;
    Signed.left ← acc;
    Signed.right ← Signed.result;
    ⟪Signed.subtract (r := 23)⟫;
    acc ← Signed.result ]
  else [ acc ← acc ];
  idxI ← idxI + one ]

/-- Compute `p_num[j] = prevDet * c[j] - ∑_{col} A[col, j] * y_num[col]` into `outBase + j`. -/
@[expose] def extractColBody : Code .standard 32 := ram[
  Signed.left ← prevDet;
  addr1 ← ProjReg.objBase + idxJ; Signed.right ← *addr1;
  ⟪Signed.multiply (r := 23)⟫;
  acc ← Signed.result;
  idxI ← #0;
  while idxI < ProjReg.rows do [ ⟪extractInnerBody⟫ ];
  addr1 ← ProjReg.outBase + idxJ; *addr1 ← acc;
  idxJ ← idxJ + one ]

/-- Emit `p_num[0 .. cols - 1]` and `p_den` (`= prevDet`) to `outBase`. -/
@[expose] def extractProjCode : Code .standard 32 := ram[
  idxJ ← #0;
  while idxJ < ProjReg.cols do [ ⟪extractColBody⟫ ];
  addr1 ← ProjReg.outBase + ProjReg.cols; *addr1 ← prevDet ]

end BareissCode

/-! ### Shared execution context, workspace layout, and frame helpers -/

/-- Persistent scalar and pointer registers `9 .. 19` invariant across Phases 0–3. -/
structure BaseRegs (inst : ProjectionInstance) (x y : Data 32) : Prop where
  /-- Row count `m`. -/
  rows : y.regs ProjReg.rows = inst.rows
  /-- Column count `n`. -/
  cols : y.regs ProjReg.cols = inst.cols
  /-- Preserved matrix base pointer. -/
  matBase : y.regs ProjReg.matBase = x.regs ProjReg.matBase
  /-- Preserved objective base pointer. -/
  objBase : y.regs ProjReg.objBase = x.regs ProjReg.objBase
  /-- Preserved workspace base pointer. -/
  wsBase : y.regs ProjReg.wsBase = x.regs ProjReg.wsBase
  /-- Pointer to `pivColBase` sub-array. -/
  pivColBase : y.regs pivColBase = x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1)
  /-- Pointer to `rowUsedBase` sub-array. -/
  rowUsedBase : y.regs rowUsedBase =
    x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows
  /-- Pointer to trailing output sub-array `outBase`. -/
  outBase : y.regs ProjReg.outBase =
    x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + 2 * inst.rows
  /-- Table row stride `m + 1`. -/
  stride : y.regs stride = inst.rows + 1
  /-- Constant `1`. -/
  one : y.regs one = 1
  /-- Constant `0`. -/
  zero : y.regs zero = 0

/-- Validated problem context shared across Phases 0–3. -/
structure ProjCtx (w L : ℕ) (inst : ProjectionInstance) (x : Data 32) : Prop where
  /-- Word width suffices for all `m × m` Gram–Bareiss minors. -/
  hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w
  /-- Matrix entry magnitude bound `|A[i, k]| < 2 ^ L`. -/
  hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L
  /-- Objective entry magnitude bound `|c[k]| < 2 ^ L`. -/
  hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L
  /-- Calling-convention memory layout precondition. -/
  hLayout : ValidProjectionInput w inst x

/-- Memory `m` stores row `i` of `T` in `wsBase`. -/
abbrev RowMem (inst : ProjectionInstance) (x : Data 32) (m : ℕ → ℕ)
    (T : Cslib.LinearAlgebra.IntTable) (i : ℕ) : Prop :=
  ∀ j < inst.rows + 1, m (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) = encode (T.entry i j)

/-- Memory `m` stores the first `lim` rows of `T` in `wsBase`. -/
abbrev TablePrefixMem (inst : ProjectionInstance) (x : Data 32) (m : ℕ → ℕ)
    (T : Cslib.LinearAlgebra.IntTable) (lim : ℕ) : Prop :=
  ∀ u < lim, RowMem inst x m T u

/-- Memory `m` stores all `m × (m + 1)` signed-encoded entries of `T` in `wsBase`. -/
abbrev TableMem (inst : ProjectionInstance) (x : Data 32) (m : ℕ → ℕ)
    (T : Cslib.LinearAlgebra.IntTable) : Prop :=
  TablePrefixMem inst x m T inst.rows

/-- Memory `m` stores `pivOfCol st inst.rows c` for every column `c < lim`. -/
abbrev PivColMem (inst : ProjectionInstance) (x : Data 32) (m : ℕ → ℕ)
    (st : Cslib.LinearAlgebra.BareissState) (lim : ℕ) : Prop :=
  ∀ c < lim, m (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + c) = pivOfCol st inst.rows c

/-- Memory `m` holds `0` across `rowUsedBase[0..m-1]`. -/
abbrev InitUsedMem (inst : ProjectionInstance) (x : Data 32) (m : ℕ → ℕ) : Prop :=
  ∀ u < inst.rows, m (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + u) = 0

/-- Row-major offset bound `i * (m + 1) + j < m * (m + 1)`. -/
theorem tbl_offset_lt {m i j : ℕ} (hi : i < m) (hj : j < m + 1) :
    i * (m + 1) + j < m * (m + 1) :=
  Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hi hj

private theorem mat_offset_lt {m n i k : ℕ} (hi : i < m) (hk : k < n) : i * n + k < m * n :=
  Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hi hk

private theorem modifies_ws {inst : ProjectionInstance} {x : Data 32} {m : ℕ → ℕ}
    (hm : Modifies (workspaceFootprint inst x) x.mem m) {a : ℕ}
    (hlo : x.regs ProjReg.wsBase ≤ a) (hhi : a < x.regs ProjReg.wsBase + workspaceLen inst)
    (v : ℕ) : Modifies (workspaceFootprint inst x) x.mem (Function.update m a v) := by
  simpa only [workspaceFootprint, Finset.union_self] using
    hm.trans (Modifies.write_of_owns ⟨hlo, hhi⟩ v)

/-- Writing table cell `(i, j)` stays inside `workspaceFootprint inst x`. -/
theorem modifies_tbl_write {inst : ProjectionInstance} {x : Data 32} {m : ℕ → ℕ}
    (hm : Modifies (workspaceFootprint inst x) x.mem m)
    {i j : ℕ} (hi : i < inst.rows) (hj : j < inst.rows + 1) (v : ℕ) :
    Modifies (workspaceFootprint inst x) x.mem
      (Function.update m (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) v) := by
  have := tbl_offset_lt hi hj
  exact modifies_ws hm (by omega) (by dsimp only [workspaceLen]; omega) v

/-- Writing `pivColBase[c]` stays inside `workspaceFootprint inst x`. -/
theorem modifies_pivCol_write {inst : ProjectionInstance} {x : Data 32} {m : ℕ → ℕ}
    (hm : Modifies (workspaceFootprint inst x) x.mem m) {c : ℕ} (hc : c < inst.rows) (v : ℕ) :
    Modifies (workspaceFootprint inst x) x.mem
      (Function.update m (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + c) v) :=
  modifies_ws hm (by omega) (by dsimp only [workspaceLen]; omega) v

/-- Writing `rowUsedBase[r]` stays inside `workspaceFootprint inst x`. -/
theorem modifies_rowUsed_write {inst : ProjectionInstance} {x : Data 32} {m : ℕ → ℕ}
    (hm : Modifies (workspaceFootprint inst x) x.mem m) {r : ℕ} (hr : r < inst.rows) (v : ℕ) :
    Modifies (workspaceFootprint inst x) x.mem
      (Function.update m
        (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + r) v) :=
  modifies_ws hm (by omega) (by dsimp only [workspaceLen]; omega) v

private theorem modifies_out_write {inst : ProjectionInstance} {x : Data 32} {m : ℕ → ℕ}
    (hm : Modifies (workspaceFootprint inst x) x.mem m) {j : ℕ} (hj : j ≤ inst.cols) (v : ℕ) :
    Modifies (workspaceFootprint inst x) x.mem
      (Function.update m
        (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + 2 * inst.rows + j) v) :=
  modifies_ws hm (by omega) (by dsimp only [workspaceLen]; omega) v

variable {w L : ℕ} {inst : ProjectionInstance} {x : Data 32}

/-- `(w - 2) + 2 = w` for signed subroutine width conversion. -/
theorem ProjCtx.hw_eq (ctx : ProjCtx w L inst x) : (w - 2) + 2 = w := by
  have := (bareissGramWidth_ge_32 _ L).trans ctx.hw
  omega

/-- Workspace base pointer plus expanded workspace length fits in word width `w`. -/
theorem ProjCtx.fitWs (ctx : ProjCtx w L inst x) :
    Fits w (x.regs ProjReg.wsBase +
      (inst.rows * (inst.rows + 1) + 2 * inst.rows + (inst.cols + 1))) := by
  obtain ⟨-, -, -, -, h, -⟩ := ctx.hLayout
  exact h

private theorem read_disjoint_block {base len off : ℕ} {y : Data 32}
    (hdisj : Disjoint (Block.mk base len).footprint (workspaceFootprint inst x))
    (hm : Modifies (workspaceFootprint inst x) x.mem y.mem) (hoff : off < len) :
    y.mem (base + off) = x.mem (base + off) :=
  hm _ (Finset.disjoint_left.mp hdisj
    (Block.mem_footprint.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hoff _⟩))

private theorem ProjCtx.readMat (ctx : ProjCtx w L inst x) {y : Data 32}
    (hm : Modifies (workspaceFootprint inst x) x.mem y.mem)
    {i k : ℕ} (hi : i < inst.rows) (hk : k < inst.cols) :
    y.mem (x.regs ProjReg.matBase + (i * inst.cols + k)) = encode (matGet inst i k) := by
  have hlt := mat_offset_lt hi hk
  obtain ⟨-, -, -, -, -, hDisjMat, -, hMemMat, -⟩ := ctx.hLayout
  rw [read_disjoint_block hDisjMat hm hlt, hMemMat _ hlt]
  rfl

private theorem ProjCtx.readObj (ctx : ProjCtx w L inst x) {y : Data 32}
    (hm : Modifies (workspaceFootprint inst x) x.mem y.mem) {k : ℕ} (hk : k < inst.cols) :
    y.mem (x.regs ProjReg.objBase + k) = encode (objGet inst k) := by
  obtain ⟨-, -, -, -, -, -, hDisjObj, -, hMemObj⟩ := ctx.hLayout
  rw [read_disjoint_block hDisjObj hm hk, hMemObj _ hk]
  rfl

/-! ### Phase 0: Workspace initialization -/

/-- Phase 0: Initialize workspace pointers, `pivColBase[0..m-1] ← m`, and
`rowUsedBase[0..m-1] ← 0`. -/
theorem exec_initWorkspaceCode (ctx : ProjCtx w L inst x) :
    ∃ y, ExecWithin w BareissCode.initWorkspaceCode x y (7 * inst.rows + 11) ∧
      BaseRegs inst x y ∧ y.regs prevDet = encode 1 ∧
      Modifies (workspaceFootprint inst x) x.mem y.mem ∧ InitUsedMem inst x y.mem := by
  obtain ⟨hRows, hCols, -⟩ := ctx.hLayout
  have hFit2 : Fits w 2 := lt_of_lt_of_le (by decide : 2 < 2 ^ 32)
    (Nat.pow_le_pow_right (by decide) ((bareissGramWidth_ge_32 _ L).trans ctx.hw))
  have hFitWs := ctx.fitWs
  let P (idx : ℕ) (y : Data 32) : Prop :=
    Modifies (workspaceFootprint inst x) x.mem y.mem ∧
    (∀ k < idx,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + k) = 0)
  refine WP.exists_execWithin ?_
  unfold BareissCode.initWorkspaceCode
  wram_exec * [BareissCode.initWorkspaceSetup, hRows]
  refine WP.loop_count (N := inst.rows) (T := 5) P (by decide) (by wram_simp [hRows])
    (by wram_simp [Nat.zero_le])
    ⟨by wram_simp [Modifies.refl], fun _ h => absurd h (by wram_simp)⟩ ?_ ?_
  · intro idx hlt v m hidx ⟨hy_mod, hy_used⟩
    wram_simp at hidx hy_mod hy_used
    wram_exec * [BareissCode.initWorkspaceBody, hRows, hidx]
    refine ⟨by wram_simp [hidx], ?_, fun k hk => ?_⟩
    · wram_simp [Data.write_mem]
      exact modifies_rowUsed_write (modifies_pivCol_write hy_mod hlt _) hlt _
    · rcases eq_or_ne k idx with rfl | hki
      · update_simp
      · update_simp using hy_used k (by omega)
  · intro v m _ ⟨hy_mod, hy_used⟩
    refine ⟨by wram_simp; omega, ?_, by wram_simp; decide, hy_mod, hy_used⟩
    refine ⟨by wram_simp [hRows], by wram_simp [hCols], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, ?_, by wram_simp, by wram_simp, by wram_simp⟩
    wram_simp
    omega

/-! ### Phase 1: Augmented Gram matrix construction -/

private theorem exec_gramMulAddTail {w : ℕ} (hw_eq : (w - 2) + 2 = w)
    {y : Data 32} {a b s : ℤ} (k : ℕ)
    (hfA : Cslib.GenericRAM.Signed.Fits (w - 2) a)
    (hfB : Cslib.GenericRAM.Signed.Fits (w - 2) b)
    (hfAB : Cslib.GenericRAM.Signed.Fits (w - 2) (a * b))
    (hfS : Cslib.GenericRAM.Signed.Fits (w - 2) s)
    (hL : y.regs Signed.left = encode a) (hR : y.regs Signed.right = encode b)
    (hAcc : y.regs acc = encode s) (hK : y.regs idxK = k) (hOne : y.regs one = 1)
    (hFitK : Fits w (k + 1)) :
    ∃ z, ExecWithin w BareissCode.gramMulAddTail y z 33 ∧
      z.mem = y.mem ∧ z.regs acc = encode (s + a * b) ∧ z.regs idxK = k + 1 := by
  rw [← hw_eq]
  rw [← hw_eq] at hFitK
  unfold BareissCode.gramMulAddTail
  refine WP.exists_execWithin ?_
  wram_call (Signed.exec_multiply (r := 23) hfA hfB hfAB _ ..) framed [hL, hR]
    with v₁ m₁ ⟨hz₁_res, hz₁_mem, -⟩
  wram_exec * [hAcc, hz₁_res]
  wram_call (Signed.exec_add (r := 23) hfS hfAB _ ..) framed [GenericRAM.Signed.Arithmetic.eval]
    with v₂ m₂ ⟨hz₂_res, hz₂_mem, -⟩
  wram_simp at hz₁_mem hz₂_mem
  wram_exec * [hz₂_res, hK, hOne]
  wram_simp [GenericRAM.Signed.Arithmetic.eval, hz₂_mem, hz₁_mem]

private theorem exec_gramRhsLoop (ctx : ProjCtx w L inst x)
    {y₀ : Data 32} (hbase : BaseRegs inst x y₀)
    (hmod : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    {i : ℕ} (hi : i < inst.rows)
    (hI : y₀.regs idxI = i) (hK : y₀.regs idxK = 0) (hAcc : y₀.regs acc = encode 0) :
    ∃ y, ExecWithin w (.loop (.lt idxK ProjReg.cols) BareissCode.gramRhsInnerBody)
        y₀ y (41 * inst.cols + 2) ∧
      y.mem = y₀.mem ∧ y.regs acc = encode (gramRhsSum inst i inst.cols) := by
  obtain ⟨-, -, hFitMat, hFitObj, -⟩ := ctx.hLayout
  let P (k : ℕ) (y : Data 32) : Prop :=
    y.mem = y₀.mem ∧ y.regs acc = encode (gramRhsSum inst i k)
  refine WP.exists_execWithin ?_
  refine WP.loop_count (N := inst.cols) (T := 39) P (by decide) hbase.cols
    (by rw [hK]; exact Nat.zero_le _) ⟨rfl, by rw [hK]; exact hAcc⟩ ?_ ?_
  · intro k hk v m hk_eq ⟨hy_mem, hy_acc⟩
    wram_simp at hk_eq hy_mem hy_acc
    subst hy_mem
    have hoff_lt := mat_offset_lt hi hk
    have hReadA := ctx.readMat hmod hi hk
    have hReadC := ctx.readObj hmod hk
    obtain ⟨hfA, hfC, hfProd, hfAcc, -⟩ :=
      gramStep_signedFits ctx.hw ctx.hMagA ctx.hMagC hk.le i 0 k
    unfold BareissCode.gramRhsInnerBody
    wram_exec * [hI, hbase.cols, hbase.matBase, hbase.objBase, hk_eq, hReadA, hReadC]
    wram_call (exec_gramMulAddTail ctx.hw_eq k hfA hfC hfProd hfAcc (by wram_simp) (by wram_simp)
        (by wram_simp [hy_acc]) (by wram_simp [hk_eq]) (by wram_simp [hbase.one]) (by fits)) framed
      with v₁ m₁ ⟨hz_mem, hz_acc, hz_k⟩
    wram_simp [P, gramRhsSum, Finset.sum_range_succ, hz_mem, hz_acc, hz_k]
  · intro v m _ ⟨hy_mem, hy_acc⟩
    exact ⟨by rw [hK]; omega, hy_mem, hy_acc⟩

private theorem exec_gramMatLoop (ctx : ProjCtx w L inst x)
    {y₀ : Data 32} (hbase : BaseRegs inst x y₀)
    (hmod : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    {i j : ℕ} (hi : i < inst.rows) (hj : j < inst.rows)
    (hI : y₀.regs idxI = i) (hJ : y₀.regs idxJ = j)
    (hK : y₀.regs idxK = 0) (hAcc : y₀.regs acc = encode 0) :
    ∃ y, ExecWithin w (.loop (.lt idxK ProjReg.cols) BareissCode.gramMatInnerBody)
        y₀ y (43 * inst.cols + 2) ∧
      y.mem = y₀.mem ∧ y.regs acc = encode (gramMatSum inst i j inst.cols) := by
  obtain ⟨-, -, hFitMat, -⟩ := ctx.hLayout
  let P (k : ℕ) (y : Data 32) : Prop :=
    y.mem = y₀.mem ∧ y.regs acc = encode (gramMatSum inst i j k)
  refine WP.exists_execWithin ?_
  refine WP.loop_count (N := inst.cols) (T := 41) P (by decide) hbase.cols
    (by rw [hK]; exact Nat.zero_le _) ⟨rfl, by rw [hK]; exact hAcc⟩ ?_ ?_
  · intro k hk v m hk_eq ⟨hy_mem, hy_acc⟩
    wram_simp at hk_eq hy_mem hy_acc
    subst hy_mem
    have hoff_i := mat_offset_lt hi hk
    have hoff_j := mat_offset_lt hj hk
    have hReadAi := ctx.readMat hmod hi hk
    have hReadAj := ctx.readMat hmod hj hk
    obtain ⟨hfAi, -, -, -, hfAj, hfProd, hfAcc⟩ :=
      gramStep_signedFits ctx.hw ctx.hMagA ctx.hMagC hk.le i j k
    unfold BareissCode.gramMatInnerBody
    wram_exec * [hI, hJ, hbase.cols, hbase.matBase, hk_eq, hReadAi, hReadAj]
    wram_call (exec_gramMulAddTail ctx.hw_eq k hfAi hfAj hfProd hfAcc (by wram_simp) (by wram_simp)
        (by wram_simp [hy_acc]) (by wram_simp [hk_eq]) (by wram_simp [hbase.one]) (by fits)) framed
      with v₁ m₁ ⟨hz_mem, hz_acc, hz_k⟩
    wram_simp [P, gramMatSum, Finset.sum_range_succ, hz_mem, hz_acc, hz_k]
  · intro v m _ ⟨hy_mem, hy_acc⟩
    exact ⟨by rw [hK]; omega, hy_mem, hy_acc⟩

private theorem exec_gramMatColLoop (ctx : ProjCtx w L inst x)
    {y₀ : Data 32} (hbase₀ : BaseRegs inst x y₀)
    {i : ℕ} (hi : i < inst.rows) (hI₀ : y₀.regs idxI = i) (hJ₀ : y₀.regs idxJ = 0)
    (hmod₀ : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    (hprev₀ : TablePrefixMem inst x y₀.mem (augGramTable inst) i)
    (him₀ : y₀.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + inst.rows)) =
      encode ((augGramTable inst).entry i inst.rows))
    (hused₀ : InitUsedMem inst x y₀.mem) :
    ∃ y, ExecWithin w (.loop (.lt idxJ ProjReg.rows) BareissCode.gramMatColBody)
        y₀ y (inst.rows * (43 * inst.cols + 12) + 2) ∧
      Modifies (workspaceFootprint inst x) x.mem y.mem ∧
      TablePrefixMem inst x y.mem (augGramTable inst) i ∧
      RowMem inst x y.mem (augGramTable inst) i ∧
      InitUsedMem inst x y.mem := by
  have hFitWs := ctx.fitWs
  let PCol (colIdx : ℕ) (z : Data 32) : Prop :=
    Modifies (workspaceFootprint inst x) x.mem z.mem ∧
    TablePrefixMem inst x z.mem (augGramTable inst) i ∧
    z.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + inst.rows)) =
      encode ((augGramTable inst).entry i inst.rows) ∧
    (∀ v < colIdx,
      z.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + v)) =
        encode ((augGramTable inst).entry i v)) ∧
    InitUsedMem inst x z.mem
  refine WP.exists_execWithin ?_
  refine WP.loop_count (N := inst.rows) (T := 43 * inst.cols + 10) PCol (by decide) hbase₀.rows
    (by rw [hJ₀]; exact Nat.zero_le _)
    ⟨hmod₀, hprev₀, him₀, fun _ h => absurd h (by rw [hJ₀]; exact Nat.not_lt_zero _),
      hused₀⟩ ?_ ?_
  · intro j hj v m hj_eq ⟨hz_mod, hz_prev, hz_im, hz_row, hz_used⟩
    wram_simp at hj_eq hz_mod hz_prev hz_im hz_row hz_used
    have hoff_ij := tbl_offset_lt hi (Nat.lt_succ_of_lt hj)
    wram_exec * [BareissCode.gramMatColBody]
    wram_call (exec_gramMatLoop ctx (by struct_frame hbase₀) (by wram_simp [hz_mod]) hi hj
        (by wram_simp [hI₀]) (by wram_simp [hj_eq]) rfl rfl) framed
      with v₁ m₁ ⟨rfl, hz₂_acc⟩
    wram_exec * [hI₀, hj_eq, hbase₀.stride, hbase₀.wsBase, hbase₀.one, hz₂_acc]
    refine ⟨by wram_simp [hj_eq], ?_,
      fun u hu v' hv' => by update_simp using hz_prev u hu v' hv',
      by update_simp using hz_im, fun v' hv' => ?_,
      fun u hu => by update_simp using hz_used u hu⟩
    · wram_simp [Data.write_mem]
      exact modifies_tbl_write hz_mod hi (Nat.lt_succ_of_lt hj) _
    · rcases eq_or_ne v' j with rfl | hvj
      · update_simp
        rw [augGramTable_entry inst hi (Nat.lt_succ_of_lt hj), ite_eq_left hj]
      · update_simp using hz_row v' (by omega)
  · intro v m _ ⟨hy_mod, hy_prev, hy_im, hy_row, hy_used⟩
    refine ⟨by rw [hJ₀, Nat.sub_zero], hy_mod, hy_prev, fun v' hv' => ?_, hy_used⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv' with hlt | rfl
    · exact hy_row v' hlt
    · exact hy_im

/-- Phase 1: Build the `m × (m + 1)` augmented Gram table `augGramTable inst` at `wsBase`,
preserving `rowUsedBase`. -/
theorem exec_buildGramCode (ctx : ProjCtx w L inst x)
    {y₀ : Data 32} (hbase₀ : BaseRegs inst x y₀) (hdet₀ : y₀.regs prevDet = encode 1)
    (hmod₀ : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    (hused₀ : InitUsedMem inst x y₀.mem) :
    ∃ y, ExecWithin w BareissCode.buildGramCode y₀ y
        (43 * inst.rows ^ 2 * inst.cols + 41 * inst.rows * inst.cols +
          12 * inst.rows ^ 2 + 14 * inst.rows + 3) ∧
      BaseRegs inst x y ∧ y.regs prevDet = encode 1 ∧
      Modifies (workspaceFootprint inst x) x.mem y.mem ∧
      TableMem inst x y.mem (augGramTable inst) ∧ InitUsedMem inst x y.mem := by
  have hFitWs := ctx.fitWs
  let PRow (rowIdx : ℕ) (y : Data 32) : Prop :=
    Modifies (workspaceFootprint inst x) x.mem y.mem ∧
    TablePrefixMem inst x y.mem (augGramTable inst) rowIdx ∧
    InitUsedMem inst x y.mem
  let rowBodyBudget := 43 * inst.rows * inst.cols + 41 * inst.cols + 12 * inst.rows + 12
  refine WP.exists_execWithin ?_
  unfold BareissCode.buildGramCode
  wram_exec *
  refine WP.loop_count (N := inst.rows) (T := rowBodyBudget) PRow (by decide)
    (by wram_simp [hbase₀.rows]) (by wram_simp [Nat.zero_le])
    ⟨hmod₀, fun _ h => absurd h (by wram_simp), hused₀⟩ ?_ ?_
  · intro i hi v m hi_eq ⟨hy_mod, hy_tbl, hy_used⟩
    wram_simp at hi_eq hy_mod hy_tbl hy_used
    have hoff_im := tbl_offset_lt hi (Nat.lt_succ_self inst.rows)
    wram_exec * [BareissCode.gramRowBody]
    wram_call (exec_gramRhsLoop ctx (by struct_frame hbase₀) (by wram_simp [hy_mod]) hi
        (by wram_simp [hi_eq]) rfl rfl) framed
      with v₁ m₁ ⟨rfl, hy₂_acc⟩
    wram_exec * [hi_eq, hbase₀.stride, hbase₀.rows, hbase₀.wsBase, hy₂_acc]
    wram_call (exec_gramMatColLoop ctx (by struct_frame hbase₀) hi (by wram_simp [hi_eq]) rfl
        (by
          wram_simp [Data.write_mem]
          exact modifies_tbl_write hy_mod hi (Nat.lt_succ_self _) _)
        (fun u hu v' hv' => by update_simp using hy_tbl u hu v' hv')
        (by
          update_simp
          rw [augGramTable_entry inst hi (Nat.lt_succ_self _), ite_eq_right (lt_irrefl _)])
        (fun u hu => by update_simp using hy_used u hu)) framed
      with v₂ m₂ ⟨hy₄_mod, hy₄_prev, hy₄_row, hy₄_used⟩
    wram_exec * [hi_eq, hbase₀.one]
    dsimp only [PRow]
    wram_simp [hi_eq]
    refine ⟨?_, hy₄_mod, fun u hu v' hv' => ?_, hy₄_used⟩
    · dsimp only [rowBodyBudget]
      ring_nf
      omega
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · exact hy₄_prev u hlt v' hv'
      · exact hy₄_row v' hv'
  · intro v m _ ⟨hy_mod, hy_tbl, hy_used⟩
    refine ⟨?_, by struct_frame hbase₀, by wram_simp [hdet₀], hy_mod, hy_tbl, hy_used⟩
    dsimp only [rowBodyBudget]
    wram_simp
    ring_nf
    omega

/-! ### Phase 3: Projection numerator and denominator extraction -/

private theorem projExtractSum_succ (inst : ProjectionInstance) (j col : ℕ) :
    projExtractSum inst j (col + 1) =
      projExtractSum inst j col - matGet inst col j * gramYNum inst col := by
  unfold projExtractSum
  rw [Finset.sum_range_succ]
  ring

private theorem exec_extractInnerBody (ctx : ProjCtx w L inst x)
    {z : Data 32} (hz_base : BaseRegs inst x z)
    (hz_mod : Modifies (workspaceFootprint inst x) x.mem z.mem)
    (htbl : TableMem inst x z.mem (gramBareissFinal inst).table)
    (hpiv : PivColMem inst x z.mem (gramBareissFinal inst) inst.rows)
    {j col : ℕ} (hj : j < inst.cols) (hcol : col < inst.rows)
    (hz_i : z.regs idxI = col) (hz_j : z.regs idxJ = j)
    (hz_acc : z.regs acc = encode (projExtractSum inst j col)) :
    ∃ z', ExecWithin w BareissCode.extractInnerBody z z' 46 ∧
      z'.mem = z.mem ∧ z'.regs idxI = col + 1 ∧
      z'.regs acc = encode (projExtractSum inst j (col + 1)) := by
  obtain ⟨-, -, hFitMat, -⟩ := ctx.hLayout
  obtain ⟨-, hfY, hfMat, -, -, hfMatY, hfSum⟩ := extract_signedFits ctx.hw ctx.hMagA ctx.hMagC
  have hw_eq := ctx.hw_eq
  have hFitWs := ctx.fitWs
  have hReadPiv := hpiv col hcol
  set p := pivOfCol (gramBareissFinal inst) inst.rows col
  by_cases hp : p < inst.rows
  · have hoff_mat := mat_offset_lt hcol hj
    have hoff_p := tbl_offset_lt hp (Nat.lt_succ_self _)
    have hReadA := ctx.readMat hz_mod hcol hj
    have hReadY := htbl p hp inst.rows (Nat.lt_succ_self _)
    rw [← hw_eq]
    rw [← hw_eq] at hFitMat hFitWs
    unfold BareissCode.extractInnerBody
    refine WP.exists_execWithin ?_
    wram_exec * [hz_base.pivColBase, hz_base.rows, hz_base.cols, hz_base.matBase,
      hz_base.stride, hz_base.wsBase, hz_i, hz_j, p, hReadPiv, hp, hReadA, hReadY]
    wram_call (Signed.exec_multiply (r := 23) (hfMat col j) (hfY p hp)
      (hfMatY col j p hp) _ ..) framed [hReadA, hReadY, hReadPiv, p]
      with v₁ m₁ ⟨hz₁_res, hz₁_mem, -⟩
    wram_exec * [hz_acc, hz₁_res]
    wram_call (Signed.exec_subtract (r := 23) (hfSum hcol.le j) (hfMatY col j p hp)
      _ ..) framed [GenericRAM.Signed.Arithmetic.eval, p]
      with v₂ m₂ ⟨hz₂_res, hz₂_mem, -⟩
    wram_simp at hz₁_mem hz₂_mem
    wram_exec * [hz₂_res, hz_i, hz_base.one]
    wram_simp [GenericRAM.Signed.Arithmetic.eval, projExtractSum_succ, gramYNum, ite_eq_left hp,
      hz₂_mem, hz₁_mem, p]
  · refine WP.exists_execWithin ?_
    wram_exec * [BareissCode.extractInnerBody, hz_base.pivColBase, hz_base.rows, hz_base.one,
      hz_i, hReadPiv, hp]
    wram_simp [projExtractSum_succ, gramYNum, p, ite_eq_right hp, mul_zero, sub_zero, hz_acc]

private theorem exec_extractColBody (ctx : ProjCtx w L inst x)
    {y : Data 32} (hy_base : BaseRegs inst x y)
    (hy_det : y.regs prevDet = encode (gramBareissFinal inst).pivotDet)
    (hy_mod : Modifies (workspaceFootprint inst x) x.mem y.mem)
    (htbl : TableMem inst x y.mem (gramBareissFinal inst).table)
    (hpiv : PivColMem inst x y.mem (gramBareissFinal inst) inst.rows)
    {j : ℕ} (hj : j < inst.cols) (hy_j : y.regs idxJ = j) :
    let outAddr := x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + 2 * inst.rows
    ∃ y₃, ExecWithin w BareissCode.extractColBody y y₃ (48 * inst.rows + 24) ∧
      y₃.regs idxJ = j + 1 ∧
      y₃.mem = Function.update y.mem (outAddr + j)
        (encode (projExtractSum inst j inst.rows)) := by
  intro outAddr
  obtain ⟨-, -, -, hFitObj, -⟩ := ctx.hLayout
  obtain ⟨hfDet, -, -, hfObj, hfDetObj, -⟩ := extract_signedFits ctx.hw ctx.hMagA ctx.hMagC
  have hw_eq := ctx.hw_eq
  have hFitWs := ctx.fitWs
  have hReadCj := ctx.readObj hy_mod hj
  let PIn (colLim : ℕ) (z : Data 32) : Prop :=
    z.mem = y.mem ∧ z.regs acc = encode (projExtractSum inst j colLim)
  rw [← hw_eq]
  rw [← hw_eq] at hFitObj hFitWs
  refine WP.exists_execWithin ?_
  unfold BareissCode.extractColBody
  wram_exec * [hy_det, hy_base.objBase, hy_j, hReadCj]
  wram_call (Signed.exec_multiply (r := 23) hfDet (hfObj j) (hfDetObj j) _ ..) framed [hReadCj]
    with v₁ m₁ ⟨hz₁_res, hz₁_mem, -⟩
  wram_exec * [hz₁_res]
  refine WP.loop_count (N := inst.rows) (T := 46) PIn (by decide) (by wram_simp [hy_base.rows])
    (by wram_simp [Nat.zero_le])
    ⟨by wram_simp [hz₁_mem], by
      wram_simp [projExtractSum, Finset.sum_range_zero, sub_zero,
        GenericRAM.Signed.Arithmetic.eval]⟩ ?_ ?_
  · intro col hcol v₂ m₂ hcol_eq ⟨hz_mem, hz_acc⟩
    wram_simp at hcol_eq hz_mem hz_acc
    subst hz_mem
    wram_call (exec_extractInnerBody (w := (w - 2) + 2) (hw_eq.symm ▸ ctx)
        (by struct_frame hy_base) (by wram_simp [hy_mod])
        (by wram_simp; exact htbl) (by wram_simp; exact hpiv)
        hj hcol (by wram_simp [hcol_eq]) (by wram_simp [hy_j]) (by wram_simp [hz_acc]))
      with z' ⟨hz'_mem, hz'_i, hz'_acc⟩
    exact ⟨le_rfl, hz'_i, by wram_simp [hz'_mem], hz'_acc⟩
  · intro v₂ m₂ _ ⟨hy₂_mem, hy₂_acc⟩
    wram_simp at hy₂_mem
    wram_exec * [hy_base.outBase, hy_base.one, hy_j, hy₂_acc]
    refine ⟨by wram_simp [hy_j], by wram_simp [Data.write_mem, hy₂_mem, outAddr]⟩

/-- Phase 3: Extract `p_num[0 .. cols - 1]` and `p_den` (`= pivotDet`) into `outBase`. -/
theorem exec_extractProjCode (ctx : ProjCtx w L inst x)
    {y₀ : Data 32} (hbase₀ : BaseRegs inst x y₀)
    (hdet₀ : y₀.regs prevDet = encode (gramBareissFinal inst).pivotDet)
    (hmod₀ : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    (htbl₀ : TableMem inst x y₀.mem (gramBareissFinal inst).table)
    (hpiv₀ : PivColMem inst x y₀.mem (gramBareissFinal inst) inst.rows) :
    ∃ y, ExecWithin w BareissCode.extractProjCode y₀ y
        (48 * inst.rows * inst.cols + 26 * inst.cols + 5) ∧
      BaseRegs inst x y ∧ Modifies (workspaceFootprint inst x) x.mem y.mem ∧
      (∀ j : Fin inst.cols,
        y.mem (y.regs ProjReg.outBase + j.val) = encode (projNumVec inst j)) ∧
      y.mem (y.regs ProjReg.outBase + inst.cols) = encode (projDenVal inst) := by
  have hFitWs := ctx.fitWs
  let outAddr := x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + 2 * inst.rows
  let PJ (jLim : ℕ) (y : Data 32) : Prop :=
    Modifies (workspaceFootprint inst x) x.mem y.mem ∧
    (∀ u < jLim, y.mem (outAddr + u) = encode (projExtractSum inst u inst.rows)) ∧
    (∀ a, a < outAddr → y.mem a = y₀.mem a)
  let colBudget := 48 * inst.rows + 24
  refine WP.exists_execWithin ?_
  unfold BareissCode.extractProjCode
  wram_exec *
  refine WP.loop_count (N := inst.cols) (T := colBudget) PJ (by decide)
    (by wram_simp [hbase₀.cols]) (by wram_simp [Nat.zero_le])
    ⟨hmod₀, fun _ h => absurd h (by wram_simp), fun _ _ => rfl⟩ ?_ ?_
  · intro j hj v m hj_eq ⟨hy_mod, hy_out, hy_low⟩
    wram_simp at hj_eq hy_mod hy_out hy_low
    wram_call (exec_extractColBody ctx (by struct_frame hbase₀)
        (by wram_simp [hdet₀]) (by wram_simp [hy_mod])
        (fun u hu v' hv' => by
          have := tbl_offset_lt hu hv'
          wram_simp
          exact (hy_low _ (by omega)).trans (htbl₀ u hu v' hv'))
        (fun c hc => by
          wram_simp
          exact (hy_low _ (by omega)).trans (hpiv₀ c hc)) hj (by wram_simp [hj_eq]))
      with y₃ ⟨hy₃_j, hy₃_mem⟩
    wram_simp at hy₃_mem
    refine ⟨le_rfl, hy₃_j, hy₃_mem ▸ modifies_out_write hy_mod hj.le _, ?_, fun a ha => by
      update_simp [hy₃_mem] using hy_low a ha⟩
    intro u hu
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
    · update_simp [hy₃_mem] using hy_out u hlt
    · update_simp [hy₃_mem]
  · intro v m _ ⟨hy₁_mod, hy₁_out, _⟩
    wram_simp at hy₁_mod hy₁_out
    wram_exec * [hbase₀.outBase, hbase₀.cols, hdet₀]
    refine ⟨?_, by struct_frame hbase₀, ?_, ?_, ?_⟩
    · dsimp only [colBudget]
      wram_simp
      ring_nf
      omega
    · wram_simp [Data.write_mem]
      exact modifies_out_write hy₁_mod le_rfl _
    · intro j
      wram_simp [Data.write_mem, hbase₀.outBase]
      update_simp using hy₁_out j.val j.isLt
    · wram_simp [Data.write_mem, hbase₀.outBase]
      exact Function.update_self _ _ _

end Cslib.Algorithms.WordRAM.LinearProgramming.Internal
