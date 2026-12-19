/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.LinearProgramming.CircuitImbalance.Internal.OuterPhases
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Ring

/-!
# Phase 2: Fraction-Free Sylvester–Bareiss Elimination (`bareissElimCode`)

Defines the `@[expose]` Phase-2 `BareissCode` subroutines (`findPivotBody` .. `bareissElimCode`)
and proves `exec_bareissElimCode`: starting from `augGramTable inst` in `wsBase` with
`prevDet = encode 1` and cleared `rowUsedBase`, `BareissCode.bareissElimCode` computes
`gramBareissFinal inst` in `87 * m³ + 114 * m² + 20 * m + 3` instructions while preserving
`BaseRegs` and framing all writes inside `workspaceFootprint inst x`.
-/

public section

namespace Cslib.Algorithms.WordRAM.LinearProgramming.Internal

open Cslib.WordRAM Cslib.WordRAM.Signed Cslib.LinearAlgebra

/-- Encoded pivot entry `T[pivRow, col]`. -/
abbrev pivVal : Fin 32 := 25
/-- Saved encoded entry `T[i, col]`. -/
abbrev rowIC : Fin 32 := 26

namespace BareissCode

/-- Scan row `idxI` to record the first unpivoted row with nonzero entry in column `idxK`. -/
@[expose] def findPivotBody : Code .standard 32 := ram[
  if pivRow = ProjReg.rows then [
    addr1 ← rowUsedBase + idxI; tmp1 ← *addr1;
    if tmp1 = zero then [
      tmp2 ← idxI * stride; tmp2 ← tmp2 + idxK;
      addr2 ← ProjReg.wsBase + tmp2; tmp2 ← *addr2;
      if zero < tmp2 then [ pivRow ← idxI ] else [ pivRow ← pivRow ] ]
    else [ pivRow ← pivRow ] ]
  else [ pivRow ← pivRow ];
  idxI ← idxI + one ]

/-- Execute one Sylvester–Bareiss exact division update on cell `(idxI, idxJ)`. -/
@[expose] def bareissCellBody : Code .standard 32 := ram[
  Signed.left ← pivVal;
  tmp1 ← idxI * stride; tmp1 ← tmp1 + idxJ;
  addr1 ← ProjReg.wsBase + tmp1; Signed.right ← *addr1;
  ⟪Signed.multiply (r := 23)⟫;
  acc ← Signed.result;
  Signed.left ← rowIC;
  tmp2 ← pivRow * stride; tmp2 ← tmp2 + idxJ;
  addr2 ← ProjReg.wsBase + tmp2; Signed.right ← *addr2;
  ⟪Signed.multiply (r := 23)⟫;
  Signed.left ← acc;
  Signed.right ← Signed.result;
  ⟪Signed.subtract (r := 23)⟫;
  Signed.left ← Signed.result;
  Signed.right ← prevDet;
  ⟪Signed.divide (r := 23)⟫;
  tmp1 ← idxI * stride; tmp1 ← tmp1 + idxJ;
  addr1 ← ProjReg.wsBase + tmp1; *addr1 ← Signed.result;
  idxJ ← idxJ + one ]

/-- Update row `idxI` during Bareiss elimination of column `idxK`. -/
@[expose] def bareissRowBody : Code .standard 32 := ram[
  if idxI = pivRow then [ pivRow ← pivRow ]
  else [
    tmp1 ← idxI * stride; tmp1 ← tmp1 + idxK;
    addr1 ← ProjReg.wsBase + tmp1; rowIC ← *addr1;
    idxJ ← #0;
    while idxJ < stride do [ ⟪bareissCellBody⟫ ] ];
  idxI ← idxI + one ]

/-- Eliminate column `idxK` of the `m × (m + 1)` augmented Gram table. -/
@[expose] def bareissColBody : Code .standard 32 := ram[
  pivRow ← ProjReg.rows; idxI ← #0;
  while idxI < ProjReg.rows do [ ⟪findPivotBody⟫ ];
  if pivRow < ProjReg.rows then [
    addr1 ← pivColBase + idxK; *addr1 ← pivRow;
    addr2 ← rowUsedBase + pivRow; *addr2 ← one;
    tmp1 ← pivRow * stride; tmp1 ← tmp1 + idxK;
    addr1 ← ProjReg.wsBase + tmp1; pivVal ← *addr1;
    idxI ← #0;
    while idxI < ProjReg.rows do [ ⟪bareissRowBody⟫ ];
    prevDet ← pivVal ]
  else [ addr1 ← pivColBase + idxK; *addr1 ← ProjReg.rows ];
  idxK ← idxK + one ]

/-- Complete fraction-free Bareiss–Jordan elimination across columns `0 .. rows - 1`. -/
@[expose] def bareissElimCode : Code .standard 32 := ram[
  idxK ← #0;
  while idxK < ProjReg.rows do [ ⟪bareissColBody⟫ ] ]

end BareissCode

variable {w L : ℕ} {inst : ProjectionInstance} {x : Data 32}

private abbrev RowUsedMem (inst : ProjectionInstance) (x : Data 32) (m : ℕ → ℕ)
    (rows : List ℕ) : Prop :=
  ∀ r < inst.rows,
    m (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + r) =
      if r ∈ rows then 1 else 0

private structure BareissStateInv (inst : ProjectionInstance) (x : Data 32) (col : ℕ)
    (st : BareissState) (y : Data 32) : Prop where
  prevDet : y.regs prevDet = encode st.pivotDet
  mod : Modifies (workspaceFootprint inst x) x.mem y.mem
  tbl : TableMem inst x y.mem st.table
  used : RowUsedMem inst x y.mem st.pivotRows
  piv : PivColMem inst x y.mem st col

private structure RowSplitInv (inst : ProjectionInstance) (x : Data 32)
    (st st' : BareissState) (p : ℕ) (y₃ : Data 32) (lim : ℕ) (z : Data 32) : Prop where
  pr : z.regs pivRow = p
  mod : Modifies (workspaceFootprint inst x) x.mem z.mem
  done : TablePrefixMem inst x z.mem st'.table lim
  todo : ∀ u, lim ≤ u → u < inst.rows → RowMem inst x z.mem st.table u
  high : ∀ a, a ≥ x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) → z.mem a = y₃.mem a

private theorem zero_lt_encode_iff {z : ℤ} : 0 < encode z ↔ z ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not]
  exact encode_injective.eq_iff (b := 0)

private theorem bareissStep_entry_eq {st : BareissState} {col p r j : ℕ}
    (hinv : BareissInv (augGramTable inst) col st)
    (hfind : findPivotRow st col = some p) (hr : r < inst.rows) (hj : j < inst.rows + 1) :
    (bareissStep st col).table.entry r j =
      if r = p then st.table.entry p j
      else (st.table.entry p col * st.table.entry r j -
        st.table.entry r col * st.table.entry p j) / st.pivotDet := by
  dsimp only [bareissStep]
  rw [hfind, show st.table.numRows = inst.rows from hinv.dims.left,
    show st.table.numCols = inst.rows + 1 from hinv.dims.right]
  exact Cslib.RowTable.entry_tabulate_of_lt _ hr hj

private theorem pivColMem_step {st : BareissState} {col : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hinv : BareissInv (augGramTable inst) col st) (hpiv : PivColMem inst x m₁ st col)
    (hupd : ∀ c < col + 1,
      m₂ (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + c) =
        Function.update m₁ (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col)
          ((findPivotRow st col).getD inst.rows)
          (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + c)) :
    PivColMem inst x m₂ (bareissStep st col) (col + 1) := by
  have hnone_col : (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.snd == col) = none :=
    List.find?_eq_none.mpr fun ⟨_, q⟩ hq => by
      simpa using fun h : q = col =>
        Nat.lt_irrefl col (hinv.col_lt col (h ▸ (List.of_mem_zip hq).right))
  intro c hc
  rw [hupd c hc]
  rcases eq_or_ne c col with rfl | hcc
  · rw [Function.update_self]
    cases hfind : findPivotRow st c with
    | none => simp [bareissStep, hfind, pivOfCol, hnone_col]
    | some p =>
      simp [bareissStep, hfind, pivOfCol, List.zip_append hinv.len_eq, List.find?_append,
        hnone_col]
  · rw [Function.update_of_ne (by omega)]
    have hprev := hpiv c (by omega)
    cases hfind : findPivotRow st col with
    | none => simpa [bareissStep, hfind] using hprev
    | some p =>
      simp only [bareissStep, hfind, pivOfCol, List.zip_append hinv.len_eq, List.zip_cons_cons,
        List.zip_nil_right, List.find?_append]
      unfold pivOfCol at hprev
      cases hfc : (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.snd == c) with
      | none =>
        rw [hfc] at hprev
        simpa [beq_eq_false_iff_ne.mpr (Ne.symm hcc)] using hprev
      | some _ =>
        rw [hfc] at hprev
        exact hprev

private theorem exec_findPivotBody (ctx : ProjCtx w L inst x)
    {st : BareissState} {col : ℕ} (hcol : col < inst.rows)
    {y : Data 32} (hy_base : BaseRegs inst x y) (hy_k : y.regs idxK = col)
    (hr : y.regs idxI < inst.rows)
    (htbl : ∀ r < inst.rows,
      y.mem (x.regs ProjReg.wsBase + (r * (inst.rows + 1) + col)) =
        encode (st.table.entry r col))
    (hused : RowUsedMem inst x y.mem st.pivotRows) :
    ∃ z, ExecWithin w BareissCode.findPivotBody y z 13 ∧
      z.mem = y.mem ∧ z.regs idxI = y.regs idxI + 1 ∧
      z.regs pivRow =
        if y.regs pivRow = inst.rows then
          if y.regs idxI ∉ st.pivotRows ∧ st.table.entry (y.regs idxI) col ≠ 0 then
            y.regs idxI
          else inst.rows
        else y.regs pivRow := by
  have hFitWs := ctx.fitWs
  have hoff := tbl_offset_lt hr (Nat.lt_succ_of_lt hcol)
  by_cases hpiv_eq : y.regs pivRow = inst.rows
  · by_cases hrmem : y.regs idxI ∈ st.pivotRows
    · have hused1 := (hused _ hr).trans (ite_eq_left hrmem)
      wram_exec * [BareissCode.findPivotBody, hpiv_eq, hy_base.rows, hy_base.rowUsedBase,
        hy_base.zero, hy_base.one, hused1]
      wram_simp [hpiv_eq, hrmem]
      simp
    · have hused0 := (hused _ hr).trans (ite_eq_right hrmem)
      by_cases hnz : st.table.entry (y.regs idxI) col = 0
      · have htbl0 : y.mem (x.regs ProjReg.wsBase +
            (y.regs idxI * (inst.rows + 1) + col)) = 0 := by
          rw [htbl _ hr, hnz]
          rfl
        wram_exec * [BareissCode.findPivotBody, hpiv_eq, hy_base.rows, hy_base.rowUsedBase,
          hy_base.wsBase, hy_base.stride, hy_base.zero, hy_base.one, hy_k, hused0, htbl0]
        wram_simp [hpiv_eq, hnz]
        simp
      · have htbl_pos : 0 < y.mem (x.regs ProjReg.wsBase +
            (y.regs idxI * (inst.rows + 1) + col)) :=
          (htbl _ hr).symm ▸ zero_lt_encode_iff.mpr hnz
        wram_exec * [BareissCode.findPivotBody, hpiv_eq, hy_base.rows, hy_base.rowUsedBase,
          hy_base.wsBase, hy_base.stride, hy_base.zero, hy_base.one, hy_k, hused0, htbl_pos]
        wram_simp [hpiv_eq, hrmem, hnz]
        simp [hnz]
  · wram_exec * [BareissCode.findPivotBody, hpiv_eq, hy_base.rows, hy_base.one]
    wram_simp [hpiv_eq]

private theorem exec_findPivotLoop (ctx : ProjCtx w L inst x)
    {st : BareissState} {col : ℕ} (hcol : col < inst.rows) (hdims : st.table.numRows = inst.rows)
    {y₀ : Data 32} (hbase₀ : BaseRegs inst x y₀)
    (htbl : ∀ r < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + (r * (inst.rows + 1) + col)) =
        encode (st.table.entry r col))
    (hused : RowUsedMem inst x y₀.mem st.pivotRows)
    (hK0 : y₀.regs idxK = col) (hPiv0 : y₀.regs pivRow = inst.rows) (hI0 : y₀.regs idxI = 0) :
    ∃ y, ExecWithin w (.loop (.lt idxI ProjReg.rows) BareissCode.findPivotBody)
        y₀ y (15 * inst.rows + 2) ∧
      y.mem = y₀.mem ∧
      y.regs pivRow = (findPivotRow st col).getD inst.rows := by
  let pred (r : ℕ) : Bool := !st.pivotRows.contains r && decide (st.table.entry r col ≠ 0)
  let P (r : ℕ) (y : Data 32) : Prop :=
    y.mem = y₀.mem ∧ y.regs pivRow = ((List.range r).find? pred).getD inst.rows
  refine WP.exists_execWithin ?_
  refine WP.loop_count (N := inst.rows) (T := 13) P (by decide) hbase₀.rows
    (by rw [hI0]; exact Nat.zero_le _) ⟨rfl, by rw [hI0]; exact hPiv0⟩ ?_ ?_
  · intro r hr v m hr_eq ⟨hy_mem, hy_piv⟩
    wram_simp at hr_eq hy_mem hy_piv
    subst hy_mem
    wram_call (exec_findPivotBody ctx hcol (by struct_frame hbase₀) (by wram_simp [hK0])
        (by wram_simp [hr_eq]; exact hr) (by wram_simp; exact htbl) (by wram_simp; exact hused))
      with z ⟨hz_mem, hz_i, hz_piv⟩
    refine ⟨le_rfl, by wram_simp [hz_i, hr_eq], by wram_simp [hz_mem], ?_⟩
    rw [hz_piv, List.range_succ, List.find?_append]
    wram_simp [hr_eq]
    cases hfind : (List.range r).find? pred with
    | none =>
      simp only [hfind, Option.getD_none] at hy_piv
      rw [ite_eq_left hy_piv]
      by_cases hqual : r ∉ st.pivotRows ∧ st.table.entry r col ≠ 0 <;> simp [pred, hqual]
    | some pFound =>
      simp only [hfind, Option.getD_some] at hy_piv
      have hp_lt : pFound < inst.rows :=
        (List.mem_range.mp (List.mem_of_find?_eq_some hfind)).trans hr
      rw [ite_eq_right (by omega)]
      exact hy_piv
  · intro v m _ ⟨hy_mem, hy_piv⟩
    refine ⟨by rw [hI0]; omega, hy_mem, ?_⟩
    unfold findPivotRow
    rw [hdims]
    exact hy_piv

private theorem exec_bareissCellBody (ctx : ProjCtx w L inst x)
    {st : BareissState} {col p i j : ℕ}
    (hinv : BareissInv (augGramTable inst) col st)
    (hcol : col < inst.rows) (hp : p < inst.rows) (hi : i < inst.rows) (hj : j < inst.rows + 1)
    {y : Data 32} (hy_base : BaseRegs inst x y)
    (hy_pr : y.regs pivRow = p) (hy_pv : y.regs pivVal = encode (st.table.entry p col))
    (hy_ric : y.regs rowIC = encode (st.table.entry i col))
    (hy_det : y.regs prevDet = encode st.pivotDet)
    (hy_i : y.regs idxI = i) (hy_j : y.regs idxJ = j)
    (hReadIJ : y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
      encode (st.table.entry i j))
    (hReadPJ : y.mem (x.regs ProjReg.wsBase + (p * (inst.rows + 1) + j)) =
      encode (st.table.entry p j)) :
    ∃ z, ExecWithin w BareissCode.bareissCellBody y z 85 ∧
      z.regs idxJ = j + 1 ∧
      z.mem = Function.update y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j))
        (encode ((st.table.entry p col * st.table.entry i j -
          st.table.entry i col * st.table.entry p j) / st.pivotDet)) := by
  have hw_eq := ctx.hw_eq
  have hFitWs := ctx.fitWs
  have hoff_ij := tbl_offset_lt hi hj
  have hoff_pj := tbl_offset_lt hp hj
  obtain ⟨hfPV, hfIJ, hfRIC, hfPJ, hfDet, hfProd1, hfProd2, hfDiff⟩ :=
    bareissCell_signedFits ctx.hw ctx.hMagA ctx.hMagC hinv hcol hp hi hj
  rw [← hw_eq]
  rw [← hw_eq] at hFitWs
  unfold BareissCode.bareissCellBody
  refine WP.exists_execWithin ?_
  wram_exec * [hy_pv, hy_i, hy_j, hy_base.stride, hy_base.wsBase, hReadIJ]
  wram_call (Signed.exec_multiply (r := 23) hfPV hfIJ hfProd1 _ ..) framed
    with v₁ m₁ ⟨hz₁_res, hz₁_mem, -⟩
  wram_exec * [hz₁_res, hy_ric, hy_pr, hy_base.stride, hy_j, hy_base.wsBase, hz₁_mem, hReadPJ]
  wram_call (Signed.exec_multiply (r := 23) hfRIC hfPJ hfProd2 _ ..) framed
    with v₂ m₂ ⟨hz₂_res, hz₂_mem, -⟩
  wram_exec * [hz₂_res, GenericRAM.Signed.Arithmetic.eval]
  wram_call (Signed.exec_subtract (r := 23) hfProd1 hfProd2 _ ..) framed
    with v₃ m₃ ⟨hz₃_res, hz₃_mem, -⟩
  wram_exec * [hz₃_res, hy_det]
  wram_call (Signed.exec_divide (r := 23) hfDiff hfDet _ ..) framed
    [GenericRAM.Signed.Arithmetic.eval]
    with v₄ m₄ ⟨hz₄_res, hz₄_mem, -⟩
  wram_simp at hz₁_mem hz₂_mem hz₃_mem hz₄_mem
  wram_exec * [hz₄_res, hy_i, hy_j, hy_base.stride, hy_base.wsBase, hy_base.one]
  wram_simp [Data.write_mem, GenericRAM.Signed.Arithmetic.eval, hz₄_mem, hz₃_mem, hz₂_mem, hz₁_mem]

private theorem exec_bareissCellLoop (ctx : ProjCtx w L inst x)
    {st : BareissState} {col p i : ℕ}
    (hinv : BareissInv (augGramTable inst) col st)
    (hcol : col < inst.rows) (hp : p < inst.rows) (hi : i < inst.rows)
    {y₀ : Data 32} (hbase₀ : BaseRegs inst x y₀)
    (hmod₀ : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    (hRowP : RowMem inst x y₀.mem st.table p) (hRowI : RowMem inst x y₀.mem st.table i)
    (hPivRow : y₀.regs pivRow = p) (hPivVal : y₀.regs pivVal = encode (st.table.entry p col))
    (hRowIC : y₀.regs rowIC = encode (st.table.entry i col))
    (hPrevDet : y₀.regs prevDet = encode st.pivotDet)
    (hI : y₀.regs idxI = i) (hJ : y₀.regs idxJ = 0) :
    ∃ y, ExecWithin w (.loop (.lt idxJ stride) BareissCode.bareissCellBody)
        y₀ y (87 * (inst.rows + 1) + 2) ∧
      Modifies (workspaceFootprint inst x) x.mem y.mem ∧
      (∀ j < inst.rows + 1,
        y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
          encode ((st.table.entry p col * st.table.entry i j -
            st.table.entry i col * st.table.entry p j) / st.pivotDet)) ∧
      (∀ a, ¬(x.regs ProjReg.wsBase + i * (inst.rows + 1) ≤ a ∧
          a < x.regs ProjReg.wsBase + i * (inst.rows + 1) + (inst.rows + 1)) →
        y.mem a = y₀.mem a) := by
  let newVal (j : ℕ) : ℤ :=
    (st.table.entry p col * st.table.entry i j -
      st.table.entry i col * st.table.entry p j) / st.pivotDet
  let P (q : ℕ) (y : Data 32) : Prop :=
    Modifies (workspaceFootprint inst x) x.mem y.mem ∧
    (∀ j < q, y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) = encode (newVal j)) ∧
    (∀ a, ¬(x.regs ProjReg.wsBase + i * (inst.rows + 1) ≤ a ∧
        a < x.regs ProjReg.wsBase + i * (inst.rows + 1) + q) →
      y.mem a = y₀.mem a)
  refine WP.exists_execWithin ?_
  refine WP.loop_count (N := inst.rows + 1) (T := 85) P (by decide) hbase₀.stride (by simp [hJ])
    ⟨hmod₀, fun _ h => absurd h (by simp [hJ]), fun _ _ => rfl⟩ ?_ ?_
  · intro j hj v m hj_eq ⟨hy_mod, hy_done, hy_frame⟩
    wram_simp at hj_eq hy_mod hy_done hy_frame
    have hReadIJ := (hy_frame _ (by omega)).trans (hRowI j hj)
    have hReadPJ := (hy_frame _ (by stride_omega)).trans (hRowP j hj)
    wram_call (exec_bareissCellBody ctx hinv hcol hp hi hj (by struct_frame hbase₀)
        (by wram_simp [hPivRow]) (by wram_simp [hPivVal]) (by wram_simp [hRowIC])
        (by wram_simp [hPrevDet]) (by wram_simp [hI]) (by wram_simp [hj_eq])
        (by wram_simp [hReadIJ]) (by wram_simp [hReadPJ]))
      with z ⟨hz_j, hz_mem⟩
    refine ⟨le_rfl, hz_j, ?_, ?_, fun a ha => by update_simp [hz_mem] using hy_frame a (by omega)⟩
    · rw [hz_mem]
      wram_simp
      exact modifies_tbl_write hy_mod hi hj _
    · intro q hq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | rfl
      · update_simp [hz_mem] using hy_done q hlt
      · update_simp [hz_mem]
  · intro v m _ ⟨hy_mod, hy_done, hy_frame⟩
    exact ⟨by rw [hJ]; omega, hy_mod, hy_done, hy_frame⟩

private theorem exec_bareissRowBody (ctx : ProjCtx w L inst x)
    {st : BareissState} {col p i : ℕ}
    (hinv : BareissInv (augGramTable inst) col st)
    (hcol : col < inst.rows) (hp : p < inst.rows) (hi : i < inst.rows)
    (hfind : findPivotRow st col = some p)
    {y₃ z : Data 32} (hz_base : BaseRegs inst x z)
    (hz_pv : z.regs pivVal = encode (st.table.entry p col))
    (hz_det : z.regs prevDet = encode st.pivotDet)
    (hz_k : z.regs idxK = col) (hz_i : z.regs idxI = i)
    (hsplit : RowSplitInv inst x st (bareissStep st col) p y₃ i z) :
    ∃ z', ExecWithin w BareissCode.bareissRowBody z z' (87 * (inst.rows + 1) + 10) ∧
      RowSplitInv inst x st (bareissStep st col) p y₃ (i + 1) z' ∧ z'.regs idxI = i + 1 := by
  have hFitWs := ctx.fitWs
  have hst'_entry {r j} (hr : r < inst.rows) (hj : j < inst.rows + 1) :=
    bareissStep_entry_eq hinv hfind hr hj
  refine WP.exists_execWithin ?_
  unfold BareissCode.bareissRowBody
  by_cases hip : i = p
  · wram_exec * [hz_i, hsplit.pr, hip, hz_base.one]
    refine ⟨⟨by wram_simp [hsplit.pr], hsplit.mod, ?_,
      fun u hu1 hu2 => hsplit.todo u (by omega) hu2, hsplit.high⟩, by wram_simp [hip]⟩
    intro u hu j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
    · exact hsplit.done u hlt j hj
    · rw [hst'_entry hi hj, ite_eq_left hip, hip]
      exact hsplit.todo p (hip ▸ le_rfl) hp j hj
  · have hoff_icol := tbl_offset_lt hi (Nat.lt_succ_of_lt hcol)
    have hReadIC := hsplit.todo i le_rfl hi col (Nat.lt_succ_of_lt hcol)
    wram_exec * [hz_i, hsplit.pr, hip, hz_base.stride, hz_k, hz_base.wsBase, hReadIC]
    have hz1_rowP : RowMem inst x z.mem st.table p := fun j hj => by
      rcases lt_or_gt_of_ne hip with hgt | hlt
      · exact hsplit.todo p hgt.le hp j hj
      · rw [hsplit.done p hlt j hj, hst'_entry hp hj, ite_eq_left rfl]
    wram_call (exec_bareissCellLoop ctx hinv hcol hp hi (by struct_frame hz_base) hsplit.mod
        hz1_rowP (hsplit.todo i le_rfl hi) (by wram_simp [hsplit.pr]) (by wram_simp [hz_pv])
        (by wram_simp) (by wram_simp [hz_det]) (by wram_simp [hz_i]) rfl) framed
      with v₁ m₁ ⟨hz₂_mod, hz₂_row, hz₂_frame⟩
    wram_exec * [hz_i, hz_base.one]
    refine ⟨⟨by wram_simp [hsplit.pr], ?_, ?_, ?_, ?_⟩, by wram_simp [hz_i]⟩ <;>
      simp only [Data.set_mem, Data.havoc_mem]
    · exact hz₂_mod
    · intro u hu j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · exact (hz₂_frame _ (by stride_omega)).trans (hsplit.done u hlt j hj)
      · rw [hz₂_row j hj, hst'_entry hi hj, ite_eq_right hip]
    · exact fun u hu1 hu2 j hj =>
        (hz₂_frame _ (by stride_omega)).trans (hsplit.todo u (by omega) hu2 j hj)
    · exact fun a ha => (hz₂_frame a (by stride_omega)).trans (hsplit.high a ha)

private theorem exec_bareissRowLoop (ctx : ProjCtx w L inst x)
    {st : BareissState} {col p : ℕ}
    (hinv : BareissInv (augGramTable inst) col st)
    (hcol : col < inst.rows) (hp : p < inst.rows) (hfind : findPivotRow st col = some p)
    {y₃ : Data 32} (hy₃_base : BaseRegs inst x y₃)
    (hy₃_mod : Modifies (workspaceFootprint inst x) x.mem y₃.mem)
    (hy₃_pr : y₃.regs pivRow = p) (hy₃_pv : y₃.regs pivVal = encode (st.table.entry p col))
    (hy₃_det : y₃.regs prevDet = encode st.pivotDet) (hy₃_k : y₃.regs idxK = col)
    (hy₃_i : y₃.regs idxI = 0) (hy₃_tbl : TableMem inst x y₃.mem st.table) :
    ∃ y₄, ExecWithin w (.loop (.lt idxI ProjReg.rows) BareissCode.bareissRowBody)
        y₃ y₄ (inst.rows * (87 * (inst.rows + 1) + 12) + 2) ∧
      Modifies (workspaceFootprint inst x) x.mem y₄.mem ∧
      TableMem inst x y₄.mem (bareissStep st col).table ∧
      (∀ a, a ≥ x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) → y₄.mem a = y₃.mem a) := by
  refine WP.exists_execWithin ?_
  refine WP.loop_count (N := inst.rows) (T := 87 * (inst.rows + 1) + 10)
    (RowSplitInv inst x st (bareissStep st col) p y₃) (by decide) hy₃_base.rows (by simp [hy₃_i])
    ⟨hy₃_pr, hy₃_mod, fun _ h => absurd h (by simp [hy₃_i]),
      fun u _ hu => hy₃_tbl u hu, fun _ _ => rfl⟩ ?_ ?_
  · intro i hi v m hi_eq hsplit
    wram_simp at hi_eq
    wram_call (exec_bareissRowBody (y₃ := y₃) ctx hinv hcol hp hi hfind (by struct_frame hy₃_base)
        (by wram_simp [hy₃_pv]) (by wram_simp [hy₃_det]) (by wram_simp [hy₃_k])
        (by wram_simp [hi_eq]) hsplit)
      with z' ⟨hsplit', hi''⟩
    exact ⟨le_rfl, hi'', hsplit'⟩
  · intro v m _ hsplit
    exact ⟨by rw [hy₃_i, Nat.sub_zero], hsplit.mod, hsplit.done, hsplit.high⟩

private theorem exec_bareissColBody (ctx : ProjCtx w L inst x)
    {st : BareissState} {col : ℕ}
    (hinv : BareissInv (augGramTable inst) col st)
    (hcol : col < inst.rows) {y : Data 32} (hy_base : BaseRegs inst x y)
    (hy_k : y.regs idxK = col) (hstate : BareissStateInv inst x col st y) :
    ∃ y', ExecWithin w BareissCode.bareissColBody y y'
        (87 * inst.rows * (inst.rows + 1) + 27 * inst.rows + 18) ∧
      BareissStateInv inst x (col + 1) (bareissStep st col) y' ∧ y'.regs idxK = col + 1 := by
  have hFitWs := ctx.fitWs
  refine WP.exists_execWithin ?_
  unfold BareissCode.bareissColBody
  wram_exec * [hy_base.rows]
  wram_call (exec_findPivotLoop ctx hcol hinv.dims.left (by struct_frame hy_base)
      (fun r hr => hstate.tbl r hr col (Nat.lt_succ_of_lt hcol)) hstate.used
      (by wram_simp [hy_k]) rfl rfl) framed
    with v₁ m₁ ⟨rfl, hy₂_piv⟩
  cases hfind : findPivotRow st col with
  | none =>
    simp only [hfind, Option.getD_none] at hy₂_piv
    have hst : bareissStep st col = st := by simp [bareissStep, hfind]
    wram_exec * [hy₂_piv, hy_base.rows, hy_base.pivColBase, hy_k, hy_base.one]
    refine ⟨⟨by wram_simp [hst, hstate.prevDet],
      by
        wram_simp [Data.write_mem]
        exact modifies_pivCol_write hstate.mod hcol _,
      fun i hi j hj => by
        have := tbl_offset_lt hi hj
        update_simp using hst.symm ▸ hstate.tbl i hi j hj,
      fun r hr => by update_simp using hst.symm ▸ hstate.used r hr,
      pivColMem_step hinv hstate.piv fun c _ => by
        wram_simp [Data.write_mem, hfind, Option.getD_none]⟩,
      by wram_simp [hy_k]⟩
  | some p =>
    simp only [hfind, Option.getD_some] at hy₂_piv
    have hp : p < inst.rows :=
      lt_of_lt_of_eq (List.mem_range.mp (List.mem_of_find?_eq_some hfind)) hinv.dims.left
    have hoff_p := tbl_offset_lt hp (Nat.lt_succ_of_lt hcol)
    have hReadP := hstate.tbl p hp col (Nat.lt_succ_of_lt hcol)
    wram_exec * [hy₂_piv, hy_base.rows, hy_base.pivColBase, hy_base.rowUsedBase, hy_base.wsBase,
      hy_base.stride, hy_base.one, hy_k, hp, hReadP]
    wram_call (exec_bareissRowLoop ctx hinv hcol hp hfind (by struct_frame hy_base)
        (by
          wram_simp [Data.write_mem]
          exact modifies_rowUsed_write (modifies_pivCol_write hstate.mod hcol _) hp _)
        (by wram_simp [hy₂_piv]) (by wram_simp [hReadP])
        (by wram_simp [hstate.prevDet]) (by wram_simp [hy_k]) rfl
        fun u hu j hj => by
          have := tbl_offset_lt hu hj
          wram_simp [Data.write_mem]
          update_simp using hstate.tbl u hu j hj) framed
      with v₂ m₂ ⟨hy₄_mod, hy₄_done, hy₄_high⟩
    wram_simp [Data.write_mem] at hy₄_high
    wram_exec * [hy_k, hy_base.one, hReadP]
    refine ⟨?_, ?_, by wram_simp [hy_k]⟩
    · ring_nf
      omega
    · refine ⟨by wram_simp [bareissStep, hfind, hReadP], ?_, ?_, ?_, ?_⟩ <;>
        simp only [Data.set_mem, Data.havoc_mem]
      · exact hy₄_mod
      · exact hy₄_done
      · intro r hr
        rw [hy₄_high _ (by omega)]
        rcases eq_or_ne r p with rfl | hrp
        · simp [bareissStep, hfind]
        · update_simp
          simp [bareissStep, hfind, hstate.used r hr, hrp]
      · exact pivColMem_step hinv hstate.piv fun c hc => by
          rw [hy₄_high _ (by omega), hfind, Option.getD_some, Function.update_of_ne (by omega)]

/-- Phase 2: Complete fraction-free Bareiss–Jordan elimination across columns `0 .. rows - 1`. -/
theorem exec_bareissElimCode (ctx : ProjCtx w L inst x)
    {y₀ : Data 32} (hbase₀ : BaseRegs inst x y₀) (hdet₀ : y₀.regs prevDet = encode 1)
    (hmod₀ : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    (htbl₀ : TableMem inst x y₀.mem (augGramTable inst))
    (hused₀ : InitUsedMem inst x y₀.mem) :
    let stFinal := gramBareissFinal inst
    ∃ y, ExecWithin w BareissCode.bareissElimCode y₀ y
        (87 * inst.rows ^ 3 + 114 * inst.rows ^ 2 + 20 * inst.rows + 3) ∧
      BaseRegs inst x y ∧ y.regs prevDet = encode stFinal.pivotDet ∧
      Modifies (workspaceFootprint inst x) x.mem y.mem ∧
      TableMem inst x y.mem stFinal.table ∧
      PivColMem inst x y.mem stFinal inst.rows := by
  intro stFinal
  let stAt (col : ℕ) : BareissState :=
    (List.range col).foldl bareissStep (bareissInit (augGramTable inst))
  let colBudget := 87 * inst.rows * (inst.rows + 1) + 27 * inst.rows + 18
  refine WP.exists_execWithin ?_
  unfold BareissCode.bareissElimCode
  wram_exec *
  refine WP.loop_count (N := inst.rows) (T := colBudget)
    (fun col y => BareissStateInv inst x col (stAt col) y) (by decide)
    (by wram_simp [hbase₀.rows]) (by wram_simp [Nat.zero_le])
    ⟨by wram_simp [hdet₀, stAt, bareissInit, List.range_zero, List.foldl_nil],
      hmod₀, by simpa [stAt, bareissInit] using htbl₀,
      fun r hr => by simpa [stAt, bareissInit] using hused₀ r hr,
      fun _ h => absurd h (by wram_simp)⟩ ?_ ?_
  · intro col hcol v m hcol_eq hst
    wram_simp at hcol_eq
    have hinv := bareissElimCols_inv (augGramTable_wellFormed inst)
      (colLimit := col) (hcol.le.trans (Nat.le_succ _))
    have hst_succ : stAt (col + 1) = bareissStep (stAt col) col := by
      simp [stAt, List.range_succ]
    wram_call (exec_bareissColBody ctx hinv hcol (by struct_frame hbase₀)
        (by wram_simp [hcol_eq]) hst)
      with y' ⟨hst', hk'⟩
    exact ⟨le_rfl, hk', hst_succ ▸ hst'⟩
  · intro v m _ hst
    refine ⟨?_, by struct_frame hbase₀, hst.prevDet, hst.mod, hst.tbl, hst.piv⟩
    dsimp only [colBudget]
    wram_simp
    ring_nf
    omega

end Cslib.Algorithms.WordRAM.LinearProgramming.Internal
