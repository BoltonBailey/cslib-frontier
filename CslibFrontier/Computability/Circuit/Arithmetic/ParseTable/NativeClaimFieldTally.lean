/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorFieldTally
public import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.ArraySum
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# A fixed program for the field tally of a claim matrix

One row contains the counts of a scalar across all jobs. The inner loop sums
that row without writing to memory. The outer loop raises each scalar to the
corresponding exponent and accumulates the product through the field tables.
A final lookup applies the chosen coordinate. The code is independent of the
field, the dimensions and the addresses, which come from a nine-word header.

The namespace is the field component of the planned NativeFixedTallyCartier
program. Unlike the literal-address scan in CompressorFieldTally, this program
takes all table addresses at run time. Both scans use the same table semantics.

## Main definitions

* `TallyCfg` and `TallyCfg.words` describe the nine-word header.
* `code` scans all rows within the instruction budget `ticks`.

## Main results

* `exec_field` computes the coordinate in at most `ticks` instructions and
  returns the constants needed by the multiplicity gate.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeFixedTallyCartier.FixedClaimFieldTally

open Cslib.WordRAM Cslib.FieldTheory.Finite

/-- 9-word static header read by `FixedClaimFieldTally.code`. -/
structure TallyCfg where
  /-- Base of the row-major `K × J` claim array `cA`. -/
  cABase : ℕ
  /-- Number of jobs `J` (columns). -/
  J : ℕ
  /-- Number of scalars `K` (rows). -/
  K : ℕ
  /-- Base of the pre-stored length-`K` scalar code array. -/
  scalarsPtr : ℕ
  /-- Base of the `q × q` power table. -/
  powPtr : ℕ
  /-- Base of the `q × q` multiplication table. -/
  mulPtr : ℕ
  /-- Base of the length-`q` output table `φ`. -/
  phiPtr : ℕ
  /-- Code `(enc 1).val` of the field multiplicative unit. -/
  oneCode : ℕ
  /-- Field cardinality `q = Fintype.card K`. -/
  q : ℕ

/-- The 9 header words stored contiguously at `cfgPtr`. -/
@[expose] def TallyCfg.words (cfg : TallyCfg) : List ℕ :=
  [cfg.cABase, cfg.J, cfg.K, cfg.scalarsPtr, cfg.powPtr, cfg.mulPtr, cfg.phiPtr, cfg.oneCode,
    cfg.q]

/-- Input register holding `cfgPtr` on entry; becomes the running `cA` cursor inside the loop. -/
abbrev cfgReg : Fin 16 := 0
private abbrev cAPtr : Fin 16 := 0
private abbrev jCount : Fin 16 := 1
private abbrev remK : Fin 16 := 2
private abbrev scalPtr : Fin 16 := 3
private abbrev powReg : Fin 16 := 4
private abbrev mulReg : Fin 16 := 5
private abbrev phiReg : Fin 16 := 6
/-- Result register: holds the running field code, and at exit `(φ (∏ ...)).val`. -/
abbrev result : Fin 16 := 7
private abbrev qReg : Fin 16 := 8
private abbrev qSub1 : Fin 16 := 9
/-- Register holding constant `0` at exit (returned on rejected branch). -/
abbrev zeroReg : Fin 16 := 10
/-- Register holding constant `1` at exit (bound of the fair coin draw). -/
abbrev unitReg : Fin 16 := 11
private abbrev expReg : Fin 16 := 12
private abbrev rowEnd : Fin 16 := 13
private abbrev tmp : Fin 16 := 14
private abbrev valReg : Fin 16 := 15

private def initA : Code .exact 16 := ram_exact[
  zeroReg ← #0; unitReg ← #1;
  tmp ← cfgReg + unitReg; jCount ← *tmp;
  tmp ← tmp + unitReg; remK ← *tmp;
  tmp ← tmp + unitReg; scalPtr ← *tmp;
  tmp ← tmp + unitReg; powReg ← *tmp
]

private def initB : Code .exact 16 := ram_exact[
  tmp ← tmp + unitReg; mulReg ← *tmp;
  tmp ← tmp + unitReg; phiReg ← *tmp;
  tmp ← tmp + unitReg; result ← *tmp;
  tmp ← tmp + unitReg; qReg ← *tmp;
  qSub1 ← qReg - unitReg;
  cAPtr ← *cfgReg
]

private abbrev sumBank : Fin 5 → Fin 16 := ![cAPtr, rowEnd, unitReg, tmp, expReg]

private def sumLoop : Code .exact 16 :=
  .seq ram_exact[expReg ← zeroReg; rowEnd ← cAPtr + jCount] (ArraySum.code.rename sumBank)

private def reduceCode : Code .exact 16 :=
  .branch (.eq expReg zeroReg) (.op (.copy tmp tmp))
    ram_exact[expReg ← expReg - unitReg; expReg ← expReg % qSub1; expReg ← expReg + unitReg]

private def stepPow : Code .exact 16 := ram_exact[
  cAPtr ← rowEnd; valReg ← *scalPtr; scalPtr ← scalPtr + unitReg;
  tmp ← valReg * qReg; tmp ← tmp + expReg; tmp ← tmp + powReg; valReg ← *tmp
]

private def stepMul : Code .exact 16 := ram_exact[
  tmp ← result * qReg; tmp ← tmp + valReg; tmp ← tmp + mulReg; result ← *tmp;
  remK ← remK - unitReg
]

private def stepField : Code .exact 16 := .seq stepPow stepMul

private def outerBody : Code .exact 16 :=
  .seq sumLoop (.seq reduceCode stepField)

private def finishCode : Code .exact 16 := ram_exact[
  tmp ← phiReg + result; result ← *tmp
]

/-- A single field-claim tally program for all dimensions and tables. -/
def code : Code .exact 16 :=
  .seq (.seq initA initB) (.seq (.loop (.lt zeroReg remK) outerBody) finishCode)

/-- Worst-case instruction bound of `FixedClaimFieldTally.code` for `K` scalars and `J` jobs. -/
@[expose] def ticks (K J : ℕ) : ℕ := K * (5 * J + 23) + 24

private theorem exec_row {w : ℕ} (n ca : ℕ) (x : Data 16)
    (hCA : x.regs cAPtr = ca) (hEnd : x.regs rowEnd = ca + n) (hExp : x.regs expReg = 0)
    (hU : x.regs unitReg = 1) (room : Fits w (ca + n))
    (total : Fits w (∑ j : Fin n, x.mem (ca + j.val))) :
    ∃ y, ExecWithin w (ArraySum.code.rename sumBank) x y (5 * n + 2) ∧
      y.mem = x.mem ∧ y.regs expReg = ∑ j : Fin n, x.mem (ca + j.val) := by
  have hinj : Function.Injective sumBank := by
    unfold Function.Injective
    decide
  obtain ⟨y, hy, post, -⟩ := ExecWithin.rename_post hinj
    (ArraySum.exec (x.comap sumBank) hCA hEnd hU hExp room total)
  exact ⟨y, hy, post⟩

private theorem exec_reduce {w q t : ℕ} (x : Data 16) (hq : 2 ≤ q) (he : x.regs expReg = t)
    (hz : x.regs zeroReg = 0) (hu : x.regs unitReg = 1) (hq1 : x.regs qSub1 = q - 1)
    (hFit : Fits w t) :
    ∃ y, ExecWithin w reduceCode x y 5 ∧ y.mem = x.mem ∧ y.regs expReg = redExp q t := by
  have hq1Pos : q - 1 ≠ 0 := by omega
  wram_exec [reduceCode, he, hz, hu, hq1, hq1Pos, hFit.of_le (Nat.sub_le _ _),
    hFit.of_le ((Nat.mod_le _ _).trans (Nat.sub_le _ _)), hFit.of_le (redExp_le_self q t)]
  all_goals wram_simp [redExp, *]

/-- Read the header at `cfgPtr` and compute
`(φ (∏ i, s i ^ ∑ j, x.mem (cfg.cABase + i * J + j))).val` in `result`,
leaving `unitReg = 1`, `zeroReg = 0`, and `y.mem = x.mem`. -/
theorem exec_field {p : ℕ} {K : Type*} [Field K] [Fintype K] (enc : K ≃ Fin (Fintype.card K))
    (φ : K → ZMod p) {w : ℕ} (cfg : TallyCfg) (cfgPtr : ℕ) (x : Data 16)
    (s : Fin cfg.K → K)
    (hCfgReg : x.regs cfgReg = cfgPtr)
    (hStored : Block.HoldsList cfgPtr cfg.words x.mem)
    (hqEq : cfg.q = Fintype.card K)
    (honeEq : cfg.oneCode = (enc 1).val)
    (hScRead : ∀ i : Fin cfg.K, x.mem (cfg.scalarsPtr + i.val) = (enc (s i)).val)
    (tables : CompressorFieldTally.Tables enc φ x.mem cfg.powPtr cfg.mulPtr cfg.phiPtr)
    (hCfgFit : Fits w (cfgPtr + 8))
    (hPowFit : Fintype.card K * Fintype.card K + cfg.powPtr ≤ 2 ^ w)
    (hMulFit : Fintype.card K * Fintype.card K + cfg.mulPtr ≤ 2 ^ w)
    (hPhiFit : Fintype.card K + cfg.phiPtr ≤ 2 ^ w)
    (hCAFit : Fits w (cfg.cABase + cfg.K * cfg.J))
    (hScFit : Fits w (cfg.scalarsPtr + cfg.K))
    (hSumFit : ∀ i : Fin cfg.K,
      Fits w (∑ j : Fin cfg.J, x.mem (cfg.cABase + i.val * cfg.J + j.val))) :
    ∃ y, ExecWithin w code x y (ticks cfg.K cfg.J) ∧
      y.mem = x.mem ∧
      y.regs result =
        (φ (∏ i : Fin cfg.K,
          s i ^ ∑ j : Fin cfg.J, x.mem (cfg.cABase + i.val * cfg.J + j.val))).val ∧
      y.regs unitReg = 1 ∧ y.regs zeroReg = 0 := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have h1Fit : Fits w 1 := by fits
  have hq1' : Fits w (cfg.q - 1) := by fits
  simp only [TallyCfg.words, Block.holdsList_cons_iff, Block.holdsList_nil,
    and_true, Nat.add_assoc, Nat.reduceAdd] at hStored
  rcases hStored with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩
  have tblFit {base u u' : ℕ} (room : Fintype.card K * Fintype.card K + base ≤ 2 ^ w)
      (hu : u < Fintype.card K) (hv : u' < Fintype.card K) :
      Fits w (u * Fintype.card K + u' + base) :=
    lt_of_lt_of_le (Nat.add_lt_add_right (List.mul_add_lt_sq hu hv) _) room
  let rowExp r := ∑ j : Fin cfg.J, x.mem (cfg.cABase + r * cfg.J + j.val)
  let term r : K := if hr : r < cfg.K then s ⟨r, hr⟩ ^ rowExp r else 1
  wram_exec (disch := first | fits | omega) [code, initA, initB, hCfgReg,
    h1Fit.of_le (Nat.zero_le _), h1Fit, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hCfgFit, hq1']
  let I (z : Data 16) : Prop :=
    let k := cfg.K - z.regs remK
    z.regs remK ≤ cfg.K ∧ z.mem = x.mem ∧ z.regs cAPtr = cfg.cABase + k * cfg.J ∧
      z.regs scalPtr = cfg.scalarsPtr + k ∧
      z.regs result = (enc (∏ r ∈ Finset.range k, term r)).val
  wram_loop_invariant I measure (fun z => z.regs remK) cost (5 * cfg.J + 21)
    [Nat.sub_self, Finset.range_zero, Finset.prod_empty, honeEq]
  · rintro v m ⟨hle, hm, hca, hsc, hres⟩ hlt
    let k := cfg.K - v remK
    have hk : k < cfg.K := by omega
    let i : Fin cfg.K := ⟨k, hk⟩
    have hCAStep : Fits w (cfg.cABase + k * cfg.J + cfg.J) := hCAFit.of_le (by
      simpa [Nat.succ_mul, Nat.add_assoc] using
        Nat.add_le_add_left (Nat.mul_le_mul_right cfg.J hk) cfg.cABase)
    wram_exec [outerBody, sumLoop, hca, hCAStep, k]
    wram_call (exec_row cfg.J (cfg.cABase + k * cfg.J) ..) framed
      [hca, hm, hCAStep, hSumFit i, k, i] with v1 m1 ⟨hm1, hexp1⟩
    have hexp1' : v1 expReg = rowExp k := hexp1
    wram_call (exec_reduce (q := Fintype.card K) (t := rowExp k) (hFit := hSumFit i) ..) framed
      [hq, hexp1', hqEq] with v2 m2 ⟨hm2, hexp2⟩
    have hRedLt : redExp (Fintype.card K) (rowExp k) < Fintype.card K :=
      Nat.lt_of_le_of_lt (redExp_le (by omega)) (by omega)
    have hsc' : x.mem (cfg.scalarsPtr + (cfg.K - v remK)) = (enc (s i)).val := hScRead i
    have fPow := tblFit hPowFit (enc (s i)).isLt hRedLt
    have fMul := tblFit hMulFit (enc (∏ r ∈ Finset.range k, term r)).isLt
      (enc (s i ^ redExp (Fintype.card K) (rowExp k))).isLt
    wram_exec [stepField, stepPow, stepMul, hsc, hres, hexp2, hm2, hm1, hm, hqEq, hsc',
      tables.powT (s i) _ hRedLt, tables.mulT, fPow, fPow.of_le (Nat.le_add_right ..),
      (fPow.of_le (Nat.le_add_right ..)).of_le (Nat.le_add_right ..), fMul,
      fMul.of_le (Nat.le_add_right ..),
      (fMul.of_le (Nat.le_add_right ..)).of_le (Nat.le_add_right ..)]
    wram_simp [hm2, hm1, hm, hca, show cfg.K - (v remK - 1) = k + 1 by omega, Nat.succ_mul,
      Nat.add_assoc, Finset.prod_range_succ, term, dite_eq_left hk, pow_redExp_eq, k, i]
    omega
  · rintro v m ⟨hle, hm, _, _, hres⟩ hstop
    have hz : v remK = 0 := by omega
    have hAccEq : v result = (enc (∏ i : Fin cfg.K, s i ^ rowExp i.val)).val := by
      rw [hz, Nat.sub_zero, ← Fin.prod_univ_eq_prod_range (fun r => term r)] at hres
      simpa only [term, Fin.isLt, dite_true] using hres
    have hPhiAddr : Fits w (cfg.phiPtr + v result) :=
      by fits [hAccEq]
    wram_exec [finishCode, hm, hAccEq, hPhiAddr]
    wram_simp [ticks, tables.phiT, hm, rowExp, Nat.add_assoc, Nat.reduceAdd]
    omega

end Cslib.Circuits.Arithmetic.ParseTable.NativeFixedTallyCartier.FixedClaimFieldTally
