/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ExactTriangle.CountPrime
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CountPrime.Monotone
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.StrideOmega

/-!
# Native Morton spread table and cyclic coefficient matrix construction

This module proves charged execution for the Morton spread table (`spreadTable`), table-backed
Morton indexing (`morton`), guarded row-major residue reads (`readResidue`, `matrixResidue`),
canonical signed monomial coefficient writes (`writeCoefficients`), single-cell and full-matrix
padded writers (`matrixStep`, `matrix`), readback against the `pCoefficients`/`qCoefficients`
specification, and the combined `coefficientMatrices` stage constructing the spread table and
both padded cyclic-monomial matrices `P` and `Q` (with `BC` transposed).

## Main definitions

* `SpreadLocal`, `MatrixLocal`: register footprints of the spread-table and matrix-cell writers.

## Main results

* `exec_spreadTable`: constructs all `2^k` Morton spread words in `11*(2^k-1)+5` steps.
* `exec_morton`, `exec_readResidue`, `exec_matrixResidue`, `exec_writeCoefficients`: charged
  execution of Morton indexing, guarded residue reads, and monomial coefficient writes.
* `exec_matrixStep`, `exec_matrix`, `exec_matrix_coefficients`: charged padded matrix cell and
  full-matrix writers agreeing with `pCoefficients`/`qCoefficients`.
* `exec_coefficientMatrices`: builds the spread table and both `P`/`Q` coefficient matrices from
  the three-matrix residue prefix while preserving metadata and outside memory.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.CountPrime

open Cslib.WordRAM Cslib.WordRAM.Signed Cslib.ForMathlib.Nat

/-- Only the scan and arithmetic/address temporaries change while constructing the table. -/
@[expose] def SpreadLocal (i : Fin 128) : Prop :=
  i = Reg.index ∨ i = Reg.address ∨ i = Reg.temporary ∨ i = Reg.position

instance (i : Fin 128) : Decidable (SpreadLocal i) :=
  inferInstanceAs (Decidable
    (i = Reg.index ∨ i = Reg.address ∨ i = Reg.temporary ∨ i = Reg.position))

/-- Construct all `2^k` actual spread words in at most `11*(2^k-1)+5` instructions,
preserving the caller memory outside exactly that table. -/
theorem exec_spreadTable {w k : ℕ} (x : Data 128)
    (hside : x.regs Reg.paddedSide = 2 ^ k)
    (h0 : x.regs Reg.zero = 0) (h1 : x.regs Reg.one = 1)
    (h2 : x.regs Reg.two = 2) (h4 : x.regs Reg.four = 4)
    (hw : Fits w (x.regs Reg.spread + 4 ^ k + 2 ^ k + 8)) :
    ∃ y, ExecWithin w spreadTable x y (11 * (2 ^ k - 1) + 5) ∧
      (∀ j < 2 ^ k, y.mem (x.regs Reg.spread + j) = Morton.spread j) ∧
      (∀ a, a < x.regs Reg.spread ∨ x.regs Reg.spread + 2 ^ k ≤ a → y.mem a = x.mem a) ∧
      ∀ i, ¬SpreadLocal i → y.regs i = x.regs i := by
  have hpow : 0 < 4 ^ k := by positivity
  have hsidePos : 0 < 2 ^ k := by positivity
  wram_exec * [spreadTable, spreadSetup, h0]
  wram_loop_count
    (fun idx y => 1 ≤ idx ∧
      (∀ j < idx, y.mem (x.regs Reg.spread + j) = Morton.spread j) ∧
      ∀ a, ¬(x.regs Reg.spread ≤ a ∧ a < x.regs Reg.spread + idx) → y.mem a = x.mem a)
    limit (2 ^ k) cost 9 [hside]
  · refine ⟨fun j hj => ?_, fun a ha => by wram_simp [show a ≠ x.regs Reg.spread by omega]⟩
    obtain rfl : j = 0 := by omega
    wram_simp [Morton.spread_zero]
  · intro idx hlt v m hidx ⟨hge, hv, hf⟩
    have hread : m (x.regs Reg.spread + idx / 2) = Morton.spread (idx / 2) := hv _ (by omega)
    have hvalue := Morton.spread_lt hlt
    have hrec : Morton.spread (idx / 2) * 4 + idx % 2 = Morton.spread idx := by
      rw [Morton.spread_eq idx]
      omega
    wram_exec * [spreadStep, h1, h2, h4, hidx, hread, hrec]
    refine ⟨by wram_simp, fun j hj => ?_, fun a ha => ?_⟩
    · by_cases he : j = idx
      · subst j
        wram_simp
      · wram_simp [show x.regs Reg.spread + j ≠ x.regs Reg.spread + idx by omega, hv j (by omega)]
    · wram_simp [show a ≠ x.regs Reg.spread + idx by omega, hf a (by omega)]
  · intro v m _ ⟨_, hv, hf⟩
    refine ⟨by omega, hv, fun a ha => hf a (by omega), fun i hi => ?_⟩
    have hp : spreadStep.Preserves i := by
      revert i hi
      decide +kernel
    have hne : i ≠ Reg.address ∧ i ≠ Reg.index := by
      revert i hi
      decide +kernel
    wram_simp [Data.havoc_regs_of_preserves hp, hne.1, hne.2]

/-- Six actual instructions read the table and compute the Morton index. The input row and
column and the original table pointer are preserved. -/
theorem exec_morton {w k : ℕ} (x : Data 128) (h2 : x.regs Reg.two = 2)
    (hr : x.regs Reg.row < 2 ^ k) (hc : x.regs Reg.column < 2 ^ k)
    (htable : ∀ j < 2 ^ k, x.mem (x.regs Reg.spread + j) = Morton.spread j)
    (hw : Fits w (x.regs Reg.spread + 4 ^ k + 2 ^ k)) :
    ∃ y, ExecWithin w morton x y 6 ∧ y.mem = x.mem ∧
      y.regs Reg.position = Morton.index (x.regs Reg.row) (x.regs Reg.column) ∧
      ∀ i, i ≠ Reg.address → i ≠ Reg.rowSpread → i ≠ Reg.columnSpread →
        i ≠ Reg.position → y.regs i = x.regs i := by
  have hreadr := htable _ hr
  have hreadc := htable _ hc
  have hi := Morton.index_lt hr hc
  unfold Morton.index at hi
  wram_exec [morton, h2, hreadr, hreadc]
  exact ⟨rfl, by wram_simp [Morton.index, Nat.mul_comm],
    fun i ha hr hc hp => by wram_simp [ha, hr, hc, hp]⟩

/-- Four actual instructions perform an admitted original-matrix residue read. The
transpose is fixed code selection, while both coordinates and the pointer are runtime data. -/
theorem exec_readResidue {w : ℕ} (transpose : Bool) (x : Data 128)
    (hr : x.regs Reg.row < x.regs Reg.side) (hc : x.regs Reg.column < x.regs Reg.side)
    (hw : Fits w (x.regs Reg.residueSource + x.regs Reg.side * x.regs Reg.side)) :
    ∃ y, ExecWithin w (readResidue transpose) x y 4 ∧ y.mem = x.mem ∧
      y.regs Reg.residue = x.mem (x.regs Reg.residueSource +
        if transpose then x.regs Reg.column * x.regs Reg.side + x.regs Reg.row
        else x.regs Reg.row * x.regs Reg.side + x.regs Reg.column) ∧
      ∀ i, i ≠ Reg.address → i ≠ Reg.temporary → i ≠ Reg.residue → y.regs i = x.regs i := by
  cases transpose <;>
    (simp only [readResidue, Bool.false_eq_true, ↓reduceIte]
     wram_exec
     exact ⟨rfl, by wram_simp, fun i ha ht hr => by wram_simp [ha, ht, hr]⟩)

/-- Execute both real padding guards and the admitted source read, or select the padding
sentinel. Even invalid coordinates never cause an unchecked source-memory access. -/
theorem exec_matrixResidue {w : ℕ} (transpose : Bool) (x : Data 128)
    (hw : Fits w (x.regs Reg.residueSource + x.regs Reg.side * x.regs Reg.side +
      x.regs Reg.modulus)) :
    ∃ y, ExecWithin w (matrixResidue transpose) x y 8 ∧ y.mem = x.mem ∧
      y.regs Reg.residue =
        (if x.regs Reg.row < x.regs Reg.side ∧ x.regs Reg.column < x.regs Reg.side then
          x.mem (x.regs Reg.residueSource +
            if transpose then x.regs Reg.column * x.regs Reg.side + x.regs Reg.row
            else x.regs Reg.row * x.regs Reg.side + x.regs Reg.column)
        else x.regs Reg.modulus) ∧
      ∀ i, i ≠ Reg.address → i ≠ Reg.temporary → i ≠ Reg.residue → y.regs i = x.regs i := by
  refine WP.exists_execWithin ?_
  unfold matrixResidue
  wram_exec
  · wram_call (exec_readResidue transpose x ‹x.regs Reg.row < x.regs Reg.side› hc (by fits))
      with y ⟨hm, hv, hregs⟩
    exact ⟨by omega, hm,
      by simpa only [‹x.regs Reg.row < x.regs Reg.side›, hc, and_self, ite_true] using hv, hregs⟩
  · exact ⟨rfl, by wram_simp [hc, and_false, ite_false],
      fun _ _ _ hi => Function.update_of_ne hi _ _⟩
  · exact ⟨rfl, by wram_simp [hc, false_and, ite_false],
      fun _ _ _ hi => Function.update_of_ne hi _ _⟩

/-- A whole dirty p-word destination becomes the canonical coefficient block, with every
test, address calculation and store charged. The key may be any unsigned word. -/
theorem exec_writeCoefficients {w : ℕ} (x : Data 128)
    (h0 : x.regs Reg.zero = 0) (h1 : x.regs Reg.one = 1) (h2 : x.regs Reg.two = 2)
    (hw : Fits w (x.regs Reg.block + x.regs Reg.modulus + 4)) :
    ∃ y, ExecWithin w writeCoefficients x y (7 * x.regs Reg.modulus + 3) ∧
      (∀ j < x.regs Reg.modulus, y.mem (x.regs Reg.block + j) =
        if j = x.regs Reg.residue then 2 else 0) ∧
      (∀ a, a < x.regs Reg.block ∨ x.regs Reg.block + x.regs Reg.modulus ≤ a →
        y.mem a = x.mem a) ∧
      ∀ i, i ≠ Reg.coefficient → i ≠ Reg.address → y.regs i = x.regs i := by
  wram_exec * [writeCoefficients]
  wram_loop_count
    (fun k y =>
      (∀ j < k, y.mem (x.regs Reg.block + j) =
        if j = x.regs Reg.residue then 2 else 0) ∧
      ∀ a, ¬(x.regs Reg.block ≤ a ∧ a < x.regs Reg.block + k) →
        y.mem a = x.mem a)
    limit (x.regs Reg.modulus) cost 5
  · intro k hlt v m hk ⟨hv, hf⟩
    wram_exec * [writeCoefficient, h0, h1, h2, hk] <;>
    · refine ⟨by wram_simp, fun j hj => ?_, fun a ha => ?_⟩
      · by_cases heq : j = k
        · subst j
          wram_simp [hc]
        · wram_simp [show x.regs Reg.block + j ≠ x.regs Reg.block + k by omega, hv j (by omega)]
      · wram_simp [show a ≠ x.regs Reg.block + k by omega, hf a (by omega)]
  · intro v m _ ⟨hv, hf⟩
    refine ⟨by omega, hv, fun a ha => hf a (by omega), fun i hc ha => ?_⟩
    have hp : writeCoefficient.Preserves i := by
      revert i hc ha
      decide +kernel
    wram_simp [Data.havoc_regs_of_preserves hp]

/-- Exactly the row/column/scan/coefficient/address temporaries used by a matrix cell. -/
@[expose] def MatrixLocal (i : Fin 128) : Prop := 87 ≤ i.val ∧ i.val ≤ 97

instance (i : Fin 128) : Decidable (MatrixLocal i) :=
  inferInstanceAs (Decidable (87 ≤ i.val ∧ i.val ≤ 97))

private theorem matrixStep_preserves (transpose : Bool) (i : Fin 128) (hi : ¬MatrixLocal i) :
    (matrixStep transpose).Preserves i := by
  cases transpose <;> decide +kernel +revert

/-- Construct one complete padded p-coefficient cell from actual current source/table words.
All address, division, comparison, coefficient and control fits follow from a numerical
envelope; no matrix cell, residue answer, table lookup or running time is supplied by an oracle. -/
theorem exec_matrixStep {w n p k source destination table i : ℕ}
    (transpose : Bool) (x : Data 128)
    (hn : x.regs Reg.side = n) (hp : x.regs Reg.modulus = p)
    (hN : x.regs Reg.paddedSide = 2 ^ k) (hindex : x.regs Reg.index = i) (hi : i < 4 ^ k)
    (hsrc : x.regs Reg.residueSource = source) (hdst : x.regs Reg.destination = destination)
    (ht : x.regs Reg.spread = table)
    (h0 : x.regs Reg.zero = 0) (h1 : x.regs Reg.one = 1) (h2 : x.regs Reg.two = 2)
    (htable : ∀ j < 2 ^ k, x.mem (table + j) = Morton.spread j)
    (hw : Fits w (destination + 4 ^ k * p + table + 4 ^ k + 2 ^ k +
      source + n * n + p + 16)) :
    ∃ y, ExecWithin w (matrixStep transpose) x y (7 * p + 22) ∧
      y.regs Reg.index = i + 1 ∧
      (∀ j < p, y.mem (destination + Morton.index (i / 2 ^ k) (i % 2 ^ k) * p + j) =
        if j = (if i / 2 ^ k < n ∧ i % 2 ^ k < n then x.mem (source +
          if transpose then i % 2 ^ k * n + i / 2 ^ k else i / 2 ^ k * n + i % 2 ^ k)
        else p) then 2 else 0) ∧
      (∀ d, (d < destination + Morton.index (i / 2 ^ k) (i % 2 ^ k) * p ∨
        destination + Morton.index (i / 2 ^ k) (i % 2 ^ k) * p + p ≤ d) →
        y.mem d = x.mem d) ∧
      ∀ r, ¬MatrixLocal r → y.regs r = x.regs r := by
  have hpos : 0 < 2 ^ k := by positivity
  have hsquare : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← mul_pow]; rfl
  have hrlt : i / 2 ^ k < 2 ^ k :=
    (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa only [hsquare] using hi)
  have hclt : i % 2 ^ k < 2 ^ k := Nat.mod_lt i hpos
  have hzlt : Morton.index (i / 2 ^ k) (i % 2 ^ k) < 4 ^ k :=
    Morton.index_lt hrlt hclt
  refine WP.exists_execWithin_preserves (fun j hj => matrixStep_preserves transpose j hj) ?_
  wram_exec [matrixStep, hindex, hN]
  wram_call (exec_morton (k := k) _ (by wram_simp [h2]) (by wram_simp; exact hrlt)
    (by wram_simp; exact hclt) (by wram_simp [ht]; exact htable)
    (by wram_simp [ht]; fits)) with s ⟨sm, spos, sr⟩
  wram_simp at sm spos
  have smod : s.regs Reg.modulus = p := by regs_frame
  have sdst : s.regs Reg.destination = destination := by regs_frame
  wram_exec [spos, smod, sdst]
  have tsrc : s.regs Reg.residueSource = source := by regs_frame
  have tside : s.regs Reg.side = n := by regs_frame
  have trow : s.regs Reg.row = i / 2 ^ k := by regs_frame
  have tcol : s.regs Reg.column = i % 2 ^ k := by regs_frame
  wram_call (exec_matrixResidue transpose _
    (by wram_simp [tsrc, tside, smod]; fits)) with r ⟨rm, key, rr⟩
  wram_simp [tsrc, tside, smod, trow, tcol, sm] at rm key
  have rblock : r.regs Reg.block =
      destination + Morton.index (i / 2 ^ k) (i % 2 ^ k) * p := by regs_frame
  have rmod : r.regs Reg.modulus = p := by regs_frame
  wram_call (exec_writeCoefficients r (by regs_frame) (by regs_frame) (by regs_frame)
    (by rw [rblock, rmod]; unfold Fits at hw ⊢; stride_omega)) with s' ⟨values, memory, regs⟩
  have s'index : s'.regs Reg.index = i := by regs_frame
  have s'one : s'.regs Reg.one = 1 := by regs_frame
  wram_exec [s'index, s'one]
  intro hpres
  refine ⟨by wram_simp, ?_, ?_, hpres⟩
  · intro j hj
    have hv := values j (by simpa only [rmod] using hj)
    simpa only [Data.set_mem, rblock, key] using hv
  · intro d hd
    exact (memory d (by simpa only [rblock, rmod] using hd)).trans (congrFun rm d)

private def cellPosition (N j : ℕ) : ℕ := Morton.index (j / N) (j % N)

private def cellKey (transpose : Bool) (n p N source : ℕ) (m : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j / N < n ∧ j % N < n then m (source +
    if transpose then j % N * n + j / N else j / N * n + j % N) else p

private theorem cellPosition_injective (N : ℕ) : Function.Injective (cellPosition N) := by
  intro i j he
  exact (Nat.ext_div_mod_iff N i j).mpr ⟨
    by simpa only [cellPosition, Morton.row_index] using congrArg Morton.row he,
    by simpa only [cellPosition, Morton.column_index] using congrArg Morton.column he⟩

private theorem cellPosition_lt {k j : ℕ} (hj : j < 4 ^ k) : cellPosition (2 ^ k) j < 4 ^ k := by
  have hN : 0 < 2 ^ k := by positivity
  have hsq : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← mul_pow]; rfl
  exact Morton.index_lt ((Nat.div_lt_iff_lt_mul hN).mpr (by simpa only [hsq] using hj))
    (Nat.mod_lt _ hN)

/-- Build every padded matrix cell using the actual loop and computed Morton table.
The raw source is read only at admitted original coordinates, with actual BC transposition.
The numerical source/table separation is derived from the counter's real layout in composition. -/
theorem exec_matrix {w n p k source destination table : ℕ} (src dst : Fin 128)
    (transpose : Bool) (x : Data 128) (hdstReg : dst ≠ Reg.residueSource)
    (hn : x.regs Reg.side = n) (hp : x.regs Reg.modulus = p)
    (hN : x.regs Reg.paddedSide = 2 ^ k) (harea : x.regs Reg.paddedCells = 4 ^ k)
    (hsrc : x.regs src = source) (hdst : x.regs dst = destination) (ht : x.regs Reg.spread = table)
    (h0 : x.regs Reg.zero = 0) (h1 : x.regs Reg.one = 1) (h2 : x.regs Reg.two = 2)
    (hsourceBefore : source + n * n ≤ destination) (htableBefore : table + 2 ^ k ≤ destination)
    (htable : ∀ j < 2 ^ k, x.mem (table + j) = Morton.spread j)
    (hw : Fits w (destination + 4 ^ k * p + table + 4 ^ k + 2 ^ k +
      source + n * n + p + 16)) :
    ∃ y, ExecWithin w (matrix src dst transpose) x y ((7 * p + 24) * 4 ^ k + 5) ∧
      (∀ j < 4 ^ k, ∀ r < p,
        y.mem (destination + Morton.index (j / 2 ^ k) (j % 2 ^ k) * p + r) =
          if r = (if j / 2 ^ k < n ∧ j % 2 ^ k < n then x.mem (source +
            if transpose then j % 2 ^ k * n + j / 2 ^ k else j / 2 ^ k * n + j % 2 ^ k)
            else p) then 2 else 0) ∧
      (∀ d, d < destination ∨ destination + 4 ^ k * p ≤ d → y.mem d = x.mem d) ∧
      ∀ r, ¬MatrixLocal r → r ≠ Reg.residueSource → r ≠ Reg.destination → y.regs r = x.regs r := by
  let N := 2 ^ k
  let key := cellKey transpose n p N source
  have hpres (r : Fin 128) (hnr : ¬MatrixLocal r) : (matrixStep transpose).Preserves r := by
    cases transpose <;> revert r hnr <;> decide +kernel
  cases transpose
  all_goals
    wram_exec [matrix, hsrc, hdst, hdstReg]
    wram_loop_count
      (fun idx y =>
        (∀ j < idx, ∀ r < p,
          y.mem (destination + cellPosition N j * p + r) =
            if r = key x.mem j then 2 else 0) ∧
        ∀ d, d < destination ∨ destination + 4 ^ k * p ≤ d → y.mem d = x.mem d)
      limit (4 ^ k) cost (7 * p + 22) [harea]
    · intro idx hlt v m hidx ⟨values, memory⟩
      wram_call (exec_matrixStep _ _
          (by wram_simp [hn]) (by wram_simp [hp]) (by wram_simp [hN]) (by wram_simp [hidx]) hlt
          (by wram_simp) (by wram_simp) (by wram_simp [ht])
          (by wram_simp [h0]) (by wram_simp [h1]) (by wram_simp [h2])
          (fun j hj => by
            wram_simp [ht]
            exact (memory _ (Or.inl (by omega))).trans (htable j hj)) hw)
        with z ⟨zi, newValues, cellFrame, _⟩
      wram_simp at newValues cellFrame
      have keyFrame : key m idx = key x.mem idx := by
        unfold key cellKey
        split
        · rename_i hguard
          have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := n) hguard.1
          have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := n) hguard.2
          apply memory
          simp only [Bool.false_eq_true, ite_false, ite_true]
          omega
        · rfl
      refine ⟨le_rfl, zi, fun j hj r hrp => ?_, fun d hd => ?_⟩
      · by_cases hjnew : j = idx
        · subst j
          rw [← keyFrame]
          exact newValues r hrp
        · have hne : cellPosition N j ≠ Morton.index (idx / 2 ^ k) (idx % 2 ^ k) :=
            fun h => hjnew (cellPosition_injective N h)
          rcases Nat.lt_or_gt_of_ne hne with h | h <;>
            have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := p) h <;>
            exact (cellFrame _ (by omega)).trans (values j (by omega) r hrp)
      · have hm : Morton.index (idx / 2 ^ k) (idx % 2 ^ k) < 4 ^ k := cellPosition_lt hlt
        have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := p) hm
        exact (cellFrame _ (by omega)).trans (memory d hd)
    · intro v m _ ⟨values, memory⟩
      refine ⟨by nlinarith,
        by simpa only [key, cellPosition, cellKey, N, ite_true, ite_false] using values, memory,
        fun r hnr hs hd => ?_⟩
      have hni : r ≠ Reg.index := by
        intro he
        subst r
        exact hnr (by decide)
      wram_simp [Data.havoc_regs_of_preserves (hpres r hnr), hs, hd, hni]

/-- The complete computed native matrix agrees with existing P coefficients, or Q
coefficients for the real transposed branch, at every occupied coefficient index. -/
theorem exec_matrix_coefficients {w n p k source destination table : ℕ}
    (src dst : Fin 128) (transpose : Bool) (x : Data 128) (weights : Fin n → Fin n → ℤ)
    (hpositive : 0 < p) (hdstReg : dst ≠ Reg.residueSource)
    (hn : x.regs Reg.side = n) (hp : x.regs Reg.modulus = p)
    (hN : x.regs Reg.paddedSide = 2 ^ k) (harea : x.regs Reg.paddedCells = 4 ^ k)
    (hsrc : x.regs src = source) (hdst : x.regs dst = destination) (ht : x.regs Reg.spread = table)
    (h0 : x.regs Reg.zero = 0) (h1 : x.regs Reg.one = 1) (h2 : x.regs Reg.two = 2)
    (hsourceBefore : source + n * n ≤ destination) (htableBefore : table + 2 ^ k ≤ destination)
    (htable : ∀ j < 2 ^ k, x.mem (table + j) = Morton.spread j)
    (hresidue : ∀ a b : Fin n, x.mem (source + a.val * n + b.val) =
      (weights a b % (p : ℤ)).toNat)
    (hw : Fits w (destination + 4 ^ k * p + table + 4 ^ k + 2 ^ k +
      source + n * n + p + 16)) :
    ∃ y, ExecWithin w (matrix src dst transpose) x y ((7 * p + 24) * 4 ^ k + 5) ∧
      (∀ i < 4 ^ k * p, y.mem (destination + i) = encode
        (if transpose then Cslib.Algorithms.ExactTriangle.CountPrime.qCoefficients p weights i
        else Cslib.Algorithms.ExactTriangle.CountPrime.pCoefficients p weights i)) ∧
      (∀ d, d < destination ∨ destination + 4 ^ k * p ≤ d → y.mem d = x.mem d) ∧
      ∀ r, ¬MatrixLocal r → r ≠ Reg.residueSource → r ≠ Reg.destination → y.regs r = x.regs r := by
  obtain ⟨y, he, values, memory, regs⟩ := exec_matrix src dst transpose x hdstReg
    hn hp hN harea hsrc hdst ht h0 h1 h2 hsourceBefore htableBefore htable hw
  refine ⟨y, he, fun i hi => ?_, memory, regs⟩
  let cell := i / p
  let a := Morton.row cell
  let b := Morton.column cell
  let N := 2 ^ k
  have hcell : cell < 4 ^ k := (Nat.div_lt_iff_lt_mul hpositive).mpr hi
  obtain ⟨ha, hb⟩ : a < N ∧ b < N := Morton.row_column_lt hcell
  have hsquare : N * N = 4 ^ k := by dsimp only [N]; rw [← mul_pow]; rfl
  let j := a * N + b
  have hj : j < 4 ^ k := by
    simpa only [j, hsquare, Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt ha hb
  have hjDiv : j / N = a := by dsimp only [j]; exact Nat.mul_add_div_of_lt a hb
  have hjMod : j % N = b := by dsimp only [j]; exact Nat.mul_add_mod_of_lt hb
  have hpos : Morton.index a b = cell := Morton.index_row_column cell
  have hidx : cell * p + i % p = i := Nat.div_add_mod' i p
  have hr : i % p < p := Nat.mod_lt i hpositive
  have hv := values j hj (i % p) hr
  rw [hjDiv, hjMod, hpos, Nat.add_assoc, hidx] at hv
  let oriented := if transpose then Function.swap weights else weights
  have hcoeff : (if transpose then
      Cslib.Algorithms.ExactTriangle.CountPrime.qCoefficients p weights i
      else Cslib.Algorithms.ExactTriangle.CountPrime.pCoefficients p weights i) =
      Cslib.Algorithms.ExactTriangle.CountPrime.pCoefficients p oriented i := by
    cases transpose <;> rfl
  have hread (row col : Fin n) : x.mem (source +
      (if transpose then col.val * n + row.val else row.val * n + col.val)) =
      (oriented row col % (p : ℤ)).toNat := by
    cases transpose
    · simpa only [oriented, Bool.false_eq_true, ite_false, Nat.add_assoc] using hresidue row col
    · simpa only [oriented, ite_true, Function.swap, Nat.add_assoc] using hresidue col row
  rw [hcoeff, hv]
  unfold Cslib.Algorithms.ExactTriangle.CountPrime.pCoefficients
  change (if i % p = (if a < n ∧ b < n then x.mem (source +
    (if transpose then b * n + a else a * n + b)) else p) then 2 else 0) =
    encode (if h : a < n ∧ b < n then
      if i % p = (oriented ⟨a, h.1⟩ ⟨b, h.2⟩ % (p : ℤ)).toNat then 1 else 0 else 0)
  by_cases h : a < n ∧ b < n
  · rw [ite_eq_left h, dite_eq_left h, hread ⟨a, h.1⟩ ⟨b, h.2⟩]
    split <;> rfl
  · rw [ite_eq_right h, ite_eq_right hr.ne, dite_eq_right h]
    rfl

private theorem spread_keeps_metadata (j : Fin 128) (hj : MetadataRegister j) :
    spreadTable.Preserves j := by decide +kernel +revert

private theorem matrix_keeps_metadata (transpose : Bool) (j : Fin 128)
    (hj : MetadataRegister j) :
    (matrix (if transpose then Reg.residueBC else Reg.residueAC)
      (if transpose then Reg.matrixQ else Reg.matrixP) transpose).Preserves j := by
  cases transpose <;> decide +kernel +revert

/-- Build the actual table and both coefficient matrices from the three-matrix residue prefix.
No table, monomial array, padding layout or matrix-result certificate is an algorithm input. -/
theorem exec_coefficientMatrices {w n p k scratch a b c : ℕ} (x : Data 128)
    (wBC wAC : Fin n → Fin n → ℤ) (hp : 0 < p)
    (ready : CounterRegisters n p k scratch a b c x)
    (hBC : ∀ u v : Fin n, x.mem (x.regs Reg.residueBC + u.val * n + v.val) =
      (wBC u v % (p : ℤ)).toNat)
    (hAC : ∀ u v : Fin n, x.mem (x.regs Reg.residueAC + u.val * n + v.val) =
      (wAC u v % (p : ℤ)).toNat)
    (hw : Fits w (addressBudget n p k scratch a b c)) :
    ∃ y, ExecWithin w coefficientMatrices x y
        ((14 * p + 48) * 4 ^ k + 11 * (2 ^ k - 1) + 15) ∧
      CounterRegisters n p k scratch a b c y ∧
      (∀ j < 2 ^ k, y.mem (x.regs Reg.spread + j) = Morton.spread j) ∧
      (∀ i < 4 ^ k * p, y.mem (x.regs Reg.matrixP + i) = encode
        (Cslib.Algorithms.ExactTriangle.CountPrime.pCoefficients p wAC i)) ∧
      (∀ i < 4 ^ k * p, y.mem (x.regs Reg.matrixQ + i) = encode
        (Cslib.Algorithms.ExactTriangle.CountPrime.qCoefficients p wBC i)) ∧
      ∀ d, d < x.regs Reg.spread ∨ x.regs Reg.matrixR ≤ d → y.mem d = x.mem d := by
  have h4 : 0 < 4 ^ k := by positivity
  have h2 : 0 < 2 ^ k := by positivity
  have harea : 0 < 4 ^ k * p := Nat.mul_pos h4 hp
  have pair_lt (u v : Fin n) : u.val * n + v.val < n * n := by
    simpa only [Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt u.isLt v.isLt
  have hTP : x.regs Reg.spread + 2 ^ k = x.regs Reg.matrixP := by
    rw [ready.layout.spread_eq, ready.layout.matrixP_eq]
  have hPQ : x.regs Reg.matrixP + 4 ^ k * p = x.regs Reg.matrixQ := by
    rw [ready.layout.matrixP_eq, ready.layout.matrixQ_eq]
  have hQR : x.regs Reg.matrixQ + 4 ^ k * p = x.regs Reg.matrixR := by
    rw [ready.layout.matrixQ_eq, ready.layout.matrixR_eq]
    omega
  have hBCbefore : x.regs Reg.residueBC + n * n ≤ x.regs Reg.spread := by
    rw [ready.layout.residueBC_eq, ready.layout.spread_eq]
    omega
  have hACbefore : x.regs Reg.residueAC + n * n ≤ x.regs Reg.spread := by
    rw [ready.layout.residueAC_eq, ready.layout.spread_eq]
    omega
  obtain ⟨s, tableRun, table, tableFrame, _⟩ := exec_spreadTable x ready.layout.paddedSide_eq
    ready.zero ready.one ready.two ready.four (by
      rw [ready.layout.spread_eq]
      exact hw.of_le (by unfold addressBudget; omega))
  have keep1 (j : Fin 128) (hj : MetadataRegister j) : s.regs j = x.regs j :=
    tableRun.regs_eq (spread_keeps_metadata j hj)
  have ready1 := ready.congr keep1
  obtain ⟨t, leftRun, left, leftFrame, _⟩ := exec_matrix_coefficients
    Reg.residueAC Reg.matrixP false s wAC hp (by decide)
    ready1.layout.side_eq ready1.layout.modulus_eq ready1.layout.paddedSide_eq
    ready1.layout.paddedCells_eq (keep1 _ (by decide)) (keep1 _ (by decide))
    (keep1 _ (by decide)) ready1.zero ready1.one ready1.two
    (by omega) (by omega) table
    (fun u v => (tableFrame _ (Or.inl (by have := pair_lt u v; omega))).trans (hAC u v))
    (by
      rw [ready.layout.matrixP_eq, ready.layout.spread_eq, ready.layout.residueAC_eq]
      exact hw.of_le (by unfold addressBudget; omega))
  have keep2 (j : Fin 128) (hj : MetadataRegister j) : t.regs j = x.regs j :=
    (leftRun.regs_eq (matrix_keeps_metadata false j hj)).trans (keep1 j hj)
  have ready2 := ready.congr keep2
  obtain ⟨y, rightRun, right, rightFrame, _⟩ := exec_matrix_coefficients
    Reg.residueBC Reg.matrixQ true t wBC hp (by decide)
    ready2.layout.side_eq ready2.layout.modulus_eq ready2.layout.paddedSide_eq
    ready2.layout.paddedCells_eq (keep2 _ (by decide)) (keep2 _ (by decide))
    (keep2 _ (by decide)) ready2.zero ready2.one ready2.two
    (by omega) (by omega)
    (fun j hj => (leftFrame _ (Or.inl (by omega))).trans (table j hj))
    (fun u v => by
      have := pair_lt u v
      rw [leftFrame _ (Or.inl (by omega)), tableFrame _ (Or.inl (by omega))]
      exact hBC u v)
    (by
      rw [ready.layout.matrixQ_eq, ready.layout.spread_eq, ready.layout.residueBC_eq]
      exact hw.of_le (by unfold addressBudget; omega))
  have keep3 (j : Fin 128) (hj : MetadataRegister j) : y.regs j = x.regs j :=
    (rightRun.regs_eq (matrix_keeps_metadata true j hj)).trans (keep2 j hj)
  refine ⟨y, (tableRun.seq (leftRun.seq rightRun)).mono (by nlinarith),
    ready.congr keep3,
    fun j hj => (rightFrame _ (Or.inl (by omega))).trans
      ((leftFrame _ (Or.inl (by omega))).trans (table j hj)),
    fun i hi => (rightFrame _ (Or.inl (by omega))).trans (left i hi), right, ?_⟩
  · intro d hd
    rw [rightFrame _ (hd.imp (fun h => by omega) (fun h => by omega)),
      leftFrame _ (hd.imp (fun h => by omega) (fun h => by omega)),
      tableFrame _ (hd.imp id (fun h => by omega))]

end Cslib.Algorithms.WordRAM.ExactTriangle.CountPrime
