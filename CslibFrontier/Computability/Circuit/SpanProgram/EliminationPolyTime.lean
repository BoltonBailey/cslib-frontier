/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.Elimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.PrefixSums
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.PolyTime.FieldOps.Kernel
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Uniform Polynomial-Time Word Elimination (`Lin` and `P_L`)

This module supplies uniform multi-tape Turing-machine bit-operation complexity certificates and
word-level implementations over any `FieldOps.IsPolyTime` (and over binary `ZMod q` via
`FieldOps.zmodBinOps_isPolyTime`) for the monotone span program elimination algorithms of
`Elimination.lean` and `EliminationSynthesis.lean`, as intermediate word-level steps toward
[BonehShoup2023], Theorem 22.14 (p. 981; #5293), not that theorem itself:

* `Cslib.Circuits.WordMSP`, `Cslib.Circuits.encWordMSP`: binary-compatible word representation of
  monotone span programs (`tailDim` in unary matching the explicit column count).
* `Cslib.Circuits.WordMSP.recombinationWord` (step toward `Lin`),
  `Cslib.Circuits.WordMSP.nullVectorWord`, and `Cslib.Circuits.WordMSP.normalFormWord` (step
  toward `P_L`): proved via `FieldOps.kernelVecAtWord` and `FieldOps.vecMulSolveWord`
  (`CslibFrontier/Computability/PolyTime/FieldOps/Kernel.lean`) to represent
  `Cslib.Circuits.MonotoneSpanProgram.{recombination, nullVector, normalForm}` over any lawful
  `FieldOps` and certified `ComputableInPolyTime` over arbitrary `FieldOps.IsPolyTime` and over
  binary `ZMod q` (`FieldOps.zmodBinOps`).

## Scope

* All algorithms and polynomial-time certificates here are deterministic and uniform over any
  `FieldOps.IsPolyTime`, with canonical modulo-`q` residue-bound lemmas specialized to
  `FieldOps.zmodBinOps q`.
* End-to-end integration of Theorem 22.14 (`Lin` and `P_L`) with strict-PPT secret sharing remains
  tracked in #5293.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Version 0.6, Section 22.5.2, Theorem 22.14 (p. 981).
-/

public section

namespace Cslib.Circuits

open Cslib Cslib.Circuits.MonotoneSpanProgram Turing.MultiTapeTM
open scoped Matrix

/-- Word-level monotone span program over party indices `0, …, partyRows.length - 1`:
`partyRows[i]` is party `i`'s matrix of rows (each of target length `tailDim + 1`). -/
structure WordMSP (α : Type) where
  /-- Auxiliary randomness dimension (`tailDim + 1` total columns). -/
  tailDim : ℕ
  /-- Party-indexed list of row lists (matrices). -/
  partyRows : List (List (List α))
  deriving DecidableEq, Repr, Inhabited

/-- Binary-compatible framed encoding of `WordMSP α`, encoding `tailDim` in unary (matching the
explicit matrix column layout) and `partyRows` as nested framed lists. -/
enc_structure encWordMSP (α : Type) (encα : α ↪ List Bool) : WordMSP α where
  tailDim : encUnary,
  partyRows : (encList (encList (encList encα)))

namespace WordMSP

section Ops

variable {α : Type}

/-- Word-level coalition matrix stack (`MonotoneSpanProgram.stack`), keeping member rows intact and
zeroing non-member rows to length `w.tailDim + 1`. -/
@[expose] def stackWord (ops : FieldOps α) (w : WordMSP α) (coal : List ℕ) : List (List α) :=
  w.partyRows.zipIdx.flatMap fun pm =>
    if decide (pm.2 ∈ coal) then pm.1
    else pm.1.map fun _ => List.replicate (w.tailDim + 1) ops.zero

/-- Word-level recombination algorithm (`MonotoneSpanProgram.recombination`, step toward `Lin` in
[BonehShoup2023], Theorem 22.14(a), p. 981): computes a list of party recombination vectors over
`ops`, solving `w ᵥ* stack = e₁` when `coal` is authorized (and returning zero vectors
otherwise). -/
@[expose] def recombinationWord [DecidableEq α] (ops : FieldOps α) (w : WordMSP α)
    (coal : List ℕ) : List (List α) :=
  let target := ops.one :: List.replicate w.tailDim ops.zero
  let sol := ops.vecMulSolveWord (w.tailDim + 1) (w.stackWord ops coal) target
  (w.partyRows.map List.length).splitLengths sol

/-- Word-level kernel vector extraction (`MonotoneSpanProgram.nullVector`) with first entry `1`
when `coal` is unauthorized and `0` when authorized. -/
@[expose] def nullVectorWord [DecidableEq α] (ops : FieldOps α) (w : WordMSP α)
    (coal : List ℕ) : List α :=
  ops.kernelVecAtWord (w.tailDim + 1) (w.stackWord ops coal) 0

/-- Word-level normal form construction (`MonotoneSpanProgram.normalForm`, step toward `P_L` in
[BonehShoup2023], Theorem 22.14(b), p. 981): multiplies each matrix of `w` on the right by the
shear matrix with first column `w.nullVectorWord ops coal`, replacing column `0` with `M_i *ᵥ v`
and normalizing the remaining entries. -/
@[expose] def normalFormWord [DecidableEq α] (ops : FieldOps α) (w : WordMSP α)
    (coal : List ℕ) : WordMSP α where
  tailDim := w.tailDim
  partyRows :=
    let v := w.nullVectorWord ops coal
    w.partyRows.map fun mat => mat.map fun row =>
      ops.dot row v :: (List.range w.tailDim).map fun c => ops.norm (row.getD (c + 1) ops.zero)

end Ops

/-! ### Correctness of `WordMSP` elimination -/

section Semantics

/-- Semantic representation relation between `w : WordMSP α` (via `ops`, `toField`) and a typed
monotone span program `P : MonotoneSpanProgram F (Fin N)`. -/
structure RepresentsMSP {α : Type} {F : Type*} (ops : FieldOps α) (toField : α → F) {N : ℕ}
    (w : WordMSP α) (P : MonotoneSpanProgram F (Fin N)) : Prop where
  /-- Outer list has `N` parties. -/
  partyRows_length : w.partyRows.length = N
  /-- Auxiliary column dimension matches `P.tailDim`. -/
  tailDim_eq : w.tailDim = P.tailDim
  /-- Every party matrix has `P.rowDim p` rows. -/
  rowDim_eq : ∀ p : Fin N, (w.partyRows.getD p.val []).length = P.rowDim p
  /-- Decoded entries match `P.matrix p r c`. -/
  entry_eq : ∀ (p : Fin N) (r : Fin (P.rowDim p)) (c : Fin (P.tailDim + 1)),
    toField (((w.partyRows.getD p.val []).getD r.val []).getD c.val ops.zero) = P.matrix p r c

/-- Canonical modulo-`q` residue bound on all entries of `w : WordMSP ℕ`. -/
@[expose] def AllLt (q : ℕ) (w : WordMSP ℕ) : Prop :=
  ∀ mat ∈ w.partyRows, ∀ row ∈ mat, ∀ x ∈ row, x < q

private theorem stackWord_spec {α : Type} {F : Type*} [Field F] {N : ℕ}
    (ops : FieldOps α) (toField : α → F) (h0 : toField ops.zero = 0)
    {w : WordMSP α} {P : MonotoneSpanProgram F (Fin N)} (hw : RepresentsMSP ops toField w P)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s) :
    (w.stackWord ops coal).length = ∑ i : Fin N, P.rowDim i ∧
      ∀ (i : Fin N) (r : Fin (P.rowDim i)) (c : Fin (P.tailDim + 1)),
        toField (((w.stackWord ops coal).getD (finSigmaFinEquiv ⟨i, r⟩ : ℕ) []).getD c.val
          ops.zero) = P.stack s (finSigmaFinEquiv ⟨i, r⟩) c := by
  let blocks := w.partyRows.zipIdx.map fun pm =>
    if decide (pm.2 ∈ coal) then pm.1 else pm.1.map fun _ => List.replicate (w.tailDim + 1) ops.zero
  have hblocks_len : blocks.length = N := by simp [blocks, hw.partyRows_length]
  have hblocks_row (i : Fin N) : blocks[i.val].length = P.rowDim i := by
    have hi : i.val < w.partyRows.length := hw.partyRows_length.symm ▸ i.isLt
    have hrow := hw.rowDim_eq i
    rw [List.getD_eq_getElem _ _ hi] at hrow
    simp only [blocks, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    split_ifs <;> simp [hrow]
  have hlen : (w.stackWord ops coal).length = ∑ i : Fin N, P.rowDim i := by
    change blocks.flatten.length = ∑ i : Fin N, P.rowDim i
    rw [List.length_flatten, ← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp [hblocks_len]) fun i hi _ => by
      simp only [List.getElem_map, List.getElem_ofFn]
      exact hblocks_row ⟨i, by simpa [hblocks_len] using hi⟩
  refine ⟨hlen, fun i r c => ?_⟩
  obtain ⟨hlt₁, hlt₂, heq⟩ :=
    Cslib.ForMathlib.List.getElem_flatten_of_finSigmaFinEquiv blocks hblocks_len hblocks_row ⟨i, r⟩
  change toField ((blocks.flatten.getD (finSigmaFinEquiv ⟨i, r⟩ : ℕ) []).getD c.val ops.zero) = _
  rw [List.getD_eq_getElem _ [] hlt₁, heq, ← List.getD_eq_getElem _ [] hlt₂, P.stack_apply]
  have hi : i.val < w.partyRows.length := hw.partyRows_length.symm ▸ i.isLt
  by_cases his : i ∈ s
  · have hmem : decide (i.val ∈ coal) = true := decide_eq_true ((hcoal i).2 his)
    simp only [blocks, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hmem, ↓reduceIte,
      ite_eq_left his]
    exact (List.getD_eq_getElem w.partyRows [] hi) ▸ hw.entry_eq i r c
  · have hmem : decide (i.val ∈ coal) = false := decide_eq_false (mt (hcoal i).1 his)
    have hrow := hw.rowDim_eq i
    rw [List.getD_eq_getElem _ _ hi] at hrow
    have hr' : r.val < w.partyRows[i.val].length := hrow.symm ▸ r.isLt
    have hc : c.val < w.tailDim + 1 := hw.tailDim_eq.symm ▸ c.isLt
    simp only [blocks, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hmem,
      Bool.false_eq_true, ↓reduceIte, ite_eq_right his]
    rw [List.getD_eq_getElem _ [] (by simp [hr']), List.getElem_map,
      List.getD_eq_getElem _ ops.zero (by simp [hc]), List.getElem_replicate, h0]
    rfl

private theorem stackWord_matrix_entry {α : Type} {F : Type*} [Field F]
    {ops : FieldOps α} {toField : α → F} {N : ℕ} (hzero : toField ops.zero = 0)
    {w : WordMSP α} {P : MonotoneSpanProgram F (Fin N)} (hw : RepresentsMSP ops toField w P)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s)
    (i : Fin (w.stackWord ops coal).length) (c : Fin (w.tailDim + 1)) :
    toField ((w.stackWord ops coal)[i.val].getD c.val ops.zero) =
      P.stack s (i.cast (stackWord_spec ops toField hzero hw coal s hcoal).1)
        (c.cast (congrArg (· + 1) hw.tailDim_eq)) := by
  have hstk := stackWord_spec ops toField hzero hw coal s hcoal
  obtain ⟨⟨p', r'⟩, hi⟩ := finSigmaFinEquiv.surjective (i.cast hstk.1)
  have hii : (i : ℕ) = (finSigmaFinEquiv ⟨p', r'⟩ : ℕ) := by
    simpa only [Fin.val_cast] using congrArg Fin.val hi.symm
  have hstk' := hstk.2 p' r' (c.cast (congrArg (· + 1) hw.tailDim_eq))
  rw [← hii, List.getD_eq_getElem _ _ i.isLt] at hstk'
  simp only [Fin.val_cast] at hstk'
  rw [hstk', hi]

/-- **Correctness of word-level `recombinationWord`** (step toward `Lin` in [BonehShoup2023],
Theorem 22.14(a)): over any lawful `ops`, `w.recombinationWord ops coal` represents
`P.recombination s` entrywise. -/
theorem toField_recombinationWord {α : Type} {F : Type*} [Field F] [DecidableEq α] [DecidableEq F]
    {ops : FieldOps α} {toField : α → F} {q N : ℕ} (h : ops.Lawful toField q)
    {w : WordMSP α} {P : MonotoneSpanProgram F (Fin N)} (hw : RepresentsMSP ops toField w P)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s) :
    (w.recombinationWord ops coal).length = N ∧
      (∀ (p : Fin N), ((w.recombinationWord ops coal).getD p.val []).length = P.rowDim p ∧
        ∀ (r : Fin (P.rowDim p)),
          toField (((w.recombinationWord ops coal).getD p.val []).getD r.val ops.zero) =
            P.recombination s p r) := by
  let target := ops.one :: List.replicate w.tailDim ops.zero
  let stk := w.stackWord ops coal
  let sol := ops.vecMulSolveWord (w.tailDim + 1) stk target
  have hstk := stackWord_spec ops toField h.toRing_zero hw coal s hcoal
  have hsol_len : sol.length = ∑ i : Fin N, P.rowDim i := by simpa [sol, stk] using hstk.1
  have hlens : w.partyRows.map List.length = List.ofFn P.rowDim := by
    refine List.ext_getElem (by simp [hw.partyRows_length]) fun i hi _ => ?_
    have hi' : i < N := by simpa [hw.partyRows_length] using hi
    have hrow := hw.rowDim_eq ⟨i, hi'⟩
    rw [List.getD_eq_getElem _ _ (hw.partyRows_length.symm ▸ hi')] at hrow
    simp [hrow]
  obtain ⟨hlen, hchunk⟩ := Cslib.ForMathlib.List.splitLengths_spec sol P.rowDim hsol_len.symm.le
    ops.zero
  dsimp only [recombinationWord]
  rw [hlens]
  refine ⟨hlen, fun p => ⟨(hchunk p).1, fun r => ?_⟩⟩
  obtain ⟨hidx_lt, hsol_at⟩ := (hchunk p).2 r
  rw [hsol_at]
  have hsol_get := h.toField_getD_vecMulSolveWord (w.tailDim + 1) stk target
    ⟨(finSigmaFinEquiv ⟨p, r⟩ : ℕ), hstk.1.symm ▸ (finSigmaFinEquiv ⟨p, r⟩).isLt⟩
  rw [List.getD_eq_getElem _ _ hidx_lt] at hsol_get
  rw [hsol_get]
  refine LinearAlgebra.vecMulSolve_reindex hstk.1 (congrArg (· + 1) hw.tailDim_eq) _ (P.stack s) _
    P.target (stackWord_matrix_entry h.toRing_zero hw coal s hcoal) (fun c => ?_) _
  refine Fin.cases (by simp [target, MonotoneSpanProgram.target, h.toRing_one])
    (fun c' => by simp [target, MonotoneSpanProgram.target, Fin.succ_ne_zero, h.toRing_zero]) c

/-- **Correctness of word-level `nullVector`**: `w.nullVectorWord ops coal` matches
`P.nullVector s` entrywise. -/
theorem toField_nullVectorWord {α : Type} {F : Type*} [Field F] [DecidableEq α] [DecidableEq F]
    {ops : FieldOps α} {toField : α → F} {q N : ℕ} (h : ops.Lawful toField q)
    {w : WordMSP α} {P : MonotoneSpanProgram F (Fin N)} (hw : RepresentsMSP ops toField w P)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s) :
    (w.nullVectorWord ops coal).length = P.tailDim + 1 ∧
      ∀ c : Fin (P.tailDim + 1),
        toField ((w.nullVectorWord ops coal).getD c.val ops.zero) = P.nullVector s c := by
  let stk := w.stackWord ops coal
  have hstk := stackWord_spec ops toField h.toRing_zero hw coal s hcoal
  have hcol : w.tailDim + 1 = P.tailDim + 1 := congrArg (· + 1) hw.tailDim_eq
  refine ⟨by simp [nullVectorWord, hw.tailDim_eq], fun c => ?_⟩
  have hget := h.toField_getD_kernelVecAtWord (w.tailDim + 1) stk 0 ⟨c.val, hcol.symm ▸ c.isLt⟩
  change toField ((w.nullVectorWord ops coal).getD c.val ops.zero) = _ at hget
  rw [hget]
  exact LinearAlgebra.kernelVecAt_reindex hstk.1 hcol _ (P.stack s) 0 0 rfl
    (stackWord_matrix_entry h.toRing_zero hw coal s hcoal) ⟨c.val, hcol.symm ▸ c.isLt⟩

private theorem normalFormWord_row_getD {α : Type} {F : Type*} [DecidableEq α]
    {ops : FieldOps α} {toField : α → F} {N : ℕ} {w : WordMSP α}
    {P : MonotoneSpanProgram F (Fin N)} (hw : RepresentsMSP ops toField w P) (coal : List ℕ)
    (p : Fin N) (r : Fin (P.rowDim p)) :
    ((w.normalFormWord ops coal).partyRows.getD p.val []).getD r.val [] =
      ops.dot ((w.partyRows.getD p.val []).getD r.val []) (w.nullVectorWord ops coal) ::
        (List.range w.tailDim).map fun c =>
          ops.norm (((w.partyRows.getD p.val []).getD r.val []).getD (c + 1) ops.zero) := by
  have hp : p.val < w.partyRows.length := hw.partyRows_length.symm ▸ p.isLt
  have hr : r.val < (w.partyRows.getD p.val []).length := (hw.rowDim_eq p).symm ▸ r.isLt
  rw [List.getD_eq_getElem _ _ hp] at hr
  have hrow_eq : (w.partyRows.getD p.val []).getD r.val [] = w.partyRows[p.val][r.val] := by
    rw [List.getD_eq_getElem w.partyRows [] hp, List.getD_eq_getElem _ [] hr]
  dsimp only [normalFormWord]
  rw [List.getD_eq_getElem (w.partyRows.map _) [] (by simp [hp]), List.getElem_map,
    List.getD_eq_getElem (w.partyRows[p.val].map _) [] (by simp [hr]), List.getElem_map, hrow_eq]

/-- **Correctness of word-level `normalFormWord`** (step toward `P_L` in [BonehShoup2023],
Theorem 22.14(b)): over any lawful `ops`, `w.normalFormWord ops coal` represents
`P.normalForm s`. -/
theorem representsMSP_normalFormWord {α : Type} {F : Type*} [Field F]
    [DecidableEq α] [DecidableEq F]
    {ops : FieldOps α} {toField : α → F} {q N : ℕ} (h : ops.Lawful toField q)
    {w : WordMSP α} {P : MonotoneSpanProgram F (Fin N)} (hw : RepresentsMSP ops toField w P)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s) :
    RepresentsMSP ops toField (w.normalFormWord ops coal) (P.normalForm s) := by
  obtain ⟨hvlen, hv⟩ := toField_nullVectorWord h hw coal s hcoal
  refine
    { partyRows_length := by simp [normalFormWord, hw.partyRows_length]
      tailDim_eq := hw.tailDim_eq
      rowDim_eq := fun p => by
        have hp : p.val < w.partyRows.length := hw.partyRows_length.symm ▸ p.isLt
        have hrow := hw.rowDim_eq p
        rw [List.getD_eq_getElem _ _ hp] at hrow
        simp [normalFormWord, hp, hrow, MonotoneSpanProgram.normalForm,
          MonotoneSpanProgram.mulRight]
      entry_eq := fun p r c => ?_ }
  change Fin (P.rowDim p) at r
  change Fin (P.tailDim + 1) at c
  rw [normalFormWord_row_getD hw coal p r]
  refine Fin.cases ?_ (fun c' => ?_) c
  · simp only [Fin.val_zero, List.getD_cons_zero]
    rw [h.toRingLawful.toRing_dot (cols := P.tailDim + 1) _ _ (hvlen ▸ min_le_right _ _)]
    have hmul :
        (fun c : Fin (P.tailDim + 1) =>
            toField (((w.partyRows.getD p.val []).getD r.val []).getD c.val ops.zero)) ⬝ᵥ
          (fun c : Fin (P.tailDim + 1) =>
            toField ((w.nullVectorWord ops coal).getD c.val ops.zero)) =
          (P.matrix p *ᵥ P.nullVector s) r :=
      congrArg₂ dotProduct (funext fun k => hw.entry_eq p r k) (funext hv)
    rw [hmul]
    exact (MonotoneSpanProgram.mulRight_shearMatrix_matrix_zero P (P.nullVector s) p r).symm
  · have hc' : c'.val < w.tailDim := hw.tailDim_eq.symm ▸ c'.isLt
    simp only [Fin.val_succ, List.getD_cons_succ]
    rw [List.getD_eq_getElem _ _ (by simp [hc']), List.getElem_map, List.getElem_range,
      h.toRing_norm, ← Fin.val_succ c', hw.entry_eq p r c'.succ, P.normalForm_matrix_succ s p r c']

/-- Every entry of `w.normalFormWord (FieldOps.zmodBinOps q) coal` is strictly less than `q`. -/
theorem allLt_normalFormWord {q : ℕ} (hq : 0 < q) (w : WordMSP ℕ) (coal : List ℕ) :
    (w.normalFormWord (FieldOps.zmodBinOps q) coal).AllLt q := by
  intro mat hmat row hrow x hx
  rcases List.mem_map.1 hmat with ⟨mat₀, _, rfl⟩
  rcases List.mem_map.1 hrow with ⟨row₀, _, rfl⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact FieldOps.zmodBinOps_dot_lt hq _ _
  · rcases List.mem_map.1 hx with ⟨_, _, rfl⟩
    exact FieldOps.zmodBinOps_norm_lt hq _

/-- Every entry returned by `w.recombinationWord (FieldOps.zmodBinOps q) coal` is `< q`. -/
theorem mem_lt_recombinationWord {q : ℕ} (hq : 0 < q) (w : WordMSP ℕ) (coal : List ℕ)
    {row : List ℕ} (hrow : row ∈ w.recombinationWord (FieldOps.zmodBinOps q) coal)
    {x : ℕ} (hx : x ∈ row) : x < q := by
  dsimp only [recombinationWord] at hrow
  rw [Cslib.ForMathlib.List.splitLengths_eq_zip_partialSums_dropLast] at hrow
  rcases List.mem_map.1 hrow with ⟨p, _, rfl⟩
  exact FieldOps.mem_vecMulSolveWord_closed (FieldOps.zmodBinOps q) (P := fun v => v < q)
    (fun a b => FieldOps.zmodBinOps_sub_lt hq a b) _ _ _
    (List.mem_of_mem_drop (List.mem_of_mem_take hx))

/-- Every entry returned by `w.nullVectorWord (FieldOps.zmodBinOps q) coal` is `< q`. -/
theorem mem_lt_nullVectorWord {q : ℕ} (hq : 0 < q) (w : WordMSP ℕ) (coal : List ℕ)
    {x : ℕ} (hx : x ∈ w.nullVectorWord (FieldOps.zmodBinOps q) coal) : x < q :=
  FieldOps.mem_kernelVecAtWord_closed (FieldOps.zmodBinOps q) (P := fun v => v < q)
    (FieldOps.zmodBinOps_zero_lt hq) (fun a b => FieldOps.zmodBinOps_mul_lt hq a b) _ _ _ hx

end Semantics

/-! ### Polytime certificates for word elimination -/

section EliminationPolyTime

open ComputableInPolyTime

private theorem computableInPolyTime_stackWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {w : γ → WordMSP α} {coal : γ → List ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hw : ComputableInPolyTime w encIn (encWordMSP α encα))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (w x).stackWord (ops (s x)) (coal x))
      encIn (encWordMatrix encα) := by
  dsimp only [encWordMatrix]
  have _ := h.zero hs
  unfold stackWord
  realize_ppt

/-- Uniform polynomial-time certificate for word-level `recombinationWord` (step toward `Lin` in
[BonehShoup2023], Theorem 22.14(a), p. 981) over any `FieldOps.IsPolyTime`. -/
theorem computableInPolyTime_recombinationWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool} [DecidableEq α]
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {w : γ → WordMSP α} {coal : γ → List ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hw : ComputableInPolyTime w encIn (encWordMSP α encα))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (w x).recombinationWord (ops (s x)) (coal x))
      encIn (encWordMatrix encα) := by
  dsimp only [encWordMatrix]
  have _ := h.one hs
  have _ := h.zero hs
  have hstack_pt : ComputableInPolyTime (fun x => (w x).stackWord (ops (s x)) (coal x))
      encIn (encList (encList encα)) := computableInPolyTime_stackWord h hs hw hcoal
  have _ : ComputableInPolyTime (fun x => (ops (s x)).vecMulSolveWord ((w x).tailDim + 1)
      ((w x).stackWord (ops (s x)) (coal x))
      ((ops (s x)).one :: List.replicate (w x).tailDim (ops (s x)).zero))
      encIn (encList encα) :=
    h.vecMulSolveWord hs (by realize_ppt) hstack_pt (by realize_ppt)
  unfold recombinationWord
  realize_ppt

/-- Uniform binary polynomial-time certificate for `WordMSP.recombinationWord`
over `FieldOps.zmodBinOps`. -/
@[fun_prop]
theorem computableInPolyTime_recombinationWord_zmodBin {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {w : γ → WordMSP ℕ} {coal : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hw : ComputableInPolyTime w encIn (encWordMSP ℕ encNat))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (w x).recombinationWord (FieldOps.zmodBinOps (q x)) (coal x))
      encIn (encWordMatrix encNat) :=
  computableInPolyTime_recombinationWord FieldOps.zmodBinOps_isPolyTime hq hw hcoal

/-- Uniform polynomial-time certificate for `WordMSP.nullVectorWord` over any
`FieldOps.IsPolyTime`. -/
theorem computableInPolyTime_nullVectorWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool} [DecidableEq α]
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {w : γ → WordMSP α} {coal : γ → List ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hw : ComputableInPolyTime w encIn (encWordMSP α encα))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (w x).nullVectorWord (ops (s x)) (coal x))
      encIn (encList encα) := by
  have hstk := computableInPolyTime_stackWord h hs hw hcoal
  exact h.kernelVecAtWord hs (by realize_ppt) hstk (const 0)

/-- Uniform binary polynomial-time certificate for `WordMSP.nullVectorWord` over
`FieldOps.zmodBinOps`. -/
@[fun_prop]
theorem computableInPolyTime_nullVectorWord_zmodBin {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {w : γ → WordMSP ℕ} {coal : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hw : ComputableInPolyTime w encIn (encWordMSP ℕ encNat))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (w x).nullVectorWord (FieldOps.zmodBinOps (q x)) (coal x))
      encIn (encList encNat) :=
  computableInPolyTime_nullVectorWord FieldOps.zmodBinOps_isPolyTime hq hw hcoal

/-- Uniform polynomial-time certificate for word-level `normalFormWord` (step toward `P_L` in
[BonehShoup2023], Theorem 22.14(b), p. 981) over any `FieldOps.IsPolyTime`. -/
theorem computableInPolyTime_normalFormWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool} [DecidableEq α]
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {w : γ → WordMSP α} {coal : γ → List ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hw : ComputableInPolyTime w encIn (encWordMSP α encα))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (w x).normalFormWord (ops (s x)) (coal x))
      encIn (encWordMSP α encα) := by
  have hv := computableInPolyTime_nullVectorWord h hs hw hcoal
  have hdot := h.dot (hs.comp ((fst encIn (encList (encList encα))).comp (fst _ _))) (snd _ _)
    (hv.comp ((fst encIn (encList (encList encα))).comp (fst _ _)))
  have hnorm := h.norm
    (hs.comp (((fst encIn (encList (encList encα))).comp (fst _ _)).comp (fst _ _)))
    (listGetD_dyn ((snd _ _).comp (fst _ _)) (unary_add.comp ((snd _ _).prod (const 1)))
      (h.zero (hs.comp (((fst encIn (encList (encList encα))).comp (fst _ _)).comp (fst _ _)))))
  have hrest := mapWith hnorm id' (range.comp (by realize_ppt :
    ComputableInPolyTime (fun p : (γ × List (List α)) × List α => (w p.1.1).tailDim) _ encUnary))
  have _ := hdot
  have _ := hrest
  unfold normalFormWord
  realize_ppt

/-- Uniform binary polynomial-time certificate for `WordMSP.normalFormWord`
over `FieldOps.zmodBinOps`. -/
@[fun_prop]
theorem computableInPolyTime_normalFormWord_zmodBin {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {w : γ → WordMSP ℕ} {coal : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hw : ComputableInPolyTime w encIn (encWordMSP ℕ encNat))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (w x).normalFormWord (FieldOps.zmodBinOps (q x)) (coal x))
      encIn (encWordMSP ℕ encNat) :=
  computableInPolyTime_normalFormWord FieldOps.zmodBinOps_isPolyTime hq hw hcoal

end EliminationPolyTime

end WordMSP

end Cslib.Circuits
