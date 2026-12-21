/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySlotEnumeration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSupplyCut
public import CslibFrontier.Foundations.Combinatorics.Packing.BalancedOffsets
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSlotDecode
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.ExactNotation

/-!
# A physical record for every arc of the shrinking child

A row contains its kind, motif or padding position, supply column, local index, cut offset and
the width of the actual numbered child arc. The program reads the admitted widths and public
slot counts. Padding produces an empty interval.
-/

public section

open Cslib.ForMathlib.Fin

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativeSlotRecord

open Geometry SixPartyLayout WordRAM WordRAM.SelectedFieldScatter

private abbrev lo : Fin 13 → Fin 28 := Fin.castAdd 15
private abbrev hi : Fin 15 → Fin 28 := Fin.natAdd 13
private abbrev kind : Fin 28 := 5
private abbrev owner : Fin 28 := 6
private abbrev col : Fin 28 := 7
private abbrev part : Fin 28 := 8
private abbrev zero : Fin 28 := 12
private abbrev iReg : Fin 28 := 14
private abbrev cReg : Fin 28 := 15
private abbrev sReg : Fin 28 := 18
private abbrev off : Fin 28 := 26
private abbrev len : Fin 28 := 27

/-- The six physical output registers in scratch-record order. -/
@[expose] def output : Fin 6 → Fin 28 := ![5, 6, 7, 8, 26, 27]

private def prep : Code .exact 28 :=
  ram_exact[iReg ← owner; cReg ← col; sReg ← part; zero ← #0]
private def empty : Code .exact 28 := ram_exact[off ← #0; len ← #0]

/-- The same program decodes both parts of the level's dense slot enumeration. -/
def code : Code .exact 28 :=
  .seq (NativeSlotDecode.code.rename lo) (.seq prep
    (.branch (.eq kind zero) (NativeSupplyCut.code.rename hi) empty))

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "M" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "cols" => cutCounts (2 ^ j) out step.layout
local notation "gap" => out - physicalDegree (2 ^ j) out step.layout
local notation "Slot" => step.geometry.PaddedSlot step.layout out

/-- Contents of an arc's record, with a zero-width interval for padding. -/
@[expose] def fields (width : step.geometry.Motif → Supply → ℕ) : Slot → Fin 6 → ℕ
  | .inl ⟨e, m, s⟩ => ![0, (step.motifAt.symm m).val, (supplyOrder.symm e).val,
      s.val, Packing.pieceStart (width m e) (keptCount (2 ^ j) out step.layout e) s.val,
      balancedBlockSize (width m e) _ s]
  | .inr (v, s) => ![1, (compactPosition v).val, 0, s.val, 0, 0]

variable {K : Type*} [CommSemiring K] (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))

/-- The final column counts the bits on this exact edge in the selected numbered network. -/
theorem fields_width (a : Slot) : fields step term.width a 5 =
    (step.outputNumbering.network term.network).width (step.outputNumbering.edges a) := by
  change _ = term.network.width (step.outputNumbering.edges.symm (step.outputNumbering.edges a))
  rw [Equiv.symm_apply_apply]
  rcases a with ⟨e, m, s⟩ | ⟨v, s⟩ <;> rfl

private def prepared (z : Data 28) : Data 28 :=
  let u := (z.set iReg (z.regs owner)).set cReg (z.regs col)
  (u.set sReg (z.regs part)).set zero 0

private theorem prep_exec (w : ℕ) (z : Data 28) : ExecWithin w prep z (prepared z) 4 := by
  obtain ⟨y, run, eq⟩ : ∃ y, ExecWithin w prep z y 4 ∧ y = prepared z := by
    wram_exec [prep, prepared]
    rfl
  exact eq ▸ run

/-- Every scratch row yields its six words and frames the whole input memory. The width
and cut inputs are the physical eight-column width tape and the public layout count table. -/
theorem exec {w wb tb : ℕ} (a : Slot) (x : Data 28) :
    let per := ∑ c, cols c
    let key := (step.slotRow.symm a).val
    let base := tb + step.layout.toNat * 8
    x.regs 0 = key → x.regs 1 = M * per → x.regs 2 = per → x.regs 3 = gap →
    x.regs 4 = base → x.regs 13 = wb → x.regs 16 = tb → x.regs 17 = step.layout.toNat →
    (∀ (i : Fin M) (c : Fin 8), x.mem (wb + (i.val * 8 + c.val)) =
      term.width (step.motifAt i) (supplyOrder c)) →
    (∀ c : Fin 8, x.mem (base + c.val) = cols c) →
    Fits w key → Fits w per → Fits w (base + 8) → Fits w (wb + M * 8) →
    (∀ m e, Fits w (term.width m e)) →
    ∃ y, ExecWithin w code x y 83 ∧ y.mem = x.mem ∧
      ∀ c, y.regs (output c) = fields step term.width a c := by
  intro per key base rowAt limitAt strideAt gapAt baseAt wbAt tbAt layAt rows counts
    keyFit perFit tableFit widthSpace wordFit
  have eight := tableFit.of_le (Nat.le_add_left 8 base)
  have one : Fits w 1 := eight.of_le (by decide : 1 ≤ 8)
  let f := fields step term.width a
  have decoded : ∃ z, ExecWithin w NativeSlotDecode.code (x.comap lo) z 60 ∧ z.mem = x.mem ∧
      z.regs NativeSlotDecode.padding = f 0 ∧ z.regs NativeSlotDecode.owner = f 1 ∧
      z.regs NativeSlotDecode.column = f 2 ∧ z.regs NativeSlotDecode.part = f 3 := by
    rcases a with ⟨e, m, s⟩ | ⟨v, s⟩
    · obtain ⟨c, rfl⟩ := supplyOrder.surjective e
      obtain ⟨i, rfl⟩ := step.motifAt.surjective m
      have pos := step.slotRow_retained i c s
      rw [Packing.offset_id_eq_sum, ← offset_eq] at pos
      change key = i.val * per + bitOffset cols c.val + s.val at pos
      rw [Nat.add_assoc] at pos
      have withinRow := (offset_add_width_le cols c).trans_eq (offset_end cols)
      have positive : 0 < per := lt_of_lt_of_le (Nat.add_pos_right _ s.pos) withinRow
      have ownerFit := keyFit.of_le ((Nat.le_mul_of_pos_right i.val positive).trans
        (pos.symm ▸ Nat.le_add_right _ _))
      obtain ⟨z, run, mem, kd, own, cl, sub⟩ := NativeSlotDecode.retained_exec cols i c s
        (x.comap lo) (rowAt.trans pos) limitAt strideAt baseAt
        (fun a _ => counts a) ownerFit (perFit.of_le (by
          rw [Nat.add_assoc]
          exact (Nat.add_le_add_left s.isLt _).trans withinRow))
        (fun _ => tableFit.of_le (Nat.add_le_add_left c.isLt.le _))
      exact ⟨z, run, mem, kd, by simpa [f, fields] using own,
        by simpa [f, fields] using cl, sub⟩
    · have pos := step.slotRow_padding v s
      change key = M * per + (compactPosition v).val * gap + s.val at pos
      obtain ⟨z, run, mem, kd, own, cl, sub⟩ := NativeSlotDecode.padding_exec
        (compactPosition v).val s (x.comap lo) (rowAt.trans pos) limitAt gapAt
        (keyFit.of_le (by rw [pos, Nat.add_assoc]; exact Nat.le_add_left _ _)) one
      exact ⟨z, run.mono (by decide), mem, kd, own, cl, sub⟩
  obtain ⟨z, scan, ⟨mem, kd, own, cl, sub⟩, frame⟩ :=
    ExecWithin.rename_post (Fin.castAdd_injective 13 15) decoded
  change z.mem = x.mem at mem
  change z.regs owner = f 1 at own
  change z.regs col = f 2 at cl
  let u := prepared z
  rcases a with ⟨e, m, s⟩ | ⟨v, s⟩
  · obtain ⟨c, rfl⟩ := supplyOrder.surjective e
    obtain ⟨i, rfl⟩ := step.motifAt.surjective m
    have I : z.regs owner = i.val := by simpa [f, fields] using own
    have C : z.regs col = c.val := by simpa [f, fields] using cl
    have hit : (Cond.eq kind zero).Holds u := kd
    have rowRoom := widthSpace.of_le (show wb + (i.val * 8 + c.val) ≤ wb + M * 8 by
      omega)
    have countRoom := tableFit.of_le (show tb + (step.layout.toNat * 8 + c.val) ≤ base + 8 by
      unfold base
      omega)
    have atCount := (congrFun mem _).trans (counts c)
    rw [show base + c.val = tb + (step.layout.toNat * 8 + c.val) by rw [← Nat.add_assoc]] at atCount
    have cuts := NativeSupplyCut.exec step N term i c s (u.comap hi)
      ((frame 13 (by decide)).trans wbAt) I C ((frame 16 (by decide)).trans tbAt)
      ((frame 17 (by decide)).trans layAt) sub ((congrFun mem _).trans (rows i c)) atCount
      rowRoom countRoom (wordFit _ _) eight
    obtain ⟨y, run, ⟨same, offEq, widthEq⟩, low⟩ :=
      ExecWithin.rename_post (Fin.natAdd_injective 15 13) cuts
    have both := scan.seq ((prep_exec w z).seq (run.branch_pos (neg := empty) hit))
    refine ⟨y, both.mono (by decide), same.trans mem, ?_⟩
    intro b
    fin_cases b
    · exact (low kind (by decide)).trans kd
    · exact (low owner (by decide)).trans own
    · exact (low col (by decide)).trans cl
    · exact (low part (by decide)).trans sub
    · exact offEq.trans (Packing.pieceStart_eq_sum _ _ s).symm
    · exact widthEq.trans (fields_width step N term _).symm
  · have miss : ¬(Cond.eq kind zero).Holds u := by
      change ¬ z.regs kind = 0
      change z.regs kind = 1 at kd
      omega
    obtain ⟨y, run, same, kept⟩ : ∃ y, ExecWithin w empty u y 2 ∧ y.mem = u.mem ∧
        ∀ b, y.regs (output b) = fields step term.width (.inr (v, s)) b := by
      wram_exec [empty]
      refine ⟨rfl, ?_⟩
      intro b
      fin_cases b <;> first | exact kd | exact own | exact cl | exact sub | rfl
    have both := scan.seq ((prep_exec w z).seq
      (run.branch_neg (pos := NativeSupplyCut.code.rename hi) miss))
    exact ⟨y, both.mono (by decide), same.trans mem, kept⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativeSlotRecord
