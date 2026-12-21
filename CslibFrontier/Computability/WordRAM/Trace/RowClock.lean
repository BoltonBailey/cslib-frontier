/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.RowSignals

/-!
# Chronological checking of physical rows

The padded clock follows compiled execution, rejecting any nonzero slot after termination.
A single comparison width suffices for every slot assignment. The bound allows one
additional unit of program-counter growth per tick.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency

open Circuits Circuits.Boolean BinaryChoice Jobs PublicControl

/-- Select the combined instruction outputs on running rows and canonical padding on terminal
rows. A nonzero terminal slot or an earlier rejection propagates the rejection flag. -/
@[expose] def clockSignals (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w : ℕ) (p : List (Instruction .exact r)) (cur : Option (Result r))
    (slot : Slot w) : Signals r :=
  let pad (mode value : ℕ) : Signals r :=
    ⟨⟨mode, value, 0, 0⟩, ⟨0, fun _ => 0⟩, fun _ => 0, false⟩
  match cur, slot with
  | some (.next s), x => signals family alu w p s x
  | some (.halt v), x => if x = (false, 0) then pad 4 v else pad 0 0
  | some .fault, x => if x = (false, 0) then pad 2 0 else pad 0 0
  | none, _ => pad 0 0

/-- Each physical signal record supplies the compiled successor, including forced terminal
padding and the absorbing rejection flag. -/
theorem clockSignals_successor (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (cur : Option (Result r)) (x : Slot w) :
    (clockSignals family alu w p cur x).successor = cur.bind (fun u => match u with
      | .next s => (compiledEvent family alu w p s x).map Event.next
      | t => if x = (false, 0) then some t else none) := by
  cases cur with
  | none => rfl
  | some u =>
    cases u with
    | next s => exact signals_successor family alu w p s x
    | halt v | fault =>
      by_cases hx : x = (false, 0) <;>
        simp [clockSignals, hx, Signals.successor, Packet.event]

private def Within {r : ℕ} (cur : Option (Result r)) (B : ℕ) : Prop :=
  ∀ c : Column r, c.observe cur ≤ B

private def Small {r : ℕ} (z : Signals r) (B : ℕ) : Prop :=
  z.action.mode ≤ B ∧ z.action.a ≤ B ∧ z.action.b ≤ B ∧ z.action.c ≤ B ∧ z.current.pc ≤ B ∧
    (∀ i, z.current.regs i ≤ B) ∧ ∀ i, z.arithmetic i ≤ B

private theorem cell_le (r mode a b c lane pc old alu fault B : ℕ) (hB : 3 ≤ B)
    (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B) (hp : pc ≤ B) (ho : old ≤ B) (hv : alu ≤ B) :
    cell r mode a b c lane pc old alu fault ≤ B + 1 := by
  unfold cell
  dsimp only
  have hh (p : Prop) [Decidable p] {x y : ℕ} (hx : x ≤ B + 1) (hy : y ≤ B + 1) :
      (if p then x else y) ≤ B + 1 := by split <;> assumption
  repeat' first | apply hh | omega

private theorem small_succ {r B : ℕ} (z : Signals r) (hb : 3 ≤ B) (hz : Small z B) :
    Within z.successor (B + 1) := by
  intro c
  rw [show c.observe z.successor = _ from
    (cell_correct z.action c z.current z.arithmetic z.fault).symm]
  rcases hz with ⟨_, ha, hb', hc, hp, ho, hv⟩
  apply cell_le _ _ _ _ _ _ _ _ _ _ B hb ha hb' hc hp
  · cases c <;> simp [Column.readReg, ho]
  · cases c <;> simp [Column.readReg, hv]

private theorem small_inputs {r B : ℕ} (z : Signals r) (hB : 3 ≤ B) (hr : r + 1 ≤ B)
    (hz : Small z B) (c : Column r) (i : Fin 10) :
    input z.action z.current z.arithmetic z.fault c 0 i ≤ B := by
  rcases hz with ⟨hm, ha, hb, hc, hp, ho, hv⟩
  have hl : c.index ≤ B := by cases c <;> simp only [Column.index] <;> omega
  have hro : c.readReg z.current.regs ≤ B := by cases c <;> simp [Column.readReg, ho]
  have hrv : c.readReg z.arithmetic ≤ B := by cases c <;> simp [Column.readReg, hv]
  have hf : z.fault.toNat ≤ B := (Bool.toNat_le _).trans (by omega)
  fin_cases i <;> simp_all [input]

private theorem small_clock (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (x : Slot w)
    (cur : Option (Result r)) (B : ℕ) (hn : 16 + 2 ^ (w + 1) ≤ B) (h : Within cur B) :
    Small (clockSignals family alu w p cur x) B := by
  have hpos := Nat.two_pow_pos w
  cases cur with
  | none => simp [clockSignals, Small]
  | some u =>
    cases u with
    | halt v =>
      have hv : v ≤ B := h .value
      by_cases hx : x = (false, 0) <;> simp [clockSignals, hx, Small, hv]; omega
    | fault =>
      by_cases hx : x = (false, 0) <;> simp [clockSignals, hx, Small]; omega
    | next s =>
      dsimp only [clockSignals, signals, tap, Small]
      obtain ⟨hm, ha', hb', hc'⟩ := unpack_bounds w (fun i => (joint family alu r w).eval
        interpretation (encodeInputs (decoded w (fields p[s.pc]?)) (stateBus w s) x.1
          ((BitString.equivFin w).symm x.2)) (Fin.castAdd (r * w + 1) i))
      have hw := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ w)
      refine ⟨by omega, by exact ha'.le.trans (by omega), by exact hb'.le.trans (by omega),
        by exact hc'.le.trans (by omega), h .value, fun i => h (.reg i), fun i =>
          ((BitString.equivFin w _).isLt.le.trans hw).trans (by omega)⟩

private theorem trajectory_fits (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t B k : ℕ) (xs : Fin t → Slot w)
    (cur : Option (Result r)) (hn : 16 + 2 ^ (w + 1) + r + 1 ≤ B) (h : Within cur B)
    (hcap : B + t < 2 ^ k) :
    ∀ j, (trajectory (clockSignals family alu w p) t xs cur j).FitsBus k := by
  have hpos := Nat.two_pow_pos w
  induction t generalizing cur B with
  | zero => intro j; exact Fin.elim0 j
  | succ t ih =>
    let z := clockSignals family alu w p cur (xs 0)
    have hz : Small z B := small_clock family alu w p _ _ B (by omega) h
    have hc := small_succ z (by omega : 3 ≤ B) hz
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · change z.FitsBus k
      exact ⟨fun c i => (small_inputs z (by omega) (by omega) hz c i).trans_lt (by omega),
        fun c => (hc c).trans_lt (by omega)⟩
    · simpa only [trajectory, Fin.cons_succ, z] using
        ih (B + 1) (Fin.tail xs) z.successor (by omega) hc (by omega) i

/-- One comparison width for all public choices. Its logarithmic dependence on the clock
covers every PC increment even when a branch jumps to the largest encoded program address. -/
@[expose] def busWidth (r w pc t : ℕ) : ℕ := (16 + 2 ^ (w + 1) + r + 1 + pc + t).log2 + 1

/-- The explicit comparison width works for every tick and all public slot assignments. -/
theorem clock_fits (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r) (xs : Fin t → Slot w)
    (hs : ∀ i, Fits w (s.regs i)) :
    ∀ j, (trajectory (clockSignals family alu w p) t xs (some (.next s)) j).FitsBus
      (busWidth r w s.pc t) := by
  let B := 16 + 2 ^ (w + 1) + r + 1 + s.pc
  apply trajectory_fits family alu w p t B _ xs _ (by dsimp [B]; omega) _
    (show B + t < 2 ^ (busWidth r w s.pc t) from Nat.lt_log2_self)
  intro c
  cases c with
  | status => exact Nat.zero_le _
  | value => exact Nat.le_add_left _ _
  | reg i =>
    have hw := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ w)
    exact ((hs i).le.trans hw).trans (by dsimp [B]; omega)

end Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency
