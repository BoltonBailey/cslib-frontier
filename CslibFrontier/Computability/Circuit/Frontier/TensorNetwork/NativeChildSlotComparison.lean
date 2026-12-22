/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcComparison
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkSlotComparison
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.Fits

/-!
# Fixed native arithmetic for lane-zero child slot keys

Real rows replace the residual suffix of their CD source arc. Padding rows
replace the low suffix of their physical departure position. Both branches
write the same compact key used to number actual binary child slots.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeChildSlotComparison

open WordRAM ShrinkVertexStep Geometry SixPartyLayout

private abbrev kind : Fin 16 := 0
private abbrev source : Fin 16 := 1
private abbrev endpoint : Fin 16 := 2
private abbrev supply : Fin 16 := 3
private abbrev index : Fin 16 := 4
private abbrev lanes : Fin 16 := 5
private abbrev span : Fin 16 := 6
private abbrev high : Fin 16 := 7
private abbrev darts : Fin 16 := 8
private abbrev degree : Fin 16 := 9
private abbrev paddingBase : Fin 16 := 10
private abbrev zero : Fin 16 := 11
private abbrev rest : Fin 16 := 12
private abbrev old : Fin 16 := 13
private abbrev delta : Fin 16 := 14

/-- Register containing the normalized key. -/
abbrev score : Fin 16 := 15

/-- Retained slots have kind zero; padding slots have kind one. -/
def code : Code .exact 16 := ram_exact[
  if kind = zero then [
    rest ← source % span; rest ← rest >>> high; rest ← rest % lanes;
    old ← rest <<< high; delta ← endpoint % lanes; rest ← rest ^^^ delta; rest ← rest <<< high;
    score ← source - old; score ← score + rest; old ← supply * darts; score ← old + score;
    score ← score * degree; score ← score + index
  ] else [
    rest ← source % lanes; delta ← endpoint % lanes; score ← source - rest;
    rest ← rest ^^^ delta; score ← score + rest; score ← score * degree;
    score ← paddingBase + score; score ← score + index
  ]]

/-- Both branches keep the input registers and arithmetic parameters intact. -/
theorem preserves (k : Fin 16) (hk : k.val < 12) : code.Preserves k :=
  Code.preserves_of_writeStart (by decide : 12 ≤ code.writeStart) hk

/-- Interpret the first two physical row kinds with their shared arithmetic parameters. -/
@[expose] def initial (n j r out kindWord src goal column sub : ℕ) (mem : ℕ → ℕ) : Data 16 :=
  ⟨![kindWord, src, goal, column, sub, 2 ^ r, 2 ^ shrinkBits j r, residualStart j,
      arcCount n j r, out, (8 * arcCount n j r) * out, 0, 0, 0, 0, 0], mem⟩

/-- The comparison program can operate inside a larger register bank. -/
@[expose] def Ready (n j r out kindWord src goal column sub : ℕ) (x : Data 16) : Prop :=
  ∀ i : Fin 16, i.val < 12 →
    x.regs i = (initial n j r out kindWord src goal column sub x.mem).regs i

private theorem exec_real {w n j r out arc goal column sub : ℕ} (x : Data 16)
    (ready : Ready n j r out 0 arc goal column sub x)
    (hOut : 0 < out) (hSpan : Fits w (2 ^ shrinkBits j r)) (hArc : Fits w arc)
    (hKey : Fits w (realSlotWord n j r out arc goal column sub)) :
    ∃ y, ExecWithin w code x y 15 ∧ y.mem = x.mem ∧
      y.regs score = realSlotWord n j r out arc goal column sub := by
  have residual := PlacementTable.NativeComparison.replaceResidual_steps arc goal hArc hSpan
  let moved := replaceResidual j r arc goal
  let c := column * arcCount n j r
  have _ : c + moved ≤ (c + moved) * out := Nat.le_mul_of_pos_right _ hOut
  unfold Ready at ready
  dsimp only [realSlotWord] at hKey
  wram_exec [code, ready, initial, Matrix.cons_val,
    kind, source, endpoint, supply, index, lanes, span, high, darts, degree, zero,
    residual, realSlotWord, c, moved]
  exact ⟨rfl, rfl⟩

private theorem exec_padding {w n j r out src goal sub : ℕ} (x : Data 16)
    (ready : Ready n j r out 1 src goal 0 sub x)
    (hOut : 0 < out) (hLanes : Fits w (2 ^ r)) (hSrc : Fits w src)
    (hKey : Fits w (paddingSlotWord n j r out src goal sub)) :
    ∃ y, ExecWithin w code x y 15 ∧ y.mem = x.mem ∧
      y.regs score = paddingSlotWord n j r out src goal sub := by
  let a := src % 2 ^ r
  let t := goal % 2 ^ r
  let moved := src - a + (a ^^^ t)
  let base := 8 * arcCount n j r * out
  have _ := Nat.xor_lt_two_pow (Nat.mod_lt src (Nat.two_pow_pos r))
    (Nat.mod_lt goal (Nat.two_pow_pos r))
  have _ : moved ≤ moved * out := Nat.le_mul_of_pos_right moved hOut
  unfold Ready at ready
  dsimp only [paddingSlotWord] at hKey
  wram_exec (disch := first | decide | fits | omega) [code, ready, initial, Matrix.cons_val,
    kind, source, endpoint, index, lanes, degree, paddingBase, zero, a, t, moved, base,
    paddingSlotWord]
  · exact ⟨rfl, rfl⟩
  · exact Nat.mod_le _ _

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "G" => ShrinkVertexStep.geometry step

/-- The actual retained scratch row uses the original descriptor dart ordinal. -/
theorem exec_retained {w : ℕ} (outgoing : Bool) (e : Supply) (a : (G).Motif)
    (i : Fin (keptCount (2 ^ j) out step.layout e)) (x : Data 16)
    (hKey : Fits w (9 * arcCount n j r * out)) :
    let slot : (G).PaddedSlot step.layout out := .inl ⟨e, a, i⟩
    let src := relativeArcNumber n j r 0 a.val
    Ready n j r out 0 src (step.slotGroup outgoing slot) (supplyOrder.symm e) i.val x →
    ∃ y, ExecWithin w code x y 15 ∧ y.mem = x.mem ∧
      y.regs score = (step.childSlotKey outgoing slot).val := by
  intro slot src ready
  have hOut := (Nat.zero_lt_of_lt i.isLt).trans_le (keptCount_le_out out step.layout e)
  have hArc : Fits w (arcCount n j r) := hKey.of_le <|
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 9)).trans (Nat.le_mul_of_pos_right _ hOut)
  have hSpan : Fits w (2 ^ shrinkBits j r) :=
    hArc.of_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt src.isLt)))
  have exactKey := step.childSlotKey_real outgoing e a i
  change (step.childSlotKey outgoing slot).val =
    realSlotWord n j r out src (step.slotGroup outgoing slot) (supplyOrder.symm e) i.val
      at exactKey
  have keyFits := hKey.of_le ((step.childSlotKey outgoing slot).isLt.le.trans
    (compactCapacity_le n j r out))
  rw [exactKey]
  exact exec_real x ready hOut hSpan (hArc.of_le src.isLt.le) (exactKey ▸ keyFits)

/-- The actual padding scratch row uses its physical departure position. -/
theorem exec_pad {w : ℕ} (outgoing : Bool)
    (a : Position (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r))
    (i : Fin (out - physicalDegree (2 ^ j) out step.layout)) (x : Data 16)
    (hKey : Fits w (9 * arcCount n j r * out)) :
    let slot : (G).PaddedSlot step.layout out := .inr (a, i)
    let src := compactPosition a
    Ready n j r out 1 src (step.slotGroup outgoing slot) 0 i.val x →
    ∃ y, ExecWithin w code x y 15 ∧ y.mem = x.mem ∧
      y.regs score = (step.childSlotKey outgoing slot).val := by
  intro slot src ready
  have hOut := (Nat.zero_lt_of_lt i.isLt).trans_le (Nat.sub_le ..)
  have hPos : Fits w (n * (2 ^ tagBits (2 ^ j) * 2 ^ r)) := hKey.of_le <|
    (Nat.le_mul_of_pos_right _ hOut).trans
      ((Nat.le_add_left ..).trans (compactCapacity_le n j r out))
  have hLanes : Fits w (2 ^ r) := hPos.of_le <|
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt a.1.isLt))
  have exactKey := step.childSlotKey_padding outgoing a i
  change (step.childSlotKey outgoing slot).val =
    paddingSlotWord n j r out src (step.slotGroup outgoing slot) i.val at exactKey
  have keyFits := hKey.of_le ((step.childSlotKey outgoing slot).isLt.le.trans
    (compactCapacity_le n j r out))
  rw [exactKey]
  exact exec_padding x ready hOut hLanes (hPos.of_le src.isLt.le) (exactKey ▸ keyFits)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeChildSlotComparison
