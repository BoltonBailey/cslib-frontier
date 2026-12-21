/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.RowClock

/-!
# Reconstructing native execution from checked rows

Read the guessed states in clock order to recover the final result and native events.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency

open Circuits Circuits.Boolean BinaryChoice Jobs PublicControl

/-- Generate probes and job commands from the guessed chronological register states.
The following tick reads the decoded guess, including the final claimed result. -/
@[expose] def generateRows (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r k : ℕ}
    (w : ℕ) (p : List (Instruction .exact r)) :
    (t : ℕ) → (Fin t → Slot w) → Result r → (Fin t → Column r → Fin (2 ^ k)) → Option (Generated r)
  | 0, _, u, _ => some ⟨⟨u, []⟩, []⟩
  | t + 1, xs, .next s, ys => do
    let e ← compiledEvent family alu w p s (xs 0)
    let next ← readRow (ys 0)
    (generateRows family alu w p t (Fin.tail xs) next (Fin.tail ys)).map (consLog e.commands e.log)
  | t + 1, xs, _, ys => if xs 0 = (false, 0) then (readRow (ys 0)).bind
      (fun next => generateRows family alu w p t (Fin.tail xs) next (Fin.tail ys)) else none

/-- The terminal row is the last guess, or the original row at clock zero. -/
@[expose] def terminalRow {r k t : ℕ} (start : Column r → Fin (2 ^ k))
    (ys : Fin t → Column r → Fin (2 ^ k)) : Column r → Fin (2 ^ k) :=
  Fin.cons (α := fun _ => (Column r → Fin (2 ^ k))) start ys (Fin.last t)

private theorem terminalRow_succ {r k t : ℕ} (start : Column r → Fin (2 ^ k))
    (ys : Fin (t + 1) → Column r → Fin (2 ^ k)) :
    terminalRow start ys = terminalRow (ys 0) (Fin.tail ys) := by
  unfold terminalRow
  rw [Fin.cons_self_tail]
  rfl

/-- For checked chronological rows, the last physical row decodes to the generated path result.
If a tick rejects, the rejection persists through the terminal row. -/
theorem generateRows_terminal (cmp : Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r k : ℕ} (w : ℕ) (p : List (Instruction .exact r))
    (t : ℕ) (xs : Fin t → Slot w) (start : Column r → Fin (2 ^ k))
    (ys : Fin t → Column r → Fin (2 ^ k))
    (hf : ∀ i, (trajectory (clockSignals family alu w p) t xs (readRow start) i).FitsBus k)
    (hc : ChecksPath cmp (clockSignals family alu w p) t xs (readRow start) ys) :
    ((readRow start).bind (fun cur => generateRows family alu w p t xs cur ys)).map
      (fun z => z.result) = readRow (terminalRow start ys) := by
  induction t generalizing start with
  | zero => cases h : readRow start <;> simp [generateRows, terminalRow, h]
  | succ t ih =>
    let z := clockSignals family alu w p (readRow start) (xs 0)
    have he := (checks_iff cmp k z (hf 0) (ys 0)).1 hc.1
    have hn : readRow (ys 0) = z.successor := he ▸ read_computed z (hf 0).2
    have ht : ∀ i, (trajectory (clockSignals family alu w p) t (Fin.tail xs)
        (readRow (ys 0)) i).FitsBus k := by
      intro i
      simpa only [trajectory, Fin.cons_succ, hn, z] using hf i.succ
    rw [terminalRow_succ, ← ih (Fin.tail xs) (ys 0) (Fin.tail ys) ht hc.2]
    change readRow (ys 0) = (clockSignals family alu w p (readRow start) (xs 0)).successor at hn
    rw [clockSignals_successor] at hn
    cases hs : readRow start with
    | none =>
      simp only [hs, Option.bind_none] at hn
      simp [hn]
    | some cur =>
      cases cur with
      | next s =>
        cases e : compiledEvent family alu w p s (xs 0) <;>
          simp only [hs, Option.bind_some, e, Option.map_none, Option.map_some] at hn <;>
          simp [generateRows, e, hn, consLog, Option.map_map, Function.comp_def]
      | halt v | fault =>
        by_cases h : xs 0 = (false, 0) <;>
          simp only [hs, Option.bind_some, h, ↓reduceIte] at hn <;>
          simp [generateRows, h, hn]

/-- On a checked path with fitting signals, reading the guesses produces the compiled trace. -/
theorem generateRows_eq (cmp : Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r k : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ)
    (xs : Fin t → Slot w) (cur : Result r) (ys : Fin t → Column r → Fin (2 ^ k))
    (hf : ∀ i, (trajectory (clockSignals family alu w p) t xs (some cur) i).FitsBus k)
    (hy : ChecksPath cmp (clockSignals family alu w p) t xs (some cur) ys) :
    generateRows family alu w p t xs cur ys =
      generateWith w (compiledEvent family alu w p) t xs cur := by
  induction t generalizing cur with
  | zero => rfl
  | succ t ih =>
    let z := clockSignals family alu w p (some cur) (xs 0)
    have hnext : readRow (ys 0) = z.successor :=
      (checks_iff cmp k z (hf 0) _).mp hy.1 ▸ read_computed z (hf 0).2
    have htail {u : Result r} (hu : z.successor = some u) :
        generateRows family alu w p t (Fin.tail xs) u (Fin.tail ys) =
        generateWith w (compiledEvent family alu w p) t (Fin.tail xs) u :=
      ih (Fin.tail xs) u (Fin.tail ys)
        (fun j => by simpa only [trajectory, Fin.cons_succ, z, hu] using hf j.succ)
        (by simpa only [hnext, hu] using hy.2)
    have hsucc : z.successor = _ := clockSignals_successor family alu w p (some cur) (xs 0)
    cases cur with
    | next s =>
      cases he : compiledEvent family alu w p s (xs 0) with
      | none => simp [generateRows, generateWith, he]
      | some e =>
        have hz : z.successor = some e.next := by simp [hsucc, he]
        simp [generateRows, generateWith, he, hnext.trans hz, htail hz]
    | halt v | fault =>
      by_cases hx : xs 0 = (false, 0)
      · simp only [Option.bind_some, ite_eq_left hx] at hsucc
        simp [generateRows, generateWith, hx, hnext.trans hsucc, htail hsucc]
      · simp [generateRows, generateWith, hx]

/-- Checked rows at the common bus width generate exactly the native events and probes. -/
theorem generateRows_eq_generate (cmp : Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w : ℕ) (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧ Fits w f.third)
    (t : ℕ) (xs : Fin t → Slot w) (s : Registers r)
    (ys : Fin t → Column r → Fin (2 ^ busWidth r w s.pc t)) (hs : ∀ i, Fits w (s.regs i))
    (hc : ChecksPath cmp (clockSignals family alu w p) t xs (some (.next s)) ys) :
    generateRows family alu w p t xs (.next s) ys = generate w p t xs (.next s) := by
  have hfit := clock_fits family alu w p t s xs hs
  rw [generateRows_eq cmp family alu w p t xs (.next s) ys hfit hc,
    generateWith_eq w p _ (fun st x h => compiledEvent_eq family alu w p st x h
      (hp st.pc).1 (hp st.pc).2.1 (hp st.pc).2.2) t xs s hs]

end Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency
