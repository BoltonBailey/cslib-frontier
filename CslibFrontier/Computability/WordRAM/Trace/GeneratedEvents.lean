/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.EventReplay
public import CslibFrontier.Computability.WordRAM.Trace.RowGeneration
public import CslibFrontier.Computability.WordRAM.Trace.PublicRowInputs

/-!
# Reading generated events from public clock outputs

`decode_generated` identifies both chronological lists and shows that every
probe at the reserved address is the designated idle read.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.EventOutput

open Circuits Circuits.Boolean BinaryChoice Jobs RowAdjacency
open PublicWiring PublicBuses OutputBuses PublicControl

/-- Collect the commands emitted by the clock in chronological order. -/
@[expose] def commands {w t : ℕ} (bits : Fin t → BitString (outputWidth w)) : List Command :=
  (List.ofFn fun j => (readCommand w (bits j)).toList).flatten

/-- At most one command is emitted per tick. -/
theorem commands_length {w t : ℕ} (bits : Fin t → BitString (outputWidth w)) :
    (commands bits).length ≤ t := by
  induction t with
  | zero => simp [commands]
  | succ t ih =>
    have hhead : (readCommand w (bits 0)).toList.length ≤ 1 :=
      Option.length_toList_le
    have htail := ih (Fin.tail bits)
    simp only [commands, Fin.tail] at htail
    simp only [commands, List.ofFn_succ, List.flatten_cons, List.length_append]
    omega

/-- Recover accesses and commands from a successful row generation on arbitrary inputs. -/
theorem decode_generated (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r k w t : ℕ} (p : List (Instruction .exact r)) (xs : Fin t → Slot w)
    (start : Row r k) (ys : Fin t → Row r k) (cur : Result r) (z : Generated r)
    (bits : Fin t → BitString (outputWidth w))
    (hstart : readRow start = some cur)
    (hout : ∀ j, List.ofFn (bits j) =
      format w ((previous start ys j) .status).val
        (clockSignals family alu w p (readRow (previous start ys j)) (xs j)).action)
    (hz : generateRows family alu w p t xs cur ys = some z) :
    accesses bits = z.log ∧ commands bits = z.commands ∧
      ∀ j, (readProbe w (bits j)).address = 2 ^ w →
        readProbe w (bits j) = idleProbe w := by
  induction t generalizing start cur z with
  | zero =>
    simp only [generateRows, Option.some.injEq] at hz
    subst z
    simp [accesses, commands]
  | succ t ih =>
    have hhead := hout 0
    rw [show previous start ys 0 = start from by simp [previous], hstart] at hhead
    have htail (j : Fin t) : List.ofFn (Fin.tail bits j) =
        format w ((previous (ys 0) (Fin.tail ys) j) .status).val
          (clockSignals family alu w p (readRow (previous (ys 0) (Fin.tail ys) j))
            (Fin.tail xs j)).action := by
      simpa only [previous_tail, Fin.tail] using hout j.succ
    have append_result (e : Event r) (last : Generated r) (next : Result r)
        (hn : readRow (ys 0) = some next)
        (ht : generateRows family alu w p t (Fin.tail xs) next (Fin.tail ys) = some last)
        (hgen : z = consLog e.commands e.log last)
        (he : readAccess w (bits 0) = e.log ∧
          (readCommand w (bits 0)).toList = e.commands ∧
          ((readProbe w (bits 0)).address = 2 ^ w →
            readProbe w (bits 0) = idleProbe w)) :
        accesses bits = z.log ∧ commands bits = z.commands ∧
          ∀ j, (readProbe w (bits j)).address = 2 ^ w →
            readProbe w (bits j) = idleProbe w := by
      obtain ⟨hlog, hcmd, hpad⟩ := ih (Fin.tail xs) (ys 0) (Fin.tail ys) next last (Fin.tail bits)
        hn htail ht
      refine ⟨?_, ?_, Fin.cases he.2.2 hpad⟩
      · rw [hgen]
        simpa only [accesses, List.ofFn_succ, List.flatten_cons, Function.comp_def,
          consLog, Fin.tail] using congrArg₂ (· ++ ·) he.1 hlog
      · rw [hgen]
        simpa only [commands, List.ofFn_succ, List.flatten_cons, consLog, Fin.tail] using
          congrArg₂ (· ++ ·) he.2.1 hcmd
    cases cur with
    | next s =>
      have hs : (start .status).val = 0 := by
        unfold readRow at hstart
        split at hstart <;> simp_all
      simp only [generateRows, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at hz
      obtain ⟨e, he, nxt, hn, tail, ht, rfl⟩ := hz
      let z' := signals family alu w p s (xs 0)
      have event := (signals_event family alu w p s (xs 0)).trans he
      have bounds : ∀ q ∈ e.log, Fits w q.address ∧ Fits w q.value := by
        simp only [signals, tap, eval_joint, Fin.append_left, family.correct] at event
        exact runTape_log_bound _ _ _ _ _ event
      have hc := decode_active z'.action z'.current
        (if z'.fault then .fault else .next ⟨z'.current.pc + 1, z'.arithmetic⟩)
        e event bounds (bits 0)
        (by simpa only [hs, clockSignals] using hhead)
      exact append_result e tail nxt hn ht rfl hc
    | halt v | fault =>
      have hs : (start .status).val ≠ 0 := fun h => by simp [readRow, h] at hstart
      by_cases hslot : xs 0 = (false, 0)
      · simp only [generateRows, hslot, ite_true, Option.bind_eq_some_iff] at hz
        obtain ⟨nxt, hn, hz⟩ := hz
        have hd := decode_inactive _ hs (bits 0) hhead
        exact append_result ⟨nxt, [], []⟩ z nxt hn hz rfl
          ⟨readAccess_idle hd.1, hd.2.symm ▸ rfl, fun _ => hd.1⟩
      · simp [generateRows, hslot] at hz

end Cslib.WordRAM.RegisterTrace.Compiler.EventOutput
