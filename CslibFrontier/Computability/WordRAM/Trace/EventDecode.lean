/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.EventOutput
public import CslibFrontier.Computability.WordRAM.Trace.RecordGeneration
import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
import CslibFrontier.Foundations.Data.List.OfFnPositions
import Mathlib.Tactic.IntervalCases

/-!
# Reading the memory and job fields of a public event row

The initial probe uses a big-endian address and value. The last three wires encode a job
command in little-endian order. A reserved zero read stands for a tick without an access.
The two decoding theorems distinguish inactive rows from valid running packets.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.EventOutput

open BinaryChoice Jobs PublicControl

/-- The probe encoded in the leading wires of a physical event row. -/
@[expose] def readProbe (w : ℕ) (bits : BitString (outputWidth w)) : Probe :=
  Probe.readProbe (w + 1) w (bits ∘ Fin.castAdd 3)

/-- Command numbers one through four start a job, emit a bit, or end the job. -/
@[expose] def command : ℕ → Option Command
  | 1 => some .beginJob
  | 2 => some (.bit false)
  | 3 => some (.bit true)
  | 4 => some .endJob
  | _ => none

/-- Decode the trailing three bits as an optional job command. -/
@[expose] def readCommand (w : ℕ) (bits : BitString (outputWidth w)) : Option Command :=
  command (BitString.equivFin 3 (bits ∘ Fin.natAdd (probeWidth w))).val

/-- The extra address receives a zero read at every slot without a native memory operation. -/
@[expose] def idleProbe (w : ℕ) : Probe := .read (2 ^ w) 0

/-- The high-bit-first wire order reverses the little-endian encoding of a bounded value. -/
theorem highBits_list {w : ℕ} (v : Fin (2 ^ w)) :
    (BitString.lowBits w v.val).reverse = List.ofFn (BitString.highBits w v) := by
  rw [BitString.lowBits_eq_ofFn_equivFin_symm, Cslib.ForMathlib.List.reverse_ofFn]
  congr 1 with i : 1
  rw [BitString.equivFin_symm_apply, BitString.highBits_apply_testBit v.isLt]

private theorem decode_encoded {w : ℕ} (tag : Bool)
    (addr : Fin (2 ^ (w + 1))) (value : Fin (2 ^ w)) (code : Fin (2 ^ 3))
    (bits : BitString (outputWidth w))
    (he : List.ofFn bits = encoded w tag addr value code) :
    readProbe w bits = (if tag then .write addr value else .read addr value) ∧
      readCommand w bits = command code.val := by
  have hx :
      bits = Fin.append (Probe.probeBits tag addr value) ((BitString.equivFin 3).symm code) := by
    apply List.ofFn_inj.mp
    rw [he, List.ofFn_fin_append]
    unfold encoded Probe.probeBits
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, List.ofFn_fin_append,
      ← highBits_list, ← BitString.lowBits_eq_ofFn_equivFin_symm]
  rw [hx]
  simp only [readProbe, readCommand, Function.comp_def, Fin.append_left, Fin.append_right,
    Equiv.apply_symm_apply, Probe.readProbe_probeBits, and_self]

private theorem decode_idle {w code : ℕ} (hc : code < 8) (bits : BitString (outputWidth w))
    (he : List.ofFn bits = encoded w false (2 ^ w) 0 code) :
    readProbe w bits = idleProbe w ∧ readCommand w bits = command code := by
  have ha : 2 ^ w < 2 ^ (w + 1) := by rw [pow_succ]; have := Nat.two_pow_pos w; omega
  simpa only [Bool.false_eq_true, ite_false, idleProbe] using
    decode_encoded false ⟨2 ^ w, ha⟩ ⟨0, Nat.two_pow_pos _⟩ ⟨code, hc⟩ bits he

/-- Any inactive predecessor emits a reserved read and an empty command slot. -/
theorem decode_inactive {w status : ℕ} (packet : Packet) (hs : status ≠ 0)
    (bits : BitString (outputWidth w)) (hb : List.ofFn bits = format w status packet) :
    readProbe w bits = idleProbe w ∧ readCommand w bits = none := by
  have he : List.ofFn bits = encoded w false (2 ^ w) 0 0 := by
    simpa [format, hs] using hb
  exact decode_idle (by decide) bits he

/-- Remove the reserved no-operation probe to read the native access from this event row. -/
@[expose] def readAccess (w : ℕ) (bits : BitString (outputWidth w)) : List Probe :=
  let p := readProbe w bits
  if p.address = 2 ^ w then [] else [p]

/-- Removing the reserved read from one output row yields an empty access list. -/
theorem readAccess_idle {w : ℕ} {bits : BitString (outputWidth w)}
    (h : readProbe w bits = idleProbe w) : readAccess w bits = [] := by
  simp [readAccess, h, idleProbe, Probe.address]

private theorem decode_active_access (tag : Bool) {w a v : ℕ} {bits : BitString (outputWidth w)}
    (h : ∀ p ∈ [if tag then Probe.write a v else Probe.read a v],
      Fits w p.address ∧ Fits w p.value)
    (hb : List.ofFn bits = encoded w tag (a % 2 ^ w) v 0) :
    readAccess w bits = [if tag then .write a v else .read a v] ∧
      (readCommand w bits).toList = [] ∧
      ((readProbe w bits).address = 2 ^ w → readProbe w bits = idleProbe w) := by
  obtain ⟨ha, hv⟩ := h _ (List.mem_singleton_self _)
  have ha' : a < 2 ^ w := by cases tag <;> exact ha
  have hv' : v < 2 ^ w := by cases tag <;> exact hv
  have ha2 : a < 2 ^ (w + 1) := ha'.trans (by rw [pow_succ]; have := Nat.two_pow_pos w; omega)
  rw [Nat.mod_eq_of_lt ha'] at hb
  obtain ⟨hr, hc⟩ := decode_encoded tag ⟨a, ha2⟩ ⟨v, hv'⟩ 0 bits hb
  cases tag <;> simp [readAccess, hr, hc, Probe.address, command, Nat.ne_of_lt ha']

/-- A running packet with a valid bounded event decodes to its native access and command.
A reserved-address read is possible only when the event has no access. -/
theorem decode_active {r w : ℕ} (packet : Packet) (s : Registers r) (arith : Result r)
    (event : Event r) (he : packet.event s arith = some event)
    (hf : ∀ p ∈ event.log, Fits w p.address ∧ Fits w p.value)
    (bits : BitString (outputWidth w)) (hb : List.ofFn bits = format w 0 packet) :
    readAccess w bits = event.log ∧ (readCommand w bits).toList = event.commands ∧
      ((readProbe w bits).address = 2 ^ w → readProbe w bits = idleProbe w) := by
  have idle {i : ℕ} (hi : i < 8) (hb' : List.ofFn bits = encoded w false (2 ^ w) 0 i) :
      readAccess w bits = [] ∧ (readCommand w bits).toList = (command i).toList ∧
        ((readProbe w bits).address = 2 ^ w → readProbe w bits = idleProbe w) := by
    obtain ⟨hp, hc⟩ := decode_idle hi bits hb'
    exact ⟨readAccess_idle hp, congrArg Option.toList hc, fun _ => hp⟩
  rcases packet with ⟨mode, a, b, c⟩
  have hm : mode ≤ 12 := by
    by_contra! h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 13 ≤ mode from h)
    cases he
  interval_cases mode
  all_goals norm_num [Packet.event] at he
  all_goals first | subst event | obtain ⟨_, rfl⟩ := he
  all_goals
    conv at hb => rhs; norm_num [format]
    first
    | exact idle (by decide) hb
    | exact decode_active_access false hf hb
    | exact decode_active_access true hf hb

end Cslib.WordRAM.RegisterTrace.Compiler.EventOutput
