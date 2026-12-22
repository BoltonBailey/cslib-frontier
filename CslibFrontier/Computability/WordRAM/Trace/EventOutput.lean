/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.OutputBuses
public import CslibFrontier.Computability.WordRAM.Trace.PublicControl
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# Physical memory and job outputs of one public clock tick

A memory tick emits a write tag, address and word on the raw memory-record bus. A tick with
no memory access reads zero from the reserved address immediately above the native address
range. The three job bits distinguish no command, job start, each Boolean digit and job end.
Inactive predecessor rows use the reserved read and no command.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.EventOutput

open Circuits Circuits.Boolean PublicControl
open OutputBuses
open Turing.MultiTapeTM ComputableInPolyTime

/-- Width of one raw probe including its reserved-address bit and write tag. -/
abbrev probeWidth (w : ℕ) := ((w + 1) + w) + 1

/-- A raw probe followed by three job-command bits. -/
abbrev outputWidth (w : ℕ) := probeWidth w + 3

/-- The probe tag, big-endian address and value, followed by a little-endian command. -/
@[expose] def encoded (w : ℕ) (tag : Bool) (address value command : ℕ) : List Bool :=
  tag :: ((BitString.lowBits (w + 1) address).reverse ++ (BitString.lowBits w value).reverse) ++
    BitString.lowBits 3 command

/-- Format the active action packet's single memory probe and job command. -/
@[expose] def format (w : ℕ) (status : ℕ) (packet : Packet) : List Bool :=
  let mode := if status = 0 then packet.mode else 0
  if mode = 6 then encoded w false (packet.b % 2 ^ w) packet.c 0
  else if mode = 8 then encoded w true (packet.a % 2 ^ w) packet.b 0
  else encoded w false (2 ^ w) 0 (if 9 ≤ mode ∧ mode ≤ 12 then mode - 8 else 0)

/-- Decode the predecessor status and the public action packet and emit one fixed-width row. -/
def runTape (p : ℕ × ℕ) (bits : List Bool) : List Bool :=
  format p.1 (ofBits (bits.take p.2)) (unpack p.1 (bits.drop p.2))

/-- The three command bits of a physical event are the little-endian active job
opcode, or all zero for an event without a command. -/
theorem format_drop_probe (w status : ℕ) (packet : Packet) :
    (format w status packet).drop (probeWidth w) =
      BitString.lowBits 3
        (if status = 0 ∧ 9 ≤ packet.mode ∧ packet.mode ≤ 12 then packet.mode - 8 else 0) := by
  have drop (b : Bool) (a v c : ℕ) :
      (encoded w b a v c).drop (probeWidth w) = BitString.lowBits 3 c := by
    let raw := b :: ((BitString.lowBits (w + 1) a).reverse ++ (BitString.lowBits w v).reverse)
    exact List.drop_left' (by simp [raw, probeWidth] : raw.length = probeWidth w)
  dsimp only [format]
  split_ifs <;> rw [drop] <;> omega

private theorem length_encoded (w : ℕ) (b : Bool) (a v c : ℕ) :
    (encoded w b a v c).length = outputWidth w := by simp [encoded, outputWidth, probeWidth]; omega

private theorem length_runTape (p : ℕ × ℕ) (bits : List Bool) :
    (runTape p bits).length = outputWidth p.1 := by
  simp only [runTape, format, apply_ite List.length, length_encoded, ite_self]

private theorem encoded_uniform {α : Type} {enc : α ↪ List Bool} {w a v c : α → ℕ} {b : α → Bool}
    (hw : ComputableInPolyTime w enc encUnary) (hb : ComputableInPolyTime b enc encBool)
    (ha : ComputableInPolyTime a enc encNat) (hv : ComputableInPolyTime v enc encNat)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun x => encoded (w x) (b x) (a x) (v x) (c x)) enc encBits := by
  unfold encoded
  exact bitsAppend
    (bitsCons hb (bitsAppend (bitsReverse.comp (bitsLow (unary_add' hw (const 1)) ha))
      (bitsReverse.comp (bitsLow hw hv)))) (bitsLow (const 3) hc)

private theorem format_uniform {α : Type} {enc : α ↪ List Bool}
    {w status : α → ℕ} {packet : α → Packet}
    (hw : ComputableInPolyTime w enc encUnary) (hs : ComputableInPolyTime status enc encNat)
    (hm : ComputableInPolyTime (fun x => (packet x).mode) enc encNat)
    (ha : ComputableInPolyTime (fun x => (packet x).a) enc encNat)
    (hb : ComputableInPolyTime (fun x => (packet x).b) enc encNat)
    (hc : ComputableInPolyTime (fun x => (packet x).c) enc encNat) :
    ComputableInPolyTime (fun x => format (w x) (status x) (packet x)) enc encBits := by
  have hmode : ComputableInPolyTime (fun x => if status x = 0 then (packet x).mode else 0)
      enc encNat := ite_decide (by fun_prop) hm (const 0)
  have htop := binary_two_pow.comp hw
  unfold format
  apply ite_decide (by fun_prop)
    (encoded_uniform hw (const false) (binary_mod_two_pow hb hw) hc (const 0))
  apply ite_decide (by fun_prop)
    (encoded_uniform hw (const true) (binary_mod_two_pow ha hw) hb (const 0))
  apply encoded_uniform hw (const false) htop (const 0)
  exact ite_decide (by fun_prop) (binary_sub' hmode (const 8)) (const 0)

/-- The physical single-tick format is a polynomial-time tape transformation. -/
theorem runTape_uniform :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × List Bool => runTape x.1 x.2)
      (encProd (encProd encUnary encUnary) encBits) encBits := by
  let ep := encProd encUnary encUnary
  have hp := fst ep encBits
  have hw := (fst encUnary encUnary).comp hp
  have hk := (snd encUnary encUnary).comp hp
  have hbits := snd ep encBits
  have hpacket := bitsDropWithInput hbits hk
  have hsiz := unary_add' hw (const 1)
  have hargs := bitsDropWithInput hpacket (const 4)
  have htail := bitsDropWithInput hargs hsiz
  exact format_uniform (packet := fun x : (ℕ × ℕ) × List Bool => unpack x.1.1 (x.2.drop x.1.2))
    hw (bitsToNat.comp (bitsTakeWithInput hbits hk))
    (bitsToNat.comp (bitsTakeWithInput hpacket (const 4)))
    (bitsToNat.comp (bitsTakeWithInput hargs hsiz))
    (bitsToNat.comp (bitsTakeWithInput htail hsiz))
    (bitsToNat.comp (bitsDropWithInput htail hsiz))

/-- Polynomial-time uniform circuits for the state-gated output of one tick. -/
structure Family where
  /-- The predecessor status bits followed by the instruction packet are sole inputs. -/
  circuitry : (w k : ℕ) → Circuit signature (k + packetWidth w) (outputWidth w)
  /-- Native generation of the full gate code. Both dimensions use unary. -/
  uniform : ComputableInPolyTime (fun p : ℕ × ℕ => (circuitry p.1 p.2).code)
    (encProd encUnary encUnary) encCode
  /-- Every assignment to these two buses follows the fixed output format. -/
  correct : ∀ w k bits, List.ofFn ((circuitry w k).eval interpretation bits) =
    runTape (w,k) (List.ofFn bits)

/-- The single-tick emitter is realized by a uniform Boolean circuit family. -/
theorem exists_family : Nonempty Family := by
  let e := encProd encUnary encUnary
  let n := fun q : ℕ × ℕ => q.2 + packetWidth q.1
  let m := fun q : ℕ × ℕ => outputWidth q.1
  have hn : ComputableInPolyTime n e encUnary := by unfold n packetWidth; fun_prop
  have hm : ComputableInPolyTime m e encUnary := by unfold m; fun_prop
  obtain ⟨cs, _, hcode, _, hout⟩ := Complexity.CircuitValue.exists_uniformCircuitFamily_exact
    hn hm runTape_uniform (fun q u _ => length_runTape q u)
  refine ⟨⟨fun w k => cs (w,k), hcode, ?_⟩⟩
  intro w k bits
  simpa only [Complexity.evalCircuitOutputs_code] using
    hout (w,k) (List.ofFn bits) List.length_ofFn

/-- The physical emitter reads a predecessor status and decoded packet without a host-side
interpretation of the circuit. -/
theorem eval_family (emit : Family) {w k : ℕ} (st : BitString k)
    (packet : BitString (packetWidth w)) :
    List.ofFn ((emit.circuitry w k).eval interpretation (Fin.append st packet)) =
      format w (BitString.equivFin k st).val (unpack w (List.ofFn packet)) := by
  rw [emit.correct, runTape, List.ofFn_fin_append]
  rw [List.take_left' (by simp : (List.ofFn st).length = k),
    List.drop_left' (by simp : (List.ofFn st).length = k), ofBits_ofFn]

end Cslib.WordRAM.RegisterTrace.Compiler.EventOutput
