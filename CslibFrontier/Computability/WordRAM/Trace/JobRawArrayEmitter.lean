/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobEmission

/-!
# Emitting a span of job bits from consecutive cells

A native loop reads one bit per cell and optionally prefixes each bit with a true tag.
The caller controls the job delimiters.

## Main definitions

* `WordEmitter.stream` selects the raw bits or their tagged form.
* `RawArray.spanCode` is the loop beginning at a specified absolute address.

## Main results

* `WordEmitter.stream_append` splits a stream across consecutive segments.
* `RawArray.emit_span` gives the exact tick count, emitted commands and register frame.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.WordEmitter

/-- The stream before the final terminator, with optional one-bit tags. -/
@[expose] def stream (tagged : Bool) (bits : List Bool) : List Bool :=
  if tagged then bits.flatMap (fun b => [true, b]) else bits

theorem stream_append (tagged : Bool) (xs ys : List Bool) :
    stream tagged (xs ++ ys) = stream tagged xs ++ stream tagged ys := by
  cases tagged <;> simp [stream]

end Cslib.WordRAM.RegisterTrace.Jobs.WordEmitter

namespace Cslib.WordRAM.RegisterTrace.Jobs.RawArray

open WordEmitter

/-- The inner loop on a bank of at least four registers. With tags enabled it emits
one extra instruction for every stored bit. -/
@[expose] def spanCode (extra : ℕ) (tag : Bool) (pc : ℕ) : List (Instruction .exact (extra + 4)) :=
  [.native (.branch (.lt 0 2) (pc + 2)), .native (.jump (pc + 6 + tag.toNat)),
   .native (.op (.load 3 0))] ++ (if tag then [.appendBit 1] else []) ++
  [.appendBit 3, .native (.op (.exactBin .add 0 0 1)), .native (.jump pc)]

/-- Issue a span, optionally tagging each bit, and leave the pointer just past the end. -/
theorem emit_span {extra w pc : ℕ} {p : List (Instruction .exact (extra + 4))}
    (tag : Bool) (placed : Cslib.Program.Contains p pc (spanCode extra tag pc))
    (bits : List Bool) (src : ℕ) (x : Data (extra + 4)) (hs : x.regs 0 = src) (ho : x.regs 1 = 1)
    (he : x.regs 2 = src + bits.length) (fit : Fits w (src + bits.length))
    (hmem : ∀ i : Fin bits.length, x.mem (src + i.val) = bits[i.val].toNat) :
    ∃ y, Emission w p ⟨pc, x⟩ ⟨pc + 6 + tag.toNat, y⟩ ((5 + tag.toNat) * bits.length + 2)
        ((WordEmitter.stream tag bits).map Command.bit) ∧
      y.mem = x.mem ∧ y.regs 0 = src + bits.length ∧
      ∀ i, i ≠ 0 → i ≠ 3 → y.regs i = x.regs i := by
  have atCode (j : Fin (spanCode extra tag pc).length) :
      p[pc + j.val]? = (spanCode extra tag pc)[j.val]? := by
    obtain ⟨pre, post, rfl, hlen⟩ := placed
    rw [List.append_assoc, List.getElem?_append_right (by omega), hlen,
      Nat.add_sub_cancel_left, List.getElem?_append_left j.isLt]
  clear placed
  induction bits generalizing x src with
  | nil =>
    have hb := Emission.branch (w := w) x (.lt 0 2)
      (atCode ⟨0, by cases tag <;> simp [spanCode]⟩)
    have halt := Emission.jump (w := w) x (atCode ⟨1, by cases tag <;> simp [spanCode]⟩)
    have run : Emission w p ⟨pc, x⟩ ⟨pc + 1, x⟩ 1 [] := by simpa [hs, he] using hb
    cases tag <;> exact ⟨x, run.seq halt, rfl, by simpa using hs, fun _ _ _ => rfl⟩
  | cons b bs ih =>
    let a := x.set 3 b.toNat
    let c := a.set 0 (src + 1)
    obtain ⟨h03, h13, h23, h20⟩ :
        (0 : Fin (extra + 4)) ≠ 3 ∧ (1 : Fin (extra + 4)) ≠ 3 ∧
        (2 : Fin (extra + 4)) ≠ 3 ∧ (2 : Fin (extra + 4)) ≠ 0 := by
      simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 3 < extra + 4 by omega),
        Nat.mod_eq_of_lt (show 2 < extra + 4 by omega)]
    have here : x.mem src = b.toNat := by simpa using hmem ⟨0, by simp⟩
    have next : Fits w (src + 1) := fit.of_le (by simp)
    have hb := Emission.branch (w := w) x (.lt 0 2)
      (atCode ⟨0, by cases tag <;> simp [spanCode]⟩)
    have ent : Emission w p ⟨pc, x⟩ ⟨pc + 2, x⟩ 1 [] := by simpa [hs, he] using hb
    have load : Emission w p ⟨pc + 2, x⟩ ⟨pc + 3, a⟩ 1 [] := by
      apply Emission.op (atCode ⟨2, by cases tag <;> simp [spanCode]⟩)
      simp [Op.eval, a, hs, here]
    have send : Emission w p ⟨pc + 3, a⟩ ⟨pc + 4 + tag.toNat, a⟩ (1 + tag.toNat)
        ((WordEmitter.stream tag [b]).map Command.bit) := by
      cases tag with
      | false => exact Emission.bit a 3 b (atCode ⟨3, by simp [spanCode]⟩) (by simp [a])
      | true =>
        have one := Emission.bit (w := w) a 1 true (atCode ⟨3, by simp [spanCode]⟩)
          (by simp [a, h13, ho])
        exact one.seq (Emission.bit a 3 b (atCode ⟨4, by simp [spanCode]⟩) (by simp [a]))
    have add : Emission w p ⟨pc + 4 + tag.toNat, a⟩ ⟨pc + 5 + tag.toNat, c⟩ 1 [] := by
      cases tag
      · apply Emission.op (atCode ⟨4, by simp [spanCode]⟩)
        simp [c, a, h03, h13, hs, ho, Data.put_of_fits next]
      · apply Emission.op (atCode ⟨5, by simp [spanCode]⟩)
        simp [c, a, h03, h13, hs, ho, Data.put_of_fits next]
    have jump : Emission w p ⟨pc + 5 + tag.toNat, c⟩ ⟨pc, c⟩ 1 [] := by
      cases tag
      · exact Emission.jump c (atCode ⟨5, by simp [spanCode]⟩)
      · exact Emission.jump c (atCode ⟨6, by simp [spanCode]⟩)
    obtain ⟨y, tail, hm, h0, hr⟩ := ih (src + 1) c (by simp [c]) (by simp [c, a, h13, ho])
      (by simp [c, a, h20, h23, he]; omega) (fit.of_le (by simp; omega)) (fun i => by
        have at_ := hmem ⟨i.val + 1, by simp⟩
        simpa [c, a, Nat.add_assoc, Nat.add_comm 1 i.val] using at_)
    have frame (i : Fin (extra + 4)) (h0 : i ≠ 0) (h3 : i ≠ 3) : c.regs i = x.regs i := by
      simp [c, a, Data.set_regs, Function.update_of_ne h0, Function.update_of_ne h3]
    have run := ent.seq (load.seq (send.seq (add.seq (jump.seq tail))))
    refine ⟨y, ?_, hm, by simpa [Nat.add_assoc, Nat.add_comm 1] using h0,
      fun i h0 h3 => (hr i h0 h3).trans (frame i h0 h3)⟩
    rw [List.length_cons, show (5 + tag.toNat) * (bs.length + 1) + 2 =
      1 + (1 + (1 + tag.toNat + (1 + (1 + ((5 + tag.toNat) * bs.length + 2))))) by ring]
    rw [← List.singleton_append, WordEmitter.stream_append, List.map_append]
    simpa only [List.nil_append] using run

end Cslib.WordRAM.RegisterTrace.Jobs.RawArray
