/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalProbe
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalCommand
import CslibFrontier.Computability.WordRAM.BankConjunction
import CslibFrontier.Computability.WordRAM.RecordScan
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Verifying a complete chronological event

The program formats the packet, scans the tag, address and payload, then
checks the three command bits. The two read-only programs run in disjoint
register banks and combine their verdicts. A single event image supplies
both tests.

## Main results

* `EventReplay.exec` identifies acceptance with equality to the complete
  formatted event, at cost linear in the probe width.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Probe

open PublicControl

namespace Check

private abbrev index : Fin 13 := 0
private abbrev limit : Fin 13 := 1
private abbrev afterAddress : Fin 13 := 2
private abbrev base : Fin 13 := 3
private abbrev isWrite : Fin 13 := 4
private abbrev a : Fin 13 := 5
private abbrev data : Fin 13 := 6
private abbrev zero : Fin 13 := 7
private abbrev one : Fin 13 := 8
private abbrev shift : Fin 13 := 9
private abbrev want : Fin 13 := 10
private abbrev got : Fin 13 := 11

/-- Boolean conjunction over the probe bits read so far. -/
abbrev verdict : Fin 13 := 12

private def digit (stop word : Fin 13) : Code .exact 13 :=
  ram_exact[shift ← stop - one; shift ← shift - index;
    want ← word >>> shift; want ← want &&& one]

private def reference : Code .exact 13 :=
  .branch (.eq index zero) (.op (.copy want isWrite))
    (.branch (.lt index afterAddress) (digit afterAddress a) (digit limit data))

private def body : Code .exact 13 :=
  .seq (ram_exact[got ← base + index; got ← *got]) <|
  .seq reference <|
  .seq (.branch (.eq got want) (.op (.copy verdict verdict)) (.op (.const verdict 0)))
    (.op (.exactBin .add index index one))

/-- The native comparator checks the raw tag, high-bit-first address, and word bits. -/
def code : Code .exact 13 := .loop (.lt index limit) body

/-- Initial image of the bit scanner before it receives the formatted probe. -/
def geometry (w atProbe : ℕ) (mem : ℕ → ℕ) : Data 13 :=
  ⟨![0, EventOutput.probeWidth w, w + 2, atProbe, 0, 0, 0, 0, 1, 0, 0, 0, 1], mem⟩

/-- The physical bit range and independently computed probe words. -/
def initial (w atProbe : ℕ) (tag : Bool) (addr payload : ℕ) (mem : ℕ → ℕ) : Data 13 :=
  (((geometry w atProbe mem).set isWrite tag.toNat).set a addr).set data payload

private def expectedBit (w : ℕ) (tag : Bool) (addr payload i : ℕ) : ℕ :=
  if i = 0 then tag.toNat
  else if i < w + 2 then (addr.testBit (w + 1 - i)).toNat
  else (payload.testBit (w + 1 + w - i)).toNat

private theorem expectedBit_eq (w : ℕ) (tag : Bool) (addr : Fin (2 ^ (w + 1)))
    (payload : Fin (2 ^ w)) (i : Fin (EventOutput.probeWidth w)) :
    expectedBit w tag addr payload i.val = (WordRAM.Probe.probeBits tag addr payload i).toNat := by
  refine Fin.cases ?_ (fun k => Fin.addCases (fun j => ?_) (fun j => ?_) k) i
  · simp only [expectedBit, Fin.val_zero, ↓reduceIte, WordRAM.Probe.probeBits, Fin.cons_zero]
  · simp only [expectedBit, Fin.val_succ, Fin.val_castAdd, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, show j.val + 1 < w + 2 by omega, WordRAM.Probe.probeBits,
      Fin.cons_succ, Fin.append_left, BitString.highBits_apply_testBit addr.isLt, Fin.val_rev]
  · simp only [expectedBit, Fin.val_succ, Fin.val_natAdd, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, show ¬ w + 1 + j.val + 1 < w + 2 by omega, WordRAM.Probe.probeBits,
      Fin.cons_succ, Fin.append_right, BitString.highBits_apply_testBit payload.isLt, Fin.val_rev,
      show w + 1 + w - (w + 1 + j.val + 1) = w - (j.val + 1) by omega]

private def Fixed (w atProbe : ℕ) (tag : Bool) (addr payload : ℕ) (x : Data 13) :=
  ∀ j : Fin 13, 1 ≤ j.val → j.val ≤ 8 →
    x.regs j = (initial w atProbe tag addr payload x.mem).regs j

private theorem frame : ∀ j : Fin 13, 1 ≤ j.val → j.val ≤ 8 → body.Preserves j := by decide

private theorem step {m w atProbe n addr payload : ℕ} {tag : Bool} (x : Data 13)
    (fixed : Fixed w atProbe tag addr payload x) (hx : x.regs index = n)
    (hn : n < EventOutput.probeWidth w) (hr : Fits m (atProbe + EventOutput.probeWidth w))
    (ha : Fits m addr) (hv : Fits m payload) :
    ∃ y, ExecWithin m body x y 14 ∧ y.mem = x.mem ∧ y.regs index = n + 1 ∧
      y.regs verdict = if x.mem (atProbe + n) = expectedBit w tag addr payload n then
        x.regs verdict else 0 := by
  have ⟨aLim, aAft, aBase, aW, aA, aData, aZero, aOne⟩ :
      x.regs limit = EventOutput.probeWidth w ∧ x.regs afterAddress = w + 2 ∧
      x.regs base = atProbe ∧ x.regs isWrite = tag.toNat ∧ x.regs a = addr ∧
      x.regs data = payload ∧ x.regs zero = 0 ∧ x.regs one = 1 :=
    ⟨fixed limit (by decide) (by decide), fixed afterAddress (by decide) (by decide),
      fixed base (by decide) (by decide), fixed isWrite (by decide) (by decide),
      fixed a (by decide) (by decide), fixed data (by decide) (by decide),
      fixed zero (by decide) (by decide), fixed one (by decide) (by decide)⟩
  have width_eq : EventOutput.probeWidth w = w + 1 + w + 1 := rfl
  have _ := Nat.shiftRight_le addr (w + 1 - n)
  have _ := Nat.shiftRight_le payload (w + 1 + w - n)
  have _ := Bool.toNat_le (addr.testBit (w + 1 - n))
  have _ := Bool.toNat_le (payload.testBit (w + 1 + w - n))
  by_cases h0 : n = 0
  · wram_exec [body, reference, show x.regs index = 0 from hx.trans h0, aBase, aW, aZero, aOne] <;>
      wram_simp [expectedBit, h0, Nat.add_zero, hc]
  · by_cases hb : n < w + 2
    · wram_exec [body, reference, digit, hx, aAft, aBase, aA, aZero, aOne, h0, hb,
        show w + 2 - 1 = w + 1 by omega, Nat.shiftRight_and_one] <;>
        wram_simp [expectedBit, h0, hb, hc]
    · wram_exec [body, reference, digit, hx, aLim, aAft, aBase, aData, aZero, aOne, h0,
        hb, Nat.shiftRight_and_one] <;>
        wram_simp [expectedBit, h0, hb, hc]

/-- The scan checks an entire occupied probe field in linear time. It leaves the
packet and every other cell untouched. -/
theorem exec {m w : ℕ} (atProbe : ℕ) (tag : Bool) (addr : Fin (2 ^ (w + 1)))
    (payload : Fin (2 ^ w)) (mem : ℕ → ℕ) (room : Fits m (atProbe + EventOutput.probeWidth w))
    (ha : Fits m addr.val) (hv : Fits m payload.val) :
    ∃ y, ExecWithin m code (initial w atProbe tag addr payload mem) y
        (16 * EventOutput.probeWidth w + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        ∀ i : Fin (EventOutput.probeWidth w),
          mem (atProbe + i.val) = (WordRAM.Probe.probeBits tag addr payload i).toNat) := by
  let accepts (i : Fin (EventOutput.probeWidth w)) :=
    mem (atProbe + i.val) = expectedBit w tag addr payload i.val
  refine (ExecWithin.loop_checkRows (w := m) (ticks := 14) (width := 0) body index limit verdict
    (initial w atProbe tag addr payload mem) 0 (fun _ => Fin.elim0) accepts
    (Fixed w atProbe tag addr payload) (fun _ _ _ => rfl) rfl rfl
    (fun _ h => h limit (by decide) (by decide)) ?_).imp ?_
  · intro i z hi fixed hvFlag frameMem
    have hm : z.mem = mem := funext fun j => frameMem j (by simp)
    obtain ⟨y, he, hy, hc, hb⟩ := step z fixed hi i.isLt room ha hv
    refine ⟨y, he, fun j l u => (he.regs_eq (frame j l u)).trans (fixed j l u),
      hc, ?_, ?_, fun j => j.elim0, fun j _ => congrFun hy j⟩
    · rw [hb]
      split
      · exact hvFlag
      · exact Or.inl rfl
    · rw [hb, hm]
      unfold accepts
      split <;> simp [*]
  · rintro y ⟨run, _, _, hv, hak, _, hm⟩
    exact ⟨run, funext fun j => hm j (by simp), by omega, hak.trans
      ⟨fun h i => (h i).trans (expectedBit_eq w tag addr payload i),
       fun h i => (h i).trans (expectedBit_eq w tag addr payload i).symm⟩⟩

end Check

namespace Verify

private abbrev formatter : Fin 12 → Fin 25 := Fin.castAdd 13
private abbrev scanner : Fin 13 → Fin 25 := Fin.natAdd 12

private def pass : Code .exact 25 :=
  .seq (.op (.copy (scanner Check.isWrite) (formatter writeFlag))) <|
    .seq (.op (.copy (scanner Check.a) (formatter address)))
      (.op (.copy (scanner Check.data) (formatter value)))

/-- Compute the probe and check it against the adjacent raw bit cells. -/
def code : Code .exact 25 := .seq (Probe.code.rename formatter) <|
  .seq pass (Check.code.rename scanner)

/-- The live packet and field address determine the initial registers. -/
def initial (w atProbe status : ℕ) (packet : Packet) (mem : ℕ → ℕ) : Data 25 :=
  (Probe.initial w status packet mem).banks (Check.geometry w atProbe mem).regs

/-- Single verdict of the formatted probe comparison. -/
abbrev verdict : Fin 25 := Fin.natAdd 12 Check.verdict

/-- Formatting and all raw bit comparisons run on one shared dirty memory, in
linear time at the simulated word width. -/
theorem exec {m w : ℕ} (atProbe status : ℕ) (packet : Packet) (mem : ℕ → ℕ)
    (wide : Fits m (2 ^ w)) (room : Fits m (atProbe + EventOutput.probeWidth w)) :
    ∃ y, ExecWithin m code (initial w atProbe status packet mem) y
        (16 * EventOutput.probeWidth w + 15) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        ∀ i : Fin (EventOutput.probeWidth w),
          mem (atProbe + i.val) = (bits w (expected w status packet) i).toNat) := by
  let x := initial w atProbe status packet mem
  let p := expected w status packet
  have hi : formatter.Injective := Fin.castAdd_injective _ _
  have hj : scanner.Injective := Fin.natAdd_injective _ _
  have view : x.comap formatter = Probe.initial w status packet mem :=
    Data.ext (funext fun _ => by simp [x, initial, Data.banks]) rfl
  obtain ⟨a, ha, ham, hbit, ho⟩ :=
    exec_from packet (Probe.initial w status packet mem) (fun _ _ => rfl) wide
  have ⟨hA, hV, hT⟩ : a.regs address = p.address ∧ a.regs value = p.value ∧
      a.regs writeFlag = p.isWrite.toNat := by
    change output a = p at ho
    unfold output at ho
    split_ifs at ho with h <;> rw [← ho] <;>
      exact ⟨rfl, rfl, by
        simp only [WordRAM.Probe.isWrite, Bool.toNat_true, Bool.toNat_false]
        omega⟩
  let b := a.extend formatter x
  let c := ((b.set (scanner Check.isWrite) p.isWrite.toNat).set
    (scanner Check.a) p.address).set (scanner Check.data) p.value
  have runC : ExecWithin m pass b c 3 := by
    apply WP.execWithin
    wram_exec [pass,
      show b.regs (formatter address) = p.address from
        (Data.extend_regs_of_eq hi a x _ _ rfl).trans hA,
      show b.regs (formatter value) = p.value from
        (Data.extend_regs_of_eq hi a x _ _ rfl).trans hV,
      show b.regs (formatter writeFlag) = p.isWrite.toNat from
        (Data.extend_regs_of_eq hi a x _ _ rfl).trans hT]
    rfl
  have readback : c.comap scanner = Check.initial w atProbe p.isWrite p.address p.value mem := by
    simp only [c, Data.comap_set hj, Check.initial]
    congr 3
    exact Data.ext (funext fun j => by
      rw [Data.comap_regs, Data.extend_regs_of_forall_ne a x _ (fun i => Fin.castAdd_ne_natAdd i j)]
      simp only [x, initial, Data.banks, Fin.addCases_right]) ham
  obtain ⟨hAddr, hPayload⟩ : p.address ≤ 2 ^ w ∧ p.value < 2 ^ w :=
    expected_bounds w status packet
  have ha' : p.address < 2 ^ (w + 1) :=
    pow_succ 2 w ▸ hAddr.trans_lt (lt_mul_of_one_lt_right (Nat.two_pow_pos w) Nat.one_lt_two)
  obtain ⟨d, hd, hdm, hdb, hdv⟩ := Check.exec atProbe p.isWrite ⟨p.address, ha'⟩
    ⟨p.value, hPayload⟩ mem room (wide.of_le hAddr) (wide.of_le hPayload.le)
  have hy : (d.extend scanner c).regs verdict = d.regs Check.verdict :=
    Data.extend_regs_of_eq hj d c _ _ rfl
  have he : bits w p = WordRAM.Probe.probeBits p.isWrite ⟨p.address, ha'⟩ ⟨p.value, hPayload⟩ := by
    simp only [bits, Fin.ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hPayload]
  exact ⟨d.extend scanner c,
    (((view.symm ▸ ha).rename hi).seq (runC.seq ((readback.symm ▸ hd).rename hj))).mono (by omega),
    hdm, hy ▸ hdb, by rw [hy, hdv, he]⟩

end Verify

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Probe


public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.EventReplay

open PublicControl

/-- The probe uses a formatter and a bit loop. The command occupies the next three cells. -/
def code : Code .exact 41 :=
  Probe.Verify.code.both Command.code Probe.Verify.verdict Command.verdict

/-- The command register holds the joint verdict after both checks. -/
abbrev verdict : Fin 41 := Fin.natAdd 25 Command.verdict

/-- Initialize both parts of the check from the live status and control packet. -/
@[expose] def initial (w atProbe status : ℕ) (packet : Packet) (mem : ℕ → ℕ) : Data 41 :=
  ((Probe.initial w status packet mem).banks
    ![0, EventOutput.probeWidth w, w + 2, atProbe, 0, 0, 0, 0, 1, 0, 0, 0, 1]).banks
    (Command.initial (atProbe + EventOutput.probeWidth w) status packet.mode mem).regs

/-- Compare the occupied event bits with the entire formatted event. The two banks
read the same memory and do not change it, even if the probe fails. -/
theorem exec {m w : ℕ} (atProbe status : ℕ) (packet : Packet) (mem : ℕ → ℕ)
    (event : BitString (EventOutput.outputWidth w))
    (wide : Fits m (2 ^ w))
    (room : Fits m (atProbe + EventOutput.outputWidth w))
    (image : ∀ i : Fin (EventOutput.outputWidth w), mem (atProbe + i.val) = (event i).toNat) :
    ∃ y, ExecWithin m code (initial w atProbe status packet mem) y
        (16 * EventOutput.probeWidth w + 64) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ List.ofFn event = EventOutput.format w status packet) := by
  have endCmd : Fits m (atProbe + EventOutput.probeWidth w + 3) := by
    rwa [Nat.add_assoc]
  have constants : Fits m 4 := room.of_le (by
    unfold EventOutput.outputWidth EventOutput.probeWidth
    omega)
  obtain ⟨a, ha, hma, hba, hva⟩ :=
    Probe.Verify.exec atProbe status packet mem wide (endCmd.of_le (Nat.le_add_right ..))
  obtain ⟨b, hb, hmb, hbb, hvb⟩ :=
    Command.exec (atProbe + EventOutput.probeWidth w) status packet mem event constants endCmd
      (fun i => by rw [Nat.add_assoc]; exact image (Fin.natAdd _ i))
  obtain ⟨y, hy, hm, hbit, hv⟩ := ha.both hb Probe.Verify.verdict Command.verdict
    (wide.of_le (Nat.two_pow_pos w)) rfl hma hmb hba hbb
  let raw := event ∘ Fin.castAdd 3
  have hPrefix : a.regs Probe.Verify.verdict = 1 ↔
      (List.ofFn event).take (EventOutput.probeWidth w) =
        (EventOutput.format w status packet).take (EventOutput.probeWidth w) := by
    have read (i : Fin (EventOutput.probeWidth w)) : mem (atProbe + i.val) = (raw i).toNat :=
      image (Fin.castAdd 3 i)
    rw [hva, Probe.format_prefix, show (List.ofFn event).take (EventOutput.probeWidth w) =
        List.ofFn raw from List.ext_getElem
          (by simp only [List.length_take, List.length_ofFn, EventOutput.outputWidth,
            Nat.min_eq_left (Nat.le_add_right _ 3)])
          fun i hi _ => by simp only [List.getElem_take, List.getElem_ofFn, raw,
            Function.comp_apply, Fin.castAdd_mk], List.ofFn_inj]
    simp only [read, Bool.toNat_inj, funext_iff]
  refine ⟨y, hy.mono (by omega), hm, hbit, hv.trans ((and_congr hPrefix hvb).trans ?_)⟩
  refine ⟨fun ⟨hp, hc⟩ => ?_, fun h => ⟨congrArg (List.take _) h, congrArg (List.drop _) h⟩⟩
  exact (List.take_append_drop (EventOutput.probeWidth w) (List.ofFn event)).symm.trans
    ((congrArg₂ List.append hp hc).trans (List.take_append_drop ..))

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.EventReplay
