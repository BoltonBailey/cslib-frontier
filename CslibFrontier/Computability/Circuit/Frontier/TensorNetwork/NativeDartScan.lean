/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshGraphWords
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.RecordScan
import CslibFrontier.Computability.WordRAM.ExactNotation

/-!
# Scanning the restored darts of a refresh

The route and width passes share a four-instruction decoder. The body reads a
packed node, a slot and a suffix, then stores one word. `NativeDartScan.exec`
accounts for the traversal and preserves the memory outside the output table.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open WordRAM BitString PortRefresh RotationMap ShrinkVertexStep

namespace NativeDartScan

/-- Split the dense dart index into the numbered node, slot and suffix lane. -/
@[expose] def decode {R : ℕ} (cursor lanes degree scratch slotAt node suffix : Fin R) :
    Code .exact R := ram_exact[
  suffix ← cursor % lanes; scratch ← cursor / lanes;
  slotAt ← scratch % degree; node ← scratch / degree]

/-- Scan the restored darts in their numbered order. A visit after decoding sees the input
tables below `base` and writes the value of the decoded dart. Decoding takes four instructions,
and the loop charges two more per dart. -/
theorem exec {R n p r restored pad w ticks base : ℕ} {D : Type}
    (slots : Slot D pad ≃ Fin restored)
    (cursor stop lanes degree scratch slotAt node suffix : Fin R)
    (body : Code .exact R) (word : Arc (n * 2 ^ p) restored r → ℕ)
    (x : Data R) (stable : Fin R → Prop)
    (init : x.regs cursor = 0 ∧ x.regs stop = n * 2 ^ p * restored * 2 ^ r ∧
      x.regs lanes = 2 ^ r ∧ x.regs degree = restored)
    (distinct : Function.Injective ![cursor, lanes, degree, scratch, slotAt, node, suffix])
    (fixed : stable stop ∧ stable lanes ∧ stable degree)
    (keep : ∀ k, stable k →
      ((decode cursor lanes degree scratch slotAt node suffix).seq body).Preserves k)
    (room : Fits w (base + n * 2 ^ p * restored * 2 ^ r))
    (emit : ∀ (v : Fin n) (port : Fin (2 ^ p)) (s : Slot D pad) (g : BitString r) (a : Data R),
      let dart := restoredDart slots (v, port) g s
      let i := arcNumber _ _ _ dart
      let packed := (finProdFinEquiv (v, port)).val
      let loc := (slots s).val
      let ng := (equivFin r g).val
      a.regs cursor = i.val → a.regs slotAt = loc →
      a.regs node = packed → a.regs suffix = ng →
      (∀ k, stable k → a.regs k = x.regs k) → (∀ addr < base, a.mem addr = x.mem addr) →
      Fits w (base + i.val) → Fits w (i.val + 1) →
      ∃ y, ExecWithin w body a y ticks ∧ y.regs cursor = i.val + 1 ∧
        y.mem = Function.update a.mem (base + i.val) (word dart)) :
    ∃ y, ExecWithin w (.loop (.lt cursor stop)
        (.seq (decode cursor lanes degree scratch slotAt node suffix) body)) x y
        ((ticks + 6) * (n * 2 ^ p * restored * 2 ^ r) + 2) ∧
      (∀ a, y.mem (base + (arcNumber _ _ _ a).val) = word a) ∧
      ∀ a, a < base ∨ base + n * 2 ^ p * restored * 2 ^ r ≤ a → y.mem a = x.mem a := by
  obtain ⟨start, limit, countLanes, degreeEq⟩ := init
  obtain ⟨fixedStop, fixedLanes, fixedDegree⟩ := fixed
  let ordinal := arcNumber (n * 2 ^ p) restored r
  let config (z : Data R) := ∀ k, stable k → z.regs k = x.regs k
  let visit := (decode cursor lanes degree scratch slotAt node suffix).seq body
  have step (z : Data R) (i : Fin (n * 2 ^ p * restored * 2 ^ r)) (ix : z.regs cursor = i.val)
      (cfg : config z) (frame : ∀ addr < base, z.mem addr = x.mem addr) :
      ∃ y, ExecWithin w visit z y (ticks + 4) ∧ y.regs cursor = i.val + 1 ∧ config y ∧
        y.mem = Function.update z.mem (base + i.val) (word (ordinal.symm i)) := by
    obtain ⟨v, port, s, g, self, readNode, readSlot, readSuffix⟩ :=
      exists_restoredDart_decode (n := n) (p := p) (r := r) slots i
    let bank : Fin 7 → Fin R := ![cursor, lanes, degree, scratch, slotAt, node, suffix]
    have inj : Function.Injective bank := distinct
    have idx : z.regs (bank 0) = i.val := ix
    have lanesAt : z.regs (bank 1) = 2 ^ r := (cfg lanes fixedLanes).trans countLanes
    have degreeAt : z.regs (bank 2) = restored := (cfg degree fixedDegree).trans degreeEq
    have fits := room.of_le (i.isLt.le.trans (Nat.le_add_left _ base))
    have qFit := fits.of_le (Nat.div_le_self i.val (2 ^ r))
    have pos := (Nat.two_pow_pos r).ne'
    have outPos := (Nat.zero_lt_of_lt (slots s).isLt).ne'
    obtain ⟨a, dec, amem, aCur, aSlot, aNode, aSuffix⟩ :
        ∃ a, ExecWithin w (decode (bank 0) (bank 1) (bank 2) (bank 3) (bank 4) (bank 5)
          (bank 6)) z a 4 ∧ a.mem = z.mem ∧ a.regs (bank 0) = i.val ∧
          a.regs (bank 4) = (slots s).val ∧ a.regs (bank 5) = (finProdFinEquiv (v, port)).val ∧
          a.regs (bank 6) = (equivFin r g).val := by
      wram_exec [decode, idx, lanesAt, degreeAt, pos, outPos, qFit,
        qFit.of_le (Nat.mod_le _ restored), fits.of_le (Nat.mod_le _ (2 ^ r)),
        qFit.of_le (Nat.div_le_self _ restored)]
      wram_simp [idx]
      exact ⟨readSlot, readNode, readSuffix⟩
    change ExecWithin w (decode cursor lanes degree scratch slotAt node suffix) z a 4 at dec
    have arg : config a := fun k hk => (dec.regs_eq (keep k hk).1).trans (cfg k hk)
    have below (addr : ℕ) (ha : addr < base) : a.mem addr = x.mem addr :=
      (congrFun amem addr).trans (frame addr ha)
    have addrFit := room.of_le (Nat.add_le_add_left i.isLt.le base)
    have stepFit := room.of_le (Nat.succ_le_of_lt (i.isLt.trans_le (Nat.le_add_left _ base)))
    have num := ordinal.symm_apply_eq.mp self
    rw [num] at aCur addrFit stepFit ⊢
    rw [Equiv.symm_apply_apply]
    obtain ⟨y, out, tick, write⟩ :=
      emit v port s g a aCur aSlot aNode aSuffix arg below addrFit stepFit
    let full := dec.seq out
    refine ⟨y, full.mono (Nat.add_comm 4 ticks).le, tick, ?_, ?_⟩
    · exact fun k hk => (full.regs_eq (keep k hk)).trans (cfg k hk)
    · rw [write, amem]
  obtain ⟨y, run, _, _, table, frame⟩ := ExecWithin.loop_scatterWords (ticks := ticks + 4)
    visit cursor stop x base (Equiv.refl _) (fun i => word (ordinal.symm i)) config
    (fun _ _ => rfl) start (fun _ cfg => (cfg stop fixedStop).trans limit) (by
      intro i z ix cfg prior
      obtain ⟨y, run, tick, next, write⟩ := step z i ix cfg (fun k hk => prior k (.inl hk))
      exact ⟨y, run, next, tick, write⟩)
  refine ⟨y, run, ?_, frame⟩
  intro a
  simpa only [Equiv.refl_apply, Equiv.symm_apply_apply] using table (ordinal a)

/-- A bundle occupies consecutive old table cells. All intermediate addresses and the
exclusive end of the bundle fit before the output table. -/
theorem readBundle {n p r w src base : ℕ} {mem mem' : ℕ → ℕ}
    (a : Fin n × Fin (2 ^ p)) (g : BitString r)
    (room : Fits w base) (before : src + n * 2 ^ p * 2 ^ (p + r) ≤ base)
    (below : ∀ i < base, mem' i = mem i) :
    let first := positionWord a g * 2 ^ p
    let addr := src + first
    Fits w ((finProdFinEquiv a).val * 2 ^ r) ∧ Fits w (positionWord a g) ∧
      Fits w first ∧ Fits w addr ∧ Fits w (addr + 2 ^ p) ∧
      ∀ k : Fin (2 ^ p), mem' (addr + k.val) =
        mem (src + (arcNumber _ _ _ (oldDart a g k)).val) := by
  intro first addr
  have idx : positionWord a g < n * 2 ^ p * 2 ^ r := by
    simpa only [positionWord, Nat.mul_comm (2 ^ r)] using
      Nat.mul_add_lt_mul_of_lt_of_lt (finProdFinEquiv a).isLt (equivFin r g).isLt
  have last := Nat.mul_le_mul_right (2 ^ p) (Nat.succ_le_of_lt idx)
  rw [Nat.succ_mul, Nat.mul_assoc (n * 2 ^ p), Nat.mul_comm (2 ^ r) (2 ^ p), ← pow_add] at last
  have bound : addr + 2 ^ p ≤ base :=
    (Nat.add_assoc src first _).le.trans ((Nat.add_le_add_left last src).trans before)
  have endFit := room.of_le bound
  have addrFit := endFit.of_le (Nat.le_add_right addr _)
  have firstFit := addrFit.of_le (Nat.le_add_left first _)
  have rowFit := firstFit.of_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos p))
  refine ⟨rowFit.of_le (Nat.le_add_right ..), rowFit, firstFit, addrFit, endFit, fun k => ?_⟩
  rw [below _ ((Nat.add_lt_add_left k.isLt addr).trans_le bound), oldDart_word]
  exact congrArg mem (Nat.add_assoc ..)

/-- The slot of a local wire differs from the external slot. The port-template lookup and
all its address calculations lie below the output table. -/
theorem readTemplate {D : Type} {d restored pad w src base tag : ℕ} {mem mem' : ℕ → ℕ}
    (slots : Slot D pad ≃ Fin restored) (port : Fin d) (s : D ⊕ Fin pad)
    (room : Fits w base) (before : src + d * restored ≤ base)
    (below : ∀ i < base, mem' i = mem i)
    (entry : mem (src + (port.val * restored + (slots (.inr s)).val)) = tag) :
    let loc := (slots (.inr s)).val
    let off := port.val * restored + loc
    loc ≠ (slots (.inl ())).val ∧ Fits w port.val ∧ Fits w (port.val * restored) ∧
      Fits w off ∧ Fits w (src + off) ∧ mem' (src + off) = tag := by
  intro loc off
  have index : off < d * restored := by
    simpa only [off, loc, Nat.mul_comm restored] using
      Nat.mul_add_lt_mul_of_lt_of_lt port.isLt (slots (.inr s)).isLt
  have small := (Nat.add_lt_add_left index src).trans_le before
  have addrFit := room.of_le small.le
  have offFit := addrFit.of_le (Nat.le_add_left off src)
  have mulFit := offFit.of_le (Nat.le_add_right (port.val * restored) loc)
  refine ⟨fun h => Sum.inr_ne_inl (slots.injective (Fin.ext h)),
    mulFit.of_le (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (slots (.inr s)).isLt)),
    mulFit, offFit, addrFit, (below _ small).trans entry⟩

end NativeDartScan

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
