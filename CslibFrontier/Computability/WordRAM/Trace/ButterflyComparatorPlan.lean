/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorAddress
import CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorArguments
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalRead
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.FinCases

/-!
# Prepare a comparator from a layer-major row index

## Main definitions

* `initial` installs geometry and physical buffer addresses.
* `code` locates the row, reads the schedule and computes three word addresses.
* `Args` specifies those words, their suffixes and the ordered key inputs.

## Main results

* `exec` leaves the geometry, row counter and running verdict available for the next call.
* `Bounds.rows` derives the counter bound from physical buffer space.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.ComparatorPlan

open Layers BitonicSort ComparatorArguments

/-- Scalar index through the layer-major comparator rectangle. -/
abbrev cursor : Fin 39 := 0
/-- Number of layer and offset positions. -/
abbrev limit : Fin 39 := 1
private abbrev size : Fin 39 := 2
private abbrev depth : Fin 39 := 3
private abbrev lowWidth : Fin 39 := 4
private abbrev laneBase : Fin 39 := 5
private abbrev wordWidth : Fin 39 := 6
/-- Width of each stationary prefix. -/
abbrev chronWidth : Fin 39 := 7
/-- Width of the sorter suffix. -/
abbrev suffixWidth : Fin 39 := 8
/-- Width of the address and timestamp key. -/
abbrev keyWidth : Fin 39 := 9
/-- Constant one. -/
abbrev one : Fin 39 := 10
/-- Constant zero. -/
abbrev zero : Fin 39 := 11
private abbrev outStay : Fin 39 := 12
private abbrev outFlip : Fin 39 := 13
private abbrev inStay : Fin 39 := 14
private abbrev inFlip : Fin 39 := 15
private abbrev outShift : Fin 39 := 16
private abbrev inShift : Fin 39 := 17
/-- Outer Boolean verdict, left unchanged by the row preparation. -/
abbrev verdict : Fin 39 := 18
private abbrev atLayer : Fin 39 := 19
private abbrev atOffset : Fin 39 := 20
private abbrev absolute : Fin 39 := 21
private abbrev nextLayer : Fin 39 := 22
/-- Current outgoing full word address. -/
abbrev own : Fin 39 := 31
/-- Incoming partner full word address. -/
abbrev peer : Fin 39 := 32
/-- Next outgoing full word address. -/
abbrev destination : Fin 39 := 33
/-- Current outgoing sorter suffix address. -/
abbrev ownSuffix : Fin 39 := 34
/-- Incoming partner sorter suffix address. -/
abbrev peerSuffix : Fin 39 := 35
/-- Next outgoing sorter suffix address. -/
abbrev destSuffix : Fin 39 := 36
/-- Address of the upper word's key. -/
abbrev firstKey : Fin 39 := 37
/-- Address of the lower word's key. -/
abbrev secondKey : Fin 39 := 38

private def metadata : Fin 15 → Fin 39 :=
  ![atLayer, depth, lowWidth, absolute, atOffset, one, zero, 23, 24, 25, 26, 27, 28, 29, 30]

/-- Live-stage flag. -/
abbrev active : Fin 39 := 26
private abbrev upper : Fin 39 := 27
/-- Ascending direction flag. -/
abbrev ascending : Fin 39 := 28
private abbrev partner : Fin 39 := 29

private inductive Port
  | own | peer | destination

private def address (kind : Port) : Fin 12 → Fin 39 :=
  let incoming : Bool := match kind with | .peer => true | _ => false
  let time := match kind with | .destination => nextLayer | _ => atLayer
  let addr := match kind with | .own => own | .peer => peer | .destination => destination
  ![depth, size, if incoming then inShift else outShift, time,
    if incoming then partner else atOffset, wordWidth,
    if incoming then inStay else outStay, if incoming then inFlip else outFlip,
    23, 24, 25, addr]

private def locate : Code .exact 39 :=
  ram_exact[atLayer ← cursor / size; atOffset ← cursor % size;
    absolute ← laneBase + atOffset; nextLayer ← atLayer + one]

private def finish : Code .exact 39 :=
  .seq (ram_exact[ownSuffix ← own + chronWidth; peerSuffix ← peer + chronWidth;
    destSuffix ← destination + chronWidth]) <|
  .branch (.eq upper zero)
    (ram_exact[firstKey ← peerSuffix; secondKey ← ownSuffix])
    (ram_exact[firstKey ← ownSuffix; secondKey ← peerSuffix])

/-- The complete row preparation, including the address of the next output layer. -/
def code : Code .exact 39 :=
  .seq locate <| .seq (ComparatorArguments.code.rename metadata) <|
  .seq (Address.code.rename (address .own)) <|
  .seq (Address.code.rename (address .peer)) <|
  .seq (Address.code.rename (address .destination)) finish

open Clock

/-- Fixed geometry and zero scratch for the scalar comparator cursor. -/
@[expose] def initial {h : ℕ} (v : Position h) (low r k w base index : ℕ)
    (ok : Bool) (mem : ℕ → ℕ) : Data 39 :=
  let W := tickWidth r k w + memoryWidth h low w
  let P := RelayScan.physical v.1 low W base
  ⟨![index, (h + low) * (h + low) * 2 ^ low, 2 ^ low, h + low, low, v.2.val * 2 ^ low,
    W, tickWidth r k w, memoryWidth h low w, w + 1 + (h + low), 1, 0,
    P.outBase false, P.outBase true, P.incBase false, P.incBase true,
    v.1.val + low, ((finRotate _).symm v.1).val + low, ok.toNat, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩

/-- A reusable row-call frame. Scratch and the memory outside the port image are unrestricted. -/
@[expose] def Ready {h : ℕ} (v : Position h) (low r k w base : ℕ) (x : Data 39) : Prop :=
  ∀ j : Fin 39, 1 ≤ j.val → j.val ≤ 17 →
    x.regs j = (initial v low r k w base 0 true x.mem).regs j

private theorem arg {h low r k w base : ℕ} {v : Position h} {x : Data 39}
    (H : Ready v low r k w base x) (j : Fin 39)
    (h₁ : 1 ≤ j.val := by decide) (h₂ : j.val ≤ 17 := by decide) :
    x.regs j = (initial v low r k w base 0 true x.mem).regs j := H j h₁ h₂

/-- The register bounding and bit geometry needed by the plan. -/
structure Bounds (h low r k w base m : ℕ) : Prop where
  /-- The row index needs at most the available word width. -/
  time : h + low ≤ m
  /-- All four physical port buffers and the direction arithmetic fit. -/
  memory : Fits m (base + 4 * ((SlotDirection.cells h low + h) *
    (tickWidth r k w + memoryWidth h low w)) + 2 * (h + low))

-- The row index can use the entire word even with all four buffers allocated.
example : Bounds 20 0 0 0 0 0 20 := by
  constructor <;> decide

/-- The ordinary packet bound also covers the flattened comparator counter. -/
theorem Bounds.rows {h low r k w base m : ℕ} (B : Bounds h low r k w base m) :
    Fits m ((h + low) * (h + low) * 2 ^ low) := by
  have hCount : (h + low) * (h + low) * 2 ^ low ≤
      (SlotDirection.cells h low + h) * (tickWidth r k w + memoryWidth h low w) :=
    ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_add_right ..)).trans
      (Nat.le_mul_of_pos_right _ (by
        unfold tickWidth EventOutput.outputWidth EventOutput.probeWidth
        omega))
  exact B.memory.of_le (hCount.trans (by omega))

private theorem Bounds.layer {h low r k w base m : ℕ} (B : Bounds h low r k w base m) :
    Fits m ((h + low) * (h + low)) :=
  B.rows.of_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos low))

private theorem locate_exec {h low r k w base m : ℕ} {v : Position h} (x : Data 39)
    (H : Ready v low r k w base x) (B : Bounds h low r k w base m)
    (t : Fin ((h + low) * (h + low))) (o : Offset low)
    (ht : x.regs cursor / 2 ^ low = t.val) (ho : x.regs cursor % 2 ^ low = o.val) :
    ∃ y, ExecWithin m locate x y 4 ∧ y.mem = x.mem ∧
      y.regs atLayer = t.val ∧ y.regs atOffset = o.val ∧
      y.regs absolute = (Batcher.row v.2 o).val ∧ y.regs nextLayer = t.succ.val := by
  have hRow : (Batcher.row v.2 o).val = v.2.val * 2 ^ low + o.val := by
    change o.val + 2 ^ low * v.2.val = _
    rw [Nat.mul_comm (2 ^ low), Nat.add_comm]
  have hTime : Fits m (v.2.val * 2 ^ low + o.val) := by
    rw [← hRow]
    exact (Batcher.row v.2 o).isLt.trans_le (Nat.pow_le_pow_right (by decide) B.time)
  have hOffset := hTime.of_le (Nat.le_add_left o.val _)
  have rSize : x.regs size = 2 ^ low := arg H size
  have rLane : x.regs laneBase = v.2.val * 2 ^ low := arg H laneBase
  have rOne : x.regs one = 1 := arg H one
  apply WP.exists_execWithin
  wram_exec [locate, rSize, rLane, rOne, ht, ho, Nat.two_pow_pos low, hTime,
    B.layer.of_le t.isLt.le, B.layer.of_le t.isLt, hOffset]
  wram_simp [hRow, Fin.val_succ]

private theorem metadata_exec {h low r k w base m : ℕ} {v : Position h} (x : Data 39)
    (H : Ready v low r k w base x) (B : Bounds h low r k w base m)
    (t : Fin ((h + low) * (h + low))) (o : Offset low)
    (ht : x.regs atLayer = t.val) (ho : x.regs atOffset = o.val)
    (hi : x.regs absolute = (Batcher.row v.2 o).val) :
    let d := h + low
    let s := t.val / d
    let j := t.val % d
    let e := s - j
    let P := physicalSchedule h low r k w
    ∃ y, ExecWithin m (ComparatorArguments.code.rename metadata) x y 20 ∧ y.mem = x.mem ∧
      y.regs active = (decide (j ≤ s ∧ s < d)).toNat ∧
      y.regs upper = ((Batcher.row v.2 o).val.testBit e).toNat ∧
      y.regs ascending = (dirFn d true (s + 1) (BitonicSort.low e (Batcher.row v.2 o).val)).toNat ∧
      y.regs partner = (P.offset t o).val := by
  intro d s j e P
  have args : ComparatorArguments.Args d low (Batcher.row v.2 o).val t.val o.val
      (x.comap metadata) := fun q hq => by
    obtain ⟨q', rfl⟩ : ∃ q' : Fin 7, q = Fin.castAdd 8 q' := ⟨⟨q.val, by omega⟩, Fin.ext rfl⟩
    fin_cases q' <;> first | exact ht | exact ho | exact hi | exact arg H _
  apply WP.exists_execWithin
  wram_call (ComparatorArguments.exec_from t (Batcher.row v.2 o) o
      (x.comap metadata) args B.time ((Nat.le_add_left ..).trans B.time))
    renamed (by decide) with b ⟨⟨hm, ha, hh, hu, hp⟩, _⟩
  exact ⟨le_rfl, hm, ha, hh, hu, hp⟩

private def sideCursor {h : ℕ} (v : Position h) (kind : Port) : Fin h :=
  match kind with | .peer => (finRotate _).symm v.1 | _ => v.1

private def sideBase (P : RelayScan.Layout) (kind : Port) : Bool → ℕ :=
  match kind with | .peer => P.incBase | _ => P.outBase

private def sideLayer {d : ℕ} (t : Fin (d * d)) (kind : Port) : Fin (d * d + 1) :=
  match kind with | .destination => t.succ | _ => t.castSucc

private noncomputable def sideOffset {h low r k w : ℕ} (t : Fin ((h + low) * (h + low)))
    (o : Offset low) (kind : Port) : Offset low :=
  match kind with | .peer => (physicalSchedule h low r k w).offset t o | _ => o

private def sideResult (kind : Port) : Fin 39 :=
  match kind with | .own => own | .peer => peer | .destination => destination

private theorem address_exec {h low r k w base m : ℕ} {v : Position h} (x : Data 39)
    (H : Ready v low r k w base x) (B : Bounds h low r k w base m)
    (t : Fin ((h + low) * (h + low))) (o : Offset low) (kind : Port)
    (ht : x.regs atLayer = t.val) (ho : x.regs atOffset = o.val)
    (hn : x.regs nextLayer = t.succ.val)
    (hmate : x.regs partner = ((physicalSchedule h low r k w).offset t o).val) :
    let p := physicalSchedule h low r k w
    let W := tickWidth r k w + memoryWidth h low w
    let P := RelayScan.physical v.1 low W base
    let c := sideCursor v kind
    let src := sideBase P kind
    let l := sideLayer t kind
    let i := sideOffset (r := r) (k := k) (w := w) t o kind
    ∃ y, ExecWithin m (Address.code.rename (address kind)) x y 14 ∧ y.mem = x.mem ∧
      y.regs (sideResult kind) = BucketCompare.wordBase p c src l i ∧
      Fits m (y.regs (sideResult kind) + W) := by
  intro p W P c src l i
  have hd : 0 < h + low := (Nat.zero_lt_of_lt v.1.isLt).trans_le (Nat.le_add_right ..)
  have hW : 0 < W := by
    simp only [W, tickWidth, EventOutput.outputWidth, EventOutput.probeWidth]
    omega
  have hShift := B.memory.of_le (by have := c.isLt; omega :
    h + low + (c.val + low) ≤ base + 4 * P.slots + 2 * (h + low))
  have hStamp : (l.val * 2 ^ low + i.val) * W + W ≤ P.slots := by
    rw [← Nat.succ_mul]
    refine Nat.mul_le_mul_right _ ?_
    have hf : l.val * 2 ^ low + i.val < SlotDirection.cells h low :=
      (Nat.add_lt_add_left i.isLt _).trans_le
        ((Nat.succ_mul ..).symm ▸ Nat.mul_le_mul_right _ l.isLt)
    omega
  have portFit (b : Bool) : src b + P.slots ≤ base + 4 * P.slots + 2 * (h + low) := by
    cases kind <;> cases b <;> dsimp [src, sideBase, P, RelayScan.physical] <;> omega
  have hEnd (b : Bool) : Fits m (src b + ((l.val * 2 ^ low + i.val) * W + W)) :=
    B.memory.of_le ((Nat.add_le_add_left hStamp _).trans (portFit b))
  have aArgs : Address.Args (h + low) low c.val l.val i.val W src (x.comap (address kind)) :=
    fun q hq => by
      obtain ⟨q', rfl⟩ : ∃ q' : Fin 8, q = Fin.castAdd 4 q' := ⟨⟨q.val, by omega⟩, Fin.ext rfl⟩
      fin_cases q' <;> cases kind <;>
        first | exact ht | exact hn | exact ho | exact hmate | exact arg H _
  apply WP.exists_execWithin
  wram_call (Address.exec_from src (x.comap (address kind)) aArgs hd hW
      (hShift.of_le (Nat.add_le_add_right (Nat.mod_lt _ hd).le _))
      (fun b => (hEnd b).of_le (by omega)))
    renamed (by cases kind <;> decide) with y ⟨⟨hm, hr⟩, _⟩
  have hRes : y.regs (sideResult kind) = Address.word (h + low) low c.val l.val i.val W src := by
    cases kind <;> exact hr
  refine ⟨le_rfl, hm, hRes.trans (Address.word_eq
    (Memory.sortKey (h + low) (w + 1) w) c src l i), ?_⟩
  rw [hRes, Address.word, Nat.add_assoc]
  exact hEnd _

/-- Per-row initialized geometry and comparator selection, extracted from the actual ports. -/
structure Args {h : ℕ} (v : Position h) (low r k w base : ℕ)
    (t : Fin ((h + low) * (h + low))) (o : Offset low) (y : Data 39) : Prop where
  /-- The current outgoing word in the schedule. -/
  own : y.regs ComparatorPlan.own =
    let p := physicalSchedule h low r k w
    let P := RelayScan.physical v.1 low (tickWidth r k w + memoryWidth h low w) base
    BucketCompare.wordBase p v.1 P.outBase t.castSucc o
  /-- The incoming word comes from the real partner offset. -/
  peer : y.regs ComparatorPlan.peer =
    let p := physicalSchedule h low r k w
    let P := RelayScan.physical v.1 low (tickWidth r k w + memoryWidth h low w) base
    BucketCompare.wordBase p ((finRotate _).symm v.1) P.incBase t.castSucc (p.offset t o)
  /-- The next emitted word. -/
  destination : y.regs ComparatorPlan.destination =
    let p := physicalSchedule h low r k w
    let P := RelayScan.physical v.1 low (tickWidth r k w + memoryWidth h low w) base
    BucketCompare.wordBase p v.1 P.outBase t.succ o
  /-- The three suffix bases follow the stationary field. -/
  ownSuffix : y.regs ComparatorPlan.ownSuffix = y.regs ComparatorPlan.own + tickWidth r k w
  /-- The incoming suffix follows its own stationary field. -/
  peerSuffix : y.regs ComparatorPlan.peerSuffix = y.regs ComparatorPlan.peer + tickWidth r k w
  /-- The destination suffix follows the stationary field. -/
  destSuffix : y.regs ComparatorPlan.destSuffix =
    y.regs ComparatorPlan.destination + tickWidth r k w
  /-- The upper key is the first comparison operand. -/
  firstKey : y.regs ComparatorPlan.firstKey =
    if (Batcher.row v.2 o).val.testBit (t.val / (h + low) - t.val % (h + low)) then
      y.regs ComparatorPlan.ownSuffix else y.regs ComparatorPlan.peerSuffix
  /-- The lower key is the second comparison operand. -/
  secondKey : y.regs ComparatorPlan.secondKey =
    if (Batcher.row v.2 o).val.testBit (t.val / (h + low) - t.val % (h + low)) then
      y.regs ComparatorPlan.peerSuffix else y.regs ComparatorPlan.ownSuffix
  /-- The rectangular slot is live exactly at the normal Batcher comparisons. -/
  live : y.regs ComparatorPlan.active =
    (decide (t.val % (h + low) ≤ t.val / (h + low) ∧ t.val / (h + low) < h + low)).toNat
  /-- The direction is the actual scheduled comparison direction. -/
  direction : y.regs ComparatorPlan.ascending =
    (dirFn (h + low) true (t.val / (h + low) + 1)
      (BitonicSort.low (t.val / (h + low) - t.val % (h + low)) (Batcher.row v.2 o).val)).toNat

private theorem metadata_frame {m : ℕ} {x y : Data 39}
    (run : ExecWithin m (ComparatorArguments.code.rename metadata) x y 20)
    (i : Fin 39) (hi : i.val < 23) : y.regs i = x.regs i := by
  apply run.regs_eq
  apply Code.preserves_rename_of_forall
  exact fun j h => ComparatorArguments.preserves_inputs j
    ((by decide : ∀ j, (metadata j).val < 23 → j.val ≤ 6) j (h.symm ▸ hi))

private theorem address_frame {m : ℕ} {x y : Data 39} (kind : Port)
    (run : ExecWithin m (Address.code.rename (address kind)) x y 14)
    (i : Fin 39) (hi : i.val < 23 ∨ 25 < i.val) (hne : i ≠ sideResult kind) :
    y.regs i = x.regs i := by
  have safe : ∀ j, ((address kind j).val < 23 ∨ 25 < (address kind j).val) →
      address kind j ≠ sideResult kind → j.val ≤ 7 := by cases kind <;> decide
  apply run.regs_eq
  apply Code.preserves_rename_of_forall
  exact fun j h => Address.preserves_inputs j (safe j (h.symm ▸ hi) (h.symm ▸ hne))

private theorem address_ready {h low r k w base m : ℕ} {v : Position h} {x y : Data 39}
    (kind : Port) (ready : Ready v low r k w base x)
    (run : ExecWithin m (Address.code.rename (address kind)) x y 14) :
    Ready v low r k w base y := by
  have high : 17 < (sideResult kind).val := by cases kind <;> decide
  intro i hi hj
  exact (address_frame kind run i (Or.inl (by omega))
    (Fin.ne_of_val_ne (by omega))).trans (ready i hi hj)

/-- A fixed number of native steps initializes the actual comparator arguments. -/
theorem exec {h low r k w base m : ℕ} {v : Position h} (x : Data 39)
    (H : Ready v low r k w base x) (B : Bounds h low r k w base m)
    (t : Fin ((h + low) * (h + low))) (o : Offset low)
    (ht : x.regs cursor / 2 ^ low = t.val) (ho : x.regs cursor % 2 ^ low = o.val) :
    ∃ y, ExecWithin m code x y 74 ∧ y.mem = x.mem ∧
      y.regs cursor = x.regs cursor ∧ y.regs verdict = x.regs verdict ∧
      Ready v low r k w base y ∧ Args v low r k w base t o y := by
  have hReady : ∀ {z y : Data 39} {c : Code .exact 39} {T : ℕ},
      Ready v low r k w base z → ExecWithin m c z y T →
      (∀ j : Fin 39, j.val ≤ 17 → c.Preserves j) → Ready v low r k w base y :=
    fun R run hp j hj hk => (run.regs_eq (hp j hk)).trans (R j hj hk)
  have cap {n : ℕ} (h : Fits m (n + (tickWidth r k w + memoryWidth h low w))) :
      Fits m (n + tickWidth r k w) := h.of_le (Nat.add_le_add_left (Nat.le_add_right ..) _)
  apply WP.exists_execWithin
  unfold code
  wram_call (locate_exec x H B t o ht ho) with a ⟨ham, hal, hao, hai, han⟩
  have aReady := hReady H ‹ExecWithin m locate x a 4› (by decide)
  wram_call (metadata_exec a aReady B t o hal hao hai) with b ⟨hbm, bRun, bHigh, bDir, bOff⟩
  have bFrame := metadata_frame ‹ExecWithin m _ a b 20›
  have bReady : Ready v low r k w base b :=
    fun i hi hj => (bFrame i (by omega)).trans (aReady i hi hj)
  wram_call (address_exec b bReady B t o .own (by regs_frame) (by regs_frame)
      (by regs_frame) bOff) with u ⟨hum, hua, hue⟩
  have uFrame := address_frame .own ‹ExecWithin m _ b u 14›
  have uReady := address_ready .own bReady ‹ExecWithin m _ b u 14›
  wram_call (address_exec u uReady B t o .peer (by regs_frame) (by regs_frame)
      (by regs_frame) (by regs_frame)) with s ⟨hsm, hsb, hse⟩
  have sFrame := address_frame .peer ‹ExecWithin m _ u s 14›
  have sReady := address_ready .peer uReady ‹ExecWithin m _ u s 14›
  wram_call (address_exec s sReady B t o .destination (by regs_frame) (by regs_frame)
      (by regs_frame) (by regs_frame)) with z ⟨hzm, hzc, hze⟩
  have zFrame := address_frame .destination ‹ExecWithin m _ s z 14›
  have zReady := address_ready .destination sReady ‹ExecWithin m _ s z 14›
  dsimp only [sideResult, sideCursor, sideBase, sideLayer, sideOffset] at hua hue hsb hse hzc hze
  have hfitO : Fits m (z.regs own + tickWidth r k w) :=
    (by regs_frame : z.regs own = u.regs own) ▸ cap hue
  have hfitP : Fits m (z.regs peer + tickWidth r k w) :=
    (by regs_frame : z.regs peer = s.regs peer) ▸ cap hse
  have hChron : z.regs chronWidth = tickWidth r k w := arg zReady chronWidth
  have hZero : z.regs zero = 0 := arg zReady zero
  have zHigh : z.regs upper = ((Batcher.row v.2 o).val.testBit
      (t.val / (h + low) - t.val % (h + low))).toNat := by regs_frame
  cases hFlag : (Batcher.row v.2 o).val.testBit (t.val / (h + low) - t.val % (h + low))
  all_goals
    rw [hFlag] at zHigh
    wram_exec [finish, hChron, hZero, zHigh, hfitO, hfitP, cap hze]
    refine ⟨hzm.trans (hsm.trans (hum.trans (hbm.trans ham))),
      by wram_simp *, by wram_simp *,
      fun j hj hk => by
        have ne (r : Fin 39) (hr : 17 < r.val := by decide) : j ≠ r := Fin.ne_of_val_ne (by omega)
        simp only [Data.set_regs, Function.update_of_ne (ne secondKey),
          Function.update_of_ne (ne firstKey), Function.update_of_ne (ne destSuffix),
          Function.update_of_ne (ne peerSuffix), Function.update_of_ne (ne ownSuffix)]
        exact zReady j hj hk, ?_⟩
    constructor
    all_goals wram_simp * [hua, hsb, hzc, hFlag, Bool.false_eq_true]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.ComparatorPlan
