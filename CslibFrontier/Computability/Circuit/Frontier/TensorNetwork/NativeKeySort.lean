/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPlacementTable
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Cslib.Foundations.Data.Fin.Tuple
import Mathlib.Tactic.FinCases

/-!
# Running a native key scan and stable sort in the same memory

The fixed scan produces two-word key/source records at the old frontier.
A disjoint register bank reserves those records and executes the compiled
counting sort. Each group has its prescribed uniform size.

## Main results

* `initial_bounded` extends boundedness to the extra registers.
* `exists_builder` preserves the input keys, gives the two-sided memory frame and
  identifies the source at each rank in each destination group.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeKeySort

open Algorithms.WordRAM WordRAM WordRAM.Realization DataStructure

/-- Scratch count is fixed by the native stable counting sort emitter. -/
abbrev Registers (R k : ℕ) := R + (6 + (2 + k + 1))

private abbrev scanBank {R k : ℕ} : Fin R → Fin (Registers R k) := Fin.castAdd _
private abbrev high {R k : ℕ} : Fin 6 → Fin (Registers R k) := Fin.natAdd R ∘ Fin.castAdd _
private abbrev args {R k : ℕ} (i : Fin 5) : Fin (Registers R k) := high i.castSucc
private abbrev tmp {R k : ℕ} : Fin (2 + k + 1) → Fin (Registers R k) := Fin.natAdd R ∘ Fin.natAdd 6

/-- The allocation frontier after building the lists. -/
abbrev frontier {R k : ℕ} : Fin (Registers R k) := ⟨R + 5, by dsimp [Registers]; omega⟩

/-- The base address returned by the sort. -/
abbrev output {R k : ℕ} : Fin (Registers R k) := ⟨R + 6, by dsimp [Registers]; omega⟩

/-- Reserve the emitted records in the frontier passed to the sort emitter. -/
private def reserve (R k : ℕ) : Code .exact (Registers R k) :=
  .seq (.op (.exactBin .add frontier (args 1) (args 1)))
    (.op (.exactBin .add frontier (args 4) frontier))

/-- Join the existing scan state to initialized counting-sort registers. -/
@[expose] def initial {R : ℕ} (k src dst base : ℕ) (start : Data R) : Data (Registers R k) :=
  let params := countingSortArgsWords ⟨dst, src, 2, 0, base⟩
  ⟨Fin.append start.regs (Fin.append (Fin.snoc params base) (fun _ => 0)), start.mem⟩

private theorem initial_scan {R k src dst base : ℕ} (start : Data R) :
    (initial k src dst base start).comap scanBank = start := by
  refine Data.ext ?_ rfl
  funext i
  exact Fin.append_left ..

private theorem initial_args {R k src dst base : ℕ} (start : Data R) (i : Fin 5) :
    (initial k src dst base start).regs (args i) =
      countingSortArgsWords ⟨dst, src, 2, 0, base⟩ i := by
  simp [initial, args, high, Fin.append_right, Fin.append_left]

/-- A bounded scan state extends to a bounded state for the combined program. -/
theorem initial_bounded {R w k src dst base : ℕ} (start : Data R)
    (bounded : start.Bounded w)
    (two : Fits w 2) (hsrc : Fits w src) (hdst : Fits w dst) (hbase : Fits w base) :
    (initial k src dst base start).Bounded w := by
  refine ⟨fun z => ?_, bounded.2⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) z
  · simpa only [initial, Fin.append_left] using bounded.1 i
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [initial, Fin.append_right, Fin.append_left]
      fin_cases a <;> first | exact hdst | exact hsrc | exact two | exact fits_zero _ | exact hbase
    · simpa only [initial, Fin.append_right] using fits_zero w

/-- The counting sort retains the key words and frames both sides of its scan and output. -/
theorem exists_builder {R : ℕ} (scan : Code .exact R) (L : ℕ) :
    ∃ (k C : ℕ) (code : Code .exact (Registers R k)), ∀ {src dst q w base : ℕ}
      (owner : Fin src → Fin dst) (regular : ∀ v, Nat.card {u // owner u = v} = q) (start : Data R),
      start.Bounded w → Fits w 2 → Fits w (base + 2 * src + dst + 2 * src) →
      (∃ y, ExecWithin w scan start y (L * src + 2) ∧ HoldsRecords 2 base (rows owner) y.mem ∧
        ∀ z, z < base ∨ base + 2 * src ≤ z → y.mem z = start.mem z) →
      ∃ y, ExecWithin w code (initial k src dst base start) y (C * (src + dst + 1)) ∧
        y.regs output = base + 2 * src + dst ∧ y.regs frontier = base + 2 * src + dst + 2 * src ∧
        (∀ z, z < base ∨ base + 2 * src + dst + 2 * src ≤ z → y.mem z = start.mem z) ∧
        (∀ i : Fin src, y.mem (base + 2 * i.val) = (owner i).val) ∧
        ∀ (v : Fin dst) (h : Fin q), y.mem (y.regs output + 2 * (v.val * q + h.val) + 1) =
          (sourceAt owner regular v h).val.val := by
  obtain ⟨k, C, emitter, spec⟩ := realizes_countingSortProg
  have bank := Fin.natAdd_injective (6 + (2 + k + 1)) R
  have inj : Function.Injective (@tmp R k) := bank.comp (Fin.natAdd_injective ..)
  have disjoint (i : Fin 5) (z : Fin (2 + k + 1)) : @args R k i ≠ tmp z :=
    bank.ne (Fin.castAdd_ne_natAdd i.castSucc z)
  have away (z : Fin (2 + k + 1)) : @tmp R k z ≠ frontier :=
    bank.ne (Fin.castAdd_ne_natAdd (Fin.last 5) z).symm
  have separate (i : Fin 5) : args i ≠ @frontier R k :=
    (bank.comp (Fin.castAdd_injective ..)).ne (Fin.castSucc_ne_last i)
  let sorting := emitter frontier args (@tmp R k)
  refine ⟨k, L + 4 + 10 * C, .seq (scan.rename scanBank) (.seq (reserve R k) sorting), ?_⟩
  intro src dst q w base owner regular start bound two fits runScan
  let x := initial k src dst base start
  have hx : x.Bounded w := initial_bounded start bound two
    (fits.of_le (by omega)) (fits.of_le (by omega)) (fits.of_le (by omega))
  let d : CountingSortArgs := ⟨dst, src, 2, 0, base⟩
  have space : Fits w (base + 2 * src) := fits.of_le (by omega)
  have eq : x.comap scanBank = start := initial_scan start
  rw [← eq] at runScan
  have scanInj : Function.Injective (@scanBank R k) := Fin.castAdd_injective ..
  obtain ⟨a, ha, ⟨held, protect⟩, frame⟩ := ExecWithin.rename_post scanInj runScan
  have arg (i : Fin 5) : a.regs (args i) = countingSortArgsWords d i :=
    (frame _ fun z => Fin.castAdd_ne_natAdd z _).trans (initial_args ..)
  have ac : a.regs (args 1) = src := arg 1
  have ab : a.regs (args 4) = base := arg 4
  let b := (a.set frontier (src + src)).set frontier (base + (src + src))
  have reserveRun : ExecWithin w (reserve R k) a b 2 := by
    have htwo : Fits w (src + src) := space.of_le (by omega)
    have hadd : Fits w (base + (src + src)) := by simpa only [two_mul] using space
    apply WP.execWithin
    wram_exec [reserve, ac, ab, htwo, hadd]
    rfl
  have bb := reserveRun.bounded (ha.bounded hx)
  have inregs : b.regs ∘ args = countingSortArgsWords d := by
    funext i
    change b.regs (args i) = _
    unfold b
    rw [Data.set_regs, Function.update_of_ne (separate i),
      Data.set_regs, Function.update_of_ne (separate i), arg]
  let s := memoryState frontier b
  have front : s.frontier = base + 2 * src := by
    change b.regs frontier = _
    simp [b, two_mul]
  have hs : HoldsRecords 2 base (rows owner) s.mem := held
  have keys := (holdsRecords_rows_iff owner).mp hs
  have ft := sort_spec owner (wellFormed_memoryState bb) regular hs (le_of_eq front.symm)
    (front ▸ fits)
  have safe : d.keyOff < d.stride ∧ d.inBase + d.stride * d.count ≤ s.frontier ∧
      Fits w (s.frontier + d.numKeys + d.stride * d.count) ∧
      ∀ i < d.count, s.mem (d.inBase + d.stride * i + d.keyOff) < d.numKeys := by
    refine ⟨by change 0 < 2; decide, le_of_eq front.symm, front ▸ fits, fun i hi => ?_⟩
    change s.mem (base + 2 * i) < dst
    exact (keys ⟨i, hi⟩).1.trans_lt (owner ⟨i, hi⟩).isLt
  obtain ⟨y, hy, hstate, hout, _⟩ :=
    (spec frontier args tmp inj disjoint away separate).2 w d b bb inregs safe ft.validHistory
  obtain ⟨_, charge, _⟩ := framedTriple_iff_realization.mp ft
  change memoryCost (countingSortProg d) s ≤ 10 * src + 3 * dst + 2 at charge
  have time : ExecWithin w sorting b y (C * (10 * src + 3 * dst + 3)) :=
    hy.mono (Nat.mul_le_mul_left _ (show memoryCost (countingSortProg d) s + 0 + 1 ≤
      10 * src + 3 * dst + 3 by omega))
  obtain ⟨hb, _, hf, _, read⟩ := ft.post
  let final := (Memory.spec w).clientState s (countingSortProg d)
  have outputEq : y.regs output = ((Memory.spec w).clientResult s (countingSortProg d)).base :=
    hout 0
  have ofinal : y.regs output = base + 2 * src + dst := outputEq.trans (hb.trans (by rw [front]))
  have finalFront : final.frontier = base + 2 * src + dst + 2 * src := hf.trans (by rw [front])
  have yfront : y.regs frontier = final.frontier := congrArg Memory.State.frontier hstate
  have ym : y.mem = final.mem := congrArg Memory.State.mem hstate
  have cost : L * src + 2 + (2 + C * (10 * src + 3 * dst + 3)) ≤
      (L + 4 + 10 * C) * (src + dst + 1) := by
    have scanCost := Nat.mul_le_mul_left L (show src ≤ src + dst + 1 by omega)
    have sortingCost : C * (10 * src + 3 * dst + 3) ≤ 10 * C * (src + dst + 1) := by
      rw [Nat.mul_comm 10 C, Nat.mul_assoc]
      exact Nat.mul_le_mul_left C (by omega)
    rw [Nat.add_mul, Nat.add_mul L]
    omega
  refine ⟨y, (ha.seq (reserveRun.seq time)).mono cost, ofinal,
    yfront.trans finalFront, ?_, ?_, ?_⟩
  · intro z hz
    rw [ym]
    rcases hz with low | high
    · have hsort := ft.modifies.mem_eq_of_not_mem (show z < s.frontier by omega) (by simp)
      exact hsort.trans (protect z (.inl low))
    · have ready : final.frontier ≤ z := finalFront.symm ▸ high
      exact (Memory.mem_clientState_of_frontier_le s (countingSortProg d)
        ft.validHistory ready).trans (protect z (.inr (by omega)))
  · intro i
    rw [ym]
    have before : base + 2 * i.val < s.frontier := by
      rw [front]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left i.isLt (by decide)) _
    exact (ft.modifies.mem_eq_of_not_mem before (by simp)).trans (keys i).1
  · intro v h
    rw [ym, outputEq]
    exact read v h

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeKeySort
