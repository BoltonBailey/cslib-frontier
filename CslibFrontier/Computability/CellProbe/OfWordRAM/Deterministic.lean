/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.CellProbe.OfWordRAM.Layout
import CslibFrontier.Tactic.UpdateSimp

/-!
# Buffered Deterministic Word-RAM Simulation in `ProbeTree`

Intra-operation write buffer (`SimOutcome`, `dirtyCount`, `reconstructData`, `flushWriteBuf`,
`commitHalted`) and deterministic `ProbeTree` simulators (`simStepDet`, `simLoopDet`, `simProgDet`,
`simProgInitDet`, `simProgDetAuto`, `simExecWithin`, `simExecWithinWide`) over any `RegLayout`.

## Main definitions

* `Cslib.CellProbe.SimOutcome`, `Cslib.CellProbe.dirtyCount`,
  `Cslib.CellProbe.reconstructData`: buffered intra-operation state and Word-RAM reconstruction.
* `Cslib.CellProbe.flushWriteBuf`, `Cslib.CellProbe.commitHalted`: flushing buffered writes and
  spilling persistent registers at halt.
* `Cslib.CellProbe.simStepDet`, `Cslib.CellProbe.simLoopDet`, `Cslib.CellProbe.simProgDet`,
  `Cslib.CellProbe.simProgInitDet`, `Cslib.CellProbe.simProgDetAuto`: clocked and automatic-fuel
  deterministic `ProbeTree` simulators.

## Main results

* `Cslib.CellProbe.commitHalted_spec`, `Cslib.CellProbe.simStepDet_spec`: exact flush/spill and
  single-step correspondence against `WordRAM.step`.
* `Cslib.CellProbe.simProgDet_spec`, `Cslib.CellProbe.simProgInitDet_spec`,
  `Cslib.CellProbe.simProgDetAuto_spec`, `Cslib.CellProbe.simExecWithin`,
  `Cslib.CellProbe.simExecWithinWide`: flat-program and structured `ExecWithin` simulation bounds.
-/

public section

namespace Cslib.CellProbe

open Cslib.WordRAM

/-! ### 1. Intra-operation write buffer and flush/commit -/

/-- Intra-operation simulator configuration over `[base, base + S)` with pure-Lean write buffer
`writeBuf` and outside-footprint memory `extMem`. -/
inductive SimOutcome (S w r : ℕ) : Type where
  | running (pc : ℕ) (regs : Fin r → ℕ) (writeBuf : Fin S → Option (BitVec w)) (extMem : ℕ → ℕ)
  | halted (out : ℕ) (regs : Fin r → ℕ) (writeBuf : Fin S → Option (BitVec w)) (extMem : ℕ → ℕ)
  | faulted

/-- Number of modified cells buffered in `writeBuf`. -/
def dirtyCount {S w : ℕ} (writeBuf : Fin S → Option (BitVec w)) : ℕ :=
  (Finset.univ.filter fun idx : Fin S => (writeBuf idx).isSome).card

/-- An empty write buffer has `0` dirty cells. -/
theorem dirtyCount_empty (S w : ℕ) :
    dirtyCount (fun _ : Fin S => (none : Option (BitVec w))) = 0 := by
  simp [dirtyCount]

/-- At most `S` cells of `[base, base + S)` can be dirty simultaneously. -/
theorem dirtyCount_le {S w : ℕ} (writeBuf : Fin S → Option (BitVec w)) :
    dirtyCount writeBuf ≤ S := by
  simpa [dirtyCount] using Finset.card_filter_le (Finset.univ : Finset (Fin S)) _

private theorem dirtyCount_update_le {S w : ℕ} (writeBuf : Fin S → Option (BitVec w))
    (idx : Fin S) (v : BitVec w) :
    dirtyCount (Function.update writeBuf idx (some v)) ≤ dirtyCount writeBuf + 1 := by
  refine (Finset.card_le_card (t := insert idx (Finset.univ.filter fun j => (writeBuf j).isSome))
    fun j hj => ?_).trans (Finset.card_insert_le _ _)
  by_cases hji : j = idx <;> simp_all [Function.update_of_ne]

/-- Reconstruct the full Word-RAM `Data r` represented by `(regs, writeBuf, extMem)` over base
memory `m`. -/
@[expose] def reconstructData {r S regCells w wCell : ℕ} (base : ℕ) (m : Mem (S + regCells) wCell)
    (regs : Fin r → ℕ) (writeBuf : Fin S → Option (BitVec w)) (extMem : ℕ → ℕ) : Data r where
  regs := regs
  mem a :=
    if ha : base ≤ a ∧ a < base + S then
      match writeBuf ⟨a - base, by omega⟩ with
      | some v => v.toNat
      | none => (m (Fin.castAdd regCells ⟨a - base, by omega⟩)).toNat % 2 ^ w
    else extMem a

/-- Reconstructing with an empty write buffer and zero external memory recovers `L.unpack`. -/
theorem reconstructData_init {r : ℕ} {input : Fin r → Bool}
    {base S w regCells wCell : ℕ} (L : RegLayout r input base S w regCells wCell)
    (argRegs : Fin r → ℕ) (m : Mem (S + regCells) wCell) :
    reconstructData (w := w) base m (L.unpack argRegs m).regs (fun _ => none) (fun _ => 0) =
      L.unpack argRegs m :=
  Data.ext rfl (funext fun a => (L.unpack_mem argRegs m a).symm)

private theorem reconstructData_update_buf {r S regCells w wCell : ℕ} (base : ℕ)
    (m : Mem (S + regCells) wCell) (regs : Fin r → ℕ) (writeBuf : Fin S → Option (BitVec w))
    (extMem : ℕ → ℕ) {a v : ℕ} (ha : base ≤ a ∧ a < base + S) (hv : Fits w v) :
    reconstructData base m regs
        (Function.update writeBuf ⟨a - base, by omega⟩ (some (BitVec.ofFin (wordOfNat w v))))
        extMem =
      (reconstructData base m regs writeBuf extMem).write a v := by
  refine Data.ext rfl (funext fun b => ?_)
  rcases eq_or_ne b a with rfl | hb
  · simp [reconstructData, Data.write, ha, wordOfNat_val_of_lt hv]
  · dsimp only [reconstructData, Data.write]
    update_simp

private theorem reconstructData_update_ext {r S regCells w wCell : ℕ} (base : ℕ)
    (m : Mem (S + regCells) wCell) (regs : Fin r → ℕ) (writeBuf : Fin S → Option (BitVec w))
    (extMem : ℕ → ℕ) {a : ℕ} (v : ℕ) (ha : ¬(base ≤ a ∧ a < base + S)) :
    reconstructData base m regs writeBuf (Function.update extMem a v) =
      (reconstructData base m regs writeBuf extMem).write a v := by
  refine Data.ext rfl (funext fun b => ?_)
  simp only [reconstructData, Data.write, Function.update_apply]
  split_ifs with h hb <;> first | rfl | exact absurd (hb ▸ h) ha

/-- Flush modified cells from `writeBuf` (`0 .. j - 1`) to data cells `0 .. S - 1`. -/
def flushAux {S regCells w wCell : ℕ} (writeBuf : Fin S → Option (BitVec w)) :
    (j : ℕ) → j ≤ S → ProbeTree (S + regCells) wCell PUnit
  | 0, _ => pure PUnit.unit
  | k + 1, hk => do
      let _ ← flushAux writeBuf k (by omega)
      let idx : Fin S := ⟨k, hk⟩
      match writeBuf idx with
      | none => pure PUnit.unit
      | some v => ProbeTree.write (Fin.castAdd regCells idx) (BitVec.setWidth wCell v)

/-- Flush all modified cells of `writeBuf` to `Mem (S + regCells) wCell` in `dirtyCount writeBuf`
write probes. -/
def flushWriteBuf {S regCells w wCell : ℕ} (writeBuf : Fin S → Option (BitVec w)) :
    ProbeTree (S + regCells) wCell PUnit :=
  flushAux writeBuf S le_rfl

private theorem flushAux_spec {S regCells w wCell : ℕ} (writeBuf : Fin S → Option (BitVec w)) :
    ∀ (j : ℕ) (hj : j ≤ S) (m : Mem (S + regCells) wCell),
      (flushAux writeBuf j hj).probes m =
        (∑ i ∈ Finset.range j, if h : i < S then (if (writeBuf ⟨i, h⟩).isSome then 1 else 0)
          else 0) ∧
      (∀ idx : Fin S, idx.val < j →
        ((flushAux writeBuf j hj).run m).2 (Fin.castAdd regCells idx) =
          match writeBuf idx with
          | some v => BitVec.setWidth wCell v
          | none => m (Fin.castAdd regCells idx)) ∧
      (∀ c : Fin (S + regCells), j ≤ c.val → ((flushAux writeBuf j hj).run m).2 c = m c)
  | 0, _, m => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | k + 1, hk, m => by
    obtain ⟨hpr, hlt, hge⟩ := flushAux_spec writeBuf k (by omega) m
    have hsplit : ∀ idx : Fin S, idx.val < k + 1 → idx.val < k ∨ idx = ⟨k, hk⟩ := fun idx h =>
      (Nat.lt_succ_iff_lt_or_eq.mp h).imp_right Fin.ext
    simp only [Finset.sum_range_succ, ← hpr, show k < S from hk, ↓reduceDIte, flushAux]
    cases hwb : writeBuf ⟨k, hk⟩ with
    | none =>
      refine ⟨by simp, fun idx hidx => ?_, fun c hc => by simpa using hge c (by omega)⟩
      obtain hlt_k | rfl := hsplit idx hidx
      · simpa using hlt idx hlt_k
      · simpa [hwb] using hge (Fin.castAdd regCells ⟨k, hk⟩) le_rfl
    | some v =>
      refine ⟨by simp, fun idx hidx => ?_, fun c hc => ?_⟩
      · simp only [ProbeTree.run_bind, ProbeTree.run_write]
        obtain hlt_k | rfl := hsplit idx hidx
        · update_simp using hlt idx hlt_k
        · rw [hwb, Function.update_self]
      · simp only [ProbeTree.run_bind, ProbeTree.run_write]
        update_simp using hge c (by omega)

theorem probes_flushWriteBuf {S regCells w wCell : ℕ}
    (writeBuf : Fin S → Option (BitVec w)) (m : Mem (S + regCells) wCell) :
    (flushWriteBuf writeBuf).probes m = dirtyCount writeBuf := by
  rw [flushWriteBuf, (flushAux_spec writeBuf S le_rfl m).1, dirtyCount, Finset.card_filter,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => dite_eq_left i.isLt

/-- Flush `writeBuf` and spill persistent registers according to `L`, producing `L.pack y` whenever
`y = reconstructData base m regs writeBuf extMem` and `y.Bounded w` and `L.ValidMem m`. -/
def commitHalted {r : ℕ} {input : Fin r → Bool} {base S w regCells wCell : ℕ}
    (L : RegLayout r input base S w regCells wCell)
    (regs : Fin r → ℕ) (writeBuf : Fin S → Option (BitVec w)) :
    ProbeTree (S + regCells) wCell PUnit := do
  let _ ← flushWriteBuf writeBuf
  L.spill regs

/-- `commitHalted` issues `dirtyCount writeBuf + L.spillProbes` cell probes on any memory `m`. -/
theorem probes_commitHalted {r : ℕ} {input : Fin r → Bool} {base S w regCells wCell : ℕ}
    (L : RegLayout r input base S w regCells wCell)
    (regs : Fin r → ℕ) (writeBuf : Fin S → Option (BitVec w)) (m : Mem (S + regCells) wCell) :
    (commitHalted L regs writeBuf).probes m = dirtyCount writeBuf + L.spillProbes := by
  simp only [commitHalted, ProbeTree.probes_bind, probes_flushWriteBuf, L.probes_spill]

theorem commitHalted_spec {r : ℕ} {input : Fin r → Bool} {base S w regCells wCell : ℕ}
    (L : RegLayout r input base S w regCells wCell)
    {m : Mem (S + regCells) wCell} (hm : L.ValidMem m)
    (regs : Fin r → ℕ) (writeBuf : Fin S → Option (BitVec w)) (extMem : ℕ → ℕ) :
    ((commitHalted L regs writeBuf).run m).2 =
        L.pack (reconstructData base m regs writeBuf extMem) ∧
      (commitHalted L regs writeBuf).probes m = dirtyCount writeBuf + L.spillProbes := by
  set y := reconstructData base m regs writeBuf extMem
  obtain ⟨-, hlt_f, hge_f⟩ :=
    flushAux_spec (regCells := regCells) (wCell := wCell) writeBuf S le_rfl m
  refine ⟨funext fun c => ?_, probes_commitHalted L regs writeBuf m⟩
  simp only [commitHalted, ProbeTree.run_bind, flushWriteBuf]
  by_cases hc : c.val < S
  · obtain ⟨idx, rfl⟩ : ∃ idx : Fin S, c = Fin.castAdd regCells idx := ⟨⟨c.val, hc⟩, rfl⟩
    have hlt_m := L.validMem_data hm idx
    rw [L.nextMem_spill_data, L.pack_data y idx, hlt_f idx hc]
    simp only [y, reconstructData, Nat.le_add_right, Nat.add_lt_add_iff_left, idx.isLt,
      and_self, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    apply BitVec.eq_of_toNat_eq
    cases hwb : writeBuf idx with
    | none => simp [BitVec.toNat_setWidth_of_le L.hw, Nat.mod_eq_of_lt hlt_m,
        wordOfNat_val_of_lt hlt_m]
    | some v => simp [BitVec.toNat_setWidth_of_le L.hw, wordOfNat_val_of_lt v.isLt]
  · exact L.nextMem_spill_reg y _ c
      (fun h0 d hd => (hge_f d hd).trans (L.validMem_reg_zero hm h0 y d hd)) (Nat.le_of_not_lt hc)

/-! ### 2. Single-step and clocked deterministic `ProbeTree` simulation -/

/-- One step of buffered deterministic flat-program simulation in `ProbeTree` (issuing `1` read
probe on an uncached `.load` inside `[base, base + S)` and `0` probes on all other instructions). -/
def simStepDet {B : Basis} {r S regCells w wCell : ℕ} (base : ℕ) (p : Program B r) :
    SimOutcome S w r → ProbeTree (S + regCells) wCell (SimOutcome S w r)
  | .halted out regs wb ext => pure (.halted out regs wb ext)
  | .faulted => pure .faulted
  | .running pc regs writeBuf extMem =>
    match p[pc]? with
    | none => pure .faulted
    | some (.halt i) => pure (.halted (regs i) regs writeBuf extMem)
    | some (.jump t) => pure (.running t regs writeBuf extMem)
    | some (.branch c t) =>
      pure (.running (if c.Holds ⟨regs, fun _ => 0⟩ then t else pc + 1) regs writeBuf extMem)
    | some (.rand _ _) => pure .faulted
    | some (.op (.const d v)) =>
      if Fits w v then pure (.running (pc + 1) (Function.update regs d v) writeBuf extMem)
      else pure .faulted
    | some (.op (.copy d src)) =>
      pure (.running (pc + 1) (Function.update regs d (regs src)) writeBuf extMem)
    | some (.op (.alu f d args)) =>
      match B.interp w f (regs ∘ args) with
      | some v =>
        if Fits w v then pure (.running (pc + 1) (Function.update regs d v) writeBuf extMem)
        else pure .faulted
      | none => pure .faulted
    | some (.op (.load d a)) =>
      let addr := regs a
      if ha : base ≤ addr ∧ addr < base + S then
        let idx : Fin S := ⟨addr - base, by omega⟩
        match writeBuf idx with
        | some v => pure (.running (pc + 1) (Function.update regs d v.toNat) writeBuf extMem)
        | none => do
          let raw ← ProbeTree.read (Fin.castAdd regCells idx)
          pure (.running (pc + 1) (Function.update regs d (raw.toNat % 2 ^ w)) writeBuf extMem)
      else pure (.running (pc + 1) (Function.update regs d (extMem addr)) writeBuf extMem)
    | some (.op (.store a src)) =>
      let addr := regs a
      let val := regs src
      if ha : base ≤ addr ∧ addr < base + S then
        pure (.running (pc + 1) regs
          (Function.update writeBuf ⟨addr - base, by omega⟩
            (some (BitVec.ofFin (wordOfNat w val)))) extMem)
      else pure (.running (pc + 1) regs writeBuf (Function.update extMem addr val))

private theorem cond_holds_regs_only {r : ℕ} (c : Cond r) (x : Data r) :
    c.Holds ⟨x.regs, fun _ => 0⟩ ↔ c.Holds x := by
  cases c <;> rfl

section DetStep
variable {B : Basis} {r S regCells w wCell : ℕ}

private theorem simStepDet_nextMem_probes (base : ℕ) (p : Program B r) (st : SimOutcome S w r)
    (m : Mem (S + regCells) wCell) :
    ((simStepDet (regCells := regCells) (wCell := wCell) base p st).run m).2 = m ∧
      (simStepDet (regCells := regCells) (wCell := wCell) base p st).probes m ≤ 1 := by
  cases st with
  | running pc regs writeBuf extMem =>
    dsimp only [simStepDet]
    repeat' split
    all_goals simp
  | _ => exact ⟨rfl, Nat.zero_le 1⟩

theorem simStepDet_nextMem (base : ℕ) (p : Program B r) (st : SimOutcome S w r)
    (m : Mem (S + regCells) wCell) :
    ((simStepDet (regCells := regCells) (wCell := wCell) base p st).run m).2 = m :=
  (simStepDet_nextMem_probes base p st m).1

/-- Every single step of `simStepDet` issues at most `1` cell probe. -/
theorem simStepDet_probes_le (base : ℕ) (p : Program B r) (st : SimOutcome S w r)
    (m : Mem (S + regCells) wCell) :
    (simStepDet (regCells := regCells) (wCell := wCell) base p st).probes m ≤ 1 :=
  (simStepDet_nextMem_probes base p st m).2

/-- Exact single-step correspondence between `simStepDet` and `WordRAM.step`. -/
theorem simStepDet_spec (base : ℕ) (p : Program B r) (pc : ℕ) {regs : Fin r → ℕ}
    {writeBuf : Fin S → Option (BitVec w)} {extMem : ℕ → ℕ} (m : Mem (S + regCells) wCell)
    (hx : (reconstructData base m regs writeBuf extMem).Bounded w) :
    let x := reconstructData base m regs writeBuf extMem
    let t := simStepDet (regCells := regCells) (w := w) (wCell := wCell)
      base p (.running pc regs writeBuf extMem)
    (t.run m).2 = m ∧
    match step w p ⟨pc, x⟩ with
    | .next s' =>
      ∃ writeBuf' extMem',
        (t.run m).1 = .running s'.pc s'.data.regs writeBuf' extMem' ∧
        reconstructData base m s'.data.regs writeBuf' extMem' = s'.data ∧
        t.probes m + dirtyCount writeBuf' ≤ 1 + dirtyCount writeBuf
    | .halt v =>
      (t.run m).1 = .halted v regs writeBuf extMem ∧ t.probes m = 0
    | .fault =>
      (t.run m).1 = .faulted ∧ t.probes m = 0 := by
  intro x t
  refine ⟨simStepDet_nextMem base p _ m, ?_⟩
  dsimp only [t, simStepDet, step]
  rcases hp : p[pc]? with _ | (o | tgt | ⟨c, tgt⟩ | i | _)
  · simp
  · cases o with dsimp only
    | const d v =>
      by_cases hv : Fits w v <;> simp [Op.eval_const, Data.put, hv, x, Data.set, reconstructData]
    | copy d src => simp [x, Data.set, reconstructData]
    | alu f d args =>
      rw [Op.eval_alu, show x.regs ∘ args = regs ∘ args from rfl]
      cases B.interp w f (regs ∘ args) with
      | none => simp
      | some v => by_cases hv : Fits w v <;> simp [Data.put, hv, x, Data.set, reconstructData]
    | load d a =>
      dsimp only [Op.eval_load, x, Data.set, reconstructData]
      split_ifs with ha
      · cases writeBuf ⟨regs a - base, by omega⟩ <;> simp
      · simp
    | store a src =>
      dsimp only [Op.eval_store]
      split_ifs with ha
      · exact ⟨_, extMem, rfl, reconstructData_update_buf base m regs writeBuf extMem ha (hx.1 src),
          by simpa [add_comm] using dirtyCount_update_le writeBuf _ _⟩
      · exact ⟨writeBuf, _, rfl, reconstructData_update_ext base m regs writeBuf extMem _ ha,
          by simp⟩
  · simp [x, reconstructData]
  · dsimp only
    simp only [← cond_holds_regs_only c x]
    simp [x, reconstructData]
  · simp [x, reconstructData]
  · simp

/-- Run `simStepDet` for `K` clocked steps. -/
def simLoopDet (base : ℕ) (p : Program B r) :
    ℕ → SimOutcome S w r → ProbeTree (S + regCells) wCell (SimOutcome S w r)
  | 0, st => pure st
  | K + 1, st => do
      let st' ← simStepDet base p st
      simLoopDet base p K st'

private theorem simLoopDet_halted (base : ℕ) (p : Program B r) (K : ℕ) (out : ℕ) (regs : Fin r → ℕ)
    (wb : Fin S → Option (BitVec w)) (ext : ℕ → ℕ) (m : Mem (S + regCells) wCell) :
    (simLoopDet (regCells := regCells) (wCell := wCell) base p K (.halted out regs wb ext)).run m =
      (.halted out regs wb ext, m) ∧
    (simLoopDet (regCells := regCells) (wCell := wCell) base p K (.halted out regs wb ext)).probes m
      = 0 := by
  induction K with
  | zero => exact ⟨rfl, rfl⟩
  | succ K ih => exact ih

private theorem simLoopDet_of_runs_halt (base : ℕ) (p : Program B r) {s t : State r} {n v K : ℕ}
    (hruns : Runs w p s t n) (hhalt : step w p t = .halt v) (hK : n + 1 ≤ K)
    {wb : Fin S → Option (BitVec w)} {ext : ℕ → ℕ} (m : Mem (S + regCells) wCell)
    (hrec : reconstructData base m s.data.regs wb ext = s.data) (hs_bdd : s.data.Bounded w) :
    ∃ wb' ext',
      (simLoopDet (regCells := regCells) (wCell := wCell)
        base p K (.running s.pc s.data.regs wb ext)).run m =
          (.halted v t.data.regs wb' ext', m) ∧
      reconstructData base m t.data.regs wb' ext' = t.data ∧
      (simLoopDet (regCells := regCells) (wCell := wCell)
        base p K (.running s.pc s.data.regs wb ext)).probes m + dirtyCount wb' ≤
          n + dirtyCount wb := by
  induction K generalizing s n wb ext with
  | zero => omega
  | succ K ih =>
    have hspec := simStepDet_spec (regCells := regCells) (wCell := wCell) base p s.pc m
      (hrec ▸ hs_bdd)
    dsimp only at hspec
    rw [hrec] at hspec
    rcases n with _ | n
    · obtain rfl := hruns.zero
      rw [hhalt] at hspec
      obtain ⟨hm_eq, hrun1, hpr1⟩ := hspec
      obtain ⟨hrem_run, hrem_pr⟩ := simLoopDet_halted (regCells := regCells) (wCell := wCell)
        base p K v s.data.regs wb ext m
      exact ⟨wb, ext, by simp [simLoopDet, hrun1, hm_eq, hrem_run], hrec,
        by simp [simLoopDet, hpr1, hrun1, hm_eq, hrem_pr]⟩
    · obtain ⟨u, hstep, hrest⟩ := hruns.succ'
      rw [show step w p s = .next u from hstep] at hspec
      obtain ⟨hm_eq, wb₁, ext₁, hrun1, hrec₁, hpr1⟩ := hspec
      obtain ⟨wb', ext', hrun, hrec', hpr⟩ := ih hrest (by omega) hrec₁ (hstep.bounded hs_bdd)
      refine ⟨wb', ext', by simp [simLoopDet, hrun1, hm_eq, hrun], hrec', ?_⟩
      simp only [simLoopDet, ProbeTree.probes_bind, hrun1, hm_eq]
      omega

end DetStep

/-! ### 3. Deterministic flat-program and structured `ExecWithin` entrypoints -/

section DetProg
variable {B : Basis} {r S regCells w wCell : ℕ} {input : Fin r → Bool} {base : ℕ} {Out : Type}

private def simRunAndCommit (L : RegLayout r input base S w regCells wCell) (p : Program B r)
    (regs₀ : Fin r → ℕ) (decode : ℕ → (Fin r → ℕ) → Option Out) (defaultAns : Out) (K : ℕ) :
    ProbeTree (S + regCells) wCell Out := do
  let out ← simLoopDet base p K (.running 0 regs₀ (fun _ => none) (fun _ => 0))
  match out with
  | .halted v regs' writeBuf' _ =>
    let _ ← commitHalted L regs' writeBuf'
    pure ((decode v regs').getD defaultAns)
  | _ => pure defaultAns

private theorem simRunAndCommit_spec (L : RegLayout r input base S w regCells wCell)
    (p : Program B r) (decode : ℕ → (Fin r → ℕ) → Option Out) (defaultAns : Out)
    {x₀ : Data r} {t : State r} {n v K : ℕ} {m : Mem (S + regCells) wCell} (hm : L.ValidMem m)
    (hrec : reconstructData (w := w) base m x₀.regs (fun _ => none) (fun _ => 0) = x₀)
    (hx₀ : x₀.Bounded w) (hruns : Runs w p ⟨0, x₀⟩ t n) (hhalt : step w p t = .halt v)
    (hK : n + 1 ≤ K) :
    (simRunAndCommit L p x₀.regs decode defaultAns K).run m =
        ((decode v t.data.regs).getD defaultAns, L.pack t.data) ∧
      (simRunAndCommit L p x₀.regs decode defaultAns K).probes m ≤ n + L.spillProbes := by
  obtain ⟨wb', ext', hloop_run, hrec', hloop_pr⟩ :=
    simLoopDet_of_runs_halt (regCells := regCells) (wCell := wCell) base p hruns hhalt hK m hrec hx₀
  obtain ⟨hcommit_mem, hcommit_pr⟩ := commitHalted_spec L hm t.data.regs wb' ext'
  simp only [dirtyCount_empty] at hloop_pr
  refine ⟨by simp [simRunAndCommit, hloop_run, hrec' ▸ hcommit_mem], ?_⟩
  simp only [simRunAndCommit, ProbeTree.probes_bind, hloop_run, hcommit_pr, ProbeTree.probes_pure,
    add_zero]
  omega

/-- Clocked deterministic `ProbeTree` simulator for a flat `WordRAM.Program B r`: reloads
persistent registers according to `L`, runs `K` buffered steps of `p` from `pc = 0`, and on clean
halt flushes modified data cells and spills persistent registers. -/
def simProgDet (L : RegLayout r input base S w regCells wCell) (p : Program B r)
    (argRegs : Fin r → ℕ) (decode : ℕ → (Fin r → ℕ) → Option Out) (defaultAns : Out) (K : ℕ) :
    ProbeTree (S + regCells) wCell Out := do
  let regs₀ ← L.reload argRegs
  simRunAndCommit L p regs₀ decode defaultAns K

/-- Any halting run of `p` from `⟨0, L.unpack argRegs m⟩` with `n` continuing steps (`n + 1 ≤ K`)
is simulated identically by `simProgDet` in at most `n + L.overhead` cell probes, leaving
`L.pack t.data` in memory. -/
theorem simProgDet_spec (L : RegLayout r input base S w regCells wCell) (p : Program B r)
    (argRegs : Fin r → ℕ) (decode : ℕ → (Fin r → ℕ) → Option Out) (defaultAns : Out)
    {m : Mem (S + regCells) wCell} (hm : L.ValidMem m)
    (harg : ∀ i, input i = true → Fits w (argRegs i)) {t : State r} {n v K : ℕ}
    (hruns : Runs w p ⟨0, L.unpack argRegs m⟩ t n) (hhalt : step w p t = .halt v)
    (hK : n + 1 ≤ K) :
    (simProgDet L p argRegs decode defaultAns K).run m =
        ((decode v t.data.regs).getD defaultAns, L.pack t.data) ∧
      (simProgDet L p argRegs decode defaultAns K).probes m ≤ n + L.overhead := by
  obtain ⟨hrun, hpr⟩ := simRunAndCommit_spec L p decode defaultAns hm
    (reconstructData_init L argRegs m) (L.unpack_bounded harg m) hruns hhalt hK
  refine ⟨by simp [simProgDet, L.run_reload, hrun], ?_⟩
  simp only [simProgDet, ProbeTree.probes_bind, L.probes_reload, L.run_reload, RegLayout.overhead]
  omega

/-- Clocked deterministic `ProbeTree` initializer simulator: starts from externally supplied
initial registers `initRegs` (`0` reload probes), runs `K` buffered steps of `p` on zeroed cell
memory, and on clean halt flushes modified data cells and spills persistent registers in
`L.spillProbes` probes. -/
def simProgInitDet (L : RegLayout r input base S w regCells wCell) (p : Program B r)
    (initRegs : Fin r → ℕ) (K : ℕ) : ProbeTree (S + regCells) wCell PUnit :=
  simRunAndCommit L p initRegs (fun _ _ => some PUnit.unit) PUnit.unit K

/-- Starting from zeroed cell memory `fun _ => 0` (when `hm₀ : L.ValidMem (fun _ => 0)`), any
halting run of `p` from `⟨0, { regs := initRegs, mem := fun _ => 0 }⟩` in `n` continuing steps
(`n + 1 ≤ K`) is simulated by `simProgInitDet` in at most `n + L.spillProbes` cell probes, leaving
`L.pack t.data` in memory. -/
theorem simProgInitDet_spec (L : RegLayout r input base S w regCells wCell) (p : Program B r)
    (initRegs : Fin r → ℕ) (hm₀ : L.ValidMem (fun _ => 0)) (hregs : ∀ i, Fits w (initRegs i))
    {t : State r} {n v K : ℕ}
    (hruns : Runs w p ⟨0, { regs := initRegs, mem := fun _ => 0 }⟩ t n)
    (hhalt : step w p t = .halt v) (hK : n + 1 ≤ K) :
    (simProgInitDet L p initRegs K).run (fun _ => 0) = (PUnit.unit, L.pack t.data) ∧
      (simProgInitDet L p initRegs K).probes (fun _ => 0) ≤ n + L.spillProbes :=
  simRunAndCommit_spec L p (fun _ _ => some PUnit.unit) PUnit.unit hm₀
    (Data.ext rfl (funext fun a => by simp [reconstructData])) ⟨hregs, fun _ => fits_zero w⟩
    hruns hhalt hK

/-- Exact halting step count of `p` from `⟨0, L.unpack argRegs m⟩` when a halting run exists, or
`0` otherwise. -/
noncomputable def haltFuel (L : RegLayout r input base S w regCells wCell) (p : Program B r)
    (argRegs : Fin r → ℕ) (m : Mem (S + regCells) wCell) : ℕ :=
  letI := Classical.propDecidable
  if h : ∃ n, ∃ v, Executes w p ⟨0, L.unpack argRegs m⟩ v n then Classical.choose h else 0

/-- Uniform fuel across all `m : Mem (S + regCells) wCell` on which `p` halts. -/
noncomputable def autoFuel (L : RegLayout r input base S w regCells wCell) (p : Program B r)
    (argRegs : Fin r → ℕ) : ℕ :=
  Finset.univ.sup (haltFuel L p argRegs)

theorem le_autoFuel_of_runs_halt (L : RegLayout r input base S w regCells wCell)
    {p : Program B r} {argRegs : Fin r → ℕ} {m : Mem (S + regCells) wCell}
    {t : State r} {n v : ℕ} (hruns : Runs w p ⟨0, L.unpack argRegs m⟩ t n)
    (hhalt : step w p t = .halt v) :
    n + 1 ≤ autoFuel L p argRegs := by
  have hex : Executes w p ⟨0, L.unpack argRegs m⟩ v (n + 1) := ⟨t, n, hruns, hhalt, rfl⟩
  have hmem : ∃ n', ∃ v', Executes w p ⟨0, L.unpack argRegs m⟩ v' n' := ⟨n + 1, v, hex⟩
  refine le_of_eq_of_le ?_ (Finset.le_sup (f := haltFuel L p argRegs) (Finset.mem_univ m))
  simp only [haltFuel, hmem, ↓reduceDIte]
  exact ((Classical.choose_spec hmem).choose_spec.unique hex).2.symm

/-- Automatic-fuel deterministic `ProbeTree` simulator: chooses fuel uniformly over the finite
memory space `Mem (S + regCells) wCell` so callers need not supply an external step bound `K`. -/
noncomputable def simProgDetAuto (L : RegLayout r input base S w regCells wCell) (p : Program B r)
    (argRegs : Fin r → ℕ) (decode : ℕ → (Fin r → ℕ) → Option Out) (defaultAns : Out) :
    ProbeTree (S + regCells) wCell Out :=
  simProgDet L p argRegs decode defaultAns (autoFuel L p argRegs)

/-- Automatic-fuel simulation of any deterministic halting run of `p` in `≤ n + L.overhead` cell
probes (`≤ T_flat - 1 + L.overhead` when `Executes w p ⟨0, x₀⟩ v T_flat`). -/
theorem simProgDetAuto_spec (L : RegLayout r input base S w regCells wCell) (p : Program B r)
    (argRegs : Fin r → ℕ) (decode : ℕ → (Fin r → ℕ) → Option Out) (defaultAns : Out)
    {m : Mem (S + regCells) wCell} (hm : L.ValidMem m)
    (harg : ∀ i, input i = true → Fits w (argRegs i)) {t : State r} {n v : ℕ}
    (hruns : Runs w p ⟨0, L.unpack argRegs m⟩ t n) (hhalt : step w p t = .halt v) :
    (simProgDetAuto L p argRegs decode defaultAns).run m =
        ((decode v t.data.regs).getD defaultAns, L.pack t.data) ∧
      (simProgDetAuto L p argRegs decode defaultAns).probes m ≤ n + L.overhead :=
  simProgDet_spec L p argRegs decode defaultAns hm harg hruns hhalt
    (le_autoFuel_of_runs_halt L hruns hhalt)

private theorem simExecWithinLayout (L : RegLayout r input base S w regCells wCell) (c : Code B r)
    (retReg : Fin r) (argRegs : Fin r → ℕ) (decode : (Fin r → ℕ) → Option Out) (defaultAns : Out)
    (harg : ∀ i, input i = true → Fits w (argRegs i)) {m : Mem (S + regCells) wCell}
    (hm : L.ValidMem m) {y : Data r} {T : ℕ} (hexec : ExecWithin w c (L.unpack argRegs m) y T) :
    let tree := simProgDetAuto L (c.program retReg) argRegs (fun _ regs => decode regs) defaultAns
    tree.run m = ((decode y.regs).getD defaultAns, L.pack y) ∧ tree.probes m ≤ T + L.overhead := by
  obtain ⟨n, hn_le, hex⟩ := hexec
  exact (simProgDetAuto_spec L (c.program retReg) argRegs (fun _ regs => decode regs) defaultAns
    hm harg (hex.runs (pc := 0) (p := c.program retReg) (Program.Contains.self _).append_left)
    (step_halt (i := retReg) (by simp [Code.program]))).imp_right
      (·.trans (Nat.add_le_add_right hn_le _))

end DetProg

/-- Structured `ExecWithin` simulation in standard `w`-bit layout (`S + persCount input` cells of
width `w`): simulates `c` in at most `T + 2 * persCount input` probes (`≤ T` when
`persCount input = 0`). -/
theorem simExecWithin {B : Basis} {r S w : ℕ} {input : Fin r → Bool} {base : ℕ} {Out : Type}
    (c : Code B r) (retReg : Fin r) (argRegs : Fin r → ℕ)
    (decode : (Fin r → ℕ) → Option Out) (defaultAns : Out)
    (harg : ∀ i, input i = true → Fits w (argRegs i))
    (m : Mem (S + persCount input) w) {y : Data r} {T : ℕ}
    (hexec : ExecWithin w c (unpackData input argRegs base S w m) y T) :
    let tree := simProgDetAuto (standardLayout input base S w) (c.program retReg) argRegs
      (fun _ regs => decode regs) defaultAns
    tree.run m = ((decode y.regs).getD defaultAns, packMem input base S w y) ∧
      tree.probes m ≤ T + 2 * persCount input := by
  simpa only [standardLayout_pack, standardLayout_unpack, standardLayout_overhead] using
    simExecWithinLayout (standardLayout input base S w) c retReg argRegs decode defaultAns harg
      (standardLayout_validMem input base S w m) (by simpa only [standardLayout_unpack] using hexec)

/-- Structured `ExecWithin` simulation in wide-cell single-spill layout (`S + 1` cells of width
`wideWidth input w`): simulates `c` in at most `T + (if persCount input = 0 then 0 else 2)` probes
(`≤ T + 2` regardless of `r`). -/
theorem simExecWithinWide {B : Basis} {r S w : ℕ} {input : Fin r → Bool} {base : ℕ} {Out : Type}
    (c : Code B r) (retReg : Fin r) (argRegs : Fin r → ℕ)
    (decode : (Fin r → ℕ) → Option Out) (defaultAns : Out)
    (harg : ∀ i, input i = true → Fits w (argRegs i))
    {m : Mem (S + 1) (wideWidth input w)}
    (hm : (wideLayout input base S w).ValidMem m) {y : Data r} {T : ℕ}
    (hexec : ExecWithin w c (unpackDataWide input argRegs base S w m) y T) :
    let tree := simProgDetAuto (wideLayout input base S w) (c.program retReg) argRegs
      (fun _ regs => decode regs) defaultAns
    tree.run m = ((decode y.regs).getD defaultAns, packMemWide input base S w y) ∧
      tree.probes m ≤ T + (if persCount input = 0 then 0 else 2) := by
  simpa only [wideLayout_pack, wideLayout_unpack, wideLayout_overhead] using
    simExecWithinLayout (wideLayout input base S w) c retReg argRegs decode defaultAns harg hm
      (by simpa only [wideLayout_unpack] using hexec)

end Cslib.CellProbe
