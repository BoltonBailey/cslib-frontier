/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.FlatSnap
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.BlockLang
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.BlockStep
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Simulation Invariant, Static Guard, and Decider Correctness for `RAMBlockLang`

Defines the simulation invariant `BlockSimInv` linking `BlockSimState` to a concrete
`WordRAM.State r`, proves exact single-step and `k`-step correspondence with `RunsInWriteSet`
(`blockSimStep_iter_iff`) and uniform state bounds along every simulated trajectory
(`blockSimStep_iter_bounds`), defines the initial write table (`ramBlockInitTable`), static guard
(`ramBlockStaticGuard`), and full decider (`ramBlockDecider`), and proves
`ramBlockDecider p A_pow B_pow K_w q = true ↔ q ∈ RAMBlockLang p A_pow B_pow K_w`.

## Main definitions

* `Cslib.WordRAM.BlockSimInv`: 10-field `Prop`-valued structure relating a `BlockSimState` to a
  concrete `WordRAM.State r`.
* `Cslib.WordRAM.BlockSimBounds`: `Prop`-valued structure bundling the uniform word-width, PC,
  register, and write-table invariants preserved along simulated trajectories.
* `Cslib.WordRAM.ramBlockInitTable`: constructs the initial write table indexed by
  `q.endSnap.writes` via `gatherByIndex` and `gatherByKey`.
* `Cslib.WordRAM.ramBlockStaticGuard`: Boolean prefilter and well-formedness guard for
  `RAMBlockStaticOk`.
* `Cslib.WordRAM.ramBlockDecider`: total Boolean decider for `RAMBlockLang`.

## Main results

* `Cslib.WordRAM.blockSimStep_iter_bounds`: every prefix iterate of `blockSimStep` obeys
  `BlockSimBounds`.
* `Cslib.WordRAM.ramBlockStaticGuard_iff`: `ramBlockStaticGuard` decides `RAMBlockStaticOk`.
* `Cslib.WordRAM.ramBlockInitState_inv`: well-formed guarded queries satisfy `BlockSimInv` at the
  initial state.
* `Cslib.WordRAM.ramBlockDecider_iff`: `ramBlockDecider` decides `RAMBlockLang`.

## Implementation notes

* Modeling `BlockSimInv`, `BlockSimBounds`, and `RAMBlockStaticOk` as `Prop`-valued structures
  eliminates deep `.2.2...` projection chains across the simulation and complexity proofs.
* Pattern matching on `ins.tag` inside `blockSimCore` allows every opcode case of
  `blockSimStep_step_iff` to reduce directly without long `simp only` normalizations.
-/

public section

namespace Cslib.WordRAM

open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### 1. Simulation invariant `BlockSimInv` and single-step correspondence -/

/-- Correctness invariant linking `BlockSimState` to a concrete `WordRAM.State r`. -/
structure BlockSimInv {r : ℕ} (q : RAMBlockQuery r) (st : BlockSimState) (cur : State r) :
    Prop where
  /-- Simulator has not faulted. -/
  ok : st.ok = true
  /-- Word width matches `q.w`. -/
  w_eq : st.w = q.w
  /-- Logical input length matches `q.inputTotalLen`. -/
  inputTotalLen_eq : st.inputTotalLen = q.inputTotalLen
  /-- Explicit input prefix matches `q.inputPrefix`. -/
  inputPrefix_eq : st.inputPrefix = q.inputPrefix
  /-- Program counter matches `cur.pc`. -/
  pc_eq : st.pc = cur.pc
  /-- Register list matches `List.ofFn cur.data.regs`. -/
  regs_eq : st.regs = List.ofFn cur.data.regs
  /-- Tracked write-table addresses match `q.endSnap.writes`. -/
  memTable_addrs : st.memTable.map RAMWriteEntry.addr = q.endSnap.writes.map RAMWriteEntry.addr
  /-- Every write-table entry agrees with `cur.data.mem`. -/
  memTable_vals : ∀ e ∈ st.memTable, e.val = cur.data.mem e.addr
  /-- All register and memory words fit in `q.w` bits. -/
  bounded : cur.data.Bounded q.w
  /-- Addresses outside `q.endSnap.addrSet` hold their initial read-only input values. -/
  outside_eq : ∀ addr, addr ∉ q.endSnap.addrSet →
    cur.data.mem addr = RAMSparseSnapshot.initMemOfPrefix q.inputTotalLen q.inputPrefix addr

/-- Uniform field and word-width bounds maintained along every prefix of a simulated trajectory. -/
structure BlockSimBounds {r : ℕ} (p : Program .additive r) (q : RAMBlockQuery r)
    (st : BlockSimState) : Prop where
  /-- Word width matches `q.w`. -/
  w_eq : st.w = q.w
  /-- Logical input length matches `q.inputTotalLen`. -/
  inputTotalLen_eq : st.inputTotalLen = q.inputTotalLen
  /-- Explicit input prefix matches `q.inputPrefix`. -/
  inputPrefix_eq : st.inputPrefix = q.inputPrefix
  /-- Program counter is bounded by `maxProgPC (progToFlat p)`. -/
  pc_le : st.pc ≤ maxProgPC (progToFlat p)
  /-- Register file length equals `r`. -/
  regs_length : st.regs.length = r
  /-- Every register word fits in `q.w` bits. -/
  regs_fit : ∀ v ∈ st.regs, Fits q.w v
  /-- Write-table length matches `q.endSnap.writes.length`. -/
  memTable_length : st.memTable.length = q.endSnap.writes.length
  /-- Every write-table address fits in `q.w` bits. -/
  memTable_addr_fit : ∀ e ∈ st.memTable, Fits q.w e.addr
  /-- Every write-table value fits in `q.w` bits. -/
  memTable_val_fit : ∀ e ∈ st.memTable, Fits q.w e.val

section SimulationCorrectness

variable {r : ℕ} {p : Program .additive r} {q : RAMBlockQuery r}

private theorem find?_addr_eq_none_iff (ws : List RAMWriteEntry) (a : ℕ) :
    ws.find? (fun e => decide (e.addr = a)) = none ↔ a ∉ ws.map RAMWriteEntry.addr := by
  simp [List.find?_eq_none]

private theorem find?_addr_some {ws : List RAMWriteEntry} {a : ℕ} {e : RAMWriteEntry}
    (hf : ws.find? (fun e => decide (e.addr = a)) = some e) : e.addr = a := by
  simpa using List.find?_some hf

private theorem blockSimInv_memLookup {st : BlockSimState} {cur : State r}
    (hinv : BlockSimInv q st cur)
    (hend_sort : RAMSparseSnapshot.writesStrictlySorted q.endSnap.writes = true) (addr : ℕ) :
    (memTableLookup addr st.memTable).getD (prefixLookup st.inputTotalLen st.inputPrefix addr) =
      cur.data.mem addr := by
  have hsort := writesStrictlySorted_of_map_addr_eq hinv.memTable_addrs hend_sort
  rw [memTableLookup_eq_of_strictlySorted addr st.memTable hsort, prefixLookup_eq,
    hinv.inputTotalLen_eq, hinv.inputPrefix_eq]
  cases hf : st.memTable.find? (fun e => decide (e.addr = addr)) with
  | some e =>
    simpa [find?_addr_some hf] using hinv.memTable_vals e (List.mem_of_find?_eq_some hf)
  | none =>
    have hnot : addr ∉ q.endSnap.addrSet := by
      simpa [RAMSparseSnapshot.addrSet, ← hinv.memTable_addrs] using
        (find?_addr_eq_none_iff st.memTable addr).mp hf
    exact (hinv.outside_eq addr hnot).symm

private theorem blockSimInv_hasStore_iff {st : BlockSimState} {cur : State r}
    (hinv : BlockSimInv q st cur)
    (hend_sort : RAMSparseSnapshot.writesStrictlySorted q.endSnap.writes = true) (addr : ℕ) :
    (memTableLookup addr st.memTable).isSome = true ↔ addr ∈ q.endSnap.addrSet := by
  have hsort := writesStrictlySorted_of_map_addr_eq hinv.memTable_addrs hend_sort
  rw [memTableLookup_eq_of_strictlySorted addr st.memTable hsort, Option.isSome_map,
    Option.isSome_iff_ne_none, ne_eq, find?_addr_eq_none_iff, not_not, hinv.memTable_addrs]
  simp [RAMSparseSnapshot.addrSet]

private theorem blockSimStep_iff_of_fail {st : BlockSimState} {cur : State r}
    (hfail : (blockSimStep (progToFlat p) st).ok = false)
    (hno : ∀ nxt, Next q.w p cur nxt → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet → False) :
    ((blockSimStep (progToFlat p) st).ok = true →
      ∃ nxt, Next q.w p cur nxt ∧ Probe.writes (probes p cur) ⊆ q.endSnap.addrSet ∧
        BlockSimInv q (blockSimStep (progToFlat p) st) nxt) ∧
    (∀ nxt, Next q.w p cur nxt → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet →
      BlockSimInv q (blockSimStep (progToFlat p) st) nxt) :=
  ⟨fun h => (Bool.false_ne_true (hfail.symm.trans h)).elim,
    fun nxt hn hw => False.elim (hno nxt hn hw)⟩

private theorem blockSimStep_iff_of_next {st : BlockSimState} {cur nxt : State r}
    (hstep : WordRAM.step q.w p cur = .next nxt)
    (hwr : Probe.writes (probes p cur) ⊆ q.endSnap.addrSet)
    (hinv' : BlockSimInv q (blockSimStep (progToFlat p) st) nxt) :
    ((blockSimStep (progToFlat p) st).ok = true →
      ∃ nxt', Next q.w p cur nxt' ∧ Probe.writes (probes p cur) ⊆ q.endSnap.addrSet ∧
        BlockSimInv q (blockSimStep (progToFlat p) st) nxt') ∧
    (∀ nxt', Next q.w p cur nxt' → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet →
      BlockSimInv q (blockSimStep (progToFlat p) st) nxt') :=
  ⟨fun _ => ⟨nxt, hstep, hwr, hinv'⟩, fun nxt' hn _ => by
    have : nxt = nxt' := by simpa [Next, hstep] using hn
    exact this ▸ hinv'⟩

private theorem blockSimStep_iff_of_pure_next {st : BlockSimState} {cur : State r} (nxt : State r)
    (hinv : BlockSimInv q st cur) (hstep : WordRAM.step q.w p cur = .next nxt)
    (hmem : nxt.data.mem = cur.data.mem) (hwr : Probe.writes (probes p cur) = ∅)
    (hsim : blockSimStep (progToFlat p) st =
      { st with pc := nxt.pc, regs := List.ofFn nxt.data.regs }) :
    ((blockSimStep (progToFlat p) st).ok = true →
      ∃ nxt', Next q.w p cur nxt' ∧ Probe.writes (probes p cur) ⊆ q.endSnap.addrSet ∧
        BlockSimInv q (blockSimStep (progToFlat p) st) nxt') ∧
    (∀ nxt', Next q.w p cur nxt' → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet →
      BlockSimInv q (blockSimStep (progToFlat p) st) nxt') :=
  blockSimStep_iff_of_next hstep (by simp [hwr]) <| hsim ▸
    ⟨hinv.ok, hinv.w_eq, hinv.inputTotalLen_eq, hinv.inputPrefix_eq, rfl, rfl,
      hinv.memTable_addrs,
      fun e he => (hinv.memTable_vals e he).trans (congrFun hmem.symm e.addr),
      Next.bounded hstep hinv.bounded,
      fun a ha => (congrFun hmem a).trans (hinv.outside_eq a ha)⟩

private theorem blockSimStep_iff_of_op_set {st : BlockSimState} {cur : State r}
    {o : Op .additive r} (d : Fin r) (val : ℕ)
    (hinv : BlockSimInv q st cur)
    (hpc_ins : p[cur.pc]? = some (.op o))
    (heval : o.eval q.w cur.data = some (cur.data.set d val))
    (hwr : Probe.writes (o.probes cur.data) = ∅)
    (hsim : blockSimStep (progToFlat p) st =
      { st with pc := cur.pc + 1, regs := st.regs.set d.val val }) :
    ((blockSimStep (progToFlat p) st).ok = true →
      ∃ nxt', Next q.w p cur nxt' ∧ Probe.writes (probes p cur) ⊆ q.endSnap.addrSet ∧
        BlockSimInv q (blockSimStep (progToFlat p) st) nxt') ∧
    (∀ nxt', Next q.w p cur nxt' → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet →
      BlockSimInv q (blockSimStep (progToFlat p) st) nxt') :=
  blockSimStep_iff_of_pure_next ⟨cur.pc + 1, cur.data.set d val⟩ hinv
    (by simp [WordRAM.step, hpc_ins, heval]) rfl
    (by simp [probes, hpc_ins, hwr])
    (hsim.trans (by simp [hinv.regs_eq, List.set_ofFn, Data.set]))

private theorem blockSimStep_iff_alu {st : BlockSimState} {cur : State r}
    (hinv : BlockSimInv q st cur)
    {f : Basis.additive.Op} {d : Fin r} {args : Fin (Basis.additive.Arity f) → Fin r}
    (hpc_ins : p[cur.pc]? = some (.op (.alu f d args)))
    (hins_eq : (progToFlat p)[cur.pc]?.getD faultFlatInstr = instrToFlat (.op (.alu f d args))) :
    ((blockSimStep (progToFlat p) st).ok = true →
      ∃ nxt, Next q.w p cur nxt ∧ Probe.writes (probes p cur) ⊆ q.endSnap.addrSet ∧
        BlockSimInv q (blockSimStep (progToFlat p) st) nxt) ∧
    (∀ nxt, Next q.w p cur nxt → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet →
      BlockSimInv q (blockSimStep (progToFlat p) st) nxt) := by
  let i0 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 0
  let i1 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 1
  rcases f with ⟨op, hop⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl
  · let res := cur.data.regs (args i0) + cur.data.regs (args i1)
    have hinterp : Basis.additive.interp q.w ⟨.bin .add, by simp⟩ (cur.data.regs ∘ args) =
        some res := by
      simpa [additiveOpEval, res, i0, i1] using
        additiveOp_interp_eq q.w ⟨.bin .add, by simp⟩ args cur.data.regs
    by_cases hfr : Fits q.w res
    · exact blockSimStep_iff_of_op_set d res hinv hpc_ins
        (by simp [Op.eval, hinterp, Data.put, hfr]) rfl
        (by simp [blockSimStep, blockSimCore, hinv.pc_eq, hins_eq, instrToFlat, i0, i1, hinv.ok,
          hinv.w_eq, hinv.regs_eq, res, hfr])
    · refine blockSimStep_iff_of_fail ?_ fun nxt hn _ => by
        simp [Next, WordRAM.step, hpc_ins, Op.eval, hinterp, Data.put, hfr] at hn
      simp [blockSimStep, blockSimCore, hinv.pc_eq, hins_eq, instrToFlat, i0, i1, hinv.ok,
        hinv.w_eq, hinv.regs_eq, res, hfr]
  · let res := cur.data.regs (args i0) - cur.data.regs (args i1)
    have hfr : Fits q.w res := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hinv.bounded.1 (args i0))
    have hinterp : Basis.additive.interp q.w ⟨.bin .sub, by simp⟩ (cur.data.regs ∘ args) =
        some res := by
      simpa [additiveOpEval, res, i0, i1] using
        additiveOp_interp_eq q.w ⟨.bin .sub, by simp⟩ args cur.data.regs
    exact blockSimStep_iff_of_op_set d res hinv hpc_ins
      (by simp [Op.eval, hinterp, Data.put, hfr]) rfl
      (by simp [blockSimStep, blockSimCore, hinv.pc_eq, hins_eq, instrToFlat, i0, i1, hinv.ok,
        hinv.regs_eq, res])

private theorem blockSimStep_iff_store
    (hend_sort : RAMSparseSnapshot.writesStrictlySorted q.endSnap.writes = true)
    {st : BlockSimState} {cur : State r} (hinv : BlockSimInv q st cur)
    {addrReg valReg : Fin r}
    (hpc_ins : p[cur.pc]? = some (.op (.store addrReg valReg)))
    (hins_eq : (progToFlat p)[cur.pc]?.getD faultFlatInstr =
      instrToFlat (.op (.store addrReg valReg))) :
    ((blockSimStep (progToFlat p) st).ok = true →
      ∃ nxt, Next q.w p cur nxt ∧ Probe.writes (probes p cur) ⊆ q.endSnap.addrSet ∧
        BlockSimInv q (blockSimStep (progToFlat p) st) nxt) ∧
    (∀ nxt, Next q.w p cur nxt → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet →
      BlockSimInv q (blockSimStep (progToFlat p) st) nxt) := by
  let addr := cur.data.regs addrReg
  let val := cur.data.regs valReg
  have hstep_eq : WordRAM.step q.w p cur = .next ⟨cur.pc + 1, cur.data.write addr val⟩ := by
    simp [WordRAM.step, hpc_ins, Op.eval, addr, val]
  have hpw : Probe.writes (probes p cur) = {addr} := by
    simp [probes, hpc_ins, Op.probes, Probe.writes, addr]
  have hhas := blockSimInv_hasStore_iff hinv hend_sort addr
  by_cases ha : addr ∈ q.endSnap.addrSet
  · have hhas_t : (memTableLookup addr st.memTable).isSome = true := hhas.mpr ha
    have hsim : blockSimStep (progToFlat p) st =
        { st with pc := cur.pc + 1, memTable :=
            st.memTable.map fun e => if e.addr == addr then ⟨e.addr, val⟩ else e } := by
      simp [blockSimStep, blockSimCore, hinv.pc_eq, hins_eq, hinv.ok, instrToFlat, hinv.regs_eq,
        addr, val, hhas_t]
    refine blockSimStep_iff_of_next hstep_eq (hpw ▸ Finset.singleton_subset_iff.mpr ha) <| hsim ▸
      ⟨hinv.ok, hinv.w_eq, hinv.inputTotalLen_eq, hinv.inputPrefix_eq, rfl, hinv.regs_eq, ?_, ?_,
        Next.bounded hstep_eq hinv.bounded, fun a ha' => by
          have hne : a ≠ addr := fun h => ha' (h ▸ ha)
          simpa [Data.write, Function.update_of_ne hne] using hinv.outside_eq a ha'⟩
    · rw [List.map_map, ← hinv.memTable_addrs]
      refine List.map_congr_left fun e _ => ?_
      dsimp only [Function.comp_apply]
      split_ifs <;> rfl
    · intro e he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      by_cases hmatch : e₀.addr = addr
      · simp [hmatch, Data.write]
      · simpa [beq_eq_false_iff_ne.2 hmatch, Data.write, Function.update_of_ne hmatch] using
          hinv.memTable_vals e₀ he₀
  · refine blockSimStep_iff_of_fail ?_ fun _ _ hsub =>
      absurd (Finset.singleton_subset_iff.mp (hpw ▸ hsub)) ha
    have hhas_f : (memTableLookup addr st.memTable).isSome = false :=
      Bool.eq_false_iff.mpr fun h => ha (hhas.mp h)
    simp [blockSimStep, blockSimCore, hinv.pc_eq, hins_eq, hinv.ok, instrToFlat, hinv.regs_eq,
      addr, hhas_f]

private theorem blockSimStep_step_iff
    (hend_sort : RAMSparseSnapshot.writesStrictlySorted q.endSnap.writes = true)
    {st : BlockSimState} {cur : State r} (hinv : BlockSimInv q st cur) :
    ((blockSimStep (progToFlat p) st).ok = true →
      ∃ nxt, Next q.w p cur nxt ∧ Probe.writes (probes p cur) ⊆ q.endSnap.addrSet ∧
        BlockSimInv q (blockSimStep (progToFlat p) st) nxt) ∧
    (∀ nxt, Next q.w p cur nxt → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet →
      BlockSimInv q (blockSimStep (progToFlat p) st) nxt) := by
  have hprog_get : (progToFlat p)[cur.pc]?.getD faultFlatInstr =
      match p[cur.pc]? with | some ins => instrToFlat ins | none => faultFlatInstr := by
    rw [progToFlat, List.getElem?_map]
    cases p[cur.pc]? <;> rfl
  cases hpc_ins : p[cur.pc]? with
  | none =>
    refine blockSimStep_iff_of_fail ?_ fun nxt hn _ => by simp [Next, WordRAM.step, hpc_ins] at hn
    simp only [blockSimStep, blockSimCore, List.getD_eq_getElem?_getD, hinv.pc_eq, hprog_get,
      hpc_ins]
    simp [hinv.ok, faultFlatInstr]
  | some ins =>
    have hins_eq : (progToFlat p)[cur.pc]?.getD faultFlatInstr = instrToFlat ins := by
      rw [hprog_get, hpc_ins]
    cases ins with
    | halt _ | rand _ _ =>
      refine blockSimStep_iff_of_fail ?_ fun nxt hn _ => by
        simp [Next, WordRAM.step, hpc_ins] at hn
      simp only [blockSimStep, blockSimCore, List.getD_eq_getElem?_getD, hinv.pc_eq, hins_eq]
      simp [hinv.ok, instrToFlat, faultFlatInstr]
    | jump t =>
      refine blockSimStep_iff_of_pure_next ⟨t, cur.data⟩ hinv
        (by simp [WordRAM.step, hpc_ins]) rfl (by simp [probes, hpc_ins, Probe.writes]) ?_
      simp [blockSimStep, blockSimCore, hinv.pc_eq, hins_eq, hinv.ok, instrToFlat, hinv.regs_eq]
    | branch c t =>
      let tpc := if c.Holds cur.data then t else cur.pc + 1
      refine blockSimStep_iff_of_pure_next ⟨tpc, cur.data⟩ hinv
        (by simp [WordRAM.step, hpc_ins, tpc]) rfl (by simp [probes, hpc_ins, Probe.writes]) ?_
      by_cases h : c.Holds cur.data <;> cases c <;> simp only [Cond.Holds] at h <;>
        simp [blockSimStep, blockSimCore, hinv.pc_eq, hins_eq, hinv.ok, instrToFlat, hinv.regs_eq,
          tpc, Cond.Holds, h]
    | op o =>
      cases o with
      | const d v =>
        by_cases hfv : Fits q.w v
        · exact blockSimStep_iff_of_op_set d v hinv hpc_ins (by simp [Op.eval, Data.put, hfv]) rfl
            (by simp [blockSimStep, blockSimCore, hinv.pc_eq, hins_eq, hinv.ok, instrToFlat,
              hinv.w_eq, hfv])
        · refine blockSimStep_iff_of_fail ?_ fun nxt hn _ => by
            simp [Next, WordRAM.step, hpc_ins, Op.eval, Data.put, hfv] at hn
          simp [blockSimStep, blockSimCore, hinv.pc_eq, hins_eq, hinv.ok, instrToFlat, hinv.w_eq,
            hfv]
      | copy d s =>
        exact blockSimStep_iff_of_op_set d (cur.data.regs s) hinv hpc_ins (by simp [Op.eval]) rfl
          (by simp [blockSimStep, blockSimCore, hinv.pc_eq, hins_eq, hinv.ok, instrToFlat,
            hinv.regs_eq])
      | alu f d args => exact blockSimStep_iff_alu hinv hpc_ins hins_eq
      | load d addrReg =>
        have hlv := blockSimInv_memLookup hinv hend_sort (cur.data.regs addrReg)
        exact blockSimStep_iff_of_op_set d (cur.data.mem (cur.data.regs addrReg)) hinv hpc_ins
          (by simp [Op.eval]) (by simp [Op.probes, Probe.writes])
          (by simp [blockSimStep, blockSimCore, hinv.pc_eq, hins_eq, hinv.ok, instrToFlat,
            hinv.regs_eq, hlv])
      | store addrReg valReg => exact blockSimStep_iff_store hend_sort hinv hpc_ins hins_eq

private theorem blockSimStep_of_not_ok (prog : List FlatAddInstr) (st : BlockSimState)
    (h : st.ok = false) : blockSimStep prog st = st := by
  cases st
  simp_all [blockSimStep, blockSimCore]

private theorem blockSimStep_iter_iff
    (hend_sort : RAMSparseSnapshot.writesStrictlySorted q.endSnap.writes = true)
    (st₀ : BlockSimState) (s₀ : State r) (hinv₀ : BlockSimInv q st₀ s₀) (k : ℕ) :
    (((blockSimStep (progToFlat p))^[k] st₀).ok = true →
      ∃ s_k, RunsInWriteSet q.w p q.endSnap.addrSet s₀ s_k k ∧
        BlockSimInv q ((blockSimStep (progToFlat p))^[k] st₀) s_k) ∧
    (∀ s_k, RunsInWriteSet q.w p q.endSnap.addrSet s₀ s_k k →
      BlockSimInv q ((blockSimStep (progToFlat p))^[k] st₀) s_k) := by
  induction k with
  | zero =>
    exact ⟨fun _ => ⟨s₀, .refl s₀, hinv₀⟩, fun _ hr => by
      cases hr
      exact hinv₀⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨fun hok => ?_, fun _ hr => by
      cases hr with
      | tail hrun_prev hnext hwr =>
        exact (blockSimStep_step_iff hend_sort (ih.2 _ hrun_prev)).2 _ hnext hwr⟩
    have hprev_ok : ((blockSimStep (progToFlat p))^[k] st₀).ok = true := by
      cases h0 : ((blockSimStep (progToFlat p))^[k] st₀).ok
      · rw [blockSimStep_of_not_ok _ _ h0, h0] at hok
        cases hok
      · rfl
    obtain ⟨s_k, hrun_k, hinv_k⟩ := ih.1 hprev_ok
    obtain ⟨nxt, hnext, hwr, hinv_nxt⟩ := (blockSimStep_step_iff hend_sort hinv_k).1 hok
    exact ⟨nxt, hrun_k.tail hnext hwr, hinv_nxt⟩

private theorem blockSimStep_eq_of_fail (prog : List FlatAddInstr) (st : BlockSimState)
    (hfail : (blockSimStep prog st).ok = false) :
    blockSimStep prog st = { st with ok := false } := by
  unfold blockSimStep blockSimCore at hfail ⊢
  dsimp only at hfail ⊢
  set ins := prog.getD st.pc faultFlatInstr
  cases hok : st.ok
  · simp
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hfail ⊢
    match htag : ins.tag with
    | 0 | 2 | 5 =>
      simp only [htag] at hfail ⊢
      split_ifs at hfail ⊢ <;> simp_all
    | 1 | 3 | 4 | 6 | 7 | 8 => simp [htag] at hfail
    | _ + 9 => simp

private theorem blockSimInv_bounds (hend_wf : q.endSnap.WellFormed q.w)
    {st : BlockSimState} {s : State r}
    (hinv : BlockSimInv q st s) (hpc : s.pc ≤ maxProgPC (progToFlat p)) :
    BlockSimBounds p q st := by
  refine ⟨hinv.w_eq, hinv.inputTotalLen_eq, hinv.inputPrefix_eq, hinv.pc_eq ▸ hpc,
    by rw [hinv.regs_eq, List.length_ofFn], fun v hv => ?_,
    by simpa using congrArg List.length hinv.memTable_addrs, fun e he => ?_,
    fun e he => hinv.memTable_vals e he ▸ hinv.bounded.2 e.addr⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hinv.regs_eq ▸ hv)
    exact hinv.bounded.1 i
  · obtain ⟨e', he', hea⟩ := List.mem_map.mp (hinv.memTable_addrs ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
    exact hea ▸ hend_wf.addr_fit e' he'

/-- Every iterate `(blockSimStep (progToFlat p))^[k] st₀` preserves `BlockSimBounds`. -/
theorem blockSimStep_iter_bounds (hend_wf : q.endSnap.WellFormed q.w)
    (st₀ : BlockSimState) (s₀ : State r) (hinv₀ : BlockSimInv q st₀ s₀)
    (hpc₀ : s₀.pc ≤ maxProgPC (progToFlat p)) (k : ℕ) :
    BlockSimBounds p q ((blockSimStep (progToFlat p))^[k] st₀) := by
  induction k with
  | zero => exact blockSimInv_bounds hend_wf hinv₀ hpc₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases hok' : (blockSimStep (progToFlat p) ((blockSimStep (progToFlat p))^[k] st₀)).ok with
    | false =>
      rw [blockSimStep_eq_of_fail _ _ hok']
      exact { ih with }
    | true =>
      obtain ⟨s_k1, hrun_k1, hinv_k1⟩ :=
        (blockSimStep_iter_iff hend_wf.writes_sorted st₀ s₀ hinv₀ (k + 1)).1
          (by rwa [Function.iterate_succ_apply'])
      rw [Function.iterate_succ_apply'] at hinv_k1
      cases hrun_k1 with
      | tail _ hnext _ => exact blockSimInv_bounds hend_wf hinv_k1 (next_pc_le_maxProgPC hnext)

end SimulationCorrectness

/-! ### 2. Initial write table, static guard, and full `ramBlockDecider` -/

/-- Build the initial sparse write table over `q.endSnap.writes`'s addresses using `gatherByIndex`
and `gatherByKey`. -/
@[expose] def ramBlockInitTable {r : ℕ} (q : RAMBlockQuery r) : List RAMWriteEntry :=
  let endAddrs := q.endSnap.writes.map RAMWriteEntry.addr
  let baseVals := gatherByIndex q.w 0 (q.inputTotalLen :: q.inputPrefix) endAddrs
  let startVals := gatherByKey q.w (none : Option ℕ)
    (q.startSnap.writes.map fun e => (e.addr, some e.val)) endAddrs
  let initVals := List.zipWith (fun iv sv => sv.getD iv) baseVals startVals
  List.zipWith (fun a v => ⟨a, v⟩) endAddrs initVals

/-- Boolean static prefilter and well-formedness guard deciding `RAMBlockStaticOk`. -/
@[expose] def ramBlockStaticGuard {r : ℕ} (A_pow B_pow K_w : ℕ) (q : RAMBlockQuery r) : Bool :=
  let N := (encRAMBlockQuery r q).length
  let gSteps := decide (q.steps ^ A_pow ≤ (N + 1) ^ B_pow)
  let gWidth := decide (q.w ≤ K_w * (N.size + 1))
  let gFitsLen := decide (q.inputTotalLen.size ≤ q.w)
  let gPrefLen := decide (q.inputPrefix.length ≤ q.inputTotalLen)
  let gPrefFits := prefilterFrames q.w N (encList encNat q.inputPrefix)
  let gStartRegs := prefilterFrames q.w N (encFinFn r encNat q.startSnap.regs)
  let gEndRegs := prefilterFrames q.w N (encFinFn r encNat q.endSnap.regs)
  let gStartWrPre :=
      prefilterFrames (3 * q.w + 1) N (encList encRAMWriteEntry q.startSnap.writes)
  let gEndWrPre := prefilterFrames (3 * q.w + 1) N (encList encRAMWriteEntry q.endSnap.writes)
  if gSteps && gWidth && gFitsLen && gPrefLen && gPrefFits && gStartRegs && gEndRegs &&
      gStartWrPre && gEndWrPre then
    if checkWritesWF q.w q.startSnap.writes && checkWritesWF q.w q.endSnap.writes then
      (gatherByKey q.w false (q.endSnap.writes.map fun e => (e.addr, true))
        (q.startSnap.writes.map RAMWriteEntry.addr)).all id
    else false
  else false

/-- Total Boolean decider for `RAMBlockLang p A_pow B_pow K_w`. -/
@[expose] def ramBlockDecider {r : ℕ} (p : Program .additive r) (A_pow B_pow K_w : ℕ)
    (q : RAMBlockQuery r) : Bool :=
  if ramBlockStaticGuard A_pow B_pow K_w q then
    let initMem := ramBlockInitTable q
    if q.steps == 0 then
      (q.startSnap.pc == q.endSnap.pc) &&
      (List.ofFn q.startSnap.regs == List.ofFn q.endSnap.regs) &&
      (initMem == q.endSnap.writes)
    else if decide (q.startSnap.pc < p.length) then
      let st₀ : BlockSimState :=
        ⟨true, q.w, q.inputTotalLen, q.inputPrefix, q.startSnap.pc,
          List.ofFn q.startSnap.regs, initMem⟩
      let fin := (blockSimStep (progToFlat p))^[q.steps] st₀
      fin.ok && (fin.pc == q.endSnap.pc) &&
      (fin.regs == List.ofFn q.endSnap.regs) &&
      (fin.memTable == q.endSnap.writes)
    else false
  else false

section DeciderCorrectness

private theorem gatherByKey_writes_eq {β : Type} {w : ℕ} (d : β) (f : RAMWriteEntry → β)
    {ds qs : List RAMWriteEntry}
    (hds_sort : RAMSparseSnapshot.writesStrictlySorted ds = true)
    (hds_fit : ∀ e ∈ ds, Fits w e.addr) (hqs_fit : ∀ e ∈ qs, Fits w e.addr) :
    gatherByKey w d (ds.map fun e => (e.addr, f e)) (qs.map RAMWriteEntry.addr) =
      (qs.map RAMWriteEntry.addr).map fun a =>
        (ds.find? fun e => decide (e.addr = a)).elim d f := by
  have hnd : ((ds.map fun e => (e.addr, f e)).map Prod.fst).Nodup := by
    rw [List.map_map]
    exact nodup_map_addr_of_strictlySorted _ hds_sort
  rw [gatherByKey_eq w d _ _ hnd
    (fun _ hp => let ⟨e, he, h⟩ := List.mem_map.mp hp; h ▸ hds_fit e he)
    (fun _ ha => let ⟨e, he, h⟩ := List.mem_map.mp ha; h ▸ hqs_fit e he)]
  refine List.map_congr_left fun a _ => ?_
  rw [List.find?_map, Option.elim_map]
  dsimp only [Function.comp_def]
  congr 2

private theorem ramBlockInitTable_spec {r : ℕ} (q : RAMBlockQuery r)
    (hfitLen : Fits q.w q.inputTotalLen)
    (hprefLen : q.inputPrefix.length ≤ q.inputTotalLen)
    (hstart : q.startSnap.WellFormed q.w) (hend : q.endSnap.WellFormed q.w) :
    (ramBlockInitTable q).map RAMWriteEntry.addr = q.endSnap.writes.map RAMWriteEntry.addr ∧
    ∀ e ∈ ramBlockInitTable q,
      e.val = (q.startSnap.toStatePref q.inputTotalLen q.inputPrefix).data.mem e.addr := by
  unfold ramBlockInitTable
  dsimp only
  have htab_len : (q.inputTotalLen :: q.inputPrefix).length ≤ 2 ^ q.w :=
    Nat.succ_le_of_lt (lt_of_le_of_lt hprefLen hfitLen)
  have hend_lt : ∀ a ∈ q.endSnap.writes.map RAMWriteEntry.addr, a < 2 ^ q.w := fun _ ha =>
    let ⟨e, he, h⟩ := List.mem_map.mp ha; h ▸ hend.addr_fit e he
  rw [gatherByIndex_eq q.w 0 (q.inputTotalLen :: q.inputPrefix) _ htab_len hend_lt,
    gatherByKey_writes_eq (none : Option ℕ) (fun e => some e.val) hstart.writes_sorted
      hstart.addr_fit hend.addr_fit]
  have hzip_eq : ∀ (xs : List ℕ) (f : ℕ → ℕ) (g : ℕ → Option ℕ),
      List.zipWith (fun a v => (⟨a, v⟩ : RAMWriteEntry)) xs
        (List.zipWith (fun iv sv => sv.getD iv) (xs.map f) (xs.map g)) =
      xs.map fun a => ⟨a, (g a).getD (f a)⟩ := by
    intro xs f g
    induction xs with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]
  rw [hzip_eq]
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
  dsimp only [RAMSparseSnapshot.toStatePref]
  rw [applyWrites_eq_of_strictlySorted _ _ hstart.writes_sorted a]
  cases q.startSnap.writes.find? (fun x => decide (x.addr = a)) <;> cases a <;> rfl

private theorem ramBlock_addrSet_subset_iff {r : ℕ} (q : RAMBlockQuery r)
    (hsw : q.startSnap.WellFormed q.w) (hew : q.endSnap.WellFormed q.w) :
    (gatherByKey q.w false (q.endSnap.writes.map fun e => (e.addr, true))
      (q.startSnap.writes.map RAMWriteEntry.addr)).all id = true ↔
      q.startSnap.addrSet ⊆ q.endSnap.addrSet := by
  rw [gatherByKey_writes_eq false (fun _ => true) hew.writes_sorted hew.addr_fit hsw.addr_fit,
    List.all_map]
  simp only [List.all_eq_true, Function.comp_apply, id_eq,
    Finset.subset_iff, RAMSparseSnapshot.addrSet, List.mem_toFinset]
  refine forall₂_congr fun a _ => ?_
  cases hf : q.endSnap.writes.find? (fun e => decide (e.addr = a)) with
  | none =>
    simp [(find?_addr_eq_none_iff q.endSnap.writes a).mp hf]
  | some e =>
    simp [List.mem_map.mpr ⟨e, List.mem_of_find?_eq_some hf, find?_addr_some hf⟩]

private theorem prefilterFrames_encNat_iff {w N : ℕ} {xs : List ℕ} (hlen : xs.length ≤ N) :
    prefilterFrames w N (encList encNat xs) = true ↔ ∀ v ∈ xs, Fits w v := by
  rw [prefilterFrames_encList_iff encNat xs hlen]
  simp [encNat_apply, Nat.size_eq_bits_len, Nat.size_le, Fits]

/-- Exact specification of `ramBlockStaticGuard`: it decides `RAMBlockStaticOk`. -/
theorem ramBlockStaticGuard_iff {r : ℕ} {A_pow B_pow K_w : ℕ} (q : RAMBlockQuery r) :
    ramBlockStaticGuard A_pow B_pow K_w q = true ↔ RAMBlockStaticOk A_pow B_pow K_w q := by
  unfold ramBlockStaticGuard
  dsimp only
  set N := (encRAMBlockQuery r q).length
  have hlen_pref : q.inputPrefix.length ≤ N :=
    (length_le_length_encList encNat _).trans (encRAMBlockQuery_inputPrefix_length_le r q)
  have hlen_snap : ∀ (s : RAMSparseSnapshot r), (encRAMSparseSnapshot r s).length ≤ N →
      (List.ofFn s.regs).length ≤ N ∧ s.writes.length ≤ N := fun s hs =>
    ⟨(length_le_length_encList encNat _).trans ((encRAMSparseSnapshot_regs_length_le r s).trans hs),
     (length_le_length_encList encRAMWriteEntry _).trans
       ((encRAMSparseSnapshot_writes_length_le r s).trans hs)⟩
  obtain ⟨hlen_sregs, hlen_swr⟩ := hlen_snap _ (encRAMBlockQuery_startSnap_length_le r q)
  obtain ⟨hlen_eregs, hlen_ewr⟩ := hlen_snap _ (encRAMBlockQuery_endSnap_length_le r q)
  have hregs_iff : ∀ (regs : Fin r → ℕ), (List.ofFn regs).length ≤ N →
      (prefilterFrames q.w N (encFinFn r encNat regs) = true ↔
        ∀ i : Fin r, Fits q.w (regs i)) := fun regs hlen => by
    change prefilterFrames q.w N (encList encNat (List.ofFn regs)) = true ↔ _
    rw [prefilterFrames_encNat_iff hlen]
    simp [List.mem_ofFn]
  simp only [Bool.ite_false_right_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.size_le,
    prefilterFrames_encNat_iff hlen_pref, hregs_iff _ hlen_sregs, hregs_iff _ hlen_eregs,
    prefilterFrames_encList_iff encRAMWriteEntry _ hlen_swr,
    prefilterFrames_encList_iff encRAMWriteEntry _ hlen_ewr, checkWritesWF_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩, _⟩, _⟩, ⟨⟨hsw1, hsw2, hsw3⟩,
        ⟨hew1, hew2, hew3⟩⟩, hsub⟩
    have hsw : q.startSnap.WellFormed q.w := ⟨hs6, hsw1, hsw2, hsw3⟩
    have hew : q.endSnap.WellFormed q.w := ⟨hs7, hew1, hew2, hew3⟩
    exact ⟨hs1, hs2, hs3, hs4, hs5, hsw, hew, (ramBlock_addrSet_subset_iff q hsw hew).mp hsub⟩
  · intro hok
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hok.steps_le, hok.w_le⟩, hok.inputTotalLen_fits⟩, hok.inputPrefix_len_le⟩,
      hok.inputPrefix_fits⟩, hok.start_wf.regs_fit⟩, hok.end_wf.regs_fit⟩,
      fun e he => length_encRAMWriteEntry_le q.w e (hok.start_wf.addr_fit e he)
        (hok.start_wf.val_fit e he)⟩,
      fun e he => length_encRAMWriteEntry_le q.w e (hok.end_wf.addr_fit e he)
        (hok.end_wf.val_fit e he)⟩,
      ⟨⟨hok.start_wf.writes_sorted, hok.start_wf.addr_fit, hok.start_wf.val_fit⟩,
        ⟨hok.end_wf.writes_sorted, hok.end_wf.addr_fit, hok.end_wf.val_fit⟩⟩,
      (ramBlock_addrSet_subset_iff q hok.start_wf hok.end_wf).mpr hok.addrSet_subset⟩

private theorem blockSimInv_match_iff {r : ℕ} {q : RAMBlockQuery r}
    (hew : q.endSnap.WellFormed q.w) {st : BlockSimState} {s : State r}
    (hinv : BlockSimInv q st s) :
    ((st.pc == q.endSnap.pc) && (st.regs == List.ofFn q.endSnap.regs) &&
      (st.memTable == q.endSnap.writes)) = true ↔
      s = q.endSnap.toStatePref q.inputTotalLen q.inputPrefix := by
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hpc, hregs⟩, hmem⟩
    ext
    · exact hinv.pc_eq.symm.trans hpc
    · exact congrFun (List.ofFn_injective (hinv.regs_eq.symm.trans hregs)) _
    · rename_i addr
      dsimp only [RAMSparseSnapshot.toStatePref]
      rw [applyWrites_eq_of_strictlySorted _ _ hew.writes_sorted addr]
      cases hf : q.endSnap.writes.find? (fun e => decide (e.addr = addr)) with
      | some e =>
        rw [← find?_addr_some hf, ← hinv.memTable_vals e (hmem ▸ List.mem_of_find?_eq_some hf)]
      | none =>
        have hnot : addr ∉ q.endSnap.addrSet := by
          simpa [RAMSparseSnapshot.addrSet] using
            (find?_addr_eq_none_iff q.endSnap.writes addr).mp hf
        exact hinv.outside_eq addr hnot
  · rintro rfl
    refine ⟨⟨hinv.pc_eq, hinv.regs_eq⟩,
      List.ext_getElem (by simpa using congrArg List.length hinv.memTable_addrs)
        fun j hj1 hj2 => ?_⟩
    have ha_eq : st.memTable[j].addr = q.endSnap.writes[j].addr := by
      have := congrArg (fun l => l[j]?) hinv.memTable_addrs
      simpa [hj1, hj2] using this
    have hv_eq : st.memTable[j].val = q.endSnap.writes[j].val := by
      have hfind : q.endSnap.writes.find? (fun e => decide (e.addr = q.endSnap.writes[j].addr)) =
          some q.endSnap.writes[j] := by
        rw [List.find?_eq_some_iff_getElem]
        refine ⟨by simp, j, hj2, rfl, fun k hkj => ?_⟩
        have hnd := List.nodup_iff_injective_getElem.mp
          (nodup_map_addr_of_strictlySorted _ hew.writes_sorted)
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro h
        have hkj' : k = j := by
          simpa using congrArg Fin.val
            (@hnd ⟨k, by simpa using lt_trans hkj hj2⟩ ⟨j, by simpa using hj2⟩ (by simpa using h))
        omega
      rw [hinv.memTable_vals _ (List.getElem_mem hj1), ha_eq]
      simp [RAMSparseSnapshot.toStatePref, applyWrites_eq_of_strictlySorted _ _ hew.writes_sorted,
        hfind]
    exact congr (congrArg RAMWriteEntry.mk ha_eq) hv_eq

/-- Initial `BlockSimState` built from `ramBlockInitTable q` satisfies `BlockSimInv`. -/
theorem ramBlockInitState_inv {r : ℕ} (q : RAMBlockQuery r)
    (hfitLen : Fits q.w q.inputTotalLen)
    (hprefLen : q.inputPrefix.length ≤ q.inputTotalLen)
    (hprefFit : ∀ v ∈ q.inputPrefix, Fits q.w v)
    (hsw : q.startSnap.WellFormed q.w) (hew : q.endSnap.WellFormed q.w)
    (hsub : q.startSnap.addrSet ⊆ q.endSnap.addrSet) :
    BlockSimInv q ⟨true, q.w, q.inputTotalLen, q.inputPrefix, q.startSnap.pc,
      List.ofFn q.startSnap.regs, ramBlockInitTable q⟩
      (q.startSnap.toStatePref q.inputTotalLen q.inputPrefix) := by
  obtain ⟨haddrs, hvals⟩ := ramBlockInitTable_spec q hfitLen hprefLen hsw hew
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, haddrs, hvals, ⟨hsw.regs_fit, fun addr => ?_⟩,
    fun addr ha => ?_⟩
  · dsimp only [RAMSparseSnapshot.toStatePref]
    rw [applyWrites_eq_of_strictlySorted _ _ hsw.writes_sorted addr]
    cases hf : q.startSnap.writes.find? (fun e => decide (e.addr = addr)) with
    | some e => exact hsw.val_fit e (List.mem_of_find?_eq_some hf)
    | none =>
      cases addr with
      | zero => exact hfitLen
      | succ j =>
        dsimp only [RAMSparseSnapshot.initMemOfPrefix]
        rw [List.getD_eq_getElem?_getD]
        cases hg : q.inputPrefix[j]? with
        | none => exact Nat.two_pow_pos q.w
        | some v => exact hprefFit v (List.mem_of_getElem? hg)
  · dsimp only [RAMSparseSnapshot.toStatePref]
    rw [applyWrites_eq_of_strictlySorted _ _ hsw.writes_sorted addr]
    have hnone : q.startSnap.writes.find? (fun e => decide (e.addr = addr)) = none :=
      (find?_addr_eq_none_iff q.startSnap.writes addr).mpr fun h =>
        ha (hsub (List.mem_toFinset.mpr h))
    rw [hnone]

/-- Exact correctness of `ramBlockDecider` for `RAMBlockLang`. -/
theorem ramBlockDecider_iff {r : ℕ} (p : Program .additive r) (A_pow B_pow K_w : ℕ)
    (q : RAMBlockQuery r) :
    ramBlockDecider p A_pow B_pow K_w q = true ↔ q ∈ RAMBlockLang p A_pow B_pow K_w := by
  unfold ramBlockDecider RAMBlockLang
  simp only [Set.mem_ofPred_eq, Bool.ite_false_right_eq_true, ramBlockStaticGuard_iff]
  refine and_congr_right fun hok => ?_
  have hinv₀ := ramBlockInitState_inv q hok.inputTotalLen_fits hok.inputPrefix_len_le
    hok.inputPrefix_fits hok.start_wf hok.end_wf hok.addrSet_subset
  cases hst : q.steps with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte, blockSimInv_match_iff hok.end_wf hinv₀]
    exact ⟨fun heq => heq ▸ .refl _, fun hr => Runs.det (.refl _) hr.runs⟩
  | succ m =>
    have hne : (m + 1 == 0) = false := beq_eq_false_iff_ne.2 (Nat.succ_ne_zero m)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.ite_false_right_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨_, hfin⟩
      simp only [Bool.and_eq_true] at hfin
      obtain ⟨⟨⟨hf_ok, hf_pc⟩, hf_regs⟩, hf_mem⟩ := hfin
      obtain ⟨s_fin, hrun, hinv_fin⟩ :=
        (blockSimStep_iter_iff (p := p) hok.end_wf.writes_sorted _ _ hinv₀ (m + 1)).1 hf_ok
      have heq := (blockSimInv_match_iff hok.end_wf hinv_fin).mp (by
        simp only [Bool.and_eq_true, hf_pc, hf_regs, hf_mem, and_self])
      exact heq ▸ hrun
    · intro hrun
      refine ⟨?_, ?_⟩
      · by_contra hge
        obtain ⟨_, h1, _⟩ := RunsInWriteSet.split (m₁ := 1) (m₂ := m)
          (by simpa [Nat.add_comm] using hrun)
        rcases h1 with _ | ⟨⟨⟩, hnext, _⟩
        simp [Next, WordRAM.step, RAMSparseSnapshot.toStatePref,
          List.getElem?_eq_none (by omega : p.length ≤ q.startSnap.pc)] at hnext
      · have hinv_fin :=
          (blockSimStep_iter_iff (p := p) hok.end_wf.writes_sorted _ _ hinv₀ (m + 1)).2 _ hrun
        have hm_ok := (blockSimInv_match_iff hok.end_wf hinv_fin).mpr rfl
        simp only [Bool.and_eq_true] at hm_ok ⊢
        exact ⟨⟨⟨hinv_fin.ok, hm_ok.1.1⟩, hm_ok.1.2⟩, hm_ok.2⟩

end DeciderCorrectness

end Cslib.WordRAM
