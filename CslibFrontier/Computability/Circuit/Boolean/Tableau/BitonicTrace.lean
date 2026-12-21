/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.XorLayer
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Nondeterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-!
# Memory-Checked `NTIME(2^m)` Trace Equivalence via Bitonic Sorting

This module provides the combinatorial core of Williams's Fact 3.1 quasilinear succinct 3-CNF
reduction for `NTIME(2^n)` ([Williams2014]), reusing the parallel XOR-mask Batcher bitonic sorting
network from `CslibFrontier.Algorithms.Lean.Sort.Bitonic.XorLayer`
(`Cslib.BitonicSort.numBitonicLayers`, `Cslib.BitonicSort.bitonicLayerParams`,
`Cslib.BitonicSort.bitonicDir`, `Cslib.BitonicSort.xorBitonicLayer`,
`Cslib.BitonicSort.xorBitonicSort`).

For any `k`-work-tape `MultiTapeNTM`, input `x : List Bool`, and `m ≥ 1`, a computation path of
length `2 ^ m - 1` ending halted with output `[true]` exists if and only if there exists a
`BitonicTraceWitness` satisfying purely local step, input-read, XOR-mask Bitonic-layer, and sorted
adjacent-memory constraints.

## Main definitions

* `Cslib.Circuits.Boolean.Tableau.outView`, `Cslib.Circuits.Boolean.Tableau.outViewStep`:
  3-state finite automaton tracking whether the write-only output tape is `[]`, `[true]`, or other.
* `Cslib.Circuits.Boolean.Tableau.inputSymAt`: symbol on the read-only input tape at a shifted
  position.
* `Cslib.Circuits.Boolean.Tableau.ValidTrans`: type of valid running or halting transitions of a
  `MultiTapeNTM`.
* `Cslib.Circuits.Boolean.Tableau.TapeRec`, `Cslib.Circuits.Boolean.Tableau.tapeRecKey`,
  `Cslib.Circuits.Boolean.Tableau.BitonicTraceWitness`,
  `Cslib.Circuits.Boolean.Tableau.BitonicTraceWitness.Valid`: work-tape records, their
  lexicographic `(pos, time)` sorting key, and memory-checked trace witnesses.

## Main results

* `Cslib.Circuits.Boolean.Tableau.acceptsAtTime_iff_exists_bitonicTraceWitness`: exact equivalence
  between `2 ^ m - 1`-step accepting NTM computation paths and valid `BitonicTraceWitness`es.

## References

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*, Fact 3.1][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.Tableau

open Turing MultiTapeNTM Cslib.BitonicSort

/-! ### Finite Automaton for Output `[true]` and Valid NTM Transitions -/

/-- Three-state summary of the write-only output tape: `0` = `[]`, `1` = `[true]`, `2` = other. -/
@[expose] def outView : List Bool → Fin 3
  | [] => 0
  | [true] => 1
  | _ => 2

/-- One-step update of `outView` when emitting `o : Option Bool`. -/
@[expose] def outViewStep (v : Fin 3) (o : Option Bool) : Fin 3 :=
  match v, o with
  | 0, none => 0
  | 0, some true => 1
  | 0, some false => 2
  | 1, none => 1
  | 1, some _ => 2
  | 2, _ => 2

theorem outView_append_toList (l : List Bool) (o : Option Bool) :
    outView (l ++ o.toList) = outViewStep (outView l) o := by
  rcases l with _ | ⟨a, _ | ⟨b, tl⟩⟩
  · rcases o with _ | (_ | _) <;> rfl
  · cases a <;> cases o <;> rfl
  · cases o <;> simp only [Option.toList, List.cons_append, outView, outViewStep]

theorem outView_eq_one_iff (l : List Bool) : outView l = 1 ↔ l = [true] := by
  rcases l with _ | ⟨_ | _, _ | ⟨_, _⟩⟩ <;> simp [outView]

/-- Symbol on the read-only input tape `x` at shifted position `pos : ℕ` (`0` and `x.length + 1`
are blank, `1 ≤ pos ≤ x.length` reads `some x[pos - 1]`). -/
@[expose] def inputSymAt (x : List Bool) (pos : ℕ) : Option Bool :=
  if h1 : pos = 0 then none
  else if h2 : pos < x.length + 1 then some (x[pos - 1]'(by omega))
  else none

theorem inputSymAt_eq_cfg_inputSymbol {k : ℕ} {State : Type*} {x : List Bool}
    (cfg : Cfg k Bool State x) :
    inputSymAt x cfg.inputPos.val = cfg.inputSymbol := by
  dsimp only [inputSymAt]
  split_ifs with h1 h2
  · exact (inputSymbol_eq_none_of_boundary (.inl h1)).symm
  · exact (inputSymbolInner (cfg.inputPos.val - 1) (by omega) (by omega)).symm
  · exact (inputSymbol_eq_none_of_boundary
      (.inr (Nat.eq_of_le_of_lt_succ (Nat.not_lt.1 h2) cfg.inputPos.isLt))).symm

/-- Valid transition record of a `MultiTapeNTM k Bool State`: either a running step satisfying
`ntm.Tr`, or a halted self-loop (`curState = none`, no moves, no writes, no output). -/
structure ValidTrans {k : ℕ} {State : Type*} (ntm : MultiTapeNTM k Bool State) where
  /-- Current control state (`none` for a halted self-loop). -/
  curState : Option State
  /-- Input-tape symbol read at this step (`none` for blank). -/
  inSym : Option Bool
  /-- Work-tape symbols read on all `k` work tapes. -/
  workSyms : Fin k → Option Bool
  /-- Transition action taken from `(curState, inSym, workSyms)`. -/
  action : Action k Bool State
  valid : match curState with
    | none =>
      action.state = none ∧ action.inputTape = 0 ∧ action.output = none ∧
      ∀ j, action.workTapes j = (none, 0)
    | some q => ntm.Tr q inSym workSyms action

/-- The written work-tape symbol of a transition on tape `j`: keeps `workSyms j` if the action does
not overwrite, otherwise writes the new symbol. -/
@[expose] def ValidTrans.writtenSym {k : ℕ} {State : Type*} {ntm : MultiTapeNTM k Bool State}
    (tr : ValidTrans ntm) (j : Fin k) : Option Bool :=
  (tr.action.workTapes j).1.getD (tr.workSyms j)

/-- A work-tape record entering the Bitonic sorting network:
`(shiftedPos, time, readSym, writtenSym)`. -/
@[ext]
structure TapeRec (m : ℕ) where
  /-- Shifted work-tape head position (`workTapePos + 2 ^ m`). -/
  pos : Fin (2 ^ (m + 1))
  /-- Execution step index. -/
  time : Fin (2 ^ m)
  /-- Symbol read at `(pos, time)`. -/
  readSym : Option Bool
  /-- Symbol written at `(pos, time)`. -/
  writtenSym : Option Bool

/-- Lexicographic key `(shiftedPos, time)` of a `TapeRec m`, encoded as a single natural number
`pos * 2 ^ m + time`. -/
@[expose] def tapeRecKey {m : ℕ} (r : TapeRec m) : ℕ :=
  r.pos.val * 2 ^ m + r.time.val

/-- Memory-checked `2 ^ m`-step witness for `ntm` on input `x`. -/
structure BitonicTraceWitness {k : ℕ} {State : Type*} (ntm : MultiTapeNTM k Bool State)
    (x : List Bool) (m : ℕ) where
  /-- Valid transition executed at each time step `t < 2 ^ m`. -/
  trans : Fin (2 ^ m) → ValidTrans ntm
  /-- Output-tape view (`0`: empty, `1`: `[true]`, `2`: other) at each step. -/
  outV : Fin (2 ^ m) → Fin 3
  /-- Input-tape head position at each step. -/
  inPos : Fin (2 ^ m) → Fin (x.length + 2)
  /-- Shifted work-tape head position (`pos + 2 ^ m`) for each tape `j` and step. -/
  workPos : Fin k → Fin (2 ^ m) → Fin (2 ^ (m + 1))
  /-- Intermediate tape-record arrays across all layers of the bitonic sorting network. -/
  sortLayer : Fin k → Fin (numBitonicLayers m + 1) → Fin (2 ^ m) → TapeRec m

/-- Purely local validity predicate for `BitonicTraceWitness`. -/
structure BitonicTraceWitness.Valid {k : ℕ} {State : Type*} {ntm : MultiTapeNTM k Bool State}
    {x : List Bool} {m : ℕ} (hm : 1 ≤ m) (w : BitonicTraceWitness ntm x m) : Prop where
  init_state : (w.trans ⟨0, Nat.two_pow_pos m⟩).curState = some ntm.q₀
  init_outV : w.outV ⟨0, Nat.two_pow_pos m⟩ = 0
  init_inPos : w.inPos ⟨0, Nat.two_pow_pos m⟩ = 1
  init_workPos : ∀ j, (w.workPos j ⟨0, Nat.two_pow_pos m⟩).val = 2 ^ m
  accept_state : (w.trans ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos⟩).curState = none
  accept_outV : w.outV ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos⟩ = 1
  step_state : ∀ (t : ℕ) (ht : t + 1 < 2 ^ m),
    (w.trans ⟨t + 1, ht⟩).curState = (w.trans ⟨t, by omega⟩).action.state
  step_outV : ∀ (t : ℕ) (ht : t + 1 < 2 ^ m),
    w.outV ⟨t + 1, ht⟩ = outViewStep (w.outV ⟨t, by omega⟩) (w.trans ⟨t, by omega⟩).action.output
  step_inPos : ∀ (t : ℕ) (ht : t + 1 < 2 ^ m),
    w.inPos ⟨t + 1, ht⟩ =
      moveInputPos (w.inPos ⟨t, by omega⟩) (w.trans ⟨t, by omega⟩).action.inputTape
  step_workPos : ∀ (j : Fin k) (t : ℕ) (ht : t + 1 < 2 ^ m),
    ((w.workPos j ⟨t + 1, ht⟩).val : ℤ) =
      ((w.workPos j ⟨t, by omega⟩).val : ℤ) + ((w.trans ⟨t, by omega⟩).action.workTapes j).2
  in_read : ∀ t : Fin (2 ^ m), (w.trans t).inSym = inputSymAt x (w.inPos t).val
  layer0 : ∀ (j : Fin k) (t : Fin (2 ^ m)),
    w.sortLayer j 0 t =
      ⟨w.workPos j t, t, (w.trans t).workSyms j, (w.trans t).writtenSym j⟩
  layer_step : ∀ (j : Fin k) (ℓ : Fin (numBitonicLayers m)),
    let p := (bitonicLayerParams m)[ℓ.val]'(ℓ.isLt.trans_eq (length_bitonicLayerParams m).symm)
    w.sortLayer j ℓ.succ =
      xorBitonicLayer tapeRecKey m (bitonicDir m true p.1) (p.1 - p.2)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (mem_bitonicLayerParams_lt (List.getElem_mem _)).1)
        (w.sortLayer j ℓ.castSucc)
  sorted_first : ∀ j : Fin k,
    (w.sortLayer j (Fin.last _) ⟨0, Nat.two_pow_pos m⟩).readSym = none
  sorted_adj : ∀ (j : Fin k) (u : ℕ) (hu : u + 1 < 2 ^ m),
    let prev := w.sortLayer j (Fin.last _) ⟨u, by omega⟩
    let curr := w.sortLayer j (Fin.last _) ⟨u + 1, hu⟩
    curr.readSym = if curr.pos = prev.pos then prev.writtenSym else none

/-! ### Bidirectional Memory-Consistency Characterization -/

/-- Symbol last written to cell `z` strictly before step `t`, or `none` if never visited before
step `t`. -/
private def lastWriteAt {α β : Type*} [DecidableEq α] {N : ℕ}
    (pos : Fin N → α) (written : Fin N → Option β) (z : α) : (t : ℕ) → t ≤ N → Option β
  | 0, _ => none
  | t + 1, ht =>
    if pos ⟨t, ht⟩ = z then written ⟨t, ht⟩
    else lastWriteAt pos written z t (Nat.le_of_succ_le ht)

private theorem lastWriteAt_eq_none {α β : Type*} [DecidableEq α] {N : ℕ}
    {pos : Fin N → α} {written : Fin N → Option β} {z : α} {t : ℕ} (ht : t ≤ N)
    (h : ∀ s : Fin N, s.val < t → pos s ≠ z) :
    lastWriteAt pos written z t ht = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [lastWriteAt, ite_eq_right (h ⟨t, ht⟩ (Nat.lt_succ_self t))]
    exact ih (Nat.le_of_succ_le ht) fun s hs => h s (Nat.lt_succ_of_lt hs)

private theorem lastWriteAt_eq_of_last {α β : Type*} [DecidableEq α] {N : ℕ}
    {pos : Fin N → α} {written : Fin N → Option β} {z : α} {t : ℕ} (ht : t ≤ N)
    {t₁ : Fin N} (ht₁ : t₁.val < t) (hpos : pos t₁ = z)
    (hgap : ∀ s : Fin N, t₁.val < s.val → s.val < t → pos s ≠ z) :
    lastWriteAt pos written z t ht = written t₁ := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [lastWriteAt]
    by_cases heq : t₁.val = t
    · rw [show (⟨t, ht⟩ : Fin N) = t₁ from Fin.ext heq.symm, ite_eq_left hpos]
    · have hlt : t₁.val < t := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 ht₁) heq
      rw [ite_eq_right (hgap ⟨t, ht⟩ hlt (Nat.lt_succ_self t))]
      exact ih (Nat.le_of_succ_le ht) hlt fun s h1 h2 => hgap s h1 (Nat.lt_succ_of_lt h2)

private theorem lastWriteAt_congr_pos {α₁ α₂ β : Type*} [DecidableEq α₁] [DecidableEq α₂]
    {N : ℕ} {pos₁ : Fin N → α₁} {pos₂ : Fin N → α₂} {written : Fin N → Option β}
    {z₁ : α₁} {z₂ : α₂} {t : ℕ} (ht : t ≤ N)
    (hiff : ∀ s : Fin N, s.val < t → (pos₁ s = z₁ ↔ pos₂ s = z₂)) :
    lastWriteAt pos₁ written z₁ t ht = lastWriteAt pos₂ written z₂ t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [lastWriteAt, hiff ⟨t, ht⟩ (Nat.lt_succ_self t)]
    split_ifs <;> first
      | rfl
      | exact ih (Nat.le_of_succ_le ht) fun s hs => hiff s (Nat.lt_succ_of_lt hs)

private theorem tapeRecKey_lt_iff {m : ℕ} (r₁ r₂ : TapeRec m) :
    tapeRecKey r₁ < tapeRecKey r₂ ↔
      r₁.pos < r₂.pos ∨ (r₁.pos = r₂.pos ∧ r₁.time < r₂.time) := by
  dsimp only [tapeRecKey]
  have h1 := r₁.time.isLt
  have h2 := r₂.time.isLt
  rcases lt_trichotomy r₁.pos r₂.pos with hlt | heq | hgt
  · have := Nat.succ_mul r₁.pos.val (2 ^ m) ▸ Nat.mul_le_mul_right (2 ^ m) hlt
    exact iff_of_true (by omega) (.inl hlt)
  · simp only [heq, Nat.add_lt_add_iff_left, lt_self_iff_false, false_or, true_and, Fin.lt_def]
  · have := Nat.succ_mul r₂.pos.val (2 ^ m) ▸ Nat.mul_le_mul_right (2 ^ m) hgt
    exact iff_of_false (by omega) (by simp [hgt.not_gt, hgt.ne'])

private theorem apply_workTapes_eq_ite {k : ℕ} {State : Type*} {ntm : MultiTapeNTM k Bool State}
    {x : List Bool} (tr : ValidTrans ntm) (cfg : Cfg k Bool State x) (j : Fin k) (z : ℤ)
    (hwk : tr.workSyms j = cfg.workTapeSymbols j) :
    (tr.action.apply cfg).workTapes j z =
      if cfg.workTapePos j = z then tr.writtenSym j else cfg.workTapes j z := by
  rw [Action.apply_workTapes_eq_ite]
  by_cases hz : cfg.workTapePos j = z
  · simp [hz, ValidTrans.writtenSym, hwk, Cfg.workTapeSymbols]
  · simp [hz, Ne.symm hz]

private theorem ValidTrans.apply_of_halted {k : ℕ} {State : Type*}
    {ntm : MultiTapeNTM k Bool State} {x : List Bool} (tr : ValidTrans ntm)
    (c : Cfg k Bool State x) (htr : tr.curState = none) (hc : c.state = none) :
    tr.action.apply c = c := by
  obtain ⟨has, hai, hao, haw⟩ := htr ▸ tr.valid
  ext <;> simp [has, hc, hai, hao, haw]

private theorem ValidTrans.step_iff {k : ℕ} {State : Type*}
    {ntm : MultiTapeNTM k Bool State} {x : List Bool} {c c' : Cfg k Bool State x} :
    ntm.Step c c' ↔ ∃ tr : ValidTrans ntm, tr.curState = c.state ∧ tr.inSym = c.inputSymbol ∧
      tr.workSyms = c.workTapeSymbols ∧ tr.action.apply c = c' := by
  constructor
  · intro hstep
    rcases hq : c.state with _ | q
    · exact ⟨⟨none, _, _, ⟨0, fun _ => (none, 0), none, none⟩, rfl, rfl, rfl, fun _ => rfl⟩,
        rfl, rfl, rfl,
        (ValidTrans.apply_of_halted _ _ rfl hq).trans ((step_of_halt hq).1 hstep).symm⟩
    · simp only [MultiTapeNTM.Step, hq] at hstep
      obtain ⟨act, hTr, ha⟩ := hstep
      exact ⟨⟨some q, _, _, act, hTr⟩, rfl, rfl, rfl, ha.symm⟩
  · rintro ⟨tr, hst, hin, hwk, rfl⟩
    rcases hq : tr.curState with _ | q
    · exact (step_of_halt (hst.symm.trans hq)).2 (tr.apply_of_halted _ hq (hst.symm.trans hq))
    · have hTr := tr.valid
      rw [hq] at hTr
      simp only [MultiTapeNTM.Step, ← hst, hq]
      exact ⟨tr.action, by rwa [← hin, ← hwk], rfl⟩

/-- The local first/adjacent memory checks on `xorBitonicSort tapeRecKey m true init` hold if and
only if every record's `readSym` equals the last `writtenSym` at the same position before its
step. -/
private theorem sorted_mem_checks_iff {m : ℕ} (init : Fin (2 ^ m) → TapeRec m)
    (htime : ∀ t, (init t).time = t) :
    let sorted := xorBitonicSort tapeRecKey m true init
    ((sorted ⟨0, Nat.two_pow_pos m⟩).readSym = none ∧
     ∀ (u : ℕ) (hu : u + 1 < 2 ^ m),
       let prev := sorted ⟨u, by omega⟩
       let curr := sorted ⟨u + 1, hu⟩
       curr.readSym = if curr.pos = prev.pos then prev.writtenSym else none) ↔
    ∀ t : Fin (2 ^ m),
      (init t).readSym =
        lastWriteAt (fun s => (init s).pos) (fun s => (init s).writtenSym)
          (init t).pos t.val t.isLt.le := by
  intro sorted
  have hperm : (List.ofFn sorted).Perm (List.ofFn init) := xorBitonicSort_perm ..
  have hsurj : Function.Surjective (fun u => (sorted u).time) := fun t =>
    let ⟨u, hu⟩ := List.mem_ofFn.1 (hperm.symm.subset (List.mem_ofFn.2 ⟨t, rfl⟩))
    ⟨u, (congrArg TapeRec.time hu).trans (htime t)⟩
  let e := Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  have he_eq (u : Fin (2 ^ m)) : sorted u = init (e u) :=
    let ⟨t, ht⟩ := List.mem_ofFn.1 (hperm.subset (List.mem_ofFn.2 ⟨u, rfl⟩))
    ht.symm.trans (congrArg init ((htime t).symm.trans (congrArg TapeRec.time ht)))
  have he_inv (s : Fin (2 ^ m)) : sorted (e.symm s) = init s :=
    (he_eq _).trans (congrArg init (e.apply_symm_apply s))
  have hstrict : StrictMono (fun u => tapeRecKey (sorted u)) :=
    (show Monotone (fun u => tapeRecKey (sorted u)) from
      monotone_xorBitonicSort tapeRecKey m init).strictMono_of_injective fun u v huv =>
      e.injective (Fin.ext (by
        have hmod := congrArg (· % 2 ^ m) huv
        simp only [tapeRecKey, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (sorted u).time.isLt,
          Nat.mod_eq_of_lt (sorted v).time.isLt] at hmod
        exact hmod))
  have hkey_iff {u v : Fin (2 ^ m)} :
      u.val < v.val ↔ (sorted u).pos < (sorted v).pos ∨
        (sorted u).pos = (sorted v).pos ∧ (e u).val < (e v).val := by
    rw [← Fin.lt_def, ← hstrict.lt_iff_lt, tapeRecKey_lt_iff]
    rfl
  have hlt_u (u : Fin (2 ^ m)) {s : Fin (2 ^ m)} (hp : (init s).pos = (sorted u).pos)
      (hs : s.val < (e u).val) : (e.symm s).val < u.val :=
    (hkey_iff (u := e.symm s) (v := u)).2
      (.inr ⟨by rwa [he_inv], by simpa only [e.apply_symm_apply] using hs⟩)
  have hexp (u : ℕ) (hu : u < 2 ^ m) :
      lastWriteAt (fun s => (init s).pos) (fun s => (init s).writtenSym)
        (sorted ⟨u, hu⟩).pos (e ⟨u, hu⟩).val (e ⟨u, hu⟩).isLt.le =
        match u with
        | 0 => none
        | u + 1 =>
          if (sorted ⟨u + 1, hu⟩).pos = (sorted ⟨u, by omega⟩).pos then
            (sorted ⟨u, by omega⟩).writtenSym else none := by
    cases u with
    | zero => exact lastWriteAt_eq_none _ fun s hs hpos => Nat.not_lt_zero _ (hlt_u ⟨0, hu⟩ hpos hs)
    | succ u =>
      dsimp only
      have hlt12 := (hkey_iff (u := ⟨u, by omega⟩) (v := ⟨u + 1, hu⟩)).1 (Nat.lt_succ_self u)
      split_ifs with hsame
      · exact (lastWriteAt_eq_of_last (t₁ := e ⟨u, by omega⟩) _
          (hlt12.elim (fun h => absurd hsame.symm h.ne) fun ⟨_, h⟩ => h)
          (by rw [← he_eq, hsame]) fun s h1 h2 hpos =>
            Nat.not_lt.2 (Nat.lt_succ_iff.1 (hlt_u ⟨u + 1, hu⟩ hpos h2))
              ((hkey_iff (u := ⟨u, by omega⟩) (v := e.symm s)).2 (.inr
                ⟨by rw [he_inv, hpos, hsame], by simpa only [e.apply_symm_apply] using h1⟩))).trans
          (congrArg TapeRec.writtenSym (he_eq _).symm)
      · exact lastWriteAt_eq_none _ fun s hs hpos =>
          Nat.not_lt.2 (Nat.lt_succ_iff.1 (hlt_u ⟨u + 1, hu⟩ hpos hs))
            ((hkey_iff (u := ⟨u, by omega⟩) (v := e.symm s)).2 (.inl
              ((he_inv s).symm ▸ hpos.symm ▸ hlt12.resolve_right fun ⟨heq, _⟩ => hsame heq.symm)))
  rw [← e.forall_congr_right, Fin.forall_iff]
  simp only [← he_eq, hexp]
  exact ⟨fun ⟨h0, hadj⟩ u hu => match u with | 0 => h0 | u + 1 => hadj u hu,
    fun hall => ⟨hall 0 (Nat.two_pow_pos m), fun u hu => hall (u + 1) hu⟩⟩

private def mkSortLayers {m : ℕ} (init : Fin (2 ^ m) → TapeRec m) :
    Fin (numBitonicLayers m + 1) → Fin (2 ^ m) → TapeRec m :=
  fun ℓ => applyBitonicLayers tapeRecKey m true ((bitonicLayerParams m).take ℓ.val) init

private theorem sortLayer_last_of_step {m : ℕ}
    (layers : Fin (numBitonicLayers m + 1) → Fin (2 ^ m) → TapeRec m)
    (hstep : ∀ ℓ : Fin (numBitonicLayers m),
      let p := (bitonicLayerParams m)[ℓ.val]'(ℓ.isLt.trans_eq (length_bitonicLayerParams m).symm)
      layers ℓ.succ = xorBitonicLayer tapeRecKey m (bitonicDir m true p.1) (p.1 - p.2)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (mem_bitonicLayerParams_lt (List.getElem_mem _)).1)
        (layers ℓ.castSucc)) :
    layers (Fin.last _) = xorBitonicSort tapeRecKey m true (layers 0) := by
  suffices ∀ (ℓ : ℕ) (hℓ : ℓ ≤ numBitonicLayers m),
      layers ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ = mkSortLayers (layers 0) ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ by
    exact (this _ le_rfl).trans
      (by simp [mkSortLayers, xorBitonicSort, ← length_bitonicLayerParams])
  intro ℓ
  induction ℓ with
  | zero => exact fun _ => rfl
  | succ ℓ ih =>
    intro hℓ
    exact (hstep ⟨ℓ, hℓ⟩).trans ((congrArg _ (ih (Nat.le_of_succ_le hℓ))).trans
      (applyBitonicLayers_take_succ tapeRecKey m true (layers 0) ⟨ℓ, hℓ⟩ _).symm)

private theorem workSyms_iff_lastWriteAt {k m : ℕ} {State : Type*}
    {ntm : MultiTapeNTM k Bool State} {x : List Bool}
    (c : Fin (2 ^ m) → Cfg k Bool State x) (tr : Fin (2 ^ m) → ValidTrans ntm)
    (wPos : Fin k → Fin (2 ^ m) → Fin (2 ^ (m + 1)))
    (hc0 : c ⟨0, Nat.two_pow_pos m⟩ = ntm.initCfg x)
    (hcS : ∀ (t : ℕ) (ht : t + 1 < 2 ^ m),
      c ⟨t + 1, ht⟩ = (tr ⟨t, by omega⟩).action.apply (c ⟨t, by omega⟩))
    (hwPos : ∀ j t, ((wPos j t).val : ℤ) = (c t).workTapePos j + 2 ^ m) :
    (∀ j t, (tr t).workSyms j = (c t).workTapeSymbols j) ↔
    (∀ j t, (tr t).workSyms j =
      lastWriteAt (wPos j) (fun s => (tr s).writtenSym j) (wPos j t) t.val t.isLt.le) := by
  have hshift (j : Fin k) (t : Fin (2 ^ m)) :
      lastWriteAt (fun s => (c s).workTapePos j) (fun s => (tr s).writtenSym j)
        ((c t).workTapePos j) t.val t.isLt.le =
      lastWriteAt (wPos j) (fun s => (tr s).writtenSym j) (wPos j t) t.val t.isLt.le :=
    lastWriteAt_congr_pos _ fun s _ => by
      have h1 := hwPos j s
      have h2 := hwPos j t
      simp only [Fin.ext_iff]
      omega
  have hstep (j : Fin k) (t : ℕ) (ht : t < 2 ^ m)
      (hprev : ∀ s : Fin (2 ^ m), s.val < t → (tr s).workSyms j = (c s).workTapeSymbols j) :
      ∀ z, (c ⟨t, ht⟩).workTapes j z =
        lastWriteAt (fun s => (c s).workTapePos j) (fun s => (tr s).writtenSym j) z t ht.le := by
    induction t with
    | zero => exact fun _ => hc0.symm ▸ rfl
    | succ t ih =>
      intro z
      rw [hcS t ht, apply_workTapes_eq_ite _ _ j z (hprev ⟨t, by omega⟩ (Nat.lt_succ_self t)),
        ih (by omega) (fun s hs => hprev s (Nat.lt_succ_of_lt hs)) z, lastWriteAt]
  refine ⟨fun h j ⟨t, ht⟩ =>
    (h j ⟨t, ht⟩).trans ((hstep j t ht (fun s _ => h j s) _).trans (hshift j ⟨t, ht⟩)),
    fun h j ⟨t, ht⟩ => ?_⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    exact (h j ⟨t, ht⟩).trans ((hshift j ⟨t, ht⟩).symm.trans
      (hstep j t ht (fun s hs => ih s.val hs s.isLt) _).symm)

private theorem valid_iff_cfgTrace {k m : ℕ} {State : Type*}
    {ntm : MultiTapeNTM k Bool State} {x : List Bool} {hm : 1 ≤ m}
    (c : Fin (2 ^ m) → Cfg k Bool State x) (w : BitonicTraceWitness ntm x m)
    (hc0 : c ⟨0, Nat.two_pow_pos m⟩ = ntm.initCfg x)
    (hcS : ∀ (t : ℕ) (ht : t + 1 < 2 ^ m),
      c ⟨t + 1, ht⟩ = (w.trans ⟨t, by omega⟩).action.apply (c ⟨t, by omega⟩))
    (hlay0 : ∀ j t, w.sortLayer j 0 t =
      ⟨w.workPos j t, t, (w.trans t).workSyms j, (w.trans t).writtenSym j⟩)
    (hlayS : ∀ (j : Fin k) (ℓ : Fin (numBitonicLayers m)),
      let p := (bitonicLayerParams m)[ℓ.val]'(ℓ.isLt.trans_eq (length_bitonicLayerParams m).symm)
      w.sortLayer j ℓ.succ = xorBitonicLayer tapeRecKey m (bitonicDir m true p.1) (p.1 - p.2)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (mem_bitonicLayerParams_lt (List.getElem_mem _)).1)
        (w.sortLayer j ℓ.castSucc)) :
    w.Valid hm ↔
      (∀ t, (w.trans t).curState = (c t).state) ∧ (∀ t, w.outV t = outView (c t).output) ∧
      (∀ t, w.inPos t = (c t).inputPos) ∧
      (∀ j t, ((w.workPos j t).val : ℤ) = (c t).workTapePos j + 2 ^ m) ∧
      (∀ t, (w.trans t).inSym = (c t).inputSymbol) ∧
      (∀ j t, (w.trans t).workSyms j = (c t).workTapeSymbols j) ∧
      (c ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos⟩).Halted ∧
      (c ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos⟩).output = [true] := by
  have hsort j := sortLayer_last_of_step (w.sortLayer j) (hlayS j)
  constructor
  · intro hv
    have hinv (t : ℕ) (ht : t < 2 ^ m) :
        (w.trans ⟨t, ht⟩).curState = (c ⟨t, ht⟩).state ∧
        w.outV ⟨t, ht⟩ = outView (c ⟨t, ht⟩).output ∧
        w.inPos ⟨t, ht⟩ = (c ⟨t, ht⟩).inputPos ∧
        ∀ j, ((w.workPos j ⟨t, ht⟩).val : ℤ) = (c ⟨t, ht⟩).workTapePos j + 2 ^ m := by
      induction t with
      | zero =>
        rw [hc0]
        exact ⟨hv.init_state, hv.init_outV, hv.init_inPos, fun j => by
          simpa [MultiTapeNTM.initCfg, Cfg.init] using congrArg Int.ofNat (hv.init_workPos j)⟩
      | succ t ih =>
        obtain ⟨hst, houtV, hinP, hwkP⟩ := ih (by omega)
        refine ⟨by simp [hv.step_state t ht, hcS t ht],
          by simp only [hv.step_outV t ht, hcS t ht, Action.apply_output, outView_append_toList,
            houtV],
          by simp [hv.step_inPos t ht, hcS t ht, hinP], fun j => ?_⟩
        simp only [hv.step_workPos j t ht, hcS t ht, Action.apply_workTapePos, hwkP j]
        omega
    have hwkP (j : Fin k) (t : Fin (2 ^ m)) := (hinv t.val t.isLt).2.2.2 j
    refine ⟨fun t => (hinv t.val t.isLt).1, fun t => (hinv t.val t.isLt).2.1,
      fun t => (hinv t.val t.isLt).2.2.1, hwkP,
      fun t => (hv.in_read t).trans ((hinv t.val t.isLt).2.2.1 ▸ inputSymAt_eq_cfg_inputSymbol _),
      (workSyms_iff_lastWriteAt c w.trans w.workPos hc0 hcS hwkP).2 fun j t => by
        simpa only [hlay0] using (sorted_mem_checks_iff (w.sortLayer j 0) fun s => by rw [hlay0]).1
          (hsort j ▸ ⟨hv.sorted_first j, hv.sorted_adj j⟩) t,
      (hinv _ _).1.symm.trans hv.accept_state,
      (outView_eq_one_iff _).1 ((hinv _ _).2.1.symm.trans hv.accept_outV)⟩
  · rintro ⟨hst, houtV, hinP, hwkP, hin, hwk, hhalt, hout⟩
    have hmem j := (sorted_mem_checks_iff (w.sortLayer j 0) fun s => by rw [hlay0]).2 fun t => by
      simpa only [hlay0] using (workSyms_iff_lastWriteAt c w.trans w.workPos hc0 hcS hwkP).1 hwk j t
    refine ⟨(hst _).trans (congrArg Cfg.state hc0),
      (houtV _).trans (congrArg (fun d => outView d.output) hc0),
      (hinP _).trans (congrArg Cfg.inputPos hc0),
      fun j => by
        have h := hwkP j ⟨0, Nat.two_pow_pos m⟩
        simp only [hc0, MultiTapeNTM.initCfg, Cfg.init, zero_add] at h
        exact_mod_cast h,
      (hst _).trans hhalt, (houtV _).trans ((outView_eq_one_iff _).2 hout),
      fun t ht => by simp [hst, hcS t ht],
      fun t ht => by simp only [houtV, hcS t ht, Action.apply_output, outView_append_toList],
      fun t ht => by simp [hinP, hcS t ht], fun j t ht => ?_,
      fun t => (hin t).trans ((hinP t).symm ▸ (inputSymAt_eq_cfg_inputSymbol _).symm),
      hlay0, hlayS, fun j => by simpa only [hsort j] using (hmem j).1,
      fun j => by simpa only [hsort j] using (hmem j).2⟩
    simp only [hwkP, hcS t ht, Action.apply_workTapePos]
    omega

/-- **Main Combinatorial Equivalence (Bitonic-Sort Memory Verification):**
For any `k`-work-tape `MultiTapeNTM`, input `x`, and `m ≥ 1`, an accepting `2 ^ m - 1`-step
computation path exists if and only if there exists a valid `BitonicTraceWitness`. -/
theorem acceptsAtTime_iff_exists_bitonicTraceWitness {k : ℕ} {State : Type*}
    (ntm : MultiTapeNTM k Bool State) (x : List Bool) {m : ℕ} (hm : 1 ≤ m) :
    (∃ p : ntm.ComputationPath x, p.time = 2 ^ m - 1 ∧ p.last.Halted ∧ p.last.output = [true]) ↔
      ∃ w : BitonicTraceWitness ntm x m, w.Valid hm := by
  have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  constructor
  · rintro ⟨p, htime, hhalt, hout⟩
    have hlen : p.length = 2 ^ m - 1 := htime
    let hcfg (t : Fin (2 ^ m)) := p.toFun ⟨t.val, by omega⟩
    have hcfg0 : hcfg ⟨0, h2m_pos⟩ = ntm.initCfg x := p.head_eq
    have hcfglast : hcfg ⟨2 ^ m - 1, Nat.sub_lt h2m_pos Nat.one_pos⟩ = p.last :=
      congrArg p.toFun (Fin.ext (Fin.val_last _ ▸ hlen.symm))
    have hpos_bd (j : Fin k) (t : ℕ) (ht : t < 2 ^ m) : |(hcfg ⟨t, ht⟩).workTapePos j| ≤ t := by
      induction t with
      | zero =>
        rw [show hcfg ⟨0, ht⟩ = ntm.initCfg x from hcfg0]
        simp [MultiTapeNTM.initCfg, Cfg.init]
      | succ t ih =>
        have := abs_le.1 (Step.workTapePos_le
          (show ntm.Step (hcfg ⟨t, by omega⟩) (hcfg ⟨t + 1, ht⟩) from p.step ⟨t, by omega⟩) j)
        have := abs_le.1 (ih (by omega))
        exact abs_le.2 (by constructor <;> push_cast <;> omega)
    choose tr htr_st htr_in htr_wk htr_apply using fun t : Fin (2 ^ m) =>
      ValidTrans.step_iff.1 (show ntm.Step (hcfg t)
          (if ht' : t.val + 1 < 2 ^ m then hcfg ⟨t.val + 1, ht'⟩ else hcfg t) by
        split_ifs with ht'
        · exact p.step ⟨t.val, by omega⟩
        · exact (step_of_halt (((congrArg hcfg (show t = ⟨2 ^ m - 1, _⟩ from
            Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.sub_le_iff_le_add.2 (Nat.not_lt.1 ht'))
              ((Nat.sub_add_cancel h2m_pos).symm ▸ t.isLt)))).trans hcfglast) ▸ hhalt)).2 rfl)
    have hpos_rg (j : Fin k) : ∀ t : Fin (2 ^ m),
        (0 : ℤ) ≤ (hcfg t).workTapePos j + 2 ^ m ∧ (hcfg t).workTapePos j + 2 ^ m < 2 ^ (m + 1)
      | ⟨t, ht⟩ => by
        have := abs_le.1 (hpos_bd j t ht)
        have : (t : ℤ) < 2 ^ m := by exact_mod_cast ht
        rw [pow_succ]
        omega
    let wPos j t : Fin (2 ^ (m + 1)) :=
      ⟨((hcfg t).workTapePos j + 2 ^ m).toNat,
        (Int.toNat_lt (hpos_rg j t).1).2 (by exact_mod_cast (hpos_rg j t).2)⟩
    let initL j t : TapeRec m := ⟨wPos j t, t, (tr t).workSyms j, (tr t).writtenSym j⟩
    exact ⟨⟨tr, fun t => outView (hcfg t).output, fun t => (hcfg t).inputPos, wPos,
      fun j => mkSortLayers (initL j)⟩,
      (valid_iff_cfgTrace hcfg _ hcfg0
        (fun t ht => by simpa only [ht, ↓reduceDIte] using (htr_apply ⟨t, by omega⟩).symm)
        (fun _ _ => rfl)
        (fun j ℓ => applyBitonicLayers_take_succ tapeRecKey m true (initL j) ℓ _)).2
        ⟨htr_st, fun _ => rfl, fun _ => rfl, fun j t => Int.toNat_of_nonneg (hpos_rg j t).1,
          htr_in, fun j t => congrFun (htr_wk t) j, hcfglast.symm ▸ hhalt, hcfglast.symm ▸ hout⟩⟩
  · rintro ⟨w, hv⟩
    let cfgAt : ℕ → Cfg k Bool State x :=
      Nat.rec (ntm.initCfg x) fun t c =>
        if ht : t < 2 ^ m then (w.trans ⟨t, ht⟩).action.apply c else c
    have hcfgS (t : ℕ) (ht : t + 1 < 2 ^ m) :
        cfgAt (t + 1) = (w.trans ⟨t, by omega⟩).action.apply (cfgAt t) :=
      dite_eq_left (by omega)
    obtain ⟨hst, _, _, _, hin, hwk, hhalt, hout⟩ :=
      (valid_iff_cfgTrace (fun t => cfgAt t.val) w rfl hcfgS hv.layer0 hv.layer_step).1 hv
    exact ⟨⟨⟨2 ^ m - 1, fun i => cfgAt i.val, fun t =>
      ValidTrans.step_iff.2 ⟨w.trans ⟨t.val, by omega⟩, hst _, hin _, funext fun j => hwk j _,
        (hcfgS t.val (by omega)).symm⟩⟩, rfl⟩, rfl, hhalt, hout⟩

end Cslib.Circuits.Boolean.Tableau
