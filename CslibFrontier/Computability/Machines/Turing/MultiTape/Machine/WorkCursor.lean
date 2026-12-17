/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ClearWork
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.MarkWork
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Sequential

import Mathlib.Algebra.BigOperators.Fin

/-!
# Explicit work-tape cursor tables

These retained effect-free transition tables scan, rewind, mark and clear one work tape. Exact
execution, head ranges and workspace bounds are proved directly via `toTM_ofTr` and `toTM_seq`.

## Main definitions

* `Turing.MultiTapeMachine.forwardWork`: scan to the word frontier.
* `Turing.MultiTapeMachine.rewindWork`: rewind a work-tape head, optionally overwriting cells.
* `Turing.MultiTapeMachine.markWork`: write immediately left of the head.
* `Turing.MultiTapeMachine.clearWork`: scan and erase while rewinding.

## Main results

* `Turing.MultiTapeMachine.runFrom_forwardWork`, `.runFrom_rewindWork`, `.runFrom_markWork`:
  exact completed runs.
* `Turing.MultiTapeMachine.workTapePos_runFrom_forwardWork`,
  `.workTapePos_runFrom_rewindWork`: exact head ranges for every prefix.
* `Turing.MultiTapeMachine.transformsTapes_clearWork`: clear semantics, time and workspace bounds.
-/

public section

namespace Turing.MultiTapeMachine

section WorkCursor

variable {Symbol : Type*}

/-- The explicit transition table that moves a one-tape head to the word frontier. -/
@[expose] def forwardWork (Symbol : Type*) : MultiTapeMachine 1 Symbol Unit Empty Id :=
  ofTr () fun _ _ work ↦
    match work 0 with
    | some _ => ⟨0, fun _ => (none, 1), none, some ()⟩
    | none => ⟨0, fun _ => (none, 0), none, none⟩

private theorem runFrom_forwardWork_walk {input : List Symbol} (inpos : Fin (input.length + 2))
    (w : List Symbol) (out : List Symbol) {p : ℕ} (n : ℕ) (hn : p + n ≤ w.length) :
    (forwardWork Symbol).toTM.runFrom
        ⟨some (), inpos, fun _ => Turing.tapeOfList w, fun _ => (p : ℤ), out⟩ n =
      ⟨some (), inpos, fun _ => Turing.tapeOfList w, fun _ => (p : ℤ) + n, out⟩ := by
  induction n with
  | zero => simp [MultiTapeTM.runFrom]
  | succ n ih =>
    have hsym : Turing.tapeOfList w ((p : ℤ) + n) = some (w[p + n]'(by lia)) := by
      rw [← Nat.cast_add, Turing.tapeOfList_ofNat]
      exact List.getElem?_eq_getElem (by lia)
    rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom, ih (by lia),
      MultiTapeTM.step_of_state rfl]
    simp [forwardWork, toTM_ofTr, Action.apply, Cfg.workTapeSymbols, hsym, add_assoc]

/-- Exact run of the explicit frontier scanner. -/
theorem runFrom_forwardWork {input : List Symbol} (inpos : Fin (input.length + 2))
    (w : List Symbol) (out : List Symbol) {p n : ℕ} (hpn : p + n = w.length) :
    (forwardWork Symbol).toTM.runFrom
        ⟨some (forwardWork Symbol).initial, inpos, fun _ => Turing.tapeOfList w,
          fun _ => (p : ℤ), out⟩ (n + 1) =
      ⟨none, inpos, fun _ => Turing.tapeOfList w, fun _ => (w.length : ℤ), out⟩ := by
  rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom,
    show (forwardWork Symbol).initial = () from rfl, runFrom_forwardWork_walk _ _ _ _ hpn.le,
    show (p : ℤ) + n = w.length by lia, MultiTapeTM.step_of_state rfl]
  simp [forwardWork, toTM_ofTr, Action.apply, Cfg.workTapeSymbols]

/-- Every prefix of the explicit frontier scan keeps its head between the start and frontier. -/
theorem workTapePos_runFrom_forwardWork {input : List Symbol}
    (inpos : Fin (input.length + 2)) (w : List Symbol) (out : List Symbol)
    {p : ℕ} (hp : p ≤ w.length) (steps : ℕ) :
    ((forwardWork Symbol).toTM.runFrom
      ⟨some (forwardWork Symbol).initial, inpos, fun _ => Turing.tapeOfList w,
        fun _ => (p : ℤ), out⟩ steps).workTapePos 0 ∈ Set.Icc (p : ℤ) w.length := by
  rcases Nat.lt_or_ge steps (w.length - p + 1) with hlt | hge
  · rw [show (forwardWork Symbol).initial = () from rfl,
      runFrom_forwardWork_walk _ _ _ steps (by lia)]
    simp only [Set.mem_Icc]
    constructor <;> lia
  · have hrun := runFrom_forwardWork inpos w out (Nat.add_sub_cancel' hp)
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ hge (by rw [hrun]), hrun]
    simp [hp]

/-- The explicit transition table that rewinds one work-tape head, optionally overwriting cells. -/
@[expose] def rewindWork (Symbol : Type*) (write : Option (Option Symbol) := none) :
    MultiTapeMachine 1 Symbol MultiTapeTM.RewindWorkState Empty Id :=
  ofTr .start fun state _ work =>
    match state, work 0 with
    | .start, _ => ⟨0, fun _ => (none, -1), none, some .scan⟩
    | .scan, some _ => ⟨0, fun _ => (write, -1), none, some .scan⟩
    | .scan, none => ⟨0, fun _ => (none, 1), none, none⟩

private theorem step_rewindWork_start {input : List Symbol} (write : Option (Option Symbol))
    (ip : Fin (input.length + 2)) (tape : ℤ → Option Symbol) (out : List Symbol) (p : ℤ) :
    (rewindWork Symbol write).toTM.step ⟨some .start, ip, fun _ => tape, fun _ => p, out⟩ =
      ⟨some .scan, ip, fun _ => tape, fun _ => p - 1, out⟩ := by
  rw [MultiTapeTM.step_of_state rfl]
  simp [rewindWork, toTM_ofTr, Action.apply, sub_eq_add_neg]

private theorem step_rewindWork_scan_some {input : List Symbol} (write : Option (Option Symbol))
    (ip : Fin (input.length + 2)) (tape : ℤ → Option Symbol) (out : List Symbol) (p : ℤ)
    {s : Symbol} (hs : tape p = some s) :
    (rewindWork Symbol write).toTM.step ⟨some .scan, ip, fun _ => tape, fun _ => p, out⟩ =
      ⟨some .scan, ip, fun _ => write.elim tape (Function.update tape p), fun _ => p - 1, out⟩ := by
  rw [MultiTapeTM.step_of_state rfl]
  cases write <;>
    simp [rewindWork, toTM_ofTr, Action.apply, Cfg.workTapeSymbols, hs, sub_eq_add_neg]

private theorem runFrom_rewindWork_scan {input : List Symbol} (write : Option (Option Symbol))
    (ip : Fin (input.length + 2)) (tape : ℤ → Option Symbol) (out : List Symbol) {w : List Symbol}
    (hw : tape = Turing.tapeOfList w) {l : ℕ} (hl : l ≤ w.length) (n : ℕ) (hn : n ≤ l) :
    (rewindWork Symbol write).toTM.runFrom
        ⟨some .scan, ip, fun _ => tape, fun _ => (l : ℤ) - 1, out⟩ n =
      ⟨some .scan, ip,
        fun _ z => if (l : ℤ) - n ≤ z ∧ z < l then write.getD (tape z) else tape z,
        fun _ => (l : ℤ) - 1 - n, out⟩ := by
  induction n with
  | zero => simp [MultiTapeTM.runFrom, show ∀ z : ℤ, ¬((l : ℤ) ≤ z ∧ z < l) by omega]
  | succ n ih =>
    have hsym : (fun z => if (l : ℤ) - n ≤ z ∧ z < l then write.getD (tape z) else tape z)
        ((l : ℤ) - 1 - n) = some (w[l - 1 - n]'(by omega)) := by
      dsimp only
      rw [ite_eq_right (by omega), hw,
        show (l : ℤ) - 1 - n = ((l - 1 - n : ℕ) : ℤ) by omega, Turing.tapeOfList_ofNat]
      exact List.getElem?_eq_getElem (by omega)
    rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom, ih (by omega),
      step_rewindWork_scan_some _ _ _ _ _ hsym]
    congr 2
    · cases write with
      | none => simp
      | some c =>
        funext _ z
        simp only [Option.elim_some, Function.update_apply, Option.getD_some]
        split_ifs <;> first | rfl | omega
    · funext _
      omega

/-- Exact run of the explicit work-tape rewinder. -/
theorem runFrom_rewindWork {input : List Symbol} (write : Option (Option Symbol))
    (ip : Fin (input.length + 2)) (tape : ℤ → Option Symbol) (out : List Symbol)
    {w : List Symbol} (hw : tape = Turing.tapeOfList w) {p : ℕ} (hp : p ≤ w.length) :
    (rewindWork Symbol write).toTM.runFrom
        ⟨some (rewindWork Symbol write).initial, ip, fun _ => tape, fun _ => (p : ℤ), out⟩
        (p + 2) =
      ⟨none, ip,
        fun _ z => if 0 ≤ z ∧ z < p then write.getD (tape z) else tape z,
        fun _ => 0, out⟩ := by
  rw [show (rewindWork Symbol write).initial = .start from rfl, MultiTapeTM.runFrom,
    Function.iterate_succ_apply, step_rewindWork_start, Function.iterate_succ_apply',
    ← MultiTapeTM.runFrom, runFrom_rewindWork_scan write ip tape out hw hp p le_rfl,
    show (p : ℤ) - 1 - p = -1 by omega, MultiTapeTM.step_of_state rfl]
  have hblank : tape (-1) = none := by
    rw [hw, Turing.tapeOfList_eq_none_iff]
    omega
  simp [rewindWork, toTM_ofTr, Action.apply, Cfg.workTapeSymbols, hblank]

/-- Rewinding without writing preserves the tape contents. -/
theorem runFrom_rewindWork_none {input : List Symbol} (ip : Fin (input.length + 2))
    (tape : ℤ → Option Symbol) (out : List Symbol) {w : List Symbol}
    (hw : tape = Turing.tapeOfList w) {p : ℕ} (hp : p ≤ w.length) :
    (rewindWork Symbol).toTM.runFrom
        ⟨some (rewindWork Symbol).initial, ip, fun _ => tape, fun _ => (p : ℤ), out⟩
        (p + 2) = ⟨none, ip, fun _ => tape, fun _ => 0, out⟩ := by
  simpa using runFrom_rewindWork none ip tape out hw hp

/-- Rewinding from the frontier while erasing leaves the work tape blank. -/
theorem runFrom_rewindWork_erase {input : List Symbol} (ip : Fin (input.length + 2))
    (tape : ℤ → Option Symbol) (out : List Symbol) {w : List Symbol}
    (hw : tape = Turing.tapeOfList w) :
    (rewindWork Symbol (some none)).toTM.runFrom
        ⟨some (rewindWork Symbol (some none)).initial, ip, fun _ => tape,
          fun _ => (w.length : ℤ), out⟩ (w.length + 2) =
      ⟨none, ip, fun _ _ => none, fun _ => 0, out⟩ := by
  rw [runFrom_rewindWork _ ip tape out hw le_rfl]
  congr 2
  funext _ z
  split_ifs with h
  · rfl
  · rw [hw, Turing.tapeOfList_eq_none_iff]
    omega

/-- Every prefix of the explicit rewind stays between the blank before the word and its start. -/
theorem workTapePos_runFrom_rewindWork {input : List Symbol}
    (write : Option (Option Symbol)) (ip : Fin (input.length + 2))
    (tape : ℤ → Option Symbol) (out : List Symbol) {w : List Symbol}
    (hw : tape = Turing.tapeOfList w) {p : ℕ} (hp : p ≤ w.length) (steps : ℕ) :
    ((rewindWork Symbol write).toTM.runFrom
      ⟨some (rewindWork Symbol write).initial, ip, fun _ => tape,
        fun _ => (p : ℤ), out⟩ steps).workTapePos 0 ∈ Set.Icc (-1) (p : ℤ) := by
  rcases steps with _ | m
  · simp [MultiTapeTM.runFrom]
  rcases Nat.lt_or_ge m (p + 1) with hlt | hge
  · rw [show (rewindWork Symbol write).initial = .start from rfl, MultiTapeTM.runFrom,
      Function.iterate_succ_apply, step_rewindWork_start, ← MultiTapeTM.runFrom,
      runFrom_rewindWork_scan write ip tape out hw hp m (by omega)]
    simp only [Set.mem_Icc]
    constructor <;> omega
  · have hrun := runFrom_rewindWork write ip tape out hw hp
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega : p + 2 ≤ m + 1) (by rw [hrun]), hrun]
    simp

end WorkCursor

variable {Symbol : Type}

/-- The explicit two-step table that writes immediately to the left of a work-tape head. -/
@[expose] def markWork (Symbol : Type) (write : Option Symbol) :
    MultiTapeMachine 1 Symbol MultiTapeTM.MarkWorkState Empty Id :=
  ofTr .start fun state _ _ =>
    match state with
    | .start => ⟨0, fun _ => (none, -1), none, some .put⟩
    | .put => ⟨0, fun _ => (some write, 1), none, none⟩

/-- The explicit marker writes the cell immediately left of its head in exactly two steps. -/
theorem runFrom_markWork {input : List Symbol} (write : Option Symbol)
    (ip : Fin (input.length + 2)) (tape : ℤ → Option Symbol) (out : List Symbol) (p : ℤ) :
    (markWork Symbol write).toTM.runFrom
        ⟨some (markWork Symbol write).initial, ip, fun _ => tape, fun _ => p, out⟩ 2 =
      ⟨none, ip, fun _ => Function.update tape (p - 1) write, fun _ => p, out⟩ := by
  rw [markWork, toTM_ofTr]
  simp [ofTr, MultiTapeTM.runFrom, MultiTapeTM.step_of_state, Action.apply, sub_eq_add_neg]

/-- The explicit table that scans to the word frontier and erases while rewinding. -/
@[expose] def clearWork (Symbol : Type) :
    MultiTapeMachine 1 Symbol (Unit ⊕ MultiTapeTM.RewindWorkState) Empty Id :=
  (forwardWork Symbol).seq (rewindWork Symbol (some none))

/-- The explicit clear table erases its work-tape word with the established time and
workspace bounds. -/
theorem transformsTapes_clearWork (word : List Symbol) :
    MultiTapeTM.TransformsTapes (clearWork Symbol).toTM
      (fun _ tapes => tapes 0 = word)
      (fun _ _ tapes' emitted => tapes' = (fun _ => []) ∧ emitted = [])
      (3 * (word.length + 1)) (word.length + 2) := by
  intro input ws out hws
  obtain rfl : ws = fun _ => word := funext fun x => Fin.fin_one_eq_zero x ▸ hws
  rw [clearWork, toTM_seq]
  let p₀ := MultiTapeNTM.RunPath.ofDeterministic (forwardWork Symbol).toTM
    (wordsCfg input (some (forwardWork Symbol).initial) (fun _ => word) out) (word.length + 1)
  let p₁ := MultiTapeNTM.RunPath.ofDeterministic (rewindWork Symbol (some none)).toTM
    (⟨some (rewindWork Symbol (some none)).initial, 1, fun _ => Turing.tapeOfList word,
      fun _ => word.length, out⟩ : Cfg 1 Symbol MultiTapeTM.RewindWorkState input) (word.length + 2)
  have h₀ : p₀.last = _ := runFrom_forwardWork (input := input) 1 word out (zero_add _)
  have h₁ : p₁.last = _ := runFrom_rewindWork_erase (input := input) 1 (Turing.tapeOfList word)
    out rfl
  obtain ⟨p, hh, hl, ht, _, hvisited⟩ := MultiTapeTM.exists_runPath_seq (p₀ := p₀) (p₁ := p₁)
    (by rw [h₀]) (by
      rw [h₀]
      rfl)
  refine ⟨fun _ => [], [], ⟨rfl, rfl⟩, p, hh, ?_,
    (show p.length ≤ word.length + 1 + (word.length + 2) from ht).trans (by lia), ?_⟩
  · rw [hl, h₁]
    simp [Cfg.mapState, wordsCfg]
  · rw [MultiTapeNTM.RunPath.space, Fin.sum_univ_one]
    refine (Finset.card_le_card (t := .Icc (-1 : ℤ) word.length)
      ((hvisited 0).trans (Finset.union_subset ?_ ?_))).trans (by simp; lia) <;>
      refine Finset.image_subset_iff.mpr fun m _ => Finset.mem_Icc.2 ?_
    · exact Set.Icc_subset_Icc_left (by lia)
        (workTapePos_runFrom_forwardWork (input := input) 1 word out (Nat.zero_le word.length) m)
    · exact workTapePos_runFrom_rewindWork (some none) (input := input) 1 (Turing.tapeOfList word)
        out rfl le_rfl m

end Turing.MultiTapeMachine
