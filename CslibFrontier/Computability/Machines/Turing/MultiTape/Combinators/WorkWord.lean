/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.RunsBetween
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.MarkWork
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ClearWork
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.CopyWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendCursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Clearing and replacing work words

Clear a contiguous tape word from an interior cursor and restore its head to the word origin.
The list operation clears several work tapes with independent origins. Replacement clears
its destination, then copies its source while preserving the physical input cursor.
The run certificates bound time and visited work cells in terms of the touched word lengths.
-/

public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol : Type*}

section

variable {input : List Symbol}

/-- Rewind a work word from its current cursor, then clear it using the upstream word clearer. -/
noncomputable def clearWorkFromCursor (Symbol : Type*) :=
  (rewindWork Symbol).seq (clearWork Symbol).freezeInput

/-- From inside a contiguous work word or at its right frontier, the clearing phase erases
the word and returns to its first cell. The physical input head stays put. -/
theorem runsBetween_clearWorkFromCursor (pos : Fin (input.length + 2)) (w : List Symbol) (o : ℤ)
    (out : List Symbol) (p : ℕ) (hp : p ≤ w.length) :
    RunsBetween (clearWorkFromCursor Symbol)
      ⟨none, pos, fun _ z => tapeOfList w (z - o), fun _ => (p : ℤ) + o, out⟩
      ⟨none, pos, fun _ _ => none, fun _ => o, out⟩
      (p + 2 + 3 * (w.length + 1)) (p + 2 + 3 * (w.length + 1) + 1) := by
  let start : Cfg 1 Symbol Unit input :=
    ⟨none, pos, fun _ => tapeOfList w, fun _ => (p : ℤ), out⟩
  let finish : Cfg 1 Symbol Unit input := ⟨none, pos, fun _ _ => none, fun _ => 0, out⟩
  obtain ⟨pos', ws', e, hclear, ⟨hpos, rfl, rfl⟩, _⟩ :=
    (transformsTapes_clearWork w).freezeInput input pos (fun _ => w) out rfl
  subst pos'
  rw [List.append_nil] at hclear
  have hrewind := runFrom_rewindWork_none (Symbol := Symbol) pos (tapeOfList w) out rfl hp
  have hrun : (clearWorkFromCursor Symbol).runFrom
      (start.withState (some (clearWorkFromCursor Symbol).q₀))
      (p + 2 + 3 * (w.length + 1)) = finish.withState none :=
    (runFrom_seq hrewind rfl hclear rfl).trans
      (Cfg.ext rfl rfl (funext fun _ => funext fun _ => by simp [wordsCfgAt, finish]) rfl rfl)
  have hshift := (RunsBetween.of_runFrom hrun).shift (fun _ => o)
  simpa only [start, finish, Cfg.shift, zero_add, one_mul] using hshift

/-- The states of a fixed list of work-tape clear operations. -/
@[expose] def ClearWorkTapesState {k : ℕ} : List (Fin k) → Type
  | [] => Unit
  | _ :: rest => (RewindWorkState ⊕ (Unit ⊕ RewindWorkState)) ⊕ ClearWorkTapesState rest

instance {k : ℕ} (tapes : List (Fin k)) : Fintype (ClearWorkTapesState tapes) := by
  induction tapes with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons i rest ih =>
    letI := ih
    exact inferInstanceAs (Fintype
      ((RewindWorkState ⊕ (Unit ⊕ RewindWorkState)) ⊕ ClearWorkTapesState rest))

/-- Clear a fixed list of selected work tapes and leave every other tape alone. -/
noncomputable def clearWorkTapes {k : ℕ} (Symbol : Type*) (tapes : List (Fin k)) :
    MultiTapeTM k Symbol (ClearWorkTapesState tapes) :=
  match tapes with
  | [] => nop k Symbol
  | i :: rest => ((clearWorkFromCursor Symbol).extendTapes (tapeEmb i)).seq
      (clearWorkTapes Symbol rest)

/-- Clear the selected contiguous words, from individual head positions inside the words or at
their right frontiers. Each cleared head returns to the original first cell of its word. -/
theorem runsBetween_clearWorkTapes {k : ℕ} (tapes : List (Fin k)) (hn : tapes.Nodup)
    (c : Cfg k Symbol Unit input) (words : Fin k → List Symbol) (origins : Fin k → ℤ)
    (offsets : Fin k → ℕ)
    (ht : ∀ i ∈ tapes, c.workTapes i = fun z => tapeOfList (words i) (z - origins i))
    (hh : ∀ i ∈ tapes, c.workTapePos i = (offsets i : ℤ) + origins i)
    (hb : ∀ i ∈ tapes, offsets i ≤ (words i).length) :
    let cost := (tapes.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum + 1
    RunsBetween (clearWorkTapes Symbol tapes) c
      { c with
        workTapes := fun i => if i ∈ tapes then fun _ => none else c.workTapes i
        workTapePos := fun i => if i ∈ tapes then origins i else c.workTapePos i }
      cost (k * (cost + 1)) := by
  induction tapes generalizing c with
  | nil =>
    apply RunsBetween.of_runFrom
    simp only [clearWorkTapes, List.map_nil, List.sum_nil, Nat.zero_add, List.not_mem_nil,
      ite_false]
    exact runFrom_nop_withState c
  | cons i rest ih =>
    obtain ⟨hi, hrest⟩ := List.nodup_cons.mp hn
    let mid : Cfg k Symbol Unit input := { c with
      workTapes := Function.update c.workTapes i (fun _ => none)
      workTapePos := Function.update c.workTapePos i (origins i) }
    have hfirst : RunsBetween ((clearWorkFromCursor Symbol).extendTapes (tapeEmb i)) c mid
        (offsets i + 2 + 3 * ((words i).length + 1))
        (offsets i + 2 + 3 * ((words i).length + 1) + 1 + (k - 1)) := by
      have hsmall : RunsBetween (clearWorkFromCursor Symbol) (viewCfg (tapeEmb i) c)
          ⟨none, c.inputPos, fun _ _ => none, fun _ => origins i, c.output⟩
          (offsets i + 2 + 3 * ((words i).length + 1))
          (offsets i + 2 + 3 * ((words i).length + 1) + 1) := by
        simpa only [RunsBetween, Cfg.withState, viewCfg, tapeEmb_apply,
          ht i List.mem_cons_self, hh i List.mem_cons_self] using
          runsBetween_clearWorkFromCursor c.inputPos (words i) (origins i) c.output (offsets i)
            (hb i List.mem_cons_self)
      simpa only [RunsBetween, Cfg.withState, embed_tapeEmb] using
        hsmall.extendTapes (tapeEmb i) (c := c)
    have hn' (j) (hj : j ∈ rest) : j ≠ i := fun he => hi (he ▸ hj)
    have htail := ih hrest mid
      (fun j hj => (Function.update_of_ne (hn' j hj) _ _).trans (ht j (List.mem_cons_of_mem _ hj)))
      (fun j hj => (Function.update_of_ne (hn' j hj) _ _).trans (hh j (List.mem_cons_of_mem _ hj)))
      (fun j hj => hb j (List.mem_cons_of_mem _ hj))
    have heq : ({ mid with
        workTapes := fun j => if j ∈ rest then fun _ => none else mid.workTapes j
        workTapePos := fun j => if j ∈ rest then origins j else mid.workTapePos j } :
        Cfg k Symbol Unit input) = { c with
        workTapes := fun j => if j ∈ i :: rest then fun _ => none else c.workTapes j
        workTapePos := fun j => if j ∈ i :: rest then origins j else c.workTapePos j } := by
      tm_step [mid, List.mem_cons]
    have hfull := hfirst.seq htail
    rw [heq] at hfull
    apply RunsBetween.of_runFrom
    simpa only [clearWorkTapes, ClearWorkTapesState, List.map_cons, List.sum_cons, Nat.add_assoc]
      using hfull.1

end

/-- Replace the work word on tape `e 0` with the one on `e 1`, using blank tape `e 2`
and marker `mark`. The physical input head stays in place. -/
public noncomputable def replaceWorkWord (e : Fin 3 ↪ Fin k) (mark : Symbol) :=
  (clearWorkTapes Symbol [e 0]).seq
    ((copyWord (Function.Embedding.refl (Fin 3)) mark).freezeInput.extendTapes e)

private theorem runsBetween_copyFrozenWorkWord {input : List Symbol}
    (copy : Fin 3 ↪ Fin k) (mark : Symbol) (c : Cfg k Symbol Unit input) (word : List Symbol)
    (ht : ∀ i, c.workTapes (copy i) = tapeOfList (![[], word, []] i))
    (hp : ∀ i, c.workTapePos (copy i) = 0) :
    RunsBetween ((copyWord (Function.Embedding.refl (Fin 3)) mark).freezeInput.extendTapes copy)
      c { c with workTapes := Function.update c.workTapes (copy 0) (tapeOfList word) }
      (3 * word.length + 10) (4 * word.length + 3 + 15 + (k - 3)) := by
  let idTapes := Function.Embedding.refl (Fin 3)
  let ws : Fin 3 → List Symbol := ![[], word, []]
  let updated := Function.update ws 0 word
  have hcopy := (transformsTapes_copyWord idTapes mark word).words
    (ws := ws) (ws' := updated) (e := []) (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ h => h)
  obtain ⟨pos', hpos', hrun⟩ := (hcopy.freezeInput input c.inputPos.val).runsBetween_extendTapes
    copy c rfl ht hp (tapes := Function.update c.workTapes (copy 0) (tapeOfList word))
    (fun j => by fin_cases j <;> simp [updated, ws, copy.injective.eq_iff, ht])
    (fun _ hj => Function.update_of_ne (fun h => hj ⟨0, h.symm⟩) _ _)
  obtain rfl : pos' = c.inputPos := Fin.ext hpos'
  simpa only [List.append_nil] using hrun

/-- An in-place replacement at cell zero preserves the source, scratch, and all other
tapes. The clock and the visited-cell bound are linear in the two word lengths
for a fixed number of work tapes. -/
public theorem runsBetween_replaceWorkWord {input : List Symbol} (e : Fin 3 ↪ Fin k)
    (mark : Symbol) (c : Cfg k Symbol Unit input) (old next : List Symbol)
    (ht : ∀ i, c.workTapes (e i) = tapeOfList (![old, next, []] i))
    (hp : ∀ i, c.workTapePos (e i) = 0) :
    let cost := (2 + 3 * (old.length + 1) + 1) + (3 * next.length + 10)
    RunsBetween (replaceWorkWord e mark) c
      { c with workTapes := Function.update c.workTapes (e 0) (tapeOfList next) }
      cost (k * (cost + 1)) := by
  let clear : Cfg k Symbol Unit input := { c with
    workTapes := fun i => if i ∈ [e 0] then fun _ => none else c.workTapes i
    workTapePos := fun i => if i ∈ [e 0] then 0 else c.workTapePos i }
  have hclear := runsBetween_clearWorkTapes [e 0] (List.nodup_singleton _) c
    (fun _ => old) (fun _ => 0) (fun _ => 0)
    (by simpa using ht 0) (by simpa using hp 0) (fun _ _ => Nat.zero_le _)
  have ht' (i : Fin 3) : clear.workTapes (e i) = tapeOfList (![[], next, []] i) := by
    fin_cases i <;> simp [clear, e.injective.eq_iff, ht 1, ht 2, tapeOfList_nil]
  have hp' (i : Fin 3) : clear.workTapePos (e i) = 0 := by
    fin_cases i <;> simp [clear, hp]
  have hfull := hclear.seq (runsBetween_copyFrozenWorkWord e mark clear next ht' hp')
  have hfinish :
      { clear with workTapes := Function.update clear.workTapes (e 0) (tapeOfList next) } =
        { c with workTapes := Function.update c.workTapes (e 0) (tapeOfList next) } := by
    tm_step [clear, hp]
  rw [hfinish] at hfull
  exact RunsBetween.of_runFrom hfull.1

end Turing.MultiTapeTM
