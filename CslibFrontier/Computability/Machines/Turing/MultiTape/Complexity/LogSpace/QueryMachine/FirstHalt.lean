/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.Call
import CslibFrontier.Foundations.Data.Nat.LeastGreatest

/-!
# First returns, state-map transport, and bounded-workspace halts of query machines

A known halting bound supplies the exact first-return clock required by the same-input call
rules (`exists_first_halt_le`). The first returned state equals the state at the known bound,
because halted states are fixed. `runFrom_map` lifts runs along state maps preserving `query`,
`halted`, and live `next`, and `BoundedHalt` packages a first-halt clock together with a
postcondition and uniform encoded-state bound across every clock up to that halt.
-/

public section

namespace Turing.QueryMachine

/-- A bounded call has a first halted clock and returns the same state as at its known bound. -/
theorem exists_first_halt_le {σ : Type} (M : QueryMachine σ) (w : List Bool) (start : σ)
    (bound : ℕ) (hbound : M.halted (M.runFrom w start bound) = true) :
    ∃ T, T ≤ bound ∧ M.halted (M.runFrom w start T) = true ∧
      (∀ t < T, M.halted (M.runFrom w start t) = false) ∧
      M.runFrom w start T = M.runFrom w start bound := by
  obtain ⟨T, hle, hT, hmin⟩ :=
    Nat.exists_least_le (P := fun t => M.halted (M.runFrom w start t) = true) hbound
  refine ⟨T, hle, hT, fun _ ht => Bool.eq_false_iff.mpr (hmin _ ht), ?_⟩
  have hstable : M.runFrom w start (T + (bound - T)) = M.runFrom w start T :=
    ({ M with init := start } : QueryMachine σ).run_add_of_halted w hT (bound - T)
  rwa [Nat.add_sub_of_le hle, eq_comm] at hstable

/-- Lifting `QueryMachine.runFrom` along a state map `f : σ → τ` preserving `query`, `halted`,
and live `next` transitions. -/
theorem runFrom_map {σ τ : Type*} {M : QueryMachine σ} {N : QueryMachine τ}
    (f : σ → τ) (w : List Bool)
    (hquery : ∀ s, N.query (f s) = M.query s)
    (hhalted : ∀ s, N.halted (f s) = M.halted s)
    (hnext : ∀ s b, M.halted s = false → N.next (f s, b) = f (M.next (s, b)))
    (s : σ) (t : ℕ) : N.runFrom w (f s) t = f (M.runFrom w s t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [runFrom_succ, ih, runFrom_succ, step, step, hhalted]
    cases h : M.halted (M.runFrom w s t)
    · simp only [Bool.false_eq_true, ↓reduceIte, read, hquery]
      exact hnext _ _ h
    · simp

/-- `M` starting from `start` on `w` first halts within `B`-bit states, satisfying `P`. -/
@[expose] def BoundedHalt {σ : Type} (M : QueryMachine σ) (w : List Bool) (encS : σ ↪ List Bool)
    (start : σ) (B : ℕ) (P : σ → Prop) : Prop :=
  ∃ T,
    (∀ t < T, M.halted (M.runFrom w start t) = false) ∧
    M.halted (M.runFrom w start T) = true ∧
    P (M.runFrom w start T) ∧
    ∀ t ≤ T, (encS (M.runFrom w start t)).length ≤ B

/-- An already-halted state satisfies `BoundedHalt` at clock `0`. -/
theorem BoundedHalt.immediate {σ : Type} {M : QueryMachine σ} {w : List Bool}
    {encS : σ ↪ List Bool} {start : σ} {B : ℕ} {P : σ → Prop}
    (hhalt : M.halted start = true) (hP : P start) (hB : (encS start).length ≤ B) :
    BoundedHalt M w encS start B P :=
  ⟨0, (fun _ h => nomatch h), hhalt, hP, fun _ ht => Nat.le_zero.mp ht ▸ hB⟩

/-- Any bounded run halting at clock `U` yields a `BoundedHalt` at its first halt `T ≤ U`. -/
theorem BoundedHalt.of_halt {σ : Type} {M : QueryMachine σ} {w : List Bool}
    {encS : σ ↪ List Bool} {start : σ} {B U : ℕ} {P : σ → Prop}
    (hhalt : M.halted (M.runFrom w start U) = true)
    (hP : P (M.runFrom w start U))
    (hB : ∀ t ≤ U, (encS (M.runFrom w start t)).length ≤ B) :
    BoundedHalt M w encS start B P := by
  obtain ⟨T, hTle, hThalt, hTpre, hTstate⟩ := exists_first_halt_le M w start U hhalt
  exact ⟨T, hTpre, hThalt, hTstate ▸ hP, fun t ht => hB t (ht.trans hTle)⟩

/-- Transport a `BoundedHalt` along a state map commuting with `query`, `halted`, and live
`next`. -/
theorem BoundedHalt.map {σ τ : Type} {M : QueryMachine σ} {N : QueryMachine τ} {w : List Bool}
    {encS : σ ↪ List Bool} {encT : τ ↪ List Bool} {s : σ} {B B' : ℕ} {P : σ → Prop}
    {Q : τ → Prop} (f : σ → τ) (h : BoundedHalt M w encS s B P)
    (hquery : ∀ x, N.query (f x) = M.query x)
    (hhalted : ∀ x, N.halted (f x) = M.halted x)
    (hnext : ∀ x b, M.halted x = false → N.next (f x, b) = f (M.next (x, b)))
    (hQ : ∀ x, P x → Q (f x))
    (hB : ∀ x, (encS x).length ≤ B → (encT (f x)).length ≤ B') :
    BoundedHalt N w encT (f s) B' Q := by
  obtain ⟨T, hpre, hhalt, hP, hbd⟩ := h
  have hlift := runFrom_map f w hquery hhalted hnext s
  exact ⟨T, fun t ht => (hlift t).symm ▸ (hhalted _).symm ▸ hpre t ht,
    (hlift T).symm ▸ (hhalted _).symm ▸ hhalt, (hlift T).symm ▸ hQ _ hP,
    fun t ht => (hlift t).symm ▸ hB _ (hbd t ht)⟩

end Turing.QueryMachine
