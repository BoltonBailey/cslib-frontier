/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds

/-!
# Finite-control polynomial-time computability for multi-tape Turing machines

Provides `Turing.MultiTapeTM.ComputesFunInControlTime` as a deterministic analogue of
`Cslib.Probability.ComputesInControlTimeOn`, explicitly tracking work-tape count `tapes`,
finite-control cardinality `states`, and step bound `t : α → ℕ` without an independent space field
(since `t` steps already bound visited work-tape space linearly in `t`).

## Main definitions

* `Turing.MultiTapeTM.ComputesFunInControlTime`: finite-control realization of `f : α → β` within
  `(tapes, states, t)`.

## Main results

* `Turing.MultiTapeTM.ComputesFunInControlTime.mono`: monotonicity in `tapes`, `states`, and `t`.
* `Turing.MultiTapeTM.ComputesFunInControlTime.pos_states`: every finite-control realization uses
  strictly positive control states (`0 < states`).
* `Turing.MultiTapeTM.ComputesFunInControlTime.computableInPolyTime`: a length-indexed polynomial
  step bound alone yields `ComputableInPolyTime`.
* `Turing.MultiTapeTM.exists_computesFunInControlTime_of_computableInPolyTime`: extract a finite
  `(tapes, states)` and polynomially bounded length schedule from `ComputableInPolyTime`.
-/

public section

namespace Turing.MultiTapeTM

open Cslib

/-- Deterministic finite-control realization of `f` within at most `tapes` work tapes, `states`
control states, and `t a` steps on input `a` (for some work-tape space bound `s`). Fixing
`(tapes, states)` prevents `n`-dependent control-table inflation (`#5285`). -/
@[expose] def ComputesFunInControlTime {α β : Type*} (input : α ↪ List Bool)
    (output : β ↪ List Bool) (tapes states : ℕ) (t : α → ℕ) (f : α → β) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
    k ≤ tapes ∧ Nat.card State ≤ states ∧
    ∃ s : α → ℕ, tm.ComputesFunInTimeAndSpace input output f t s

namespace ComputesFunInControlTime

/-- Enlarging work-tape, control-state, or step bounds preserves `ComputesFunInControlTime`. -/
theorem mono {α β : Type*} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {tapes₁ tapes₂ states₁ states₂ : ℕ} {t₁ t₂ : α → ℕ} {f : α → β}
    (h : ComputesFunInControlTime input output tapes₁ states₁ t₁ f)
    (htapes : tapes₁ ≤ tapes₂) (hstates : states₁ ≤ states₂) (ht : ∀ a, t₁ a ≤ t₂ a) :
    ComputesFunInControlTime input output tapes₂ states₂ t₂ f := by
  rcases h with ⟨k, State, hfin, tm, hk, hs, s, hcomp⟩
  exact ⟨k, State, hfin, tm, hk.trans htapes, hs.trans hstates, s,
    hcomp.mono ht fun _ => le_rfl⟩

/-- Every deterministic finite-control realization uses strictly positive control states, because
every `MultiTapeTM` has an initial state `q₀`. -/
theorem pos_states {α β : Type*} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {tapes states : ℕ} {t : α → ℕ} {f : α → β}
    (h : ComputesFunInControlTime input output tapes states t f) : 0 < states := by
  rcases h with ⟨_, State, _, tm, _, hs, _⟩
  have : Nonempty State := ⟨tm.q₀⟩
  exact Nat.lt_of_lt_of_le Nat.card_pos hs

/-- A deterministic finite-control realization whose length-indexed step bound `t` is
polynomially bounded yields `ComputableInPolyTime`, with no separate polynomial space hypothesis. -/
theorem computableInPolyTime {α β : Type*} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {tapes states : ℕ} {t : ℕ → ℕ} {f : α → β} (ht : PolynomiallyBounded t)
    (h : ComputesFunInControlTime input output tapes states (fun a => t (input a).length) f) :
    ComputableInPolyTime f input output := by
  rcases h with ⟨k, State, hfin, tm, _, _, s, hcomp⟩
  exact ComputableInTimeAndSpace.computableInPolyTime ht ⟨k, State, hfin, tm, hcomp⟩

end ComputesFunInControlTime

/-- Every `ComputableInPolyTime` function admits finite `(tapes, states)` and a polynomially
bounded length-indexed step schedule realizing it in `ComputesFunInControlTime`. -/
theorem exists_computesFunInControlTime_of_computableInPolyTime {α β : Type*}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {f : α → β}
    (hf : ComputableInPolyTime f input output) :
    ∃ (tapes states : ℕ) (t : ℕ → ℕ), PolynomiallyBounded t ∧
      ComputesFunInControlTime input output tapes states (fun a => t (input a).length) f := by
  rcases hf.exists_bounds with ⟨t, s, ht, _, k, State, hfin, tm, hcomp⟩
  exact ⟨k, Nat.card State, t, ht, k, State, hfin, tm, le_rfl, le_rfl,
    fun a => s (input a).length, hcomp⟩

end Turing.MultiTapeTM
