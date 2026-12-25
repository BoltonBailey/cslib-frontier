/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Computability.Machines.Turing.SingleTape.Defs
public import Cslib.Foundations.Relation.RelatesInSteps
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BiTape

/-!
# Short single-tape nondeterministic Turing machine acceptance

This module defines the parameterized decision problem `Cslib.Complexity.ShortTMAcceptance`: given
an explicit finite-table single-tape nondeterministic Turing machine `M`, an input word `x`, and a
step bound `k`, does `M` reach an accepting state on `x` in at most `k` steps?

## Model and encoding conventions

* **Tape and configurations.** A machine operates on a single two-way infinite tape
  `Cslib.Turing.BiTape ℕ`, packaged with its control state in the upstream configuration type
  `Cslib.Computability.Turing.SingleTape.Cfg ℕ ℕ`. The cell value `none` is the blank symbol and
  `some a` is the non-blank symbol `a`. An input word `x : List ℕ` of non-blank symbols is loaded
  starting at the initial head position via `Cslib.Computability.Turing.SingleTape.Cfg.mk₁`, with
  blanks everywhere else.
* **States, alphabet, and transitions.** State and non-blank symbol identifiers are arbitrary
  natural numbers encoded in binary (`encNat`). As in `Turing.MultiTapeTM.Universal.Desc`, no
  separate state-count or alphabet-count field is stored: only the finitely many labels occurring in
  `start`, `accept`, and the explicit finite list `transitions` can participate in a rule, so every
  record is well-formed and both the state set and tape alphabet grow freely with the instance.
  Each rule reads a cell (`Option ℕ`), writes a cell (`Option ℕ`), changes state, and moves the
  head by a `SignType` (`.neg` left, `.zero` stay, `.pos` right).
* **Relation to existing machine types.** Upstream
  `Cslib.Computability.Turing.SingleTape.SingleTapeNTM` uses single-action micro-steps
  (`TrLabel`) whose `read` and `write` constructors take `Symbol` rather than `Option Symbol`, so
  it cannot read or write the blank cell `none`. Meanwhile `Turing.MultiTapeTM.Universal.Desc`
  models multi-tape machines with a separate read-only input tape, `tapes` work tapes, a
  write-only output tape, and unary labels. Hence this module defines a standalone explicit
  single-tape transition-table record while reusing `BiTape`, `SingleTape.Cfg`, `SignType`,
  `encSign`, and `Relation.RelatesWithinSteps`.
* **Acceptance and parameter.** `SingleTapeNTMDesc.AcceptsWithin` asks for a run of length at most
  `k` ending in `M.accept`. Allowing or forbidding outgoing transitions from accepting states gives
  the same predicate (`SingleTapeNTMDesc.acceptsWithin_iff_halting`). The step bound `steps` is
  encoded in binary (`encNat`), matching `WCSInstance.weight` and `CliqueInstance.m`.

This is an independent formulation of the classical short Turing machine acceptance problem; see
[DowneyFellows1999] and [FlumGrohe2006] for background (no specific theorem or section locators are
asserted, and the primary texts were not checked against this encoding).

## Main definitions

* `Cslib.Complexity.encTapeSymbol`: binary encoding of optional tape symbols (`none` as `[]`).
* `Cslib.Complexity.SingleTapeNTMTransition`, `Cslib.Complexity.encSingleTapeNTMTransition`: a
  single read-write-move transition rule and its framed binary encoding.
* `Cslib.Complexity.SingleTapeNTMDesc`, `Cslib.Complexity.encSingleTapeNTMDesc`: an explicit
  finite-table single-tape nondeterministic Turing machine and its framed binary encoding.
* `Cslib.Complexity.SingleTapeNTMDesc.Step`, `Cslib.Complexity.SingleTapeNTMDesc.AcceptsWithin`:
  one-step transition relation and acceptance within `k` steps.
* `Cslib.Complexity.SingleTapeNTMDesc.acceptsFromBool`: executable bounded-depth acceptance search.
* `Cslib.Complexity.ShortTMAcceptanceInstance`, `Cslib.Complexity.encShortTMAcceptance`,
  `Cslib.Complexity.ShortTMAcceptance`: the problem instances, encoding, and decision set.

## Main results

* `Cslib.Complexity.SingleTapeNTMDesc.acceptsWithin_zero_iff`: acceptance in `0` steps holds
  exactly when the start state is accepting.
* `Cslib.Complexity.SingleTapeNTMDesc.AcceptsWithin.mono`: acceptance is monotone in the step
  bound.
* `Cslib.Complexity.SingleTapeNTMDesc.acceptsWithin_iff_halting`: restricting steps to leave only
  non-accepting states does not change `AcceptsWithin`.
* `Cslib.Complexity.SingleTapeNTMDesc.acceptsFromBool_eq_true_iff`: correctness of the executable
  bounded-depth search, yielding computable `Decidable` instances for `AcceptsWithin` and
  membership in `ShortTMAcceptance`.

## References

* [R. G. Downey, M. R. Fellows, *Parameterized Complexity*][DowneyFellows1999]
* [J. Flum, M. Grohe, *Parameterized Complexity Theory*][FlumGrohe2006]
-/

public section

namespace Cslib.Complexity

open Cslib.Computability.Turing.SingleTape (Cfg)
open Relation Turing.MultiTapeTM

/-- Encoding of a single tape cell symbol: the blank `none` as the empty word `[]`, and a non-blank
symbol `some a` as `true` followed by the binary encoding `encNat a`. -/
abbrev encTapeSymbol : Option ℕ ↪ List Bool := encSilentOption encNat

/-- A transition rule `(state, read) → (nextState, write, move)` of an explicit single-tape
nondeterministic Turing machine. `none` represents the blank tape symbol. -/
@[ext]
structure SingleTapeNTMTransition where
  /-- Source control state. -/
  state : ℕ
  /-- Tape symbol required under the head (`none` for blank). -/
  read : Option ℕ
  /-- Target control state. -/
  nextState : ℕ
  /-- Tape symbol written under the head before moving (`none` for blank). -/
  write : Option ℕ
  /-- Head move after writing: `.neg` (left), `.zero` (stay), or `.pos` (right). -/
  move : SignType
  deriving DecidableEq, Inhabited

/-- Framed binary encoding of `SingleTapeNTMTransition`: binary `state`, `encTapeSymbol` `read`,
binary `nextState`, `encTapeSymbol` `write`, and `encSign` `move`. -/
enc_structure encSingleTapeNTMTransition : SingleTapeNTMTransition where
  state : encNat,
  read : encTapeSymbol,
  nextState : encNat,
  write : encTapeSymbol,
  move : encSign

/-- Apply a transition rule's state change, write, and head move to a configuration, ignoring its
`state` and `read` guards. -/
@[expose] def SingleTapeNTMTransition.apply (r : SingleTapeNTMTransition) (c : Cfg ℕ ℕ) :
    Cfg ℕ ℕ :=
  ⟨r.nextState, c.tape.step (some r.write, r.move)⟩

/-- An explicit finite-table description of a single-tape nondeterministic Turing machine over
natural-number state and non-blank symbol labels. -/
@[ext]
structure SingleTapeNTMDesc where
  /-- The initial control state. -/
  start : ℕ
  /-- The accepting control states, possibly with repetitions. -/
  accept : List ℕ
  /-- The finite transition relation as an explicit list of rules, possibly with repetitions. -/
  transitions : List SingleTapeNTMTransition
  deriving DecidableEq, Inhabited

/-- Framed binary encoding of `SingleTapeNTMDesc`: binary `start`, framed list of binary `accept`
states, and framed list of `encSingleTapeNTMTransition` rules. -/
enc_structure encSingleTapeNTMDesc : SingleTapeNTMDesc where
  start : encNat,
  accept : (encList encNat),
  transitions : (encList encSingleTapeNTMTransition)

namespace SingleTapeNTMDesc

/-- One nondeterministic step of `M`: fire any rule in `M.transitions` matching the current state
and the symbol under the tape head. -/
@[expose] def Step (M : SingleTapeNTMDesc) (c c' : Cfg ℕ ℕ) : Prop :=
  ∃ r ∈ M.transitions, r.state = c.state ∧ r.read = c.tape.head ∧ c' = r.apply c

/-- `M` accepts `x` within `k` steps: starting from `Cfg.mk₁ M.start x`, some run of at most `k`
steps reaches a configuration whose state belongs to `M.accept`. -/
@[expose] def AcceptsWithin (M : SingleTapeNTMDesc) (x : List ℕ) (k : ℕ) : Prop :=
  ∃ c', RelatesWithinSteps M.Step (Cfg.mk₁ M.start x) c' k ∧ c'.state ∈ M.accept

/-- `M` accepts `x` in at most `0` steps exactly when `M.start` is accepting. -/
theorem acceptsWithin_zero_iff (M : SingleTapeNTMDesc) (x : List ℕ) :
    M.AcceptsWithin x 0 ↔ M.start ∈ M.accept := by
  simp [AcceptsWithin, Cfg.mk₁]

/-- Acceptance within a step bound is monotone in the bound. -/
theorem AcceptsWithin.mono {M : SingleTapeNTMDesc} {x : List ℕ} {k k' : ℕ}
    (h : M.AcceptsWithin x k) (hk : k ≤ k') : M.AcceptsWithin x k' :=
  let ⟨c', hr, hacc⟩ := h
  ⟨c', hr.mono hk, hacc⟩

private theorem exists_halting_of_relatesInSteps (M : SingleTapeNTMDesc) :
    ∀ {m : ℕ} {c c' : Cfg ℕ ℕ}, RelatesInSteps M.Step c c' m → c'.state ∈ M.accept →
      ∃ c'', RelatesWithinSteps (fun a b => a.state ∉ M.accept ∧ M.Step a b) c c'' m ∧
        c''.state ∈ M.accept
  | 0, c, _, h, hacc => by
    cases h.zero
    exact ⟨c, .refl c, hacc⟩
  | m + 1, c, c', h, hacc => by
    by_cases hc : c.state ∈ M.accept
    · exact ⟨c, (RelatesWithinSteps.refl c).mono (Nat.zero_le _), hc⟩
    · obtain ⟨c₁, hstep, hrest⟩ := h.succ'
      obtain ⟨c'', ⟨j, hj, hrun⟩, hacc''⟩ :=
        exists_halting_of_relatesInSteps M hrest hacc
      exact ⟨c'', ⟨j + 1, Nat.succ_le_succ hj, hrun.head _ _ _ _ ⟨hc, hstep⟩⟩, hacc''⟩

/-- **Halting accepting states give the same acceptance predicate.** Stopping a run as soon as it
enters `M.accept` never increases its length, so outgoing rules from accepting states do not affect
`AcceptsWithin`. -/
theorem acceptsWithin_iff_halting (M : SingleTapeNTMDesc) (x : List ℕ) (k : ℕ) :
    M.AcceptsWithin x k ↔
      ∃ c', RelatesWithinSteps (fun a b => a.state ∉ M.accept ∧ M.Step a b)
        (Cfg.mk₁ M.start x) c' k ∧ c'.state ∈ M.accept := by
  constructor
  · rintro ⟨c', ⟨m, hm, hrun⟩, hacc⟩
    obtain ⟨c'', hhalt, hacc''⟩ := exists_halting_of_relatesInSteps M hrun hacc
    exact ⟨c'', hhalt.mono hm, hacc''⟩
  · rintro ⟨c', hhalt, hacc⟩
    exact ⟨c', hhalt.map id fun _ _ h => h.2, hacc⟩

/-- Executable bounded-depth search testing whether `M` can reach a state in `M.accept` from `c`
within at most `k` steps. -/
@[expose] def acceptsFromBool (M : SingleTapeNTMDesc) : ℕ → Cfg ℕ ℕ → Bool
  | 0, c => decide (c.state ∈ M.accept)
  | k + 1, c =>
    decide (c.state ∈ M.accept) ||
      M.transitions.any fun r =>
        decide (r.state = c.state ∧ r.read = c.tape.head) &&
          acceptsFromBool M k (r.apply c)

/-- `acceptsFromBool` decides reachability of an accepting state within `k` steps. -/
theorem acceptsFromBool_eq_true_iff (M : SingleTapeNTMDesc) (k : ℕ) (c : Cfg ℕ ℕ) :
    M.acceptsFromBool k c = true ↔
      ∃ c', RelatesWithinSteps M.Step c c' k ∧ c'.state ∈ M.accept := by
  induction k generalizing c with
  | zero => simp [acceptsFromBool]
  | succ k ih =>
    simp only [acceptsFromBool, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
      decide_eq_true_eq, ih]
    constructor
    · rintro (hc | ⟨r, hr, ⟨hs, hread⟩, c', ⟨m, hm, hrun⟩, hacc⟩)
      · exact ⟨c, (RelatesWithinSteps.refl c).mono (Nat.zero_le _), hc⟩
      · exact ⟨c', ⟨m + 1, Nat.succ_le_succ hm,
          hrun.head _ _ _ _ ⟨r, hr, hs, hread, rfl⟩⟩, hacc⟩
    · rintro ⟨c', ⟨m, hm, hrun⟩, hacc⟩
      cases m with
      | zero => exact .inl (hrun.zero ▸ hacc)
      | succ m =>
        obtain ⟨c₁, ⟨r, hr, hs, hread, rfl⟩, hrest⟩ := hrun.succ'
        exact .inr ⟨r, hr, ⟨hs, hread⟩, c', ⟨m, Nat.le_of_succ_le_succ hm, hrest⟩, hacc⟩

/-- Computable decidability of `SingleTapeNTMDesc.AcceptsWithin` via `acceptsFromBool`. -/
instance instDecidableAcceptsWithin (M : SingleTapeNTMDesc) (x : List ℕ) (k : ℕ) :
    Decidable (M.AcceptsWithin x k) :=
  decidable_of_iff (M.acceptsFromBool k (Cfg.mk₁ M.start x) = true)
    (M.acceptsFromBool_eq_true_iff k (Cfg.mk₁ M.start x))

end SingleTapeNTMDesc

/-- An instance `(machine, input, steps)` of **Short Turing Machine Acceptance**. -/
@[ext]
structure ShortTMAcceptanceInstance where
  /-- The explicit single-tape nondeterministic Turing machine. -/
  machine : SingleTapeNTMDesc
  /-- The input word of non-blank symbols placed starting at the initial head position. -/
  input : List ℕ
  /-- The step bound `k`, which serves as the parameter. -/
  steps : ℕ
  deriving DecidableEq, Inhabited

/-- Framed binary encoding of `ShortTMAcceptanceInstance`: `encSingleTapeNTMDesc` `machine`, framed
list of binary `input` symbols, and `steps` in binary (`encNat`). -/
enc_structure encShortTMAcceptance : ShortTMAcceptanceInstance where
  machine : encSingleTapeNTMDesc,
  input : (encList encNat),
  steps : encNat

/-- **Short Turing Machine Acceptance**: the instances `(M, x, k)` such that the explicit
single-tape nondeterministic Turing machine `M` accepts `x` within at most `k` steps. -/
def ShortTMAcceptance : Set ShortTMAcceptanceInstance :=
  {a | a.machine.AcceptsWithin a.input a.steps}

/-- Membership in `ShortTMAcceptance`. -/
@[simp] theorem mem_ShortTMAcceptance {a : ShortTMAcceptanceInstance} :
    a ∈ ShortTMAcceptance ↔ a.machine.AcceptsWithin a.input a.steps :=
  Iff.rfl

/-- Computable decidability of membership in `ShortTMAcceptance`. -/
instance instDecidableMemShortTMAcceptance : DecidablePred (· ∈ ShortTMAcceptance) :=
  fun a => decidable_of_iff (a.machine.AcceptsWithin a.input a.steps) mem_ShortTMAcceptance.symm

end Cslib.Complexity
