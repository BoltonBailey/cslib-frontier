/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.MPDA.Basic
public import Cslib.Computability.Automata.EpsilonNA.Basic
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.List.ReduceOption

/-!
# Nondeterministic pushdown automata with ε-transitions

This module builds a common one-stack nondeterministic pushdown automaton model directly on top of
`Cslib.Automata.MPDA` with `Option Symbol` labels (`none` is an ε-transition, `some a` reads `a`)
and reuses CSLib's `LTS.SMTr` / `HasTau (Option Symbol)` silent-step machinery and `Acceptor`
interface.

Following [Autebert, Berstel, and Boasson, Section 5.1][AutebertBerstelBoasson1997] and
[Hopcroft, Motwani, and Ullman, Section 6.2][Hopcroft2006], we provide all three standard
acceptance modes on the same underlying one-stack transition system:

* `Cslib.Automata.PDA`: acceptance by final state and empty stack (starting from the empty stack).
* `Cslib.Automata.PDA.FinalState`: acceptance by final state with arbitrary final stack.
* `Cslib.Automata.PDA.EmptyStack`: acceptance by empty stack in any control state, starting from
  a designated initial stack symbol `bottom`.

All three acceptance modes are shown to recognize the same class of languages while preserving
finiteness of the control state space, stack alphabet, and transition relation.

We also provide `PushdownRule` and `PushdownRule.compileMPDA`, a shared compiler from classical
single-step stack-replacement transitions (popping one symbol and pushing a word) into primitive
one-stack `MPDA` operations (`nop`, `push`, `pop`), used both by the translation from `DPDA` and by
the translation from Mathlib's `ContextFreeGrammar`.

## Main definitions

* `Cslib.Automata.MPDA.prependPush`: prepend a fresh start state that pushes an initial stack
  symbol onto the empty stack.
* `Cslib.Automata.PDA`, `Cslib.Automata.PDA.FinalState`, `Cslib.Automata.PDA.EmptyStack`:
  nondeterministic pushdown automata under the three acceptance modes, each with an `Acceptor`
  instance.
* `Cslib.Automata.PDA.toFinalState`, `Cslib.Automata.PDA.FinalState.toPDA`,
  `Cslib.Automata.PDA.toEmptyStack`, `Cslib.Automata.PDA.EmptyStack.toPDA`: acceptance-mode
  translations.
* `Cslib.Automata.PushdownRule`, `Cslib.Automata.PushdownRule.replaceLTS`,
  `Cslib.Automata.PushdownRule.compileMPDA`: stack-replacement rules and their compilation into
  primitive one-stack `MPDA` transitions.

## Main results

* `Cslib.LTS.sMTr_map_some_iff`: saturated runs along `xs.map some` in an `Option Symbol`-labelled
  `LTS` correspond to raw multistep runs whose labels reduce to `xs`.
* `Cslib.Automata.MPDA.inputLTS_sMTr_iff`: saturated runs of `M.inputLTS` on `xs.map some`
  correspond to configuration runs whose non-ε input labels are `xs`.
* `Cslib.Automata.PDA.language_toFinalState`, `Cslib.Automata.PDA.FinalState.language_toPDA`,
  `Cslib.Automata.PDA.language_toEmptyStack`, `Cslib.Automata.PDA.EmptyStack.language_toPDA`:
  exact language preservation across all three acceptance modes.
* `Cslib.Automata.PushdownRule.compileMPDA_sMTr_iff`: exact simulation of stack-replacement runs by
  primitive one-stack `MPDA` runs, together with `compileMPDA_configLTS_step` giving the exact
  `1 + r.push.length` primitive-step trace of each rule.

## References

* [J.-M. Autebert, J. Berstel, L. Boasson, *Context-Free Languages and Pushdown Automata*]
  [AutebertBerstelBoasson1997]
* [J. E. Hopcroft, R. Motwani, J. D. Ullman, *Introduction to Automata Theory, Languages, and
  Computation*][Hopcroft2006]
-/

public section

namespace Cslib.LTS

/-- A saturated multistep transition along `xs.map some` in an `LTS` over `Option Symbol` (where
`none` is `HasTau.τ`) holds if and only if there is a raw multistep trace whose non-`none` labels
reduce to `xs`. -/
theorem sMTr_map_some_iff {State Symbol : Type*} {lts : LTS State (Option Symbol)}
    {s s' : State} {xs : List Symbol} :
    lts.SMTr s (xs.map some) s' ↔
      ∃ νs : List (Option Symbol), νs.reduceOption = xs ∧ lts.MTr s νs s' := by
  have hvis : ∀ μ ∈ xs.map some, μ ≠ (HasTau.τ : Option Symbol) := by simp [HasTau.τ]
  rw [LTS.sMTr_iff_exists_mTr_filter hvis]
  simp_rw [Automata.εNA.filter_ne_τ_eq_map_some,
    (List.map_injective_iff.mpr (fun _ _ => Option.some.inj)).eq_iff]

end Cslib.LTS

namespace Cslib.Automata

namespace MPDA

variable {n : ℕ} {State Symbol Γ : Type*}

/-- A saturated run of `M.inputLTS` along `xs.map some` (treating `none` as `HasTau.τ`) is a
configuration run whose input labels reduce to `xs` after dropping ε-transitions. -/
theorem inputLTS_sMTr_iff {M : MPDA n State (Option Symbol) Γ}
    {c c' : Config n State Γ} {xs : List Symbol} :
    M.inputLTS.SMTr c (xs.map some) c' ↔
      ∃ μs : List (Option Symbol × Op n Γ),
        (μs.map Prod.fst).reduceOption = xs ∧ M.configLTS.MTr c μs c' := by
  simp only [LTS.sMTr_map_some_iff, inputLTS_mTr_iff]
  exact ⟨fun ⟨_, h, μs, heq, hrun⟩ => ⟨μs, heq ▸ h, hrun⟩,
    fun ⟨μs, h, hrun⟩ => ⟨μs.map Prod.fst, h, μs, rfl, hrun⟩⟩

/-! ### Prepending an initial stack push -/

/-- Add a fresh initial state `none` that pushes `bottom` onto the empty stack by an ε-transition
and moves into `M.start`, then runs `M` unchanged on `some q` states. -/
@[expose] def prependPush (M : MPDA 1 State (Option Symbol) Γ) (bottom : Γ) :
    MPDA 1 (Option State) (Option Symbol) Γ where
  Tr
    | none, (none, .push 0 γ), some s => γ = bottom ∧ s ∈ M.start
    | some q, μ, some q' => M.Tr q μ q'
    | _, _, _ => False
  start := {none}
  accept := some '' M.accept

/-- The initial state set of `M.prependPush bottom` is `{none}`. -/
@[simp]
theorem prependPush_start (M : MPDA 1 State (Option Symbol) Γ) (bottom : Γ) :
    (M.prependPush bottom).start = {none} := rfl

/-- The accepting states of `M.prependPush bottom` are `some '' M.accept`. -/
@[simp]
theorem prependPush_accept (M : MPDA 1 State (Option Symbol) Γ) (bottom : Γ) :
    (M.prependPush bottom).accept = some '' M.accept := rfl

private theorem prependPush_tr_inv {M : MPDA 1 State (Option Symbol) Γ} {bottom : Γ}
    {s₁ s₂ : Option State} {a : Option Symbol} {op : Op 1 Γ}
    (h : (M.prependPush bottom).Tr s₁ (a, op) s₂) :
    (∃ s ∈ M.start, s₁ = none ∧ a = none ∧ op = .push 0 bottom ∧ s₂ = some s) ∨
    (∃ q q', s₁ = some q ∧ s₂ = some q' ∧ M.Tr q (a, op) q') := by
  rcases s₁, s₂, a, op with ⟨_ | q, _ | q', _ | a, _ | ⟨i, γ⟩ | ⟨i, γ⟩⟩
  case none.some.none.push =>
    obtain rfl := Fin.eq_zero i
    exact Or.inl ⟨q', h.2, rfl, rfl, h.1 ▸ rfl, rfl⟩
  all_goals first | exact Or.inr ⟨q, q', rfl, rfl, h⟩ | simp [prependPush] at h

/-- Every `configLTS` run of `M` lifts verbatim to the `some`-state copy inside `M.prependPush`. -/
theorem prependPush_configLTS_mTr_lift {M : MPDA 1 State (Option Symbol) Γ} {bottom : Γ}
    {c c' : Config 1 State Γ} {μs : List (Option Symbol × Op 1 Γ)}
    (h : M.configLTS.MTr c μs c') :
    (M.prependPush bottom).configLTS.MTr ⟨some c.state, c.contents⟩ μs
      ⟨some c'.state, c'.contents⟩ := by
  induction h with
  | refl => exact .refl
  | @stepL _ _ c₂ _ _ htr _ ih =>
    obtain ⟨hctr, happ⟩ := configLTS_tr.mp htr
    exact .stepL ((configLTS_tr (c' := ⟨some c₂.state, c₂.contents⟩)).mpr ⟨hctr, happ⟩) ih

/-- Runs of `M.prependPush bottom` from `⟨none, Stacks.empty⟩` to `⟨some q', σ'⟩` start by pushing
`bottom` into `M.start` and then follow a run of `M`. -/
theorem prependPush_configLTS_mTr_iff {M : MPDA 1 State (Option Symbol) Γ} {bottom : Γ}
    {q' : State} {σ' : Stacks 1 Γ} {μs : List (Option Symbol × Op 1 Γ)} :
    (M.prependPush bottom).configLTS.MTr ⟨none, Stacks.empty⟩ μs ⟨some q', σ'⟩ ↔
      ∃ s ∈ M.start, ∃ μs', μs = (none, .push 0 bottom) :: μs' ∧
        M.configLTS.MTr ⟨s, Stacks.single [bottom]⟩ μs' ⟨q', σ'⟩ := by
  let rec hsome {q σ μs c'} : (M.prependPush bottom).configLTS.MTr ⟨some q, σ⟩ μs c' →
      ∃ q', c'.state = some q' ∧ M.configLTS.MTr ⟨q, σ⟩ μs ⟨q', c'.contents⟩
    | .refl => ⟨q, rfl, .refl⟩
    | @LTS.MTr.stepL _ _ _ _ _ ⟨none, _⟩ _ _ htr _ => False.elim (configLTS_tr.mp htr).1
    | @LTS.MTr.stepL _ _ _ _ _ ⟨some q₂, σ₂⟩ _ _ htr hrest =>
      let ⟨hctr, happ⟩ := configLTS_tr.mp htr
      let ⟨q', hq', hrun⟩ := hsome hrest
      ⟨q', hq', .stepL ((configLTS_tr (c' := ⟨q₂, σ₂⟩)).mpr ⟨hctr, happ⟩) hrun⟩
  refine ⟨fun h => ?_, fun ⟨s, hs, μs', hμ, hrun⟩ => hμ ▸
    .stepL ((configLTS_tr (c' := ⟨some s, Stacks.single [bottom]⟩)).mpr
        ⟨⟨rfl, hs⟩, by rw [Stacks.empty_eq_single, Op.apply_push_single]⟩)
      (prependPush_configLTS_mTr_lift hrun)⟩
  cases h with | @stepL _ μ c₂ μs' _ htr hrest =>
  obtain ⟨hctr, happ⟩ := configLTS_tr.mp htr
  rcases prependPush_tr_inv hctr with ⟨s, hs, -, ha, hop, hst⟩ | ⟨_, _, h1, -⟩
  · obtain rfl : μ = (none, .push 0 bottom) := Prod.ext ha hop
    rw [Stacks.empty_eq_single, Op.apply_push_single] at happ
    have hc₂ : c₂ = ⟨some s, Stacks.single [bottom]⟩ := Config.ext hst happ
    obtain ⟨q'', hq'', hm⟩ := hsome (hc₂ ▸ hrest)
    exact ⟨s, hs, μs', rfl, Option.some.inj hq'' ▸ hm⟩
  · cases h1

/-- Saturated input runs of `M.prependPush bottom` from `⟨none, Stacks.empty⟩` to `⟨some q', σ'⟩`
are exactly the saturated input runs of `M` from `M.start` with stack `[bottom]`. -/
theorem prependPush_inputLTS_sMTr_iff {M : MPDA 1 State (Option Symbol) Γ} {bottom : Γ}
    {q' : State} {σ' : Stacks 1 Γ} {xs : List Symbol} :
    (M.prependPush bottom).inputLTS.SMTr ⟨none, Stacks.empty⟩ (xs.map some) ⟨some q', σ'⟩ ↔
      ∃ s ∈ M.start, M.inputLTS.SMTr ⟨s, Stacks.single [bottom]⟩ (xs.map some) ⟨q', σ'⟩ := by
  simp only [inputLTS_sMTr_iff, prependPush_configLTS_mTr_iff]
  exact ⟨fun ⟨_, h, s, hs, μs', heq, hm⟩ => ⟨s, hs, μs', by simpa [heq] using h, hm⟩,
    fun ⟨s, hs, μs', h, hm⟩ => ⟨(none, .push 0 bottom) :: μs', h, s, hs, μs', rfl, hm⟩⟩

/-- `prependPush` preserves finiteness of transitions when `M.start` is finite. -/
theorem prependPush_finiteTransitions {M : MPDA 1 State (Option Symbol) Γ} {bottom : Γ}
    (hstart : M.start.Finite) (hfin : M.FiniteTransitions) :
    (M.prependPush bottom).FiniteTransitions := by
  refine ((hstart.image fun s => ⟨none, none, .push 0 bottom, some s⟩).union
    (hfin.image fun t => ⟨some t.src, t.symbol, t.op, some t.dst⟩)).subset ?_
  rintro ⟨src, sym, op, dst⟩ ht
  rcases prependPush_tr_inv ht with ⟨s, hs, rfl, rfl, rfl, rfl⟩ | ⟨q, q', rfl, rfl, hM⟩
  · exact Or.inl ⟨s, hs, rfl⟩
  · exact Or.inr ⟨⟨q, sym, op, q'⟩, hM, rfl⟩

end MPDA

/-! ### Pushdown automata and acceptance modes -/

/-- A nondeterministic pushdown automaton with ε-transitions, realized as a one-stack `MPDA`
over `Option Symbol` labels (`none` is ε). Its `Acceptor` instance accepts by final state and
empty stack starting from the empty stack. -/
structure PDA (State Symbol Γ : Type*) extends MPDA 1 State (Option Symbol) Γ

namespace PDA

variable {State Symbol Γ : Type*}

/-- A `PDA` accepts a word `xs` if a saturated run of its `inputLTS` takes an initial state with
empty stack to an accepting state with empty stack while reading `xs`. -/
@[scoped grind =]
instance : Acceptor (PDA State Symbol Γ) Symbol where
  Accepts M xs := ∃ s ∈ M.start, ∃ s' ∈ M.accept,
    M.inputLTS.SMTr ⟨s, MPDA.Stacks.empty⟩ (xs.map some) ⟨s', MPDA.Stacks.empty⟩

/-- Trace characterization of `PDA` acceptance via `configLTS.MTr` and `List.reduceOption`. -/
theorem accepts_iff (M : PDA State Symbol Γ) (xs : List Symbol) :
    Acceptor.Accepts M xs ↔ ∃ s ∈ M.start, ∃ s' ∈ M.accept,
      ∃ μs : List (Option Symbol × MPDA.Op 1 Γ),
        (μs.map Prod.fst).reduceOption = xs ∧
          M.configLTS.MTr ⟨s, MPDA.Stacks.empty⟩ μs ⟨s', MPDA.Stacks.empty⟩ := by
  simp only [Acceptor.Accepts, MPDA.inputLTS_sMTr_iff]

/-- A pushdown automaton with acceptance by final state (arbitrary final stack), starting from
the empty stack. -/
structure FinalState (State Symbol Γ : Type*) extends MPDA 1 State (Option Symbol) Γ

namespace FinalState

/-- A `PDA.FinalState` accepts a word `xs` if a saturated run from an initial state with empty
stack reaches an accepting state with any stack contents. -/
@[scoped grind =]
instance : Acceptor (FinalState State Symbol Γ) Symbol where
  Accepts M xs := ∃ s ∈ M.start, ∃ s' ∈ M.accept, ∃ σ : MPDA.Stacks 1 Γ,
    M.inputLTS.SMTr ⟨s, MPDA.Stacks.empty⟩ (xs.map some) ⟨s', σ⟩

/-- Trace characterization of `PDA.FinalState` acceptance. -/
theorem accepts_iff (M : FinalState State Symbol Γ) (xs : List Symbol) :
    Acceptor.Accepts M xs ↔ ∃ s ∈ M.start, ∃ s' ∈ M.accept, ∃ σ : MPDA.Stacks 1 Γ,
      ∃ μs : List (Option Symbol × MPDA.Op 1 Γ),
        (μs.map Prod.fst).reduceOption = xs ∧
          M.configLTS.MTr ⟨s, MPDA.Stacks.empty⟩ μs ⟨s', σ⟩ := by
  simp only [Acceptor.Accepts, MPDA.inputLTS_sMTr_iff]

end FinalState

/-- A pushdown automaton with an initial stack symbol `bottom`, accepting by empty stack in any
control state, as in [AutebertBerstelBoasson1997, Section 5.1] and [Hopcroft2006, Section 6.2]. -/
structure EmptyStack (State Symbol Γ : Type*) extends LTS State (Option Symbol × MPDA.Op 1 Γ) where
  /-- The set of initial states. -/
  start : Set State
  /-- The initial stack symbol placed on the stack at the start of every run. -/
  bottom : Γ

namespace EmptyStack

/-- View an `EmptyStack` automaton as a one-stack `MPDA` whose accepting states are all states. -/
@[expose] def toMPDA (M : EmptyStack State Symbol Γ) : MPDA 1 State (Option Symbol) Γ where
  toLTS := M.toLTS
  start := M.start
  accept := Set.univ

/-- Finiteness of the transition relation of an empty-stack pushdown automaton. -/
@[expose] def FiniteTransitions (M : EmptyStack State Symbol Γ) : Prop :=
  M.toMPDA.FiniteTransitions

/-- Every `PDA.EmptyStack` over finite control states, alphabet and stack alphabet has finitely
many transitions. -/
theorem FiniteTransitions.of_finite [Finite State] [Finite Symbol] [Finite Γ]
    (M : EmptyStack State Symbol Γ) : M.FiniteTransitions :=
  MPDA.FiniteTransitions.of_finite M.toMPDA

/-- A `PDA.EmptyStack` accepts a word `xs` if a saturated run starting from an initial state with
stack `[M.bottom]` empties the stack in some control state. -/
@[scoped grind =]
instance : Acceptor (EmptyStack State Symbol Γ) Symbol where
  Accepts M xs := ∃ s ∈ M.start, ∃ q : State,
    M.toMPDA.inputLTS.SMTr ⟨s, MPDA.Stacks.single [M.bottom]⟩ (xs.map some)
      ⟨q, MPDA.Stacks.empty⟩

/-- Trace characterization of `PDA.EmptyStack` acceptance. -/
theorem accepts_iff (M : EmptyStack State Symbol Γ) (xs : List Symbol) :
    Acceptor.Accepts M xs ↔ ∃ s ∈ M.start, ∃ q : State,
      ∃ μs : List (Option Symbol × MPDA.Op 1 Γ),
        (μs.map Prod.fst).reduceOption = xs ∧
          M.toMPDA.configLTS.MTr ⟨s, MPDA.Stacks.single [M.bottom]⟩ μs ⟨q, MPDA.Stacks.empty⟩ := by
  simp only [Acceptor.Accepts, MPDA.inputLTS_sMTr_iff]

/-- Convert an empty-stack pushdown automaton to a `PDA` (final state and empty stack) by adding
a fresh start state that pushes `M.bottom` onto the empty stack. -/
@[expose] def toPDA (M : EmptyStack State Symbol Γ) : PDA (Option State) Symbol Γ :=
  ⟨M.toMPDA.prependPush M.bottom⟩

/-- `EmptyStack.toPDA` preserves the accepted language exactly. -/
theorem language_toPDA (M : EmptyStack State Symbol Γ) :
    Acceptor.language M.toPDA = Acceptor.language M := by
  ext xs
  simp only [Acceptor.mem_language, Acceptor.Accepts, toPDA, MPDA.prependPush_start,
    MPDA.prependPush_accept, toMPDA, Set.mem_singleton_iff, Set.mem_image, Set.mem_univ, true_and,
    exists_eq_left, exists_exists_eq_and, MPDA.prependPush_inputLTS_sMTr_iff]
  exact ⟨fun ⟨q, s, hs, h⟩ => ⟨s, hs, q, h⟩, fun ⟨s, hs, q, h⟩ => ⟨q, s, hs, h⟩⟩

/-- `EmptyStack.toPDA` preserves finiteness of transitions when `M.start` is finite. -/
theorem toPDA_finiteTransitions (M : EmptyStack State Symbol Γ) (hstart : M.start.Finite)
    (hfin : M.FiniteTransitions) : M.toPDA.FiniteTransitions :=
  MPDA.prependPush_finiteTransitions hstart hfin

end EmptyStack

/-! ### Acceptance-mode conversions from `PDA` -/

section BottomMarker

/-- Lift a one-stack operation on `Γ` to `Option Γ` (leaving the bottom marker `none` untouched). -/
private def liftOp : MPDA.Op 1 Γ → MPDA.Op 1 (Option Γ)
  | .nop => .nop
  | .push i γ => .push i (some γ)
  | .pop i γ => .pop i (some γ)

private theorem liftOp_apply {op : MPDA.Op 1 Γ} {s : List Γ} {σ' : MPDA.Stacks 1 (Option Γ)} :
    (liftOp op).Apply (MPDA.Stacks.single (s.map some ++ [none])) σ' ↔
      ∃ s', σ' = MPDA.Stacks.single (s'.map some ++ [none]) ∧
        op.Apply (MPDA.Stacks.single s) (MPDA.Stacks.single s') := by
  cases op with
  | pop => cases s <;> simp [-MPDA.Op.apply_pop, liftOp, MPDA.Op.apply_pop_single,
      MPDA.Stacks.eq_single_iff, MPDA.Stacks.single, eq_comm, and_comm]
  | _ => simp [-MPDA.Op.apply_push, liftOp, MPDA.Op.apply_push_single,
      MPDA.Stacks.eq_single_iff, MPDA.Stacks.single]

/-- Augment `M` with a fresh bottom marker `none : Option Γ` and a terminal state `none : Option
State` entered by popping `none` from an accepting state of `M`. -/
private def withBottom (M : PDA State Symbol Γ) :
    MPDA 1 (Option State) (Option Symbol) (Option Γ) where
  Tr
    | some q, (a, .nop), some q' => M.Tr q (a, .nop) q'
    | some q, (a, .push i (some γ)), some q' => M.Tr q (a, .push i γ) q'
    | some q, (a, .pop i (some γ)), some q' => M.Tr q (a, .pop i γ) q'
    | some s', (none, .pop 0 none), none => s' ∈ M.accept
    | _, _, _ => False
  start := some '' M.start
  accept := {none}

private theorem withBottom_tr_lift {M : PDA State Symbol Γ} {q q' : State}
    {a : Option Symbol} {op : MPDA.Op 1 Γ} (h : M.Tr q (a, op) q') :
    (withBottom M).Tr (some q) (a, liftOp op) (some q') := by
  cases op <;> exact h

private theorem withBottom_mTr_lift {M : PDA State Symbol Γ} {c c' : MPDA.Config 1 State Γ}
    {μs : List (Option Symbol × MPDA.Op 1 Γ)} (h : M.configLTS.MTr c μs c') :
    (withBottom M).configLTS.MTr
      ⟨some c.state, MPDA.Stacks.single ((c.contents 0).map some ++ [none])⟩
      (μs.map fun μ => (μ.1, liftOp μ.2))
      ⟨some c'.state, MPDA.Stacks.single ((c'.contents 0).map some ++ [none])⟩ := by
  induction h with
  | refl => exact .refl
  | @stepL c₁ _ c₂ _ _ htr _ ih =>
    obtain ⟨hctr, happ⟩ := MPDA.configLTS_tr.mp htr
    exact .stepL (MPDA.configLTS_tr.mpr ⟨withBottom_tr_lift hctr,
      liftOp_apply.mpr ⟨c₂.contents 0, rfl,
        (MPDA.Stacks.eq_single_iff.mpr rfl : c₁.contents = _) ▸
        (MPDA.Stacks.eq_single_iff.mpr rfl : c₂.contents = _) ▸ happ⟩⟩) ih

private theorem withBottom_ctrl_tr_inv {M : PDA State Symbol Γ} {s₁ s₂ : Option State}
    {a : Option Symbol} {op : MPDA.Op 1 (Option Γ)} (h : (withBottom M).Tr s₁ (a, op) s₂) :
    (∃ q ∈ M.accept, s₁ = some q ∧ a = none ∧ op = .pop 0 none ∧ s₂ = none) ∨
    (∃ q q' op', s₁ = some q ∧ s₂ = some q' ∧ op = liftOp op' ∧ M.Tr q (a, op') q') := by
  rcases s₁, s₂, a, op with ⟨_ | q, _ | q', _ | a, _ | ⟨i, _ | γ⟩ | ⟨i, _ | γ⟩⟩
  case some.none.none.pop.none =>
    obtain rfl := Fin.eq_zero i
    exact Or.inl ⟨q, h, rfl, rfl, rfl, rfl⟩
  all_goals first
    | exact Or.inr ⟨q, q', .nop, rfl, rfl, rfl, h⟩
    | exact Or.inr ⟨q, q', .push i γ, rfl, rfl, rfl, h⟩
    | exact Or.inr ⟨q, q', .pop i γ, rfl, rfl, rfl, h⟩
    | simp [withBottom] at h

private theorem withBottom_sMTr_of_terminal {M : PDA State Symbol Γ} {s : State}
    {c' : MPDA.Config 1 (Option State) (Option Γ)} {xs : List Symbol}
    (hc' : c'.state = none ∨ c'.contents = MPDA.Stacks.empty)
    (h : (withBottom M).inputLTS.SMTr ⟨some s, MPDA.Stacks.single [none]⟩ (xs.map some) c') :
    ∃ s' ∈ M.accept,
      M.inputLTS.SMTr ⟨s, MPDA.Stacks.empty⟩ (xs.map some) ⟨s', MPDA.Stacks.empty⟩ := by
  obtain ⟨μs, hred, hrun⟩ := MPDA.inputLTS_sMTr_iff.mp h
  suffices ∀ {q s}, (withBottom M).configLTS.MTr
      ⟨some q, MPDA.Stacks.single (s.map some ++ [none])⟩ μs c' →
      ∃ s' ∈ M.accept, ∃ νs, (μs.map Prod.fst).reduceOption = (νs.map Prod.fst).reduceOption ∧
        M.configLTS.MTr ⟨q, MPDA.Stacks.single s⟩ νs ⟨s', MPDA.Stacks.empty⟩ by
    obtain ⟨s', hs', νs, hνs, hm⟩ := this (s := []) hrun
    exact ⟨s', hs', MPDA.inputLTS_sMTr_iff.mpr
      ⟨νs, hνs.symm.trans hred, MPDA.Stacks.empty_eq_single.symm ▸ hm⟩⟩
  clear hred hrun
  induction μs with
  | nil =>
    intro q s hr
    obtain rfl := LTS.MTr.nil_eq _ hr
    exact hc'.elim (by simp) fun h =>
      absurd (congrFun h 0) (by simp [MPDA.Stacks.single, MPDA.Stacks.empty])
  | cons μ μs ih =>
    intro q s hr
    obtain ⟨⟨st₂, σ₂⟩, htr, hrest⟩ := LTS.MTr.cons_iff.mp hr
    obtain ⟨hctr, happ⟩ := MPDA.configLTS_tr.mp htr
    rcases withBottom_ctrl_tr_inv hctr with
      ⟨_, hq, h1, h2, h3, rfl⟩ | ⟨_, q₂, op', h1, rfl, h3, hM⟩
    · obtain ⟨_, ht, -⟩ := MPDA.Op.apply_pop_single.mp (h3 ▸ happ)
      rcases s with _ | ⟨_, _⟩
      · cases hrest with
        | refl => exact ⟨q, Option.some.inj h1 ▸ hq, [], by simp [h2],
            MPDA.Stacks.empty_eq_single.symm ▸ .refl⟩
        | stepL htr' _ => exact False.elim (MPDA.configLTS_tr.mp htr').1
      · simp at ht
    · obtain ⟨s₂, rfl, happ'⟩ := liftOp_apply.mp (h3 ▸ happ)
      obtain ⟨s', hs', νs, hred, hm⟩ := ih hrest
      exact ⟨s', hs', (μ.1, op') :: νs, by cases hμ : μ.1 <;> simp [hμ, hred],
        .stepL (MPDA.configLTS_tr.mpr ⟨Option.some.inj h1 ▸ hM, happ'⟩) hm⟩

private theorem withBottom_accept_run {M : PDA State Symbol Γ} {s s' : State} {xs : List Symbol}
    (hs' : s' ∈ M.accept)
    (hrun : M.inputLTS.SMTr ⟨s, MPDA.Stacks.empty⟩ (xs.map some) ⟨s', MPDA.Stacks.empty⟩) :
    (withBottom M).inputLTS.SMTr ⟨some s, MPDA.Stacks.single [none]⟩ (xs.map some)
      ⟨none, MPDA.Stacks.empty⟩ := by
  obtain ⟨μs, hred, hrun⟩ := MPDA.inputLTS_sMTr_iff.mp hrun
  exact MPDA.inputLTS_sMTr_iff.mpr ⟨(μs.map fun μ => (μ.1, liftOp μ.2)) ++ [(none, .pop 0 none)],
    by simpa [List.map_append, List.reduceOption_append, Function.comp_def] using hred,
    ((by simpa [MPDA.Stacks.empty] using withBottom_mTr_lift hrun :
        (withBottom M).configLTS.MTr ⟨some s, MPDA.Stacks.single [none]⟩
          (μs.map fun μ => (μ.1, liftOp μ.2)) ⟨some s', MPDA.Stacks.single [none]⟩).comp _
      (.single _ ((MPDA.configLTS_tr (μ := (none, .pop 0 none))).mpr ⟨hs',
        MPDA.Op.apply_pop_single.mpr ⟨[], rfl, MPDA.Stacks.empty_eq_single.symm⟩⟩)))⟩

private theorem withBottom_finiteTransitions (M : PDA State Symbol Γ)
    (hacc : M.accept.Finite) (hfin : M.FiniteTransitions) : (withBottom M).FiniteTransitions := by
  refine ((hfin.image fun t => ⟨some t.src, t.symbol, liftOp t.op, some t.dst⟩).union
    (hacc.image fun s' => ⟨some s', none, .pop 0 none, none⟩)).subset ?_
  rintro ⟨src, sym, op, dst⟩ ht
  rcases withBottom_ctrl_tr_inv ht with
    ⟨q, hq, rfl, rfl, rfl, rfl⟩ | ⟨q, q', op', rfl, rfl, rfl, hM⟩
  · exact Or.inr ⟨q, hq, rfl⟩
  · exact Or.inl ⟨⟨q, sym, op', q'⟩, hM, rfl⟩

/-- Convert a `PDA` (final state and empty stack) to a `PDA.EmptyStack` by placing a fresh bottom
marker `none` beneath `M`'s stack and popping it upon reaching `M.accept`. -/
def toEmptyStack (M : PDA State Symbol Γ) :
    EmptyStack (Option State) Symbol (Option Γ) where
  toLTS := (withBottom M).toLTS
  start := (withBottom M).start
  bottom := none

/-- The initial states of `M.toEmptyStack` are `some '' M.start`. -/
@[simp]
theorem toEmptyStack_start (M : PDA State Symbol Γ) : M.toEmptyStack.start = some '' M.start := by
  rfl

/-- The initial stack symbol of `M.toEmptyStack` is the fresh bottom marker `none`. -/
@[simp]
theorem toEmptyStack_bottom (M : PDA State Symbol Γ) : M.toEmptyStack.bottom = none := by rfl

/-- `PDA.toEmptyStack` preserves the accepted language exactly. -/
theorem language_toEmptyStack (M : PDA State Symbol Γ) :
    Acceptor.language M.toEmptyStack = Acceptor.language M := by
  have hlts : M.toEmptyStack.toMPDA.inputLTS = (withBottom M).inputLTS := by
    ext c a c'
    simp [MPDA.inputLTS_tr, MPDA.configLTS_eq_of_toLTS_eq (M₁ := M.toEmptyStack.toMPDA)
      (M₂ := withBottom M) rfl]
  ext xs
  simp only [Acceptor.mem_language, Acceptor.Accepts, toEmptyStack_start, toEmptyStack_bottom,
    Set.mem_image, hlts]
  exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, _, hrun⟩ => ⟨s, hs, withBottom_sMTr_of_terminal (Or.inr rfl) hrun⟩,
    fun ⟨s, hs, _, hs', hrun⟩ => ⟨some s, ⟨s, hs, rfl⟩, none, withBottom_accept_run hs' hrun⟩⟩

/-- `PDA.toEmptyStack` preserves finiteness of transitions when `M.accept` is finite. -/
theorem toEmptyStack_finiteTransitions (M : PDA State Symbol Γ) (hacc : M.accept.Finite)
    (hfin : M.FiniteTransitions) : M.toEmptyStack.FiniteTransitions :=
  withBottom_finiteTransitions M hacc hfin

/-- Convert a `PDA` (final state and empty stack) to a `PDA.FinalState` (final state with
arbitrary final stack) by pushing a fresh bottom marker and accepting only after popping it. -/
def toFinalState (M : PDA State Symbol Γ) :
    FinalState (Option (Option State)) Symbol (Option Γ) :=
  ⟨(withBottom M).prependPush none⟩

/-- The initial state set of `M.toFinalState` is `{none}`. -/
@[simp]
theorem toFinalState_start (M : PDA State Symbol Γ) : M.toFinalState.start = {none} := by rfl

/-- The accepting state set of `M.toFinalState` is `{some none}`. -/
@[simp]
theorem toFinalState_accept (M : PDA State Symbol Γ) : M.toFinalState.accept = {some none} := by
  simp [toFinalState, MPDA.prependPush, withBottom]

/-- `PDA.toFinalState` preserves the accepted language exactly. -/
theorem language_toFinalState (M : PDA State Symbol Γ) :
    Acceptor.language M.toFinalState = Acceptor.language M := by
  ext xs
  simp only [Acceptor.mem_language, Acceptor.Accepts, toFinalState, MPDA.prependPush_start,
    MPDA.prependPush_accept, withBottom, Set.mem_singleton_iff, Set.mem_image, exists_eq_left,
    exists_eq_left']
  simp only [MPDA.prependPush_inputLTS_sMTr_iff, Set.mem_image]
  exact ⟨fun ⟨_, _, ⟨s, hs, rfl⟩, hrun⟩ => ⟨s, hs, withBottom_sMTr_of_terminal (Or.inl rfl) hrun⟩,
    fun ⟨s, hs, _, hs', hrun⟩ =>
      ⟨MPDA.Stacks.empty, some s, ⟨s, hs, rfl⟩, withBottom_accept_run hs' hrun⟩⟩

/-- `PDA.toFinalState` preserves finiteness of transitions when `M.start` and `M.accept` are
finite. -/
theorem toFinalState_finiteTransitions (M : PDA State Symbol Γ)
    (hstart : M.start.Finite) (hacc : M.accept.Finite) (hfin : M.FiniteTransitions) :
    M.toFinalState.FiniteTransitions :=
  MPDA.prependPush_finiteTransitions (hstart.image _) (withBottom_finiteTransitions M hacc hfin)

end BottomMarker

/-! ### Converting `PDA.FinalState` to `PDA` -/

namespace FinalState

/-- Predicate recording stack symbols that some transition of `M` pushes onto stack `0`. -/
private def PushedBy (M : FinalState State Symbol Γ) (γ : Γ) : Prop :=
  ∃ q a q', M.Tr q (a, .push 0 γ) q'

/-- Convert a `PDA.FinalState` (arbitrary final stack) to a `PDA` (final state and empty stack) by
adding a draining state `none` reachable from `M.accept` that ε-pops any symbol pushed by `M`. -/
def toPDA (M : FinalState State Symbol Γ) : PDA (Option State) Symbol Γ where
  Tr
    | some q, μ, some q' => M.Tr q μ q'
    | some s', (none, .nop), none => s' ∈ M.accept
    | none, (none, .pop 0 γ), none => PushedBy M γ
    | _, _, _ => False
  start := some '' M.start
  accept := {none}

/-- The initial states of `M.toPDA` are `some '' M.start`. -/
@[simp]
theorem toPDA_start (M : FinalState State Symbol Γ) : M.toPDA.start = some '' M.start := by rfl

/-- The accepting state set of `M.toPDA` is `{none}`. -/
@[simp]
theorem toPDA_accept (M : FinalState State Symbol Γ) : M.toPDA.accept = {none} := by rfl

private theorem pushedBy_of_configLTS_mTr {M : FinalState State Symbol Γ}
    {c c' : MPDA.Config 1 State Γ} {μs : List (Option Symbol × MPDA.Op 1 Γ)}
    (h : M.configLTS.MTr c μs c') (hc : ∀ γ ∈ c.contents 0, PushedBy M γ) :
    ∀ γ ∈ c'.contents 0, PushedBy M γ := by
  induction h with
  | refl => exact hc
  | @stepL c₁ μ c₂ _ _ htr _ ih =>
    refine ih fun δ hδ => ?_
    obtain ⟨hctr, happ⟩ := MPDA.configLTS_tr.mp htr
    rcases μ with ⟨a, _ | ⟨i, γ⟩ | ⟨i, γ⟩⟩
    · exact hc δ (MPDA.Op.apply_nop.mp happ ▸ hδ)
    · obtain rfl := Fin.eq_zero i
      exact (by simpa [MPDA.Op.apply_push.mp happ] using hδ : δ = γ ∨ δ ∈ c₁.contents 0).elim
        (· ▸ ⟨c₁.state, a, c₂.state, hctr⟩) (hc δ)
    · obtain rfl := Fin.eq_zero i
      exact hc δ ((by simpa using congrFun (MPDA.Op.apply_pop.mp happ) 0 : c₁.contents 0 = _) ▸
        List.mem_cons_of_mem γ hδ)

private theorem toPDA_drain {M : FinalState State Symbol Γ} :
    ∀ (s : List Γ), (∀ γ ∈ s, PushedBy M γ) →
      M.toPDA.configLTS.MTr ⟨none, MPDA.Stacks.single s⟩
        (s.map fun γ => (none, MPDA.Op.pop 0 γ)) ⟨none, MPDA.Stacks.empty⟩
  | [], _ => MPDA.Stacks.empty_eq_single.symm ▸ .refl
  | γ :: s, hs =>
    .stepL
      ((MPDA.configLTS_tr (c' := ⟨none, MPDA.Stacks.single s⟩)).mpr
        ⟨hs γ List.mem_cons_self, MPDA.Op.apply_pop_single.mpr ⟨s, rfl, rfl⟩⟩)
      (toPDA_drain s fun δ hδ => hs δ (List.mem_cons_of_mem γ hδ))

private theorem toPDA_tr_inv {M : FinalState State Symbol Γ} {s₁ s₂ : Option State}
    {a : Option Symbol} {op : MPDA.Op 1 Γ} (h : M.toPDA.Tr s₁ (a, op) s₂) :
    (∃ q q', s₁ = some q ∧ s₂ = some q' ∧ M.Tr q (a, op) q') ∨
    (∃ q ∈ M.accept, s₁ = some q ∧ a = none ∧ op = .nop ∧ s₂ = none) ∨
    (∃ γ, PushedBy M γ ∧ s₁ = none ∧ a = none ∧ op = .pop 0 γ ∧ s₂ = none) := by
  rcases s₁, s₂, a, op with ⟨_ | q, _ | q', _ | a, _ | ⟨i, γ⟩ | ⟨i, γ⟩⟩
  case none.none.none.pop =>
    obtain rfl := Fin.eq_zero i
    exact Or.inr (Or.inr ⟨γ, h, rfl, rfl, rfl, rfl⟩)
  all_goals first
    | exact Or.inl ⟨q, q', rfl, rfl, h⟩
    | exact Or.inr (Or.inl ⟨q, h, rfl, rfl, rfl, rfl⟩)
    | simp [toPDA] at h

private theorem toPDA_lift {M : FinalState State Symbol Γ} {c c' : MPDA.Config 1 State Γ}
    {μs : List (Option Symbol × MPDA.Op 1 Γ)} : M.configLTS.MTr c μs c' →
    M.toPDA.configLTS.MTr ⟨some c.state, c.contents⟩ μs ⟨some c'.state, c'.contents⟩
  | .refl => .refl
  | @LTS.MTr.stepL _ _ _ _ _ c₂ _ _ htr hr =>
    let ⟨hctr, happ⟩ := MPDA.configLTS_tr.mp htr
    .stepL ((MPDA.configLTS_tr (c' := ⟨some c₂.state, c₂.contents⟩)).mpr ⟨hctr, happ⟩)
      (toPDA_lift hr)

private theorem toPDA_from_none {M : FinalState State Symbol Γ}
    {σ : MPDA.Stacks 1 Γ} {μs : List (Option Symbol × MPDA.Op 1 Γ)}
    {c' : MPDA.Config 1 (Option State) Γ} :
    M.toPDA.configLTS.MTr ⟨none, σ⟩ μs c' → (μs.map Prod.fst).reduceOption = []
  | .refl => rfl
  | @LTS.MTr.stepL _ _ _ _ (a, _) ⟨st₂, σ₂⟩ _ _ htr hrest => by
    rcases toPDA_tr_inv (MPDA.configLTS_tr.mp htr).1 with
      ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, -, rfl, -, rfl⟩
    · cases h
    · cases h
    · simpa using toPDA_from_none hrest

private theorem toPDA_split {M : FinalState State Symbol Γ} {q : State} {σ : MPDA.Stacks 1 Γ}
    {μs : List (Option Symbol × MPDA.Op 1 Γ)} {σ' : MPDA.Stacks 1 Γ} :
    M.toPDA.configLTS.MTr ⟨some q, σ⟩ μs ⟨none, σ'⟩ →
    ∃ s' ∈ M.accept, ∃ σ₁ νs, (νs.map Prod.fst).reduceOption = (μs.map Prod.fst).reduceOption ∧
      M.configLTS.MTr ⟨q, σ⟩ νs ⟨s', σ₁⟩
  | @LTS.MTr.stepL _ _ _ _ (a, op) ⟨st₂, σ₂⟩ _ _ htr hrest => by
    obtain ⟨hctr, happ⟩ := MPDA.configLTS_tr.mp htr
    rcases toPDA_tr_inv hctr with
      ⟨_, q₂, h1, rfl, hM⟩ | ⟨_, hq, h1, rfl, rfl, rfl⟩ | ⟨_, _, h1, -⟩
    · obtain ⟨s', hs', σ₁, νs, hred, hm⟩ := toPDA_split hrest
      exact ⟨s', hs', σ₁, (a, op) :: νs, by cases a <;> simp [hred],
        .stepL ((MPDA.configLTS_tr (c' := ⟨q₂, σ₂⟩)).mpr ⟨Option.some.inj h1 ▸ hM, happ⟩) hm⟩
    · exact ⟨q, Option.some.inj h1 ▸ hq, σ, [], by simpa using (toPDA_from_none hrest).symm, .refl⟩
    · cases h1

/-- `FinalState.toPDA` preserves the accepted language exactly. -/
theorem language_toPDA (M : FinalState State Symbol Γ) :
    Acceptor.language M.toPDA = Acceptor.language M := by
  ext xs
  rw [Acceptor.mem_language, Acceptor.mem_language, PDA.accepts_iff, FinalState.accepts_iff]
  refine ⟨fun ⟨_, ⟨s, hs, rfl⟩, _, rfl, _, hred, hrun⟩ =>
      let ⟨s', hs', σ₁, νs, hνs, hm⟩ := toPDA_split hrun
      ⟨s, hs, s', hs', σ₁, νs, hνs.trans hred, hm⟩,
    fun ⟨s, hs, s', hs', σ, μs, hred, hrun⟩ =>
      let hσ : σ = MPDA.Stacks.single (σ 0) := MPDA.Stacks.eq_single_iff.mpr rfl
      ⟨some s, ⟨s, hs, rfl⟩, none, rfl,
        μs ++ (none, .nop) :: ((σ 0).map fun γ => (none, MPDA.Op.pop 0 γ)),
        by simpa [List.map_append, List.reduceOption_append, List.map_map, Function.comp_def,
          List.reduceOption_eq_nil_iff] using hred,
        (toPDA_lift hrun).comp _ (.stepL
          ((MPDA.configLTS_tr (c' := ⟨none, σ⟩)).mpr ⟨hs', MPDA.Op.apply_nop.mpr rfl⟩)
          (hσ ▸ toPDA_drain (σ 0) (pushedBy_of_configLTS_mTr hrun (by simp [MPDA.Stacks.empty]))))⟩⟩

/-- `FinalState.toPDA` preserves finiteness of transitions when `M.accept` is finite. -/
theorem toPDA_finiteTransitions (M : FinalState State Symbol Γ) (hacc : M.accept.Finite)
    (hfin : M.FiniteTransitions) : M.toPDA.FiniteTransitions := by
  have hP : {γ : Γ | PushedBy M γ}.Finite :=
    Set.Finite.of_finite_image ((hfin.image fun t => match t.op with
      | .push 0 γ => some γ | _ => none).subset
      fun _ ⟨γ, ⟨q, a, q', htr⟩, h⟩ => h ▸ ⟨⟨q, a, .push 0 γ, q'⟩, htr, rfl⟩)
      (fun _ _ _ _ => Option.some.inj)
  refine (((hfin.image fun t => ⟨some t.src, t.symbol, t.op, some t.dst⟩).union
    (hacc.image fun s' => ⟨some s', none, .nop, none⟩)).union
    (hP.image fun γ => ⟨none, none, .pop 0 γ, none⟩)).subset ?_
  rintro ⟨src, sym, op, dst⟩ ht
  rcases toPDA_tr_inv ht with ⟨q, q', rfl, rfl, hM⟩ | ⟨q, hq, rfl, rfl, rfl, rfl⟩ |
    ⟨γ, hγ, rfl, rfl, rfl, rfl⟩
  · exact Or.inl (Or.inl ⟨⟨q, sym, op, q'⟩, hM, rfl⟩)
  · exact Or.inl (Or.inr ⟨q, hq, rfl⟩)
  · exact Or.inr ⟨γ, hγ, rfl⟩

end FinalState

end PDA

/-! ### Shared stack-replacement rule compiler -/

/-- A single-step stack-replacement transition of a one-stack pushdown automaton: from control
state `src`, consuming optional input `label` and popping `pop` from the top of the stack, move to
`dst` and push `push` (head becomes the new stack top). -/
@[ext]
structure PushdownRule (State Symbol Γ : Type*) where
  /-- Source control state. -/
  src : State
  /-- Input symbol consumed, or `none` for an ε-transition. -/
  label : Option Symbol
  /-- Stack symbol popped from the top of the stack. -/
  pop : Γ
  /-- Destination control state. -/
  dst : State
  /-- Sequence of stack symbols pushed in place of `pop`, with the new stack top first. -/
  push : List Γ
  deriving DecidableEq

namespace PushdownRule

variable {State Symbol Γ : Type*}

/-- Direct one-step stack-replacement LTS on one-stack configurations. -/
def replaceLTS (rules : Set (PushdownRule State Symbol Γ)) :
    LTS (MPDA.Config 1 State Γ) (Option Symbol) where
  Tr c a c' := ∃ r ∈ rules, r.src = c.state ∧ r.label = a ∧ r.dst = c'.state ∧
    ∃ tail, c.contents 0 = r.pop :: tail ∧ c'.contents 0 = r.push ++ tail

/-- Characterization of a single step in `replaceLTS rules`. -/
@[simp]
theorem replaceLTS_tr {rules : Set (PushdownRule State Symbol Γ)}
    {c c' : MPDA.Config 1 State Γ} {a : Option Symbol} :
    (replaceLTS rules).Tr c a c' ↔
      ∃ r ∈ rules, r.src = c.state ∧ r.label = a ∧ r.dst = c'.state ∧
        ∃ tail, c.contents 0 = r.pop :: tail ∧ c'.contents 0 = r.push ++ tail :=
  Iff.rfl

/-- Control states of the primitive one-stack `MPDA` compiling `rules`: either ready to execute a
rule in state `q`, or mid-push at countdown index `idx` of a rule `r ∈ rules`. -/
inductive SimState (rules : Set (PushdownRule State Symbol Γ)) where
  /-- Ready at control state `q`. -/
  | ready (q : State)
  /-- Pushing remaining symbols `r.push[idx]`, …, `r.push[0]` of rule `r`. -/
  | pushing (r : PushdownRule State Symbol Γ) (hr : r ∈ rules) (idx : Fin r.push.length)

/-- `SimState rules` is finite whenever `State` and `rules` are finite. -/
instance [Finite State] {rules : Set (PushdownRule State Symbol Γ)} [Finite rules] :
    Finite (SimState rules) := by
  let f : SimState rules → State ⊕ (Σ r : rules, Fin r.val.push.length)
    | .ready q => .inl q
    | .pushing r hr idx => .inr ⟨⟨r, hr⟩, idx⟩
  refine Finite.of_injective f fun x y h => ?_
  cases x <;> cases y
  · simp only [f, Sum.inl.injEq] at h
    rw [h]
  · simp [f] at h
  · simp [f] at h
  · simp only [f, Sum.inr.injEq, Sigma.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨hr, hidx⟩ := h
    subst hr
    cases hidx
    rfl

/-- Compile a set of stack-replacement rules into a primitive one-stack `MPDA`. Each rule `r`
executes by popping `r.pop` on `r.label` and then pushing `r.push` from back to front on ε-steps. -/
def compileMPDA (rules : Set (PushdownRule State Symbol Γ))
    (start accept : Set State) : MPDA 1 (SimState rules) (Option Symbol) Γ where
  Tr
    | .ready q, (a, .pop 0 γ), .ready q' =>
        ∃ r ∈ rules, r.src = q ∧ r.label = a ∧ r.pop = γ ∧ r.dst = q' ∧ r.push = []
    | .ready q, (a, .pop 0 γ), .pushing r _ idx =>
        r.src = q ∧ r.label = a ∧ r.pop = γ ∧ idx.val + 1 = r.push.length
    | .pushing r _ idx, (none, .push 0 γ), .ready q' =>
        idx.val = 0 ∧ γ = r.push[idx.val]'idx.isLt ∧ q' = r.dst
    | .pushing r₁ _ idx₁, (none, .push 0 γ), .pushing r₂ _ idx₂ =>
        r₁ = r₂ ∧ idx₂.val + 1 = idx₁.val ∧ γ = r₁.push[idx₁.val]'idx₁.isLt
    | _, _, _ => False
  start := .ready '' start
  accept := .ready '' accept

/-- The initial states of `compileMPDA rules start accept` are `SimState.ready '' start`. -/
@[simp]
theorem compileMPDA_start (rules : Set (PushdownRule State Symbol Γ))
    (start accept : Set State) :
    (compileMPDA rules start accept).start = SimState.ready '' start := by rfl

/-- The accepting states of `compileMPDA rules start accept` are `SimState.ready '' accept`. -/
@[simp]
theorem compileMPDA_accept (rules : Set (PushdownRule State Symbol Γ))
    (start accept : Set State) :
    (compileMPDA rules start accept).accept = SimState.ready '' accept := by rfl

private theorem compileMPDA_push_chain {rules : Set (PushdownRule State Symbol Γ)}
    {start accept : Set State} {r : PushdownRule State Symbol Γ} (hr : r ∈ rules) :
    ∀ (j : ℕ) (hj : j < r.push.length) (tail : List Γ),
      ∃ μs, μs.length = j + 1 ∧ (μs.map Prod.fst).reduceOption = [] ∧
        (compileMPDA rules start accept).configLTS.MTr
          ⟨.pushing r hr ⟨j, hj⟩, MPDA.Stacks.single (r.push.drop (j + 1) ++ tail)⟩
          μs ⟨.ready r.dst, MPDA.Stacks.single (r.push ++ tail)⟩
  | 0, hj, tail =>
    ⟨[(none, .push 0 r.push[0])], rfl, rfl, .single _ (MPDA.configLTS_tr.mpr ⟨⟨rfl, rfl, rfl⟩,
      MPDA.Op.apply_push_single.mpr (congrArg (fun l => MPDA.Stacks.single (l ++ tail))
        (List.cons_getElem_drop_succ (h := hj)).symm)⟩)⟩
  | j + 1, hj, tail =>
    let ⟨μs, hlen, hred, hrun⟩ := compileMPDA_push_chain hr j (Nat.lt_of_succ_lt hj) tail
    ⟨(none, .push 0 r.push[j + 1]) :: μs, by simp [hlen], hred,
      .stepL ((MPDA.configLTS_tr (c' := ⟨SimState.pushing r hr ⟨j, Nat.lt_of_succ_lt hj⟩,
          MPDA.Stacks.single (r.push.drop (j + 1) ++ tail)⟩)).mpr
        ⟨⟨rfl, rfl, rfl⟩, MPDA.Op.apply_push_single.mpr
          (congrArg (fun l => MPDA.Stacks.single (l ++ tail))
            (List.cons_getElem_drop_succ (h := hj)).symm)⟩) hrun⟩

/-- Executing a single rule `r ∈ rules` in `compileMPDA` takes exactly `1 + r.push.length`
primitive `MPDA` steps (one pop followed by `r.push.length` ε-pushes). -/
theorem compileMPDA_configLTS_step {rules : Set (PushdownRule State Symbol Γ)}
    {start accept : Set State} {r : PushdownRule State Symbol Γ} (hr : r ∈ rules) (tail : List Γ) :
    ∃ μs : List (Option Symbol × MPDA.Op 1 Γ),
      μs.length = 1 + r.push.length ∧
      (μs.map Prod.fst).reduceOption = Option.toList r.label ∧
      (compileMPDA rules start accept).configLTS.MTr
        ⟨.ready r.src, MPDA.Stacks.single (r.pop :: tail)⟩ μs
        ⟨.ready r.dst, MPDA.Stacks.single (r.push ++ tail)⟩ := by
  rcases hlen : r.push.length with _ | k
  · have hp := List.eq_nil_of_length_eq_zero hlen
    exact ⟨[(r.label, .pop 0 r.pop)], rfl, by cases r.label <;> rfl,
      .single _ (MPDA.configLTS_tr.mpr ⟨⟨r, hr, rfl, rfl, rfl, rfl, hp⟩,
        MPDA.Op.apply_pop_single.mpr ⟨tail, rfl, by simp [hp]⟩⟩)⟩
  · obtain ⟨μs, hμ, hred, hchain⟩ :=
      compileMPDA_push_chain (start := start) (accept := accept) hr k (by omega) tail
    rw [← hlen, List.drop_length, List.nil_append] at hchain
    exact ⟨(r.label, .pop 0 r.pop) :: μs, by simp [hμ, Nat.add_comm],
      by cases r.label <;> simp [hred],
      .stepL ((MPDA.configLTS_tr (c' := ⟨SimState.pushing r hr ⟨k, by omega⟩,
          MPDA.Stacks.single tail⟩)).mpr
        ⟨⟨rfl, rfl, rfl, hlen.symm⟩, MPDA.Op.apply_pop_single.mpr ⟨tail, rfl, rfl⟩⟩) hchain⟩

/-- Project a `compileMPDA` configuration to the target configuration of `replaceLTS` that it is
about to reach once any in-flight rule pushes finish. -/
private def targetConfig {rules : Set (PushdownRule State Symbol Γ)} :
    MPDA.Config 1 (SimState rules) Γ → MPDA.Config 1 State Γ
  | ⟨.ready q, σ⟩ => ⟨q, σ⟩
  | ⟨.pushing r _ idx, σ⟩ => ⟨r.dst, MPDA.Stacks.single (r.push.take (idx.val + 1) ++ σ 0)⟩

private theorem compileMPDA_tr_inv {rules : Set (PushdownRule State Symbol Γ)}
    {start accept : Set State} {s₁ s₂ : SimState rules} {a : Option Symbol} {op : MPDA.Op 1 Γ}
    (h : (compileMPDA rules start accept).Tr s₁ (a, op) s₂) :
    ∃ r, ∃ hr : r ∈ rules,
      (s₁ = .ready r.src ∧ a = r.label ∧ op = .pop 0 r.pop ∧
        ((s₂ = .ready r.dst ∧ r.push = []) ∨
          ∃ idx : Fin r.push.length, s₂ = .pushing r hr idx ∧ idx.val + 1 = r.push.length)) ∨
      (∃ idx : Fin r.push.length, s₁ = .pushing r hr idx ∧ a = none ∧
        op = .push 0 r.push[idx] ∧
        ((s₂ = .ready r.dst ∧ idx.val = 0) ∨
          ∃ idx' : Fin r.push.length, s₂ = .pushing r hr idx' ∧ idx'.val + 1 = idx.val)) := by
  rcases op with _ | ⟨i, γ⟩ | ⟨i, γ⟩
  · simp [compileMPDA] at h
  all_goals obtain rfl := Fin.eq_zero i
  · rcases s₁, s₂, a with ⟨_ | ⟨r₁, hr₁, idx₁⟩, _ | ⟨r₂, hr₂, idx₂⟩, _ | _⟩
    case pushing.ready.none =>
      obtain ⟨h0, rfl, rfl⟩ := h
      exact ⟨r₁, hr₁, Or.inr ⟨idx₁, rfl, rfl, rfl, Or.inl ⟨rfl, h0⟩⟩⟩
    case pushing.pushing.none =>
      obtain ⟨rfl, hidx, rfl⟩ := h
      exact ⟨r₁, hr₁, Or.inr ⟨idx₁, rfl, rfl, rfl, Or.inr ⟨idx₂, rfl, hidx⟩⟩⟩
    all_goals exact False.elim h
  · rcases s₁, s₂ with ⟨q | _, q' | ⟨r₂, hr₂, idx₂⟩⟩
    case ready.ready =>
      obtain ⟨r, hr, rfl, rfl, rfl, rfl, hp⟩ := h
      exact ⟨r, hr, Or.inl ⟨rfl, rfl, rfl, Or.inl ⟨rfl, hp⟩⟩⟩
    case ready.pushing =>
      obtain ⟨rfl, rfl, rfl, hidx⟩ := h
      exact ⟨r₂, hr₂, Or.inl ⟨rfl, rfl, rfl, Or.inr ⟨idx₂, rfl, hidx⟩⟩⟩
    all_goals simp [compileMPDA] at h

private theorem compileMPDA_tr_target {rules : Set (PushdownRule State Symbol Γ)}
    {start accept : Set State} {c₁ c₂ : MPDA.Config 1 (SimState rules) Γ}
    {a : Option Symbol} {op : MPDA.Op 1 Γ}
    (htr : (compileMPDA rules start accept).configLTS.Tr c₁ (a, op) c₂) :
    (replaceLTS rules).Tr (targetConfig c₁) a (targetConfig c₂) ∨
      (a = none ∧ targetConfig c₁ = targetConfig c₂) := by
  obtain ⟨hctr, happ⟩ := MPDA.configLTS_tr.mp htr
  rcases c₁, c₂ with ⟨⟨st₁, σ₁⟩, ⟨st₂, σ₂⟩⟩
  obtain ⟨s₁, rfl⟩ : ∃ s₁, σ₁ = MPDA.Stacks.single s₁ := ⟨σ₁ 0, MPDA.Stacks.eq_single_iff.mpr rfl⟩
  rcases compileMPDA_tr_inv hctr with
    ⟨r, hr, ⟨rfl, rfl, rfl, h₂⟩ | ⟨idx, rfl, rfl, rfl, h₂⟩⟩
  · obtain ⟨tail, htail, rfl⟩ := MPDA.Op.apply_pop_single.mp happ
    rcases h₂ with ⟨rfl, hp⟩ | ⟨idx, rfl, hidx⟩
    · exact Or.inl ⟨r, hr, rfl, rfl, rfl, tail, htail, hp ▸ rfl⟩
    · exact Or.inl ⟨r, hr, rfl, rfl, rfl, tail, htail,
        by simp [targetConfig, hidx, MPDA.Stacks.single]⟩
  · obtain rfl := MPDA.Op.apply_push_single.mp happ
    have htake := congrArg (· ++ s₁) (List.take_succ_eq_append_getElem idx.isLt)
    rcases h₂ with ⟨rfl, h0⟩ | ⟨idx₂, rfl, hidx⟩
    · exact Or.inr ⟨rfl, MPDA.Config.ext rfl (congrArg MPDA.Stacks.single
        (by simpa [h0, MPDA.Stacks.single] using htake))⟩
    · exact Or.inr ⟨rfl, MPDA.Config.ext rfl (congrArg MPDA.Stacks.single
        (by simpa [show r.push.take idx.val = r.push.take (idx₂.val + 1) by rw [hidx],
          MPDA.Stacks.single] using htake))⟩

/-- Saturated runs of `compileMPDA` between `.ready` states correspond exactly to saturated runs
of `replaceLTS`. -/
theorem compileMPDA_sMTr_iff (rules : Set (PushdownRule State Symbol Γ))
    (start accept : Set State) {q q' : State} {σ σ' : MPDA.Stacks 1 Γ} {xs : List Symbol} :
    (compileMPDA rules start accept).inputLTS.SMTr ⟨.ready q, σ⟩ (xs.map some) ⟨.ready q', σ'⟩ ↔
      (replaceLTS rules).SMTr ⟨q, σ⟩ (xs.map some) ⟨q', σ'⟩ := by
  let rec hsim {c₁ c₂ μs} : (compileMPDA rules start accept).configLTS.MTr c₁ μs c₂ →
      ∃ νs, νs.reduceOption = (μs.map Prod.fst).reduceOption ∧
        (replaceLTS rules).MTr (targetConfig c₁) νs (targetConfig c₂)
    | .refl => ⟨[], rfl, .refl⟩
    | @LTS.MTr.stepL _ _ _ _ (a, _) _ _ _ htr hm =>
      let ⟨νs, hred, hmtr⟩ := hsim hm
      (compileMPDA_tr_target htr).elim
        (fun hstep => ⟨a :: νs, by cases a <;> simp [hred], .stepL hstep hmtr⟩)
        (fun ⟨ha, heq⟩ => ⟨νs, by simp [ha, hred], heq ▸ hmtr⟩)
  let rec hback {c c' : MPDA.Config 1 State Γ} {νs} : (replaceLTS rules).MTr c νs c' →
      ∃ μs, (μs.map Prod.fst).reduceOption = νs.reduceOption ∧
        (compileMPDA rules start accept).configLTS.MTr
          ⟨.ready c.state, c.contents⟩ μs ⟨.ready c'.state, c'.contents⟩
    | .refl => ⟨[], rfl, .refl⟩
    | .stepL htr hrest => by
      obtain ⟨r, hr, hsrc, rfl, hdst, tail, htop, hnext⟩ := htr
      obtain ⟨μs₁, -, hred₁, hrun₁⟩ := @compileMPDA_configLTS_step _ _ _ _ start accept _ hr tail
      obtain ⟨μs₂, hred₂, hrun₂⟩ := hback hrest
      rw [← hsrc, MPDA.Stacks.eq_single_iff.mpr htop]
      exact ⟨μs₁ ++ μs₂,
        by cases hlab : r.label <;> simp [List.reduceOption_append, hred₁, hred₂, hlab],
        hrun₁.comp _ (by rwa [← hdst, MPDA.Stacks.eq_single_iff.mpr hnext] at hrun₂)⟩
  exact ⟨fun h => MPDA.inputLTS_sMTr_iff.mp h |> fun ⟨_, hred, hr⟩ =>
      LTS.sMTr_map_some_iff.mpr (hred ▸ hsim hr),
    fun h => LTS.sMTr_map_some_iff.mp h |> fun ⟨_, hred, hr⟩ =>
      MPDA.inputLTS_sMTr_iff.mpr (hred ▸ hback hr)⟩

/-- `compileMPDA` has finitely many transitions whenever `rules` is finite. -/
theorem compileMPDA_finiteTransitions {rules : Set (PushdownRule State Symbol Γ)}
    (start accept : Set State) (hrules : rules.Finite) :
    (compileMPDA rules start accept).FiniteTransitions := by
  have : Finite rules := hrules.to_subtype
  let dstOf (r : rules) : Option (Fin r.val.push.length) → SimState rules :=
    Option.elim' (.ready r.val.dst) (.pushing r.val r.property)
  refine (Set.finite_iUnion fun r : rules =>
    (Set.finite_range fun d =>
      MPDA.Transition.mk (.ready r.val.src) r.val.label (.pop 0 r.val.pop) (dstOf r d)).union
    (Set.finite_range fun p : Fin r.val.push.length × _ =>
      MPDA.Transition.mk (.pushing r.val r.property p.fst) none (.push 0 r.val.push[p.fst])
        (dstOf r p.snd))).subset ?_
  rintro ⟨src, sym, op, dst⟩ ht
  rcases compileMPDA_tr_inv (start := start) (accept := accept) ht with
    ⟨r, hr, ⟨rfl, rfl, rfl, ⟨rfl, -⟩ | ⟨i, rfl, -⟩⟩ | ⟨i, rfl, rfl, rfl, ⟨rfl, -⟩ | ⟨j, rfl, -⟩⟩⟩
  · exact Set.mem_iUnion.mpr ⟨⟨r, hr⟩, Or.inl ⟨none, rfl⟩⟩
  · exact Set.mem_iUnion.mpr ⟨⟨r, hr⟩, Or.inl ⟨some i, rfl⟩⟩
  · exact Set.mem_iUnion.mpr ⟨⟨r, hr⟩, Or.inr ⟨⟨i, none⟩, rfl⟩⟩
  · exact Set.mem_iUnion.mpr ⟨⟨r, hr⟩, Or.inr ⟨⟨i, some j⟩, rfl⟩⟩

end PushdownRule

end Cslib.Automata

/-! ### Boundary checks -/

section BoundaryExamples

open Cslib Cslib.Automata

/-- A `PDA` with no accepting states, recognizing the empty language `∅`. -/
private def emptyPDA : PDA Unit Bool Unit where
  Tr _ _ _ := False
  start := {()}
  accept := ∅

private example (xs : List Bool) : xs ∉ Acceptor.language emptyPDA.toEmptyStack := by
  rw [PDA.language_toEmptyStack]
  simp [Acceptor.mem_language, PDA.accepts_iff, emptyPDA]

/-- An empty-stack PDA with no transitions, recognizing the empty language `∅`. -/
private def emptyEmptyStack : PDA.EmptyStack Unit Bool Unit where
  Tr _ _ _ := False
  start := {()}
  bottom := ()

private example (xs : List Bool) : xs ∉ Acceptor.language emptyEmptyStack.toPDA := by
  rw [PDA.EmptyStack.language_toPDA, Acceptor.mem_language, PDA.EmptyStack.accepts_iff]
  rintro ⟨_, _, _, μs, -, hrun⟩
  cases μs with
  | nil =>
    have hEq := congrFun (congrArg MPDA.Config.contents (LTS.MTr.nil_eq _ hrun)) 0
    simp [MPDA.Stacks.single, MPDA.Stacks.empty] at hEq
  | cons _ _ =>
    obtain ⟨_, htr, -⟩ := LTS.MTr.cons_iff.mp hrun
    exact (MPDA.configLTS_tr.mp htr).1

/-- A `PDA` with no transitions whose start state is accepting, recognizing `{[]}`. -/
private def epsPDA : PDA Unit Bool Unit where
  Tr _ _ _ := False
  start := {()}
  accept := {()}

private example : [] ∈ Acceptor.language epsPDA.toEmptyStack := by
  rw [PDA.language_toEmptyStack, Acceptor.mem_language, PDA.accepts_iff]
  exact ⟨(), rfl, (), rfl, [], rfl, .refl⟩

private example : [true] ∉ Acceptor.language epsPDA.toEmptyStack := by
  rw [PDA.language_toEmptyStack, Acceptor.mem_language, PDA.accepts_iff]
  rintro ⟨_, _, _, _, μs, hred, hrun⟩
  cases hrun with
  | refl => simp [List.reduceOption] at hred
  | stepL htr _ => exact (MPDA.configLTS_tr.mp htr).1

/-- An empty-stack PDA that ε-pops its bottom symbol, recognizing `{[]}`. -/
private def epsEmptyStack : PDA.EmptyStack Unit Bool Unit where
  Tr _ μ _ := μ = (none, .pop 0 ())
  start := {()}
  bottom := ()

private example : [] ∈ Acceptor.language epsEmptyStack.toPDA := by
  rw [PDA.EmptyStack.language_toPDA, Acceptor.mem_language, PDA.EmptyStack.accepts_iff]
  have hstep : epsEmptyStack.toMPDA.configLTS.Tr
      ⟨(), MPDA.Stacks.single [()]⟩ (none, .pop 0 ()) ⟨(), MPDA.Stacks.empty⟩ :=
    MPDA.configLTS_tr.mpr ⟨rfl, MPDA.Op.apply_pop_single.mpr
      ⟨[], rfl, MPDA.Stacks.empty_eq_single.symm⟩⟩
  exact ⟨(), rfl, (), [(none, .pop 0 ())], rfl, LTS.MTr.single _ hstep⟩

private example : [true] ∉ Acceptor.language epsEmptyStack.toPDA := by
  rw [PDA.EmptyStack.language_toPDA, Acceptor.mem_language, PDA.EmptyStack.accepts_iff]
  rintro ⟨_, _, _, μs, hred, hrun⟩
  have hnil : ∀ {c c' μs}, epsEmptyStack.toMPDA.configLTS.MTr c μs c' →
      (μs.map Prod.fst).reduceOption = [] := by
    intro c c' μs hm
    induction hm with
    | refl => rfl
    | stepL htr _ ih =>
      obtain ⟨rfl, -⟩ := MPDA.configLTS_tr.mp htr
      simpa using ih
  exact absurd ((hnil hrun).symm.trans hred) (by decide)

/-- An empty-stack PDA that only accepts `[true]` by popping its initial stack symbol on `true`.
Checks that the empty word `[]` is not vacuously accepted in empty-stack mode. -/
private def oneStepEmptyStack : PDA.EmptyStack Unit Bool Unit where
  Tr _ μ _ := μ = (some true, .pop 0 ())
  start := {()}
  bottom := ()

private example : [true] ∈ Acceptor.language oneStepEmptyStack.toPDA := by
  rw [PDA.EmptyStack.language_toPDA, Acceptor.mem_language, PDA.EmptyStack.accepts_iff]
  have hstep : oneStepEmptyStack.toMPDA.configLTS.Tr
      ⟨(), MPDA.Stacks.single [()]⟩ (some true, .pop 0 ()) ⟨(), MPDA.Stacks.empty⟩ :=
    MPDA.configLTS_tr.mpr ⟨rfl, MPDA.Op.apply_pop_single.mpr
      ⟨[], rfl, MPDA.Stacks.empty_eq_single.symm⟩⟩
  exact ⟨(), rfl, (), [(some true, .pop 0 ())], rfl, LTS.MTr.single _ hstep⟩

private example : [] ∉ Acceptor.language oneStepEmptyStack.toPDA.toEmptyStack := by
  rw [PDA.language_toEmptyStack, PDA.EmptyStack.language_toPDA, Acceptor.mem_language,
    PDA.EmptyStack.accepts_iff]
  rintro ⟨_, _, _, μs, hred, hrun⟩
  cases μs with
  | nil =>
    have hEq := congrFun (congrArg MPDA.Config.contents (LTS.MTr.nil_eq _ hrun)) 0
    simp [MPDA.Stacks.single, MPDA.Stacks.empty] at hEq
  | cons μ μs' =>
    obtain ⟨_, htr, -⟩ := LTS.MTr.cons_iff.mp hrun
    obtain ⟨rfl, -⟩ := MPDA.configLTS_tr.mp htr
    simp [List.reduceOption] at hred

end BoundaryExamples
