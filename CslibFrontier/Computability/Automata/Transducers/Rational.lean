/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Automata.Transducers.Transducer
public import Cslib.Computability.Languages.LanguageHom
public import Mathlib.Computability.DFA
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma

/-!
# Rational transducers and Nivat's theorem

Formalizes rational transducers (a-transducers) and their normal-form characterization from
Mateescu and Salomaa, *Aspects of Classical Language Theory* [MateescuSalomaa1997], implementing
CSLib's `Cslib.Automata.Transducer` interface:

* `Cslib.Automata.RationalTransducer`: a finite-state transducer whose moves are quadruples
  `(a, s, s', b) ∈ (Σᵢ ∪ {ε}) × S × S × (Σₒ ∪ {ε})`, packaged with a named `Move` record,
  instantaneous-description semantics (`IDStep` / `IDSteps`), an equivalent compositional `Run`
  relation, and a `Transducer` instance.
* Closure under morphisms, inverse morphisms, regular intersections, and composition
  (`ofHom`, `ofPreimage`, `exists_ofInterRegular`, `comp`).
* **Nivat's theorem** (`exists_nivat_representation`, [Nivat1968]; [MateescuSalomaa1997], Vol. 1,
  Ch. 4, §3.2, Theorem 3.8, p. 207; unrestricted iff in `exists_translates_iff_iff`, [Yu1997],
  Vol. 1, Ch. 2, §2.4, Theorem 2.15, p. 68): for every rational transducer `T` over finite
  alphabets `Σᵢ, Σₒ`, there exist a finite alphabet `E`, morphisms `h : E* → Σᵢ*`,
  `g : E* → Σₒ*`, and a regular language `R ⊆ E*` such that `T(L) = g(h⁻¹(L) ∩ R)` for every
  language `L ⊆ Σᵢ*`; moreover, if `T` is step-nonerasing (`IsStepNonerasing`), then `g` is
  `ε`-free (`∀ e, g [e] ≠ []`). In [MateescuSalomaa1997] (Vol. 1, Ch. 4, §3.2, pp. 205–206),
  a-transducers are defined with single-letter-or-`ε` moves and their `λ`-free predicate on
  p. 206 is exactly `IsStepNonerasing` for that model; they also distinguish the broader
  word-move model and explain why normalizing word moves to single-letter moves can lose
  `λ`-freeness. Because single-letter moves read at most one symbol per step,
  `IsStepNonerasing` forces `u.length ≤ v.length` (`IsStepNonerasing.length_le`), and the unary
  boundary witness below (`[(), ()] ↦ [()]`) rules out the `ε`-free Nivat converse for
  step-nonerasing single-letter moves. For a word-move transducer model, the `ε`-free Nivat
  converse holds by labeling each edge for `e` of a DFA for `R` with `(h [e], g [e])`; the
  `ε`-free Nivat converse for word-move transducers remains open here only as a formalization
  gap (this module formalizes the single-letter move model).

`RationalTransducer` complements CSLib's `Cslib.Automata.NA.εTransducer`: whereas
`NA.εTransducer` requires `[HasTau]`/`[DecidableEqTau]` instances on its input and output
alphabets, takes a set of initial states `start : Set State`, and does not bundle
`Finite State`, `RationalTransducer` works over arbitrary alphabets via `Option`-tagged moves
and bundles `Finite State` (with a single initial state) as needed for Nivat's theorem and
`Cslib.LanguageFamily`.

## Main definitions

* `Cslib.Automata.RationalTransducer.Move`: a quadruple transition `(input, src, dst, output)`.
* `Cslib.Automata.RationalTransducer`: finite-state rational transducer.
* `Cslib.Automata.RationalTransducer.IDStep`, `IDSteps`, `Run`: operational semantics.
* `Cslib.Automata.RationalTransducer.apply`: induced language transformation `T(L)`.
* `Cslib.Automata.RationalTransducer.IsStepNonerasing`: predicate for step-nonerasing
  single-letter transducers (every move writes an output letter, matching the `λ`-free predicate
  of [MateescuSalomaa1997], Vol. 1, Ch. 4, §3.2, p. 206, for single-letter-or-`ε` moves; forces
  non-length-decreasing runs and is strictly narrower than word-move `ε`-free a-transducers).
* `Cslib.Automata.RationalTransducer.between`, `inv`, `ofHom`, `ofPreimage`, `comp`: transducer
  combinators.

## Main results

* `Cslib.Automata.RationalTransducer.run_iff_idSteps`: equivalence of `Run` and instantaneous
  description derivations.
* `Cslib.Automata.RationalTransducer.IsStepNonerasing.length_le`: step-nonerasing single-letter
  transducers are non-length-decreasing (`u.length ≤ v.length`).
* `Cslib.Automata.RationalTransducer.apply_ofHom`,
  `Cslib.Automata.RationalTransducer.apply_ofPreimage`,
  `Cslib.Automata.RationalTransducer.exists_ofInterRegular`,
  `Cslib.Automata.RationalTransducer.apply_comp`: rational transduction combinators and composition.
* `Cslib.Automata.RationalTransducer.exists_nivat_representation`: Nivat's theorem ([Nivat1968];
  [MateescuSalomaa1997], Vol. 1, Ch. 4, §3.2, Theorem 3.8, p. 207).
* `Cslib.Automata.RationalTransducer.exists_translates_iff_iff`: a relation is computed by a
  rational transducer iff it is `{(h w, g w) | w ∈ R}` for a regular `R` and morphisms `h`, `g`
  ([Yu1997], Vol. 1, Ch. 2, §2.4, Theorem 2.15, p. 68).

## References

* [A. Mateescu and A. Salomaa, *Aspects of Classical Language Theory*, Handbook of Formal
  Languages, Vol. 1, Chapter 4, pp. 175–251][MateescuSalomaa1997]
* [M. Nivat, *Transductions des langages de Chomsky*, Annales de l'Institut Fourier 18 (1),
  pp. 339–455][Nivat1968]
* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Chapter 2,
  pp. 41–110][Yu1997]
-/

public section

namespace Cslib.Automata

open Relation

universe v

/-- A single move `(a, s, s', b)` of a rational transducer reading `input : Option InSymbol` in
state `src`, transitioning to `dst`, and writing `output : Option OutSymbol`
[MateescuSalomaa1997]. -/
@[ext]
structure RationalTransducer.Move (State InSymbol OutSymbol : Type*) where
  /-- Input letter consumed, or `none` for an `ε`-input move. -/
  input : Option InSymbol
  /-- Source state. -/
  src : State
  /-- Target state. -/
  dst : State
  /-- Output letter written, or `none` for an `ε`-output move. -/
  output : Option OutSymbol
deriving DecidableEq

namespace RationalTransducer.Move

/-- Equivalence between `Move` and a nested product, yielding finiteness. -/
private def equiv {State InSymbol OutSymbol : Type*} :
    Move State InSymbol OutSymbol ≃ Option InSymbol × State × State × Option OutSymbol where
  toFun m := (m.input, m.src, m.dst, m.output)
  invFun
    | (input, src, dst, output) => ⟨input, src, dst, output⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {State InSymbol OutSymbol : Type*} [Finite State] [Finite InSymbol] [Finite OutSymbol] :
    Finite (Move State InSymbol OutSymbol) :=
  Finite.of_equiv _ equiv.symm

end RationalTransducer.Move

/-- A rational transducer (a-transducer) `T = (S, Σᵢ, Σₒ, M, s₀, S_f)` [MateescuSalomaa1997].

Unlike CSLib's `Cslib.Automata.NA.εTransducer` (which requires `[HasTau]`/`[DecidableEqTau]` on
both alphabets, uses `start : Set State`, and leaves finiteness unbundled), `RationalTransducer`
works over arbitrary alphabets via `Option` moves and bundles `Finite State` for
`Cslib.LanguageFamily` and Nivat's theorem. -/
structure RationalTransducer (InSymbol OutSymbol : Type v) where
  /-- The state alphabet. -/
  State : Type
  /-- The state alphabet is finite. -/
  finiteState : Finite State
  /-- Initial state. -/
  start : State
  /-- Final (accepting) states. -/
  accept : Set State
  /-- Transition moves. -/
  moves : Set (RationalTransducer.Move State InSymbol OutSymbol)

namespace RationalTransducer

attribute [instance] finiteState

/-- Inductive run relation over an arbitrary move set `M`: `MovesRun M s s' u v` means `M` moves
from state `s` to state `s'` reading `u` and emitting `v`. -/
inductive MovesRun {State : Type*} {α β : Type*} (M : Set (Move State α β)) :
    State → State → List α → List β → Prop
  | refl (s : State) : MovesRun M s s [] []
  | step {s' s'' : State} {m : Move State α β} {u : List α} {v : List β}
      (hm : m ∈ M) (hrest : MovesRun M m.dst s'' u v) (hs' : m.src = s') :
      MovesRun M s' s'' (m.input.toList ++ u) (m.output.toList ++ v)

theorem MovesRun.trans {State : Type*} {α β : Type*} {M : Set (Move State α β)}
    {s₁ s₂ s₃ : State} {u₁ u₂ : List α} {v₁ v₂ : List β}
    (h₁ : MovesRun M s₁ s₂ u₁ v₁) (h₂ : MovesRun M s₂ s₃ u₂ v₂) :
    MovesRun M s₁ s₃ (u₁ ++ u₂) (v₁ ++ v₂) := by
  induction h₁ with
  | refl => simpa using h₂
  | step hm _ hs ih =>
    simpa [List.append_assoc] using MovesRun.step hm (ih h₂) hs

section Semantics

variable {α β γ : Type v} (T : RationalTransducer α β)

/-- An instantaneous description `(state, unreadInput, producedOutput)` of `T`
[MateescuSalomaa1997]. -/
@[ext]
structure Config (State InSymbol OutSymbol : Type*) where
  /-- Current control state. -/
  state : State
  /-- Remaining unread input word. -/
  unread : List InSymbol
  /-- Output word written so far. -/
  written : List OutSymbol

/-- One instantaneous-description move `(s, a ++ u, v) ⊢ (s', u, v ++ b)`
[MateescuSalomaa1997]. -/
inductive IDStep : Config T.State α β → Config T.State α β → Prop
  | mk {m : Move T.State α β} (hm : m ∈ T.moves) (u : List α) (v : List β) :
      IDStep ⟨m.src, m.input.toList ++ u, v⟩ ⟨m.dst, u, v ++ m.output.toList⟩

/-- Reflexive-transitive closure of `IDStep`. -/
abbrev IDSteps : Config T.State α β → Config T.State α β → Prop :=
  ReflTransGen T.IDStep

/-- Inductive run relation: `T.Run s s' u v` means `T` can move from state `s` to state `s'`
reading exactly `u` and emitting exactly `v`. -/
abbrev Run : T.State → T.State → List α → List β → Prop :=
  MovesRun T.moves

private theorem Run.to_idSteps {T : RationalTransducer α β} {s s' : T.State} {u u' : List α}
    {v v₀ : List β} (h : T.Run s s' u v) : T.IDSteps ⟨s, u ++ u', v₀⟩ ⟨s', u', v₀ ++ v⟩ := by
  induction h generalizing v₀ with
  | refl => simpa using ReflTransGen.refl
  | @step s₁ s₂ m u₁ v₁ hm _ hs ih =>
    subst hs
    have h1 : T.IDStep ⟨m.src, m.input.toList ++ (u₁ ++ u'), v₀⟩
        ⟨m.dst, u₁ ++ u', v₀ ++ m.output.toList⟩ := IDStep.mk hm (u₁ ++ u') v₀
    have h2 := ih (v₀ := v₀ ++ m.output.toList)
    simpa [List.append_assoc] using ReflTransGen.head h1 h2

private theorem idSteps_to_run {c₁ c₂ : Config T.State α β} (h : T.IDSteps c₁ c₂) :
    ∃ u v, c₁.unread = u ++ c₂.unread ∧ c₂.written = c₁.written ++ v ∧
      T.Run c₁.state c₂.state u v := by
  induction h with
  | refl => exact ⟨[], [], rfl, by simp, .refl _⟩
  | tail _ hstep ih =>
    obtain ⟨u, v, hun, hwr, hrun⟩ := ih
    cases hstep with
    | @mk m hm u' v' =>
      refine ⟨u ++ m.input.toList, v ++ m.output.toList, ?_, ?_, ?_⟩
      · simpa [List.append_assoc] using hun
      · rw [show v' = c₁.written ++ v from hwr, List.append_assoc]
      · exact hrun.trans (by simpa using MovesRun.step hm (.refl m.dst) rfl)

/-- `T.Run s s' u v` is equivalent to `(s, u, ε) ⊢* (s', ε, v)`. -/
theorem run_iff_idSteps {s s' : T.State} {u : List α} {v : List β} :
    T.Run s s' u v ↔ T.IDSteps ⟨s, u, []⟩ ⟨s', [], v⟩ := by
  constructor
  · intro h
    simpa using Run.to_idSteps h (u' := []) (v₀ := [])
  · intro h
    obtain ⟨u', v', hun, hwr, hrun⟩ := T.idSteps_to_run h
    simp only [List.append_nil, List.nil_append] at hun hwr
    rwa [hun, hwr]

/-- `RationalTransducer` implements CSLib's `Transducer` class. -/
instance : Transducer (RationalTransducer α β) α β where
  Translates T u v := ∃ sf ∈ T.accept, T.Run T.start sf u v

theorem translates_iff {u : List α} {v : List β} :
    Transducer.Translates T u v ↔ ∃ sf ∈ T.accept, T.Run T.start sf u v := Iff.rfl

theorem translates_iff_idSteps {u : List α} {v : List β} :
    Transducer.Translates T u v ↔ ∃ sf ∈ T.accept, T.IDSteps ⟨T.start, u, []⟩ ⟨sf, [], v⟩ := by
  simp only [translates_iff, run_iff_idSteps]

/-- The language transformation `T(L) = ⋃_{w ∈ L} T(w)` induced by `T` [MateescuSalomaa1997]. -/
@[expose] def apply (L : Language α) : Language β :=
  {v | ∃ u ∈ L, Transducer.Translates T u v}

@[simp] theorem mem_apply {L : Language α} {v : List β} :
    v ∈ T.apply L ↔ ∃ u ∈ L, Transducer.Translates T u v := Iff.rfl

/-- A single-letter rational transducer is *step-nonerasing* if every move writes an output letter
(`m.output.isSome`).

In [MateescuSalomaa1997] (Vol. 1, Ch. 4, §3.2, pp. 205–206), a-transducers are defined with
single-letter-or-`ε` moves and their `λ`-free predicate on p. 206 is exactly `IsStepNonerasing`
for that model. Because each `Move` reads at most one input letter and writes at most one output
letter, every translation of a step-nonerasing `RationalTransducer` is non-length-decreasing
(`IsStepNonerasing.length_le`). As [MateescuSalomaa1997] (Vol. 1, Ch. 4, §3.2, pp. 205–206) also
note when distinguishing the broader word-move model (moves in `Σᵢ* × S × S × Σₒ⁺`, which can
shorten words such as `a^(2n) ↦ a^n`), normalizing word-move transitions to single-letter moves
can lose `λ`-freeness, so `IsStepNonerasing` is strictly narrower than word-move `ε`-free
a-transducers. -/
@[expose] def IsStepNonerasing : Prop :=
  ∀ m ∈ T.moves, m.output.isSome

/-- Every translation accepted by a step-nonerasing single-letter `RationalTransducer` is
non-length-decreasing (`u.length ≤ v.length`). -/
theorem IsStepNonerasing.length_le {T : RationalTransducer α β} (hT : T.IsStepNonerasing)
    {u : List α} {v : List β} (ht : Transducer.Translates T u v) :
    u.length ≤ v.length := by
  have hrun_le : ∀ {s s' u v}, T.Run s s' u v → u.length ≤ v.length := by
    intro s s' u v hrun
    induction hrun with
    | refl => exact Nat.le_refl 0
    | @step _ _ m _ _ hm _ _ ih =>
      have hout : m.output.toList.length = 1 := by
        cases ho : m.output with
        | none => exact absurd (hT _ hm) (by simp [ho])
        | some _ => simp
      have hin : m.input.toList.length ≤ 1 := by
        cases m.input <;> simp
      simp only [List.length_append]
      omega
  obtain ⟨_, -, hrun⟩ := ht
  exact hrun_le hrun

/-- Restrict `T` to start at state `s` and accept solely at state `s'`. -/
abbrev between (s s' : T.State) : RationalTransducer α β where
  State := T.State
  finiteState := T.finiteState
  start := s
  accept := {s'}
  moves := T.moves

@[simp] theorem translates_between_iff {s s' : T.State} {u : List α} {v : List β} :
    Transducer.Translates (T.between s s') u v ↔ T.Run s s' u v := by
  simp [translates_iff, between]

theorem apply_eq_iSup_between (L : Language α) :
    T.apply L = ⨆ sf ∈ T.accept, (T.between T.start sf).apply L := by
  ext v
  simp only [mem_apply, Language.mem_iSup, translates_between_iff]
  simp only [translates_iff]
  exact ⟨fun ⟨u, hu, sf, hsf, hrun⟩ => ⟨sf, hsf, u, hu, hrun⟩,
    fun ⟨sf, hsf, u, hu, hrun⟩ => ⟨u, hu, sf, hsf, hrun⟩⟩

theorem apply_add (L₁ L₂ : Language α) : T.apply (L₁ + L₂) = T.apply L₁ + T.apply L₂ := by
  ext v
  simp only [mem_apply, Language.mem_add]
  exact ⟨fun ⟨u, hu, ht⟩ => hu.imp (fun h => ⟨u, h, ht⟩) (fun h => ⟨u, h, ht⟩),
    fun h => h.elim (fun ⟨u, hu, ht⟩ => ⟨u, .inl hu, ht⟩) (fun ⟨u, hu, ht⟩ => ⟨u, .inr hu, ht⟩)⟩

theorem run_mul_iff {s s' : T.State} {u₁ u₂ : List α} {v : List β} :
    T.Run s s' (u₁ ++ u₂) v ↔
      ∃ r : T.State, ∃ v₁ v₂ : List β, v = v₁ ++ v₂ ∧ T.Run s r u₁ v₁ ∧ T.Run r s' u₂ v₂ := by
  constructor
  · intro h
    generalize hu : u₁ ++ u₂ = u at h
    induction h generalizing u₁ u₂ with
    | refl s =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hu
      exact ⟨s, [], [], rfl, .refl s, .refl s⟩
    | @step s₁ s₂ m u' v' hm hrest hs ih =>
      subst hs
      rcases hm_in : m.input with _ | a
      · simp only [hm_in, Option.toList_none, List.nil_append] at hu
        obtain ⟨r, v₁, v₂, rfl, hr1, hr2⟩ := ih hu
        refine ⟨r, m.output.toList ++ v₁, v₂, by simp [List.append_assoc], ?_, hr2⟩
        have hstep := MovesRun.step hm hr1 rfl
        simpa [hm_in] using hstep
      · simp only [hm_in, Option.toList_some, List.singleton_append] at hu
        cases u₁ with
        | nil =>
          simp only [List.nil_append] at hu
          refine ⟨m.src, [], m.output.toList ++ v', rfl, .refl _, ?_⟩
          rw [hu]
          have hstep := MovesRun.step hm hrest rfl
          simpa [hm_in] using hstep
        | cons a' u₁' =>
          simp only [List.cons_append] at hu
          obtain ⟨rfl, hu'⟩ := List.cons.inj hu
          obtain ⟨r, v₁, v₂, rfl, hr1, hr2⟩ := ih hu'
          refine ⟨r, m.output.toList ++ v₁, v₂, by simp [List.append_assoc], ?_, hr2⟩
          have hstep := MovesRun.step hm hr1 rfl
          simpa [hm_in] using hstep
  · rintro ⟨r, v₁, v₂, rfl, h1, h2⟩
    exact h1.trans h2

theorem apply_between_mul (s s' : T.State) (L₁ L₂ : Language α) :
    (T.between s s').apply (L₁ * L₂) =
      ⨆ r : T.State, (T.between s r).apply L₁ * (T.between r s').apply L₂ := by
  ext v
  simp only [mem_apply, translates_between_iff, Language.mem_iSup, Language.mem_mul]
  constructor
  · rintro ⟨u, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, hrun⟩
    obtain ⟨r, v₁, v₂, rfl, h1, h2⟩ := T.run_mul_iff.mp hrun
    exact ⟨r, v₁, ⟨u₁, hu₁, h1⟩, v₂, ⟨u₂, hu₂, h2⟩, rfl⟩
  · rintro ⟨r, v₁, ⟨u₁, hu₁, h1⟩, v₂, ⟨u₂, hu₂, h2⟩, rfl⟩
    exact ⟨u₁ ++ u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, h1.trans h2⟩

end Semantics

/-! ### Inverse transducer -/

section Inverse

variable {α β : Type v} (T : RationalTransducer α β)

/-- Swap the input and output tapes of `T`. -/
abbrev inv : RationalTransducer β α where
  State := T.State
  finiteState := T.finiteState
  start := T.start
  accept := T.accept
  moves := (fun m => ⟨m.output, m.src, m.dst, m.input⟩) '' T.moves

theorem run_inv_iff {s s' : T.State} {u : List β} {v : List α} :
    T.inv.Run s s' u v ↔ T.Run s s' v u := by
  constructor
  · intro h
    induction h with
    | refl s => exact .refl s
    | step hm _ hs ih =>
      obtain ⟨m, hmT, rfl⟩ := hm
      exact MovesRun.step hmT ih hs
  · intro h
    induction h with
    | refl s => exact .refl s
    | step hm _ hs ih =>
      exact MovesRun.step (M := T.inv.moves) ⟨_, hm, rfl⟩ ih hs

theorem translates_inv_iff {u : List β} {v : List α} :
    Transducer.Translates T.inv u v ↔ Transducer.Translates T v u := by
  simp only [translates_iff, run_inv_iff]

end Inverse

/-! ### Cone operations and composition -/

section Combinators

variable {α β γ : Type}

/-- State space of the transducer realizing a morphism `h : Language.Hom α β`: either ready (`none`)
or emitting letter `i` of `h [a]`. -/
private abbrev HomState (h : Language.Hom α β) : Type :=
  Option (Σ a : α, Fin (h [a]).length)

/-- Next state after emitting a letter at index `k - 1` of `h [a]`: `some ⟨a, ⟨k, _⟩⟩` if further
letters remain, otherwise `none`. -/
private def homNext (h : Language.Hom α β) (a : α) (k : ℕ) : HomState h :=
  if hk : k < (h [a]).length then some ⟨a, ⟨k, hk⟩⟩ else none

/-- Rational transducer realizing the morphism `h : Language.Hom α β` over a finite input alphabet
`α` [MateescuSalomaa1997]. When `h [a]` is nonempty, the reading move emits `(h [a])[0]` directly
(returning to `none` if `(h [a]).length = 1`, otherwise entering `some ⟨a, ⟨1, _⟩⟩`), so `ofHom h`
is step-nonerasing if and only if `h` is `ε`-free (`isStepNonerasing_ofHom_iff`). -/
def ofHom [Finite α] (h : Language.Hom α β) : RationalTransducer α β where
  State := HomState h
  finiteState := by
    let _ : Fintype α := Fintype.ofFinite α
    exact Fintype.finite inferInstance
  start := none
  accept := {none}
  moves :=
    {m | (∃ a : α, h [a] = [] ∧ m = ⟨some a, none, none, none⟩) ∨
      (∃ (a : α) (hpos : 0 < (h [a]).length),
        m = ⟨some a, none, homNext h a 1, some (h [a])[0]⟩) ∨
      (∃ (a : α) (i : Fin (h [a]).length),
        m = ⟨none, some ⟨a, i⟩, homNext h a (i.val + 1), some (h [a])[i]⟩)}

/-- `ofHom h` is step-nonerasing if and only if `h` is `ε`-free (`∀ a, h [a] ≠ []`). -/
theorem isStepNonerasing_ofHom_iff [Finite α] (h : Language.Hom α β) :
    (ofHom h).IsStepNonerasing ↔ ∀ a : α, h [a] ≠ [] := by
  constructor
  · intro hne a ha
    have hm : Move.mk (some a) (none : HomState h) none none ∈ (ofHom h).moves :=
      .inl ⟨a, ha, rfl⟩
    exact Bool.false_ne_true (hne _ hm)
  · intro hh m hm
    rcases hm with ⟨a, ha, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact absurd ha (hh a)
    · rfl
    · rfl

private theorem ofHom_run_suffix [Finite α] (h : Language.Hom α β) (a : α) (k : ℕ) :
    (ofHom h).Run (homNext h a k) none [] ((h [a]).drop k) := by
  unfold homNext
  split_ifs with hk
  · have hstep : Move.mk none (some ⟨a, ⟨k, hk⟩⟩) (homNext h a (k + 1)) (some (h [a])[k]) ∈
        (ofHom h).moves := .inr (.inr ⟨a, ⟨k, hk⟩, rfl⟩)
    have hrun := MovesRun.step hstep (ofHom_run_suffix h a (k + 1)) rfl
    rw [List.drop_eq_getElem_cons hk]
    simpa only [Option.toList_none, Option.toList_some, List.nil_append, List.singleton_append]
      using hrun
  · rw [List.drop_of_length_le (Nat.le_of_not_lt hk)]
    exact .refl none
termination_by (h [a]).length - k

private theorem ofHom_run_sound [Finite α] (h : Language.Hom α β) :
    ∀ {s : HomState h} {u : List α} {v : List β},
      (ofHom h).Run s none u v →
        match s with
        | none => v = h u
        | some ⟨a, i⟩ => v = (h [a]).drop i.val ++ h u := by
  have hnext (a : α) (k : ℕ) (u' : List α) (v' : List β) :
      (match homNext h a k with
        | none => v' = h u'
        | some ⟨a, i⟩ => v' = (h [a]).drop i.val ++ h u') →
      v' = (h [a]).drop k ++ h u' := by
    unfold homNext
    split_ifs with hk
    · exact id
    · intro hv
      rw [List.drop_of_length_le (Nat.le_of_not_lt hk), List.nil_append]
      exact hv
  intro s u v hrun
  generalize hs' : (none : HomState h) = s' at hrun
  induction hrun with
  | refl s =>
    subst hs'
    simp
  | @step s₁ s₂ m u' v' hm _ hs ih =>
    subst hs
    have ih' := ih hs'
    rcases hm with ⟨a, ha, rfl⟩ | ⟨a, hpos, rfl⟩ | ⟨a, i, rfl⟩
    · simpa [Language.Hom.map_cons, ha] using ih'
    · have hv := hnext a 1 u' v' ih'
      simp only [Option.toList_some, List.singleton_append]
      conv_rhs =>
        rw [Language.Hom.map_cons, ← List.drop_zero (l := h [a]), List.drop_eq_getElem_cons hpos]
      rw [List.cons_append]
      exact congrArg _ hv
    · have hv := hnext a (i.val + 1) u' v' ih'
      simp only [Option.toList_none, Option.toList_some, List.nil_append, List.singleton_append]
      change (h [a])[i.val] :: v' = (h [a]).drop i.val ++ h u'
      rw [hv, ← List.cons_append, ← List.drop_eq_getElem_cons i.isLt]

theorem translates_ofHom_iff [Finite α] (h : Language.Hom α β) {u : List α} {v : List β} :
    Transducer.Translates (ofHom h) u v ↔ h u = v := by
  simp only [translates_iff]
  change (∃ sf ∈ ({none} : Set (HomState h)), (ofHom h).Run none sf u v) ↔ h u = v
  simp only [Set.mem_singleton_iff, exists_eq_left]
  refine ⟨fun hrun => (ofHom_run_sound h hrun).symm, ?_⟩
  rintro rfl
  induction u with
  | nil =>
    rw [Language.Hom.map_nil]
    exact .refl none
  | cons a u ih =>
    rw [Language.Hom.map_cons]
    by_cases hnil : h [a] = []
    · have hm : Move.mk (some a) (none : HomState h) none none ∈ (ofHom h).moves :=
        .inl ⟨a, hnil, rfl⟩
      simpa [hnil] using MovesRun.step hm ih rfl
    · have hpos : 0 < (h [a]).length := List.length_pos_iff.mpr hnil
      have hm : Move.mk (some a) (none : HomState h) (homNext h a 1) (some (h [a])[0]) ∈
          (ofHom h).moves := .inr (.inl ⟨a, hpos, rfl⟩)
      have h1 : (ofHom h).Run none none [a] (h [a]) := by
        have hrun := MovesRun.step hm (ofHom_run_suffix h a 1) rfl
        simp only [Option.toList_some, List.singleton_append, List.append_nil] at hrun
        rwa [← List.drop_eq_getElem_cons hpos, List.drop_zero] at hrun
      simpa using h1.trans ih

/-- Every morphism over a finite input alphabet is realized by a rational transducer
[MateescuSalomaa1997]. -/
theorem apply_ofHom [Finite α] (h : Language.Hom α β) (L : Language α) :
    (ofHom h).apply L = L.image h := by
  ext v
  simp [mem_apply, translates_ofHom_iff, Language.mem_image]

/-- Rational transducer realizing the inverse morphism `L ↦ L.preimage h` over a finite output
alphabet `α` [MateescuSalomaa1997]. -/
def ofPreimage [Finite α] (h : Language.Hom α β) : RationalTransducer β α :=
  (ofHom h).inv

/-- Every inverse morphism is realized by a rational transducer [MateescuSalomaa1997]. -/
theorem apply_ofPreimage [Finite α] (h : Language.Hom α β) (L : Language β) :
    (ofPreimage h).apply L = L.preimage h := by
  ext v
  simp [ofPreimage, mem_apply, translates_inv_iff, translates_ofHom_iff, Language.mem_preimage]

/-- Rational transducer realizing intersection with the language of a finite DFA `M`. -/
private def ofDFA {Q : Type} [Finite Q] (M : DFA α Q) : RationalTransducer α α where
  State := Q
  finiteState := inferInstance
  start := M.start
  accept := M.accept
  moves := {m | ∃ (q : Q) (a : α), m = ⟨some a, q, M.step q a, some a⟩}

private theorem run_ofDFA_iff {Q : Type} [Finite Q] (M : DFA α Q)
    {q q' : Q} {u v : List α} :
    (ofDFA M).Run q q' u v ↔ u = v ∧ M.evalFrom q u = q' := by
  constructor
  · intro h
    induction h with
    | refl q => exact ⟨rfl, rfl⟩
    | step hm _ hs ih =>
      obtain ⟨q₀, a, rfl⟩ := hm
      subst hs
      obtain ⟨rfl, hev⟩ := ih
      exact ⟨rfl, by simpa [DFA.evalFrom_cons] using hev⟩
  · rintro ⟨rfl, hev⟩
    induction u generalizing q with
    | nil =>
      simp only [DFA.evalFrom_nil] at hev
      subst hev
      exact .refl q
    | cons a u ih =>
      simp only [DFA.evalFrom_cons] at hev
      have hm : Move.mk (some a) q (M.step q a) (some a) ∈ (ofDFA M).moves := ⟨q, a, rfl⟩
      simpa using MovesRun.step hm (ih hev) rfl

/-- Intersection with any regular language is realized by a rational transducer
[MateescuSalomaa1997]. -/
theorem exists_ofInterRegular {R : Language α} (hR : R.IsRegular) :
    ∃ T : RationalTransducer α α, ∀ L : Language α, T.apply L = L ⊓ R := by
  obtain ⟨Q, hQfin, M, rfl⟩ := hR
  let _ : Finite Q := Fintype.finite hQfin
  refine ⟨ofDFA M, fun L => ?_⟩
  ext v
  simp only [mem_apply, translates_iff]
  change (∃ u ∈ L, ∃ sf ∈ M.accept, (ofDFA M).Run M.start sf u v) ↔
    v ∈ L ∧ M.evalFrom M.start v ∈ M.accept
  simp only [run_ofDFA_iff]
  exact ⟨fun ⟨u, hu, sf, hsf, heq, hev⟩ => ⟨heq ▸ hu, heq ▸ hev.symm ▸ hsf⟩,
    fun ⟨hvL, hvM⟩ => ⟨v, hvL, M.evalFrom M.start v, hvM, rfl, rfl⟩⟩

/-- Composition of two rational transducers `T₁ : α → β` followed by `T₂ : β → γ`
[MateescuSalomaa1997]. -/
def comp (T₁ : RationalTransducer α β) (T₂ : RationalTransducer β γ) :
    RationalTransducer α γ where
  State := T₁.State × T₂.State
  finiteState := inferInstance
  start := (T₁.start, T₂.start)
  accept := {p | p.1 ∈ T₁.accept ∧ p.2 ∈ T₂.accept}
  moves :=
    {m | (∃ m₁ ∈ T₁.moves, ∃ m₂ ∈ T₂.moves, m₁.output = m₂.input ∧
        m = ⟨m₁.input, (m₁.src, m₂.src), (m₁.dst, m₂.dst), m₂.output⟩) ∨
      (∃ m₁ ∈ T₁.moves, ∃ q₂ : T₂.State, m₁.output = none ∧
        m = ⟨m₁.input, (m₁.src, q₂), (m₁.dst, q₂), none⟩) ∨
      (∃ q₁ : T₁.State, ∃ m₂ ∈ T₂.moves, m₂.input = none ∧
        m = ⟨none, (q₁, m₂.src), (q₁, m₂.dst), m₂.output⟩)}

private theorem run_comp_iff (T₁ : RationalTransducer α β) (T₂ : RationalTransducer β γ)
    {s₁ s₁' : T₁.State} {s₂ s₂' : T₂.State} {u : List α} {w : List γ} :
    (T₁.comp T₂).Run (s₁, s₂) (s₁', s₂') u w ↔
      ∃ v : List β, T₁.Run s₁ s₁' u v ∧ T₂.Run s₂ s₂' v w := by
  constructor
  · intro h
    generalize hp₁ : (s₁, s₂) = p₁ at h
    generalize hp₂ : (s₁', s₂') = p₂ at h
    induction h generalizing s₁ s₂ s₁' s₂' with
    | refl p =>
      cases hp₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
      exact ⟨[], .refl _, .refl _⟩
    | @step _ _ m u' w' hm _ hs ih =>
      subst hs
      rcases hm with ⟨m₁, hm₁, m₂, hm₂, hmid, rfl⟩ | ⟨m₁, hm₁, q₂, hout, rfl⟩ |
        ⟨q₁, m₂, hm₂, hin, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨v, h1, h2⟩ := ih rfl hp₂
        refine ⟨m₁.output.toList ++ v, MovesRun.step hm₁ h1 rfl, ?_⟩
        rw [hmid]
        exact MovesRun.step hm₂ h2 rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨v, h1, h2⟩ := ih rfl hp₂
        refine ⟨v, ?_, h2⟩
        have hstep := MovesRun.step hm₁ h1 rfl
        simpa [hout] using hstep
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨v, h1, h2⟩ := ih rfl hp₂
        refine ⟨v, h1, ?_⟩
        have hstep := MovesRun.step hm₂ h2 rfl
        simpa [hin] using hstep
  · rintro ⟨v, h1, h2⟩
    induction h1 generalizing s₂ s₂' w with
    | refl s₁ =>
      generalize hv : ([] : List β) = v₀ at h2
      induction h2 with
      | refl s₂ => exact .refl (s₁, s₂)
      | @step _ _ m₂ u₂' _ hm₂ _ hs₂ ih₂ =>
        subst hs₂
        have hin : m₂.input = none := by
          cases h : m₂.input <;> simp [h] at hv
          rfl
        have hv' : ([] : List β) = u₂' := by simpa [hin] using hv
        have hm : Move.mk none (s₁, m₂.src) (s₁, m₂.dst) m₂.output ∈ (T₁.comp T₂).moves :=
          .inr (.inr ⟨s₁, m₂, hm₂, hin, rfl⟩)
        have hrun := MovesRun.step hm (ih₂ hv') rfl
        simp only [Option.toList_none, List.nil_append] at hrun
        exact hrun
    | @step _ _ m₁ u₁ v₁ hm₁ hrest₁ hs₁ ih₁ =>
      subst hs₁
      rcases hout : m₁.output with _ | b
      · simp only [hout, Option.toList_none, List.nil_append] at h2
        have hm : Move.mk m₁.input (m₁.src, s₂) (m₁.dst, s₂) none ∈ (T₁.comp T₂).moves :=
          .inr (.inl ⟨m₁, hm₁, s₂, hout, rfl⟩)
        have hrun := MovesRun.step hm (ih₁ h2) rfl
        simp only [Option.toList_none, List.nil_append] at hrun
        exact hrun
      · simp only [hout, Option.toList_some, List.singleton_append] at h2
        generalize hv : b :: v₁ = v₀ at h2
        induction h2 with
        | refl => cases hv
        | @step _ _ m₂ u₂ w₂ hm₂ hrest₂ hs₂ ih₂ =>
          subst hs₂
          rcases hin : m₂.input with _ | b'
          · simp only [hin, Option.toList_none, List.nil_append] at hv
            have hm : Move.mk none (m₁.src, m₂.src) (m₁.src, m₂.dst) m₂.output ∈
                (T₁.comp T₂).moves := .inr (.inr ⟨m₁.src, m₂, hm₂, hin, rfl⟩)
            have hrun := MovesRun.step hm (ih₂ hv) rfl
            simp only [Option.toList_none, List.nil_append] at hrun
            exact hrun
          · simp only [hin, Option.toList_some, List.singleton_append] at hv
            obtain ⟨rfl, rfl⟩ := List.cons.inj hv
            have hm : Move.mk m₁.input (m₁.src, m₂.src) (m₁.dst, m₂.dst) m₂.output ∈
                (T₁.comp T₂).moves := .inl ⟨m₁, hm₁, m₂, hm₂, hout.trans hin.symm, rfl⟩
            exact MovesRun.step hm (ih₁ hrest₂) rfl

/-- Rational transductions are closed under composition [MateescuSalomaa1997]. -/
theorem apply_comp (T₁ : RationalTransducer α β) (T₂ : RationalTransducer β γ) (L : Language α) :
    (T₁.comp T₂).apply L = T₂.apply (T₁.apply L) := by
  ext w
  simp only [mem_apply, translates_iff]
  change (∃ u ∈ L, ∃ sf : T₁.State × T₂.State, (sf.1 ∈ T₁.accept ∧ sf.2 ∈ T₂.accept) ∧
    (T₁.comp T₂).Run (T₁.start, T₂.start) sf u w) ↔ _
  simp only [Prod.exists, run_comp_iff]
  exact ⟨fun ⟨u, hu, sf₁, sf₂, ⟨hsf₁, hsf₂⟩, v, h1, h2⟩ =>
      ⟨v, ⟨u, hu, sf₁, hsf₁, h1⟩, sf₂, hsf₂, h2⟩,
    fun ⟨v, ⟨u, hu, sf₁, hsf₁, h1⟩, sf₂, hsf₂, h2⟩ =>
      ⟨u, hu, sf₁, sf₂, ⟨hsf₁, hsf₂⟩, v, h1, h2⟩⟩

end Combinators

/-! ### Nivat's theorem -/

section Nivat

variable {α β : Type}

/-- Valid move sequence from state `s` to state `s'`. -/
private inductive ValidChain (T : RationalTransducer α β) :
    T.State → T.State → List {m : Move T.State α β // m ∈ T.moves} → Prop
  | nil (s : T.State) : ValidChain T s s []
  | cons {s s' : T.State} (e : {m : Move T.State α β // m ∈ T.moves})
      (hs : e.val.src = s) {ms : List {m : Move T.State α β // m ∈ T.moves}}
      (h : ValidChain T e.val.dst s' ms) : ValidChain T s s' (e :: ms)

private theorem run_iff_exists_validChain (T : RationalTransducer α β)
    {s s' : T.State} {u : List α} {v : List β} :
    T.Run s s' u v ↔
      ∃ ms : List {m : Move T.State α β // m ∈ T.moves},
        ValidChain T s s' ms ∧
        ms.flatMap (fun e => e.val.input.toList) = u ∧
        ms.flatMap (fun e => e.val.output.toList) = v := by
  constructor
  · intro h
    induction h with
    | refl s => exact ⟨[], .nil s, rfl, rfl⟩
    | step hm _ hs ih =>
      obtain ⟨ms, hch, hu, hv⟩ := ih
      exact ⟨⟨_, hm⟩ :: ms, .cons ⟨_, hm⟩ hs hch, by simp [hu], by simp [hv]⟩
  · rintro ⟨ms, hch, rfl, rfl⟩
    induction hch with
    | nil s => exact .refl s
    | cons e hs _ ih => exact MovesRun.step e.property ih hs

/-- **Nivat's Theorem** ([Nivat1968]; [MateescuSalomaa1997], Vol. 1, Ch. 4, §3.2, Theorem 3.8,
p. 207): for every rational transducer `T` over finite alphabets `α, β`, there exist a finite
alphabet `E`, morphisms `h : E* → α*` and `g : E* → β*`, and a regular language `R ⊆ E*` such
that `T(L) = g(h⁻¹(L) ∩ R)` for every language `L ⊆ α*`. Moreover, if `T` is step-nonerasing
(`T.IsStepNonerasing`), then `g` is `ε`-free (`∀ e, g [e] ≠ []`).

In [MateescuSalomaa1997] (Vol. 1, Ch. 4, §3.2, pp. 205–206), a-transducers are defined using
single-letter-or-`ε` moves, their `λ`-free predicate on p. 206 is exactly `IsStepNonerasing` for
that model, and they distinguish the broader word-move model and explain why normalizing word
moves to single-letter moves can lose `λ`-freeness. Accordingly, the `ε`-free converse does not
hold for `T.IsStepNonerasing` on single-letter `RationalTransducer`s (`T.IsStepNonerasing` forces
`u.length ≤ v.length` by `IsStepNonerasing.length_le`, whereas Nivat maps with `ε`-free `g` can
shorten words such as `a^(2n) ↦ a^n`, realized by a word-move `ε`-free a-transducer). For the
unrestricted iff characterization of rational relations, see `exists_translates_iff_iff`
([Yu1997], Vol. 1, Ch. 2, §2.4, Theorem 2.15, p. 68). -/
theorem exists_nivat_representation [Finite α] [Finite β] (T : RationalTransducer α β) :
    ∃ (E : Type) (_ : Finite E) (h : Language.Hom E α) (g : Language.Hom E β) (R : Language E),
      R.IsRegular ∧
      (T.IsStepNonerasing → ∀ e : E, g [e] ≠ []) ∧
      ∀ L : Language α, T.apply L = (L.preimage h ⊓ R).image g := by
  classical
  let E := {m : Move T.State α β // m ∈ T.moves}
  let h : Language.Hom E α := Language.Hom.lift fun e => e.val.input.toList
  let g : Language.Hom E β := Language.Hom.lift fun e => e.val.output.toList
  let M : DFA E (Option T.State) :=
    { step := fun st e =>
        match st with
        | some q => if e.val.src = q then some e.val.dst else none
        | none => none
      start := some T.start
      accept := {st | ∃ q ∈ T.accept, st = some q} }
  have hdead : ∀ ms : List E, M.evalFrom none ms = none := fun ms => by
    induction ms with
    | nil => rfl
    | cons _ _ ih => exact ih
  have heval_some : ∀ (q : T.State) (ms : List E) (q' : T.State),
      M.evalFrom (some q) ms = some q' ↔ ValidChain T q q' ms := by
    intro q ms
    induction ms generalizing q with
    | nil =>
      intro q'
      simp only [DFA.evalFrom_nil, Option.some.injEq]
      exact ⟨fun h => h ▸ .nil q, fun h => match h with | .nil _ => rfl⟩
    | cons e ms ih =>
      intro q'
      rw [DFA.evalFrom_cons]
      change M.evalFrom (if e.val.src = q then some e.val.dst else none) ms = some q' ↔ _
      by_cases hsrc : e.val.src = q
      · simp only [hsrc, ↓reduceIte, ih]
        exact ⟨fun hch => .cons e hsrc hch, fun hch => by cases hch with | cons _ _ h => exact h⟩
      · simp only [hsrc, ↓reduceIte, hdead, reduceCtorEq, false_iff]
        intro hch
        cases hch with
        | cons _ hs _ => exact hsrc hs
  have hmem_M : ∀ ms : List E,
      ms ∈ M.accepts ↔ ∃ sf ∈ T.accept, ValidChain T T.start sf ms := fun ms => by
    simp only [DFA.mem_accepts, DFA.eval, ← heval_some]
    rfl
  refine ⟨E, inferInstance, h, g, M.accepts, ⟨Option T.State, Fintype.ofFinite _, M, rfl⟩, ?_, ?_⟩
  · intro heps e
    have hsome := heps e.val e.property
    simp only [g, Language.Hom.lift_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    cases ho : e.val.output <;> simp [ho] at hsome ⊢
  · intro L
    ext v
    simp only [mem_apply, translates_iff, run_iff_exists_validChain, Language.mem_image]
    change (∃ u ∈ L, ∃ sf ∈ T.accept, ∃ ms, ValidChain T T.start sf ms ∧
      ms.flatMap (fun e => e.val.input.toList) = u ∧
      ms.flatMap (fun e => e.val.output.toList) = v) ↔
      ∃ ms, (h ms ∈ L ∧ ms ∈ M.accepts) ∧ g ms = v
    simp only [hmem_M]
    exact ⟨fun ⟨_, hu, sf, hsf, ms, hch, hu', hv'⟩ =>
        ⟨ms, ⟨by change ms.flatMap _ ∈ L; rwa [hu'], sf, hsf, hch⟩, hv'⟩,
      fun ⟨ms, ⟨hmsL, sf, hsf, hch⟩, hv'⟩ =>
        ⟨h ms, hmsL, sf, hsf, ms, hch, rfl, hv'⟩⟩

/-- The relation computed by `T` read off from a Nivat representation of its transduction. -/
private theorem translates_iff_of_apply_eq {T : RationalTransducer α β} {E : Type}
    {h : Language.Hom E α} {g : Language.Hom E β} {R : Language E}
    (hT : ∀ L : Language α, T.apply L = (L.preimage h ⊓ R).image g) (u : List α) (v : List β) :
    Transducer.Translates T u v ↔ ∃ w ∈ R, h w = u ∧ g w = v := by
  have hv : v ∈ T.apply {u} ↔ v ∈ (Language.preimage h {u} ⊓ R).image g := by rw [hT]
  simp only [mem_apply, Language.mem_image, Language.mem_inf, Language.mem_preimage] at hv
  constructor
  · intro huv
    obtain ⟨w, ⟨hw, hR⟩, hg⟩ := hv.mp ⟨u, rfl, huv⟩
    exact ⟨w, hR, hw, hg⟩
  · rintro ⟨w, hR, hw, hg⟩
    obtain ⟨u', rfl, huv⟩ := hv.mpr ⟨w, ⟨hw, hR⟩, hg⟩
    exact huv

/-- **Nivat's characterization of rational relations** [Nivat1968; Yu1997, Theorem 2.15]: over
finite alphabets, a relation `ρ ⊆ α* × β*` is computed by a rational transducer if and only if
there are a finite alphabet `E`, a regular language `R ⊆ E*` and morphisms `h : E* → α*` and
`g : E* → β*` with `ρ = {(h w, g w) | w ∈ R}`. -/
theorem exists_translates_iff_iff [Finite α] [Finite β] (ρ : List α → List β → Prop) :
    (∃ T : RationalTransducer α β, ∀ u v, Transducer.Translates T u v ↔ ρ u v) ↔
      ∃ (E : Type) (_ : Finite E) (h : Language.Hom E α) (g : Language.Hom E β)
        (R : Language E), R.IsRegular ∧ ∀ u v, ρ u v ↔ ∃ w ∈ R, h w = u ∧ g w = v := by
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨E, hE, h, g, R, hR, -, hrep⟩ := T.exists_nivat_representation
    exact ⟨E, hE, h, g, R, hR, fun u v => (hT u v).symm.trans
      (translates_iff_of_apply_eq hrep u v)⟩
  · rintro ⟨E, hE, h, g, R, hR, hρ⟩
    obtain ⟨TR, hTR⟩ := exists_ofInterRegular hR
    refine ⟨(ofPreimage h).comp (TR.comp (ofHom g)), fun u v => ?_⟩
    rw [hρ]
    refine translates_iff_of_apply_eq (fun L => ?_) u v
    rw [apply_comp, apply_comp, apply_ofPreimage, hTR, apply_ofHom]

end Nivat

/-! ### Boundary witnesses -/

section Witnesses

/-- Positive witness: `ofHom` of the identity morphism is step-nonerasing. -/
private example : (ofHom (Language.Hom.lift fun a : Bool => [a])).IsStepNonerasing :=
  (isStepNonerasing_ofHom_iff _).mpr fun _ => List.cons_ne_nil _ _

/-- Positive witness: `ofHom` of a multi-letter non-erasing morphism is step-nonerasing and
translates `[true]` to `[true, true]`. -/
private example :
    let h : Language.Hom Bool Bool := Language.Hom.lift fun a => [a, a]
    (ofHom h).IsStepNonerasing ∧ Transducer.Translates (ofHom h) [true] [true, true] :=
  ⟨(isStepNonerasing_ofHom_iff _).mpr fun _ => List.cons_ne_nil _ _,
   (translates_ofHom_iff _).mpr rfl⟩

/-- Positive witness: every DFA-intersection transducer `ofDFA M` is step-nonerasing. -/
private example (M : DFA Bool Unit) : (ofDFA M).IsStepNonerasing := by
  rintro m ⟨_, _, rfl⟩
  rfl

/-- Negative witness: `ofHom` of an erasing morphism fails `IsStepNonerasing`. -/
private example : ¬(ofHom (Language.Hom.lift fun _ : Bool => ([] : List Bool))).IsStepNonerasing :=
  fun h => (isStepNonerasing_ofHom_iff _).mp h true rfl

/-- Boundary witness: the Nivat map `a^(2n) ↦ a^n` has an `ε`-free output morphism `g` (mapping
`[(), ()]` to `[()]`), yet no step-nonerasing single-letter `RationalTransducer` can translate
`[(), ()]` to `[()]`. -/
private example :
    (∃ (h g : Language.Hom Unit Unit), (∀ e, g [e] ≠ []) ∧
      ∃ w, h w = [(), ()] ∧ g w = [()]) ∧
    ∀ (T : RationalTransducer Unit Unit),
      T.IsStepNonerasing → ¬Transducer.Translates T [(), ()] [()] := by
  refine ⟨⟨Language.Hom.lift fun _ => [(), ()], Language.Hom.lift fun _ => [()],
    fun _ => List.cons_ne_nil _ _, [()], rfl, rfl⟩, fun T hT ht => ?_⟩
  have hle := hT.length_le ht
  simp at hle

end Witnesses

end RationalTransducer

end Cslib.Automata
