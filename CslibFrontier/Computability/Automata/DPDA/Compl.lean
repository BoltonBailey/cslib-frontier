/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.DPDA.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum

/-!
# Complementation of deterministic pushdown automata

Given a deterministic pushdown automaton `M : DPDA State Symbol Γ`, this module constructs a
complemented deterministic pushdown automaton `M.compl : DPDA (DPDA.ComplState State) Symbol
(Option Γ)` accepting the exact complement of `Acceptor.language M` (`DPDA.language_compl`).

Directly complementing `M.accept` fails for three reasons:
1. `M` can get stuck mid-word (empty stack or missing input transition), rejecting without
   exhausting the input.
2. After exhausting the input (or between input symbols), `M` can execute a burst of ε-moves
   that visits both accepting and non-accepting states; acceptance holds as soon as *any*
   configuration with empty remaining input is accepting.
3. `M` can enter an infinite ε-computation (either a finite-stack ε-cycle or an unbounded-stack
   ε-loop), which never reads further input symbols and accepts an empty remaining input iff
   some step along the infinite ε-run visits `M.accept`.

## Construction

The complemented automaton `M.compl` adds a permanent bottom-of-stack sentinel `none : Option Γ`
below `M`'s stack symbols `some γ`, so its stack never empties. Its control states track the
phase of each ε-burst:

* `ComplState.init` pushes `some M.bottom` above `none` and enters simulation of `M.start`.
* `ComplState.sim q seenAcc` simulates `M`'s ε-moves from `q` while tracking in `seenAcc`
  whether an accepting state of `M` has been visited in the current ε-burst (including `q`).
  Whenever the top symbol `γ` of `M`'s stack starts an infinite ε-computation from `(q, [γ])`,
  `M.compl` exits the ε-burst immediately: to `ComplState.endRej` if `seenAcc` holds or the
  infinite ε-run visits `M.accept`, and to `ComplState.deadAcc` otherwise. Because any infinite
  ε-run attains a minimum stack height and never drops below that height afterward, every
  infinite ε-run reaches such a pair `(q, γ)` in finitely many steps, guaranteeing that every
  ε-burst of `M.compl` terminates.
* `ComplState.read q acc` is entered once a terminating ε-burst finishes with no further
  ε-move at `(q, γ)`; it accepts on empty remaining input iff `acc = true` (i.e. `!seenAcc`),
  and on any input symbol `a` either follows `M.transition q γ (some a)` (resetting `seenAcc`)
  or moves to `ComplState.deadAcc` if `M` is blocked.
* `ComplState.endRej` rejects on empty remaining input and moves to `ComplState.deadAcc` on any
  further input symbol.
* `ComplState.deadAcc` consumes all remaining input symbols and accepts.

`DPDA.compl` is `noncomputable` because its transitions branch classically on membership in
`M.accept : Set State` and on whether `(q, [γ])` initiates an infinite (or accepting infinite)
ε-computation; it establishes language closure without asserting a decision procedure or runtime
bound.

## Main definitions

* `Cslib.Automata.DPDA.ComplState`: control states of the complemented DPDA.
* `Cslib.Automata.DPDA.compl`: the complemented DPDA recognizing `(Acceptor.language M)ᶜ`.

## Main results

* `Cslib.Automata.DPDA.accepts_compl_iff`: `M.compl` accepts a word iff `M` does not.
* `Cslib.Automata.DPDA.language_compl`: `Acceptor.language M.compl = (Acceptor.language M)ᶜ`.

## References

* [J.-M. Autebert, J. Berstel, and L. Boasson, *Context-Free Languages and Pushdown Automata*,
  §5.2, Theorem 5.2][AutebertBerstelBoasson1997]
* [S. Ginsburg and S. A. Greibach,
  *Deterministic Context Free Languages*][GinsburgGreibach1966]
* [J. E. Hopcroft, R. Motwani, and J. D. Ullman, *Introduction to Automata Theory, Languages,
  and Computation*, §6.4][Hopcroft2006]
-/

public section

namespace Cslib.Automata.DPDA

variable {State Symbol Γ : Type*}

/-! ### Pure ε-computations and infinite ε-runs -/

/-- A control state and stack snapshot used to analyze ε-computations independently of input. -/
private structure EpsCfg (State Γ : Type*) where
  state : State
  stack : List Γ

/-- One ε-transition step of `M` on an ε-configuration. -/
private def epsStep? (M : DPDA State Symbol Γ) (c : EpsCfg State Γ) :
    Option (EpsCfg State Γ) :=
  match c.stack with
  | [] => none
  | γ :: tail =>
      (M.transition c.state γ none).map fun move => ⟨move.state, move.replacement ++ tail⟩

/-- Result of iterating `epsStep?` for `n` steps from `c`. -/
private def epsIter (M : DPDA State Symbol Γ) (c : EpsCfg State Γ) :
    ℕ → Option (EpsCfg State Γ)
  | 0 => some c
  | n + 1 => (M.epsIter c n).bind M.epsStep?

/-- Starting from control state `q` and singleton stack `[γ]`, `M` performs infinitely many
consecutive ε-transitions (never emptying `[γ]` and never reaching a non-ε configuration). -/
private def EpsLoops (M : DPDA State Symbol Γ) (q : State) (γ : Γ) : Prop :=
  ∀ n : ℕ, (M.epsIter ⟨q, [γ]⟩ n).isSome

/-- `(q, [γ])` initiates an infinite ε-computation that visits at least one accepting state. -/
private def EpsLoopsAccepts (M : DPDA State Symbol Γ) (q : State) (γ : Γ) : Prop :=
  M.EpsLoops q γ ∧ ∃ n d, M.epsIter ⟨q, [γ]⟩ n = some d ∧ d.state ∈ M.accept

private theorem epsIter_add (M : DPDA State Symbol Γ) (c : EpsCfg State Γ) (m n : ℕ) :
    M.epsIter c (m + n) = (M.epsIter c m).bind (fun d => M.epsIter d n) := by
  induction n with
  | zero => simp [epsIter]
  | succ n ih => simp [epsIter, ih, Option.bind_assoc]

private theorem epsStep?_append (M : DPDA State Symbol Γ) {q : State} {s tail : List Γ}
    (hs : s ≠ []) :
    M.epsStep? ⟨q, s ++ tail⟩ =
      (M.epsStep? ⟨q, s⟩).map fun d => ⟨d.state, d.stack ++ tail⟩ := by
  cases s with
  | nil => exact absurd rfl hs
  | cons γ rest => simp [epsStep?, Option.map_map, Function.comp_def, List.append_assoc]

private theorem epsIter_strip_tail (M : DPDA State Symbol Γ) {q : State} {s tail : List Γ} :
    ∀ {n : ℕ} {d : EpsCfg State Γ},
      (∀ j < n, ∃ e, M.epsIter ⟨q, s ++ tail⟩ j = some e ∧ tail.length < e.stack.length) →
      M.epsIter ⟨q, s ++ tail⟩ n = some d →
      ∃ u : List Γ, d.stack = u ++ tail ∧ M.epsIter ⟨q, s⟩ n = some ⟨d.state, u⟩
  | 0, _, _, hd => Option.some.inj hd ▸ ⟨s, rfl, rfl⟩
  | n + 1, _, hgt, hd => by
    obtain ⟨⟨eq, es⟩, he, hstep⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨u, rfl, he'⟩ := epsIter_strip_tail M (fun j hj => hgt j (Nat.lt_succ_of_lt hj)) he
    obtain ⟨_, he'', hlen⟩ := hgt n (Nat.lt_succ_self n)
    have hu : u ≠ [] := fun h => by simp [Option.some.inj (he''.symm.trans he), h] at hlen
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp (epsStep?_append M hu ▸ hstep)
    exact ⟨x.stack, rfl, by simp [epsIter, he', hx]⟩

/-- Every infinite ε-run reaches a configuration whose stack top itself initiates an infinite
ε-run (at a step attaining the global minimum stack height). -/
private theorem exists_epsLoops_of_infinite (M : DPDA State Symbol Γ) {c : EpsCfg State Γ}
    (hinf : ∀ n, (M.epsIter c n).isSome) :
    ∃ n₀ q γ tail, M.epsIter c n₀ = some ⟨q, γ :: tail⟩ ∧ M.EpsLoops q γ := by
  classical
  let cfg n := (M.epsIter c n).get (hinf n)
  let P m := ∃ n, (cfg n).stack.length = m
  obtain ⟨n₀, hn₀⟩ := Nat.find_spec (p := P) ⟨_, 0, rfl⟩
  have hcfg n : M.epsIter c n = some (cfg n) := (Option.some_get (hinf n)).symm
  rcases hst : (cfg n₀).stack with _ | ⟨γ, tail⟩
  · exact absurd (by simpa [epsIter, hcfg n₀, epsStep?, hst] using hinf (n₀ + 1)) Bool.false_ne_true
  · refine ⟨n₀, (cfg n₀).state, γ, tail, hst ▸ hcfg n₀, fun k => ?_⟩
    have hshift j : M.epsIter ⟨(cfg n₀).state, [γ] ++ tail⟩ j = M.epsIter c (n₀ + j) := by
      rw [epsIter_add, hcfg n₀, Option.bind_some, List.singleton_append, ← hst]
    exact (epsIter_strip_tail M (fun j _ => ⟨cfg (n₀ + j), (hshift j).trans (hcfg _),
      Nat.lt_of_succ_le (by simpa [hst] using (hn₀.symm ▸ Nat.find_min' (p := P) ⟨_, 0, rfl⟩
        ⟨n₀ + j, rfl⟩ : (cfg n₀).stack.length ≤ (cfg (n₀ + j)).stack.length))⟩)
      ((hshift k).trans (hcfg _))).elim fun _ h => by simp [h.2]

/-! ### Configuration runs and acceptance from a configuration -/

/-- `M` accepts starting from configuration `c` if some finite run from `c` consumes all
remaining input and reaches an accepting state. -/
private def AcceptsFrom (M : DPDA State Symbol Γ) (c : Config State Symbol Γ) : Prop :=
  ∃ q ∈ M.accept, ∃ stack, Relation.ReflTransGen M.Step c ⟨q, [], stack⟩

private theorem acceptsFrom_iff_step (M : DPDA State Symbol Γ) (c : Config State Symbol Γ) :
    M.AcceptsFrom c ↔
      (c.input = [] ∧ c.state ∈ M.accept) ∨ ∃ d, M.step? c = some d ∧ M.AcceptsFrom d := by
  rcases c with ⟨q, inp, st⟩
  exact ⟨fun ⟨q', hq', s', hr⟩ => hr.cases_head.elim
      (fun h => Or.inl ⟨(Config.mk.inj h).2.1, (Config.mk.inj h).1 ▸ hq'⟩)
      (fun ⟨d, hd, hrest⟩ => Or.inr ⟨d, hd, q', hq', s', hrest⟩),
    fun | Or.inl ⟨hin, hacc⟩ => ⟨q, hacc, st, hin ▸ .refl⟩
        | Or.inr ⟨d, hd, q', hq', s', hrest⟩ => ⟨q', hq', s', .head hd hrest⟩⟩

private theorem acceptsFrom_of_step {M : DPDA State Symbol Γ} {c d : Config State Symbol Γ}
    (h : M.step? c = some d) :
    M.AcceptsFrom c ↔ (c.input = [] ∧ c.state ∈ M.accept) ∨ M.AcceptsFrom d := by
  rw [acceptsFrom_iff_step, h]
  simp

private theorem acceptsFrom_of_step_none {M : DPDA State Symbol Γ} {c : Config State Symbol Γ}
    (h : M.step? c = none) :
    M.AcceptsFrom c ↔ c.input = [] ∧ c.state ∈ M.accept := by
  rw [acceptsFrom_iff_step, h]
  simp

private theorem acceptsFrom_of_eps_notMem {M : DPDA State Symbol Γ} {q q' : State} {γ : Γ}
    {w : List Symbol} {rep tail : List Γ}
    (h : M.transition q γ none = some ⟨q', rep⟩) (hnot : q ∉ M.accept) :
    M.AcceptsFrom ⟨q, w, γ :: tail⟩ ↔ M.AcceptsFrom ⟨q', w, rep ++ tail⟩ := by
  simpa [hnot] using acceptsFrom_of_step (step_of_epsilon h)

private theorem acceptsFrom_of_sym {M : DPDA State Symbol Γ} {q q' : State} {γ : Γ} {a : Symbol}
    {w : List Symbol} {rep tail : List Γ} (h : M.transition q γ (some a) = some ⟨q', rep⟩) :
    M.AcceptsFrom ⟨q, a :: w, γ :: tail⟩ ↔ M.AcceptsFrom ⟨q', w, rep ++ tail⟩ := by
  simpa using acceptsFrom_of_step (step_of_symbol h)

private theorem acceptsFrom_of_empty_mem {M : DPDA State Symbol Γ} {q : State} {w : List Symbol}
    {s : List Γ} (hw : w = []) (hq : q ∈ M.accept) : M.AcceptsFrom ⟨q, w, s⟩ :=
  ⟨q, hq, s, hw ▸ .refl⟩

private theorem acceptsFrom_of_epsLoops (M : DPDA State Symbol Γ) {q : State} {γ : Γ}
    {w : List Symbol} {tail : List Γ} (hloop : M.EpsLoops q γ) :
    M.AcceptsFrom ⟨q, w, γ :: tail⟩ ↔ w = [] ∧ M.EpsLoopsAccepts q γ := by
  let d n := (M.epsIter ⟨q, [γ]⟩ n).get (hloop n)
  let f n : Config State Symbol Γ := ⟨(d n).state, w, (d n).stack ++ tail⟩
  have h n : M.Step (f n) (f (n + 1)) := by
    have hs : M.epsStep? (d n) = some (d (n + 1)) :=
      (congrArg (·.bind M.epsStep?) (Option.some_get _)).trans (Option.some_get _).symm
    obtain ⟨_, _, hst⟩ :=
      List.exists_cons_of_ne_nil (l := (d n).stack) fun h => by simp [epsStep?, h] at hs
    obtain ⟨_, hm, heq⟩ := Option.map_eq_some_iff.mp (by simpa [epsStep?, hst] using hs)
    simpa [f, hst, ← heq, List.append_assoc] using step_of_epsilon hm
  refine ⟨fun ⟨_, hqf, _, hr⟩ => (hr.rec (motive := fun c' _ => ∃ n, c' = f n) ⟨0, rfl⟩
    fun _ hs ⟨n, hn⟩ => ⟨n + 1, step_deterministic (hn ▸ hs) (h n)⟩).elim fun n hn =>
      ⟨by grind, hloop, n, d n, (Option.some_get _).symm, by grind⟩, ?_⟩
  rintro ⟨rfl, _, n, _, hd', hacc⟩
  exact ⟨(f n).state, by grind [Option.some_get], (f n).stack, n.rec .refl fun k => (·.tail (h k))⟩

/-! ### The complemented DPDA -/

/-- Control states of the complemented deterministic pushdown automaton `DPDA.compl`. -/
inductive ComplState (State : Type*) where
  /-- Initial state that pushes `M.bottom` above the bottom-of-stack sentinel `none`. -/
  | init
  /-- Simulating `M` in control state `q` during an ε-burst; `seenAcc` records whether `M` has
  visited an accepting state in the current ε-burst (including `q`). -/
  | sim (q : State) (seenAcc : Bool)
  /-- Reading state entered once a terminating ε-burst reaches `(q, γ)` with no ε-move; accepts
  on empty remaining input iff `acc = true`, and otherwise reads the next symbol like `M`. -/
  | read (q : State) (acc : Bool)
  /-- Non-accepting boundary state reached after an accepting ε-burst that empties `M`'s stack
  or enters an infinite ε-computation: rejects on empty input and enters `deadAcc` on any
  further input symbol. -/
  | endRej
  /-- Accepting sink state that consumes all remaining input symbols and accepts. -/
  | deadAcc

instance [Finite State] : Finite (ComplState State) := by
  let enc : ComplState State → (State × Bool ⊕ State × Bool) ⊕ (Unit ⊕ Unit ⊕ Unit)
    | .init => .inr (.inl ())
    | .endRej => .inr (.inr (.inl ()))
    | .deadAcc => .inr (.inr (.inr ()))
    | .sim q b => .inl (.inl (q, b))
    | .read q b => .inl (.inr (q, b))
  refine Finite.of_injective enc ?_
  intro x y h
  cases x <;> cases y <;> simp [enc] at h <;> simp [h]

open Classical in
/-- The complemented deterministic pushdown automaton of `M`, recognizing `(Acceptor.language M)ᶜ`.

This definition is `noncomputable` because its transition table branches classically on membership
in `M.accept : Set State` and on whether a state-symbol pair `(q, γ)` initiates an infinite (or
accepting infinite) ε-computation. -/
noncomputable def compl (M : DPDA State Symbol Γ) :
    DPDA (ComplState State) Symbol (Option Γ) where
  start := .init
  bottom := none
  accept := { s | s = .deadAcc ∨ ∃ q, s = .read q true }
  transition := fun s top inp =>
    match s, top, inp with
    | .init, none, none =>
        some ⟨.sim M.start (decide (M.start ∈ M.accept)), [some M.bottom, none]⟩
    | .init, some _, none => none
    | .init, _, some _ => none
    | .sim _ seen, none, none =>
        some ⟨if seen then .endRej else .deadAcc, [none]⟩
    | .sim q seen, some γ, none =>
        if M.EpsLoops q γ then
          some ⟨if seen = true ∨ M.EpsLoopsAccepts q γ then .endRej else .deadAcc,
            [some γ]⟩
        else
          match M.transition q γ none with
          | some move =>
              some ⟨.sim move.state (seen || decide (move.state ∈ M.accept)),
                move.replacement.map some⟩
          | none =>
              some ⟨.read q (!seen), [some γ]⟩
    | .sim _ _, _, some _ => none
    | .read _ _, _, none => none
    | .read q _, some γ, some a =>
        match M.transition q γ (some a) with
        | some move =>
            some ⟨.sim move.state (decide (move.state ∈ M.accept)),
              move.replacement.map some⟩
        | none =>
            some ⟨.deadAcc, [some γ]⟩
    | .read _ _, none, some _ =>
        some ⟨.deadAcc, [none]⟩
    | .endRej, _, none => none
    | .endRej, x, some _ => some ⟨.deadAcc, [x]⟩
    | .deadAcc, _, none => none
    | .deadAcc, x, some _ => some ⟨.deadAcc, [x]⟩
  epsilon_exclusive := by
    intro q γ a h
    cases q <;> cases γ <;> simp at h ⊢

/-! ### Correctness of `DPDA.compl` -/

private theorem acceptsFrom_deadAcc (M : DPDA State Symbol Γ) (w : List Symbol)
    (x : Option Γ) (rest : List (Option Γ)) :
    M.compl.AcceptsFrom ⟨.deadAcc, w, x :: rest⟩ := by
  induction w with
  | nil => exact ⟨.deadAcc, Or.inl rfl, x :: rest, .refl⟩
  | cons a w ih => exact (acceptsFrom_of_sym (M := M.compl) rfl).mpr ih

private theorem acceptsFrom_ite_endRej_deadAcc_iff (M : DPDA State Symbol Γ) (P : Prop)
    [Decidable P] (w : List Symbol) (x : Option Γ) (rest : List (Option Γ)) :
    M.compl.AcceptsFrom ⟨if P then .endRej else .deadAcc, w, x :: rest⟩ ↔ ¬ (w = [] ∧ P) := by
  split_ifs with hP
  · cases w with
    | nil =>
      rw [acceptsFrom_of_step_none (by simp [compl, step?, enabledMove?])]
      simp [compl, hP]
    | cons a w =>
      rw [acceptsFrom_of_sym (M := M.compl) rfl]
      simp [acceptsFrom_deadAcc]
  · simp [acceptsFrom_deadAcc, hP]

private theorem acceptsFrom_read_iff (M : DPDA State Symbol Γ) (w : List Symbol)
    (ihw : ∀ a rest, w = a :: rest → ∀ q seen s, (q ∈ M.accept → seen = true) →
      (M.compl.AcceptsFrom ⟨.sim q seen, rest, s.map some ++ [none]⟩ ↔
        ¬ ((rest = [] ∧ seen = true) ∨ M.AcceptsFrom ⟨q, rest, s⟩)))
    {q : State} {γ : Γ} {tail : List Γ} {seen : Bool}
    (hnoeps : M.transition q γ none = none) (hseen : q ∈ M.accept → seen = true) :
    M.compl.AcceptsFrom ⟨.read q (!seen), w, some γ :: (tail.map some ++ [none])⟩ ↔
      ¬ ((w = [] ∧ seen = true) ∨ M.AcceptsFrom ⟨q, w, γ :: tail⟩) := by
  classical
  rcases w with _ | ⟨a, rest⟩
  · rw [acceptsFrom_of_step_none (by simp [compl, step?, enabledMove?]),
      acceptsFrom_of_step_none (by simp [step?, enabledMove?, hnoeps])]
    grind [compl]
  · rcases htr : M.transition q γ (some a) with _ | ⟨q', rep⟩
    · rw [acceptsFrom_of_sym (q' := .deadAcc) (rep := [some γ]) (by simp [compl, htr]),
        acceptsFrom_of_step_none (M := M) (by simp [step?, enabledMove?, hnoeps, htr])]
      simp [acceptsFrom_deadAcc]
    · rw [acceptsFrom_of_sym (q' := .sim q' (decide (q' ∈ M.accept))) (rep := rep.map some)
          (by simp [compl, htr]),
        acceptsFrom_of_sym htr, ← List.append_assoc, ← List.map_append,
        ihw a rest rfl q' _ _ decide_eq_true]
      grind [acceptsFrom_of_empty_mem]

private theorem acceptsFrom_sim_iff (M : DPDA State Symbol Γ) (w : List Symbol) :
    ∀ q seen s, (q ∈ M.accept → seen = true) →
      (M.compl.AcceptsFrom ⟨.sim q seen, w, s.map some ++ [none]⟩ ↔
        ¬ ((w = [] ∧ seen = true) ∨ M.AcceptsFrom ⟨q, w, s⟩)) := by
  induction hw : w.length using Nat.strongRecOn generalizing w with
  | ind k ihw =>
    intro q seen s hseen
    obtain ⟨n, hev⟩ : ∃ n, M.epsIter ⟨q, s⟩ n = none ∨
        ∃ q' γ' t', M.epsIter ⟨q, s⟩ n = some ⟨q', γ' :: t'⟩ ∧ M.EpsLoops q' γ' :=
      (em (∀ n, (M.epsIter ⟨q, s⟩ n).isSome)).elim
        (fun h => let ⟨n₀, q', γ', t', hr, hl⟩ := exists_epsLoops_of_infinite M h
          ⟨n₀, Or.inr ⟨q', γ', t', hr, hl⟩⟩)
        (fun h => let ⟨n, hn⟩ := Classical.not_forall.mp h
          ⟨n, Or.inl (Option.not_isSome_iff_eq_none.mp hn)⟩)
    induction n using Nat.strongRecOn generalizing q seen s with
    | ind n ihn =>
      classical
      rcases s with _ | ⟨γ, tail⟩
      · rw [List.map_nil, List.nil_append,
          acceptsFrom_of_eps_notMem (M := M.compl) rfl (by simp [compl]), List.append_nil,
          acceptsFrom_ite_endRej_deadAcc_iff,
          acceptsFrom_of_step_none (by simp [step?, enabledMove?])]
        grind
      · by_cases hloop : M.EpsLoops q γ
        · rw [List.map_cons, List.cons_append,
            acceptsFrom_of_eps_notMem
              (q' := if seen = true ∨ M.EpsLoopsAccepts q γ then .endRej else .deadAcc)
              (rep := [some γ]) (by simp [compl, hloop]) (by simp [compl]),
            List.singleton_append, acceptsFrom_ite_endRej_deadAcc_iff,
            acceptsFrom_of_epsLoops M hloop]
          grind
        · rcases htr : M.transition q γ none with _ | ⟨q', rep⟩
          · rw [List.map_cons, List.cons_append,
              acceptsFrom_of_eps_notMem (q' := .read q (!seen)) (rep := [some γ])
                (by simp [compl, hloop, htr]) (by simp [compl]), List.singleton_append]
            exact acceptsFrom_read_iff M w
              (fun a rest h => ihw rest.length (by simp [← hw, h]) rest rfl) htr hseen
          · rcases n with _ | m
            · simp [epsIter, hloop] at hev
            · have hshift : M.epsIter ⟨q, γ :: tail⟩ (m + 1) = M.epsIter ⟨q', rep ++ tail⟩ m := by
                simpa [epsIter, epsStep?, htr, Nat.add_comm] using epsIter_add M ⟨q, γ :: tail⟩ 1 m
              let seen' : Bool := seen || decide (q' ∈ M.accept)
              rw [List.map_cons, List.cons_append,
                acceptsFrom_of_eps_notMem (q' := .sim q' seen') (rep := rep.map some)
                  (by simp [compl, hloop, htr, seen']) (by simp [compl]),
                acceptsFrom_of_step (step_of_epsilon htr), ← List.append_assoc, ← List.map_append]
              refine (ihn m (Nat.lt_succ_self m) q' seen' (rep ++ tail)
                (fun h => by simp [seen', h]) (hshift ▸ hev)).trans (not_congr ?_)
              grind [acceptsFrom_of_empty_mem]

/-- `M.compl` accepts a word if and only if `M` does not accept it. -/
theorem accepts_compl_iff (M : DPDA State Symbol Γ) (word : List Symbol) :
    Acceptor.Accepts M.compl word ↔ ¬ Acceptor.Accepts M word := by
  classical
  change M.compl.AcceptsFrom ⟨.init, word, [none]⟩ ↔ ¬ M.AcceptsFrom (M.initial word)
  rw [acceptsFrom_of_eps_notMem (M := M.compl) rfl (by simp [compl]),
    show [some M.bottom, none] ++ [] = [M.bottom].map some ++ [none] from rfl,
    acceptsFrom_sim_iff M word M.start _ [M.bottom] decide_eq_true]
  grind [acceptsFrom_of_empty_mem, initial]

/-- The language of `M.compl` is the complement of the language of `M`. -/
theorem language_compl (M : DPDA State Symbol Γ) :
    Acceptor.language M.compl = (Acceptor.language M)ᶜ :=
  Set.ext (accepts_compl_iff M)

end Cslib.Automata.DPDA
