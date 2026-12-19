/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.NotCost
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Foundations.Data.BitString

/-!
# Consistent `t`-NOT polarity-swap Karchmer–Wigderson DAG protocols

This module formalizes the **paired-polarity extension** of the Karchmer–Wigderson and dag-like
communication protocol framework (background: [KarchmerWigderson1988], §2 on formula depth vs. tree
communication; [Krajicek1997], author preprint §2 on dag-like protocols; [Pudlak2010], §3 on
restricted PLS protocols; [Sokolov2017ECCC], §3 on fixed-graph dag-like protocols). Those
background sources use different protocol models and resource conventions; here we define
consistent `t`-portal polarity-swap Karchmer–Wigderson (KW) DAG protocols over an underlying
unpolarized topological DAG `UnpolDAG`, backed directly by a canonical De Morgan straight-line
program `Cslib.Circuits.Program Boolean.signature n g` and an injective portal map from positions
in its `Program.notGate` enumeration into `Fin t`. Every wire `w : Wire n g` is paired into dual
positive/negative copies `(w, pos)` and `(w, neg)` with binary dual splits (`or`, `and`),
compatible both-polarity constant rules, and polarity-swap portals (`not`) enforcing equality on
each rectangle side. No `CslibFrontierResults/` inventory claim is asserted here.

## Main definitions

* `Cslib.Circuits.Boolean.KtTournament.Polarity`: protocol polarity (`pos` or `neg`) with
  `Polarity.flip`.
* `Cslib.Circuits.Boolean.KtTournament.UnpolDAG`: underlying unpolarized canonical De Morgan
  program with a designated root wire and an injective portal embedding from its `Program.notGate`
  enumeration into `Fin t`.
* `Cslib.Circuits.Boolean.KtTournament.ConsistentKwProtocol`: consistent `t`-portal polarity-swap
  KW DAG protocol with dual Alice/Bob splits, compatible both-polarity constant rules, and
  polarity-swap negation portals.
* `Cslib.Circuits.Boolean.KtTournament.circuitToKw`: forward compiler from a canonical De Morgan
  `Program Boolean.signature n g` and a selected wire `out : Wire n g` computing `f` to
  `ConsistentKwProtocol`.
* `Cslib.Circuits.Boolean.KtTournament.kwToCircuit`: converse unpolarized-DAG synthesizer from
  `ConsistentKwProtocol` to canonical `Circuit Boolean.signature n 1`.

## Main results

* `Cslib.Circuits.Boolean.KtTournament.kwToCircuit_evalWire_sound`: simultaneous both-polarity
  soundness invariant of `kwToCircuit`.
* `Cslib.Circuits.Boolean.KtTournament.kwToCircuit_computes`: synthesized circuit computes `f`
  identically.
* `Cslib.Circuits.Boolean.KtTournament.kwToCircuit_notCount_le`: synthesized circuit uses at most
  `t` negation gates.
* `Cslib.Circuits.Boolean.KtTournament.ConsistentKwProtocol.disjoint_A`,
  `Cslib.Circuits.Boolean.KtTournament.ConsistentKwProtocol.disjoint_B`: pairwise disjointness of
  opposite-polarity Alice and Bob rectangles, derived from synthesis soundness.

## Interface lemmas

* `Cslib.Circuits.Boolean.KtTournament.circuitToKw_root`,
  `Cslib.Circuits.Boolean.KtTournament.circuitToKw_portalOf_val`,
  `Cslib.Circuits.Boolean.KtTournament.circuitToKw_rectA_iff`,
  `Cslib.Circuits.Boolean.KtTournament.circuitToKw_rectB_iff`,
  `Cslib.Circuits.Boolean.KtTournament.kwToCircuit_circuitToKw_program`: specification equations
  for the forward compiler `circuitToKw`, identifying its designated root, canonical identity
  portal assignment, rectangle predicates, and one-way program round-trip (not a bijection on
  `ConsistentKwProtocol`, since `circuitToKw (kwToCircuit P).program ...` need not preserve `P`'s
  rectangles).

## References

* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth* (STOC 1988)][KarchmerWigderson1988]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic* (author preprint §2)][Krajicek1997]
* [P. Pudlák, *On extracting computations from propositional proofs (a survey)* (FSTTCS
  2010)][Pudlak2010]
* [D. Sokolov, *Dag-like communication and its applications* (ECCC TR16-202 rev. 1, May
  2017)][Sokolov2017ECCC]
-/

public section

namespace Cslib.Circuits.Boolean.KtTournament

/-! ### Polarities and underlying unpolarized DAGs -/

/-- Polarity of a node copy `(w, σ)` in a polarity-swap KW DAG protocol. -/
inductive Polarity where
  /-- Positive polarity (`+`): separates `w(x) = true` from `w(y) = false`. -/
  | pos
  /-- Negative polarity (`-`): separates `w(x) = false` from `w(y) = true`. -/
  | neg
  deriving DecidableEq

/-- Invert polarity. -/
@[expose] def Polarity.flip : Polarity → Polarity
  | .pos => .neg
  | .neg => .pos

/-- Flipping a polarity twice returns the original polarity. -/
@[simp, scoped grind =]
theorem Polarity.flip_flip (σ : Polarity) : σ.flip.flip = σ := by
  cases σ <;> rfl

/-- Underlying finite rooted unpolarized topological DAG backed by a canonical De Morgan
`Program Boolean.signature n g`, together with a designated root wire and an injective portal
assignment from positions in `program.notGate` into `Fin t`. -/
structure UnpolDAG (n t g : ℕ) where
  /-- Underlying canonical De Morgan straight-line program. -/
  program : Program Boolean.signature n g
  /-- Designated root wire of `U` (need not be a sink; may have parents in `program`). -/
  root : Wire n g
  /-- Injective portal assignment taking positions `i : Fin program.notCount` in the topological
  `Program.notGate` enumeration of negation gates to portal labels in `Fin t`. -/
  portalOf : Fin program.notCount ↪ Fin t

/-- Underlying single-output canonical De Morgan circuit carried by an `UnpolDAG`. -/
@[expose] def UnpolDAG.toCircuit {n t g : ℕ} (U : UnpolDAG n t g) :
    Circuit Boolean.signature n 1 :=
  ⟨U.program, fun _ => U.root⟩

/-- The underlying program of `U.toCircuit` is `U.program`. -/
@[simp, scoped grind =]
theorem UnpolDAG.toCircuit_program {n t g : ℕ} (U : UnpolDAG n t g) :
    U.toCircuit.program = U.program := rfl

/-- The sole output wire of `U.toCircuit` is `U.root`. -/
@[simp, scoped grind =]
theorem UnpolDAG.toCircuit_outputs {n t g : ℕ} (U : UnpolDAG n t g) (j : Fin 1) :
    U.toCircuit.outputs j = U.root := rfl

/-- The negation count of `U.toCircuit` is `U.program.notCount`. -/
@[simp, scoped grind =]
theorem UnpolDAG.toCircuit_notCount {n t g : ℕ} (U : UnpolDAG n t g) :
    U.toCircuit.notCount = U.program.notCount := rfl

/-! ### Consistent `t`-portal polarity-swap KW DAG protocols -/

/-- **Consistent `t`-portal polarity-swap Karchmer–Wigderson DAG protocol** for `f` over an
underlying unpolarized topological DAG `dag`.

Each wire `w : Wire n g` is paired into dual positive/negative copies `(w, pos)` and `(w, neg)`
with binary splits (`or`, `and`), compatible both-polarity constant rules, and negation-gate
polarity swaps (`not`). Pairwise rectangle disjointness (`disjoint_A` and `disjoint_B`) follows
from synthesis soundness. -/
structure ConsistentKwProtocol (n t g : ℕ) (f : BitString n → Bool) where
  /-- Underlying unpolarized topological DAG `U`. -/
  dag : UnpolDAG n t g
  /-- Alice side `A^σ_w ⊆ f⁻¹(true)` of the combinatorial rectangle at `(w, σ)`. -/
  rectA : Wire n g → Polarity → BitString n → Prop
  /-- Bob side `B^σ_w ⊆ f⁻¹(false)` of the combinatorial rectangle at `(w, σ)`. -/
  rectB : Wire n g → Polarity → BitString n → Prop
  /-- `A^σ_w ⊆ f⁻¹(true)`. -/
  rectA_sub : ∀ w σ x, rectA w σ x → f x = true
  /-- `B^σ_w ⊆ f⁻¹(false)`. -/
  rectB_sub : ∀ w σ y, rectB w σ y → f y = false
  /-- Root positive rectangle covers all `x ∈ f⁻¹(true)`. -/
  root_cover_A : ∀ x, f x = true → rectA dag.root .pos x
  /-- Root positive rectangle covers all `y ∈ f⁻¹(false)`. -/
  root_cover_B : ∀ y, f y = false → rectB dag.root .pos y
  /-- Input leaf validity at both polarities. -/
  input_valid : ∀ (i : Fin n),
    (∀ x, rectA (.input i) .pos x → x i = true) ∧
    (∀ y, rectB (.input i) .pos y → y i = false) ∧
    (∀ x, rectA (.input i) .neg x → x i = false) ∧
    (∀ y, rectB (.input i) .neg y → y i = true)
  /-- Both-polarity constant/empty compatibility (`c = false` empties `A⁺, B⁻`; `c = true` empties
  `B⁺, A⁻`). -/
  const_valid : ∀ (u : Fin g) (c : Bool), (dag.program.lines u).op = .const c →
    match c with
    | false => (∀ x, ¬rectA (.gate u) .pos x) ∧ (∀ y, ¬rectB (.gate u) .neg y)
    | true => (∀ y, ¬rectB (.gate u) .pos y) ∧ (∀ x, ¬rectA (.gate u) .neg x)
  /-- Dual `or` split rule: Alice-split at `pos`, Bob-split at `neg`. -/
  or_valid : ∀ (u : Fin g) (ws : Fin 2 → Wire n g), dag.program.lines u = ⟨.or, ws⟩ →
    (∀ x, rectA (.gate u) .pos x → rectA (ws 0) .pos x ∨ rectA (ws 1) .pos x) ∧
    (∀ y, rectB (.gate u) .pos y → rectB (ws 0) .pos y ∧ rectB (ws 1) .pos y) ∧
    (∀ x, rectA (.gate u) .neg x → rectA (ws 0) .neg x ∧ rectA (ws 1) .neg x) ∧
    (∀ y, rectB (.gate u) .neg y → rectB (ws 0) .neg y ∨ rectB (ws 1) .neg y)
  /-- Dual `and` split rule: Bob-split at `pos`, Alice-split at `neg`. -/
  and_valid : ∀ (u : Fin g) (ws : Fin 2 → Wire n g), dag.program.lines u = ⟨.and, ws⟩ →
    (∀ x, rectA (.gate u) .pos x → rectA (ws 0) .pos x ∧ rectA (ws 1) .pos x) ∧
    (∀ y, rectB (.gate u) .pos y → rectB (ws 0) .pos y ∨ rectB (ws 1) .pos y) ∧
    (∀ x, rectA (.gate u) .neg x → rectA (ws 0) .neg x ∨ rectA (ws 1) .neg x) ∧
    (∀ y, rectB (.gate u) .neg y → rectB (ws 0) .neg y ∧ rectB (ws 1) .neg y)
  /-- Negation portal swap rule: equality on each side of the rectangle, `A^σ_u = A^{σ.flip}_h`
  and `B^σ_u = B^{σ.flip}_h` (stronger than equality of Cartesian products `A × B`, which would
  allow unequal sides when the other factor is empty). -/
  not_valid : ∀ (u : Fin g) (ws : Fin 1 → Wire n g), dag.program.lines u = ⟨.not, ws⟩ →
    ∀ σ, (∀ x, rectA (.gate u) σ x ↔ rectA (ws 0) σ.flip x) ∧
      (∀ y, rectB (.gate u) σ y ↔ rectB (ws 0) σ.flip y)

/-! ### Forward compiler `circuitToKw` -/

private def Polarity.expected (isAlice : Bool) : Polarity → Bool
  | .pos => isAlice
  | .neg => !isAlice

private theorem Polarity.expected_flip (isAlice : Bool) (σ : Polarity) :
    σ.flip.expected isAlice = !σ.expected isAlice := by
  cases σ <;> cases isAlice <;> rfl

private theorem circuitToKw_const_valid {n g : ℕ} (p : Program Boolean.signature n g)
    (f : BitString n → Bool) (u : Fin g) (c : Bool) :
    (p.lines u).op = .const c →
    match c with
    | false =>
      (∀ x, ¬(f x = true ∧
        p.trace Boolean.interpretation x (.gate u) = Polarity.expected true .pos)) ∧
      (∀ y, ¬(f y = false ∧
        p.trace Boolean.interpretation y (.gate u) = Polarity.expected false .neg))
    | true =>
      (∀ y, ¬(f y = false ∧
        p.trace Boolean.interpretation y (.gate u) = Polarity.expected false .pos)) ∧
      (∀ x, ¬(f x = true ∧
        p.trace Boolean.interpretation x (.gate u) = Polarity.expected true .neg)) := by
  intro hg
  cases c <;>
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩ <;>
    first
      | exact Bool.noConfusion ((p.eval_of_lines_const hg x).symm.trans hx.2)
      | exact Bool.noConfusion ((p.eval_of_lines_const hg y).symm.trans hy.2)

private theorem circuitToKw_or_valid {n g : ℕ} (p : Program Boolean.signature n g)
    (f : BitString n → Bool) (u : Fin g) (ws : Fin 2 → Wire n g)
    (hg : p.lines u = ⟨.or, ws⟩) :
    (∀ x, (f x = true ∧
        p.trace Boolean.interpretation x (.gate u) = Polarity.expected true .pos) →
      (f x = true ∧ p.trace Boolean.interpretation x (ws 0) = Polarity.expected true .pos) ∨
      (f x = true ∧ p.trace Boolean.interpretation x (ws 1) = Polarity.expected true .pos)) ∧
    (∀ y, (f y = false ∧
        p.trace Boolean.interpretation y (.gate u) = Polarity.expected false .pos) →
      (f y = false ∧ p.trace Boolean.interpretation y (ws 0) = Polarity.expected false .pos) ∧
      (f y = false ∧ p.trace Boolean.interpretation y (ws 1) = Polarity.expected false .pos)) ∧
    (∀ x, (f x = true ∧
        p.trace Boolean.interpretation x (.gate u) = Polarity.expected true .neg) →
      (f x = true ∧ p.trace Boolean.interpretation x (ws 0) = Polarity.expected true .neg) ∧
      (f x = true ∧ p.trace Boolean.interpretation x (ws 1) = Polarity.expected true .neg)) ∧
    (∀ y, (f y = false ∧
        p.trace Boolean.interpretation y (.gate u) = Polarity.expected false .neg) →
      (f y = false ∧ p.trace Boolean.interpretation y (ws 0) = Polarity.expected false .neg) ∨
      (f y = false ∧ p.trace Boolean.interpretation y (ws 1) = Polarity.expected false .neg)) := by
  refine ⟨fun x ⟨hfx, hx⟩ => ?_, fun y ⟨hfy, hy⟩ => ?_,
    fun x ⟨hfx, hx⟩ => ?_, fun y ⟨hfy, hy⟩ => ?_⟩
  · change p.eval Boolean.interpretation x u = true at hx
    rw [p.eval_of_lines_or hg x] at hx
    rcases Bool.or_eq_true_iff.mp hx with h1 | h2
    · exact Or.inl ⟨hfx, h1⟩
    · exact Or.inr ⟨hfx, h2⟩
  · change p.eval Boolean.interpretation y u = false at hy
    rw [p.eval_of_lines_or hg y] at hy
    rcases Bool.or_eq_false_iff.mp hy with ⟨h1, h2⟩
    exact ⟨⟨hfy, h1⟩, ⟨hfy, h2⟩⟩
  · change p.eval Boolean.interpretation x u = false at hx
    rw [p.eval_of_lines_or hg x] at hx
    rcases Bool.or_eq_false_iff.mp hx with ⟨h1, h2⟩
    exact ⟨⟨hfx, h1⟩, ⟨hfx, h2⟩⟩
  · change p.eval Boolean.interpretation y u = true at hy
    rw [p.eval_of_lines_or hg y] at hy
    rcases Bool.or_eq_true_iff.mp hy with h1 | h2
    · exact Or.inl ⟨hfy, h1⟩
    · exact Or.inr ⟨hfy, h2⟩

private theorem circuitToKw_and_valid {n g : ℕ} (p : Program Boolean.signature n g)
    (f : BitString n → Bool) (u : Fin g) (ws : Fin 2 → Wire n g)
    (hg : p.lines u = ⟨.and, ws⟩) :
    (∀ x, (f x = true ∧
        p.trace Boolean.interpretation x (.gate u) = Polarity.expected true .pos) →
      (f x = true ∧ p.trace Boolean.interpretation x (ws 0) = Polarity.expected true .pos) ∧
      (f x = true ∧ p.trace Boolean.interpretation x (ws 1) = Polarity.expected true .pos)) ∧
    (∀ y, (f y = false ∧
        p.trace Boolean.interpretation y (.gate u) = Polarity.expected false .pos) →
      (f y = false ∧ p.trace Boolean.interpretation y (ws 0) = Polarity.expected false .pos) ∨
      (f y = false ∧ p.trace Boolean.interpretation y (ws 1) = Polarity.expected false .pos)) ∧
    (∀ x, (f x = true ∧
        p.trace Boolean.interpretation x (.gate u) = Polarity.expected true .neg) →
      (f x = true ∧ p.trace Boolean.interpretation x (ws 0) = Polarity.expected true .neg) ∨
      (f x = true ∧ p.trace Boolean.interpretation x (ws 1) = Polarity.expected true .neg)) ∧
    (∀ y, (f y = false ∧
        p.trace Boolean.interpretation y (.gate u) = Polarity.expected false .neg) →
      (f y = false ∧ p.trace Boolean.interpretation y (ws 0) = Polarity.expected false .neg) ∧
      (f y = false ∧ p.trace Boolean.interpretation y (ws 1) = Polarity.expected false .neg)) := by
  refine ⟨fun x ⟨hfx, hx⟩ => ?_, fun y ⟨hfy, hy⟩ => ?_,
    fun x ⟨hfx, hx⟩ => ?_, fun y ⟨hfy, hy⟩ => ?_⟩
  · change p.eval Boolean.interpretation x u = true at hx
    rw [p.eval_of_lines_and hg x] at hx
    rcases Bool.and_eq_true_iff.mp hx with ⟨h1, h2⟩
    exact ⟨⟨hfx, h1⟩, ⟨hfx, h2⟩⟩
  · change p.eval Boolean.interpretation y u = false at hy
    rw [p.eval_of_lines_and hg y] at hy
    rcases Bool.and_eq_false_iff.mp hy with h1 | h2
    · exact Or.inl ⟨hfy, h1⟩
    · exact Or.inr ⟨hfy, h2⟩
  · change p.eval Boolean.interpretation x u = false at hx
    rw [p.eval_of_lines_and hg x] at hx
    rcases Bool.and_eq_false_iff.mp hx with h1 | h2
    · exact Or.inl ⟨hfx, h1⟩
    · exact Or.inr ⟨hfx, h2⟩
  · change p.eval Boolean.interpretation y u = true at hy
    rw [p.eval_of_lines_and hg y] at hy
    rcases Bool.and_eq_true_iff.mp hy with ⟨h1, h2⟩
    exact ⟨⟨hfy, h1⟩, ⟨hfy, h2⟩⟩

private theorem circuitToKw_not_valid {n g : ℕ} (p : Program Boolean.signature n g)
    (f : BitString n → Bool) (u : Fin g) (ws : Fin 1 → Wire n g)
    (hg : p.lines u = ⟨.not, ws⟩) (σ : Polarity) :
    (∀ x, (f x = true ∧ p.trace Boolean.interpretation x (.gate u) = σ.expected true) ↔
      (f x = true ∧ p.trace Boolean.interpretation x (ws 0) = σ.flip.expected true)) ∧
    (∀ y, (f y = false ∧ p.trace Boolean.interpretation y (.gate u) = σ.expected false) ↔
      (f y = false ∧ p.trace Boolean.interpretation y (ws 0) = σ.flip.expected false)) := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · change (f x = true ∧ p.eval Boolean.interpretation x u = σ.expected true) ↔ _
    rw [p.eval_of_lines_not hg x, Polarity.expected_flip, Bool.not_eq_eq_eq_not]
  · change (f y = false ∧ p.eval Boolean.interpretation y u = σ.expected false) ↔ _
    rw [p.eval_of_lines_not hg y, Polarity.expected_flip, Bool.not_eq_eq_eq_not]

/-- **Forward KW compiler.** Compiles a canonical De Morgan program `p` and selected wire `out`
computing `f` (not assuming `p` has only one output) into a consistent `p.notCount`-portal
polarity-swap KW DAG protocol over `p` rooted at `out`. -/
def circuitToKw {n g : ℕ} (p : Program Boolean.signature n g) (out : Wire n g)
    (f : BitString n → Bool) (hcomp : ∀ x, p.trace Boolean.interpretation x out = f x) :
    ConsistentKwProtocol n p.notCount g f where
  dag :=
    { program := p
      root := out
      portalOf := ⟨id, fun _ _ h => h⟩ }
  rectA w σ x := f x = true ∧ p.trace Boolean.interpretation x w = σ.expected true
  rectB w σ y := f y = false ∧ p.trace Boolean.interpretation y w = σ.expected false
  rectA_sub _ _ _ h := h.1
  rectB_sub _ _ _ h := h.1
  root_cover_A x hx := ⟨hx, (hcomp x).trans hx⟩
  root_cover_B y hy := ⟨hy, (hcomp y).trans hy⟩
  input_valid _ := ⟨fun _ hx => hx.2, fun _ hy => hy.2, fun _ hx => hx.2, fun _ hy => hy.2⟩
  const_valid u c hg := circuitToKw_const_valid p f u c hg
  or_valid u ws hg := circuitToKw_or_valid p f u ws hg
  and_valid u ws hg := circuitToKw_and_valid p f u ws hg
  not_valid u ws hg := circuitToKw_not_valid p f u ws hg

/-- Designated root wire of `circuitToKw p out f hcomp`. -/
@[simp, scoped grind =]
theorem circuitToKw_root {n g : ℕ} (p : Program Boolean.signature n g) (out : Wire n g)
    (f : BitString n → Bool) (hcomp : ∀ x, p.trace Boolean.interpretation x out = f x) :
    (circuitToKw p out f hcomp).dag.root = out := by
  rfl

/-- Canonical identity portal assignment of `circuitToKw p out f hcomp`: each position `i` in the
topological `Program.notGate` enumeration receives portal `i.val` in `Fin p.notCount`. -/
@[simp, scoped grind =]
theorem circuitToKw_portalOf_val {n g : ℕ} (p : Program Boolean.signature n g) (out : Wire n g)
    (f : BitString n → Bool) (hcomp : ∀ x, p.trace Boolean.interpretation x out = f x)
    (i : Fin (circuitToKw p out f hcomp).dag.program.notCount) :
    ((circuitToKw p out f hcomp).dag.portalOf i).val = i.val := by
  rfl

/-- Specification of Alice rectangles in `circuitToKw p out f hcomp`. -/
theorem circuitToKw_rectA_iff {n g : ℕ} (p : Program Boolean.signature n g) (out : Wire n g)
    (f : BitString n → Bool) (hcomp : ∀ x, p.trace Boolean.interpretation x out = f x)
    (w : Wire n g) (σ : Polarity) (x : BitString n) :
    (circuitToKw p out f hcomp).rectA w σ x ↔
      f x = true ∧
        p.trace Boolean.interpretation x w = (match σ with | .pos => true | .neg => false) := by
  cases σ <;> rfl

/-- Specification of Bob rectangles in `circuitToKw p out f hcomp`. -/
theorem circuitToKw_rectB_iff {n g : ℕ} (p : Program Boolean.signature n g) (out : Wire n g)
    (f : BitString n → Bool) (hcomp : ∀ x, p.trace Boolean.interpretation x out = f x)
    (w : Wire n g) (σ : Polarity) (y : BitString n) :
    (circuitToKw p out f hcomp).rectB w σ y ↔
      f y = false ∧
        p.trace Boolean.interpretation y w = (match σ with | .pos => false | .neg => true) := by
  cases σ <;> rfl

/-! ### Converse synthesizer `kwToCircuit` -/

/-- **Converse KW synthesizer.** Extracts the underlying canonical single-output De Morgan circuit
`Circuit Boolean.signature n 1` from `P.dag`. -/
@[expose] def kwToCircuit {n t g : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t g f) : Circuit Boolean.signature n 1 :=
  P.dag.toCircuit

/-- The synthesized circuit uses at most `t` negation gates. -/
theorem kwToCircuit_notCount_le {n t g : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t g f) :
    (kwToCircuit P).notCount ≤ t := by
  calc (kwToCircuit P).notCount
      = Fintype.card (Fin P.dag.program.notCount) := (Fintype.card_fin _).symm
    _ ≤ Fintype.card (Fin t) := Fintype.card_le_of_embedding P.dag.portalOf
    _ = t := Fintype.card_fin t

private theorem sound_or_step {n t g : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t g f) {u : Fin g} {ws : Fin 2 → Wire n g}
    (hg : P.dag.program.lines u = ⟨.or, ws⟩)
    (ih₀ : ∀ σ : Polarity,
      (∀ x, P.rectA (ws 0) σ x →
        P.dag.program.trace Boolean.interpretation x (ws 0) = σ.expected true) ∧
      (∀ y, P.rectB (ws 0) σ y →
        P.dag.program.trace Boolean.interpretation y (ws 0) = σ.expected false))
    (ih₁ : ∀ σ : Polarity,
      (∀ x, P.rectA (ws 1) σ x →
        P.dag.program.trace Boolean.interpretation x (ws 1) = σ.expected true) ∧
      (∀ y, P.rectB (ws 1) σ y →
        P.dag.program.trace Boolean.interpretation y (ws 1) = σ.expected false))
    (σ : Polarity) :
    (∀ x, P.rectA (.gate u) σ x →
      P.dag.program.eval Boolean.interpretation x u = σ.expected true) ∧
    (∀ y, P.rectB (.gate u) σ y →
      P.dag.program.eval Boolean.interpretation y u = σ.expected false) := by
  rcases P.or_valid u ws hg with ⟨hA_pos, hB_pos, hA_neg, hB_neg⟩
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · rw [P.dag.program.eval_of_lines_or hg x]
    cases σ
    · exact Bool.or_eq_true_iff.mpr ((hA_pos x hx).imp ((ih₀ .pos).1 x) ((ih₁ .pos).1 x))
    · exact Bool.or_eq_false_iff.mpr
        ⟨(ih₀ .neg).1 x (hA_neg x hx).1, (ih₁ .neg).1 x (hA_neg x hx).2⟩
  · rw [P.dag.program.eval_of_lines_or hg y]
    cases σ
    · exact Bool.or_eq_false_iff.mpr
        ⟨(ih₀ .pos).2 y (hB_pos y hy).1, (ih₁ .pos).2 y (hB_pos y hy).2⟩
    · exact Bool.or_eq_true_iff.mpr ((hB_neg y hy).imp ((ih₀ .neg).2 y) ((ih₁ .neg).2 y))

private theorem sound_and_step {n t g : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t g f) {u : Fin g} {ws : Fin 2 → Wire n g}
    (hg : P.dag.program.lines u = ⟨.and, ws⟩)
    (ih₀ : ∀ σ : Polarity,
      (∀ x, P.rectA (ws 0) σ x →
        P.dag.program.trace Boolean.interpretation x (ws 0) = σ.expected true) ∧
      (∀ y, P.rectB (ws 0) σ y →
        P.dag.program.trace Boolean.interpretation y (ws 0) = σ.expected false))
    (ih₁ : ∀ σ : Polarity,
      (∀ x, P.rectA (ws 1) σ x →
        P.dag.program.trace Boolean.interpretation x (ws 1) = σ.expected true) ∧
      (∀ y, P.rectB (ws 1) σ y →
        P.dag.program.trace Boolean.interpretation y (ws 1) = σ.expected false))
    (σ : Polarity) :
    (∀ x, P.rectA (.gate u) σ x →
      P.dag.program.eval Boolean.interpretation x u = σ.expected true) ∧
    (∀ y, P.rectB (.gate u) σ y →
      P.dag.program.eval Boolean.interpretation y u = σ.expected false) := by
  rcases P.and_valid u ws hg with ⟨hA_pos, hB_pos, hA_neg, hB_neg⟩
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · rw [P.dag.program.eval_of_lines_and hg x]
    cases σ
    · exact Bool.and_eq_true_iff.mpr
        ⟨(ih₀ .pos).1 x (hA_pos x hx).1, (ih₁ .pos).1 x (hA_pos x hx).2⟩
    · exact Bool.and_eq_false_iff.mpr ((hA_neg x hx).imp ((ih₀ .neg).1 x) ((ih₁ .neg).1 x))
  · rw [P.dag.program.eval_of_lines_and hg y]
    cases σ
    · exact Bool.and_eq_false_iff.mpr ((hB_pos y hy).imp ((ih₀ .pos).2 y) ((ih₁ .pos).2 y))
    · exact Bool.and_eq_true_iff.mpr
        ⟨(ih₀ .neg).2 y (hB_neg y hy).1, (ih₁ .neg).2 y (hB_neg y hy).2⟩

private theorem sound_input {n t g : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t g f) (i : Fin n) (σ : Polarity) :
    (∀ x, P.rectA (.input i) σ x →
      P.dag.program.trace Boolean.interpretation x (.input i) = σ.expected true) ∧
    (∀ y, P.rectB (.input i) σ y →
      P.dag.program.trace Boolean.interpretation y (.input i) = σ.expected false) := by
  rcases P.input_valid i with ⟨h1, h2, h3, h4⟩
  cases σ
  · exact ⟨h1, h2⟩
  · exact ⟨h3, h4⟩

private theorem kwToCircuit_evalGate_sound_aux {n t g : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t g f) (u : Fin g) :
    ∀ σ : Polarity,
      (∀ x, P.rectA (.gate u) σ x →
        P.dag.program.eval Boolean.interpretation x u = σ.expected true) ∧
      (∀ y, P.rectB (.gate u) σ y →
        P.dag.program.eval Boolean.interpretation y u = σ.expected false) := by
  induction hk : u.val using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    subst hk
    have wireSound : ∀ {op : Boolean.Op} {ws : Fin (Boolean.signature.Arity op) → Wire n g}
        (hg : P.dag.program.lines u = ⟨op, ws⟩) (a : Fin (Boolean.signature.Arity op)),
        ∀ σ : Polarity,
          (∀ x, P.rectA (ws a) σ x →
            P.dag.program.trace Boolean.interpretation x (ws a) = σ.expected true) ∧
          (∀ y, P.rectB (ws a) σ y →
            P.dag.program.trace Boolean.interpretation y (ws a) = σ.expected false) := by
      intro op ws hg a
      cases hw : ws a with
      | input i => exact sound_input P i
      | gate j =>
        have hlt : j.val < u.val := by
          have hlt' := P.dag.program.lt_of_lines_wires_eq_gate u
          rw [hg] at hlt'
          exact hlt' a j hw
        exact ih j.val hlt j rfl
    rcases hg : P.dag.program.lines u with ⟨op, ws⟩
    cases op with
    | const c =>
      have hop : (P.dag.program.lines u).op = .const c := by rw [hg]
      have hc := P.const_valid u c hop
      intro σ
      cases c
      · cases σ
        · exact ⟨fun x hx => absurd hx (hc.1 x),
            fun y _ => P.dag.program.eval_of_lines_const hop y⟩
        · exact ⟨fun x _ => P.dag.program.eval_of_lines_const hop x,
            fun y hy => absurd hy (hc.2 y)⟩
      · cases σ
        · exact ⟨fun x _ => P.dag.program.eval_of_lines_const hop x,
            fun y hy => absurd hy (hc.1 y)⟩
        · exact ⟨fun x hx => absurd hx (hc.2 x),
            fun y _ => P.dag.program.eval_of_lines_const hop y⟩
    | or =>
      exact sound_or_step P hg (wireSound hg 0) (wireSound hg 1)
    | and =>
      exact sound_and_step P hg (wireSound hg 0) (wireSound hg 1)
    | not =>
      have ihh := wireSound hg 0
      intro σ
      have hsp := P.not_valid u ws hg σ
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · rw [P.dag.program.eval_of_lines_not hg x,
          (ihh σ.flip).1 x ((hsp.1 x).mp hx), Polarity.expected_flip, Bool.not_not]
      · rw [P.dag.program.eval_of_lines_not hg y,
          (ihh σ.flip).2 y ((hsp.2 y).mp hy), Polarity.expected_flip, Bool.not_not]

/-- Simultaneous both-polarity soundness invariant of `kwToCircuit`. -/
theorem kwToCircuit_evalWire_sound {n t g : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t g f) (w : Wire n g) :
    (∀ x, P.rectA w .pos x →
      (kwToCircuit P).program.trace Boolean.interpretation x w = true) ∧
    (∀ y, P.rectB w .pos y →
      (kwToCircuit P).program.trace Boolean.interpretation y w = false) ∧
    (∀ x, P.rectA w .neg x →
      (kwToCircuit P).program.trace Boolean.interpretation x w = false) ∧
    (∀ y, P.rectB w .neg y →
      (kwToCircuit P).program.trace Boolean.interpretation y w = true) := by
  cases w with
  | input i => exact P.input_valid i
  | gate u =>
    exact ⟨(kwToCircuit_evalGate_sound_aux P u .pos).1,
     (kwToCircuit_evalGate_sound_aux P u .pos).2,
     (kwToCircuit_evalGate_sound_aux P u .neg).1,
     (kwToCircuit_evalGate_sound_aux P u .neg).2⟩

/-- The synthesized canonical circuit `kwToCircuit P` computes `f` on every input `x`. -/
theorem kwToCircuit_computes {n t g : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t g f) (x : BitString n) :
    (kwToCircuit P).eval Boolean.interpretation x 0 = f x := by
  have hs := kwToCircuit_evalWire_sound P P.dag.root
  cases hfx : f x with
  | true => exact hs.1 x (P.root_cover_A x hfx)
  | false => exact hs.2.1 x (P.root_cover_B x hfx)

/-- Pairwise Alice-side disjointness `A⁺_w ∩ A⁻_w = ∅`, derived from synthesis soundness. -/
theorem ConsistentKwProtocol.disjoint_A {n t g : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t g f) (w : Wire n g) (x : BitString n) :
    ¬(P.rectA w .pos x ∧ P.rectA w .neg x) := by
  intro ⟨hp, hn⟩
  have hs := kwToCircuit_evalWire_sound P w
  exact absurd ((hs.1 x hp).symm.trans (hs.2.2.1 x hn)) Bool.noConfusion

/-- Pairwise Bob-side disjointness `B⁺_w ∩ B⁻_w = ∅`, derived from synthesis soundness. -/
theorem ConsistentKwProtocol.disjoint_B {n t g : ℕ} {f : BitString n → Bool}
    (P : ConsistentKwProtocol n t g f) (w : Wire n g) (y : BitString n) :
    ¬(P.rectB w .pos y ∧ P.rectB w .neg y) := by
  intro ⟨hp, hn⟩
  have hs := kwToCircuit_evalWire_sound P w
  exact absurd ((hs.2.1 y hp).symm.trans (hs.2.2.2 y hn)) Bool.noConfusion

/-- One-way program-level round-trip: synthesizing from `circuitToKw p out f hcomp` recovers
the underlying canonical program `p`. This is one-way only (not a bijection on
`ConsistentKwProtocol`, as recompiling `kwToCircuit P` need not recover `P`'s rectangles). -/
@[simp, scoped grind =]
theorem kwToCircuit_circuitToKw_program {n g : ℕ} (p : Program Boolean.signature n g)
    (out : Wire n g) (f : BitString n → Bool)
    (hcomp : ∀ x, p.trace Boolean.interpretation x out = f x) :
    (kwToCircuit (circuitToKw p out f hcomp)).program = p := by
  rfl

end Cslib.Circuits.Boolean.KtTournament
