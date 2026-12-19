/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Finite-control concrete budgets for single-stage word-input distinguishers

This module specializes `StageControlWithin`
(`CslibFrontier.Computability.Probabilistic.ControlTime`) to single-stage word-input
distinguishers receiving a unary security parameter and an auxiliary bit string of length at most
`auxLen n` (`WithinControlTimeUpTo`), together with budget monotonicity, zero-state non-vacuity,
uniform `IsPPT` schedule extraction over `StageControlBudget.IsPolynomial`, and
concrete-to-asymptotic recovery to `Game.Indistinguishable _ _ (IsPPT output)`.

## Main definitions

* `Cslib.Crypto.Game.WithinControlCostUpTo`: one combined cap for runtime and transition-table
  entries; its first cost-sensitive reduction is tracked in [#17934](https://github.com/cslib-community/cslib-frontier/issues/17934).
* `Cslib.Crypto.Game.WithinControlTimeUpTo`: single-stage `StageControlWithin` admissibility on
  auxiliary bit strings of length at most `auxLen n`.

## Main results

* `Cslib.Crypto.Game.WithinControlTimeUpTo.mono`: componentwise budget monotonicity.
* `Cslib.Crypto.Game.not_withinControlTimeUpTo_zero_states`: zero control states reject every
  adversary.
* `Cslib.Crypto.Game.exists_polyControlSchedule_of_isPPT`: every uniform `IsPPT` program realizes
  a `StageControlBudget.IsPolynomial` schedule whenever `auxLen` is polynomially bounded.
* `Cslib.Crypto.Game.indistinguishable_of_withinControlTimeUpTo`: concrete-to-asymptotic
  recovery from `WithinControlTimeUpTo` security to `Game.Indistinguishable _ _ (IsPPT output)`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 7.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.1,
  3.11.
-/

public section

namespace Cslib.Crypto.Game

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Concrete per-security-parameter finite-control admissibility for a single-stage word-input
adversary on all auxiliary bit strings `aux : List Bool` with `aux.length ≤ auxLen n`.

Machine size `(b.tapes, b.states)`, step cap `b.steps`, and error bound `ε n b` are distinct:

* Under `Game.IndistinguishableWithin`, `b : StageControlBudget` is quantified pointwise at each
  `(n, b)`, and a distinct witness machine realizing `adversary` can vary across `(n, b)`.
* Because `Turing.MultiTapeMachine` transition tables scale as `Θ(states * 3 ^ (tapes + 1))`,
  arbitrary per-parameter choices of `(tapes, states)` can hardwire non-uniform tables; a
  size-dependent `ε n b` changes only the allowed distinguishing error without altering which
  machines `WithinControlTimeUpTo` admits.
* Expressions such as `b.states * 3 ^ b.tapes + b.steps` serve as cost proxies combining
  transition-table size and runtime step limits, while asymptotic recovery quantifies only over
  uniform `StageControlBudget.IsPolynomial` schedules with fixed `(tapes, states)`. -/
@[expose] def WithinControlTimeUpTo {β : Type} (output : β ↪ List Bool) (auxLen : ℕ → ℕ)
    (n : ℕ) (b : StageControlBudget) (adversary : ℕ → List Bool → ProbComp β) : Prop :=
  StageControlWithin encBits output (fun n aux => aux.length ≤ auxLen n) n b adversary

/-- A single cost cap charging runtime and all transition-table entries. Each tape head reads
one of three symbols and the input tape adds one more head. -/
@[expose]
def WithinControlCostUpTo {β : Type} (output : β ↪ List Bool) (auxLen : ℕ → ℕ)
    (n cost : ℕ) (adversary : ℕ → List Bool → ProbComp β) : Prop :=
  ∃ b : StageControlBudget, b.states * 3 ^ (b.tapes + 1) + b.steps ≤ cost ∧
    WithinControlTimeUpTo output auxLen n b adversary

/-- Enlarging the `StageControlBudget` componentwise preserves `WithinControlTimeUpTo`. -/
theorem WithinControlTimeUpTo.mono {β : Type} {output : β ↪ List Bool} {auxLen : ℕ → ℕ}
    {n : ℕ} {b₁ b₂ : StageControlBudget} {adversary : ℕ → List Bool → ProbComp β}
    (h : WithinControlTimeUpTo output auxLen n b₁ adversary) (hle : b₁.Le b₂) :
    WithinControlTimeUpTo output auxLen n b₂ adversary :=
  StageControlWithin.mono h hle

/-- Zero control states cannot satisfy `WithinControlTimeUpTo`. -/
theorem not_withinControlTimeUpTo_zero_states {β : Type} {output : β ↪ List Bool}
    {auxLen : ℕ → ℕ} {n tapes steps : ℕ} {adversary : ℕ → List Bool → ProbComp β} :
    ¬ WithinControlTimeUpTo output auxLen n ⟨tapes, 0, steps⟩ adversary :=
  not_stageControlWithin_zero_states

/-- Every uniform strict-PPT program `adversary : ℕ → List Bool → ProbComp β` admits a
`StageControlBudget.IsPolynomial` schedule realizing `WithinControlTimeUpTo output auxLen`
whenever `auxLen` is polynomially bounded. -/
theorem exists_polyControlSchedule_of_isPPT {β : Type} {output : β ↪ List Bool}
    {auxLen : ℕ → ℕ} {adversary : ℕ → List Bool → ProbComp β}
    (hadv : IsPPT output adversary) (hℓ : PolynomiallyBounded auxLen) :
    ∃ budget : ℕ → StageControlBudget, StageControlBudget.IsPolynomial budget ∧
      ∀ n, WithinControlTimeUpTo output auxLen n (budget n) adversary := by
  obtain ⟨t, ht, k, State, hfinite, machine, hm⟩ :=
    isPPT_iff_exists_polyBounded_computesInTime.mp hadv
  obtain ⟨c, d, hle⟩ := ht.exists_le
  let T : ℕ → ℕ := fun n => c * (n + auxLen n + 1) ^ d
  have hT : PolynomiallyBounded T :=
    (PolynomiallyBounded.const c).mul (((PolynomiallyBounded.id.add hℓ).add (.const 1)).pow d)
  let T₀ : ℕ × List Bool → ℕ := fun x => t x.1 x.2.length
  have hcomp :
      ComputesInControlTimeOn (encProd encUnary encBits) output k (Nat.card State) T₀
        (fun x => adversary x.1 x.2) :=
    ⟨k, State, hfinite, machine, k.le_refl, le_rfl, fun a => hm a⟩
  refine ⟨fun n => ⟨k, Nat.card State, T n⟩, ⟨fun _ => rfl, fun _ => rfl, hT⟩,
    fun n => ⟨T₀, fun aux haux => ?_, hcomp⟩⟩
  exact (hle (n, aux.length)).trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))

/-- Concrete-to-asymptotic recovery for single-stage finite-control games: concrete
`WithinControlTimeUpTo` security recovers asymptotic `Game.Indistinguishable _ _ (IsPPT output)`
whenever `auxLen` is polynomially bounded and the finite error is negligible along every
`StageControlBudget.IsPolynomial` schedule. -/
theorem indistinguishable_of_withinControlTimeUpTo {β : Type} {output : β ↪ List Bool}
    {auxLen : ℕ → ℕ} {game1 game2 : (ℕ → List Bool → ProbComp β) → ℕ → Game}
    {ε : ℕ → StageControlBudget → ℝ≥0}
    (hℓ : PolynomiallyBounded auxLen)
    (h : IndistinguishableWithin game1 game2 (WithinControlTimeUpTo output auxLen) ε)
    (hneg : ∀ budget : ℕ → StageControlBudget, StageControlBudget.IsPolynomial budget →
      Negligible fun n => ε n (budget n)) :
    Indistinguishable game1 game2 (IsPPT output) :=
  h.indistinguishable StageControlBudget.IsPolynomial
    (fun _ hadv =>
      let ⟨budget, hpoly, hw⟩ := exists_polyControlSchedule_of_isPPT hadv hℓ
      ⟨budget, hpoly, Filter.Eventually.of_forall hw⟩)
    hneg

end Cslib.Crypto.Game
