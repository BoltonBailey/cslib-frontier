/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime
public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Tactic.EncLen

/-!
# Finite-control concrete budgets for two-stage adversaries

This module defines finite-control concrete resource budgets (`TwoStageControlBudget`,
`TwoStageControlWithin`) over `Cslib.Crypto.TwoStage` adversaries with finite stage-1 input types
(`[Finite I₁]`, typically `Unit`) and connects them uniformly to asymptotic `TwoStage.IsPPT`
security via `twoStage_exists_polyControlSchedule` and
`twoStage_indistinguishable_of_controlWithin`.

Because stage 1 uses a single scalar step cap `budget.choose.steps` independent of
`(encI₁ i₁).length`, `TwoStageControlWithin` requires `[Finite I₁]` so that the maximum encoded
stage-1 input length is bounded uniformly across all `i₁ : I₁`. For unbounded stage-1 input types
such as `List Bool`, a constant scalar cap rejects even the trivial `TwoStage.IsPPT` pass-through
adversary; use length-dependent or length-capped finite-control predicates (such as
`Encryption.WithinStageControl` or `Encryption.WithinStageControlUpTo` in
`CslibFrontier.Crypto.Computational.Encryption.StageControl`) instead.

## Main definitions

* `Cslib.Crypto.TwoStageControlBudget`, `Cslib.Crypto.TwoStageControlBudget.Le`,
  `Cslib.Crypto.TwoStageControlBudget.IsPolynomial`: paired single-stage (`choose`) and
  polynomial-in-input-length (`guess`) finite-control budgets, ordering, and polynomial schedule
  families.
* `Cslib.Crypto.TwoStageControlWithin`: concrete finite-control admissibility predicate for
  two-stage adversary families over finite stage-1 input types (`[Finite I₁]`), bounding stage 1 at
  the active security parameter `k` and stage 2 globally across all security parameters `n : ℕ`.

## Main results

* `Cslib.Crypto.TwoStageControlWithin.mono`: componentwise monotonicity in the control budget.
* `Cslib.Crypto.not_twoStageControlWithin_choose_zero_states`,
  `Cslib.Crypto.not_twoStageControlWithin_guess_zero_states`: zero control states reject any
  adversary.
* `Cslib.Crypto.twoStage_exists_polyControlSchedule`: every `TwoStage.IsPPT` adversary over a
  finite stage-1 input type (`[Finite I₁]`) admits a polynomial `TwoStageControlBudget` schedule.
* `Cslib.Crypto.twoStage_indistinguishable_of_controlWithin`: finite-to-asymptotic recovery from
  `TwoStageControlWithin` security to `Game.Indistinguishable _ _ (TwoStage.IsPPT ...)`.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.1,
  3.11.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Combined finite-control budget for a two-stage adversary. -/
structure TwoStageControlBudget where
  /-- Stage-1 (`choose`) finite-control and step budget. -/
  choose : StageControlBudget
  /-- Stage-2 (`guess`) finite-control and polynomial-in-input-length budget. -/
  guess : PolyControlBudget
  deriving DecidableEq

/-- Componentwise ordering on two-stage finite-control budgets. -/
@[expose] def TwoStageControlBudget.Le (a b : TwoStageControlBudget) : Prop :=
  a.choose.Le b.choose ∧ a.guess.Le b.guess

/-- Finite-control admissibility for a uniform two-stage adversary `A : ℕ → TwoStage I₁ O₁ I₂ O σ`
over a finite stage-1 input type `[Finite I₁]` under budget `budget : TwoStageControlBudget`:

* Stage 1 (`choose`) is bounded at the active security parameter `k` via `StageControlWithin` with
  `Admit := fun _ _ => True`: a single `(budget.choose.tapes, budget.choose.states)` machine halts
  on all `(n, i₁)` (with an unconstrained clock for `n ≠ k`) and halts within `budget.choose.steps`
  steps on `(k, i₁)` uniformly across every `i₁ : I₁`. Requiring `[Finite I₁]` guarantees that
  `(encI₁ i₁).length` is uniformly bounded across `I₁`, so a scalar step budget
  `budget.choose.steps` admits every `TwoStage.IsPPT` adversary (for unbounded stage-1 inputs such
  as `List Bool`, use a length-dependent or length-capped predicate such as
  `Encryption.WithinStageControlUpTo`).
* Stage 2 (`guess`) is bounded **globally across all security parameters `n : ℕ`** (independent of
  `k`, mirroring `ControlTime.WithinControlProfile`): it halts on every `(n, state, i₂)` within
  `budget.guess.eval |(n, state, i₂)|` steps with at most `budget.guess.tapes` tapes and
  `budget.guess.states` control states. In particular, stage 2 must be globally `IsPPTOn`, so any
  adversary whose stage-2 output length or runtime grows superpolynomially in `n` is rejected even
  at `k = 0`; when `TwoStageControlWithin` appears in a concluded `Game.IndistinguishableWithin`,
  the concluded concrete adversary class is correspondingly restricted to globally polynomial-time
  stage-2 procedures. -/
@[expose, nolint unusedArguments] def TwoStageControlWithin {I₁ O₁ I₂ O σ : Type} [Finite I₁]
    (encI₁ : I₁ ↪ List Bool)
    (encO₁ : O₁ ↪ List Bool) (encI₂ : I₂ ↪ List Bool) (encO : O ↪ List Bool) (encσ : σ ↪ List Bool)
    (k : ℕ) (budget : TwoStageControlBudget) (A : ℕ → TwoStage I₁ O₁ I₂ O σ) : Prop :=
  StageControlWithin encI₁ (encProd encO₁ encσ) (fun _ _ => True) k budget.choose
      (fun n i₁ => (A n).choose i₁) ∧
    (∃ T₂ : ℕ × σ × I₂ → ℕ,
      (∀ x, T₂ x ≤ budget.guess.eval (encProd encUnary (encProd encσ encI₂) x).length) ∧
      ComputesInControlTimeOn (encProd encUnary (encProd encσ encI₂)) encO
        budget.guess.tapes budget.guess.states T₂
        (fun ⟨n, state, input⟩ => (A n).guess state input))

/-- Zero stage-1 control states cannot satisfy `TwoStageControlWithin`. -/
theorem not_twoStageControlWithin_choose_zero_states {I₁ O₁ I₂ O σ : Type} [Finite I₁]
    {encI₁ : I₁ ↪ List Bool} {encO₁ : O₁ ↪ List Bool} {encI₂ : I₂ ↪ List Bool}
    {encO : O ↪ List Bool} {encσ : σ ↪ List Bool} (k : ℕ) (chooseTapes chooseSteps : ℕ)
    (guess : PolyControlBudget) (A : ℕ → TwoStage I₁ O₁ I₂ O σ) :
    ¬ TwoStageControlWithin encI₁ encO₁ encI₂ encO encσ k
      ⟨⟨chooseTapes, 0, chooseSteps⟩, guess⟩ A := by
  rintro ⟨hctrl, _⟩
  exact not_stageControlWithin_zero_states hctrl

/-- Zero stage-2 control states cannot satisfy `TwoStageControlWithin`. -/
theorem not_twoStageControlWithin_guess_zero_states {I₁ O₁ I₂ O σ : Type} [Finite I₁]
    {encI₁ : I₁ ↪ List Bool} {encO₁ : O₁ ↪ List Bool} {encI₂ : I₂ ↪ List Bool}
    {encO : O ↪ List Bool} {encσ : σ ↪ List Bool} (k : ℕ) (choose : StageControlBudget)
    (guessTapes guessCoeff guessDegree : ℕ) (A : ℕ → TwoStage I₁ O₁ I₂ O σ) :
    ¬ TwoStageControlWithin encI₁ encO₁ encI₂ encO encσ k
      ⟨choose, ⟨guessTapes, 0, guessCoeff, guessDegree⟩⟩ A := by
  rintro ⟨_, ⟨_, _, hctrl⟩⟩
  exact not_computesInControlTimeOn_zero_states hctrl

/-- Monotonicity of `TwoStageControlWithin` under componentwise budget enlargement. -/
theorem TwoStageControlWithin.mono {I₁ O₁ I₂ O σ : Type} [Finite I₁] {encI₁ : I₁ ↪ List Bool}
    {encO₁ : O₁ ↪ List Bool} {encI₂ : I₂ ↪ List Bool} {encO : O ↪ List Bool}
    {encσ : σ ↪ List Bool} {k : ℕ} {b₁ b₂ : TwoStageControlBudget}
    {A : ℕ → TwoStage I₁ O₁ I₂ O σ}
    (h : TwoStageControlWithin encI₁ encO₁ encI₂ encO encσ k b₁ A)
    (hle : b₁.Le b₂) :
    TwoStageControlWithin encI₁ encO₁ encI₂ encO encσ k b₂ A := by
  rcases h with ⟨hc₁, ⟨T₂, hT₂, hc₂⟩⟩
  refine ⟨hc₁.mono hle.1,
    ⟨T₂, fun x => (hT₂ x).trans ?_, hc₂.mono hle.2.1 hle.2.2.1 fun _ => le_rfl⟩⟩
  exact Nat.mul_le_mul hle.2.2.2.1 (Nat.pow_le_pow_right (Nat.succ_pos _) hle.2.2.2.2)

/-- A family `budget : ℕ → TwoStageControlBudget` is polynomial when its stage-1 budget satisfies
`StageControlBudget.IsPolynomial` and its stage-2 polynomial control budget stays constant across
`k`. -/
structure TwoStageControlBudget.IsPolynomial (budget : ℕ → TwoStageControlBudget) :
    Prop where
  /-- Stage-1 finite-control budget is polynomial across `k`. -/
  choose_poly : StageControlBudget.IsPolynomial fun k => (budget k).choose
  /-- Stage-2 polynomial control budget is constant across `k`. -/
  guess_const : ∀ k, (budget k).guess = (budget 0).guess

/-- Every uniform strict-PPT `TwoStage` adversary over a finite stage-1 input type (`[Finite I₁]`)
induces a polynomial `TwoStageControlBudget` schedule matching the fixed `MultiTapePTM` dimensions
of its underlying `IsPPTOn` realizations. -/
theorem twoStage_exists_polyControlSchedule {I₁ O₁ I₂ O σ : Type} [Finite I₁]
    {encI₁ : I₁ ↪ List Bool} {encO₁ : O₁ ↪ List Bool} {encI₂ : I₂ ↪ List Bool}
    {encO : O ↪ List Bool} {encσ : σ ↪ List Bool} {A : ℕ → TwoStage I₁ O₁ I₂ O σ}
    (hA : TwoStage.IsPPT encI₁ encO₁ encI₂ encO encσ A) :
    ∃ budget : ℕ → TwoStageControlBudget,
      TwoStageControlBudget.IsPolynomial budget ∧
      ∀ k, TwoStageControlWithin encI₁ encO₁ encI₂ encO encσ k (budget k) A := by
  have : Fintype I₁ := Fintype.ofFinite I₁
  obtain ⟨T₁, hpoly₁, k₁, S₁, fin₁, m₁, hm₁⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.choose
  obtain ⟨T₂, hpoly₂, k₂, S₂, fin₂, m₂, hm₂⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.guess
  obtain ⟨c₁, d₁, hle₁⟩ := hpoly₁.exists_le
  obtain ⟨c₂, d₂, hle₂⟩ := hpoly₂.exists_le
  let M : ℕ := Finset.univ.sup fun i₁ : I₁ => (encI₁ i₁).length
  let steps₁ : ℕ → ℕ := fun k => c₁ * ((M + 3) * (k + 1)) ^ d₁
  let budget : ℕ → TwoStageControlBudget := fun k =>
    ⟨⟨k₁, Nat.card S₁, steps₁ k⟩, ⟨k₂, Nat.card S₂, c₂, d₂⟩⟩
  have hsteps : PolynomiallyBounded steps₁ :=
    polynomiallyBounded_iff_le.mpr ⟨c₁ * (M + 3) ^ d₁, d₁, fun k => by
      dsimp only [steps₁]
      rw [mul_pow, mul_assoc]⟩
  refine ⟨budget, ⟨⟨fun _ => rfl, fun _ => rfl, hsteps⟩, fun _ => rfl⟩, fun k => ?_⟩
  refine ⟨⟨T₁, fun i₁ _ => (hle₁ (k, i₁)).trans ?_, ⟨k₁, S₁, fin₁, m₁, le_rfl, le_rfl, hm₁⟩⟩,
    ⟨T₂, hle₂, ⟨k₂, S₂, fin₂, m₂, le_rfl, le_rfl, hm₂⟩⟩⟩
  have hmi : (encI₁ i₁).length ≤ M :=
    Finset.le_sup (f := fun i : I₁ => (encI₁ i).length) (Finset.mem_univ i₁)
  have hprod : (encProd encUnary encI₁ (k, i₁)).length = 2 * k + 1 + (encI₁ i₁).length := by
    enc_len
  have hM : M ≤ M * (k + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos k)
  have hmul : (M + 3) * (k + 1) = M * (k + 1) + 3 * (k + 1) := Nat.add_mul M 3 (k + 1)
  have hlen : (encProd encUnary encI₁ (k, i₁)).length + 1 ≤ (M + 3) * (k + 1) := by omega
  exact Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hlen d₁)

/-- General concrete-to-asymptotic bridge for two-stage finite-control games over a finite stage-1
input type: concrete `TwoStageControlWithin` security recovers asymptotic `TwoStage.IsPPT`
indistinguishability whenever the finite error is negligible along every
`TwoStageControlBudget.IsPolynomial` schedule. -/
theorem twoStage_indistinguishable_of_controlWithin {I₁ O₁ I₂ O σ : Type} [Finite I₁]
    {encI₁ : I₁ ↪ List Bool} {encO₁ : O₁ ↪ List Bool} {encI₂ : I₂ ↪ List Bool}
    {encO : O ↪ List Bool} {encσ : σ ↪ List Bool}
    {game1 game2 : (ℕ → TwoStage I₁ O₁ I₂ O σ) → ℕ → Game}
    {ε : ℕ → TwoStageControlBudget → ℝ≥0}
    (h : Game.IndistinguishableWithin game1 game2
      (TwoStageControlWithin encI₁ encO₁ encI₂ encO encσ) ε)
    (hneg : ∀ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget →
      Negligible fun k => ε k (budget k)) :
    Game.Indistinguishable game1 game2 (TwoStage.IsPPT encI₁ encO₁ encI₂ encO encσ) :=
  h.indistinguishable TwoStageControlBudget.IsPolynomial
    (fun _ hA =>
      let ⟨budget, hpoly, hwithin⟩ := twoStage_exists_polyControlSchedule hA
      ⟨budget, hpoly, Filter.Eventually.of_forall hwithin⟩)
    hneg

/-! ### Private non-vacuity and boundary witnesses -/

/-- Positive non-vacuity witness on a non-`Unit` finite stage-1 input type (`I₁ = Bool`): a uniform
`TwoStage.IsPPT` adversary forwarding its stage-1 input bit and security parameter admits a
polynomial `TwoStageControlBudget` schedule under `TwoStageControlWithin`. -/
private example :
    let A : ℕ → TwoStage Bool Bool Bool Bool ℕ := fun n =>
      { choose := fun b => pure (b, n)
        guess := fun _ c => pure c }
    ∃ budget : ℕ → TwoStageControlBudget,
      TwoStageControlBudget.IsPolynomial budget ∧
      ∀ k, TwoStageControlWithin encBool encBool encBool encBool encUnary k (budget k) A := by
  intro A
  have hA : TwoStage.IsPPT encBool encBool encBool encBool encUnary A :=
    { choose :=
        ((ComputableInPolyTime.snd encUnary encBool).prod
          (ComputableInPolyTime.fst encUnary encBool)).isPPTOn
      guess :=
        ((ComputableInPolyTime.snd encUnary encBool).comp
          (ComputableInPolyTime.snd encUnary (encProd encUnary encBool))).isPPTOn }
  exact twoStage_exists_polyControlSchedule hA

/-- Boundary witness explaining why `[Finite I₁]` is required on `TwoStageControlWithin`: on the
unbounded stage-1 input type `I₁ = List Bool`, the trivial pass-through adversary is uniformly
`TwoStage.IsPPT`, yet violates an unconstrained scalar `StageControlWithin` budget at every
`(k, b)`. -/
private example (k : ℕ) (b : StageControlBudget) :
    let passThrough : ℕ → TwoStage (List Bool) Unit Unit Bool (List Bool) := fun _ =>
      { choose := fun pk => pure ((), pk)
        guess := fun _ _ => pure false }
    TwoStage.IsPPT encBits encUnit encUnit encBool encBits passThrough ∧
      ¬ StageControlWithin encBits (encProd encUnit encBits) (fun _ _ => True) k b
        (fun n pk => (passThrough n).choose pk) := by
  intro passThrough
  refine ⟨{ choose := ((ComputableInPolyTime.const ()).prod
              (ComputableInPolyTime.snd encUnary encBits)).isPPTOn
            guess := (ComputableInPolyTime.const false).isPPTOn }, ?_⟩
  rintro ⟨T₀, hT₀, hctrl⟩
  let pk : List Bool := List.replicate (b.steps + 1) true
  have hmem : ((), pk) ∈ (ProbComp.eval ((passThrough k).choose pk)).support := by
    simp [passThrough]
  have hcap := (hctrl.computesInTimeOn.length_le (k, pk) hmem).trans (hT₀ pk trivial)
  have hlen : pk.length ≤ (encProd encUnit encBits ((), pk)).length := by enc_len
  have hpk : pk.length = b.steps + 1 := List.length_replicate
  omega

end Cslib.Crypto
