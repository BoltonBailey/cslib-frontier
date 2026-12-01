/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution

/-!
# Ideal UC Language-Membership Zero-Knowledge Functionality

Single-session, two-party language-membership ideal zero-knowledge functionality in the
static-corruption, call-bounded UC port model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`):

* `fzkMembership R`: ideal single-session two-party language-membership UC zero-knowledge
  functionality for $L_R = \{x \mid \exists w,\, R\, w\, x\}$ in the UC framework of [Canetti2020],
  with prover `0` and verifier `1`. An honest prover submits `(x, w)` and is ignored unless `R w x`
  holds; a corrupted prover's simulator submits `ZKBackdoor.corruptProve x`, which records `some x`
  iff `∃ w, R w x`. The witness is never stored in `ZKState`. Unlike Canetti's witness-submission
  $\mathcal{F}_{\mathrm{zk}}$ (where a corrupted prover's simulator must supply a witness `w` with
  `R w x`, requiring straight-line witness extraction), `fzkMembership` is this library's
  membership-only variant; witness-submission $\mathcal{F}_{\mathrm{zk}}$ remains open.

The value-typed commitment functionality `fcomVal` used alongside `fzkMembership` in the
commit-challenge-first Sigma-protocol construction lives in
`CslibFrontier/Crypto/Protocols/UC/Functionality/Commitment.lean` and shares its state machine with
`fcom`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ZKInput`, `Cslib.Crypto.Protocols.UC.ZKOutput`,
  `Cslib.Crypto.Protocols.UC.ZKBackdoor`, `Cslib.Crypto.Protocols.UC.ZKState`,
  `Cslib.Crypto.Protocols.UC.fzkMembership`, `Cslib.Crypto.Protocols.UC.FzkMembershipAdversary`.

## Main results

* `Cslib.Crypto.Protocols.UC.fzkMembership_polyBounded`,
  `Cslib.Crypto.Protocols.UC.fzkMembership_soundness_invariant`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and ideal
  functionalities; `fzkMembership` is a language-membership-only variant distinct from Canetti's
  witness-submission $\mathcal{F}_{\mathrm{zk}}$.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open scoped NNReal

/-! ### Ideal two-party language-membership zero-knowledge functionality `fzkMembership` -/

/-- Party inputs to `fzkMembership`: prover `0` submits `prove x w`, verifier `1` polls `query`. -/
inductive ZKInput (X W : Type) : Type
  | prove (x : X) (w : W)
  | query
  deriving DecidableEq, Repr

/-- Party output of `fzkMembership`: verifier `1` receives `verified x` once `x` is proved and
delivered. -/
inductive ZKOutput (X : Type) : Type
  | verified (x : X)
  deriving DecidableEq, Repr

/-- Backdoor queries of `fzkMembership`: `query` leaks `stmt`, `corruptProve x` lets corrupted
prover `0` record `x` iff `∃ w, R w x` (language membership, without submitting a witness), and
`deliver` authorizes output delivery to verifier `1`. -/
inductive ZKBackdoor (X : Type) : Type
  | query
  | corruptProve (x : X)
  | deliver
  deriving DecidableEq, Repr

/-- Internal state of `fzkMembership`. The witness `w : W` is never stored (structural witness
hiding). -/
structure ZKState (X : Type) : Type where
  /-- Whether prover `0` is statically corrupted (`0 ∈ C`). -/
  corrupt0 : Bool := false
  /-- The unique proved statement, if any. -/
  stmt : Option X := none
  /-- Whether the simulator has authorized delivery to verifier `1`. -/
  delivered : Bool := false
  deriving DecidableEq, Repr

open Classical in
/-- Ideal single-session two-party language-membership UC zero-knowledge functionality for
$L_R = \{x \mid \exists w,\, R\, w\, x\}$ in the static-corruption UC model ([Canetti2020]).
Honest prover `0` records `some x` on `prove x w` iff `stmt = none ∧ R w x`; corrupted prover `0`
records `some x` via `corruptProve x` iff `stmt = none ∧ ∃ w, R w x` (classically checking
membership rather than requiring the simulator to submit a witness); verifier `1` reads
`some (.verified x)` on `query` once `deliver` has been sent.

Unlike Canetti's witness-submission $\mathcal{F}_{\mathrm{zk}}$ (which demands straight-line
witness extraction for a corrupted prover), `fzkMembership` is this library's membership-only
variant. -/
noncomputable def fzkMembership {W X : Type} (R : W → X → Prop) :
    IdealFunctionality 2 (ZKInput X W) (ZKOutput X) (ZKBackdoor X) (Option X) where
  State := ZKState X
  init _ C := pure { corrupt0 := decide ((0 : Fin 2) ∈ C) }
  onInput i inp s :=
    if i = 0 then
      match inp with
      | .prove x w =>
        if s.stmt.isNone then
          if R w x then pure (none, { s with stmt := some x }) else pure (none, s)
        else pure (none, s)
      | .query => pure (none, s)
    else
      match inp with
      | .query => if s.delivered then pure (s.stmt.map .verified, s) else pure (none, s)
      | .prove _ _ => pure (none, s)
  onBackdoor q s :=
    match q with
    | .query => pure (s.stmt, s)
    | .corruptProve x =>
      if s.corrupt0 && s.stmt.isNone then
        if ∃ w, R w x then pure (none, { s with stmt := some x }) else pure (none, s)
      else pure (none, s)
    | .deliver =>
      if s.stmt.isSome then pure (none, { s with delivered := true }) else pure (none, s)

/-- `fzkMembership R` makes zero oracle calls per activation. -/
private theorem fzkMembership_isBounded {W X : Type} (R : W → X → Prop) (κ : ℕ)
    (C : Finset (Fin 2)) :
    ((fzkMembership R).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, inp⟩ | q <;>
    dsimp only [IdealFunctionality.toProtocol, fzkMembership, StateT.run]
  · by_cases hi : i = 0 <;> cases inp <;> simp only [hi, ↓reduceIte] <;>
      (try split_ifs) <;> exact OracleComp.IsCostBounded.pure _ 0
  · cases q <;> dsimp only <;> (try split_ifs) <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `fzkMembership R` has polynomial call budget `0`. -/
theorem fzkMembership_polyBounded {W X : Type} (R : W → X → Prop) :
    (fzkMembership R).toProtocol.PolyBounded 0 :=
  fun κ C => by rw [Polynomial.eval_zero]; exact fzkMembership_isBounded R κ C

/-- Every activation of `fzkMembership R` preserves language membership of any recorded statement
(`s.stmt = some x → ∃ w, R w x`). -/
theorem fzkMembership_soundness_invariant {W X : Type} (R : W → X → Prop)
    (κ : ℕ) (C : Finset (Fin 2)) (q : (Fin 2 × ZKInput X W) ⊕ ZKBackdoor X) (s : ZKState X)
    (hs : ∀ x, s.stmt = some x → ∃ w, R w x)
    {r : protocolSpec 2 (ZKInput X W) (ZKOutput X) (ZKBackdoor X) (Option X) q} {s' : ZKState X}
    (hmem : (r, s') ∈
      (Machine.closeEval ((((fzkMembership R).toProtocol κ C).handle q).run s)).support) :
    ∀ x, s'.stmt = some x → ∃ w, R w x := by
  rcases q with ⟨i, inp⟩ | q <;>
    dsimp only [IdealFunctionality.toProtocol, fzkMembership, StateT.run] at hmem
  · by_cases hi : i = 0 <;> cases inp <;> simp only [hi, ↓reduceIte] at hmem
    · split_ifs at hmem with h1 h2
      all_goals
        erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩; intro x hx
      · exact Option.some.inj hx ▸ ⟨_, h2⟩
      all_goals exact hs x hx
    all_goals
      try split_ifs at hmem
      all_goals
        erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩; exact hs
  · cases q <;> dsimp only at hmem
    · erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩; exact hs
    · split_ifs at hmem with h1 h2
      all_goals
        erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩; intro x hx
      · exact Option.some.inj hx ▸ h2
      all_goals exact hs x hx
    · split_ifs at hmem
      all_goals
        erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩; exact hs

/-- Adversaries (and simulators) facing `fzkMembership`. -/
abbrev FzkMembershipAdversary (X W AdvQ AdvR : Type) : Type 1 :=
  ExecAdversary 2 (ZKInput X W) (ZKOutput X) (ZKBackdoor X) (Option X) AdvQ AdvR

end Cslib.Crypto.Protocols.UC

end
