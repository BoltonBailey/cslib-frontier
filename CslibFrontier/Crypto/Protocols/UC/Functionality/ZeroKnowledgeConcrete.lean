/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledge
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security for `fzkMembership`

Original library characterizations (no cited theorem) over `Game.IndistinguishableWithin` and
`Game.SuccWithin` for the ideal single-session language-membership UC zero-knowledge functionality
`fzkMembership R` (`CslibFrontier/Crypto/Protocols/UC/Functionality/ZeroKnowledge.lean`), in the
static-corruption, call-bounded, pull-port UC execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean` (adapted from [Canetti2020], `#6043`, `#11047`):

1. **Unconditional `0`-error witness indistinguishability (WI)
   (`fzkMembership_witnessIndistinguishable_indistinguishableWithin`):**
   for any validity-preserving witness transformation `f : X → W → W`
   (`∀ x w, R (f x w) x ↔ R w x`),
   rewriting honest prover witness inputs via `mapWitnessEnv f` preserves the joint execution
   distribution exactly (`exec_fzkMembership_mapWitnessEnv_eq`) across every adversary `A`, every
   static corruption set `C : Finset (Fin 2)`, every auxiliary input `z`, and arbitrary
   `{Resource : Type*}` / `Within`. In particular, swapping two valid witnesses `w₀, w₁` globally or
   at a single statement induces distinguishing advantage `0`. (When `0 ∈ C`, `corruptRouter`
   discards `queryParty 0 (.prove x w)` for every protocol, so witness indistinguishability is
   non-trivial when prover `0` is honest, `0 ∉ C`.)
2. **Unconditional `0`-error concrete ideal soundness (`fzkMembership_soundness_succWithin`):**
   lifting `fzkMembership_soundness_invariant` along arbitrary executions
   (`execMachine_fzkMembership_mem_support_sound`), no environment/adversary pair `(Z, A)` under any
   static corruption set `C` can cause honest verifier `1` to accept a false statement `x` lacking
   any witness (`¬ ∃ w, R w x`) in `zkSoundnessGame`, yielding `Game.SuccWithin` error `0` over
   arbitrary `{Resource : Type*}` and `Within`.

## Scope and model conventions

All theorems hold in `cslib-frontier`'s statistical, unbounded-local-computation,
static-corruption, pull-port typed execution model (`#6043`, `#11047`):
`ProbOracleComp.IsQueryBounded` bounds external oracle queries on every path while leaving private
coin flips and local computation unbounded, and like `fzkMembership` itself, `zkSoundnessProgram`
does not depend on `Polynomial` or `Negligible` runtime assumptions.

## Main definitions

* `Cslib.Crypto.Protocols.UC.mapWitnessEnv`: validity-preserving witness rewrite on prover queries.
* `Cslib.Crypto.Protocols.UC.zkSoundnessProgram`,
  `Cslib.Crypto.Protocols.UC.zkSoundnessGame`: concrete UC soundness harness monitoring every
  verifier-`1` reply (both `.query` and `.prove`) during `Z` plus a trailing `queryParty 1 .query`.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fzkMembership_mapWitnessEnv_eq`,
  `Cslib.Crypto.Protocols.UC.fzkMembership_witnessIndistinguishable_indistinguishableWithin`: exact
  execution invariance and unconditional `0`-error concrete witness indistinguishability for
  `fzkMembership R`.
* `Cslib.Crypto.Protocols.UC.execMachine_fzkMembership_mem_support_sound`,
  `Cslib.Crypto.Protocols.UC.fzkMembership_soundnessProgram_support_false`,
  `Cslib.Crypto.Protocols.UC.fzkMembership_soundness_succWithin`: lifted soundness invariant and
  unconditional `0`-error concrete soundness for `fzkMembership R`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and ideal
  zero-knowledge background (`fzkMembership` is this library's language-membership variant).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped NNReal

/-! ### Unconditional `0`-error witness indistinguishability for `fzkMembership` -/

/-- Environment wrapper transforming every prover query `.prove x w` via `f x w`, leaving
`.query` calls, adversary queries, and private coins untouched. -/
@[expose] def mapWitnessEnv {W X AdvQ AdvR : Type} (f : X → W → W)
    (Z : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) :
    Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR :=
  fun κ z =>
    OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => OracleComp.query
          (spec := probOracleSpec (execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)) (.inl k))
        fun
          | .inl (i, .prove x w) =>
            ProbOracleComp.query (spec := execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
              (.inl (i, .prove x (f x w)))
          | q =>
            ProbOracleComp.query (spec := execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) q)
      (Z κ z)

/-- Executing `fzkMembership R` against any adversary `A`, static corruption set `C`, and
environment `Z` yields the exact same distribution after transforming submitted witnesses via any
validity-preserving map `f` (`∀ x w, R (f x w) x ↔ R w x`). Note that when `0 ∈ C`,
`corruptRouter` swallows `queryParty 0 (.prove x w)` for every protocol, so witness
indistinguishability is non-trivial when prover `0` is honest (`0 ∉ C`). -/
theorem exec_fzkMembership_mapWitnessEnv_eq {W X AdvQ AdvR : Type} (R : W → X → Prop)
    (f : X → W → W) (hf : ∀ x w, R (f x w) x ↔ R w x)
    (A : FzkMembershipAdversary X W AdvQ AdvR) (C : Finset (Fin 2))
    (Z : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fzkMembership R).toProtocol A C (mapWitnessEnv f Z) κ z =
      exec (fzkMembership R).toProtocol A C Z κ z := by
  let strip : (q : (Fin 2 × ZKInput X W) ⊕ AdvQ) →
      ProbOracleComp (execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
        (execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR q)
    | .inl (i, .prove x w) =>
      ProbOracleComp.query (spec := execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
        (.inl (i, .prove x (f x w)))
    | q =>
      ProbOracleComp.query (spec := execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) q
  refine Machine.run_interpret_stripNoop (execMachine (fzkMembership R).toProtocol A κ C) strip
    (fun q s => ?_) (Z κ z)
  rcases q with ⟨i, inp⟩ | a
  · cases inp with
    | query => uc_norm [strip]
    | prove x w =>
      by_cases hi : i ∈ C
      · uc_norm [strip, execMachine_handle_inl_of_mem _ A κ C hi]
      · uc_norm [strip, execMachine_handle_inl_of_notMem _ A κ C hi]
        dsimp only [IdealFunctionality.toProtocol, fzkMembership, StateT.run, Functor.map,
          StateT.map]
        by_cases h0 : i = 0
        · simp only [h0, ↓reduceIte]
          by_cases hr : R w x
          · simp only [hr, (hf x w).mpr hr, ↓reduceIte]
          · simp only [hr, mt (hf x w).mp hr, ↓reduceIte]
        · simp only [h0, ↓reduceIte]
  · uc_norm [strip]

/-- **Unconditional `0`-error concrete witness indistinguishability (WI) for `fzkMembership R`:**
over arbitrary `{Resource : Type*}` and `Within`, every adversary `A`, every static corruption set
`C`, and every validity-preserving witness transformation `f`, `mapWitnessEnv f Z` and `Z` are
indistinguishable with error `0`. When `0 ∈ C`, `corruptRouter` discards `queryParty 0 (.prove x w)`
for every protocol, so the separation is non-trivial when prover `0` is honest (`0 ∉ C`). -/
theorem fzkMembership_witnessIndistinguishable_indistinguishableWithin {W X AdvQ AdvR : Type}
    {Resource : Type*} (R : W → X → Prop) (f : X → W → W)
    (hf : ∀ x w, R (f x w) x ↔ R w x)
    (A : FzkMembershipAdversary X W AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (fzkMembership R).toProtocol A C (mapWitnessEnv f Z) κ z).eval)
      (fun Z κ => (exec (fzkMembership R).toProtocol A C Z κ z).eval)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => by
    dsimp only
    rw [exec_fzkMembership_mapWitnessEnv_eq R f hf A C Z κ z, Game.advantage_self]

/-! ### Unconditional `0`-error concrete ideal soundness for `fzkMembership` -/

/-- Whether an optional verifier reply accepts a statement outside the language of `R`. -/
@[expose] noncomputable def isUnsoundZKReply {W X : Type} (R : W → X → Prop)
    (out : Option (ZKOutput X)) : Bool :=
  match out with
  | some (.verified x) =>
    letI := Classical.propDecidable
    decide (¬ ∃ w, R w x)
  | none => false

/-- Sticky `StateT Bool` monitor over `Z` observing every party-`1` reply (both `.query` and
`.prove`) and latching `true` whenever `isUnsoundZKReply R out = true`. -/
@[expose] noncomputable def monitorVerifierSoundness {W X AdvQ AdvR α : Type} (R : W → X → Prop)
    (comp : ProbOracleComp (execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) α) :
    ProbOracleComp (execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) (α × Bool) :=
  (OracleComp.interpret
    (m := StateT Bool (ProbOracleComp (execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)))
    (OracleComp.sumHandler
      (fun k => StateT.lift (OracleComp.query
        (spec := probOracleSpec (execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)) (.inl k)))
      fun
        | .inl (i, inp) => do
          let out ← StateT.lift (ProbOracleComp.query
            (spec := execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) (.inl (i, inp)))
          if i = 1 then
            modify fun bad => bad || isUnsoundZKReply R out
          return out
        | .inr a =>
          StateT.lift (ProbOracleComp.query
            (spec := execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) (.inr a)))
    comp).run false

/-- Concrete UC soundness harness for 2-party `ZKInput`/`ZKOutput` protocols: executes `Z κ z`
under a sticky monitor observing every `.inl (1, _)` reply (both `.query` and `.prove`), then
issues a trailing `queryParty 1 .query`. Outputs `true` iff any observed party-`1` reply is
`some (.verified x)` for a false statement (`¬ ∃ w, R w x`); when `1 ∈ C`, `corruptRouter`
returns `none` on every party-`1` call so the output is `false`. -/
@[expose] noncomputable def zkSoundnessProgram {W X AdvQ AdvR : Type} (R : W → X → Prop)
    (Z : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    ProbOracleComp (execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) Bool := do
  let (_, bad) ← monitorVerifierSoundness R (Z κ z)
  let out ← queryParty (1 : Fin 2) .query
  return bad || isUnsoundZKReply R out

/-- Concrete UC soundness game for an arbitrary `ZKInput`/`ZKOutput` protocol `π`, adversary `A`,
static corruption set `C`, and auxiliary input `z`. -/
@[expose] noncomputable def zkSoundnessGame {W X NetQ NetR AdvQ AdvR : Type}
    (π : Protocol 2 (ZKInput X W) (ZKOutput X) NetQ NetR) (R : W → X → Prop)
    (A : ExecAdversary 2 (ZKInput X W) (ZKOutput X) NetQ NetR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) (κ : ℕ) : Game :=
  ((execMachine π A κ C).run (zkSoundnessProgram R Z κ z)).eval

/-- Every execution of `(fzkMembership R).toProtocol` starting from an initial state preserves the
language-membership soundness invariant `∀ x, s.stmt = some x → ∃ w, R w x`. -/
theorem execMachine_fzkMembership_mem_support_sound {W X AdvQ AdvR α : Type}
    (R : W → X → Prop) (A : FzkMembershipAdversary X W AdvQ AdvR) (κ : ℕ)
    (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) α)
    {st₀ : (execMachine (fzkMembership R).toProtocol A κ C).State}
    (hst₀ : st₀ ∈ (execMachine (fzkMembership R).toProtocol A κ C).init.eval.support)
    {a : α} {st₁ : (execMachine (fzkMembership R).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fzkMembership R).toProtocol A κ C).runFrom prog st₀)).support) :
    ∀ x, st₁.2.stmt = some x → ∃ w, R w x := by
  have hinit : ∀ x, st₀.2.stmt = some x → ∃ w, R w x := by
    have hP := (mem_support_execMachine_init hst₀).2
    supp_cases hP [IdealFunctionality.toProtocol, fzkMembership] with hP
    rw [hP]
    intro x hx'
    cases hx'
  exact execMachine_invariant_of_mem_support_runFrom (fzkMembership R).toProtocol A κ C
    (fun s s' => (∀ x, s.stmt = some x → ∃ w, R w x) → ∀ x, s'.stmt = some x → ∃ w, R w x)
    (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h))
    (fun q₀ s₀ r₀ hr₀ hs =>
      fzkMembership_soundness_invariant R κ C q₀ s₀ hs (by
        dsimp only [IdealFunctionality.toProtocol] at hr₀
        exact hr₀))
    prog st₀ hx hinit

private theorem fzkMembership_queryParty1_sound {W X AdvQ AdvR : Type}
    (R : W → X → Prop) (A : FzkMembershipAdversary X W AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    (inp : ZKInput X W) {st st' : (execMachine (fzkMembership R).toProtocol A κ C).State}
    (hsound : ∀ x, st.2.stmt = some x → ∃ w, R w x) {out : Option (ZKOutput X)}
    (hout : (out, st') ∈ (Machine.closeEval
      (((execMachine (fzkMembership R).toProtocol A κ C).handle (.inl (1, inp))).run st)).support) :
    isUnsoundZKReply R out = false := by
  rcases st with ⟨stA, stF⟩
  by_cases h1 : (1 : Fin 2) ∈ C
  · replace hout := Eq.mp (congrArg (fun d => (out, st') ∈ PMF.support d)
      (closeEval_execMachine_ideal_inl_of_mem (fzkMembership R) A κ h1 inp (stA, stF))) hout
    supp_cases hout
    rfl
  · replace hout := Eq.mp (congrArg (fun d => (out, st') ∈ PMF.support d)
      (closeEval_execMachine_ideal_inl_of_notMem (fzkMembership R) A κ h1 inp (stA, stF))) hout
    dsimp only [fzkMembership, StateT.run] at hout
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hout
    cases inp with
    | prove _ _ =>
      simp only [ProbComp.eval_pure, PMF.pure_map] at hout
      supp_cases hout
      rfl
    | query =>
      cases hdel : stF.delivered
      · simp only [hdel, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map] at hout
        supp_cases hout
        rfl
      · simp only [hdel, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map] at hout
        supp_cases hout
        cases hstmt : stF.stmt with
        | none => rfl
        | some x =>
          exact @decide_eq_false _ (Classical.propDecidable _) (not_not.mpr (hsound x hstmt))

private theorem fzkMembership_step_sound {W X AdvQ AdvR : Type}
    (R : W → X → Prop) (A : FzkMembershipAdversary X W AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × ZKInput X W) ⊕ AdvQ)
    {st st' : (execMachine (fzkMembership R).toProtocol A κ C).State}
    (hsound : ∀ x, st.2.stmt = some x → ∃ w, R w x)
    {r : execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR q}
    (hmem : (r, st') ∈ (Machine.closeEval
      (((execMachine (fzkMembership R).toProtocol A κ C).handle q).run st)).support) :
    ∀ x, st'.2.stmt = some x → ∃ w, R w x :=
  execMachine_invariant_of_mem_support_runFrom (fzkMembership R).toProtocol A κ C
    (fun s s' => (∀ x, s.stmt = some x → ∃ w, R w x) → ∀ x, s'.stmt = some x → ∃ w, R w x)
    (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h))
    (fun q₀ s₀ r₀ hr₀ hs => fzkMembership_soundness_invariant R κ C q₀ s₀ hs hr₀)
    (ProbOracleComp.query q) st (by simpa [Machine.runFrom_query] using hmem) hsound

private theorem fzkMembership_monitor_run_sound {W X AdvQ AdvR α : Type}
    (R : W → X → Prop) (A : FzkMembershipAdversary X W AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    (comp : ProbOracleComp (execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) α)
    {st : (execMachine (fzkMembership R).toProtocol A κ C).State}
    (hsound : ∀ x, st.2.stmt = some x → ∃ w, R w x) {a : α} {bad : Bool}
    {st' : (execMachine (fzkMembership R).toProtocol A κ C).State}
    (hmem : ((a, bad), st') ∈ (Machine.closeEval
      ((execMachine (fzkMembership R).toProtocol A κ C).runFrom
        (monitorVerifierSoundness R comp) st)).support) :
    bad = false ∧ ∀ x, st'.2.stmt = some x → ∃ w, R w x := by
  induction comp generalizing st a bad st' with
  | pure v =>
    simp only [monitorVerifierSoundness, OracleComp.interpret, PFunctor.FreeM.liftM,
      StateT.run_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact ⟨hmem.1.2, hmem.2 ▸ hsound⟩
  | liftBind q k ih =>
    rcases q with u | q
    · dsimp only [monitorVerifierSoundness, OracleComp.interpret, PFunctor.FreeM.liftM,
        OracleComp.sumHandler] at hmem
      supp_cases hmem [StateT.run_bind, StateT.run_lift, Machine.runFrom_bind,
        Machine.runFrom_pure, Machine.closeEval_bind, Machine.closeEval_pure]
        with ⟨⟨⟨r, midFlag⟩, stMid⟩, ⟨⟨r', stQ⟩, hcoin, ⟨⟨rfl, rfl⟩, rfl⟩⟩, hrest⟩
      rw [Machine.runFrom_query_inl] at hcoin
      supp_cases hcoin [Machine.closeEval_map, Machine.closeEval_sample]
      exact ih r' hsound hrest
    · dsimp only [monitorVerifierSoundness, OracleComp.interpret, PFunctor.FreeM.liftM,
        OracleComp.sumHandler] at hmem
      supp_cases hmem [StateT.run_bind, Machine.runFrom_bind, Machine.closeEval_bind]
        with ⟨⟨⟨r, midFlag⟩, stMid⟩, hstep, hrest⟩
      have hmid : midFlag = false ∧ ∀ x, stMid.2.stmt = some x → ∃ w, R w x := by
        rcases q with ⟨i, inp⟩ | aq
        · by_cases hi : i = 1
          · subst hi
            supp_cases hstep [StateT.run_bind, StateT.run_lift, StateT.run_pure, StateT.run_modify,
              Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
              Machine.closeEval_bind, Machine.closeEval_pure]
              with ⟨⟨⟨out, fl⟩, stQ⟩, ⟨⟨out', stQ'⟩, hq, ⟨⟨rfl, rfl⟩, rfl⟩⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩
            exact ⟨fzkMembership_queryParty1_sound R A κ C inp hsound hq,
              fzkMembership_step_sound R A κ C (.inl (1, inp)) hsound hq⟩
          · supp_cases hstep [hi, StateT.run_bind, StateT.run_lift, StateT.run_pure,
              Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
              Machine.closeEval_bind, Machine.closeEval_pure]
              with ⟨⟨⟨out, fl⟩, stQ⟩, ⟨⟨out', stQ'⟩, hq, ⟨⟨rfl, rfl⟩, rfl⟩⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩
            exact ⟨rfl, fzkMembership_step_sound R A κ C (.inl (i, inp)) hsound hq⟩
        · supp_cases hstep [StateT.run_lift, Machine.runFrom_bind, Machine.runFrom_query,
            Machine.runFrom_pure, Machine.closeEval_bind, Machine.closeEval_pure]
            with ⟨⟨out, stQ⟩, hq, ⟨⟨rfl, rfl⟩, rfl⟩⟩
          exact ⟨rfl, fzkMembership_step_sound R A κ C (.inr aq) hsound hq⟩
      obtain ⟨rfl, hsoundMid⟩ := hmid
      exact ih r hsoundMid hrest

/-- Every supported output of `zkSoundnessGame` against `fzkMembership R` is `false`. -/
theorem fzkMembership_soundnessProgram_support_false {W X AdvQ AdvR : Type}
    (R : W → X → Prop) (A : FzkMembershipAdversary X W AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) (κ : ℕ) {b : Bool}
    (hb : b ∈ (zkSoundnessGame (fzkMembership R).toProtocol R A C z Z κ).support) :
    b = false := by
  change b ∈ (Machine.closeEval ((execMachine _ A κ C).link _)).support at hb
  supp_cases hb [Machine.link, Machine.closeEval_bind, Machine.closeEval_map,
    Machine.closeEval_sample, zkSoundnessProgram, Machine.runFrom_bind]
    with ⟨st₀, hst₀, ⟨b', stFin⟩, ⟨⟨⟨_, bad⟩, st₁⟩, hrunZ, ⟨out, st₂⟩, hpoll, hafter⟩, rfl⟩
  have hsound₀ : ∀ x, st₀.2.stmt = some x → ∃ w, R w x := by
    have hP := (mem_support_execMachine_init hst₀).2
    supp_cases hP [IdealFunctionality.toProtocol, fzkMembership] with hP
    rw [hP]
    intro x hx
    cases hx
  obtain ⟨rfl, hsound₁⟩ := fzkMembership_monitor_run_sound R A κ C (Z κ z) hsound₀ hrunZ
  rw [queryParty, Machine.runFrom_query] at hpoll
  have hrep := fzkMembership_queryParty1_sound R A κ C .query hsound₁ hpoll
  supp_cases hafter [Machine.runFrom_pure, Machine.closeEval_pure]
  simp only [Bool.false_or, hrep]

/-- **Unconditional `0`-error concrete ideal soundness for `fzkMembership R`:** over arbitrary
adversaries `A`, static corruption sets `C`, auxiliary inputs `z`, `{Resource : Type*}`, and
`Within`, honest verifier `1` never accepts a statement outside `∃ w, R w x`. (This claim is about
an honest verifier `1 ∉ C`: when `1 ∈ C`, `corruptRouter` blocks `queryParty 1 .query` with `none`,
so `zkSoundnessGame` trivially outputs `false`.) -/
theorem fzkMembership_soundness_succWithin {W X AdvQ AdvR : Type} {Resource : Type*}
    (R : W → X → Prop) (A : FzkMembershipAdversary X W AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR → Prop) :
    Game.SuccWithin (zkSoundnessGame (fzkMembership R).toProtocol R A C z) Within
      (fun _ _ => 0) := by
  intro κ _ Z _
  have hzero : (zkSoundnessGame (fzkMembership R).toProtocol R A C z Z κ) true = 0 :=
    (PMF.apply_eq_zero_iff _ true).mpr fun hmem =>
      Bool.false_ne_true
        (fzkMembership_soundnessProgram_support_false R A C z Z κ hmem).symm
  simp only [Game.succProbability, hzero, ENNReal.toNNReal_zero, le_refl]

end Cslib.Crypto.Protocols.UC
