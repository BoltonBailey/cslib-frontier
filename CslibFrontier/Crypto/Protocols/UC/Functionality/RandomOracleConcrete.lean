/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Game.Order
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security for the UC Local Random Oracle (`fro` / `froDyadic`)

This module gives **original library characterizations** (no cited theorem) over `Game.SuccWithin`
and distribution equality for `fro` and `froDyadic`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/RandomOracle.lean`), instantiated in the
**statistical, unbounded-local-computation, call-bounded UC port model**
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`; `Protocol.PolyBounded`,
`Adversary.PolyBounded`, and `Environment.PolyBounded` count oracle and private-coin calls only,
with unbounded local computation and no running-time guarantees, `#6043`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.roFreshListGame`: fresh-query list-hit guessing game over
  `froDyadic`.
* `Cslib.Crypto.Protocols.UC.ROQueriesAvoid`: query predicate forbidding dummy-adversary queries to
  a target `qStar`.
* `Cslib.Crypto.Protocols.UC.roDomainSepGame`: unguarded domain-separated challenge game where the
  environment and dummy adversary never touch the challenge query.
* `Cslib.Crypto.Protocols.UC.ROAdaptiveAdv`, `Cslib.Crypto.Protocols.UC.roAdaptiveLoop`, and
  `Cslib.Crypto.Protocols.UC.roAdaptiveListGame`: `Q`-round adaptive fresh-query list-guessing
  experiment.
* `Cslib.Crypto.Protocols.UC.roFixedZeroGuessAdv` and
  `Cslib.Crypto.Protocols.UC.roRepeatCheatAdv`: sharpness witnesses achieving exact probability
  `(2 ^ bits κ)⁻¹` on fresh `1`-element list guessing (`roFreshListGame`) and `1` on unguarded
  repeat queries at an honest party (`roDomainSepGame`, combined with `Game.SuccWithin.not_of_lt`).

## Main results

* `Cslib.Crypto.Protocols.UC.froDyadic_freshList_succWithin`: fresh-query list-hit bound
  `L / 2 ^ bits κ` over arbitrary `{Resource : Type*}` and `Within` in `Game.SuccWithin`.
* `Cslib.Crypto.Protocols.UC.froDyadic_domainSep_succWithin`: unguarded `(2 ^ bits κ)⁻¹` bound
  against arbitrary `{Resource : Type*}` and `i₀ : Fin n` when all party and backdoor queries
  avoid `qStar` (`ROQueriesAvoid`).
* `Cslib.Crypto.Protocols.UC.froDyadic_adaptiveList_succWithin`: adaptive `Q`-round bound
  `(Q * L) / 2 ^ bits κ` in `Game.SuccWithin` over arbitrary `{Resource : Type*}`.
* `Cslib.Crypto.Protocols.UC.exec_fro_repeat_eq`: for any `ExecAdversary` and any `i₀ : Fin n`,
  two consecutive queries at `i₀` to the same key yield the same distribution as one query
  duplicated.
* `Cslib.Crypto.Protocols.UC.succProbability_roFixedZeroGuessAdv_eq` and
  `Cslib.Crypto.Protocols.UC.succProbability_roRepeatCheatAdv_eq_one`: exact sharpness probabilities
  matching `Game.SuccWithin.not_of_lt`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: cited solely for contrast with global random-oracle setups; `fro` and
  `froDyadic` model local, session-scoped ideal random oracles, and the concrete characterizations
  in this file are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped ENNReal NNReal

/-! ### Helper probability and invariant lemmas -/

private theorem eval_froDyadic_fresh_mem_list_le {Query : Type} [BEq Query]
    (bits : ℕ → ℕ) (L : ℕ) (κ : ℕ) (q : Query) (keys : List ℕ)
    {s : RandomOracleState Query ℕ} (hsec : s.secParam = κ) (hmiss : s.cache.lookup q = none) :
    ((ProbComp.eval (((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q).run s).bind
        fun v => pure (decide (v.1 ∈ keys.take L)))) true).toNNReal ≤
      (L : ℝ≥0) / (2 : ℝ≥0) ^ bits κ := by
  have htot :
      ((dyadicSample bits κ).eval.bind fun v =>
          (pure (decide (v ∈ keys.take L)) : ProbComp Bool).eval) true ≤
        (L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ bits κ)⁻¹ := by
    have houter := toOuterMeasure_dyadicSample_mem_list_le bits κ (keys.take L)
    rw [PMF.toOuterMeasure_apply] at houter
    refine ((tsum_le_tsum fun v => by
      by_cases hv : v ∈ keys.take L <;> simp [Set.indicator, hv]).trans houter).trans ?_
    gcongr
    exact Nat.cast_le.mpr (List.length_take_le L keys)
  simp only [PFunctor.FreeM.bind_eq_bind, evalRandomOracle, StateT.run, hsec,
    memoize_of_none _ _ _ hmiss, bind_assoc, pure_bind, ProbComp.eval_bind]
  ennreal_to_nnreal [ProbComp.eval_pure, ← div_eq_mul_inv] using htot

private theorem eval_dyadicSample_zero_apply (bits : ℕ → ℕ) (κ : ℕ) :
    ((dyadicSample bits κ).eval 0).toNNReal = ((2 : ℝ≥0) ^ bits κ)⁻¹ := by
  have h := eval_dyadicSample_apply bits κ 0
  simp only [Nat.two_pow_pos, ↓reduceIte] at h
  ennreal_to_nnreal using h

private theorem evalRandomOracle_some_mem {Query Value : Type} [BEq Query]
    {sample : ℕ → Query → ProbComp Value} {q : Query} {s : RandomOracleState Query Value}
    {r : Option Value × RandomOracleState Query Value}
    (hr : r ∈ (((evalRandomOracle sample q).run s >>= fun p =>
      pure (some p.1, p.2)).eval).support) :
    ∃ v, (v, r.2) ∈ ((evalRandomOracle sample q).run s).eval.support := by
  supp_cases hr with ⟨⟨v, _⟩, hp, rfl⟩
  exact ⟨v, hp⟩

private theorem mem_support_execMachine_fro_secParam {n : ℕ} {Query Value AdvQ AdvR α : Type}
    [BEq Query] [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value)
    (A : ExecAdversary n Query Value Query Value AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n Query Value AdvQ AdvR) α)
    {st₀ : (execMachine (fro n sample).toProtocol A κ C).State} (hsec : st₀.2.secParam = κ)
    {x : α × (execMachine (fro n sample).toProtocol A κ C).State}
    (hx : x ∈ (Machine.closeEval
      ((execMachine (fro n sample).toProtocol A κ C).runFrom prog st₀)).support) :
    x.2.2.secParam = κ :=
  execMachine_ideal_invariant_of_mem_support_runFrom (fro n sample) A κ C (fun _ => True)
    (fun s => s.secParam = κ)
    (fun _ q s _ _ hs _ hr =>
      let ⟨_, hv⟩ := evalRandomOracle_some_mem hr
      (evalRandomOracle_secParam_eq sample q s hv).trans hs)
    (fun _ q s _ hs _ hr =>
      let ⟨_, hv⟩ := evalRandomOracle_some_mem hr
      (evalRandomOracle_secParam_eq sample q s hv).trans hs)
    (fun q s hs _ hr => (evalRandomOracle_secParam_eq sample q s hr).trans hs)
    prog (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) prog) hsec hx

/-! ### Fresh list-hit UC game -/

/-- Fresh-query list-guessing UC game over `froDyadic`: runs `adv κ z` against
`(froDyadic n Query bits, A, C)` to obtain `(q, keys)`, requires `q` not to appear in the
oracle cache (`s.cache.lookup q = none`), evaluates `froDyadic` at `q`, and accepts iff the output
lies in `keys.take L`. -/
@[expose] noncomputable def roFreshListGame {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    {AdvQ AdvR : Type} (bits : ℕ → ℕ)
    (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR) (C : Finset (Fin n)) (z : List Bool) (L : ℕ)
    (adv : ℕ → List Bool → ProbOracleComp (execSpec n Query ℕ AdvQ AdvR) (Query × List ℕ))
    (κ : ℕ) : Game :=
  let M := execMachine (froDyadic n Query bits).toProtocol A κ C
  (Machine.closeProgram do
    let s₀ ← ProbOracleComp.sample M.init
    let ((q, keys), st₁) ← M.runFrom (adv κ z) s₀
    match st₁.2.cache.lookup q with
    | some _ => return false
    | none =>
      let (v, _) ← ProbOracleComp.sample
        ((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q).run st₁.2)
      return decide (v ∈ keys.take L)).eval

/-- Any fresh-query list predictor outputting candidate values hits a fresh `froDyadic` output with
probability at most `L / 2 ^ bits κ` in `Game.SuccWithin`, uniformly over arbitrary
`{Resource : Type*}` and `Within`. -/
theorem froDyadic_freshList_succWithin {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    {AdvQ AdvR : Type} {Resource : Type*} (bits : ℕ → ℕ)
    (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR) (C : Finset (Fin n)) (z : List Bool) (L : ℕ)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (execSpec n Query ℕ AdvQ AdvR) (Query × List ℕ)) → Prop) :
    Game.SuccWithin (roFreshListGame Query bits A C z L) Within
      (fun κ _ => (L : ℝ≥0) / (2 : ℝ≥0) ^ bits κ) := by
  intro κ _ adv _
  let F := froDyadic n Query bits
  let M := execMachine F.toProtocol A κ C
  let stage1 : ProbComp ((Query × List ℕ) × M.State) := Machine.closeProgram do
    let s₀ ← ProbOracleComp.sample M.init
    M.runFrom (adv κ z) s₀
  let stage2 : ((Query × List ℕ) × M.State) → Game := fun x =>
    match x.2.2.cache.lookup x.1.1 with
    | some _ => PMF.pure false
    | none =>
      ProbComp.eval (((evalRandomOracle (fun κ' _ => dyadicSample bits κ') x.1.1).run x.2.2).bind
        fun v => pure (decide (v.1 ∈ x.1.2.take L)))
  have hgame : roFreshListGame Query bits A C z L adv κ = stage1.eval.bind stage2 := by
    uc_norm [roFreshListGame, stage1]
    refine congrArg _ (funext fun s₀ => congrArg _ (funext fun ⟨⟨q, keys⟩, st₁⟩ => ?_))
    cases hlu : st₁.2.cache.lookup q <;>
      uc_norm [stage2, hlu, PFunctor.FreeM.bind_eq_bind]
  rw [hgame]
  refine Game.succProbability_bind_le_of_support stage1.eval stage2 fun x hx => ?_
  rcases x with ⟨⟨q, keys⟩, st₁⟩
  have hsec : st₁.2.secParam = κ := by
    supp_cases hx [stage1, Machine.closeProgram_bind, Machine.closeProgram_sample] with
      ⟨st₀, hs₀, hx'⟩
    exact mem_support_execMachine_fro_secParam _ A κ C (adv κ z)
      (congrArg RandomOracleState.secParam (mem_support_execMachine_ideal_init_of_pure rfl hs₀)) hx'
  dsimp only [stage2]
  cases hmiss : st₁.2.cache.lookup q with
  | some _ => simp [Game.succProbability]
  | none =>
    exact eval_froDyadic_fresh_mem_list_le bits L κ q keys hsec hmiss

/-! ### Domain-separated (unguarded) UC unpredictability -/

/-- Query predicate ensuring a program on the dummy-adversary execution interface of `fro` never
touches `qStar` through any party port or routed backdoor query. -/
@[expose] def ROQueriesAvoid {n : ℕ} {Query Value α : Type} (qStar : Query)
    (prog : ProbOracleComp
      (execSpec n Query Value (RoutedNetQ n Query Query) (RoutedNetR Value Value)) α) :
    Prop :=
  OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun
    (q : (Fin n × Query) ⊕ RoutedNetQ n Query Query) => match q with
      | Sum.inl ⟨_, q'⟩ => q' ≠ qStar
      | Sum.inr (Sum.inl ⟨_, q'⟩) => q' ≠ qStar
      | Sum.inr (Sum.inr q') => q' ≠ qStar) prog

private theorem evalRandomOracle_lookup_none_of_ne {Query Value : Type} [BEq Query]
    [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value) {q' qStar : Query} (hne : q' ≠ qStar)
    {s₀ : RandomOracleState Query Value} (hm₀ : s₀.cache.lookup qStar = none)
    {v : Value} {s₁ : RandomOracleState Query Value}
    (hr : (v, s₁) ∈ ((evalRandomOracle sample q').run s₀).eval.support) :
    s₁.cache.lookup qStar = none := by
  supp_cases hr [eval_evalRandomOracle] with ⟨⟨v', c'⟩, hc', -, rfl⟩
  cases hc : s₀.cache.lookup q' with
  | some _ =>
    supp_cases hc' [memoize_of_some _ _ _ _ hc]
    exact hm₀
  | none =>
    supp_cases hc' [memoize_of_none _ _ _ hc]
    dsimp only [List.lookup]
    by_cases hqq : qStar == q'
    · exact absurd (beq_iff_eq.mp hqq).symm hne
    · simp [hqq, hm₀]

/-- Unguarded domain-separated challenge game: `adv` predicts a value `y : ℕ`, party `i₀`
queries `froDyadic` at `qStar`, and the game succeeds iff the response equals `y` (when `i₀ ∈ C`,
`corruptRouter` blocks `queryParty i₀` with `none`, so the experiment outputs `false`). -/
@[expose] noncomputable def roDomainSepGame {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    (bits : ℕ → ℕ) (C : Finset (Fin n)) (i₀ : Fin n) (qStar : Query) (z : List Bool)
    (adv : ℕ → List Bool → ProbOracleComp
      (execSpec n Query ℕ (RoutedNetQ n Query Query) (RoutedNetR ℕ ℕ)) ℕ)
    (κ : ℕ) : Game :=
  (exec (froDyadic n Query bits).toProtocol (dummyAdversary n _ _) C
    (fun κ' z' => do
      let y ← adv κ' z'
      let v? ← queryParty i₀ qStar
      return decide (v? = some y))
    κ z).eval

/-- Any predictor whose queries never touch `qStar` (`ROQueriesAvoid qStar`) wins `roDomainSepGame`
against `froDyadic` with probability at most `(2 ^ bits κ)⁻¹` over arbitrary `{Resource : Type*}`,
`i₀ : Fin n`, and `Within` that implies `ROQueriesAvoid qStar`. -/
theorem froDyadic_domainSep_succWithin {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    {Resource : Type*} (bits : ℕ → ℕ) (C : Finset (Fin n)) (i₀ : Fin n)
    (qStar : Query) (z : List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp
        (execSpec n Query ℕ (RoutedNetQ n Query Query) (RoutedNetR ℕ ℕ)) ℕ) → Prop)
    (havoid : ∀ κ r adv, Within κ r adv → ROQueriesAvoid qStar (adv κ z)) :
    Game.SuccWithin (roDomainSepGame Query bits C i₀ qStar z) Within
      (fun κ _ => ((2 : ℝ≥0) ^ bits κ)⁻¹) := by
  intro κ r adv hW
  let R := corruptRouter C ((froDyadic n Query bits).toProtocol κ C)
  let initS : R.State := ({ secParam := κ, cache := [] } : RandomOracleState Query ℕ)
  let stage1 : ProbComp (ℕ × R.State) := Machine.closeProgram (R.runFrom (adv κ z) initS)
  have hexp :
      roDomainSepGame Query bits C i₀ qStar z adv κ =
        ProbComp.eval (stage1 >>= fun ⟨y, s⟩ =>
          Machine.closeProgram (Prod.fst <$> R.runFrom
            (queryParty i₀ qStar >>= fun v? => pure (decide (v? = some y))) s)) := by
    rw [roDomainSepGame, exec_dummyAdversary, Machine.run, Machine.link]
    uc_norm [show (corruptRouter C ((froDyadic n Query bits).toProtocol κ C)).init = pure initS
      from rfl, stage1]
  by_cases hi₀ : i₀ ∈ C
  · refine (Game.succProbability_eq_zero_iff.mpr ?_).le.trans bot_le
    rw [hexp]
    uc_norm [R, queryParty, corruptRouter_handle_inl_of_mem C _ hi₀, reduceCtorEq, decide_false]
    exact PMF.bind_const _ _
  · let stage2 : (ℕ × R.State) → Game := fun ⟨y, s⟩ =>
      ProbComp.eval (((evalRandomOracle (fun κ' _ => dyadicSample bits κ') qStar).run s) >>=
        fun v => pure (decide (some v.1 = some y)))
    have hgame : roDomainSepGame Query bits C i₀ qStar z adv κ = stage1.eval.bind stage2 := by
      rw [hexp]
      uc_norm [R, queryParty, corruptRouter_handle_inl_of_notMem C _ hi₀,
        IdealFunctionality.toProtocol, froDyadic, fro, stage1, stage2]
      uc_norm [StateT.run]
    rw [hgame]
    refine Game.succProbability_bind_le_of_support stage1.eval stage2 fun ⟨y, s⟩ hx => ?_
    have hstep {q' : Query} {t : RandomOracleState Query ℕ} (hq : q' ≠ qStar)
        (ht : t.cache.lookup qStar = none ∧ t.secParam = κ)
        {p : ℕ × RandomOracleState Query ℕ}
        (hp : p ∈ ((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q').run t).eval.support) :
        p.2.cache.lookup qStar = none ∧ p.2.secParam = κ :=
      ⟨evalRandomOracle_lookup_none_of_ne _ hq ht.1 hp,
        (evalRandomOracle_secParam_eq _ q' t hp).trans ht.2⟩
    have hinv : s.cache.lookup qStar = none ∧ s.secParam = κ :=
      corruptRouter_ideal_invariant_of_mem_support_runFrom (froDyadic n Query bits) κ C
        (fun q : (Fin n × Query) ⊕ RoutedNetQ n Query Query => match q with
          | Sum.inl ⟨_, q'⟩ | Sum.inr (Sum.inl ⟨_, q'⟩) | Sum.inr (Sum.inr q') => q' ≠ qStar)
        (fun t => t.cache.lookup qStar = none ∧ t.secParam = κ)
        (fun _ _ _ hq _ ht _ hr => (evalRandomOracle_some_mem hr).elim fun _ hv => hstep hq ht hv)
        (fun _ _ _ hq _ ht _ hr => (evalRandomOracle_some_mem hr).elim fun _ hv => hstep hq ht hv)
        (fun _ _ hq ht _ hr => hstep hq ht hr)
        (adv κ z) (havoid κ r adv hW) ⟨rfl, rfl⟩ hx
    simpa only [stage2, Nat.cast_one, one_div, Option.some.injEq, List.take_succ_cons,
      List.take_zero, List.mem_singleton, PFunctor.FreeM.bind_eq_bind] using
      eval_froDyadic_fresh_mem_list_le bits 1 κ qStar [y] hinv.2 hinv.1

/-! ### Adaptive multi-query fresh list-hit bound -/

/-- Adaptive multi-round oracle predictor with carried internal state `State`. -/
structure ROAdaptiveAdv (n : ℕ) (Query AdvQ AdvR : Type) : Type 1 where
  /-- Internal predictor state type. -/
  State : Type
  /-- Initial state as a function of security parameter and auxiliary input. -/
  init : ℕ → List Bool → State
  /-- One adaptive interaction step returning either `none` (halt) or `(nextState, q, keys)`. -/
  step : ℕ → List Bool → State →
    ProbOracleComp (execSpec n Query ℕ AdvQ AdvR) (Option (State × Query × List ℕ))

/-- Recursive `k`-step adaptive loop over `froDyadic`. -/
@[expose] noncomputable def roAdaptiveLoop {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    {AdvQ AdvR : Type} (bits : ℕ → ℕ)
    (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR) (C : Finset (Fin n)) (z : List Bool)
    (L κ : ℕ) (adv : ROAdaptiveAdv n Query AdvQ AdvR) :
    ℕ → adv.State → (execMachine (froDyadic n Query bits).toProtocol A κ C).State → Game
  | 0, _, _ => PMF.pure false
  | k + 1, stAdv, stM =>
    ((Machine.closeProgram
        ((execMachine (froDyadic n Query bits).toProtocol A κ C).runFrom
          (adv.step κ z stAdv) stM)).eval).bind fun ⟨res, stM₁⟩ =>
      match res with
      | none => PMF.pure false
      | some (stAdv', q, keys) =>
        match stM₁.2.cache.lookup q with
        | some _ => roAdaptiveLoop Query bits A C z L κ adv k stAdv' stM₁
        | none =>
          (((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q).run stM₁.2).eval).bind
            fun (v, sP') =>
              if v ∈ keys.take L then PMF.pure true
              else roAdaptiveLoop Query bits A C z L κ adv k stAdv' (stM₁.1, sP')

/-- Evaluated `Q`-round adaptive fresh list-guessing game against `froDyadic`. -/
@[expose] noncomputable def roAdaptiveListGame {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    {AdvQ AdvR : Type} (bits : ℕ → ℕ)
    (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR) (C : Finset (Fin n)) (z : List Bool)
    (Q L : ℕ) (adv : ROAdaptiveAdv n Query AdvQ AdvR) (κ : ℕ) : Game :=
  ((execMachine (froDyadic n Query bits).toProtocol A κ C).init.eval).bind fun st₀ =>
    roAdaptiveLoop Query bits A C z L κ adv Q (adv.init κ z) st₀

private theorem succProbability_roAdaptiveLoop_le {n : ℕ} (Query : Type) [BEq Query]
    [LawfulBEq Query] {AdvQ AdvR : Type} (bits : ℕ → ℕ)
    (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR) (C : Finset (Fin n)) (z : List Bool)
    (L κ : ℕ) (adv : ROAdaptiveAdv n Query AdvQ AdvR) :
    ∀ k stAdv stM, stM.2.secParam = κ →
      Game.succProbability (roAdaptiveLoop Query bits A C z L κ adv k stAdv stM) ≤
        ((k * L : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ bits κ
  | 0, _, _, _ => by simp [roAdaptiveLoop, Game.succProbability]
  | k + 1, stAdv, stM, hsec => by
    dsimp only [roAdaptiveLoop]
    refine Game.succProbability_bind_le_of_support _ _ fun ⟨res, stM₁⟩ hx => ?_
    have hsec₁ : stM₁.2.secParam = κ :=
      mem_support_execMachine_fro_secParam _ A κ C (adv.step κ z stAdv) hsec hx
    rcases res with _ | ⟨stAdv', q, keys⟩
    · simp [Game.succProbability]
    · dsimp only
      cases hmiss : stM₁.2.cache.lookup q with
      | some _ =>
        refine (succProbability_roAdaptiveLoop_le Query bits A C z L κ adv k stAdv' stM₁
          hsec₁).trans ?_
        gcongr
        exact Nat.le_succ k
      | none =>
        have hstep1 :
            Game.succProbability
              ((((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q).run stM₁.2).eval).bind
                fun p => PMF.pure (decide (p.1 ∈ keys.take L))) ≤
              (L : ℝ≥0) / (2 : ℝ≥0) ^ bits κ := by
          simpa only [Game.succProbability, ProbComp.eval_bind, ProbComp.eval_pure,
            PFunctor.FreeM.bind_eq_bind] using
            eval_froDyadic_fresh_mem_list_le bits L κ q keys hsec₁ hmiss
        have hsum := (Game.succProbability_bind_ite_pure_true_le
          (((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q).run stM₁.2).eval)
          (fun p => decide (p.1 ∈ keys.take L))
          (fun p => roAdaptiveLoop Query bits A C z L κ adv k stAdv' (stM₁.1, p.2))
          fun p hp _ => succProbability_roAdaptiveLoop_le Query bits A C z L κ adv k stAdv'
            (stM₁.1, p.2) ((evalRandomOracle_secParam_eq _ q stM₁.2 hp).trans hsec₁)).trans
          (add_le_add hstep1 le_rfl)
        simpa only [decide_eq_true_eq, Nat.add_mul, one_mul, Nat.cast_add, add_div, add_comm]
          using hsum

/-- Adaptive `Q`-round fresh list guessing against `froDyadic` succeeds with probability at most
`(Q * L) / 2 ^ bits κ` in `Game.SuccWithin`, uniformly over arbitrary `{Resource : Type*}` and
`Within`. -/
theorem froDyadic_adaptiveList_succWithin {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    {AdvQ AdvR : Type} {Resource : Type*} (bits : ℕ → ℕ)
    (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR) (C : Finset (Fin n)) (z : List Bool)
    (Q L : ℕ) (Within : ℕ → Resource → ROAdaptiveAdv n Query AdvQ AdvR → Prop) :
    Game.SuccWithin (roAdaptiveListGame Query bits A C z Q L) Within
      (fun κ _ => ((Q * L : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ bits κ) := by
  intro κ _ adv _
  refine Game.succProbability_bind_le_of_support _ _ fun st₀ hst₀ => ?_
  exact succProbability_roAdaptiveLoop_le Query bits A C z L κ adv Q (adv.init κ z) st₀
    (congrArg RandomOracleState.secParam (mem_support_execMachine_ideal_init_of_pure rfl hst₀))

/-! ### UC consistency invariance for `fro` -/

/-- Querying the same input `q` twice consecutively at any party `i₀` against any adversary
`A` yields the exact same UC execution distribution (for any post-processing `cont`) as querying `q`
once and passing `(v, v)` to `cont`. -/
theorem exec_fro_repeat_eq {n : ℕ} {Query Value AdvQ AdvR : Type} [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value)
    (A : ExecAdversary n Query Value Query Value AdvQ AdvR)
    (C : Finset (Fin n)) (i₀ : Fin n) (q : Query)
    (cont : Option Value × Option Value → ProbOracleComp (execSpec n Query Value AdvQ AdvR) Bool)
    (κ : ℕ) (z : List Bool) :
    exec (fro n sample).toProtocol A C
        (fun _ _ => do
          let v₁ ← queryParty i₀ q
          let v₂ ← queryParty i₀ q
          cont (v₁, v₂)) κ z =
      exec (fro n sample).toProtocol A C
        (fun _ _ => do
          let v ← queryParty i₀ q
          cont (v, v)) κ z := by
  uc_norm [exec, Machine.run, Machine.link]
  congr 1
  funext st₀
  by_cases hi₀ : i₀ ∈ C
  · uc_norm [execMachine_handle_inl_of_mem _ A κ C hi₀]
  · have hstep (st : (execMachine (fro n sample).toProtocol A κ C).State) :
        ((execMachine (fro n sample).toProtocol A κ C).handle (.inl (i₀, q))).run st =
          (fun p => (some p.1,
              ((st.1, p.2) : (execMachine (fro n sample).toProtocol A κ C).State))) <$>
            ProbOracleComp.sample ((evalRandomOracle sample q).run st.2) := by
      rw [execMachine_ideal_handle_inl_of_notMem (fro n sample) A κ C hi₀]
      uc_norm [fro, StateT.run_bind, StateT.run_pure, bind_pure_comp]
    uc_norm [hstep]
    have hrepBind := congrArg
      (fun prog => prog >>= fun p =>
        Prod.fst <$> Machine.closeProgram
          ((execMachine (fro n sample).toProtocol A κ C).runFrom
            (cont (some p.1.1, some p.1.2)) (st₀.1, p.2)))
      (evalRandomOracle_repeat sample q st₀.2)
    simp only [bind_assoc, pure_bind] at hrepBind
    exact (bind_congr fun a => by uc_norm [hstep]).trans hrepBind

/-! ### Matching sharpness witnesses (`(2 ^ bits κ)⁻¹` fresh, `1` unguarded repeat) -/

/-- Constant zero singleton-list predictor querying nothing (`0` queries). -/
@[expose] def roFixedZeroGuessAdv {n : ℕ} {Query AdvQ AdvR : Type} (q₀ : Query) :
    ℕ → List Bool → ProbOracleComp (execSpec n Query ℕ AdvQ AdvR) (Query × List ℕ) :=
  fun _ _ => pure (q₀, [0])

/-- `roFixedZeroGuessAdv` uses `0` oracle queries. -/
theorem roFixedZeroGuessAdv_queryBounded {n : ℕ} {Query AdvQ AdvR : Type} (q₀ : Query)
    (κ : ℕ) (z : List Bool) :
    (roFixedZeroGuessAdv (n := n) (AdvQ := AdvQ) (AdvR := AdvR) q₀ κ z).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `roFixedZeroGuessAdv` achieves exact success probability `(2 ^ bits κ)⁻¹` in
`roFreshListGame` at list bound `L = 1` (combine with `Game.SuccWithin.not_of_lt` to refute tighter
bounds). -/
theorem succProbability_roFixedZeroGuessAdv_eq {n : ℕ} (Query : Type) [BEq Query] [LawfulBEq Query]
    {AdvQ AdvR : Type} (bits : ℕ → ℕ)
    (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR) (C : Finset (Fin n)) (z : List Bool)
    (q₀ : Query) (κ : ℕ) :
    Game.succProbability
      (roFreshListGame Query bits A C z 1 (roFixedZeroGuessAdv q₀) κ) =
        ((2 : ℝ≥0) ^ bits κ)⁻¹ := by
  have hgame :
      roFreshListGame Query bits A C z 1 (roFixedZeroGuessAdv q₀) κ =
        ProbComp.eval ((dyadicSample bits κ).bind fun v => pure (decide (v = 0))) := by
    uc_norm [roFreshListGame, roFixedZeroGuessAdv, execMachine, Machine.comp, liftAdversary,
      Machine.liftRight, corruptRouter, IdealFunctionality.toProtocol, froDyadic, fro,
      List.lookup_nil, evalRandomOracle, StateT.run, memoize_nil,
      List.take_succ_cons, List.take_zero, List.mem_singleton, PFunctor.FreeM.bind_eq_bind]
    exact PMF.bind_const _ _
  rw [hgame]
  have happly : ProbComp.eval ((dyadicSample bits κ).bind fun v => pure (decide (v = 0))) true =
      (dyadicSample bits κ).eval 0 := by
    uc_norm [PFunctor.FreeM.bind_eq_bind]
    exact Cslib.Probability.PMF.bind_pure_decide_eq_apply_true' _ 0
  simpa only [Game.succProbability, happly] using eval_dyadicSample_zero_apply bits κ

/-- Single-query repeat adversary: queries `i₀` at `q₀` (`1` query) and echoes the response. -/
@[expose] def roRepeatCheatAdv {n : ℕ} {Query AdvQ AdvR : Type} (i₀ : Fin n) (q₀ : Query) :
    ℕ → List Bool → ProbOracleComp (execSpec n Query ℕ AdvQ AdvR) ℕ :=
  fun _ _ => do
    let v? ← queryParty i₀ q₀
    return v?.getD 0

/-- `roRepeatCheatAdv` uses at most `1` oracle query. -/
theorem roRepeatCheatAdv_queryBounded {n : ℕ} {Query AdvQ AdvR : Type} (i₀ : Fin n) (q₀ : Query)
    (κ : ℕ) (z : List Bool) :
    (roRepeatCheatAdv (n := n) (AdvQ := AdvQ) (AdvR := AdvR) i₀ q₀ κ z).IsQueryBounded 1 :=
  (OracleComp.IsCostBounded.query (spec := probOracleSpec _) _).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

/-- Without `ROQueriesAvoid q₀`, `roRepeatCheatAdv i₀ q₀` wins `roDomainSepGame` at any honest
party `i₀ ∉ C` with exact probability `1` (combine with `Game.SuccWithin.not_of_lt` to refute any
bound `< 1`). -/
theorem succProbability_roRepeatCheatAdv_eq_one {n : ℕ} (Query : Type) [BEq Query]
    [LawfulBEq Query] (bits : ℕ → ℕ) (C : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∉ C)
    (z : List Bool) (q₀ : Query) (κ : ℕ) :
    Game.succProbability
      (roDomainSepGame Query bits C i₀ q₀ z (roRepeatCheatAdv i₀ q₀) κ) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  have hrep :
      roDomainSepGame Query bits C i₀ q₀ z (roRepeatCheatAdv i₀ q₀) κ =
        (exec (froDyadic n Query bits).toProtocol (dummyAdversary n _ _) C
          (fun _ _ => do
            let v ← queryParty i₀ q₀
            pure (decide (v = some (v.getD 0)))) κ z).eval := by
    dsimp only [roDomainSepGame, roRepeatCheatAdv, froDyadic]
    simp only [bind_assoc, pure_bind]
    exact congrArg ProbComp.eval (exec_fro_repeat_eq (fun κ' _ => dyadicSample bits κ')
      (dummyAdversary n _ _) C i₀ q₀ (fun p => pure (decide (p.2 = some (p.1.getD 0)))) κ z)
  have hinit :
      (corruptRouter C ((froDyadic n Query bits).toProtocol κ C)).init =
        pure (({ secParam := κ, cache := [] } : RandomOracleState Query ℕ) :
          (corruptRouter C ((froDyadic n Query bits).toProtocol κ C)).State) := rfl
  rw [hrep, exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm [hinit, corruptRouter_handle_inl_of_notMem C _ hi₀]
  uc_norm [IdealFunctionality.toProtocol, froDyadic, fro]
  uc_norm [StateT.run, Option.getD_some, decide_true]
  exact PMF.bind_const _ _

end Cslib.Crypto.Protocols.UC
