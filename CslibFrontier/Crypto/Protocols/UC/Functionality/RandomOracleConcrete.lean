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
  have hrun :
      ((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q).run s) =
        dyadicSample bits κ >>= fun v => pure (v, { s with cache := (q, v) :: s.cache }) := by
    simp only [evalRandomOracle, StateT.run, hsec, memoize_of_none _ _ _ hmiss, bind_assoc,
      pure_bind]
  simp only [PFunctor.FreeM.bind_eq_bind]
  rw [hrun, bind_assoc, ProbComp.eval_bind]
  have hbound :
      ((dyadicSample bits κ).eval.bind fun v =>
          (pure (decide (v ∈ keys.take L)) : ProbComp Bool).eval) true ≤
        (keys.take L).length * ((2 : ℝ≥0∞) ^ bits κ)⁻¹ := by
    simp only [ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply]
    have houter := toOuterMeasure_dyadicSample_mem_list_le bits κ (keys.take L)
    rw [PMF.toOuterMeasure_apply] at houter
    refine (tsum_le_tsum fun v => ?_).trans houter
    by_cases hv : v ∈ keys.take L
    · simp [Set.indicator, hv]
    · simp [Set.indicator, hv]
  have htot :
      ((dyadicSample bits κ).eval.bind fun v =>
          (pure (decide (v ∈ keys.take L)) : ProbComp Bool).eval) true ≤
        (L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ bits κ)⁻¹ := by
    refine hbound.trans ?_
    gcongr
    exact Nat.cast_le.mpr (List.length_take_le L keys)
  ennreal_to_nnreal [pure_bind, ProbComp.eval_pure, ← div_eq_mul_inv] using htot

private theorem eval_dyadicSample_zero_apply (bits : ℕ → ℕ) (κ : ℕ) :
    ((dyadicSample bits κ).eval 0).toNNReal = ((2 : ℝ≥0) ^ bits κ)⁻¹ := by
  have h := eval_dyadicSample_apply bits κ 0
  have hpos : 0 < 2 ^ bits κ := Nat.two_pow_pos (bits κ)
  simp only [hpos, ↓reduceIte] at h
  ennreal_to_nnreal using h

private theorem fro_protocol_step_secParam {n : ℕ} {Query Value : Type} [BEq Query]
    [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value) (C : Finset (Fin n)) (κ : ℕ)
    {q₀ s r}
    (hr : r ∈ (Machine.closeEval ((((fro n sample).toProtocol κ C).handle q₀).run s)).support) :
    s.secParam = κ → r.2.secParam = κ := by
  rcases q₀ with ⟨_, inp₀⟩ | q₀
  · uc_norm [IdealFunctionality.toProtocol, fro] at hr
    uc_norm [StateT.run] at hr
    supp_cases hr with ⟨⟨_, _⟩, hv, rfl⟩
    exact fun h => (evalRandomOracle_secParam_eq sample inp₀ s hv).trans h
  · uc_norm [IdealFunctionality.toProtocol, fro] at hr
    uc_norm [StateT.run] at hr
    exact fun h => (evalRandomOracle_secParam_eq sample q₀ s hr).trans h

private theorem mem_support_corruptRouter_fro_secParam {n : ℕ} {Query Value α : Type}
    [BEq Query] [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value) (C : Finset (Fin n))
    (κ : ℕ)
    (prog : ProbOracleComp
      (protocolSpec n Query Value (RoutedNetQ n Query Query) (RoutedNetR Value Value)) α)
    {s₀ : (corruptRouter C ((fro n sample).toProtocol κ C)).State} (hsec : s₀.secParam = κ)
    {x : α × (corruptRouter C ((fro n sample).toProtocol κ C)).State}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fro n sample).toProtocol κ C)).runFrom prog s₀)).support) :
    x.2.secParam = κ :=
  corruptRouter_invariant_of_mem_support_runFrom C ((fro n sample).toProtocol κ C)
    (fun a b => a.secParam = κ → b.secParam = κ) (fun _ h => h) (fun h12 h23 h => h23 (h12 h))
    (fun _ _ _ hr => fro_protocol_step_secParam sample C κ hr) prog s₀ hx hsec

private theorem mem_support_execMachine_fro_secParam {n : ℕ} {Query Value AdvQ AdvR α : Type}
    [BEq Query] [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value)
    (A : ExecAdversary n Query Value Query Value AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n Query Value AdvQ AdvR) α)
    {st₀ : (execMachine (fro n sample).toProtocol A κ C).State} (hsec : st₀.2.secParam = κ)
    {x : α × (execMachine (fro n sample).toProtocol A κ C).State}
    (hx : x ∈ (Machine.closeEval
      ((execMachine (fro n sample).toProtocol A κ C).runFrom prog st₀)).support) :
    x.2.2.secParam = κ :=
  execMachine_invariant_of_mem_support_runFrom (fro n sample).toProtocol A κ C
    (fun a b => a.secParam = κ → b.secParam = κ) (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h))
    (fun _ _ _ hr => fro_protocol_step_secParam sample C κ hr) prog st₀ hx hsec

private theorem froDyadic_init_secParam {n : ℕ} {Query AdvQ AdvR : Type} [BEq Query]
    [LawfulBEq Query] (bits : ℕ → ℕ) (A : ExecAdversary n Query ℕ Query ℕ AdvQ AdvR)
    (C : Finset (Fin n)) (κ : ℕ)
    {st₀ : (execMachine (froDyadic n Query bits).toProtocol A κ C).State}
    (hst₀ : st₀ ∈ (execMachine (froDyadic n Query bits).toProtocol A κ C).init.eval.support) :
    st₀.2.secParam = κ := by
  have hP := (mem_support_execMachine_init hst₀).2
  supp_cases hP [IdealFunctionality.toProtocol, froDyadic, fro]
  rw [hP]

private theorem closeProgram_corruptRouter_fro_queryParty_of_notMem
    {n : ℕ} {Query Value α : Type} [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value) (C : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∉ C)
    (κ : ℕ) (q : Query)
    (k : Option Value →
      ProbOracleComp (execSpec n Query Value (RoutedNetQ n Query Query) (RoutedNetR Value Value)) α)
    (s : (corruptRouter C ((fro n sample).toProtocol κ C)).State) :
    Machine.closeProgram (Prod.fst <$>
      (corruptRouter C ((fro n sample).toProtocol κ C)).runFrom
        (queryParty i₀ q >>= k) s) =
      ((evalRandomOracle sample q).run s >>= fun x =>
        Machine.closeProgram (Prod.fst <$>
          (corruptRouter C ((fro n sample).toProtocol κ C)).runFrom (k (some x.1)) x.2)) := by
  uc_norm [queryParty, corruptRouter_handle_inl_of_notMem C _ hi₀, IdealFunctionality.toProtocol,
    fro]
  uc_norm [StateT.run]

private theorem closeProgram_corruptRouter_fro_queryParty_of_mem
    {n : ℕ} {Query Value α : Type} [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value) (C : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∈ C)
    (κ : ℕ) (q : Query)
    (k : Option Value →
      ProbOracleComp (execSpec n Query Value (RoutedNetQ n Query Query) (RoutedNetR Value Value)) α)
    (s : (corruptRouter C ((fro n sample).toProtocol κ C)).State) :
    Machine.closeProgram (Prod.fst <$>
      (corruptRouter C ((fro n sample).toProtocol κ C)).runFrom
        (queryParty i₀ q >>= k) s) =
      Machine.closeProgram (Prod.fst <$>
        (corruptRouter C ((fro n sample).toProtocol κ C)).runFrom (k none) s) := by
  uc_norm [queryParty, corruptRouter_handle_inl_of_mem C _ hi₀]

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
      (froDyadic_init_secParam bits A C κ hs₀) hx'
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

private theorem fro_cache_lookup_none_of_queriesAvoid {n : ℕ} {Query Value α : Type}
    [BEq Query] [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value) (qStar : Query)
    (C : Finset (Fin n)) (κ : ℕ)
    (prog : ProbOracleComp
      (execSpec n Query Value (RoutedNetQ n Query Query) (RoutedNetR Value Value)) α)
    (havoid : ROQueriesAvoid qStar prog)
    {s : RandomOracleState Query Value} (hmiss : s.cache.lookup qStar = none)
    {x : α × (corruptRouter C ((fro n sample).toProtocol κ C)).State}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fro n sample).toProtocol κ C)).runFrom prog s)).support) :
    x.2.cache.lookup qStar = none := by
  let P := (fro n sample).toProtocol κ C
  let InvQ : (Fin n × Query) ⊕ RoutedNetQ n Query Query → Prop := fun q => match q with
    | Sum.inl ⟨_, q'⟩ => q' ≠ qStar
    | Sum.inr (Sum.inl ⟨_, q'⟩) => q' ≠ qStar
    | Sum.inr (Sum.inr q') => q' ≠ qStar
  let Rel : RandomOracleState Query Value → RandomOracleState Query Value → Prop :=
    fun s₁ s₂ => s₁.cache.lookup qStar = none → s₂.cache.lookup qStar = none
  refine Machine.mem_support_closeEval_runFrom_invariant (corruptRouter C P) InvQ Rel
    (fun _ h => h) (fun h12 h23 h => h23 (h12 h)) prog havoid s hx ?_ hmiss
  intro q s' y hq hy hm
  rcases q with ⟨i, q'⟩ | ⟨⟨i, q'⟩ | q'⟩
  · by_cases hi : i ∈ C
    · uc_norm [corruptRouter_handle_inl_of_mem C P hi] at hy
      supp_cases hy
      exact hm
    · uc_norm [corruptRouter_handle_inl_of_notMem C P hi] at hy
      uc_norm [P, IdealFunctionality.toProtocol, fro] at hy
      uc_norm [StateT.run] at hy
      supp_cases hy with ⟨⟨v, s₁⟩, hr, hEq⟩
      erw [PMF.mem_support_pure_iff] at hEq
      subst hEq
      exact evalRandomOracle_lookup_none_of_ne sample hq hm hr
  · by_cases hi : i ∈ C
    · uc_norm [corruptRouter_handle_inr_inl_of_mem C P hi] at hy
      uc_norm [P, IdealFunctionality.toProtocol, fro] at hy
      uc_norm [StateT.run] at hy
      supp_cases hy with ⟨⟨v, s₁⟩, hr', rfl⟩
      exact evalRandomOracle_lookup_none_of_ne sample hq hm hr'
    · uc_norm [corruptRouter_handle_inr_inl_of_notMem C P hi] at hy
      supp_cases hy
      exact hm
  · uc_norm [corruptRouter_handle_inr_inr] at hy
    uc_norm [P, IdealFunctionality.toProtocol, fro] at hy
    uc_norm [StateT.run] at hy
    supp_cases hy with ⟨r, hr, rfl⟩
    exact evalRandomOracle_lookup_none_of_ne sample hq hm hr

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
  let F := froDyadic n Query bits
  let R := corruptRouter C (F.toProtocol κ C)
  let initS : R.State := ({ secParam := κ, cache := [] } : RandomOracleState Query ℕ)
  have hinit : R.init = pure initS := rfl
  let stage1 : ProbComp (ℕ × R.State) := Machine.closeProgram (R.runFrom (adv κ z) initS)
  have hexp :
      roDomainSepGame Query bits C i₀ qStar z adv κ =
        ProbComp.eval (stage1 >>= fun ⟨y, s⟩ =>
          Machine.closeProgram (Prod.fst <$> R.runFrom
            (queryParty i₀ qStar >>= fun v? => pure (decide (v? = some y))) s)) := by
    dsimp only [R, F] at hinit
    rw [roDomainSepGame, exec_dummyAdversary, Machine.run, Machine.link]
    uc_norm [hinit, stage1]
  by_cases hi₀ : i₀ ∈ C
  · refine (Game.succProbability_eq_zero_iff.mpr ?_).le.trans bot_le
    rw [hexp]
    dsimp only [R, F, froDyadic]
    uc_norm [closeProgram_corruptRouter_fro_queryParty_of_mem
      (fun κ' _ => dyadicSample bits κ') C hi₀ κ qStar, reduceCtorEq, decide_false]
    exact PMF.bind_const _ _
  · let stage2 : (ℕ × R.State) → Game := fun ⟨y, s⟩ =>
      ProbComp.eval (((evalRandomOracle (fun κ' _ => dyadicSample bits κ') qStar).run s) >>=
        fun v => pure (decide (some v.1 = some y)))
    have hgame : roDomainSepGame Query bits C i₀ qStar z adv κ = stage1.eval.bind stage2 := by
      rw [hexp]
      dsimp only [R, F, froDyadic]
      uc_norm [closeProgram_corruptRouter_fro_queryParty_of_notMem
        (fun κ' _ => dyadicSample bits κ') C hi₀ κ qStar, stage1, stage2]
    rw [hgame]
    refine Game.succProbability_bind_le_of_support stage1.eval stage2 fun ⟨y, s⟩ hx => ?_
    have hx' : (y, s) ∈ (Machine.closeEval (R.runFrom (adv κ z)
        (({ secParam := κ, cache := [] } : RandomOracleState Query ℕ) : R.State))).support := hx
    have hmiss := fro_cache_lookup_none_of_queriesAvoid (fun κ' _ => dyadicSample bits κ') qStar C κ
      (adv κ z) (havoid κ r adv hW) rfl hx'
    have hsec := mem_support_corruptRouter_fro_secParam (fun κ' _ => dyadicSample bits κ') C κ
      (adv κ z) rfl hx'
    have hle := eval_froDyadic_fresh_mem_list_le bits 1 κ qStar [y] hsec hmiss
    simpa only [stage2, Nat.cast_one, one_div, Option.some.injEq, List.take_succ_cons,
      List.take_zero, List.mem_singleton, PFunctor.FreeM.bind_eq_bind] using hle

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
    have hx' : (res, stM₁) ∈ (Machine.closeEval
        ((execMachine (froDyadic n Query bits).toProtocol A κ C).runFrom
          (adv.step κ z stAdv) stM)).support := hx
    have hsec₁ : stM₁.2.secParam = κ :=
      mem_support_execMachine_fro_secParam _ A κ C (adv.step κ z stAdv) hsec hx'
    cases res with
    | none => simp [Game.succProbability]
    | some val =>
      rcases val with ⟨stAdv', q, keys⟩
      dsimp only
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
          have hraw := eval_froDyadic_fresh_mem_list_le bits L κ q keys hsec₁ hmiss
          simpa only [Game.succProbability, ProbComp.eval_bind, ProbComp.eval_pure,
            PFunctor.FreeM.bind_eq_bind] using hraw
        have hstep2 : ∀ p ∈ ((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q).run
              stM₁.2).eval.support,
            decide (p.1 ∈ keys.take L) = false →
            Game.succProbability
              (roAdaptiveLoop Query bits A C z L κ adv k stAdv' (stM₁.1, p.2)) ≤
              ((k * L : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ bits κ := fun p hp _ =>
          succProbability_roAdaptiveLoop_le Query bits A C z L κ adv k stAdv' (stM₁.1, p.2)
            ((evalRandomOracle_secParam_eq (fun κ' _ => dyadicSample bits κ') q stM₁.2 hp).trans
              hsec₁)
        have hsum := (Game.succProbability_bind_ite_pure_true_le
          (((evalRandomOracle (fun κ' _ => dyadicSample bits κ') q).run stM₁.2).eval)
          (fun p => decide (p.1 ∈ keys.take L))
          (fun p => roAdaptiveLoop Query bits A C z L κ adv k stAdv' (stM₁.1, p.2))
          hstep2).trans (add_le_add hstep1 le_rfl)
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
    (froDyadic_init_secParam bits A C κ hst₀)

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
  funext ⟨sA, s₀⟩
  by_cases hi₀ : i₀ ∈ C
  · uc_norm [execMachine_handle_inl_of_mem _ A κ C hi₀]
  · have hstep (s : RandomOracleState Query Value) :
        ((execMachine (fro n sample).toProtocol A κ C).handle (.inl (i₀, q))).run (sA, s) =
          (fun p => (some p.1, (sA, p.2))) <$>
            ProbOracleComp.sample ((evalRandomOracle sample q).run s) := by
      erw [execMachine_handle_inl_of_notMem _ A κ C hi₀]
      uc_norm [IdealFunctionality.toProtocol, fro]
      uc_norm [StateT.run, bind_pure_comp]
    have h1 := hstep s₀
    uc_norm [h1]
    have hrepBind := congrArg
      (fun prog => prog >>= fun p =>
        Prod.fst <$> Machine.closeProgram
          ((execMachine (fro n sample).toProtocol A κ C).runFrom
            (cont (some p.1.1, some p.1.2)) (sA, p.2)))
      (evalRandomOracle_repeat sample q s₀)
    simp only [bind_assoc, pure_bind] at hrepBind
    exact (bind_congr fun a => by erw [hstep]; uc_norm).trans hrepBind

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
  have hrep :
      (roDomainSepGame Query bits C i₀ q₀ z (roRepeatCheatAdv i₀ q₀) κ : PMF Bool) =
        (exec (froDyadic n Query bits).toProtocol (dummyAdversary n _ _) C
          (fun _ _ => do
            let v ← queryParty i₀ q₀
            pure (decide (v = some (v.getD 0)))) κ z).eval := by
    have heq := exec_fro_repeat_eq (fun κ' _ => dyadicSample bits κ') (dummyAdversary n _ _)
      C i₀ q₀ (fun p => pure (decide (p.2 = some (p.1.getD 0)))) κ z
    dsimp only [roDomainSepGame, roRepeatCheatAdv, froDyadic]
    simp only [bind_assoc, pure_bind]
    exact congrArg ProbComp.eval heq
  rw [Game.succProbability_eq_one_iff]
  let initS : RandomOracleState Query ℕ := { secParam := κ, cache := [] }
  have hinit :
      (corruptRouter C ((fro n (fun κ' _ => dyadicSample bits κ')).toProtocol κ C)).init =
        pure (initS : (corruptRouter C
          ((fro n (fun κ' _ => dyadicSample bits κ')).toProtocol κ C)).State) := rfl
  rw [hrep, exec_dummyAdversary, Machine.run, Machine.link]
  dsimp only [froDyadic]
  uc_norm [hinit, corruptRouter_handle_inl_of_notMem C _ hi₀]
  uc_norm [IdealFunctionality.toProtocol, fro]
  uc_norm [StateT.run, Option.getD_some, decide_true]
  exact PMF.bind_const _ _

end Cslib.Crypto.Protocols.UC
