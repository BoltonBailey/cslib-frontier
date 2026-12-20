/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ComposeStep
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.MachineClosenessConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr

/-!
# Concrete call budgets, closeness transfers, and sharpness for UC compose steps

Concrete query/call budgets, `{Resource : Type*}`-general `Game.IndistinguishableWithin` and
step-level `CloseTo` transfers, and minimal-query sharpness separations built on top of
`CslibFrontier.Crypto.Protocols.UC.ComposeStep`, without modifying `ComposeStep.lean`,
`Composition.lean`, or `ConcreteCalls.lean`.

## Model and scope

All bounds operate in `cslib-frontier`'s statistical, unbounded-local-computation, call-bounded,
static-corruption, pull-only UC port model (#6043, #11047): `OracleComp.IsQueryBounded` /
`Machine.IsBounded` / `ucWithinCalls` count both external oracle queries and private coin draws,
whereas `ProbOracleComp.IsQueryBounded` counts external oracle queries only.

## Main definitions

* `Cslib.Crypto.Protocols.UC.zeroNetProto`,
  `Cslib.Crypto.Protocols.UC.thresholdNetProto`: concrete `1`-party protocols separated at exact
  network-call threshold `k`.
* `Cslib.Crypto.Protocols.UC.batchQueryDist`: explicit `qs.length`-query distinguisher built from
  `queryNetAll qs.tail` followed by one `queryNet`.
* `Cslib.Crypto.Protocols.UC.zeroIdealFunc`,
  `Cslib.Crypto.Protocols.UC.partyZeroBitFunc`: `2`-party ideal functionalities differing solely
  on party `0`'s input output, isolating honest vs. corrupted routing in `corruptRouter` and
  `idealNetOracle`.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.isExtQueryBounded_liftRightProgram`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_routedStep`,
  `Cslib.Crypto.Protocols.UC.isBounded_toProtocol`: pointwise query/call budgets for
  `Machine.liftRightProgram`, `IdealFunctionality.routedStep`, and
  `IdealFunctionality.toProtocol`.
* `Cslib.Crypto.Protocols.UC.corruptRouter_party_exact_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.corruptRouter_party_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.corruptRouter_net_exact_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.corruptRouter_net_indistinguishableWithin`: port-asymmetric routing
  transfers isolating honest party ports vs. corrupted adversary-routed ports.
* `Cslib.Crypto.Protocols.UC.closeTo_closeEval_corruptHybrid_sub`,
  `Cslib.Crypto.Protocols.UC.corruptHybrid_sub_exact_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.corruptHybrid_sub_indistinguishableWithin`: subroutine-closeness
  transfers through `corruptRouter C ((hybridWrap M).comp P)` with tight factor `max tM 1`.
* `Cslib.Crypto.Protocols.UC.closeTo_idealNetOracle`,
  `Cslib.Crypto.Protocols.UC.closeTo_closeEval_execMachine_ideal`,
  `Cslib.Crypto.Protocols.UC.execMachine_ideal_indistinguishableWithin`: ideal-functionality
  `idealNetOracle` and `execMachine F.toProtocol S` concrete transfers.
* `Cslib.Crypto.Protocols.UC.closeTo_eval_run_liftNet`: query-bounded `liftNet` closeness transfer.
* `Cslib.Crypto.Protocols.UC.indistinguishableWithin_zero_thresholdNet`,
  `Cslib.Crypto.Protocols.UC.advantage_batchQueryDist_eq_one`,
  `Cslib.Crypto.Protocols.UC.advantage_party0_mem_eq_one`,
  `Cslib.Crypto.Protocols.UC.advantage_party0_notMem_eq_one`: exact minimal-query and
  honest/corrupt routing separations (`0`-error below threshold vs. `Game.advantage = 1`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption routing and
  hybrid-model subroutine composition. All concrete query bounds, closeness transfers, and
  sharpness witnesses here are original library infrastructure.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

section Budgets

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR AdvQ AdvR Q R α : Type}

/-- Lifting past `L` preserves the external-only `ProbOracleComp.IsQueryBounded` query budget with
zero overhead. -/
theorem Machine.isExtQueryBounded_liftRightProgram {ιL ιR : Type} (L : ιL → Type)
    {R : ιR → Type} {prog : ProbOracleComp R α} {m : ℕ}
    (h : ProbOracleComp.IsQueryBounded prog m) :
    ProbOracleComp.IsQueryBounded (Machine.liftRightProgram L prog) m :=
  h.interpret fun
    | .inl _ => OracleComp.IsCostBounded.query _
    | .inr _ => OracleComp.IsCostBounded.query _

/-- Total coin-draw budget for `IdealFunctionality.routedStep G C`: `t` whenever `G.onInput` (on
corrupted parties `i ∈ C`) and `G.onBackdoor` make at most `t` draws per activation. -/
theorem isQueryBounded_routedStep {BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (C : Finset (Fin n)) {t : ℕ}
    (hIn : ∀ {i : Fin n}, i ∈ C → ∀ x s, ((G.onInput i x).run s).IsQueryBounded t)
    (hBack : ∀ b s, ((G.onBackdoor b).run s).IsQueryBounded t)
    (q : RoutedNetQ n In BackQ) (s : G.State) :
    ((G.routedStep C q).run s).IsQueryBounded t := by
  rcases q with ⟨i, x⟩ | b
  · by_cases hi : i ∈ C
    · simp only [IdealFunctionality.routedStep, routeNet_inl, hi, ↓reduceIte, StateT.run_map]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hIn hi x s)
    · simp only [IdealFunctionality.routedStep, routeNet_inl, hi, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le t)
  · simp only [IdealFunctionality.routedStep, routeNet_inr, StateT.run_map]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hBack b s)

/-- Total call budget for `G.toProtocol κ C` when `G.init` and handlers are `t`-bounded. -/
theorem isBounded_toProtocol {BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n)) {t : ℕ}
    (hInit : (G.init κ C).IsQueryBounded t)
    (hIn : ∀ i x s, ((G.onInput i x).run s).IsQueryBounded t)
    (hBack : ∀ b s, ((G.onBackdoor b).run s).IsQueryBounded t) :
    (G.toProtocol κ C).IsBounded t :=
  ⟨hInit, fun q _ => by
    rcases q with ⟨i, x⟩ | b
    · exact Machine.isQueryBounded_sample (hIn i x _)
    · exact Machine.isQueryBounded_sample (hBack b _)⟩

end Budgets

section Closeness

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR BackQ BackR AdvQ AdvR : Type}

private def maskCorruptProto (C : Finset (Fin n))
    (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR)) :
    Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR) where
  State := P.State
  init := P.init
  handle
    | .inl (i, x) => if i ∈ C then fun s => pure (none, s) else P.handle (.inl (i, x))
    | .inr q => P.handle (.inr q)

private theorem eval_corruptRouter_run_maskCorruptProto {α : Type} (C : Finset (Fin n))
    (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (prog : ProbOracleComp
      (protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) α)
    (hSat : ProbOracleComp.QueriesSatisfy
      (fun | .inl _ => True | .inr (.inl (i, _)) => i ∉ C | .inr (.inr _) => True) prog) :
    ((corruptRouter C P).run prog).eval =
      ((corruptRouter C (maskCorruptProto C P)).run prog).eval := by
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  refine congrArg (P.init.eval.bind ·) (funext fun s => congrArg (PMF.map Prod.fst) ?_)
  have h1 := Machine.closeEval_runFrom_eq_interpret (corruptRouter C P) prog s
  have h2 := Machine.closeEval_runFrom_eq_interpret (corruptRouter C (maskCorruptProto C P)) prog s
  refine h1.trans ((congrArg (StateT.run · s)
    (OracleComp.QueriesSatisfy.interpret_congr hSat fun q hq => ?_)).trans h2.symm)
  rcases q with _ | (⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩)
  · rfl
  · by_cases hi : i ∈ C <;>
      simp [Machine.handler, OracleComp.sumHandler, corruptRouter, maskCorruptProto, hi]
  · simp [Machine.handler, OracleComp.sumHandler, corruptRouter, routeNet_inl,
      show i ∉ C from hq]
    rfl
  · rfl

private theorem closeTo_closeEval_corruptRouter_inr_inr (C : Finset (Fin n))
    (P₁ P₂ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (rep : P₁.State → P₂.State) {ε : ℝ≥0∞}
    (hNet : ∀ q s,
      CloseTo ((Machine.closeEval ((P₁.handle (.inr q)).run s)).map (Prod.map _root_.id rep))
        (Machine.closeEval ((P₂.handle (.inr q)).run (rep s))) ε)
    (q : NetQ) (s : P₁.State) :
    CloseTo
      ((Machine.closeEval (((corruptRouter C P₁).handle (.inr (.inr q))).run s)).map
        (Prod.map _root_.id rep))
      (Machine.closeEval (((corruptRouter C P₂).handle (.inr (.inr q))).run (rep s))) ε := by
  uc_norm! [closeEval_corruptRouter_inr_inr]
  simpa only [PMF.map_comp, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq] using
    (hNet q s).map fun p => (Sum.inr (α := Option Out) p.1, p.2)

/-- **Port-asymmetric `corruptRouter` party/backdoor closeness:** requires activation closeness
ONLY on honest party queries (`i ∉ C`) and network queries (`inr q`), ignoring `P.handle (.inl
(i, x))` for `i ∈ C`. -/
theorem closeTo_closeEval_corruptRouter_party (C : Finset (Fin n))
    (P₁ P₂ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (rep : P₁.State → P₂.State) {ε : ℝ≥0∞}
    (hInHonest : ∀ {i : Fin n}, i ∉ C → ∀ x s,
      CloseTo ((Machine.closeEval ((P₁.handle (.inl (i, x))).run s)).map (Prod.map _root_.id rep))
        (Machine.closeEval ((P₂.handle (.inl (i, x))).run (rep s))) ε)
    (hNet : ∀ q s,
      CloseTo ((Machine.closeEval ((P₁.handle (.inr q)).run s)).map (Prod.map _root_.id rep))
        (Machine.closeEval ((P₂.handle (.inr q)).run (rep s))) ε)
    (q : (Fin n × In) ⊕ RoutedNetQ n In NetQ)
    (hq : match q with | .inl _ => True | .inr (.inl (i, _)) => i ∉ C | .inr (.inr _) => True)
    (s : P₁.State) :
    CloseTo
      ((Machine.closeEval (((corruptRouter C P₁).handle q).run s)).map (Prod.map _root_.id rep))
      (Machine.closeEval (((corruptRouter C P₂).handle q).run (rep s))) ε := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | q⟩
  · by_cases hi : i ∈ C
    · uc_norm [corruptRouter_handle_inl_of_mem C _ hi]
      exact (CloseTo.refl _).mono zero_le
    · simp only [corruptRouter_handle_inl_of_notMem C _ hi]
      exact hInHonest hi x s
  · uc_norm! [closeEval_corruptRouter_inr_inl_notMem C _ hq]
    exact (CloseTo.refl _).mono zero_le
  · exact closeTo_closeEval_corruptRouter_inr_inr C P₁ P₂ rep hNet q s

/-- **Exact (`0`-error) port-asymmetric `corruptRouter` party/backdoor transfer:** over arbitrary
`{Resource : Type*}` and any caller avoiding adversary-routed corrupted-party queries
(`.inr (.inl (i, _))` with `i ∈ C`), matching on `i ∉ C` and network queries gives exact `0`-error
indistinguishability with no query-budget assumption. -/
theorem corruptRouter_party_exact_indistinguishableWithin {Resource : Type*}
    (C : Finset (Fin n)) (P₁ P₂ : ℕ → Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (rep : ∀ κ, (P₁ κ).State → (P₂ κ).State)
    (hinit : ∀ κ, (P₁ κ).init.eval.map (rep κ) = (P₂ κ).init.eval)
    (hInHonest : ∀ κ {i : Fin n}, i ∉ C → ∀ x s,
      (Machine.closeEval (((P₁ κ).handle (.inl (i, x))).run s)).map (Prod.map _root_.id (rep κ)) =
        Machine.closeEval (((P₂ κ).handle (.inl (i, x))).run (rep κ s)))
    (hNet : ∀ κ q s,
      (Machine.closeEval (((P₁ κ).handle (.inr q)).run s)).map (Prod.map _root_.id (rep κ)) =
        Machine.closeEval (((P₂ κ).handle (.inr q)).run (rep κ s)))
    {Within : ℕ → Resource →
      (ℕ → ProbOracleComp (protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) Bool)
      → Prop}
    (hWithin : ∀ κ r D, Within κ r D →
      ProbOracleComp.QueriesSatisfy
        (fun | .inl _ => True | .inr (.inl (i, _)) => i ∉ C | .inr (.inr _) => True) (D κ)) :
    Game.IndistinguishableWithin
      (fun D κ => ((corruptRouter C (P₁ κ)).run (D κ)).eval)
      (fun D κ => ((corruptRouter C (P₂ κ)).run (D κ)).eval) Within (fun _ _ => 0) := by
  intro κ r D hD
  refine Game.closeTo_iff_advantage_le.mp ?_
  have hSat := hWithin κ r D hD
  have heq : ((corruptRouter C (maskCorruptProto C (P₁ κ))).run (D κ)).eval =
      ((corruptRouter C (maskCorruptProto C (P₂ κ))).run (D κ)).eval := by
    refine SSP.eval_run_eq_of_represent
      (corruptRouter C (maskCorruptProto C (P₁ κ)))
      (corruptRouter C (maskCorruptProto C (P₂ κ))) (rep κ) (hinit κ) (fun q s => ?_) (D κ)
    change (Machine.closeEval _).map (Prod.map _root_.id (rep κ)) = Machine.closeEval _
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
    · by_cases hi : i ∈ C
      · uc_norm [corruptRouter_handle_inl_of_mem C _ hi]
      · simp only [corruptRouter_handle_inl_of_notMem C _ hi, maskCorruptProto, hi, ↓reduceIte]
        exact hInHonest κ hi x s
    · by_cases hi : i ∈ C
      · uc_norm! [closeEval_corruptRouter_inr_inl_mem C _ hi]
        uc_norm [maskCorruptProto, hi, ↓reduceIte, StateT.run]
      · uc_norm! [closeEval_corruptRouter_inr_inl_notMem C _ hi]
    · uc_norm! [closeEval_corruptRouter_inr_inr, ← hNet κ nq s]
  dsimp only
  rw [eval_corruptRouter_run_maskCorruptProto C (P₁ κ) (D κ) hSat,
    eval_corruptRouter_run_maskCorruptProto C (P₂ κ) (D κ) hSat, heq]
  exact CloseTo.refl _

/-- **Approximate port-asymmetric `corruptRouter` party/backdoor transfer:** over arbitrary
`{Resource : Type*}`, callers bounded by `q κ r` external queries avoiding `.inr (.inl (i, _))`
(`i ∈ C`) achieve `δ κ + q κ r * ε κ` closeness regardless of corrupted-party behavior. -/
theorem corruptRouter_party_indistinguishableWithin {Resource : Type*}
    (C : Finset (Fin n)) (P₁ P₂ : ℕ → Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (rep : ∀ κ, (P₁ κ).State → (P₂ κ).State) {δ ε : ℕ → ℝ≥0}
    (hinit : ∀ κ, CloseTo ((P₁ κ).init.eval.map (rep κ)) (P₂ κ).init.eval (δ κ))
    (hInHonest : ∀ κ {i : Fin n}, i ∉ C → ∀ x s,
      CloseTo
        ((Machine.closeEval (((P₁ κ).handle (.inl (i, x))).run s)).map (Prod.map _root_.id (rep κ)))
        (Machine.closeEval (((P₂ κ).handle (.inl (i, x))).run (rep κ s))) (ε κ))
    (hNet : ∀ κ q s,
      CloseTo
        ((Machine.closeEval (((P₁ κ).handle (.inr q)).run s)).map (Prod.map _root_.id (rep κ)))
        (Machine.closeEval (((P₂ κ).handle (.inr q)).run (rep κ s))) (ε κ))
    (q : ℕ → Resource → ℕ)
    {Within : ℕ → Resource →
      (ℕ → ProbOracleComp (protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) Bool)
      → Prop}
    (hWithin : ∀ κ r D, Within κ r D →
      ProbOracleComp.IsQueryBounded (D κ) (q κ r) ∧
      ProbOracleComp.QueriesSatisfy
        (fun | .inl _ => True | .inr (.inl (i, _)) => i ∉ C | .inr (.inr _) => True) (D κ)) :
    Game.IndistinguishableWithin
      (fun D κ => ((corruptRouter C (P₁ κ)).run (D κ)).eval)
      (fun D κ => ((corruptRouter C (P₂ κ)).run (D κ)).eval)
      Within (fun κ r => δ κ + q κ r * ε κ) := fun κ r D hD => by
  obtain ⟨hQ, hSat⟩ := hWithin κ r D hD
  have hstep : ∀ q' s,
      CloseTo
        ((Machine.closeEval (((maskCorruptProto C (P₁ κ)).handle q').run s)).map
          (Prod.map _root_.id (rep κ)))
        (Machine.closeEval (((maskCorruptProto C (P₂ κ)).handle q').run (rep κ s))) (ε κ) := by
    rintro (⟨i, x⟩ | nq) s
    · by_cases hi : i ∈ C
      · uc_norm [maskCorruptProto, hi, ↓reduceIte, StateT.run]
        exact (CloseTo.refl _).mono zero_le
      · simp only [maskCorruptProto, hi, ↓reduceIte]
        exact hInHonest κ hi x s
    · exact hNet κ nq s
  have h := Machine.closeTo_eval_run_of_isQueryBounded
    (corruptRouter C (maskCorruptProto C (P₁ κ)))
    (corruptRouter C (maskCorruptProto C (P₂ κ))) (rep κ) (hinit κ)
    (closeTo_closeEval_corruptRouter_handle C (maskCorruptProto C (P₁ κ))
      (maskCorruptProto C (P₂ κ)) (rep κ) hstep) hQ
  dsimp only
  rw [eval_corruptRouter_run_maskCorruptProto C (P₁ κ) (D κ) hSat,
    eval_corruptRouter_run_maskCorruptProto C (P₂ κ) (D κ) hSat]
  exact Game.closeTo_iff_advantage_le.mp (by
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] using h)

/-- **Port-asymmetric `corruptRouter` routed-network closeness:** on `.inr q`, activation
closeness depends ONLY on corrupted-party inputs (`i ∈ C`) and backdoor queries. -/
theorem closeTo_closeEval_corruptRouter_net (C : Finset (Fin n))
    (P₁ P₂ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (rep : P₁.State → P₂.State) {ε : ℝ≥0∞}
    (hInCorrupt : ∀ {i : Fin n}, i ∈ C → ∀ x s,
      CloseTo ((Machine.closeEval ((P₁.handle (.inl (i, x))).run s)).map (Prod.map _root_.id rep))
        (Machine.closeEval ((P₂.handle (.inl (i, x))).run (rep s))) ε)
    (hNet : ∀ q s,
      CloseTo ((Machine.closeEval ((P₁.handle (.inr q)).run s)).map (Prod.map _root_.id rep))
        (Machine.closeEval ((P₂.handle (.inr q)).run (rep s))) ε)
    (q : RoutedNetQ n In NetQ) (s : P₁.State) :
    CloseTo
      ((Machine.closeEval (((corruptRouter C P₁).handle (.inr q)).run s)).map
        (Prod.map _root_.id rep))
      (Machine.closeEval (((corruptRouter C P₂).handle (.inr q)).run (rep s))) ε := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · uc_norm! [closeEval_corruptRouter_inr_inl_mem C _ hi]
      simpa only [PMF.map_comp, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq] using
        (hInCorrupt hi x s).map fun p => (Sum.inl (β := NetR) p.1, p.2)
    · uc_norm! [closeEval_corruptRouter_inr_inl_notMem C _ hi]
      exact (CloseTo.refl _).mono zero_le
  · exact closeTo_closeEval_corruptRouter_inr_inr C P₁ P₂ rep hNet q s

/-- **Query-bounded `liftNet` closeness:** if `R₁, R₂` have `δ`-close initial distributions and
`ε`-close network activations along `rep`, then any `N`-query-bounded network-port program `prog`
yields `δ + N * ε`-close runs under `liftNet`. -/
theorem closeTo_eval_run_liftNet {α : Type}
    (R₁ R₂ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (rep : R₁.State → R₂.State) {δ ε : ℝ≥0∞}
    (hinit : CloseTo (R₁.init.eval.map rep) R₂.init.eval δ)
    (hNet : ∀ q s,
      CloseTo ((Machine.closeEval ((R₁.handle (.inr q)).run s)).map (Prod.map _root_.id rep))
        (Machine.closeEval ((R₂.handle (.inr q)).run (rep s))) ε)
    {prog : ProbOracleComp (netSpec NetQ NetR) α} {N : ℕ}
    (hN : ProbOracleComp.IsQueryBounded prog N) :
    CloseTo (R₁.run (liftNet prog)).eval (R₂.run (liftNet prog)).eval (δ + N * ε) := by
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval, add_comm]
  have h₁ : CloseTo
      (R₁.init.eval.bind fun s => (Machine.closeEval (R₁.runFrom (liftNet prog) s)).map Prod.fst)
      (R₁.init.eval.bind fun s =>
        (Machine.closeEval (R₂.runFrom (liftNet prog) (rep s))).map Prod.fst) (N * ε) := by
    refine CloseTo.bind_right R₁.init.eval fun s _ => ?_
    rw [closeEval_runFrom_liftNet, closeEval_runFrom_liftNet]
    have hrw := (ProbOracleComp.closeTo_runWith_map_of_isQueryBounded
      (fun q t => Machine.closeEval ((R₁.handle (.inr q)).run t))
      (fun q t => Machine.closeEval ((R₂.handle (.inr q)).run t))
      rep ε (fun q s' => hNet q s') hN s).map Prod.fst
    rwa [PMF.map_comp] at hrw
  have h₂ := hinit.bind_left fun s => (Machine.closeEval (R₂.runFrom (liftNet prog) s)).map Prod.fst
  rw [PMF.bind_map] at h₂
  exact h₁.trans h₂

/-- **Exact (`0`-error) port-asymmetric `corruptRouter` network-port transfer:** over arbitrary
`{Resource : Type*}`, callers using `liftNet` (no direct party-port queries) cannot distinguish
`P₁` and `P₂` with any query budget whenever they agree on corrupted parties (`i ∈ C`) and
network queries. -/
theorem corruptRouter_net_exact_indistinguishableWithin {Resource : Type*}
    (C : Finset (Fin n)) (P₁ P₂ : ℕ → Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (rep : ∀ κ, (P₁ κ).State → (P₂ κ).State)
    (hinit : ∀ κ, (P₁ κ).init.eval.map (rep κ) = (P₂ κ).init.eval)
    (hInCorrupt : ∀ κ {i : Fin n}, i ∈ C → ∀ x s,
      (Machine.closeEval (((P₁ κ).handle (.inl (i, x))).run s)).map (Prod.map _root_.id (rep κ)) =
        Machine.closeEval (((P₂ κ).handle (.inl (i, x))).run (rep κ s)))
    (hNet : ∀ κ q s,
      (Machine.closeEval (((P₁ κ).handle (.inr q)).run s)).map (Prod.map _root_.id (rep κ)) =
        Machine.closeEval (((P₂ κ).handle (.inr q)).run (rep κ s)))
    (Within : ℕ → Resource →
      (ℕ → ProbOracleComp (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => ((corruptRouter C (P₁ κ)).run (liftNet (D κ))).eval)
      (fun D κ => ((corruptRouter C (P₂ κ)).run (liftNet (D κ))).eval) Within (fun _ _ => 0) := by
  intro κ r D _
  refine Game.closeTo_iff_advantage_le.mp ?_
  have hstep : ∀ q s,
      (Machine.closeEval (((corruptRouter C (P₁ κ)).handle (.inr q)).run s)).map
          (fun x => (x.1, rep κ x.2)) =
        Machine.closeEval (((corruptRouter C (P₂ κ)).handle (.inr q)).run (rep κ s)) := by
    rintro (⟨i, x⟩ | nq) s
    · by_cases hi : i ∈ C
      · uc_norm! [closeEval_corruptRouter_inr_inl_mem C _ hi, ← hInCorrupt κ hi x s]
      · uc_norm! [closeEval_corruptRouter_inr_inl_notMem C _ hi]
    · uc_norm! [closeEval_corruptRouter_inr_inr, ← hNet κ nq s]
  dsimp only
  rw [show ((corruptRouter C (P₁ κ)).run (liftNet (D κ))).eval =
      ((corruptRouter C (P₂ κ)).run (liftNet (D κ))).eval by
    rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
    uc_norm [corruptRouter, ← hinit κ]
    refine congrArg _ (funext fun s => ?_)
    rw [closeEval_runFrom_liftNet, closeEval_runFrom_liftNet,
      ← ProbOracleComp.runWith_map_state _ _ (rep κ) hstep (D κ) s]
    uc_norm]
  exact CloseTo.refl _

/-- **Approximate port-asymmetric `corruptRouter` network-port transfer:** over arbitrary
`{Resource : Type*}`, `liftNet`-restricted callers with `q κ r` external queries achieve
`δ κ + q κ r * ε κ` closeness depending ONLY on `i ∈ C` and network queries. -/
theorem corruptRouter_net_indistinguishableWithin {Resource : Type*}
    (C : Finset (Fin n)) (P₁ P₂ : ℕ → Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (rep : ∀ κ, (P₁ κ).State → (P₂ κ).State) {δ ε : ℕ → ℝ≥0}
    (hinit : ∀ κ, CloseTo ((P₁ κ).init.eval.map (rep κ)) (P₂ κ).init.eval (δ κ))
    (hInCorrupt : ∀ κ {i : Fin n}, i ∈ C → ∀ x s,
      CloseTo
        ((Machine.closeEval (((P₁ κ).handle (.inl (i, x))).run s)).map (Prod.map _root_.id (rep κ)))
        (Machine.closeEval (((P₂ κ).handle (.inl (i, x))).run (rep κ s))) (ε κ))
    (hNet : ∀ κ q s,
      CloseTo
        ((Machine.closeEval (((P₁ κ).handle (.inr q)).run s)).map (Prod.map _root_.id (rep κ)))
        (Machine.closeEval (((P₂ κ).handle (.inr q)).run (rep κ s))) (ε κ))
    (q : ℕ → Resource → ℕ)
    {Within : ℕ → Resource →
      (ℕ → ProbOracleComp (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) Bool) → Prop}
    (hWithin : ∀ κ r D, Within κ r D → ProbOracleComp.IsQueryBounded (D κ) (q κ r)) :
    Game.IndistinguishableWithin
      (fun D κ => ((corruptRouter C (P₁ κ)).run (liftNet (D κ))).eval)
      (fun D κ => ((corruptRouter C (P₂ κ)).run (liftNet (D κ))).eval)
      Within (fun κ r => δ κ + q κ r * ε κ) := fun κ r D hD =>
  Game.closeTo_iff_advantage_le.mp (by
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] using
      closeTo_eval_run_liftNet (corruptRouter C (P₁ κ)) (corruptRouter C (P₂ κ)) (rep κ)
        (hinit κ)
        (closeTo_closeEval_corruptRouter_net C (P₁ κ) (P₂ κ) (rep κ) (hInCorrupt κ) (hNet κ))
        (hWithin κ r D hD))

private theorem closeEval_corruptHybrid_inr_inl_mem (C : Finset (Fin n))
    (M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (P : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR))
    {i : Fin n} (hi : i ∈ C) (x : In) (sA : M.State) (sP : P.State) :
    Machine.closeEval
      (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp P)).handle
        (.inr (.inl (i, x)))).run (sA, sP)) =
    PMF.map (fun ((reply, sA'), sP') =>
        ((Sum.inl reply : RoutedNetR Out (NetR ⊕ NR)), (sA', sP')))
      (ProbOracleComp.runWith (fun q t => Machine.closeEval ((P.handle (.inl q)).run t))
        ((M.handle (.inl (i, x))).run sA) sP) := by
  uc_norm! [closeEval_corruptRouter_inr_inl_mem C _ hi, Machine.closeEval_comp_handle,
    hybridWrap_handle_inl, hybridWrap, closeEval_runFrom_liftParty]

private theorem corruptHybrid_sub_exact_step (C : Finset (Fin n))
    (M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (P₁ P₂ : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR))
    (repP : P₁.State → P₂.State)
    (hP : ∀ q sP,
      (Machine.closeEval ((P₁.handle q).run sP)).map (Prod.map _root_.id repP) =
        Machine.closeEval ((P₂.handle q).run (repP sP)))
    (q : (Fin n × In) ⊕ RoutedNetQ n In (NetQ ⊕ NQ))
    (s : (corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp P₁)).State) :
    (Machine.closeEval (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp
        P₁)).handle q).run s)).map (Prod.map _root_.id (Prod.map _root_.id repP)) =
      Machine.closeEval (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp
        P₂)).handle q).run (Prod.map _root_.id repP s)) := by
  rcases s with ⟨sA, sP⟩
  have hrunWith := fun qM => ProbOracleComp.runWith_map_state
    (fun subq t => Machine.closeEval ((P₁.handle (.inl subq)).run t))
    (fun subq t => Machine.closeEval ((P₂.handle (.inl subq)).run t))
    repP (fun subq t => hP (.inl subq) t) ((M.handle qM).run sA) sP
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨oq | sq⟩⟩
  · by_cases hi : i ∈ C
    · uc_norm [corruptRouter_handle_inl_of_mem C _ hi]
    · uc_norm! [closeEval_corruptHybrid_inl C hi x, ← hrunWith (.inl (i, x))]
  · by_cases hi : i ∈ C
    · uc_norm! [closeEval_corruptHybrid_inr_inl_mem C _ _ hi x, ← hrunWith (.inl (i, x))]
    · uc_norm! [closeEval_corruptRouter_inr_inl_notMem C _ hi]
  · uc_norm! [closeEval_corruptHybrid_inr_inr_inl C oq, ← hrunWith (.inr oq)]
  · uc_norm! [closeEval_corruptHybrid_inr_inr_inr C sq, ← hP (.inr sq) sP]

/-- **Subroutine closeness through `corruptHybrid` (`corruptRouter C ((hybridWrap M).comp P)`):**
if `M`'s activations make at most `tM` subroutine queries (`ProbOracleComp.IsQueryBounded`) and
subroutine machines `P₁, P₂` have `ε`-close activations along `repP`, then `corruptHybrid`
preserves activation closeness up to tight factor `max tM 1 * ε`. -/
theorem closeTo_closeEval_corruptHybrid_sub (C : Finset (Fin n))
    (M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (P₁ P₂ : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR))
    (repP : P₁.State → P₂.State) {tM : ℕ} {ε : ℝ≥0∞}
    (hM : ∀ q sA, ProbOracleComp.IsQueryBounded ((M.handle q).run sA) tM)
    (hP : ∀ q sP,
      CloseTo ((Machine.closeEval ((P₁.handle q).run sP)).map (Prod.map _root_.id repP))
        (Machine.closeEval ((P₂.handle q).run (repP sP))) ε)
    (q : (Fin n × In) ⊕ RoutedNetQ n In (NetQ ⊕ NQ)) (s : M.State × P₁.State) :
    CloseTo
      ((Machine.closeEval (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp
          P₁)).handle q).run s)).map (Prod.map _root_.id (Prod.map _root_.id repP)))
      (Machine.closeEval (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp
          P₂)).handle q).run (Prod.map _root_.id repP s)))
      (max tM 1 * ε) := by
  rcases s with ⟨sA, sP⟩
  have hrunWith := fun (qM : (Fin n × In) ⊕ NetQ) =>
    ProbOracleComp.closeTo_runWith_map_of_isQueryBounded
      (fun subq t => Machine.closeEval ((P₁.handle (.inl subq)).run t))
      (fun subq t => Machine.closeEval ((P₂.handle (.inl subq)).run t))
      repP ε (fun subq t => hP (.inl subq) t) (hM qM sA) sP
  have hleM : (tM : ℝ≥0∞) * ε ≤ max tM 1 * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left tM 1) zero_le
  have hle1 : ε ≤ max tM 1 * ε :=
    (one_mul ε).symm.le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right tM 1) zero_le)
  have hwrap {α β : Type} (f : α → β)
      {μ₁ : PMF ((α × M.State) × P₁.State)} {μ₂ : PMF ((α × M.State) × P₂.State)}
      (h : CloseTo (μ₁.map fun x => (x.1, repP x.2)) μ₂ ((tM : ℝ≥0∞) * ε)) :
      CloseTo
        (μ₁.map fun x => (f x.1.1, (x.1.2, repP x.2)))
        (μ₂.map fun x => (f x.1.1, (x.1.2, x.2))) (max tM 1 * ε) := by
    have h' := (h.map fun x => (f x.1.1, (x.1.2, x.2))).mono hleM
    simpa only [PMF.map_comp, Function.comp_def] using h'
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨oq | sq⟩⟩
  · by_cases hi : i ∈ C
    · uc_norm [corruptRouter_handle_inl_of_mem C _ hi]
      exact (CloseTo.refl _).mono zero_le
    · uc_norm! [closeEval_corruptHybrid_inl C hi x]
      exact hwrap _root_.id (hrunWith (.inl (i, x)))
  · by_cases hni : i ∉ C
    · uc_norm! [closeEval_corruptRouter_inr_inl_notMem C _ hni]
      exact (CloseTo.refl _).mono zero_le
    · rw [not_not] at hni
      uc_norm! [closeEval_corruptHybrid_inr_inl_mem C M _ hni x]
      exact hwrap (Sum.inl (β := NetR ⊕ NR)) (hrunWith (.inl (i, x)))
  · uc_norm! [closeEval_corruptHybrid_inr_inr_inl C oq]
    exact hwrap (fun r => (Sum.inr (Sum.inl r) : RoutedNetR Out (NetR ⊕ NR))) (hrunWith (.inr oq))
  · uc_norm! [closeEval_corruptHybrid_inr_inr_inr C sq, hybridWrap]
    have h := ((hP (.inr sq) sP).map fun x =>
      ((Sum.inr (Sum.inr x.1) : RoutedNetR Out (NetR ⊕ NR)), (sA, x.2))).mono hle1
    simp only [PMF.map_comp, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq] at h
    exact h

/-- **Exact (`0`-error) `corruptHybrid` subroutine replacement (`{Resource : Type*}`-general):**
if `P₁` and `P₂` match exactly along state map `repP`, then
`corruptRouter C ((hybridWrap M).comp ·)` yields `0`-error indistinguishability over arbitrary
`{Resource : Type*}` and `Within`, with no call-budget assumptions on `M` or the caller. -/
theorem corruptHybrid_sub_exact_indistinguishableWithin {Resource : Type*}
    (C : Finset (Fin n))
    (M : ℕ → Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (P₁ P₂ : ℕ → Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR))
    (repP : ∀ κ, (P₁ κ).State → (P₂ κ).State)
    (hinit : ∀ κ, (P₁ κ).init.eval.map (repP κ) = (P₂ κ).init.eval)
    (hP : ∀ κ q sP,
      (Machine.closeEval (((P₁ κ).handle q).run sP)).map (Prod.map _root_.id (repP κ)) =
        Machine.closeEval (((P₂ κ).handle q).run (repP κ sP)))
    (Within : ℕ → Resource →
      (ℕ → ProbOracleComp
        (protocolSpec n In Out (RoutedNetQ n In (NetQ ⊕ NQ)) (RoutedNetR Out (NetR ⊕ NR))) Bool)
      → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₁ κ))).run
          (D κ)).eval)
      (fun D κ =>
        ((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₂ κ))).run
          (D κ)).eval)
      Within (fun _ _ => 0) := fun κ _ D _ => by
  refine Game.closeTo_iff_advantage_le.mp ?_
  have hinitEq :
      ((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₁ κ))).init.eval).map
        (Prod.map _root_.id (repP κ)) =
      (corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₂ κ))).init.eval := by
    uc_norm [corruptRouter, hybridWrap, Machine.comp, ← hinit κ]
  dsimp only
  rw [SSP.eval_run_eq_of_represent
    (corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₁ κ)))
    (corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₂ κ)))
    (Prod.map _root_.id (repP κ)) hinitEq
    (corruptHybrid_sub_exact_step C (M κ) (P₁ κ) (P₂ κ) (repP κ) (hP κ)) (D κ)]
  exact CloseTo.refl _

/-- **Concrete `corruptHybrid` subroutine replacement transfer (`{Resource : Type*}`-general):**
replacing subroutine `P₁` by `P₂` inside `corruptRouter C ((hybridWrap M).comp ·)` yields concrete
`Game.IndistinguishableWithin` error `δ κ + q κ r * (max (tM κ) 1 * ε κ)`. -/
theorem corruptHybrid_sub_indistinguishableWithin {Resource : Type*}
    (C : Finset (Fin n))
    (M : ℕ → Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (P₁ P₂ : ℕ → Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR))
    (repP : ∀ κ, (P₁ κ).State → (P₂ κ).State) {tM : ℕ → ℕ} {δ ε : ℕ → ℝ≥0}
    (hM : ∀ κ q sA, ProbOracleComp.IsQueryBounded (((M κ).handle q).run sA) (tM κ))
    (hinit : ∀ κ, CloseTo ((P₁ κ).init.eval.map (repP κ)) (P₂ κ).init.eval (δ κ))
    (hP : ∀ κ q sP,
      CloseTo
        ((Machine.closeEval (((P₁ κ).handle q).run sP)).map (Prod.map _root_.id (repP κ)))
        (Machine.closeEval (((P₂ κ).handle q).run (repP κ sP))) (ε κ))
    (q : ℕ → Resource → ℕ)
    {Within : ℕ → Resource →
      (ℕ → ProbOracleComp
        (protocolSpec n In Out (RoutedNetQ n In (NetQ ⊕ NQ)) (RoutedNetR Out (NetR ⊕ NR))) Bool)
      → Prop}
    (hWithin : ∀ κ r D, Within κ r D → ProbOracleComp.IsQueryBounded (D κ) (q κ r)) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₁ κ))).run
          (D κ)).eval)
      (fun D κ =>
        ((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₂ κ))).run
          (D κ)).eval)
      Within (fun κ r => δ κ + q κ r * (max (tM κ) 1 * ε κ)) := fun κ r D hD => by
  have hinitComp : CloseTo
      (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₁ κ))).init.eval).map
        (Prod.map _root_.id (repP κ)))
      (corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₂ κ))).init.eval
      (δ κ) := by
    have h := (hinit κ).bind_left fun sP => (M κ).init.eval.bind fun sA => PMF.pure (sA, sP)
    uc_norm at h
    uc_norm [corruptRouter, hybridWrap, Machine.comp]
    simpa only [← PMF.bind_pure_comp] using h
  have hrun := Machine.closeTo_eval_run_of_isQueryBounded
    (corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₁ κ)))
    (corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₂ κ)))
    (Prod.map _root_.id (repP κ)) hinitComp
    (closeTo_closeEval_corruptHybrid_sub C (M κ) (P₁ κ) (P₂ κ) (repP κ) (hM κ) (hP κ))
    (hWithin κ r D hD)
  exact Game.closeTo_iff_advantage_le.mp (by
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_max, ENNReal.coe_one,
      ENNReal.coe_natCast] using hrun)

/-- **Ideal network oracle closeness (`idealNetOracle`):** comparing `idealNetOracle F₁ C` against
`idealNetOracle F₂ C` along state map `rep` incurs `0` distance on adversary-routed honest party
queries (`i ∉ C`), and `max εIn εBack` on corrupted inputs and backdoors. -/
theorem closeTo_idealNetOracle (F₁ F₂ : IdealFunctionality n In Out BackQ BackR)
    (C : Finset (Fin n)) (rep : F₁.State → F₂.State) {εIn εBack : ℝ≥0∞}
    (hInCorrupt : ∀ {i : Fin n}, i ∈ C → ∀ x s,
      CloseTo (((F₁.onInput i x).run s).eval.map (Prod.map _root_.id rep))
        ((F₂.onInput i x).run (rep s)).eval εIn)
    (hBack : ∀ b s,
      CloseTo (((F₁.onBackdoor b).run s).eval.map (Prod.map _root_.id rep))
        ((F₂.onBackdoor b).run (rep s)).eval εBack)
    (q : RoutedNetQ n In BackQ) (s : F₁.State) :
    CloseTo ((idealNetOracle F₁ C q s).map (Prod.map _root_.id rep))
      (idealNetOracle F₂ C q (rep s)) (max εIn εBack) := by
  rcases q with ⟨i, x⟩ | b
  · by_cases hi : i ∈ C
    · simpa only [idealNetOracle_inl, hi, ↓reduceIte, PMF.map_comp, Function.comp_def,
        Prod.map, id_eq] using
        ((hInCorrupt hi x s).map fun p => (Sum.inl (β := BackR) p.1, p.2)).mono
          (le_max_left εIn εBack)
    · simp only [idealNetOracle_inl, hi, ↓reduceIte, PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
  · simpa only [idealNetOracle_inr, PMF.map_comp, Function.comp_def, Prod.map, id_eq] using
      ((hBack b s).map fun p => (Sum.inr (α := Option Out) p.1, p.2)).mono
        (le_max_right εIn εBack)

private theorem closeTo_toProtocol_handle (F₁ F₂ : IdealFunctionality n In Out BackQ BackR)
    (κ : ℕ) (C : Finset (Fin n)) (rep : F₁.State → F₂.State) {εIn εBack : ℝ≥0∞}
    (hIn : ∀ i x s,
      CloseTo (((F₁.onInput i x).run s).eval.map (Prod.map _root_.id rep))
        ((F₂.onInput i x).run (rep s)).eval εIn)
    (hBack : ∀ b s,
      CloseTo (((F₁.onBackdoor b).run s).eval.map (Prod.map _root_.id rep))
        ((F₂.onBackdoor b).run (rep s)).eval εBack) :
    ∀ pq ps, CloseTo
      ((Machine.closeEval (((F₁.toProtocol κ C).handle pq).run ps)).map (Prod.map _root_.id rep))
      (Machine.closeEval (((F₂.toProtocol κ C).handle pq).run (rep ps))) (max εIn εBack) := by
  rintro (⟨i, x⟩ | b) ps <;> uc_norm [IdealFunctionality.toProtocol, StateT.run]
  · exact (hIn i x ps).mono (le_max_left _ _)
  · exact (hBack b ps).mono (le_max_right _ _)

/-- **Closed evaluation closeness for `execMachine F.toProtocol S`:** combines
`closeEval_execMachine_ideal_inl`, `closeEval_execMachine_ideal_inr`, and `closeTo_idealNetOracle`
under adversary query bound `tS` to yield activation closeness `max tS 1 * max εIn εBack`. -/
theorem closeTo_closeEval_execMachine_ideal
    (F₁ F₂ : IdealFunctionality n In Out BackQ BackR)
    (S : ExecAdversary n In Out BackQ BackR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))
    (rep : F₁.State → F₂.State) {tS : ℕ} {εIn εBack : ℝ≥0∞}
    (hS : ∀ q sS, ProbOracleComp.IsQueryBounded (((S κ C).handle q).run sS) tS)
    (hIn : ∀ i x s,
      CloseTo (((F₁.onInput i x).run s).eval.map (Prod.map _root_.id rep))
        ((F₂.onInput i x).run (rep s)).eval εIn)
    (hBack : ∀ b s,
      CloseTo (((F₁.onBackdoor b).run s).eval.map (Prod.map _root_.id rep))
        ((F₂.onBackdoor b).run (rep s)).eval εBack)
    (q : (Fin n × In) ⊕ AdvQ) (s : (S κ C).State × F₁.State) :
    CloseTo
      ((Machine.closeEval (((execMachine F₁.toProtocol S κ C).handle q).run s)).map
        (Prod.map _root_.id (Prod.map _root_.id rep)))
      (Machine.closeEval (((execMachine F₂.toProtocol S κ C).handle q).run
        (Prod.map _root_.id rep s)))
      (max tS 1 * max εIn εBack) := by
  refine (closeTo_closeEval_execMachine_handle_of_protocol F₁.toProtocol F₂.toProtocol S κ C rep
    hS (closeTo_toProtocol_handle F₁ F₂ κ C rep hIn hBack) q s).mono ?_
  rcases q with ⟨i, _⟩ | _
  · by_cases hi : i ∈ C
    · simp [hi]
    · simpa only [hi, ↓reduceIte, one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℝ≥0∞) ≤ max tS 1 by exact_mod_cast le_max_right tS 1) zero_le
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left tS 1) zero_le

/-- **Concrete `ucGame` ideal-functionality closeness (`{Resource : Type*}`-general):** over
arbitrary `{Resource : Type*}` and environment predicate `Within` enforcing `q κ r` external
queries, transfers closeness of `F₁, F₂` (`δ κ` on `init`, `εIn κ` on `onInput`, `εBack κ` on
`onBackdoor`) to `ucGame F₁.toProtocol S` vs. `ucGame F₂.toProtocol S` with bound
`δ κ + q κ r * (max (tS κ) 1 * max (εIn κ) (εBack κ))`. -/
theorem execMachine_ideal_indistinguishableWithin {Resource : Type*}
    (F₁ F₂ : IdealFunctionality n In Out BackQ BackR)
    (S : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (rep : F₁.State → F₂.State) {tS : ℕ → ℕ} {δ εIn εBack : ℕ → ℝ≥0}
    (hS : ∀ κ C q sS, ProbOracleComp.IsQueryBounded (((S κ C).handle q).run sS) (tS κ))
    (hinit : ∀ κ C, CloseTo ((F₁.init κ C).eval.map rep) (F₂.init κ C).eval (δ κ))
    (hInAt : ∀ κ i x s,
      CloseTo (((F₁.onInput i x).run s).eval.map (Prod.map _root_.id rep))
        ((F₂.onInput i x).run (rep s)).eval (εIn κ))
    (hBackAt : ∀ κ b s,
      CloseTo (((F₁.onBackdoor b).run s).eval.map (Prod.map _root_.id rep))
        ((F₂.onBackdoor b).run (rep s)).eval (εBack κ))
    {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    (q : ℕ → Resource → ℕ)
    (hWithin : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (q κ r)) :
    Game.IndistinguishableWithin (ucGame F₁.toProtocol S) (ucGame F₂.toProtocol S)
      Within (fun κ r => δ κ + q κ r * (max (tS κ) 1 * max (εIn κ) (εBack κ))) := by
  simpa only [max_comm] using ucGame_indistinguishableWithin_of_protocol_closeTo
    (π₁ := F₁.toProtocol) (π₂ := F₂.toProtocol) (A := S) (Within := Within)
    (fun _ _ => rep) hinit
    (fun κ C => closeTo_toProtocol_handle F₁ F₂ κ C rep (hInAt κ) (hBackAt κ)) hS hWithin

end Closeness

section Sharpness

/-- Stateless `1`-party protocol whose network port always returns `false`. -/
@[expose] def zeroNetProto : Protocol 1 Unit Bool Unit Bool :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl _ => fun s => pure (none, s)
      | .inr _ => fun s => pure (false, s) }

/-- Stateful `1`-party protocol counting network queries from `0`, returning `true` once at
least `k` network queries have been issued. -/
@[expose] def thresholdNetProto (k : ℕ) : Protocol 1 Unit Bool Unit Bool :=
  fun _ _ => {
    State := ℕ
    init := pure 0
    handle
      | .inl _ => fun s => pure (none, s)
      | .inr _ => fun s => pure (decide (k ≤ s + 1), s + 1) }

private theorem thresholdNetProto_runFrom_eq_zeroNetProto {k : ℕ}
    {prog : ProbOracleComp (protocolSpec 1 Unit Bool Unit Bool) Bool}
    {m s κ : ℕ} {C : Finset (Fin 1)}
    (hm : ProbOracleComp.IsQueryBounded prog m) (hs : s + m < k) :
    ((thresholdNetProto k κ C).runFrom prog s).map Prod.fst =
      ((zeroNetProto κ C).runFrom prog ()).map Prod.fst := by
  dsimp only [thresholdNetProto, zeroNetProto]
  induction hm generalizing s with
  | pure a n => uc_norm
  | liftBind q cont n _ ih =>
    change (Prod.fst <$> (_ : ProbOracleComp OracleSpec.empty _)) =
      (Prod.fst <$> (_ : ProbOracleComp OracleSpec.empty _))
    rcases q with i | q
    · uc_norm! [Machine.runFrom_query_inl]
      exact bind_congr fun a => ih a (s := s) (by
        dsimp only [Sum.elim_inl] at hs
        omega)
    · dsimp only [Sum.elim_inr] at hs
      rcases q with ⟨p, inp⟩ | nq
      · uc_norm [StateT.run]
        exact ih none (s := s) (by omega)
      · uc_norm [StateT.run, decide_eq_false (by omega : ¬ k ≤ s + 1)]
        exact ih false (s := s + 1) (by omega)

/-- **Sub-threshold `0`-error indistinguishability:** any caller making `m < k` external queries
cannot distinguish `zeroNetProto` from `thresholdNetProto k` at all (`0` advantage). -/
theorem indistinguishableWithin_zero_thresholdNet (k m : ℕ) (hm : m < k) (C : Finset (Fin 1)) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp (protocolSpec 1 Unit Bool Unit Bool) Bool) κ =>
        ((zeroNetProto κ C).run (D κ)).eval)
      (fun D κ => ((thresholdNetProto k κ C).run (D κ)).eval)
      (fun κ (_ : Unit) D => ProbOracleComp.IsQueryBounded (D κ) m) (fun _ _ => 0) := by
  intro κ _ D hD
  refine Game.closeTo_iff_advantage_le.mp ?_
  have hrun : (thresholdNetProto k κ C).run (D κ) = (zeroNetProto κ C).run (D κ) := by
    have hrunFrom := congrArg Machine.closeProgram (thresholdNetProto_runFrom_eq_zeroNetProto
      (k := k) (s := 0) (κ := κ) (C := C) hD (by omega))
    dsimp only [thresholdNetProto, zeroNetProto] at hrunFrom
    change Machine.closeProgram (Prod.fst <$> _) = Machine.closeProgram (Prod.fst <$> _) at hrunFrom
    uc_norm at hrunFrom
    uc_norm [Machine.run, Machine.link, thresholdNetProto, zeroNetProto]
    exact hrunFrom
  dsimp only
  rw [hrun]
  exact CloseTo.refl _

/-- Explicit `qs.length`-query distinguisher for non-empty `qs`: batches `qs.tail` calls via
`queryNetAll`, then issues one final `queryNet ()` to read the threshold reply. -/
@[expose] def batchQueryDist (qs : List Unit) :
    ProbOracleComp (protocolSpec 1 Unit Bool Unit Bool) Bool :=
  liftNet (queryNetAll (R := Bool) qs.tail >>= fun _ => queryNet ())

/-- Exact total-call and external-query budget of `batchQueryDist qs`: `qs.length` when `qs ≠ []`.
-/
theorem isQueryBounded_batchQueryDist {qs : List Unit} (hne : qs ≠ []) :
    OracleComp.IsQueryBounded (batchQueryDist qs) qs.length := by
  have hlen : qs.tail.length + 1 = qs.length := by
    cases qs with
    | nil => exact absurd rfl hne
    | cons _ tl => simp
  rw [← hlen]
  exact Machine.isQueryBounded_liftRightProgram (partySpec 1 Unit Bool)
    ((isQueryBounded_queryNetAll (R := Bool) qs.tail).bind fun _ =>
      OracleComp.IsCostBounded.query (cost := fun _ => 1) _)

private theorem eval_thresholdNetProto_batchQueryDist {qs : List Unit} (hne : qs ≠ []) (κ : ℕ)
    (C : Finset (Fin 1)) :
    ((thresholdNetProto qs.length κ C).run (batchQueryDist qs)).eval = PMF.pure true := by
  let M : Machine OracleSpec.empty (protocolSpec 1 Unit Bool Unit Bool) :=
    { State := ℕ, init := pure 0
      handle | .inl _ => fun s => pure (none, s)
             | .inr _ => fun s => pure (decide (qs.length ≤ s + 1), s + 1) }
  have hbatch : M.runFrom (liftNet (queryNetAll (R := Bool) qs.tail)) 0 =
      pure ((), qs.tail.length) :=
    (runFrom_liftNet_queryNetAll M
      (fun _ s => (decide (qs.length ≤ s + 1), s + 1)) (fun _ _ => rfl) qs.tail 0).trans <|
      congrArg (fun k => pure ((), k)) (by
        rw [← List.foldl_map (f := fun _ => (1 : ℕ)) (g := (· + ·))]
        simp [← List.sum_eq_foldl])
  have hlen : qs.length ≤ qs.tail.length + 1 := by
    cases qs <;> simp_all
  change (M.run (batchQueryDist qs)).eval = PMF.pure true
  rw [Machine.eval_run_eq_bind_closeEval]
  uc_norm [show M.init = pure 0 from rfl]
  rw [batchQueryDist, runFrom_liftNet_bind_of_pure M _ hbatch]
  uc_norm [M, liftNet, queryNet, StateT.run, decide_eq_true hlen]

/-- **`queryNetAll` batching `= 1` separation:** at `k = qs.length` (`qs ≠ []`), `batchQueryDist
qs` (`qs.length` queries) separates `zeroNetProto` and `thresholdNetProto qs.length` with exact
`Game.advantage = 1`. -/
theorem advantage_batchQueryDist_eq_one {qs : List Unit} (hne : qs ≠ []) (κ : ℕ)
    (C : Finset (Fin 1)) :
    Game.advantage
      ((zeroNetProto κ C).run (batchQueryDist qs)).eval
      ((thresholdNetProto qs.length κ C).run (batchQueryDist qs)).eval = 1 := by
  have hzero : ((zeroNetProto κ C).run (batchQueryDist qs)).eval = PMF.pure false := by
    have hinit : (zeroNetProto κ C).init = pure () := rfl
    rw [Machine.eval_run_eq_bind_closeEval]
    uc_norm [hinit, batchQueryDist, liftNet, queryNet, zeroNetProto, StateT.run]
    exact PMF.bind_const _ _
  rw [hzero, eval_thresholdNetProto_batchQueryDist hne κ C]
  simp [Game.advantage, Game.succProbability]

/-- Stateless `2`-party ideal functionality returning `some false` on every party input. -/
@[expose] def zeroIdealFunc : IdealFunctionality 2 Unit Bool Unit Unit where
  State := Unit
  init _ _ := pure ()
  onInput _ _ := pure (some false)
  onBackdoor _ := pure ()

/-- Stateless `2`-party ideal functionality returning `some true` on party `0` and `some false` on
party `1`. -/
@[expose] def partyZeroBitFunc : IdealFunctionality 2 Unit Bool Unit Unit where
  State := Unit
  init _ _ := pure ()
  onInput i _ := pure (some (decide (i = 0)))
  onBackdoor _ := pure ()

private theorem advantage_party0_eq_one_of_eval {C : Finset (Fin 2)} (κ : ℕ)
    (prog : ProbOracleComp (protocolSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit)
      (RoutedNetR Bool Unit)) Bool)
    (heval : ∀ (F : IdealFunctionality 2 Unit Bool Unit Unit) (s0 : F.State),
      F.init κ C = pure s0 → ∀ b, (F.onInput 0 ()).run s0 = pure (some b, s0) →
        ((corruptRouter C (F.toProtocol κ C)).run prog).eval = PMF.pure b) :
    Game.advantage
      ((corruptRouter C (zeroIdealFunc.toProtocol κ C)).run prog).eval
      ((corruptRouter C (partyZeroBitFunc.toProtocol κ C)).run prog).eval = 1 := by
  rw [heval zeroIdealFunc () rfl false rfl, heval partyZeroBitFunc () rfl true rfl]
  simp [Game.advantage, Game.succProbability]

/-- **Corrupt-routing `= 1` separation on the adversary-routed net port:** when `0 ∈ C`, `1` query
`.inl (0, ())` on `liftNet` distinguishes `zeroIdealFunc` from `partyZeroBitFunc` with exact
`Game.advantage = 1` (whereas when `0 ∉ C`, they are `0`-error indistinguishable on the entire
routed network port via `corruptRouter_net_exact_indistinguishableWithin`). -/
theorem advantage_party0_mem_eq_one {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C)
    (κ : ℕ) :
    let prog : ProbOracleComp (protocolSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit)
        (RoutedNetR Bool Unit)) Bool :=
      liftNet (do
        let r ← queryNet (.inl (0, ()))
        return match r with | .inl (some b) => b | _ => false)
    Game.advantage
      ((corruptRouter C (zeroIdealFunc.toProtocol κ C)).run prog).eval
      ((corruptRouter C (partyZeroBitFunc.toProtocol κ C)).run prog).eval = 1 :=
  advantage_party0_eq_one_of_eval κ _ fun F s0 hs b hres => by
    rw [Machine.eval_run_eq_bind_closeEval]
    uc_norm! [show (corruptRouter C (F.toProtocol κ C)).init = pure s0 from hs, liftNet, queryNet,
      corruptRouter_handle_inr_inl_of_mem C _ hC,
      show (((F.toProtocol κ C).handle (.inl (0, ()))).run s0) =
        ProbOracleComp.sample (pure (some b, s0)) from congrArg ProbOracleComp.sample hres]

/-- **Honest-party `= 1` separation on `corruptRouter`:** when `0 ∉ C`, `1` query `queryParty 0
()` separates `zeroIdealFunc` from `partyZeroBitFunc` with exact `Game.advantage = 1` (whereas when
`0 ∈ C`, `corruptRouter_party_exact_indistinguishableWithin` gives `0` error). -/
theorem advantage_party0_notMem_eq_one {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∉ C) (κ : ℕ) :
    let prog : ProbOracleComp (protocolSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit)
        (RoutedNetR Bool Unit)) Bool :=
      queryParty 0 () >>= fun r => pure (r.getD false)
    Game.advantage
      ((corruptRouter C (zeroIdealFunc.toProtocol κ C)).run prog).eval
      ((corruptRouter C (partyZeroBitFunc.toProtocol κ C)).run prog).eval = 1 :=
  advantage_party0_eq_one_of_eval κ _ fun F s0 hs b hres => by
    rw [Machine.eval_run_eq_bind_closeEval]
    uc_norm! [show (corruptRouter C (F.toProtocol κ C)).init = pure s0 from hs, queryParty,
      corruptRouter_handle_inl_of_notMem C _ hC,
      show (((F.toProtocol κ C).handle (.inl (0, ()))).run s0) =
        ProbOracleComp.sample (pure (some b, s0)) from congrArg ProbOracleComp.sample hres]

end Sharpness

end Cslib.Crypto.Protocols.UC
