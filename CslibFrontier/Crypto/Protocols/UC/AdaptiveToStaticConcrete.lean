/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStatic
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.EmulationConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Call Budgets, Static-UC Transfers, and `= 1` Separation for `AdaptiveToStatic`

Original concrete-security infrastructure extending
`CslibFrontier.Crypto.Protocols.UC.AdaptiveToStatic` and
`CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete` in this library's snapshot, call-bounded,
fixed-`n`-party UC port model (#6043, #11047), complementing
`CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticSeparation`:

* **Concrete per-activation call budgets (`Machine.IsBounded`, `OracleComp.IsQueryBounded`):**
  non-polynomial `ℕ`-budget preservation for `AdaptiveAdversary.clampStatic`,
  `AdaptiveAdversary.ofStatic`, and the report-free static compiler
  `AdaptiveAdversary.toStaticUnit`.
* **Universe-polymorphic (`{Resource : Type*}`) concrete adaptive-to-static transfers:**
  - `ucGame_toStatic_eq_adaptiveWorld_ofStatic` equates `ucGame P.toStatic A` with
    `adaptiveWorld mode P (AdaptiveAdversary.ofStatic A C)` in both `.static` and `.adaptive`
    modes whenever `test.corrupted = C κ`.
  - `adaptiveEmulatesWithin_to_static_game` lifts `AdaptiveEmulatesWithin .static` directly to
    exact-error `Game.IndistinguishableWithin` on `adaptiveWorld .static` over arbitrary
    `{Resource : Type*}`, arbitrary `Within`, and arbitrary non-polynomial adversary schedules
    `qA : ℕ → ℕ` (with `S.NoNewCorrupt`; `.adaptive` hypotheses compose via
    `AdaptiveEmulatesWithin.static_of_adaptive`).
  - `adaptiveEmulatesWithin_to_staticUC_game` lifts `AdaptiveEmulatesWithin mode` (`.static` or
    `.adaptive`) to `ucGame P.toStatic A` against `adaptiveWorld mode Q S` with zero overhead shift.
  - For report-free `Unit`-view `.erasing` protocols `Q` (such as `IdealFunctionality.toAdaptive`
    with trivial `Unit` leakage), `AdaptiveAdversary.toStaticUnit` compiles any snapshot simulator
    into a genuine plain-UC static `ExecAdversary`
    (`exec_toStatic_eq_adaptiveExec_static_toStaticUnit`), yielding both `{Resource : Type*}`-
    polymorphic `Game.IndistinguishableWithin` on `ucGame P.toStatic A` vs. `ucGame Q.toStatic S_st`
    across arbitrary multi-corruption `Within` predicates without fixed-schedule `hCorrupt`
    (`adaptiveEmulatesWithin_to_ucGame_of_unitErasing`) and plain static
    `EmulatesWithin P.toStatic Q.toStatic`
    (`adaptiveEmulatesWithin_to_static_emulatesWithin_of_unitErasing`).
* **Sharp `= 1` adaptive-vs-static separation for `Unit`-view `.erasing` protocols:**
  whereas `CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticSeparation` separates snapshot
  `.static` from `.adaptive` emulation at `1`-party `View := Bool` with advantage `1 / 2`,
  `exists_unitErasing_static_eq_adaptive_advantage_one` strengthens the separation to `2`-party
  `Unit`-view `.erasing` protocols (covering plain static `EmulatesWithin P.toStatic Q.toStatic` as
  well as snapshot `AdaptiveEmulatesWithin .static`) with `0`-error static emulation (`Polynomial.X`
  overhead) and **exact advantage `1`** against every simulator `S` via a `3`-call adaptive
  environment. The witness relies on `AdaptiveProtocol`'s joint protocol state: corrupting party
  `0` runs a non-trivial `onCorrupt` hook that sets a shared bit which honest party `1` then
  reports, without any network message. Protocols with isolated per-party local states and a
  trivial `onCorrupt` hook are not covered by this witness.

## Main definitions

* `Cslib.Crypto.Protocols.UC.UCTest.toAdaptive`: lifts a static `UCTest` to an `AdaptiveTest`.
* `Cslib.Crypto.Protocols.UC.AdaptiveAdversary.toStaticUnit`: compiles a snapshot adversary for a
  `Unit`-view `.erasing` protocol into a plain-UC static `ExecAdversary`.

## Main results

* `Cslib.Crypto.Protocols.UC.AdaptiveAdversary.isBounded_clampStatic`,
  `Cslib.Crypto.Protocols.UC.AdaptiveAdversary.isBounded_ofStatic`,
  `Cslib.Crypto.Protocols.UC.AdaptiveAdversary.isBounded_toStaticUnit`: concrete non-polynomial
  call-budget preservation for adaptive-to-static lifting and clamping combinators.
* `Cslib.Crypto.Protocols.UC.ucGame_toStatic_eq_adaptiveWorld_ofStatic`,
  `Cslib.Crypto.Protocols.UC.exec_toStatic_eq_adaptiveExec_static_toStaticUnit`: exact game- and
  execution-level static/adaptive bridges.
* `Cslib.Crypto.Protocols.UC.adaptiveEmulatesWithin_to_static_game`,
  `Cslib.Crypto.Protocols.UC.adaptiveEmulatesWithin_to_staticUC_game`,
  `Cslib.Crypto.Protocols.UC.adaptiveEmulatesWithin_to_ucGame_of_unitErasing`,
  `Cslib.Crypto.Protocols.UC.adaptiveEmulatesWithin_to_static_emulatesWithin_of_unitErasing`:
  concrete `{Resource : Type*}`-polymorphic and plain-UC static transfers.
* `Cslib.Crypto.Protocols.UC.exists_unitErasing_static_eq_adaptive_advantage_one`: `2`-party
  `Unit`-view `.erasing` separation giving `0`-error static emulation and exact `= 1` adaptive
  advantage (`3` calls) against every simulator `S`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4.4 and 7.1–7.2 (J. ACM
  67(5), Art. 28, 2020; ePrint 2000/067 of Feb 11, 2020): background context for static vs.
  adaptive UC corruption models; all concrete call budgets, `toStaticUnit` compilation, and the
  `2`-party `Unit`-view `= 1` separation are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open OracleComp (sumHandler)
open scoped ENNReal NNReal

section ConcreteBudgetsAndUnlifting

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}

/-- Lift a static UC distinguisher bundle `UCTest` to an `AdaptiveTest` via
`Environment.toAdaptive` (never querying `.status`). -/
@[expose] def UCTest.toAdaptive (test : UCTest n In Out AdvQ AdvR) :
    AdaptiveTest n In Out AdvQ AdvR :=
  ⟨test.env.toAdaptive, test.aux⟩

/-- Concrete per-activation call-budget preservation for `AdaptiveAdversary.clampStatic`. -/
theorem AdaptiveAdversary.isBounded_clampStatic
    {A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR} {κ qA : ℕ}
    (hA : (A.machine κ).IsBounded qA) :
    (A.clampStatic.machine κ).IsBounded qA :=
  ⟨hA.1, fun q s =>
    OracleComp.IsCostBounded.interpret (fun
      | .inr (.corrupt i) => by
        dsimp only [sumHandler, Sum.elim_inr]
        split_ifs
        exacts [OracleComp.IsCostBounded.query _, OracleComp.IsCostBounded.pure _ 1]
      | .inl _ | .inr (.party _ _) | .inr (.net _) => .query _) (hA.2 q s)⟩

/-- Concrete per-activation call-budget preservation for `AdaptiveAdversary.ofStatic`. -/
theorem AdaptiveAdversary.isBounded_ofStatic
    {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR} {C : ℕ → Finset (Fin n)} {κ qA : ℕ}
    (hA : (A κ (C κ)).IsBounded qA) :
    ((AdaptiveAdversary.ofStatic (View := View) A C).machine κ).IsBounded qA :=
  ⟨hA.1, fun q s => by
    refine OracleComp.IsCostBounded.interpret (fun q' => ?_) (hA.2 q s)
    rcases q' with _ | (_ | _) <;>
      first | exact .query _ | exact (OracleComp.isCostBounded_map_iff ..).mpr (.query _)⟩

/-- Rewrite an adaptive network program with `View := Unit` to a plain-UC static routed-network
program under static corruption set `C₀`: `.party` and `.net` forward directly, while `.corrupt i`
is answered locally by the constant `.erasing` `Unit`-view report iff `i ∈ C₀`. -/
private def unliftStaticNetProgram (C₀ : Finset (Fin n)) {α : Type}
    (program : ProbOracleComp (netSpec (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR Unit)) α) :
    ProbOracleComp (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query (spec := probOracleSpec
        (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))) (Sum.inl k))
      fun q => match q with
        | .party i x =>
            (fun r => match r with | .inl out => .party out | .inr _ => .party none) <$>
              ProbOracleComp.query (spec := netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
                (.inl (i, x))
        | .corrupt i =>
            if i ∈ C₀ then pure (.corrupt (some { current := (), history := none }))
            else pure (.corrupt none)
        | .net nq =>
            (fun r => match r with | .inr r' => .net r' | .inl _ => .corrupt none) <$>
              ProbOracleComp.query (spec := netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
                (.inr nq))
    program

/-- Compile a snapshot `AdaptiveAdversary` targeting a `Unit`-view `.erasing` protocol into a
plain-UC static `ExecAdversary` (answering `.corrupt i` locally according to `C`). The compiled
adversary ignores `S.initial` and uses the static corruption set `C` it is run with. -/
def AdaptiveAdversary.toStaticUnit
    (S : AdaptiveAdversary n In Out NetQ NetR Unit AdvQ AdvR) :
    ExecAdversary n In Out NetQ NetR AdvQ AdvR :=
  fun κ C => {
    State := (S.machine κ).State
    init := (S.machine κ).init
    handle q s := unliftStaticNetProgram C (((S.machine κ).handle q).run s) }

private theorem unliftStaticNetProgram_isQueryBounded (C₀ : Finset (Fin n)) {α : Type}
    {program : ProbOracleComp (netSpec (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR Unit)) α}
    {m : ℕ} (h : OracleComp.IsQueryBounded program m) :
    OracleComp.IsQueryBounded (unliftStaticNetProgram C₀ program) m := by
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) h
  rcases q with _ | (_ | i | _)
  · exact .query _
  · exact (OracleComp.isCostBounded_map_iff ..).mpr (.query _)
  · dsimp only [sumHandler, Sum.elim_inr]
    split_ifs <;> exact OracleComp.IsCostBounded.pure _ 1
  · exact (OracleComp.isCostBounded_map_iff ..).mpr (.query _)

/-- Concrete per-activation call-budget preservation for `AdaptiveAdversary.toStaticUnit`. -/
theorem AdaptiveAdversary.isBounded_toStaticUnit
    {S : AdaptiveAdversary n In Out NetQ NetR Unit AdvQ AdvR} {κ qS : ℕ} {C : Finset (Fin n)}
    (hS : (S.machine κ).IsBounded qS) :
    (S.toStaticUnit κ C).IsBounded qS :=
  ⟨hS.1, fun q s => unliftStaticNetProgram_isQueryBounded C (hS.2 q s)⟩

/-- Exact `Game`-level bridge equating plain static UC `ucGame P.toStatic A` with snapshot
`adaptiveWorld mode P (AdaptiveAdversary.ofStatic A C)` in both `.static` and `.adaptive` modes
whenever `test.corrupted = C κ`. -/
theorem ucGame_toStatic_eq_adaptiveWorld_ofStatic (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : ℕ → Finset (Fin n)) (test : UCTest n In Out AdvQ AdvR) (κ : ℕ)
    (hC : test.corrupted = C κ) :
    ucGame P.toStatic A test κ =
      adaptiveWorld mode P (AdaptiveAdversary.ofStatic A C) test.toAdaptive κ := by
  rw [ucGame, adaptiveWorld, UCTest.toAdaptive, hC]
  cases mode
  · exact congrArg ProbComp.eval (adaptiveExec_static_ofStatic P A C test.env κ test.aux).symm
  · exact congrArg ProbComp.eval (adaptiveExec_adaptive_ofStatic P A C test.env κ test.aux).symm

private theorem runFrom_adaptiveRouter_static_liftUnlift {α β : Type}
    (Q : AdaptiveProtocol n In Out NetQ NetR Unit) (hmem : Q.memory = .erasing)
    (κ : ℕ) (C₀ : Finset (Fin n))
    (netProg : ProbOracleComp (netSpec (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR Unit)) α)
    (rs : AdaptiveRouterState (Q.machine κ).State Unit n) (hrs : rs.corrupted = C₀)
    (f g : α × AdaptiveRouterState (Q.machine κ).State Unit n → ProbOracleComp OracleSpec.empty β)
    (hfg : ∀ a rs', rs'.corrupted = C₀ → f (a, rs') = g (a, rs')) :
    ((adaptiveRouter .static Q κ C₀).runFrom
        (liftAdaptiveNet (liftStaticNetProgram (unliftStaticNetProgram C₀ netProg))) rs >>= f) =
      ((adaptiveRouter .static Q κ C₀).runFrom (liftAdaptiveNet netProg) rs >>= g) := by
  rw [liftAdaptiveNet, Machine.liftRightProgram, liftStaticNetProgram, unliftStaticNetProgram,
    OracleComp.interpret_interpret, OracleComp.interpret_interpret, OracleComp.interpret_sumHandler]
  let R := adaptiveRouter .static Q κ C₀
  refine Machine.runFrom_interpret_intertwine R R _
    (fun q => ProbOracleComp.query (spec := adaptiveProtocolSpec n In Out NetQ NetR Unit) (.inr q))
    (fun _ => True) (fun r₁ r₂ => r₁ = r₂ ∧ r₁.corrupted = C₀) netProg
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) rs rs ⟨rfl, hrs⟩
    f g (fun a r₁ _ ⟨heq, hC⟩ => heq ▸ hfg a r₁ hC) fun q r₁ _ _ _ _ ⟨rfl, hC⟩ hcont => by
      rcases q with ⟨i, x⟩ | i | nq
      swap
      · by_cases hi : i ∈ C₀ <;> simp only [hi, ↓reduceIte, OracleComp.interpret_pure] <;>
          uc_norm [R, adaptiveRouter, AdaptiveProtocol.corruptionReport, StateT.run, hC ▸ hi, hmem]
        all_goals exact hcont _ _ _ ⟨rfl, hC⟩
      all_goals
        simp only [OracleComp.interpret_map, ProbOracleComp.query, OracleComp.interpret_query,
          sumHandler, Machine.runFrom_map, Functor.map_map]
        rw [show R.runFrom (OracleComp.query (Sum.inr _)) r₁ = (R.handle _).run r₁ from
          Machine.runFrom_query R _ r₁]
        uc_norm [R, adaptiveRouter, StateT.run, Function.comp_def, Prod.map,
          AdaptiveNetR.toRoutedNetR]
      · split_ifs
        · uc_norm [Function.comp_def, Prod.map, AdaptiveNetR.toRoutedNetR]
          refine bind_congr fun p => ?_
          exact hcont (.party p.1) (Q.recordSnapshot κ p.2 r₁.corrupted r₁.trace) _ ⟨rfl, hC⟩
        · uc_norm [Function.comp_def, Prod.map, AdaptiveNetR.toRoutedNetR]
          exact hcont (.party none) _ _ ⟨rfl, hC⟩
      · refine bind_congr fun p => ?_
        exact hcont (.net p.1) _ _ ⟨rfl, hC⟩

/-- For any `Unit`-view `.erasing` protocol `Q`, compiling a snapshot adversary `S` via
`AdaptiveAdversary.toStaticUnit` preserves exact execution on every embedded static environment
`Z.toAdaptive` at static corruption set `C = S.initial κ`. -/
theorem exec_toStatic_eq_adaptiveExec_static_toStaticUnit
    (Q : AdaptiveProtocol n In Out NetQ NetR Unit) (hmem : Q.memory = .erasing)
    (S : AdaptiveAdversary n In Out NetQ NetR Unit AdvQ AdvR)
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec Q.toStatic S.toStaticUnit (S.initial κ) Z κ z =
      adaptiveExec .static Q S Z.toAdaptive κ z := by
  rw [← adaptiveExec_static_ofStatic Q S.toStaticUnit S.initial Z κ z]
  simp only [adaptiveExec, Machine.run, Machine.link]
  refine congrArg Machine.closeProgram ?_
  refine (sample_adaptiveExecMachine_init .static Q
      (AdaptiveAdversary.ofStatic S.toStaticUnit S.initial) κ _).trans
    (Eq.trans ?_ (sample_adaptiveExecMachine_init .static Q S κ _).symm)
  refine bind_congr fun s₀ => bind_congr fun sS =>
    runFrom_adaptiveExecMachine_intertwine .static .static Q
      (AdaptiveAdversary.ofStatic S.toStaticUnit S.initial) S κ Eq
      (fun a sS₁ _ rs _ _ hS hrs hcont => by
        subst hS
        dsimp only [AdaptiveAdversary.ofStatic, AdaptiveAdversary.toStaticUnit]
        exact runFrom_adaptiveRouter_static_liftUnlift Q hmem κ (S.initial κ)
          (((S.machine κ).handle a).run sS₁) rs hrs _ _ fun res rs' hrs' =>
          hcont res.1 res.2 res.2 rs' rfl hrs')
      (Z.toAdaptive κ z) sS sS rfl _ rfl

end ConcreteBudgetsAndUnlifting

section ConcreteStaticTransfers

variable {n : ℕ} {In Out NetQ₁ NetR₁ View₁ NetQ₂ NetR₂ View₂ AdvQ AdvR : Type}

/-- Universe-polymorphic (`{Resource : Type*}`) concrete `.static` transfer in the snapshot
router: `AdaptiveEmulatesWithin .static P Q g ε` yields for every concrete adversary `A` of
arbitrary non-polynomial budget `qA : ℕ → ℕ` a `NoNewCorrupt` simulator `S` of per-activation budget
`g.eval (κ + qA κ)` and exact-error `Game.IndistinguishableWithin` on `adaptiveWorld .static` under
any resource predicate `Within` bounded by `toCalls`. (Callers starting from
`AdaptiveEmulatesWithin .adaptive` compose directly via
`AdaptiveEmulatesWithin.static_of_adaptive`.) -/
theorem adaptiveEmulatesWithin_to_static_game
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesWithin .static P Q g ε)
    (A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    {Resource : Type*}
    {Within : ℕ → Resource → AdaptiveTest n In Out AdvQ AdvR → Prop}
    (toCalls : ℕ → Resource → ℕ)
    (hWithin : ∀ κ r test, Within κ r test → AdaptiveEnvWithin κ (toCalls κ r) test) :
    ∃ S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR,
      S.NoNewCorrupt ∧
      (∀ κ, (S.machine κ).IsBounded (g.eval (κ + qA κ))) ∧
      Game.IndistinguishableWithin (adaptiveWorld .static P A) (adaptiveWorld .static Q S)
        Within (fun κ r => ε (Polynomial.C (qA κ)) (Polynomial.C (toCalls κ r)) κ) := by
  obtain ⟨S, hS, hInd⟩ := adaptiveEmulatesWithin_to_game h A qA hA
  refine ⟨S.clampStatic, S.noNewCorrupt_clampStatic, fun κ => S.isBounded_clampStatic (hS κ),
    fun κ r test htest => ?_⟩
  rw [adaptiveWorld, adaptiveWorld, adaptiveExec_static_clampStatic]
  exact hInd κ (toCalls κ r) test (hWithin κ r test htest)

/-- Universe-polymorphic (`{Resource : Type*}`) exact-error transfer from
`AdaptiveEmulatesWithin mode` (for either `.static` or `.adaptive`) to plain static
`ucGame P.toStatic A` against `adaptiveWorld mode Q S` for any static adversary `A`, arbitrary
non-polynomial budget `qA : ℕ → ℕ`, and arbitrary static corruption schedule
`C : ℕ → Finset (Fin n)` (preserving exact `ε` with zero status-probe shift). -/
theorem adaptiveEmulatesWithin_to_staticUC_game {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesWithin mode P Q g ε)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (C : ℕ → Finset (Fin n))
    (qA : ℕ → ℕ) (hA : ∀ κ, (A κ (C κ)).IsBounded (qA κ))
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    (toCalls : ℕ → Resource → ℕ)
    (hCorrupt : ∀ κ r test, Within κ r test → test.corrupted = C κ)
    (hWithin : ∀ κ r test, Within κ r test → ucWithinCalls κ (toCalls κ r) test) :
    ∃ S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR,
      (∀ κ, (S.machine κ).IsBounded (g.eval (κ + qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame P.toStatic A)
        (fun test κ => adaptiveWorld mode Q S test.toAdaptive κ)
        Within (fun κ r => ε (Polynomial.C (qA κ)) (Polynomial.C (toCalls κ r)) κ) := by
  let Alift : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR :=
    AdaptiveAdversary.ofStatic A C
  obtain ⟨S, hS, hInd⟩ := adaptiveEmulatesWithin_to_game h Alift qA
    (fun κ => AdaptiveAdversary.isBounded_ofStatic (hA κ))
  refine ⟨S, hS, fun κ r test htest => ?_⟩
  rw [ucGame_toStatic_eq_adaptiveWorld_ofStatic mode P A C test κ (hCorrupt κ r test htest)]
  exact hInd κ (toCalls κ r) test.toAdaptive
    (isQueryBounded_liftPartyQuery (hWithin κ r test htest))

private def statusProbe (C₀ : Finset (Fin n)) : AdaptiveEnvironment n In Out AdvQ AdvR :=
  fun _ _ => do
    let C : Finset (Fin n) ←
      ProbOracleComp.query (spec := adaptiveExecSpec n In Out AdvQ AdvR) (.inl .status)
    pure (decide (C = C₀))

private theorem statusProbe_isQueryBounded (C₀ : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded
      (statusProbe (n := n) (In := In) (Out := Out) (AdvQ := AdvQ) (AdvR := AdvR) C₀ κ z) 1 :=
  (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 0) fun _ =>
    OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0

private theorem eval_static_status_probe_eq_pure {NetQ NetR View : Type}
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (C₀ : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (adaptiveExec .static P A (statusProbe C₀) κ z).eval =
      PMF.pure (decide (A.initial κ = C₀)) := by
  refine (congrArg Machine.closeEval
    (sample_adaptiveExecMachine_init .static P A κ _)).trans ?_
  rw [Machine.closeEval_bind]
  drop_uniform with s
  rw [Machine.closeEval_bind]
  drop_uniform with sA
  refine (congrArg (fun x => Machine.closeEval (Prod.fst <$> x))
    (Machine.runFrom_query_bind_of_pure (adaptiveExecMachine .static P A κ)
      (adaptiveExecMachine_handle_inl_status .static P A κ sA _)
      (fun (C : Finset (Fin n)) => pure (decide (C = C₀))))).trans ?_
  uc_norm [Machine.closeEval_pure, PMF.pure_bind]

private theorem initial_eq_of_static_status_lt_one
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR}
    {S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR}
    {κ : ℕ} {b : ℝ≥0} (hb : b < 1)
    (hstat : adaptiveAdvantage .static P Q A S (statusProbe (A.initial κ)) κ [] ≤ b) :
    S.initial κ = A.initial κ := by
  by_contra hne
  rw [adaptiveAdvantage, eval_static_status_probe_eq_pure,
    eval_static_status_probe_eq_pure] at hstat
  have h1 : Game.advantage (PMF.pure true) (PMF.pure false) = 1 :=
    Game.advantage_pure_of_ne (by decide)
  simp only [decide_true, decide_eq_false hne, h1] at hstat
  exact not_le_of_gt hb hstat

/-- Shared reduction behind the two `Unit`-view transfers: if `S` simulates `ofStatic A C` against
every adaptive environment within `q` calls at `κ` (error `e`), then `S.toStaticUnit` simulates `A`
against the static environment `Z` within `q` calls at `κ`. A budget of `0` gives advantage `0`;
otherwise the status probe forces `S.initial κ = C` when `e < 1`. -/
private theorem advantage_toStaticUnit_le
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ Unit} (hmem : Q.memory = .erasing)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (S : AdaptiveAdversary n In Out NetQ₂ NetR₂ Unit AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ q : ℕ) (z : List Bool)
    {e : ℝ≥0} (hZ : OracleComp.IsQueryBounded (Z κ z) q)
    (hS : ∀ (Z' : AdaptiveEnvironment n In Out AdvQ AdvR) (z' : List Bool),
      OracleComp.IsQueryBounded (Z' κ z') q →
      adaptiveAdvantage .static P Q (AdaptiveAdversary.ofStatic (View := View₁) A (fun _ => C))
        S Z' κ z' ≤ e) :
    advantage P.toStatic Q.toStatic A S.toStaticUnit C Z κ z ≤ e := by
  by_cases hge : 1 ≤ e
  · exact (Game.advantage_le_one _ _).trans hge
  rcases Nat.eq_zero_or_pos q with rfl | hpos
  · rw [advantage_eq_zero_of_isQueryBounded_zero _ _ _ _ _ _ _ _
      (hZ.of_le fun q => by cases q <;> simp)]
    exact zero_le
  have hinit : S.initial κ = C := initial_eq_of_static_status_lt_one (P := P) (Q := Q)
    (A := AdaptiveAdversary.ofStatic A (fun _ => C)) (not_le.mp hge)
    (hS (statusProbe C) [] ((statusProbe_isQueryBounded C κ []).mono hpos))
  have hQ : exec Q.toStatic S.toStaticUnit C Z κ z = adaptiveExec .static Q S Z.toAdaptive κ z :=
    hinit ▸ exec_toStatic_eq_adaptiveExec_static_toStaticUnit Q hmem S Z κ z
  rw [advantage, hQ, ← adaptiveExec_static_ofStatic P A (fun _ => C) Z κ z]
  exact hS Z.toAdaptive z (isQueryBounded_liftPartyQuery hZ)

/-- Universe-polymorphic (`{Resource : Type*}`) concrete static-to-plain-UC transfer for
`Unit`-view `.erasing` protocols `Q` (such as `IdealFunctionality.toAdaptive` with trivial `Unit`
leakage): `AdaptiveEmulatesWithin .static P Q g ε` yields a genuine plain-UC static `ExecAdversary`
`S_st` of per-activation budget `g.eval (κ + qA κ)` and exact-error
`Game.IndistinguishableWithin (ucGame P.toStatic A) (ucGame Q.toStatic S_st)` over any arbitrary
multi-corruption `Within` predicate (including `ucWithinCalls` directly, with no fixed corruption
schedule). Callers starting from `AdaptiveEmulatesWithin .adaptive` compose directly via
`AdaptiveEmulatesWithin.static_of_adaptive`. -/
theorem adaptiveEmulatesWithin_to_ucGame_of_unitErasing
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ Unit} (hmem : Q.memory = .erasing)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesWithin .static P Q g ε)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    (toCalls : ℕ → Resource → ℕ)
    (hWithin : ∀ κ r test, Within κ r test → ucWithinCalls κ (toCalls κ r) test) :
    ∃ S_st : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR,
      (∀ κ C', (S_st κ C').IsBounded (g.eval (κ + qA κ))) ∧
      Game.IndistinguishableWithin (ucGame P.toStatic A) (ucGame Q.toStatic S_st)
        Within (fun κ r => ε (Polynomial.C (qA κ)) (Polynomial.C (toCalls κ r)) κ) := by
  let ex (C : Finset (Fin n)) := adaptiveEmulatesWithin_to_game h
    (AdaptiveAdversary.ofStatic A (fun _ => C)) qA
    (fun κ => AdaptiveAdversary.isBounded_ofStatic (hA κ C))
  let S_st : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR :=
    fun κ C => (ex C).choose.toStaticUnit κ C
  refine ⟨S_st, fun κ C' => (ex C').choose.isBounded_toStaticUnit ((ex C').choose_spec.1 κ),
    fun κ r test htest => ?_⟩
  exact advantage_toStaticUnit_le hmem A (ex test.corrupted).choose test.corrupted test.env κ
    (toCalls κ r) test.aux (hWithin κ r test htest) fun Z' z' hZ' =>
      (ex test.corrupted).choose_spec.2 κ (toCalls κ r) ⟨Z', z'⟩ hZ'

/-- For any `Unit`-view `.erasing` protocol `Q`, `AdaptiveEmulatesWithin .static P Q g ε`
compiles directly to plain static UC emulation `EmulatesWithin P.toStatic Q.toStatic g ε` (with
zero status-probe shift). Callers starting from `AdaptiveEmulatesWithin .adaptive` compose
directly via `AdaptiveEmulatesWithin.static_of_adaptive`. -/
theorem adaptiveEmulatesWithin_to_static_emulatesWithin_of_unitErasing
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ Unit} (hmem : Q.memory = .erasing)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesWithin .static P Q g ε) :
    EmulatesWithin P.toStatic Q.toStatic g ε := by
  intro AdvQ AdvR A pA hA
  let ex (C : Finset (Fin n)) :=
    h AdvQ AdvR (AdaptiveAdversary.ofStatic A (fun _ => C)) pA (hA.ofStatic (fun _ => C))
  let S_st : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR :=
    fun κ C => (ex C).choose.toStaticUnit κ C
  refine ⟨S_st, g.comp (Polynomial.X + pA), fun κ C => ?_, fun κ => ?_, fun C Z pZ hZ κ z => ?_⟩
  · obtain ⟨pS, hS, hpS, _⟩ := (ex C).choose_spec
    have hle : pS.eval κ ≤ (g.comp (Polynomial.X + pA)).eval κ := by
      simpa only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using hpS κ
    exact ((ex C).choose.isBounded_toStaticUnit (hS κ)).mono hle
  · simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl]
  · obtain ⟨_, _, _, hadv⟩ := (ex C).choose_spec
    refine advantage_toStaticUnit_le hmem A (ex C).choose C Z κ (pZ.eval κ) z (hZ κ z)
      fun Z' z' hZ' => ?_
    let Zp : AdaptiveEnvironment n In Out AdvQ AdvR :=
      fun κ' z'' => if κ' = κ ∧ z'' = z' then Z' κ' z'' else pure false
    have hZp : Zp.PolyBounded pZ := fun κ' z'' => by
      dsimp only [Zp]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        exact hZ'
      · exact OracleComp.IsCostBounded.pure false (pZ.eval κ')
    have hpeq : ∀ {NetQ NetR View : Type} (R : AdaptiveProtocol n In Out NetQ NetR View)
        (B : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR),
        adaptiveExec .static R B Zp κ z' = adaptiveExec .static R B Z' κ z' :=
      fun R B => congrArg ((adaptiveExecMachine .static R B κ).run) (by simp only [Zp, and_self,
        ite_true])
    simpa only [adaptiveAdvantage, hpeq] using hadv Zp pZ hZp κ z'

end ConcreteStaticTransfers

section SharpAdaptiveSeparation

private def adaptLeakReal : AdaptiveProtocol 2 Unit Bool Unit Unit Unit where
  machine _ := {
    State := Bool × Bool
    init := pure (false, false)
    handle
      | .inl (i, _), (act0, leaked) =>
          if i = 0 then pure (none, (true, leaked))
          else pure (some leaked, (act0, leaked))
      | .inr _, s => pure ((), s) }
  view _ _ _ := ()
  onCorrupt _ i s := if i = 0 then (s.1, s.2 || s.1) else s
  memory := .erasing

private def adaptLeakIdeal : AdaptiveProtocol 2 Unit Bool Unit Unit Unit where
  machine _ := {
    State := Unit
    init := pure ()
    handle
      | .inl (i, _), _ => if i = 0 then pure (none, ()) else pure (some false, ())
      | .inr _, _ => pure ((), ()) }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

private def adaptLeakEnv :
    AdaptiveEnvironment 2 Unit Bool (AdaptiveNetQ 2 Unit Unit) (AdaptiveNetR Bool Unit Unit) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query
      (spec := adaptiveExecSpec 2 Unit Bool (AdaptiveNetQ 2 Unit Unit)
        (AdaptiveNetR Bool Unit Unit))
      (Sum.inl (AdaptivePartyQ.party (0 : Fin 2) ()))
    let _ ← ProbOracleComp.query
      (spec := adaptiveExecSpec 2 Unit Bool (AdaptiveNetQ 2 Unit Unit)
        (AdaptiveNetR Bool Unit Unit))
      (Sum.inr (AdaptiveNetQ.corrupt (NetQ := Unit) (0 : Fin 2)))
    let out : Option Bool ← ProbOracleComp.query
      (spec := adaptiveExecSpec 2 Unit Bool (AdaptiveNetQ 2 Unit Unit)
        (AdaptiveNetR Bool Unit Unit))
      (Sum.inl (AdaptivePartyQ.party (1 : Fin 2) ()))
    pure (out == some true)

private theorem adaptLeakEnv_withinCalls (κ : ℕ) (z : List Bool) :
    AdaptiveEnvWithin κ 3 ⟨adaptLeakEnv, z⟩ :=
  (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 2) fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
        OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0

private theorem adaptiveExec_static_adaptLeak_eq {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 2 Unit Bool Unit Unit Unit AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 Unit Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    adaptiveExec .static adaptLeakReal A Z κ z = adaptiveExec .static adaptLeakIdeal A Z κ z := by
  simp only [adaptiveExec, Machine.run, Machine.link]
  refine congrArg Machine.closeProgram
    ((sample_adaptiveExecMachine_init .static adaptLeakReal A κ _).trans
      (Eq.trans ?_ (sample_adaptiveExecMachine_init .static adaptLeakIdeal A κ _).symm))
  uc_norm [adaptLeakReal, adaptLeakIdeal]
  refine bind_congr fun sA => ?_
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  let M₁ := adaptiveExecMachine .static adaptLeakReal A κ
  let M₂ := adaptiveExecMachine .static adaptLeakIdeal A κ
  let R₁ := adaptiveRouter .static adaptLeakReal κ (A.initial κ)
  let R₂ := adaptiveRouter .static adaptLeakIdeal κ (A.initial κ)
  have hinit : (adaptLeakReal.applyInitialCorruptions κ (A.initial κ) (false, false)).2 =
      false := by simp [AdaptiveProtocol.applyInitialCorruptions, adaptLeakReal,
        List.finRange_succ, List.finRange_zero]
  refine Machine.runFrom_intertwine M₁ M₂ (fun _ => True)
    (fun x₁ x₂ => x₁.1 = x₂.1 ∧ x₁.2.corrupted = x₂.2.corrupted ∧ x₁.2.inner.2 = false) (Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) _ _ ⟨rfl, rfl, hinit⟩
    _ _ (fun _ _ _ _ => rfl)
    fun q ⟨sA₁, r₁⟩ ⟨sA₂, r₂⟩ k₁ k₂ _ ⟨hSA, hC, hl⟩ hcont => by
      dsimp only at hSA hC hl; subst hSA
      rcases q with (⟨i, u⟩ | _) | a
      · rw [show (M₁.handle (.inl (.party i u))).run (sA₁, r₁) = _ from
          adaptiveExecMachine_handle_inl_party .., show (M₂.handle (.inl (.party i u))).run
          (sA₁, r₂) = _ from adaptiveExecMachine_handle_inl_party ..]
        rw [show r₁.inner = (r₁.inner.1, false) from Prod.ext rfl hl]
        uc_norm [adaptLeakReal, adaptLeakIdeal, AdaptiveProtocol.recordSnapshot, StateT.run, hC]
        split_ifs <;> exact hcont _ (sA₁, _) (sA₁, _)
          ⟨rfl, by first | rfl | exact hC, by first | rfl | exact hl⟩
      · rw [show (M₁.handle (.inl .status)).run (sA₁, r₁) = _ from
          adaptiveExecMachine_handle_inl_status .., show (M₂.handle (.inl .status)).run
          (sA₁, r₂) = _ from adaptiveExecMachine_handle_inl_status ..]
        uc_norm [hC]
        exact hcont r₂.corrupted _ _ ⟨rfl, hC, hl⟩
      · dsimp only [M₁, M₂, adaptiveExecMachine, Machine.comp, liftAdaptiveAdversary,
          Machine.liftRight, StateT.run]
        let np := liftAdaptiveNet (n := 2) (In := Unit) (Out := Bool)
          (((A.machine κ).handle a).run sA₁)
        refine Eq.trans (bind_map_left _ _ _) (Eq.trans ?_ (bind_map_left _ _ _).symm)
        refine Machine.runFrom_intertwine R₁ R₂ (fun _ => True)
          (fun r₁ r₂ => r₁.corrupted = r₂.corrupted ∧ r₁.inner.2 = false) np
          (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) r₁ r₂ ⟨hC, hl⟩
          _ _ (fun res r₁' r₂' ⟨hC', hl'⟩ => hcont res.1 (res.2, r₁') (res.2, r₂') ⟨rfl, hC', hl'⟩)
          fun rq r₁' r₂' _ _ _ ⟨hC', hl'⟩ hrc => by
            rcases hrin' : r₁'.inner with ⟨act0', leaked'⟩
            have hleaked' : leaked' = false := (congrArg Prod.snd hrin').symm.trans hl'
            have hmem : (PartyMemory.erasing = PartyMemory.nonErasing) ↔ False := by decide
            rcases rq with (⟨i, _⟩ | _) | (⟨i, _⟩ | i | _) <;> uc_norm [R₁, R₂, adaptiveRouter,
              adaptLeakReal, adaptLeakIdeal, AdaptiveProtocol.corruptionReport,
              AdaptiveProtocol.recordSnapshot, StateT.run, hC', hrin', hleaked', hmem]
            · split_ifs <;> exact hrc _ _ _ ⟨by first | rfl | exact hC', by first | rfl | exact hl'⟩
            · exact hrc r₂'.corrupted _ _ ⟨hC', hl'⟩
            · split_ifs <;> exact hrc _ _ _ ⟨by first | rfl | exact hC', by first | rfl | exact hl'⟩
            · simp only [↓reduceIte]
              split_ifs <;> exact hrc _ _ _ ⟨hC', hl'⟩
            · exact hrc (.net ()) _ _ ⟨rfl, rfl⟩

private theorem adaptiveEmulatesWithin_static_adaptLeak :
    AdaptiveEmulatesWithin .static adaptLeakReal adaptLeakIdeal Polynomial.X (fun _ _ _ => 0) :=
  fun _ _ A pA hA =>
    ⟨A, pA, hA, fun κ => by simp only [Polynomial.eval_X]; omega, fun Z _ _ κ z => by
      rw [adaptiveAdvantage, adaptiveExec_static_adaptLeak_eq]
      exact (Game.advantage_self _).le⟩

private theorem eval_adaptiveExec_adaptLeak_real (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive adaptLeakReal (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      adaptLeakEnv κ z).eval = PMF.pure true := by
  rw [adaptiveExec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  uc_norm [adaptiveRouter, adaptLeakReal, AdaptiveProtocol.applyInitialCorruptions,
    AdaptiveProtocol.corruptionReport, AdaptiveProtocol.recordSnapshot, adaptLeakEnv,
    Finset.mem_insert, Finset.notMem_empty, or_self, h10, ↓reduceIte, StateT.run,
    Machine.closeEval_pure, PMF.pure_bind, List.finRange_succ, List.finRange_zero]

private theorem eval_adaptiveExec_adaptLeak_ideal
    (S : AdaptiveAdversary 2 Unit Bool Unit Unit Unit
      (AdaptiveNetQ 2 Unit Unit) (AdaptiveNetR Bool Unit Unit))
    (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive adaptLeakIdeal S adaptLeakEnv κ z).eval = PMF.pure false := by
  rw [adaptiveExec, Machine.eval_run_eq_bind_closeEval]
  drop_uniform with s
  rw [adaptLeakEnv, Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
  drop_uniform with x
  rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
  drop_uniform with p
  rcases p with ⟨_, sS, rs⟩
  uc_norm! [adaptiveExecMachine_handle_inl_party]
  by_cases h1 : (1 : Fin 2) ∈ rs.corrupted <;>
    uc_norm [adaptLeakIdeal, StateT.run, h1, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      Machine.closeEval_pure, PMF.pure_bind]

/-- **Exact `= 1` adaptive-vs-static separation for `Unit`-view `.erasing` protocols:** there
exist `2`-party `.erasing` protocols `P, Q` with `View := Unit` and a deterministic `3`-call
adaptive environment `Z` such that `P` emulates `Q` with `0` error and overhead `Polynomial.X` in
both snapshot `.static` mode and plain static UC (`P.toStatic` vs. `Q.toStatic`), yet against
`adaptiveDummyAdversary (fun _ => ∅) Unit Unit`, `Z` distinguishes `P` from `(Q, S)` in
`.adaptive` mode with **exact advantage `1`** against every (even unbounded, randomized) simulator
`S`. In the witness, corrupting party `0` runs a non-trivial `onCorrupt` hook that updates joint
protocol state read by honest party `1`; the separation therefore concerns protocols with shared
state rather than isolated per-party local states. -/
theorem exists_unitErasing_static_eq_adaptive_advantage_one :
    ∃ (P Q : AdaptiveProtocol 2 Unit Bool Unit Unit Unit)
      (Z : AdaptiveEnvironment 2 Unit Bool
        (AdaptiveNetQ 2 Unit Unit) (AdaptiveNetR Bool Unit Unit)),
      P.memory = .erasing ∧ Q.memory = .erasing ∧
      AdaptiveEmulatesWithin .static P Q Polynomial.X (fun _ _ _ => 0) ∧
      EmulatesWithin P.toStatic Q.toStatic Polynomial.X (fun _ _ _ => 0) ∧
      (∀ κ z, AdaptiveEnvWithin κ 3 ⟨Z, z⟩) ∧
      ∀ (S : AdaptiveAdversary 2 Unit Bool Unit Unit Unit
          (AdaptiveNetQ 2 Unit Unit) (AdaptiveNetR Bool Unit Unit))
        (κ : ℕ) (z : List Bool),
        Game.advantage
          (adaptiveWorld .adaptive P (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) ⟨Z, z⟩ κ)
          (adaptiveWorld .adaptive Q S ⟨Z, z⟩ κ) = 1 := by
  refine ⟨adaptLeakReal, adaptLeakIdeal, adaptLeakEnv, rfl, rfl,
    adaptiveEmulatesWithin_static_adaptLeak,
    adaptiveEmulatesWithin_to_static_emulatesWithin_of_unitErasing rfl
      adaptiveEmulatesWithin_static_adaptLeak,
    adaptLeakEnv_withinCalls, fun S κ z => ?_⟩
  rw [adaptiveWorld, adaptiveWorld, eval_adaptiveExec_adaptLeak_real,
    eval_adaptiveExec_adaptLeak_ideal]
  exact Game.advantage_pure_of_ne (by decide)

end SharpAdaptiveSeparation

end Cslib.Crypto.Protocols.UC

end
