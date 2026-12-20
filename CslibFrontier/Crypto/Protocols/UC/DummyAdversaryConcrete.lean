/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.CompositionConcrete
public import CslibFrontier.Crypto.Protocols.UC.EmulationConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete dummy-adversary bridges and multiplicative call-budget sharpness

Concrete `Game.IndistinguishableWithin` bridges and call-budget sharpness complementing
`CslibFrontier.Crypto.Protocols.UC.ConcreteCalls`,
`CslibFrontier.Crypto.Protocols.UC.EmulationConcrete`,
`CslibFrontier.Crypto.Protocols.UC.CompositionConcrete`, and
`CslibFrontier.Crypto.Protocols.UC.DummyAdversary` in the statistical,
unbounded-local-computation, fixed-`n`-party, static-corruption, pull-only UC port model
(#6043, #11047):

* Bridges connecting `EmulatesBlackBoxWithin` and asymptotic `EmulatesDummy` with concrete
  `Game.IndistinguishableWithin` under `ucWithinCalls` (`emulatesBlackBoxWithin_to_game`,
  `emulatesDummy_of_game`), complementing `emulatesDummyWithin_to_game` /
  `emulatesDummyWithin_of_game` in `CslibFrontier.Crypto.Protocols.UC.ConcreteCalls` and
  `emulatesWithin_to_game` / `emulatesWithin_of_game` / `emulates_of_game` in
  `CslibFrontier.Crypto.Protocols.UC.EmulationConcrete`.
* Exact `0`-vs-`1` quantitative sharpness of the multiplicative `qZ * qA` call-budget blowup: for
  all `m, k : ℕ`, `netThreshProto (m * k)` is `0`-indistinguishable from `falseStepProto` against
  every dummy-adversary test making `qD ≤ m * k` external queries for any static corruption set
  `C` (`netThreshProto_dummy_indistinguishableWithin`, directly compatible with
  `compSim_indistinguishableWithin`), whereas the `k`-bounded adversary `repeatNetAdv k` and
  `(m + 1)`-call environment `stepAndPollEnv m` (generalizing `probeSimEnv` at `m = 1`) achieve
  advantage `1` against every (possibly unbounded) simulator at `C = ∅`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.stepAndPollEnv`: environment making `m` adversary queries via
  `repeatQuery` before polling party `0`.

## Main results

* `Cslib.Crypto.Protocols.UC.emulatesBlackBoxWithin_to_game`,
  `Cslib.Crypto.Protocols.UC.emulatesDummy_of_game`: bridges connecting `EmulatesBlackBoxWithin`
  and `EmulatesDummy` with concrete `Game.IndistinguishableWithin` under `ucWithinCalls`.
* `Cslib.Crypto.Protocols.UC.stepAndPollEnv_withinCalls`: exact `m + 1` call-budget certificate
  for `stepAndPollEnv m`.
* `Cslib.Crypto.Protocols.UC.exec_netThreshProto_dummy_eq_falseStep_of_le`,
  `Cslib.Crypto.Protocols.UC.netThreshProto_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.advantage_netThreshProto_stepAndPoll_eq_one`: exact `0` vs `1`
  quantitative separation establishing sharpness of the multiplicative environment-times-adversary
  call-budget blowup.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal

/-! ### Concrete `Game.IndistinguishableWithin` bridges -/

section ConcreteBridges

/-- Every `EmulatesBlackBoxWithin` witness yields concrete `Game.IndistinguishableWithin`
security under `ucWithinCalls` for every call-bounded adversary. -/
theorem emulatesBlackBoxWithin_to_game {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : EmulatesBlackBoxWithin π φ pD ε) :
    ∃ S_D : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
        (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂),
      (∀ κ C, (S_D κ C).IsBounded (pD.eval κ)) ∧
        ∀ {AdvQ AdvR : Type} (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
          {qA : ℕ → ℕ}, (∀ κ C, (A κ C).IsBounded (qA κ)) →
            Game.IndistinguishableWithin (ucGame π A) (ucGame φ (compSim S_D A))
              ucWithinCalls (fun κ qZ => ε (Polynomial.C (qA κ)) (Polynomial.C qZ) κ) := by
  obtain ⟨S_D, hSD, hadv⟩ := h
  refine ⟨S_D, hSD, fun A qA hA κ qZ test hZ => ?_⟩
  let A_fix : ExecAdversary n In Out NetQ₁ NetR₁ _ _ := fun _ _ => A κ test.corrupted
  let Z_fix : Environment n In Out _ _ := fun _ _ => test.env κ test.aux
  have hA_fix : A_fix.PolyBounded (Polynomial.C (qA κ)) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hA κ test.corrupted
  have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  exact hadv _ _ A_fix (Polynomial.C (qA κ)) hA_fix test.corrupted Z_fix (Polynomial.C qZ)
    hZ_fix κ test.aux

/-- Lift concrete `ucWithinCalls` dummy-adversary indistinguishability with polynomially bounded
`S_D` and negligible error along every polynomial schedule `pZ` to asymptotic `EmulatesDummy`. -/
theorem emulatesDummy_of_game {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {S_D : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)}
    {qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hqD : PolynomiallyBounded qD) (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hInd : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε)
    (hNeg : ∀ pZ : Polynomial ℕ, Negligible (fun κ => ε κ (pZ.eval κ))) :
    EmulatesDummy π φ := by
  obtain ⟨pD, hpD⟩ := Cslib.PolynomiallyBounded.exists_polynomial_le hqD
  exact ⟨S_D, pD, fun κ C => (hSD κ C).mono (hpD κ).2, fun pZ =>
    ⟨fun κ => ε κ (pZ.eval κ), hNeg pZ,
      fun C Z hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (hZ κ z)⟩⟩

end ConcreteBridges

/-! ### Quantitative sharpness of the multiplicative `qZ * qA` call-budget blowup -/

section Sharpness

/-- Distinguishing environment that makes `m` sequential adversary queries via `repeatQuery`, polls
party `0`, and accepts iff party `0` outputs `some true`. Generalizes `probeSimEnv` (`m = 1`). -/
def stepAndPollEnv (m : ℕ) : Environment 1 Unit Bool Unit Unit :=
  fun _ _ => do
    repeatQuery (spec := execSpec 1 Unit Bool Unit Unit) (.inr ()) m
    let out ← queryParty 0 ()
    pure (decide (out = some true))

/-- `stepAndPollEnv m` makes at most `m + 1` calls in total for every parameter and auxiliary
input. -/
theorem stepAndPollEnv_withinCalls (m κ : ℕ) (C : Finset (Fin 1)) (z : List Bool) :
    ucWithinCalls κ (m + 1) ⟨C, stepAndPollEnv m, z⟩ := by
  dsimp only [ucWithinCalls, stepAndPollEnv]
  refine (repeatQuery_isQueryBounded (spec := execSpec 1 Unit Bool Unit Unit) (.inr ()) m).bind
    fun _ => ?_
  exact (OracleComp.IsCostBounded.query
    (spec := probOracleSpec (execSpec 1 Unit Bool Unit Unit))
    (Sum.inr (Sum.inl (0, ())))).bind
    fun out => OracleComp.IsCostBounded.pure (decide (out = some true)) 0

/-- Every dummy-adversary environment making `qD ≤ N` external oracle queries (with arbitrarily
many private random coins) sees identical output distributions between `netThreshProto N` and
`falseStepProto` for any static corruption set `C`. -/
theorem exec_netThreshProto_dummy_eq_falseStep_of_le (N qD : ℕ) (C : Finset (Fin 1))
    (Z : Environment 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
    (κ : ℕ) (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) qD) (hle : qD ≤ N) :
    (exec (netThreshProto N) (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
        C Z κ z).eval =
      (exec falseStepProto
        (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)) C Z κ z).eval := by
  rw [exec_dummyAdversary, exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval,
    Machine.eval_run_eq_bind_closeEval]
  uc_norm [show (corruptRouter C (netThreshProto N κ C)).init = pure (0 : ℕ) from rfl,
    show (corruptRouter C (falseStepProto κ C)).init = pure () from rfl, Machine.closeEval_runFrom]
  let o₁ (q : Fin 1 × Unit ⊕ RoutedNetQ 1 Unit Unit) (s : ℕ) :=
    Machine.closeEval (α := execSpec 1 Unit Bool _ _ q × ℕ)
      (((corruptRouter C (netThreshProto N κ C)).handle q).run s)
  let o₂ (q : Fin 1 × Unit ⊕ RoutedNetQ 1 Unit Unit) (s : Unit) :=
    Machine.closeEval (α := execSpec 1 Unit Bool _ _ q × Unit)
      (((corruptRouter C (falseStepProto κ C)).handle q).run s)
  have hcomm := (ProbOracleComp.IsQueryBounded.run_interpret_bind_comm_of_invariant
      o₁ (fun _ : Unit => o₂) (fun _ : ℕ => PMF.pure ()) (fun _ : ℕ => ())
      (fun rem s => s + rem ≤ N) (fun _ _ h => by omega)
      (fun rem q s hinv => by
        have hp₁ (i : Fin 1) : ((netThreshProto N κ C).handle (.inl (i, ()))).run s =
            pure (some false, s) := by
          change (pure (some (decide (N ≤ s)), s) : ProbOracleComp OracleSpec.empty _) = _
          rw [decide_eq_false (by omega)]
        have hp₂ (i : Fin 1) : ((falseStepProto κ C).handle (.inl (i, ()))).run () =
            pure (some false, ()) := by
          uc_norm [falseStepProto, StateT.run]
        have hval : ∃ r s', s' ≤ s + 1 ∧
            ((corruptRouter C (netThreshProto N κ C)).handle q).run s = pure (r, s') ∧
            ((corruptRouter C (falseStepProto κ C)).handle q).run () = pure (r, ()) := by
          rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩
          · by_cases hi : i ∈ C
            · exact ⟨none, s, Nat.le_succ s, by uc_norm [corruptRouter_handle_inl_of_mem C _ hi],
                by uc_norm [corruptRouter_handle_inl_of_mem C _ hi]⟩
            · exact ⟨some false, s, Nat.le_succ s,
                by uc_norm! [corruptRouter_handle_inl_of_notMem C _ hi, hp₁],
                by uc_norm! [corruptRouter_handle_inl_of_notMem C _ hi, hp₂]⟩
          · by_cases hi : i ∈ C
            · exact ⟨.inl (some false), s, Nat.le_succ s,
                by uc_norm! [corruptRouter_handle_inr_inl_of_mem C _ hi, hp₁],
                by uc_norm! [corruptRouter_handle_inr_inl_of_mem C _ hi, hp₂]⟩
            · exact ⟨.inl none, s, Nat.le_succ s,
                by uc_norm [corruptRouter_handle_inr_inl_of_notMem C _ hi],
                by uc_norm [corruptRouter_handle_inr_inl_of_notMem C _ hi]⟩
          · exact ⟨.inr (), s + 1, le_rfl,
              by uc_norm [corruptRouter, routeNet_inr, netThreshProto, StateT.run],
              by uc_norm [corruptRouter, routeNet_inr, falseStepProto, StateT.run]⟩
        rcases hval with ⟨r, s', hs', h₁, h₂⟩
        refine ⟨by simp [o₁, o₂, h₁, h₂], fun ans t hm => ?_⟩
        have hteq : t = s' := (by simpa [o₁, h₁] using hm : ans = r ∧ t = s').2
        omega)
      hZ (by omega : (0 : ℕ) + qD ≤ N)).1
  change (ProbOracleComp.runWith o₁ (Z κ z) 0).map Prod.fst =
    (ProbOracleComp.runWith o₂ (Z κ z) ()).map Prod.fst
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
    congrArg (PMF.map fun t => t.2.1) hcomm

/-- `netThreshProto N` and `falseStepProto` are `ucWithinCalls`-indistinguishable against the
dummy adversary with error `0` for `qD ≤ N` (and trivial bound `1` otherwise), for all static
corruption sets `C`. This plugs directly into `compSim_indistinguishableWithin`. -/
theorem netThreshProto_dummy_indistinguishableWithin (N : ℕ) :
    Game.IndistinguishableWithin
      (ucDummyGame (netThreshProto N))
      (ucGame falseStepProto (dummyAdversary 1 _ _))
      ucWithinCalls
      (fun _ qD => if qD ≤ N then 0 else 1) := by
  intro κ qD test hZ
  by_cases hle : qD ≤ N
  · simp only [hle, ↓reduceIte, nonpos_iff_eq_zero]
    rw [ucDummyGame, ucGame, ucGame, exec_netThreshProto_dummy_eq_falseStep_of_le N qD
        test.corrupted test.env κ test.aux (hZ.of_le fun q => by cases q <;> simp) hle,
      Game.advantage_self]
  · simp only [hle, ↓reduceIte]
    exact Game.advantage_le_one _ _

private theorem runFrom_repeatQuery_netThresh (N m k κ s : ℕ) :
    (execMachine (netThreshProto N) (repeatNetAdv k) κ ∅).runFrom
      (repeatQuery (spec := execSpec 1 Unit Bool Unit Unit) (.inr ()) m) ((), (s : ℕ)) =
      pure ((), ((), (s + m * k : ℕ))) := by
  induction m generalizing s with
  | zero =>
    simp only [repeatQuery, Nat.zero_mul, Nat.add_zero]
    exact Machine.runFrom_pure _ _ _
  | succ m ih =>
    uc_norm! [repeatQuery, execMachine_handle_inr, liftNet_repeatNetAdv_handle,
      corruptRouter_netThresh_runFrom_repeatQuery, ih (s + k),
      show s + k + m * k = s + (m + 1) * k by ring]

private theorem eval_exec_netThreshProto_stepAndPoll (m k κ : ℕ) (z : List Bool) :
    (exec (netThreshProto (m * k)) (repeatNetAdv k) ∅ (stepAndPollEnv m) κ z).eval =
      PMF.pure true := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hinit : (execMachine (netThreshProto (m * k)) (repeatNetAdv k) κ ∅).init.eval =
      PMF.pure (((), (0 : ℕ)) :
        (execMachine (netThreshProto (m * k)) (repeatNetAdv k) κ ∅).State) := by
    simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      repeatNetAdv, netThreshProto]
  have hp : ((netThreshProto (m * k) κ ∅).handle (.inl (0, ()))).run (m * k) =
      pure (some true, m * k) := by
    change (pure (some (decide (m * k ≤ m * k)), m * k) : ProbOracleComp OracleSpec.empty _) = _
    simp
  dsimp only [stepAndPollEnv, queryParty]
  uc_norm! [hinit, runFrom_repeatQuery_netThresh, Nat.zero_add,
    execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0), hp]

private theorem eval_exec_falseStep_stepAndPoll (m κ : ℕ) (z : List Bool)
    (S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit) :
    (exec falseStepProto S ∅ (stepAndPollEnv m) κ z).eval = PMF.pure false := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  drop_uniform with s
  dsimp only [stepAndPollEnv, queryParty]
  uc_norm
  drop_uniform with x
  have hfalse : ((falseStepProto κ ∅).handle (.inl (0, ()))).run x.2.2 =
      (fun b => (some b, ())) <$> ProbOracleComp.sample (pure false) := rfl
  uc_norm! [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0), hfalse]

/-- Exact `= 1` multiplicative call-budget separation: for all `m, k : ℕ` and every (possibly
unbounded) simulator `S`, the `k`-bounded adversary `repeatNetAdv k` and `(m + 1)`-call
environment `stepAndPollEnv m` distinguish `netThreshProto (m * k)` from `falseStepProto` with
advantage `1` at `C = ∅`, even though every `qD ≤ m * k`-call dummy-adversary test sees
advantage `0` (`netThreshProto_dummy_indistinguishableWithin`). -/
theorem advantage_netThreshProto_stepAndPoll_eq_one (m k : ℕ)
    (S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit) (κ : ℕ) (z : List Bool) :
    advantage (netThreshProto (m * k)) falseStepProto
      (repeatNetAdv k) S ∅ (stepAndPollEnv m) κ z = 1 := by
  rw [advantage, eval_exec_netThreshProto_stepAndPoll, eval_exec_falseStep_stepAndPoll,
    Game.advantage_pure_false, Game.succProbability]
  simp

end Sharpness

end Cslib.Crypto.Protocols.UC
