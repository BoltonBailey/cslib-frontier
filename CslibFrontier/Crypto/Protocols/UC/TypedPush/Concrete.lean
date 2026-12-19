/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Simulation

/-!
# Concrete Step-Budget Security and Burst Transfers for `UC.TypedPush`

This module equips the statically typed single-token push runtime (`UC.TypedPush`) with concrete,
non-asymptotic `Game.IndistinguishableWithin` and `Game.SuccWithin` characterizations over
explicit step budgets `fuel` (`n : ℕ`) and arbitrary resource predicates `{Resource : Type*}`.

All theorems are original library infrastructure in the statistical, unbounded-local-computation,
call-bounded, single-token push runtime (`CslibFrontier.Crypto.Protocols.UC.TypedPush.Link`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.Simulation`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridge`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete`; no cited quantitative theorem).
Concrete sharpness and boundary witnesses (sub-`k` burst scaling and exact `m / (d + 1)`
non-halting tail loss) are verified in the `UCTypedPushSimulation` test suite.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.typedPushGame`: concrete Boolean `(exec S aux fuel).eval`
  game for a closed `TypedSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.typedPushTimeoutGame`: concrete timeout-indicator game
  recording whether `(run S aux fuel).eval` has not yet decided (`none`).
* `Cslib.Crypto.Protocols.UC.TypedPush.ucTypedPushGame`: `Game` adapter for `ucTypedPushSystem`
  embedded from pull-based `UC.exec` via
  `CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.typedPush_fuel_indistinguishableWithin`: two-fuel truncation
  bound over arbitrary `{Resource : Type*}` and `Within`.
* `Cslib.Crypto.Protocols.UC.TypedPush.typedPush_reindexSystem_indistinguishableWithin`: exact
  zero-error equivalence under node-index equivalences `e : Node₁ ≃ Node₂`.
* `Cslib.Crypto.Protocols.UC.TypedPush.typedPush_burstSim_indistinguishableWithin`,
  `typedPush_burstSim_one_indistinguishableWithin`: concrete `k * n` step-budget scaling under
  `BurstSim S₁ S₂ k` with explicit timeout tail loss, and exact `k = 1` equivalence.
* `Cslib.Crypto.Protocols.UC.TypedPush.ucTypedPushGame_indistinguishableWithin_ucGame`,
  `ucTypedPushGame_indistinguishableWithin`,
  `ucTypedPushGame_compSim_indistinguishableWithin`: concrete pull-to-push step transfers lifting
  `ucGame` and `compSim` realizations over
  `CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean` using `ucPullBridgeFuel`.

## Interface lemmas

`eval_typedPushGame_true`, `eval_typedPushTimeoutGame_true`, `ucTypedPushGame_eq_ucGame`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation).
* Original concrete `Game.IndistinguishableWithin` infrastructure over `UC.TypedPush`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

section GamesAndTruncation

variable {Node : Type} [DecidableEq Node] [FinEnum Node]
  {envSig : PortSig} {nodeSig : Node → PortSig}

/-- Concrete Boolean game view of a fuel-bounded `TypedSystem` run (`exec S aux fuel`). -/
@[expose] noncomputable def typedPushGame (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) : Game :=
  (exec S aux fuel).eval

/-- Concrete timeout-indicator game: outputs `true` exactly when `run S aux fuel` remains undecided
(`none`). -/
@[expose] noncomputable def typedPushTimeoutGame (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) : Game :=
  ((fun r : Option Bool => r.isNone) <$> run S aux fuel).eval

/-- Acceptance probability of `typedPushGame S aux fuel` equals `(run S aux fuel).eval (some true)`.
-/
@[simp, scoped grind =, typed_push_simps]
theorem eval_typedPushGame_true (S : TypedSystem envSig nodeSig) (aux : List Bool)
    (fuel : ℕ) :
    typedPushGame S aux fuel true = (run S aux fuel).eval (some true) := by
  rw [typedPushGame, eval_exec, PMF.map_apply, tsum_eq_single (some true)]
  · simp
  · rintro (_ | _ | _) hr <;> simp_all

/-- Timeout probability of `typedPushTimeoutGame S aux fuel` equals `(run S aux fuel).eval none`. -/
@[simp, scoped grind =, typed_push_simps]
theorem eval_typedPushTimeoutGame_true (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ) :
    typedPushTimeoutGame S aux fuel true = (run S aux fuel).eval none := by
  rw [typedPushTimeoutGame, ProbComp.eval_map, PMF.map_apply, tsum_eq_single none]
  · simp
  · rintro (_ | _) hr <;> simp_all

private theorem advantage_le_of_timeout_bound {S : TypedSystem envSig nodeSig}
    {aux : List Bool} {n : ℕ} {G : Game} {bound : ℝ≥0}
    (h1 : typedPushGame S aux n true ≤ G true + (run S aux n).eval none)
    (h2 : G true ≤ typedPushGame S aux n true + (run S aux n).eval none)
    (hsucc : Game.succProbability (typedPushTimeoutGame S aux n) ≤ bound) :
    Game.advantage (typedPushGame S aux n) G ≤ bound := by
  have hadv := Game.advantage_le_of_apply_le (PMF.apply_ne_top _ none) h1 h2
  rw [Game.succProbability, eval_typedPushTimeoutGame_true] at hsucc
  refine NNReal.coe_le_coe.mp (hadv.trans ?_)
  rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top ((run S aux n).eval) none)]
  exact NNReal.coe_le_coe.mpr hsucc

/-- **Concrete two-fuel truncation bound**: enlarging fuel along `f` on admissible queries
(`∀ n r aux, Within n r aux → n ≤ f n`) shifts `typedPushGame S` by at most the timeout bound
`tail n r` across arbitrary `{Resource : Type*}` and `Within`. -/
theorem typedPush_fuel_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → List Bool → Prop} {tail : ℕ → Resource → ℝ≥0}
    (S : TypedSystem envSig nodeSig) (f : ℕ → ℕ)
    (hf : ∀ n r aux, Within n r aux → n ≤ f n)
    (hTail : Game.SuccWithin (typedPushTimeoutGame S) Within tail) :
    Game.IndistinguishableWithin (typedPushGame S)
      (fun aux n => typedPushGame S aux (f n)) Within tail := by
  intro n r aux hw
  refine advantage_le_of_timeout_bound ?_ ?_ (hTail n r aux hw)
  · rw [eval_typedPushGame_true, eval_typedPushGame_true]
    exact (eval_run_some_mono S aux (hf n r aux hw) true).trans le_self_add
  · rw [eval_typedPushGame_true, eval_typedPushGame_true]
    exact eval_run_some_le_add_none S aux (hf n r aux hw) true

end GamesAndTruncation

section ReindexingConcrete

/-- **Concrete node-reindexing invariance**: transport along `e : Node₁ ≃ Node₂` has exact zero
distinguishing advantage for any `{Resource : Type*}` and `Within`. -/
theorem typedPush_reindexSystem_indistinguishableWithin
    {Node₁ Node₂ : Type} [DecidableEq Node₁] [FinEnum Node₁]
    [DecidableEq Node₂] [FinEnum Node₂] {Resource : Type*}
    {envSig : PortSig} {nodeSig : Node₁ → PortSig}
    (e : Node₁ ≃ Node₂) (S : TypedSystem envSig nodeSig)
    (Within : ℕ → Resource → List Bool → Prop) :
    Game.IndistinguishableWithin (typedPushGame (reindexSystem e S)) (typedPushGame S)
      Within (fun _ _ => 0) := by
  intro n _ aux _
  simp only [typedPushGame, eval_exec_reindexSystem, Game.advantage_self, le_rfl]

end ReindexingConcrete

section BurstSimulationConcrete

variable {Node₁ Node₂ : Type} [DecidableEq Node₁] [FinEnum Node₁]
  [DecidableEq Node₂] [FinEnum Node₂]
  {eSig₁ : PortSig} {nSig₁ : Node₁ → PortSig}
  {eSig₂ : PortSig} {nSig₂ : Node₂ → PortSig}

/-- **Concrete `k`-burst simulation transfer**: a coupled `BurstSim S₁ S₂ k` induces
`Game.IndistinguishableWithin` between `S₁` at `n` steps and `S₂` at `k * n` steps with loss bounded
by `tail n r` across any `{Resource : Type*}` and `Within`. -/
theorem typedPush_burstSim_indistinguishableWithin {Resource : Type*} {k : ℕ}
    {S₁ : TypedSystem eSig₁ nSig₁} {S₂ : TypedSystem eSig₂ nSig₂}
    {Within : ℕ → Resource → List Bool → Prop} {tail : ℕ → Resource → ℝ≥0}
    (bs : BurstSim S₁ S₂ k)
    (hInit : ∀ n r aux, Within n r aux → ∃ μ₀ : PMF (SystemState S₁ × SystemState S₂),
      (∀ st ∈ μ₀.support, bs.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem S₁).eval ∧ μ₀.map Prod.snd = (initSystem S₂).eval)
    (hTail : Game.SuccWithin (typedPushTimeoutGame S₁) Within tail) :
    Game.IndistinguishableWithin (typedPushGame S₁)
      (fun aux n => typedPushGame S₂ aux (k * n)) Within tail := by
  intro n r aux hw
  have hburst := eval_run_burst_le bs aux (hInit n r aux hw)
  refine advantage_le_of_timeout_bound ?_ ?_ (hTail n r aux hw)
  · rw [eval_typedPushGame_true, eval_typedPushGame_true, Nat.mul_comm k n]
    exact (hburst.1 n true).trans le_self_add
  · rcases k with _ | k
    · rw [eval_typedPushGame_true, Nat.zero_mul, eval_run_zero]
      simp
    · rw [eval_typedPushGame_true, eval_typedPushGame_true, Nat.mul_comm (k + 1) n]
      have hle_mul : n ≤ n * (k + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos k)
      exact (hburst.2 (n * (k + 1)) true).trans (eval_run_some_le_add_none S₁ aux hle_mul true)

/-- **Factor-`1` concrete equivalence**: a `BurstSim S₁ S₂ 1` yields zero distinguishing error at
equal step budgets for arbitrary `{Resource : Type*}` and `Within`. -/
theorem typedPush_burstSim_one_indistinguishableWithin {Resource : Type*}
    {S₁ : TypedSystem eSig₁ nSig₁} {S₂ : TypedSystem eSig₂ nSig₂}
    {Within : ℕ → Resource → List Bool → Prop}
    (bs : BurstSim S₁ S₂ 1)
    (hInit : ∀ n r aux, Within n r aux → ∃ μ₀ : PMF (SystemState S₁ × SystemState S₂),
      (∀ st ∈ μ₀.support, bs.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem S₁).eval ∧ μ₀.map Prod.snd = (initSystem S₂).eval) :
    Game.IndistinguishableWithin (typedPushGame S₁) (typedPushGame S₂)
      Within (fun _ _ => 0) := by
  intro n r aux hw
  simp only [typedPushGame, eval_exec, eval_run_burst_eq_of_one bs aux n (hInit n r aux hw),
    Game.advantage_self, le_rfl]

end BurstSimulationConcrete

section PullToPushConcrete

/-- Concrete `Game` adapter for `ucTypedPushSystem π A` from
`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`. -/
@[expose] noncomputable def ucTypedPushGame {m : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol m In Out NetQ NetR)
    (A : UC.ExecAdversary m In Out NetQ NetR AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ)
    (test : UCTest m In Out AdvQ AdvR) (κ : ℕ) : Game :=
  typedPushGame (ucTypedPushSystem π A test.corrupted test.env κ) test.aux (fuel κ test.aux)

/-- Pointwise pull-to-push game equality under external query bounds `bZ`, `tA` and sufficient
scheduler fuel `ucPullBridgeFuel bZ tA ≤ fuel κ test.aux`. -/
theorem ucTypedPushGame_eq_ucGame {m : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol m In Out NetQ NetR)
    (A : UC.ExecAdversary m In Out NetQ NetR AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ) {κ bZ tA : ℕ}
    {test : UCTest m In Out AdvQ AdvR}
    (hZ : ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ test.corrupted).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel κ test.aux) :
    ucTypedPushGame π A fuel test κ = ucGame π A test κ :=
  eval_exec_ucTypedPushSystem π A test.corrupted test.env κ test.aux hZ hA hfuel

/-- Zero-error `Game.IndistinguishableWithin` equivalence between `ucTypedPushGame` and `ucGame`
over any `{Resource : Type*}` and `Within` whenever every admissible test admits external query
bounds `bZ`, `tA` meeting `ucPullBridgeFuel bZ tA ≤ fuel κ test.aux`. -/
theorem ucTypedPushGame_indistinguishableWithin_ucGame {m : ℕ}
    {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (π : UC.Protocol m In Out NetQ NetR)
    (A : UC.ExecAdversary m In Out NetQ NetR AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ)
    {Within : ℕ → Resource → UCTest m In Out AdvQ AdvR → Prop}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (∀ q s, ProbOracleComp.IsQueryBounded (((A κ test.corrupted).handle q).run s) tA) ∧
        ucPullBridgeFuel bZ tA ≤ fuel κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame π A fuel) (ucGame π A)
      Within (fun _ _ => 0) := by
  intro κ r test hw
  obtain ⟨bZ, tA, hZ, hA, hfuel⟩ := hsuff κ r test hw
  rw [ucTypedPushGame_eq_ucGame π A fuel hZ hA hfuel, Game.advantage_self]

/-- Transfer any concrete `ucGame` security theorem over arbitrary `{Resource : Type*}` and
`Within` into `ucTypedPushGame` whenever every admissible test meets the pull-to-push external
query and step-budget thresholds for `(A, fuel₁)` and `(S, fuel₂)`. -/
theorem ucTypedPushGame_indistinguishableWithin {m : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type} {Resource : Type*}
    {π : UC.Protocol m In Out NetQ₁ NetR₁} {φ : UC.Protocol m In Out NetQ₂ NetR₂}
    {A : UC.ExecAdversary m In Out NetQ₁ NetR₁ AdvQ AdvR}
    {S : UC.ExecAdversary m In Out NetQ₂ NetR₂ AdvQ AdvR}
    {Within : ℕ → Resource → UCTest m In Out AdvQ AdvR → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hEm : Game.IndistinguishableWithin (ucGame π A) (ucGame φ S) Within ε)
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff₁ : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (∀ q s, ProbOracleComp.IsQueryBounded (((A κ test.corrupted).handle q).run s) tA) ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux)
    (hsuff₂ : ∀ κ r test, Within κ r test →
      ∃ bZ tS, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (∀ q s, ProbOracleComp.IsQueryBounded (((S κ test.corrupted).handle q).run s) tS) ∧
        ucPullBridgeFuel bZ tS ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame π A fuel₁) (ucTypedPushGame φ S fuel₂)
      Within ε := by
  have h1 := ucTypedPushGame_indistinguishableWithin_ucGame π A fuel₁ hsuff₁
  have h2 := (ucTypedPushGame_indistinguishableWithin_ucGame φ S fuel₂ hsuff₂).symm
  simpa only [zero_add, add_zero] using (h1.trans hEm).trans h2

/-- Concrete black-box dummy-to-general pull-to-push compiler lifting `compSim S_D A` into
`ucTypedPushGame` over arbitrary `{Resource : Type*}` and `Within`, preserving `r : Resource`
dependence in `bZ κ r` and the absorbed concrete error bound. -/
theorem ucTypedPushGame_compSim_indistinguishableWithin {m : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type} {Resource : Type*}
    {π : UC.Protocol m In Out NetQ₁ NetR₁} {φ : UC.Protocol m In Out NetQ₂ NetR₂}
    {S_D : UC.Adversary m (UC.RoutedNetQ m In NetQ₁) (UC.RoutedNetR Out NetR₁)
      (UC.RoutedNetQ m In NetQ₂) (UC.RoutedNetR Out NetR₂)}
    {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε)
    (A : UC.ExecAdversary m In Out NetQ₁ NetR₁ AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    {Within : ℕ → Resource → UCTest m In Out AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test → ucWithinCalls κ (bZ κ r) test)
    (hfuel₁ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (qA κ) ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (ucCompSimBound (qD κ) (qA κ)) ≤ fuel₂ κ test.aux) :
    (∀ κ C, ((UC.compSim S_D A) κ C).IsBounded (ucCompSimBound (qD κ) (qA κ))) ∧
      Game.IndistinguishableWithin (ucTypedPushGame π A fuel₁)
        (ucTypedPushGame φ (UC.compSim S_D A) fuel₂)
        Within (fun κ r => ε κ (ucAbsorbBound (bZ κ r) (qA κ))) := by
  have hcomp := compSim_indistinguishableWithin hSD hReal A hA
  have hmk {N R : Type} (B : UC.ExecAdversary m In Out N R AdvQ AdvR) {qB : ℕ → ℕ}
      (hB : ∀ κ C, (B κ C).IsBounded (qB κ)) {f : ℕ → List Bool → ℕ}
      (hf : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (qB κ) ≤ f κ test.aux) :
      ∀ κ r test, Within κ r test →
        ∃ b t, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b ∧
          (∀ q s, ProbOracleComp.IsQueryBounded (((B κ test.corrupted).handle q).run s) t) ∧
          ucPullBridgeFuel b t ≤ f κ test.aux := fun κ r test hw =>
    ⟨bZ κ r, qB κ, (hZ κ r test hw).of_le fun q => by cases q <;> simp,
      fun q s => ((hB κ test.corrupted).2 q s).of_le fun q' => by cases q' <;> simp,
      hf κ r test hw⟩
  exact ⟨hcomp.1, ucTypedPushGame_indistinguishableWithin (hcomp.2.of_within bZ hZ)
    (hmk A hA hfuel₁) (hmk (UC.compSim S_D A) hcomp.1 hfuel₂)⟩

end PullToPushConcrete

end Cslib.Crypto.Protocols.UC.TypedPush
