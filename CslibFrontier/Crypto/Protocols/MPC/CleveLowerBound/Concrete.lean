/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.CleveMultiparty
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Symmetry
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete fail-stop operational MPC bounds, `r = 0`, and honest-majority separation

This module develops original formalization infrastructure, finite-resource
`Game.IndistinguishableWithin` security bounds, zero-round characterizations, and an original
`m = 3` threshold separation witness built on [Cleve1986] over
`CslibFrontier.Crypto.Protocols.MPC.CleveMultiparty`:

1. **Concrete fail-stop security and step-budget lower bounds:** `failStopPartitionGame`,
   `failStopQuitGame`, and `WithinCoalitionStep` lift `mpc_cleve_partition_bias` and
   `mpc_cleve_half_corrupt_bias` into `Game.IndistinguishableWithin` refutations and explicit
   lower bounds on the schedule length `sc.length` in terms of target bias and allowed error
   (`mpc_cleve_partition_advantage_lower_bound`,
   `mpc_cleve_half_corrupt_not_indistinguishableWithin`,
   `mpc_cleve_half_corrupt_steps_lower_bound`, `mpc_cleve_half_steps_lower_bound_fair`).
2. **Operational `r = 0` (`sc = []`) multiparty bounds:** over arbitrary `Coins` types (without
   `[Finite (Coins i)]`), zero-round protocols ignore static early quits (`protocolOutQuit_nil`)
   and have independent party outputs (`zeroRound_agree_sub_half`), forcing every party
   individually to suffer at least the honest-agreement advantage (`zeroRound_agree_bias_le`), while
   honest fair coins are sufficient for `0`-error `Game.IndistinguishableWithin` against
   `PMF.uniformOfFintype Bool` alongside `agree = 1 / 2`
   (`zeroRound_indistinguishableWithin_of_honest_coin`, `zeroRound_sharp_witnesses`).
3. **Honest-majority vs. dishonest-majority `AbortStrategy` separation (`m = 3`):**
   `fairCoin3Protocol` (`12` point-to-point rounds, no oracles, `FairCoin3Phase2Msg`) achieves
   exact `100%` honest agreement (and `protocolOutQuit` agreement at every static cutoff via
   `fairCoin3Protocol_agree_quit`), exact uniform output under any static coin-independent
   early-quit coalition (`fairCoin3Protocol_fair_quit`, holding even for `t = 2, 3`), and `0`-error
   information-theoretic security against every Cleve `AbortStrategy 12` corrupting at most
   `1 < 3 / 2` party (`fairCoin3Protocol_fair_le_one_abortStrategy`), whereas for `t = 2 = ⌈3 / 2⌉`
   `mpc_cleve_half_corrupt_not_indistinguishableWithin` (via
   `mpc_cleve_partition_advantage_lower_bound` and `mpc_cleve_partition_bias`) forces bias
   `≥ 1 / 50` on the same protocol
   (`fairCoin3Protocol_dishonest_majority_not_indistinguishableWithin`).

## Scope and model

* Imposes no `[Finite (Coins i)]` hypothesis on general `MPC.Protocol` results (`CleveMultiparty`
  is purely information-theoretic over oracle-free `MPC.Protocol` schedules with no runtime or
  machine-size bounds or `IsPPT` certificate;
  `CslibFrontier/Crypto/Protocols/MPC/CleveComputational/Concrete.lean` models Turing-machine
  PPT reductions separately).
* `failStopPartitionGame`, `failStopQuitGame`, and `WithinCoalitionStep` ignore `n : ℕ` (lifting
  a fixed-parameter `proto` to a constant-in-`n` family).
* Adversary-class boundary on `fairCoin3Protocol`: `fairCoin3Protocol_fair_le_one_abortStrategy`
  quantifies over static partitions and Cleve's `26`-element `AbortStrategy 12` family
  (`.abortInitial` and `.condAbort` branching solely on `stepsLocalDefaultOut = trigger`), rather
  than arbitrary view-dependent or randomized fail-stop stopping rules, adaptive corruptions, or
  malicious deviations (where a malicious Phase-2 party can alter its announced XOR or relayed
  shares to bias outputs or break agreement); `fairCoin3Protocol_agree_quit` is stated for
  static-cutoff `protocolOutQuit` rather than directly for `stepsExecCondAbort`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.failStopPartitionGame`, `.failStopQuitGame`:
  concrete `Game` experiments for partitioned fail-stop strategies and static early-quit coalitions.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.WithinCoalitionStep`: information-theoretic
  admissibility predicate bounding corrupt coalition size and schedule length.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.zeroRoundFairProtocol`, `.zeroRoundConstProtocol`:
  zero-round witness protocols giving `0`-error fairness (`agree = 1 / 2`) and constant `agree = 1`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.FairCoin3Phase2Msg`, `.fairCoin3Schedule`,
  `.fairCoin3Quit`, `.fairCoin3Protocol`: `3`-party `12`-round secret-shared coin-flipping
  protocol and message record with honest-relay reconstruction.

## Main results

* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.mpc_cleve_partition_advantage_lower_bound`:
  concrete `Game.advantage` bias lower bound against arbitrary `target : Game`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.mpc_cleve_half_corrupt_not_indistinguishableWithin`,
  `.mpc_cleve_half_corrupt_steps_lower_bound`, `.mpc_cleve_half_steps_lower_bound_fair`:
  concrete `Game.IndistinguishableWithin` refutation and step-budget lower bounds at `t = ⌈m / 2⌉`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.zeroRound_agree_sub_half`,
  `.zeroRound_agree_bias_le`, `.zeroRound_indistinguishableWithin_of_honest_coin`,
  `.zeroRound_sharp_witnesses`: `r = 0` operational multiparty trade-off, `0`-error fairness
  sufficiency, and sharp witnesses.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.fairCoin3Protocol_agree_det`,
  `.fairCoin3Protocol_agree_quit`, `.fairCoin3Protocol_fair_quit`,
  `.fairCoin3Protocol_fair_le_one_abortStrategy`,
  `.fairCoin3Protocol_dishonest_majority_not_indistinguishableWithin`: `t ≤ 1` vs `t = 2`
  separation on `fairCoin3Protocol`.

## References

* [R. Cleve, *Limits on the Security of Coin Flips when Half the Processors Are Faulty*][Cleve1986],
  Sections 2.2 and 3.1–3.2, pp. 365–368.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.CleveLowerBound

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.MPC
open scoped ENNReal NNReal

section ConcreteFailStopBounds

/-- Concrete fail-stop coin-flip experiment induced by running `proto` under
`protocolOutFailStop` for static partition `side : Fin m → Fin 2` and representatives
`(rep₀, rep₁)`. Note that `n : ℕ` is ignored (fixed-parameter `proto` lifted to a constant-in-`n`
family). -/
@[expose] noncomputable def failStopPartitionGame {m : ℕ} {sc : Schedule m noOracleSpec}
    {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (side : Fin m → Fin 2)
    (rep₀ : Fin m) (hrep₀ : side rep₀ = 0) (rep₁ : Fin m) (hrep₁ : side rep₁ = 1) :
    AbortStrategy sc.length → ℕ → Game :=
  fun strat _ =>
    (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
      (protocolOutFailStop proto q side rep₀ hrep₀ rep₁ hrep₁ strat)

/-- Concrete early-quit fail-stop experiment for a fixed corrupt indicator `corrupt : Fin m → Bool`
and target party `honestParty : Fin m`, indexed by static coin-independent cutoff `quitFrom : ℕ`.
Note that `n : ℕ` is ignored and no `corrupt honestParty = false` precondition is enforced. -/
@[expose] noncomputable def failStopQuitGame {m : ℕ} {sc : Schedule m noOracleSpec}
    {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (corrupt : Fin m → Bool) (honestParty : Fin m) :
    ℕ → ℕ → Game :=
  fun quitFrom _ =>
    (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map fun coins =>
      protocolOutQuit proto q corrupt quitFrom coins honestParty

/-- Information-theoretic admissibility predicate bounding the fail-stop corrupt coalition
cardinality (`≤ budget.1`) and the protocol schedule length (`≤ budget.2`). Note that `n : ℕ` is
ignored, no runtime or machine-size bound is imposed, and `WithinCoalitionStep` admits no strategy
(so `Game.IndistinguishableWithin` holds vacuously) whenever `budget.2 < sc.length`. -/
@[expose] def WithinCoalitionStep {m : ℕ} {sc : Schedule m noOracleSpec} (side : Fin m → Fin 2) :
    ℕ → ℕ × ℕ → AbortStrategy sc.length → Prop :=
  fun _ budget strat => (strat.corruptCoalition side).card ≤ budget.1 ∧ sc.length ≤ budget.2

private theorem coe_advantage_failStopPartitionGame {m : ℕ} {sc : Schedule m noOracleSpec}
    {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (side : Fin m → Fin 2)
    (rep₀ : Fin m) (hrep₀ : side rep₀ = 0) (rep₁ : Fin m) (hrep₁ : side rep₁ = 1)
    (strat : AbortStrategy sc.length) (target : Game) (n : ℕ) :
    (Game.advantage (failStopPartitionGame proto q side rep₀ hrep₀ rep₁ hrep₁ strat n)
        target : ℝ) =
      |(((ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
          (protocolOutFailStop proto q side rep₀ hrep₀ rep₁ hrep₁ strat)) true).toReal -
        (target.succProbability : ℝ)| := by
  rw [Game.coe_advantage, Game.coe_succProbability, failStopPartitionGame]

private theorem halfSide_zero {m : ℕ} (hm : 2 ≤ m) :
    halfSide m ⟨0, by omega⟩ = 0 := by
  simp only [halfSide, ite_eq_left_iff, not_lt]
  omega

private theorem halfSide_mid {m : ℕ} (hm : 2 ≤ m) :
    halfSide m ⟨(m + 1) / 2, by omega⟩ = 1 := by
  simp [halfSide]

/-- Concrete `Game.advantage` lower bound for partitioned fail-stop protocols against any target
coin distribution `target : Game`. -/
theorem mpc_cleve_partition_advantage_lower_bound {m : ℕ} {sc : Schedule m noOracleSpec}
    {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (side : Fin m → Fin 2)
    (rep₀ : Fin m) (hrep₀ : side rep₀ = 0) (rep₁ : Fin m) (hrep₁ : side rep₁ = 1)
    (target : Game) (n : ℕ) :
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    let δ := ((eval.map fun res => decide (res.2 rep₀ ≠ res.2 rep₁)) true).toReal
    ∃ strat : AbortStrategy sc.length,
      (1 - 2 * δ - |2 * (target.succProbability : ℝ) - 1|) / (4 * sc.length + 2 : ℝ) ≤
        Game.advantage (failStopPartitionGame proto q side rep₀ hrep₀ rep₁ hrep₁ strat n)
          target := by
  dsimp only
  rcases mpc_cleve_partition_bias proto q side rep₀ hrep₀ rep₁ hrep₁
      (target.succProbability : ℝ) with ⟨strat, hstrat⟩
  refine ⟨strat, ?_⟩
  rwa [coe_advantage_failStopPartitionGame]

/-- Concrete `Game.IndistinguishableWithin` refutation when up to `⌈m / 2⌉` (`(m + 1) / 2`)
parties are corrupted under `halfSide m` and the error budget `ε n ((m + 1) / 2, b)` falls
strictly below `(1 - 2 * δ - |2 * target.succProbability - 1|) / (4 * sc.length + 2)`. -/
theorem mpc_cleve_half_corrupt_not_indistinguishableWithin {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (target : Game) {ε : ℕ → ℕ × ℕ → ℝ≥0} (n b : ℕ) (hb : sc.length ≤ b)
    (hε :
      let eval := proto.evalWith noOracleWorld (fun _ => ())
      let rep₀ : Fin m := ⟨0, by omega⟩
      let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
      let δ := ((eval.map fun res => decide (res.2 rep₀ ≠ res.2 rep₁)) true).toReal
      (ε n ((m + 1) / 2, b) : ℝ) <
        (1 - 2 * δ - |2 * (target.succProbability : ℝ) - 1|) / (4 * sc.length + 2 : ℝ)) :
    let rep₀ : Fin m := ⟨0, by omega⟩
    let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
    let hrep₀ : halfSide m rep₀ = 0 := by
      simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]
      omega
    let hrep₁ : halfSide m rep₁ = 1 := by simp [halfSide, rep₁]
    ¬ Game.IndistinguishableWithin
        (failStopPartitionGame proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁)
        (fun _ _ => target) (WithinCoalitionStep (halfSide m)) ε := by
  intro rep₀ rep₁ hrep₀ hrep₁
  rcases mpc_cleve_partition_advantage_lower_bound proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁
      target n with ⟨strat, hstrat⟩
  refine Game.IndistinguishableWithin.not_of_lt n ((m + 1) / 2, b) strat
    ⟨card_corruptCoalition_halfSide_le strat, hb⟩ ?_
  exact_mod_cast hε.trans_le hstrat

/-- Concrete step-budget inequality: any fail-stop protocol achieving concrete security with error
bound `ε` against `(m + 1) / 2` corruptions under `halfSide m` must satisfy
`1 - 2 * δ - |2 * target.succProbability - 1| ≤ ε n ((m + 1) / 2, b) * (4 * sc.length + 2)`. -/
theorem mpc_cleve_half_corrupt_steps_lower_bound {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (target : Game) {ε : ℕ → ℕ × ℕ → ℝ≥0} (n b : ℕ) (hb : sc.length ≤ b)
    (hsec :
      let rep₀ : Fin m := ⟨0, by omega⟩
      let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
      let hrep₀ : halfSide m rep₀ = 0 := by
        simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]
        omega
      let hrep₁ : halfSide m rep₁ = 1 := by simp [halfSide, rep₁]
      Game.IndistinguishableWithin
        (failStopPartitionGame proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁)
        (fun _ _ => target) (WithinCoalitionStep (halfSide m)) ε) :
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    let rep₀ : Fin m := ⟨0, by omega⟩
    let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
    let δ := ((eval.map fun res => decide (res.2 rep₀ ≠ res.2 rep₁)) true).toReal
    1 - 2 * δ - |2 * (target.succProbability : ℝ) - 1| ≤
      (ε n ((m + 1) / 2, b) : ℝ) * (4 * sc.length + 2 : ℝ) := by
  dsimp only
  set rep₀ : Fin m := ⟨0, by omega⟩
  set rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
  rcases mpc_cleve_partition_advantage_lower_bound proto q (halfSide m) rep₀ (halfSide_zero hm) rep₁
      (halfSide_mid hm) target n with ⟨strat, hstrat⟩
  have hle : (Game.advantage
      (failStopPartitionGame proto q (halfSide m) rep₀ (halfSide_zero hm) rep₁ (halfSide_mid hm)
        strat n) target : ℝ) ≤ (ε n ((m + 1) / 2, b) : ℝ) :=
    hsec n ((m + 1) / 2, b) strat ⟨card_corruptCoalition_halfSide_le strat, hb⟩
  have hpos : (0 : ℝ) < 4 * sc.length + 2 := by positivity
  exact (div_le_iff₀ hpos).mp (hstrat.trans hle)

/-- Concrete round-message lower bound for fair coin flipping against `⌈m / 2⌉` corruptions: any
protocol achieving positive concrete error `0 < ε` with honest agreement probability `agree` needs
`((agree - 1 / 2) / ε - 1) / 2 ≤ sc.length`. -/
theorem mpc_cleve_half_steps_lower_bound_fair {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) {ε : ℕ → ℕ × ℕ → ℝ≥0} (n b : ℕ) (hb : sc.length ≤ b)
    (hεpos : (0 : ℝ) < ε n ((m + 1) / 2, b))
    (hsec :
      let rep₀ : Fin m := ⟨0, by omega⟩
      let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
      let hrep₀ : halfSide m rep₀ = 0 := by
        simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]
        omega
      let hrep₁ : halfSide m rep₁ = 1 := by simp [halfSide, rep₁]
      Game.IndistinguishableWithin
        (failStopPartitionGame proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁)
        (fun _ _ => PMF.uniformOfFintype Bool) (WithinCoalitionStep (halfSide m)) ε) :
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    let rep₀ : Fin m := ⟨0, by omega⟩
    let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
    let agree := ((eval.map fun res => decide (res.2 rep₀ = res.2 rep₁)) true).toReal
    ((agree - 1 / 2) / (ε n ((m + 1) / 2, b) : ℝ) - 1) / 2 ≤ sc.length := by
  dsimp only
  set rep₀ : Fin m := ⟨0, by omega⟩
  set rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
  rcases mpc_cleve_half_corrupt_bias hm proto q with ⟨strat, hcard, -, hbias⟩
  have hadv : (Game.advantage
      (failStopPartitionGame proto q (halfSide m) rep₀ (halfSide_zero hm) rep₁ (halfSide_mid hm)
        strat n) (PMF.uniformOfFintype Bool) : ℝ) ≤ (ε n ((m + 1) / 2, b) : ℝ) :=
    hsec n ((m + 1) / 2, b) strat ⟨hcard, hb⟩
  rw [coe_advantage_failStopPartitionGame, Game.coe_succProbability,
    PMF.uniformOfFintype_bool_apply_toReal] at hadv
  have hpos : (0 : ℝ) < 2 * sc.length + 1 := by positivity
  have hmul : (((proto.evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 rep₀ = res.2 rep₁)) true).toReal - 1 / 2 ≤
      (2 * (sc.length : ℝ) + 1) * (ε n ((m + 1) / 2, b) : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hpos).mp (hbias.trans hadv)
  have hdiv : ((((proto.evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 rep₀ = res.2 rep₁)) true).toReal - 1 / 2) /
      (ε n ((m + 1) / 2, b) : ℝ) ≤ 2 * (sc.length : ℝ) + 1 :=
    (div_le_iff₀ hεpos).mpr hmul
  linarith

end ConcreteFailStopBounds

section ZeroRoundCharacterization

private theorem eval_pi_map_single {m : ℕ} {Coins : Fin m → Type} {α : Type}
    (samp : (k : Fin m) → ProbComp (Coins k)) (i : Fin m) (f : Coins i → α) :
    (ProbComp.eval (OracleComp.pi samp)).map (fun c => f (c i)) =
      (ProbComp.eval (samp i)).map f := by
  change (ProbComp.eval (OracleComp.pi samp)).map (f ∘ fun c : (k : Fin m) → Coins k => c i) = _
  rw [← PMF.map_comp, ProbComp.eval_pi_eq_piFin, PMF.piFin_map_eval]

private theorem eval_pi_map_pair {m : ℕ} {Coins : Fin m → Type} {α β : Type}
    (samp : (k : Fin m) → ProbComp (Coins k)) {i j : Fin m} (hij : i ≠ j)
    (f : Coins i → α) (g : Coins j → β) :
    (ProbComp.eval (OracleComp.pi samp)).map (fun c => (f (c i), g (c j))) =
      ((ProbComp.eval (samp i)).map f).bind fun a =>
        ((ProbComp.eval (samp j)).map g).map (a, ·) := by
  rw [← ProbComp.eval_bind_pi_update samp i, PMF.map_bind, ← PMF.bind_pure_comp, PMF.bind_bind]
  refine congrArg (PMF.bind (ProbComp.eval (samp i))) (funext fun t => ?_)
  have hfn : ((fun c => (f (c i), g (c j))) ∘ fun r : (k : Fin m) → Coins k =>
      Function.update r i t) = (fun x => (f t, g x)) ∘ (fun r => r j) :=
    funext fun r => by simp [Function.update_self, Function.update_of_ne hij.symm]
  rw [Function.comp_def, PMF.pure_bind, PMF.map_comp, hfn, ← PMF.map_comp,
    ProbComp.eval_pi_eq_piFin, PMF.piFin_map_eval, PMF.map_comp]
  rfl

/-- For a zero-round protocol (`sc = []`), quitting is a no-op: every coalition and cutoff yields
the deterministic honest output. -/
@[simp] theorem protocolOutQuit_nil {m : ℕ} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec [] (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs ([] : Schedule m noOracleSpec)) (corrupt : Fin m → Bool) (quitFrom : ℕ)
    (coins : (i : Fin m) → Coins i) (i : Fin m) :
    protocolOutQuit proto q corrupt quitFrom coins i =
      protocolOutDet proto (fun _ => ()) coins i := by
  simp only [protocolOutQuit, protocolOutDet, Protocol.outputOfView, protocolViewDet,
    stepsExecQuit_ge_length (sc := []) (Nat.zero_le _)]

/-- Exact `r = 0` (`sc = []`) operational multiparty trade-off for arbitrary coin spaces: for any
distinct parties `i ≠ j`, honest agreement satisfies
`agree - 1 / 2 = 2 * (p_i - 1 / 2) * (p_j - 1 / 2)`. -/
theorem zeroRound_agree_sub_half {m : ℕ} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec [] (fun _ => Unit) Coins (fun _ => Bool))
    {i j : Fin m} (hij : i ≠ j) :
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    let agree := ((eval.map fun res => decide (res.2 i = res.2 j)) true).toReal
    let pᵢ := ((eval.map fun res => res.2 i) true).toReal
    let pⱼ := ((eval.map fun res => res.2 j) true).toReal
    agree - 1 / 2 = 2 * (pᵢ - 1 / 2) * (pⱼ - 1 / 2) := by
  dsimp only
  cases hsteps : proto.steps with
  | done output =>
    let μᵢ : Game := (ProbComp.eval (proto.sampleCoins i)).map (fun c => output i ((), c))
    let μⱼ : Game := (ProbComp.eval (proto.sampleCoins j)).map (fun c => output j ((), c))
    have hi : ((proto.evalWith noOracleWorld (fun _ => ())).map fun res => res.2 i) = μᵢ := by
      rw [protocol_evalWith_noOracle_eq, PMF.map_comp]
      simpa only [Function.comp_def, protocolOutDet, Protocol.outputOfView, protocolViewDet,
        hsteps, Steps.outputAt] using
        eval_pi_map_single proto.sampleCoins i (fun c => output i ((), c))
    have hj : ((proto.evalWith noOracleWorld (fun _ => ())).map fun res => res.2 j) = μⱼ := by
      rw [protocol_evalWith_noOracle_eq, PMF.map_comp]
      simpa only [Function.comp_def, protocolOutDet, Protocol.outputOfView, protocolViewDet,
        hsteps, Steps.outputAt] using
        eval_pi_map_single proto.sampleCoins j (fun c => output j ((), c))
    have hag : ((proto.evalWith noOracleWorld (fun _ => ())).map
        fun res => decide (res.2 i = res.2 j)) =
        μᵢ.bind fun a => μⱼ.map fun b => decide (a = b) := by
      rw [protocol_evalWith_noOracle_eq, PMF.map_comp]
      have hpair := eval_pi_map_pair proto.sampleCoins hij
        (fun c => output i ((), c)) (fun c => output j ((), c))
      calc (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
            ((fun res : ((k : Fin m) → PartyView (fun _ => Unit) Coins [] k) ×
                ((k : Fin m) → Bool) => decide (res.2 i = res.2 j)) ∘
              fun coins => (fun k => protocolViewDet proto (fun _ => ()) coins k,
                fun k => protocolOutDet proto (fun _ => ()) coins k))
          = PMF.map (fun p : Bool × Bool => decide (p.1 = p.2))
              ((ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
                (fun c => (output i ((), c i), output j ((), c j)))) := by
              rw [PMF.map_comp]
              simp only [Function.comp_def, protocolOutDet, Protocol.outputOfView, protocolViewDet,
                hsteps, Steps.outputAt]
        _ = PMF.map (fun p : Bool × Bool => decide (p.1 = p.2))
              (μᵢ.bind fun a => μⱼ.map (a, ·)) := congrArg (PMF.map _) hpair
        _ = μᵢ.bind fun a => μⱼ.map fun b => decide (a = b) := by
            simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [hi, hj, hag, PMF.bind_apply, tsum_bool]
    have hfalse : ((μⱼ.map fun b => decide (false = b)) true) = μⱼ false := by
      rw [PMF.map_apply, tsum_eq_single false] <;> simp
    have htrue : ((μⱼ.map fun b => decide (true = b)) true) = μⱼ true := by
      rw [PMF.map_apply, tsum_eq_single true] <;> simp
    rw [hfalse, htrue]
    ennreal_to_real
    rw [PMF.toReal_false_eq_one_sub μᵢ, PMF.toReal_false_eq_one_sub μⱼ]
    ring

/-- Without any corruption (`r = 0`), every distinct party pair `(i, j)` forces party `i`'s honest
guessing bias to be at least `agree - 1 / 2` (and symmetrically for `j`). -/
theorem zeroRound_agree_bias_le {m : ℕ} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec [] (fun _ => Unit) Coins (fun _ => Bool))
    {i j : Fin m} (hij : i ≠ j) :
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    let agree := ((eval.map fun res => decide (res.2 i = res.2 j)) true).toReal
    agree - 1 / 2 ≤ Game.guessingAdvantage (eval.map fun res => res.2 i) ∧
      agree - 1 / 2 ≤ Game.guessingAdvantage (eval.map fun res => res.2 j) := by
  let eval := proto.evalWith noOracleWorld (fun _ => ())
  let μᵢ : Game := eval.map fun res => res.2 i
  let μⱼ : Game := eval.map fun res => res.2 j
  have hid := zeroRound_agree_sub_half proto hij
  have hi_le : (μᵢ true).toReal ≤ 1 := PMF.toReal_apply_le_one μᵢ true
  have hj_le : (μⱼ true).toReal ≤ 1 := PMF.toReal_apply_le_one μⱼ true
  have hi_nn : (0 : ℝ) ≤ (μᵢ true).toReal := ENNReal.toReal_nonneg
  have hj_nn : (0 : ℝ) ≤ (μⱼ true).toReal := ENNReal.toReal_nonneg
  have hbi : |(μᵢ true).toReal - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbj : |(μⱼ true).toReal - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbound :
      ((eval.map fun res => decide (res.2 i = res.2 j)) true).toReal - 1 / 2 ≤
        2 * |(μᵢ true).toReal - 1 / 2| * |(μⱼ true).toReal - 1 / 2| :=
    calc _ ≤ |2 * ((μᵢ true).toReal - 1 / 2) * ((μⱼ true).toReal - 1 / 2)| :=
          hid ▸ le_abs_self _
      _ = 2 * |(μᵢ true).toReal - 1 / 2| * |(μⱼ true).toReal - 1 / 2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
  change _ ≤ (Game.guessingAdvantage μᵢ : ℝ) ∧ _ ≤ (Game.guessingAdvantage μⱼ : ℝ)
  rw [Game.coe_guessingAdvantage, Game.coe_guessingAdvantage, Game.coe_succProbability,
    Game.coe_succProbability]
  refine ⟨hbound.trans ?_, hbound.trans ?_⟩
  · calc 2 * |(μᵢ true).toReal - 1 / 2| * |(μⱼ true).toReal - 1 / 2|
        ≤ 2 * |(μᵢ true).toReal - 1 / 2| * (1 / 2) :=
          mul_le_mul_of_nonneg_left hbj (by positivity)
      _ = _ := by ring
  · calc 2 * |(μᵢ true).toReal - 1 / 2| * |(μⱼ true).toReal - 1 / 2|
        ≤ 2 * (1 / 2) * |(μⱼ true).toReal - 1 / 2| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbi (by norm_num)) (abs_nonneg _)
      _ = _ := by ring

/-- One-way `r = 0` (`sc = []`) fail-stop sufficiency: when every party's honest local computation
has distribution `PMF.uniformOfFintype Bool`, both `failStopPartitionGame` and `failStopQuitGame`
achieve `0`-error `Game.IndistinguishableWithin` against `PMF.uniformOfFintype Bool`, while honest
agreement is `1 / 2` between any two distinct parties. -/
theorem zeroRound_indistinguishableWithin_of_honest_coin {m : ℕ} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec [] (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs ([] : Schedule m noOracleSpec))
    (hunif : ∀ k : Fin m,
      ((proto.evalWith noOracleWorld (fun _ => ())).map fun res => res.2 k) =
        PMF.uniformOfFintype Bool) :
    (∀ side rep₀ hrep₀ rep₁ hrep₁,
      Game.IndistinguishableWithin
        (failStopPartitionGame proto q side rep₀ hrep₀ rep₁ hrep₁)
        (fun _ _ => PMF.uniformOfFintype Bool)
        (fun (_ : ℕ) (_ : Unit) (_ : AbortStrategy ([] : Schedule m noOracleSpec).length) => True)
        (fun _ _ => 0)) ∧
    (∀ corrupt honest,
      Game.IndistinguishableWithin (failStopQuitGame proto q corrupt honest)
        (fun _ _ => PMF.uniformOfFintype Bool)
        (fun (_ : ℕ) (_ : Unit) (_ : ℕ) => True) (fun _ _ => 0)) ∧
    (∀ {i j : Fin m}, i ≠ j →
      (((proto.evalWith noOracleWorld (fun _ => ())).map
        fun res => decide (res.2 i = res.2 j)) true).toReal = 1 / 2) := by
  have hdet (k : Fin m) :
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
        (fun coins => protocolOutDet proto (fun _ => ()) coins k) =
        PMF.uniformOfFintype Bool := by
    have hk := hunif k
    rw [protocol_evalWith_noOracle_eq, PMF.map_comp] at hk
    exact hk
  refine ⟨?_, ?_, ?_⟩
  · intro side rep₀ hrep₀ rep₁ hrep₁ n _ strat _
    have hlaw : failStopPartitionGame proto q side rep₀ hrep₀ rep₁ hrep₁ strat n =
        PMF.uniformOfFintype Bool := by
      cases strat with
      | abortInitial c =>
        cases c using Fin.cases with
        | zero =>
          change (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map (fun coins =>
            protocolOutFailStop proto q side rep₀ hrep₀ rep₁ hrep₁ (.abortInitial 0) coins) = _
          simpa only [protocolOutFailStop, protocolOutQuit_nil] using hdet rep₁
        | succ c' =>
          obtain rfl : c' = 0 := Subsingleton.elim _ _
          change (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map (fun coins =>
            protocolOutFailStop proto q side rep₀ hrep₀ rep₁ hrep₁ (.abortInitial 1) coins) = _
          simpa only [protocolOutFailStop, protocolOutQuit_nil] using hdet rep₀
      | condAbort t _ => exact Fin.elim0 t
    change Game.advantage (failStopPartitionGame proto q side rep₀ hrep₀ rep₁ hrep₁ strat n) _ ≤ 0
    rw [hlaw, Game.advantage_self]
  · intro corrupt honest n _ quitFrom _
    have hlaw : failStopQuitGame proto q corrupt honest quitFrom n =
        PMF.uniformOfFintype Bool := by
      simp [failStopQuitGame, hdet]
    change Game.advantage (failStopQuitGame proto q corrupt honest quitFrom n) _ ≤ 0
    rw [hlaw, Game.advantage_self]
  · intro i j hij
    have hsub := zeroRound_agree_sub_half proto hij
    dsimp only at hsub
    rw [hunif i, PMF.uniformOfFintype_bool_apply_toReal] at hsub
    linarith

/-- Zero-round (`r = 0`) independent-fair-coin `m`-party witness. -/
@[expose] noncomputable def zeroRoundFairProtocol (m : ℕ) :
    Protocol m noOracleSpec [] (fun _ => Unit) (fun _ => Bool) (fun _ => Bool) where
  sampleCoins _ := ProbComp.uniform Bool
  steps := .done fun _ (_, b) => b

/-- Zero-round (`r = 0`) constant-output `m`-party witness with output `b`. -/
@[expose] noncomputable def zeroRoundConstProtocol (m : ℕ) (b : Bool) :
    Protocol m noOracleSpec [] (fun _ => Unit) (fun _ => Unit) (fun _ => Bool) where
  sampleCoins _ := pure ()
  steps := .done fun _ _ => b

/-- Witness verifying the sharp `r = 0` trade-off: `zeroRoundFairProtocol m` achieves `0`-error
fail-stop security against all partitions and early-quit coalitions while having honest agreement
`1 / 2`; `zeroRoundConstProtocol m b` achieves honest agreement `1` with `0` advantage against
`PMF.pure b`. -/
theorem zeroRound_sharp_witnesses {m : ℕ} (hm : 2 ≤ m) (b : Bool) :
    (∀ side rep₀ hrep₀ rep₁ hrep₁,
      Game.IndistinguishableWithin
        (failStopPartitionGame (zeroRoundFairProtocol m) () side rep₀ hrep₀ rep₁ hrep₁)
        (fun _ _ => PMF.uniformOfFintype Bool)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0)) ∧
    (∀ corrupt honest,
      Game.IndistinguishableWithin (failStopQuitGame (zeroRoundFairProtocol m) () corrupt honest)
        (fun _ _ => PMF.uniformOfFintype Bool)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0)) ∧
    ((((zeroRoundFairProtocol m).evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 ⟨0, by omega⟩ = res.2 ⟨1, by omega⟩)) true).toReal = 1 / 2 ∧
    ((((zeroRoundConstProtocol m b).evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 ⟨0, by omega⟩ = res.2 ⟨1, by omega⟩)) true).toReal = 1 ∧
    ∀ side rep₀ hrep₀ rep₁ hrep₁,
      Game.IndistinguishableWithin
        (failStopPartitionGame (zeroRoundConstProtocol m b) () side rep₀ hrep₀ rep₁ hrep₁)
        (fun _ _ => PMF.pure b) (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  have hunif (k : Fin m) :
      (((zeroRoundFairProtocol m).evalWith noOracleWorld (fun _ => ())).map
        fun res => res.2 k) = PMF.uniformOfFintype Bool := by
    rw [protocol_evalWith_noOracle_eq, PMF.map_comp]
    change (ProbComp.eval (OracleComp.pi (zeroRoundFairProtocol m).sampleCoins)).map
        (fun c => c k) = _
    rw [ProbComp.eval_pi_eq_piFin, PMF.piFin_map_eval]
    simp [zeroRoundFairProtocol, ProbComp.eval_uniform]
  rcases zeroRound_indistinguishableWithin_of_honest_coin (zeroRoundFairProtocol m) () hunif with
    ⟨hpart, hquit, hagree⟩
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun h => by
    have hval := congrArg Fin.val h
    simp at hval
  refine ⟨hpart, hquit, hagree h01, ?_, ?_⟩
  · rw [protocol_evalWith_noOracle_eq, PMF.map_comp]
    have hc : ((fun res : ((k : Fin m) → PartyView (fun _ => Unit) (fun _ => Unit) [] k) ×
          ((k : Fin m) → Bool) => decide (res.2 ⟨0, by omega⟩ = res.2 ⟨1, by omega⟩)) ∘
        fun coins => (fun k => protocolViewDet (zeroRoundConstProtocol m b) (fun _ => ()) coins k,
          fun k => protocolOutDet (zeroRoundConstProtocol m b) (fun _ => ()) coins k)) =
        Function.const _ true := funext fun _ => by
      simp [protocolOutDet, Protocol.outputOfView, protocolViewDet, zeroRoundConstProtocol,
        Steps.outputAt]
    rw [hc, PMF.map_const]
    simp
  · intro side rep₀ hrep₀ rep₁ hrep₁ n _ strat _
    have hconst : failStopPartitionGame (zeroRoundConstProtocol m b) () side rep₀ hrep₀ rep₁
        hrep₁ strat n = PMF.pure b := by
      cases strat with
      | abortInitial c =>
        cases c using Fin.cases with
        | zero =>
          change (ProbComp.eval _).map (Function.const _ b) = _
          exact PMF.map_const _ _
        | succ c' =>
          obtain rfl : c' = 0 := Subsingleton.elim _ _
          change (ProbComp.eval _).map (Function.const _ b) = _
          exact PMF.map_const _ _
      | condAbort t _ => exact Fin.elim0 t
    change Game.advantage (failStopPartitionGame _ _ _ _ _ _ _ strat n) (PMF.pure b) ≤ 0
    rw [hconst, Game.advantage_self]

end ZeroRoundCharacterization

section HonestMajoritySeparation

/-- Phase-2 relay payload sent by party `d` to both peers: its coin XOR `(coins d).1 ^^ (coins d).2`
together with the shares `fromNext` (`u_{d+1 → d}`) and `fromPrev` (`u_{d+2 → d}`) received in
Phase 1. -/
structure FairCoin3Phase2Msg : Type where
  /-- Party `d`'s local share XOR `(coins d).1 ^^ (coins d).2`. -/
  shareXor : Bool
  /-- Phase-1 share received from `(d + 1) mod 3`. -/
  fromNext : Option Bool
  /-- Phase-1 share received from `(d + 2) mod 3`. -/
  fromPrev : Option Bool
  deriving DecidableEq

/-- `12`-round point-to-point schedule for `fairCoin3Protocol` (`6` Phase-1 share distributions,
followed by `6` Phase-2 coin/relay broadcasts). -/
@[expose] def fairCoin3Schedule : Schedule 3 noOracleSpec :=
  [ .message 0 1 (Option Bool)
  , .message 0 2 (Option Bool)
  , .message 1 2 (Option Bool)
  , .message 1 0 (Option Bool)
  , .message 2 0 (Option Bool)
  , .message 2 1 (Option Bool)
  , .message 0 1 (Option FairCoin3Phase2Msg)
  , .message 0 2 (Option FairCoin3Phase2Msg)
  , .message 1 2 (Option FairCoin3Phase2Msg)
  , .message 1 0 (Option FairCoin3Phase2Msg)
  , .message 2 0 (Option FairCoin3Phase2Msg)
  , .message 2 1 (Option FairCoin3Phase2Msg) ]

/-- Canonical early-quit message profile for `fairCoin3Schedule`: `none` at every round. -/
@[expose] def fairCoin3Quit : QuitMsgs fairCoin3Schedule :=
  (none, none, none, none, none, none, none, none, none, none, none, none, ())

private def fairCoin3DecodeParty (own : Bool × Bool) (uNext uPrev : Option Bool)
    (pNext pPrev : Option FairCoin3Phase2Msg) : Bool :=
  let (own0, own1) := own
  let shareSelf := own0 ^^ own1
  let shareNext := match pNext with
    | some msg => msg.shareXor
    | none => uNext.getD false ^^ (pPrev.bind (·.fromPrev)).getD false
  let sharePrev := match pPrev with
    | some msg => msg.shareXor
    | none => uPrev.getD false ^^ (pNext.bind (·.fromNext)).getD false
  shareSelf ^^ shareNext ^^ sharePrev

private def fairCoin3Steps :
    Steps (fun _ : Fin 3 => Unit × (Bool × Bool)) (fun _ => Bool) fairCoin3Schedule :=
  .message (fun (_, own) => some own.1) <|
  .message (fun ((_, own), _) => some own.2) <|
  .message (fun (((_, own), _), _) => some own.1) <|
  .message (fun ((((_, own), _), _), _) => some own.2) <|
  .message (fun (((((_, own), _), _), _), _) => some own.1) <|
  .message (fun ((((((_, own), _), _), _), _), _) => some own.2) <|
  .message (fun (((((((_, own), _), _), _), u10), u20), _) =>
    some ⟨own.1 ^^ own.2, u10 rfl, u20 rfl⟩) <|
  .message (fun ((((((((_, own), _), _), _), u10), u20), _), _) =>
    some ⟨own.1 ^^ own.2, u10 rfl, u20 rfl⟩) <|
  .message (fun (((((((((_, own), u01), _), _), _), _), u21), _), _) =>
    some ⟨own.1 ^^ own.2, u21 rfl, u01 rfl⟩) <|
  .message (fun ((((((((((_, own), u01), _), _), _), _), u21), _), _), _) =>
    some ⟨own.1 ^^ own.2, u21 rfl, u01 rfl⟩) <|
  .message (fun (((((((((((_, own), _), u02), u12), _), _), _), _), _), _), _) =>
    some ⟨own.1 ^^ own.2, u02 rfl, u12 rfl⟩) <|
  .message (fun ((((((((((((_, own), _), u02), u12), _), _), _), _), _), _), _), _) =>
    some ⟨own.1 ^^ own.2, u02 rfl, u12 rfl⟩) <|
  .done fun i st =>
    let (((((((((((((_, own), u01), u02), u12), u10), u20), u21), p01), p02), p12), p10),
      p20), p21) := st
    if h0 : i = 0 then
      fairCoin3DecodeParty own (u10 h0) (u20 h0) (p10 h0) (p20 h0)
    else if h1 : i = 1 then
      fairCoin3DecodeParty own (u21 h1) (u01 h1) (p21 h1) (p01 h1)
    else
      have h2 : i = 2 := by omega
      fairCoin3DecodeParty own (u02 h2) (u12 h2) (p02 h2) (p12 h2)

/-- Three-party secret-shared coin-flipping protocol along `fairCoin3Schedule`, achieving
`0`-error information-theoretic fairness against every static-partition `AbortStrategy` corrupting
at most `t = 1 < 3 / 2` party (and against any static coin-independent cutoff `quitFrom`; malicious
Phase-2 deviations and adaptive stopping rules beyond `AbortStrategy` are out of scope). -/
noncomputable def fairCoin3Protocol :
    Protocol 3 noOracleSpec fairCoin3Schedule (fun _ => Unit) (fun _ => Bool × Bool)
      (fun _ => Bool) where
  sampleCoins _ := ProbComp.uniform (Bool × Bool)
  steps := fairCoin3Steps

private def fairCoin3Xor (coins : Fin 3 → Bool × Bool) : Bool :=
  (coins 0).1 ^^ (coins 0).2 ^^ (coins 1).1 ^^ (coins 1).2 ^^ (coins 2).1 ^^ (coins 2).2

private def finNext3 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

private def finPrev3 : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 0
  | 2 => 1

private def fairCoin3SingleContrib (c : Fin 3) (q : ℕ) (pair : Bool × Bool) : Bool :=
  if q ≤ 2 * c.val then false
  else if q ≤ 2 * c.val + 1 then pair.1
  else pair.1 ^^ pair.2

private def fairCoin3FlipFirst (p : Fin 3) : (Fin 3 → Bool × Bool) ≃ (Fin 3 → Bool × Bool) where
  toFun coins k := if k = p then (!(coins k).1, (coins k).2) else coins k
  invFun coins k := if k = p then (!(coins k).1, (coins k).2) else coins k
  left_inv coins := funext fun k => by by_cases h : k = p <;> simp [h]
  right_inv coins := funext fun k => by by_cases h : k = p <;> simp [h]

private theorem fairCoin3_det_eq (coins : Fin 3 → Bool × Bool) (i : Fin 3) :
    protocolOutDet fairCoin3Protocol (fun _ => ()) coins i = fairCoin3Xor coins := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    simp only [protocolOutDet, Protocol.outputOfView, protocolViewDet, fairCoin3Protocol,
      fairCoin3Steps, Steps.outputAt, fairCoin3DecodeParty, fairCoin3Xor,
      Round.deliverMessage_apply, stepsExecDet] <;>
    (split_ifs <;> try contradiction) <;>
    simp only [Bool.xor_comm, Bool.xor_left_comm, Bool.xor_assoc]

private theorem fairCoin3_quit_lt6 (c j : Fin 3) (hj : j ≠ c) {q : ℕ} (hlt : q < 6)
    (coins : Fin 3 → Bool × Bool) :
    protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k == c) q coins j =
      (fairCoin3SingleContrib c q (coins c) ^^
        (coins (finNext3 c)).1 ^^ (coins (finNext3 c)).2 ^^
        (coins (finPrev3 c)).1 ^^ (coins (finPrev3 c)).2) := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    (try exact absurd rfl hj) <;>
    interval_cases q <;>
    simp only [protocolOutQuit, fairCoin3Protocol, fairCoin3Steps, fairCoin3Quit,
      fairCoin3SingleContrib, fairCoin3DecodeParty, finNext3, finPrev3, stepsExecQuit,
      Steps.outputAt, Round.deliverMessage_apply] <;>
    simp [Bool.xor_comm, Bool.xor_left_comm]

private theorem fairCoin3_quit_ge6_lt12 (c j : Fin 3) (hj : j ≠ c) {q : ℕ}
    (hq : 6 ≤ q) (hlt : q < 12) (coins : Fin 3 → Bool × Bool) :
    protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k == c) q coins j =
      fairCoin3Xor coins := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    (try exact absurd rfl hj) <;>
    interval_cases q <;>
    simp only [protocolOutQuit, fairCoin3Protocol, fairCoin3Steps, fairCoin3Quit,
      fairCoin3DecodeParty, fairCoin3Xor, stepsExecQuit, Steps.outputAt,
      Round.deliverMessage_apply] <;>
    simp [Bool.xor_comm, Bool.xor_left_comm]

private theorem fairCoin3_quit_ge6 (c j : Fin 3) (hjc : j ≠ c) {q : ℕ} (hq : 6 ≤ q)
    (coins : Fin 3 → Bool × Bool) :
    protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k == c) q coins j =
      fairCoin3Xor coins := by
  rcases Nat.lt_or_ge q 12 with hlt | hge
  · exact fairCoin3_quit_ge6_lt12 c j hjc hq hlt coins
  · rw [protocolOutQuit, ← fairCoin3_det_eq coins j, protocolOutDet, Protocol.outputOfView,
      protocolViewDet, stepsExecQuit_ge_length hge]

private theorem fairCoin3_quit_single_eq (c j : Fin 3) (hjc : j ≠ c) (q : ℕ)
    (coins : Fin 3 → Bool × Bool) :
    protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k == c) q coins j =
      (fairCoin3SingleContrib c q (coins c) ^^
        (coins (finNext3 c)).1 ^^ (coins (finNext3 c)).2 ^^
        (coins (finPrev3 c)).1 ^^ (coins (finPrev3 c)).2) := by
  rcases Nat.lt_or_ge q 6 with hlt | hge
  · exact fairCoin3_quit_lt6 c j hjc hlt coins
  · rw [fairCoin3_quit_ge6 c j hjc hge]
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
      simp only [fairCoin3SingleContrib, fairCoin3Xor, finNext3, finPrev3] <;>
      (split_ifs <;> try omega) <;>
      simp only [Bool.xor_comm, Bool.xor_left_comm, Bool.xor_assoc]

private theorem fairCoin3_quit_single_flipNext (c j : Fin 3) (hjc : j ≠ c) (q : ℕ)
    (coins : Fin 3 → Bool × Bool) :
    protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k == c) q
        (fairCoin3FlipFirst (finNext3 c) coins) j =
      !(protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k == c) q coins j) := by
  rw [fairCoin3_quit_single_eq c j hjc q, fairCoin3_quit_single_eq c j hjc q]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    simp [fairCoin3FlipFirst, finNext3, finPrev3]

private theorem fairCoin3_cond_flipNext (c : Fin 3) (q : ℕ) (hq : q < 6)
    (coins : Fin 3 → Bool × Bool) :
    protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k != c) q
        (fairCoin3FlipFirst (finNext3 c) coins) c =
      protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k != c) q coins c := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> interval_cases q <;>
    simp [protocolOutQuit, fairCoin3Protocol, fairCoin3Steps,
      fairCoin3Quit, fairCoin3DecodeParty, fairCoin3FlipFirst, finNext3, stepsExecQuit,
      Steps.outputAt, Round.deliverMessage_apply]

private theorem fairCoin3_xor_flipFirst (p : Fin 3) (coins : Fin 3 → Bool × Bool) :
    fairCoin3Xor (fairCoin3FlipFirst p coins) = !(fairCoin3Xor coins) := by
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl <;>
    simp [fairCoin3Xor, fairCoin3FlipFirst]

private theorem fairCoin3DecodeParty_flipFirst_ite {pN pP : Prop} [Decidable pN] [Decidable pP]
    {own : Bool × Bool} {uN uP : Option Bool} {xN xP : Bool}
    {fnN fpN fpN' fnP fnP' fpP : Option Bool} :
    fairCoin3DecodeParty (!own.1, own.2) uN uP
        (if pN then none else some ⟨xN, fnN, fpN⟩)
        (if pP then none else some ⟨xP, fnP, fpP⟩) =
      !(fairCoin3DecodeParty own uN uP
        (if pN then none else some ⟨xN, fnN, fpN'⟩)
        (if pP then none else some ⟨xP, fnP', fpP⟩)) := by
  by_cases hN : pN <;> by_cases hP : pP <;>
    simp [fairCoin3DecodeParty, hN, hP]

private theorem fairCoin3_quit_flipOwn (corrupt : Fin 3 → Bool) (q : ℕ) (honest : Fin 3)
    (coins : Fin 3 → Bool × Bool) :
    protocolOutQuit fairCoin3Protocol fairCoin3Quit corrupt q
        (fairCoin3FlipFirst honest coins) honest =
      !(protocolOutQuit fairCoin3Protocol fairCoin3Quit corrupt q coins honest) := by
  rcases (by omega : honest = 0 ∨ honest = 1 ∨ honest = 2) with rfl | rfl | rfl
  · simp only [protocolOutQuit, fairCoin3Protocol, fairCoin3Steps, fairCoin3Quit, stepsExecQuit,
      Steps.outputAt, Round.deliverMessage_apply, fairCoin3FlipFirst, ↓reduceDIte]
    exact fairCoin3DecodeParty_flipFirst_ite
  · simp only [protocolOutQuit, fairCoin3Protocol, fairCoin3Steps, fairCoin3Quit, stepsExecQuit,
      Steps.outputAt, Round.deliverMessage_apply, fairCoin3FlipFirst, ↓reduceDIte,
      dite_eq_right (by decide : (1 : Fin 3) ≠ 0)]
    exact fairCoin3DecodeParty_flipFirst_ite
  · simp only [protocolOutQuit, fairCoin3Protocol, fairCoin3Steps, fairCoin3Quit, stepsExecQuit,
      Steps.outputAt, Round.deliverMessage_apply, fairCoin3FlipFirst,
      dite_eq_right (by decide : (2 : Fin 3) ≠ 0), dite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
    exact fairCoin3DecodeParty_flipFirst_ite

private theorem uniformOfFintype_map_eq_uniform_bool_of_invol {α : Type*} [Fintype α] [Nonempty α]
    (e : α ≃ α) (f : α → Bool) (hflip : ∀ a, f (e a) = !(f a)) :
    (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype Bool := by
  have hfin := PMF.uniformOfFintype_map_eq_uniformOfFinset_of_equiv f Finset.univ
    Finset.univ_nonempty (fun _ => Finset.mem_univ _) fun y₁ _ y₂ _ => by
      by_cases hy : y₁ = y₂
      · subst hy
        exact ⟨Equiv.refl α, fun _ => Iff.rfl⟩
      · refine ⟨e, fun ω => ?_⟩
        rw [hflip]
        cases y₁ <;> cases y₂ <;> cases f ω <;> simp_all
  refine hfin.trans (PMF.ext fun b => ?_)
  simp [PMF.uniformOfFinset_apply, PMF.uniformOfFintype_apply]

/-- Honest execution of `fairCoin3Protocol` achieves exact `100%` agreement across all parties;
uniformity is proved separately by `fairCoin3Protocol_fair_quit`. -/
theorem fairCoin3Protocol_agree_det (i j : Fin 3) :
    (((fairCoin3Protocol.evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 i = res.2 j)) true).toReal = 1 := by
  have heq : ((fairCoin3Protocol.evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 i = res.2 j)) = PMF.pure true := by
    rw [protocol_evalWith_noOracle_eq, PMF.map_comp]
    have hcongr : ((fun res : ((k : Fin 3) →
            PartyView (fun _ => Unit) (fun _ => Bool × Bool) fairCoin3Schedule k) ×
          ((k : Fin 3) → Bool) => decide (res.2 i = res.2 j)) ∘
        fun coins => (fun k => protocolViewDet fairCoin3Protocol (fun _ => ()) coins k,
          fun k => protocolOutDet fairCoin3Protocol (fun _ => ()) coins k)) =
        Function.const _ true := funext fun coins => by
      simp [fairCoin3_det_eq]
    rw [hcongr, PMF.map_const]
  rw [heq]
  simp

private theorem stepsExecQuit_false {m : ℕ} {State Out : Fin m → Type}
    {sc : Schedule m noOracleSpec} {steps : Steps State Out sc} {q : QuitMsgs sc}
    {quitFrom : ℕ} {st : (i : Fin m) → State i} :
    stepsExecQuit q (fun _ => false) quitFrom steps st = stepsExecDet steps st :=
  match sc, steps, q, quitFrom, st with
  | [], .done _, (), _, _ => rfl
  | .message _ _ _ :: _, .message _ next, (_, qRest), quitFrom, _ => by
    simp only [stepsExecQuit, stepsExecDet, Bool.false_eq_true, and_false, ↓reduceIte]
    funext i
    exact Prod.ext rfl (congrFun (stepsExecQuit_false (steps := next) (q := qRest)
      (quitFrom := quitFrom - 1)) i)
  | .oracle op _ :: _, .oracle .., _, _, _ => op.elim

/-- Static early-quit agreement on `fairCoin3Protocol`: for any corrupt indicator `corrupt` and
any two honest parties `i, j` (`corrupt i = false`, `corrupt j = false`, which forces at most one
corrupt party when `i ≠ j`), `protocolOutQuit` outputs equal bits at every cutoff round `quitFrom`
(stated for static `protocolOutQuit`, not directly for `stepsExecCondAbort`). -/
theorem fairCoin3Protocol_agree_quit (corrupt : Fin 3 → Bool) (quitFrom : ℕ)
    (coins : Fin 3 → Bool × Bool) {i j : Fin 3} (hi : corrupt i = false)
    (hj : corrupt j = false) :
    protocolOutQuit fairCoin3Protocol fairCoin3Quit corrupt quitFrom coins i =
      protocolOutQuit fairCoin3Protocol fairCoin3Quit corrupt quitFrom coins j := by
  by_cases hij : i = j
  · subst hij
    rfl
  · have hcases : (corrupt = fun _ => false) ∨ (∃ c : Fin 3, corrupt = fun k => k == c) := by
      have hcard : (Finset.univ.filter fun k => corrupt k).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
        have hk1t : corrupt k₁ = true := (Finset.mem_filter.mp hk₁).2
        have hk2t : corrupt k₂ = true := (Finset.mem_filter.mp hk₂).2
        have hk1i : k₁ ≠ i := fun h => by simp [h, hi] at hk1t
        have hk1j : k₁ ≠ j := fun h => by simp [h, hj] at hk1t
        have hk2i : k₂ ≠ i := fun h => by simp [h, hi] at hk2t
        have hk2j : k₂ ≠ j := fun h => by simp [h, hj] at hk2t
        omega
      by_cases hempty : (Finset.univ.filter fun k => corrupt k) = ∅
      · left
        ext k
        simpa using (hempty ▸ Finset.notMem_empty k : k ∉ Finset.univ.filter fun j => corrupt j)
      · right
        obtain ⟨c, hc⟩ := Finset.ne_empty_iff_nonempty.mp hempty
        refine ⟨c, funext fun k => ?_⟩
        by_cases hkc : k = c
        · subst hkc
          simp [(Finset.mem_filter.mp hc).2]
        · have hkmem : k ∉ Finset.univ.filter fun j => corrupt j := fun hm =>
            hkc (Finset.card_le_one.mp hcard k hm c hc)
          cases hk : corrupt k
          · simp [hkc]
          · exfalso
            exact hkmem (by simp [hk])
    rcases hcases with rfl | ⟨c, rfl⟩
    · have hnone (p : Fin 3) :
          protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun _ => false) quitFrom coins p =
            fairCoin3Xor coins := by
        rw [← fairCoin3_det_eq coins p, protocolOutQuit, protocolOutDet, Protocol.outputOfView,
          protocolViewDet, stepsExecQuit_false]
      rw [hnone i, hnone j]
    · have hic : i ≠ c := fun h => by
        subst h
        simp at hi
      have hjc : j ≠ c := fun h => by
        subst h
        simp at hj
      rw [fairCoin3_quit_single_eq c i hic quitFrom coins,
        fairCoin3_quit_single_eq c j hjc quitFrom coins]

/-- Static early-quit fairness on `fairCoin3Protocol`: for every corrupt indicator `corrupt`
(including coalitions of size `2` or `3`) and every party `honest`, every static coin-independent
cutoff round `quitFrom` produces an exact uniform coin (`0` distinguishing advantage). Conditional
`AbortStrategy` separation between `t = 1` and `t = 2` is proved in
`fairCoin3Protocol_fair_le_one_abortStrategy` and
`fairCoin3Protocol_dishonest_majority_not_indistinguishableWithin`. -/
theorem fairCoin3Protocol_fair_quit (corrupt : Fin 3 → Bool) (honest : Fin 3) :
    (∀ quitFrom n,
      failStopQuitGame fairCoin3Protocol fairCoin3Quit corrupt honest quitFrom n =
        PMF.uniformOfFintype Bool) ∧
    Game.IndistinguishableWithin (failStopQuitGame fairCoin3Protocol fairCoin3Quit corrupt honest)
      (fun _ _ => PMF.uniformOfFintype Bool)
      (fun (_ : ℕ) (_ : Unit) (_ : ℕ) => True) (fun _ _ => 0) := by
  have hlaw : ∀ quitFrom n,
      failStopQuitGame fairCoin3Protocol fairCoin3Quit corrupt honest quitFrom n =
        PMF.uniformOfFintype Bool := fun quitFrom _ => by
    rw [failStopQuitGame]
    dsimp only [fairCoin3Protocol]
    rw [ProbComp.eval_pi_uniform]
    exact uniformOfFintype_map_eq_uniform_bool_of_invol (fairCoin3FlipFirst honest) _
      (fairCoin3_quit_flipOwn corrupt quitFrom honest)
  refine ⟨hlaw, fun n _ quitFrom _ => ?_⟩
  rw [hlaw quitFrom n, Game.advantage_self]

private theorem fairCoin3_uniq_side_sets (side : Fin 3 → Fin 2) (c : Fin 3)
    (huniq : ∀ i : Fin 3, side i = side c ↔ i = c) (s₀ s₁ : Fin 2) (hs : side c = s₀)
    (hne : s₁ ≠ s₀) :
    (fun i => side i == s₀) = (fun i => i == c) ∧
      (fun i => side i == s₁) = (fun i => i != c) := by
  refine ⟨funext fun i => Bool.eq_iff_iff.mpr ?_, funext fun i => Bool.eq_iff_iff.mpr ?_⟩
  · simp only [beq_iff_eq]
    rw [← huniq i, hs]
  · simp only [bne_iff_ne, ne_eq, beq_iff_eq]
    rw [← huniq i, hs]
    constructor <;> intro h <;> omega

private theorem fairCoin3_failStop_condAbort (side : Fin 3 → Fin 2)
    (rep₀ : Fin 3) (hrep₀ : side rep₀ = 0) (rep₁ : Fin 3) (hrep₁ : side rep₁ = 1)
    (t : Fin fairCoin3Schedule.length) (trigger : Bool)
    (hcard : (AbortStrategy.condAbort t trigger |>.corruptCoalition side).card ≤ 1) :
    (PMF.uniformOfFintype (Fin 3 → Bool × Bool)).map
        (protocolOutFailStop fairCoin3Protocol fairCoin3Quit side rep₀ hrep₀ rep₁ hrep₁
          (.condAbort t trigger)) =
      PMF.uniformOfFintype Bool := by
  set c : Fin 3 := roundSender (fairCoin3Schedule.get t)
  have hcard' : (Finset.univ.filter fun i => side i = side c).card ≤ 1 := by
    simpa [AbortStrategy.corruptCoalition, c] using hcard
  have huniq : ∀ i : Fin 3, side i = side c ↔ i = c := fun i =>
    ⟨fun hi => Finset.card_le_one.mp hcard' i (by simp [hi]) c (by simp), fun hi => hi ▸ rfl⟩
  let honest : Fin 3 := if side c = 0 then rep₁ else rep₀
  have hhon : honest ≠ c := by
    by_cases hs : side c = 0 <;> simp only [honest, hs, ↓reduceIte] <;> intro h <;>
      have := h ▸ hs <;> omega
  have htarget (coins : Fin 3 → Bool × Bool) :
      protocolOutFailStop fairCoin3Protocol fairCoin3Quit side rep₀ hrep₀ rep₁ hrep₁
        (.condAbort t trigger) coins =
      if protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun i => i != c) t.val coins c =
          trigger then
        protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun i => i == c) t.val coins honest
      else
        protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun i => i == c) (t.val + 1) coins
          honest := by
    rw [protocolOutFailStop_eq]
    by_cases hs : side c = 0
    · obtain ⟨h0, h1⟩ := fairCoin3_uniq_side_sets side c huniq 0 1 hs (by decide)
      have hs' : side (roundSender (fairCoin3Schedule.get t)) = 0 := hs
      simp only [honest, hs, hs', ↓reduceIte]
      rw [(huniq rep₀).mp (hs ▸ hrep₀), h0, h1]
    · have hs1 : side c = 1 := by omega
      obtain ⟨h0, h1⟩ := fairCoin3_uniq_side_sets side c huniq 1 0 hs1 (by decide)
      have hs' : ¬ side (roundSender (fairCoin3Schedule.get t)) = 0 := hs
      simp only [honest, hs, hs', ↓reduceIte]
      rw [(huniq rep₁).mp (hs1 ▸ hrep₁), h0, h1]
  rcases Nat.lt_or_ge t.val 6 with ht6 | ht6
  · refine uniformOfFintype_map_eq_uniform_bool_of_invol (fairCoin3FlipFirst (finNext3 c)) _
      fun coins => ?_
    rw [htarget, htarget, fairCoin3_cond_flipNext c t.val ht6]
    split_ifs <;> exact fairCoin3_quit_single_flipNext c honest hhon _ coins
  · have hconst : protocolOutFailStop fairCoin3Protocol fairCoin3Quit side rep₀ hrep₀ rep₁ hrep₁
        (.condAbort t trigger) = fairCoin3Xor := funext fun coins => by
      rw [htarget]
      split_ifs <;> exact fairCoin3_quit_ge6 c honest hhon (by omega) coins
    rw [hconst]
    exact uniformOfFintype_map_eq_uniform_bool_of_invol (fairCoin3FlipFirst 0) _
      (fairCoin3_xor_flipFirst 0)

/-- Information-theoretic honest-majority `AbortStrategy` fairness (`t ≤ 1 < 3 / 2`): for every
static partition `side : Fin 3 → Fin 2` and every Cleve strategy `strat : AbortStrategy 12`
corrupting at most `1` party, `failStopPartitionGame` produces an exact uniform coin (`0`-error
`Game.IndistinguishableWithin`). -/
theorem fairCoin3Protocol_fair_le_one_abortStrategy (side : Fin 3 → Fin 2)
    (rep₀ : Fin 3) (hrep₀ : side rep₀ = 0) (rep₁ : Fin 3) (hrep₁ : side rep₁ = 1) :
    (∀ strat : AbortStrategy fairCoin3Schedule.length,
      (strat.corruptCoalition side).card ≤ 1 → ∀ n,
        failStopPartitionGame fairCoin3Protocol fairCoin3Quit side rep₀ hrep₀ rep₁ hrep₁ strat n =
          PMF.uniformOfFintype Bool) ∧
    Game.IndistinguishableWithin
      (failStopPartitionGame fairCoin3Protocol fairCoin3Quit side rep₀ hrep₀ rep₁ hrep₁)
      (fun _ _ => PMF.uniformOfFintype Bool)
      (fun n (b : ℕ) strat => WithinCoalitionStep side n (1, b) strat) (fun _ _ => 0) := by
  have hlaw : ∀ strat : AbortStrategy fairCoin3Schedule.length,
      (strat.corruptCoalition side).card ≤ 1 → ∀ n,
        failStopPartitionGame fairCoin3Protocol fairCoin3Quit side rep₀ hrep₀ rep₁ hrep₁ strat n =
          PMF.uniformOfFintype Bool := by
    intro strat hcard n
    cases strat with
    | abortInitial s =>
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
      · exact (fairCoin3Protocol_fair_quit (fun i => side i == 0) rep₁).1 0 n
      · exact (fairCoin3Protocol_fair_quit (fun i => side i == 1) rep₀).1 0 n
    | condAbort t trigger =>
      rw [failStopPartitionGame]
      dsimp only [fairCoin3Protocol]
      rw [ProbComp.eval_pi_uniform]
      exact fairCoin3_failStop_condAbort side rep₀ hrep₀ rep₁ hrep₁ t trigger hcard
  refine ⟨hlaw, fun n b strat ⟨hcard, _⟩ => ?_⟩
  rw [hlaw strat hcard n, Game.advantage_self]

/-- Dishonest-majority (`t = 2 = ⌈3 / 2⌉`) impossibility on `fairCoin3Protocol`: under `halfSide 3`
(`{0, 1}` vs `{2}`), some fail-stop strategy corrupting at most `2` parties achieves bias
`≥ 1 / 50`, refuting `Game.IndistinguishableWithin` for any step budget `b ≥ 12` and error bound
`< 1 / 50`. -/
theorem fairCoin3Protocol_dishonest_majority_not_indistinguishableWithin
    {ε : ℕ → ℕ × ℕ → ℝ≥0} (n b : ℕ) (hb : 12 ≤ b) (hε : (ε n (2, b) : ℝ) < 1 / 50) :
    let rep₀ : Fin 3 := ⟨0, by decide⟩
    let rep₁ : Fin 3 := ⟨2, by decide⟩
    let hrep₀ : halfSide 3 rep₀ = 0 := by decide
    let hrep₁ : halfSide 3 rep₁ = 1 := by decide
    ¬ Game.IndistinguishableWithin
        (failStopPartitionGame fairCoin3Protocol fairCoin3Quit (halfSide 3) rep₀ hrep₀ rep₁ hrep₁)
        (fun _ _ => PMF.uniformOfFintype Bool) (WithinCoalitionStep (halfSide 3)) ε := by
  dsimp only
  have hdis : (((fairCoin3Protocol.evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 ⟨0, by decide⟩ ≠ res.2 ⟨2, by decide⟩)) true).toReal = 0 := by
    have hnot : (fun res : ((k : Fin 3) →
          PartyView (fun _ => Unit) (fun _ => Bool × Bool) fairCoin3Schedule k) ×
          ((k : Fin 3) → Bool) => decide (res.2 ⟨0, by decide⟩ ≠ res.2 ⟨2, by decide⟩)) =
        (! ·) ∘ fun res => decide (res.2 (0 : Fin 3) = res.2 (2 : Fin 3)) :=
      funext fun res => by by_cases h : res.2 (0 : Fin 3) = res.2 (2 : Fin 3) <;> simp [h]
    rw [hnot, ← PMF.map_comp, PMF.map_apply, tsum_bool]
    simp only [Bool.not_false, Bool.not_true, Bool.true_eq_false, ↓reduceIte, add_zero]
    rw [PMF.toReal_false_eq_one_sub, fairCoin3Protocol_agree_det 0 2, sub_self]
  have hgoal := mpc_cleve_half_corrupt_not_indistinguishableWithin (by decide : 2 ≤ 3)
    fairCoin3Protocol fairCoin3Quit (PMF.uniformOfFintype Bool) (ε := ε) n b hb
  dsimp only at hgoal
  rw [hdis, Game.coe_succProbability, PMF.uniformOfFintype_bool_apply_toReal] at hgoal
  apply hgoal
  norm_num [fairCoin3Schedule] at hε ⊢
  exact hε

end HonestMajoritySeparation

end Cslib.Crypto.Protocols.MPC.CleveLowerBound
