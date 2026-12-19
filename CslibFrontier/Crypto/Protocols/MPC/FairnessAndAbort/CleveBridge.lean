/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.CleveLowerBound
public import CslibFrontier.Crypto.Protocols.MPC.CleveMultiparty
public import CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.Hierarchy

import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Cleve Fairness-Impossibility Bridge and `F_Com`-Hybrid Coin Flipping with Identifiable Abort

This module bridges the finite-round two-party and multiparty fail-stop coin-flipping bias lower
bounds of `CleveLowerBound` and `CleveMultiparty` ([Cleve1986], Sections 2.1–2.2, pp. 364–367 and
Sections 3.1–3.2, pp. 367–368) into the `MPC.Malicious` / `FairnessAndAbort` hierarchy with the
sharp `1 * ε` constant for both non-aborting fairness (`StatisticallyMaliciousSecure .fair`) and
guaranteed output delivery (`StatisticallyMaliciousSecure .delivery`), and contrasts Cleve's
dishonest-majority barrier with an original `F_Com`-hybrid commit-and-reveal `m`-party
coin-flipping construction achieving exact `IdentifiableAbort (m - 1) 0` via
`PublicBlameAuditLayer.upgrade_identifiableAbort` (the `F_Com`-hybrid construction is original to
this library and not part of [Cleve1986]).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.coinFlipFunctionality`: ideal uniform coin-flip
  functionality delivering a common uniform bit to all `m` parties.
* `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.twoPartyFailStopRealModel`: **non-aborting**
  fail-stop `RealModel` wrapping `TwoPartyCoinFlip r`.
* `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.multipartyRepFailStopRealModel`: **non-aborting**
  representative-party fail-stop projection `RealModel` wrapping `MPC.Protocol m noOracleSpec`
  with `QuitMsgs` under the balanced partition `halfSide m`.
* `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.fComCoinFlipDecision`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.FComCoinFlipAdversary`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.fComCoinFlipTranscriptModel`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.fComPublicBlameLayer`: two-phase `F_Com`-hybrid
  commit-and-reveal `m`-party coin-flipping protocol with purely public blame audit (zero coalition
  or adversary oracle arguments).

## Main results

* `cleve_twoParty_guessingAdvantage_ge`, `cleve_twoParty_nonAbortingFair_bias_lower_bound`,
  `not_nonAbortingFair_twoPartyCoinFlip`, `cleve_twoParty_god_bias_lower_bound`,
  `not_god_twoPartyCoinFlip`: sharp `1 * ε` quantitative fail-stop lower bounds and impossibility
  of non-aborting fairness and GOD for two-party `TwoPartyCoinFlip r`.
* `cleve_multiparty_dishonestMajority_nonAbortingFair_impossibility`,
  `cleve_multiparty_dishonestMajority_god_impossibility`,
  `cleve_two_t_dishonestMajority_god_impossibility`: sharp `1 * ε` multiparty dishonest-majority
  (`k ≥ ⌈m / 2⌉` and `n = 2t`) non-aborting fairness and GOD impossibilities.
* `fComPublicBlameLayer_sound`, `fComCoinFlip_unanimousAbort`, `fComCoinFlip_identifiableAbort`,
  `fComCoinFlip_honest_complete_prob`, `fComCoinFlip_noFalseAccusation_prob`: exact dishonest-
  majority `UnanimousAbort (m - 1) 0` and `IdentifiableAbort (m - 1) 0` (via
  `PublicBlameAuditLayer.upgrade_identifiableAbort`) with honest completeness `Pr = 1` and
  deterministic zero false accusation `Pr = 0`.

## References

* [R. Cleve, *Limits on the Security of Coin Flips when Half the Processors Are Faulty*][Cleve1986],
  Sections 2.1–2.2 (pp. 364–367) and Sections 3.1–3.2 (pp. 367–368) (Sections 1–3 only).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.FairnessAndAbort

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Malicious
open Cslib.Crypto.Protocols.MPC.CleveLowerBound Cslib.Probability
open scoped NNReal

/-! ### 1. Ideal Coin-Flip Functionality and Sharp Non-Aborting Fairness Bound -/

/-- Ideal `m`-party coin-flipping functionality: ignores all inputs and outputs a single shared
uniform random bit `b : Bool` to all `m` parties. -/
@[expose] noncomputable def coinFlipFunctionality (m : ℕ) :
    OptFunctionality (Fin m) (fun _ => Unit) (fun _ => Bool) :=
  fun _ => (PMF.uniformOfFintype Bool).map fun b _ => b

private theorem idealFair_coinFlip_some_le_half {m : ℕ} {C : Finset (Fin m)} {AdvOut : Type}
    (S : FairSimulator (Fin m) (fun _ => Unit) (fun _ => Bool) C AdvOut)
    (h : Fin m) (hh : h ∉ C) (b : Bool) :
    (idealFair (coinFlipFunctionality m) C S (fun _ => ())).toOuterMeasure
      {o | o.honestOut h hh = some b} ≤ (2 : ENNReal)⁻¹ := by
  rw [idealFair, PMF.toOuterMeasure_bind_apply]
  calc ∑' act, (S.chooseAction fun _ => ()) act * _
      ≤ ∑' act, (S.chooseAction fun _ => ()) act * (2 : ENNReal)⁻¹ := by
        refine tsum_le_tsum fun act => mul_le_mul_right ?_ _
        cases act with
        | inl sa =>
          have h0 : ((S.finishAbort sa).map fun a =>
              ({ honestOut := fun _ _ => none, advOut := a } :
                ExecutionOutcome (Fin m) (fun _ => Bool) C AdvOut)).toOuterMeasure
                {o | o.honestOut h hh = some b} = 0 :=
            PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun o ho hmem => by
              supp_cases ho; simp at hmem
          rw [h0]; exact zero_le
        | inr p =>
          simp only [coinFlipFunctionality, PMF.bind_map, PMF.toOuterMeasure_bind_apply, tsum_bool]
          have hside (b' : Bool) :
              ((S.finishDeliver p.2 fun _ => b').map fun a =>
                ({ honestOut := fun _ _ => some b', advOut := a } :
                  ExecutionOutcome (Fin m) (fun _ => Bool) C AdvOut)).toOuterMeasure
                  {o | o.honestOut h hh = some b} = if b' = b then 1 else 0 := by
            by_cases hbb : b' = b
            · subst hbb
              rw [ite_eq_left rfl, PMF.toOuterMeasure_map_apply]
              have hu : ((fun a => ({ honestOut := fun _ _ => some b', advOut := a } :
                  ExecutionOutcome (Fin m) (fun _ => Bool) C AdvOut)) ⁻¹'
                  {o | o.honestOut h hh = some b'}) = Set.univ :=
                Set.eq_univ_iff_forall.mpr fun _ => rfl
              rw [hu, PMF.toOuterMeasure_apply]; simp
            · rw [ite_eq_right hbb]
              exact PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun o ho hmem => by
                supp_cases ho; exact hbb (Option.some.inj hmem)
          cases b <;> simp [hside]
    _ = (2 : ENNReal)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem abs_sub_half_le_of_closeTo_idealFair_coinFlip {m : ℕ} {C : Finset (Fin m)}
    {AdvOut : Type} {ε : ℝ≥0} {μR : PMF (ExecutionOutcome (Fin m) (fun _ => Bool) C AdvOut)}
    (S : FairSimulator (Fin m) (fun _ => Unit) (fun _ => Bool) C AdvOut)
    (h : Fin m) (hh : h ∉ C)
    (hnonAbort : ∀ o ∈ μR.support, (o.honestOut h hh).isSome)
    (hclose : CloseTo μR (idealFair (coinFlipFunctionality m) C S (fun _ => ())) ε) :
    |Pr[μR, {o | o.honestOut h hh = some true}] - 1 / 2| ≤ (ε : ℝ) := by
  have hle (b : Bool) : Pr[μR, {o | o.honestOut h hh = some b}] ≤ 1 / 2 + (ε : ℝ) := by
    have h1 : μR.toOuterMeasure {o | o.honestOut h hh = some b} ≤ (2 : ENNReal)⁻¹ + ε :=
      (hclose _).trans (add_le_add (idealFair_coinFlip_some_le_half S h hh b) le_rfl)
    ennreal_to_real at h1
    simpa [one_div] using h1
  have hsum_enn : μR.toOuterMeasure {o | o.honestOut h hh = some true} +
      μR.toOuterMeasure {o | o.honestOut h hh = some false} = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
    have hcongr : (∑' o, ({o | o.honestOut h hh = some true}.indicator μR o +
        {o | o.honestOut h hh = some false}.indicator μR o)) = ∑' o, μR o := tsum_congr fun o => by
      by_cases hm : μR o = 0
      · simp [Set.indicator, hm]
      · cases hval : o.honestOut h hh with
        | none =>
          have := hnonAbort o ((PMF.mem_support_iff μR o).mpr hm)
          simp [hval] at this
        | some b => cases b <;> simp [Set.indicator, hval]
    rw [hcongr, μR.tsum_coe]
  have hsum : Pr[μR, {o | o.honestOut h hh = some true}] +
      Pr[μR, {o | o.honestOut h hh = some false}] = 1 := by
    ennreal_to_real at hsum_enn
    exact hsum_enn
  exact abs_le.mpr ⟨by linarith [hle false], by linarith [hle true]⟩

private theorem prob_map_abortOut_eq {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r)
    (strat : AbortStrategy r) :
    Pr[P.jointCoins.map (P.abortOut strat)] = P.abortProb strat := by
  rw [TwoPartyCoinFlip.abortProb_eq, PMF.map_apply_toReal]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases P.abortOut strat c <;> simp

/-! ### 2. Two-Party Cleve Fail-Stop Impossibility (Non-Aborting Fairness & GOD) -/

private def twoPartyCorruptParty {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r)
    (strat : AbortStrategy r) : Fin 2 :=
  match strat with
  | .abortInitial c => c
  | .condAbort t _ => P.sender t

private def twoPartyHonestParty {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r)
    (strat : AbortStrategy r) : Fin 2 :=
  if twoPartyCorruptParty P strat = 0 then 1 else 0

private theorem twoPartyHonestParty_notMem_singleton {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r)
    (strat : AbortStrategy r) :
    twoPartyHonestParty P strat ∉ ({twoPartyCorruptParty P strat} : Finset (Fin 2)) := by
  simp only [twoPartyHonestParty, Finset.mem_singleton]
  generalize twoPartyCorruptParty P strat = c
  fin_cases c <;> decide

/-- **Non-aborting** two-party fail-stop `RealModel` induced by `P : TwoPartyCoinFlip r`:
honest parties always output a bit (falling back to their backup table on early abort, never
outputting `⊥`), while an adversary controlling `C` executes either the honest run (`none`) or any
`AbortStrategy r` whose corrupt party belongs to `C`. -/
@[expose] noncomputable def twoPartyFailStopRealModel {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r) :
    RealModel.{0, 0} (Fin 2) (fun _ => Unit) (fun _ => Bool) where
  Adv C := Option {strat : AbortStrategy r //
    (match strat with | .abortInitial c => c | .condAbort t _ => P.sender t) ∈ C}
  baseline _ := none
  AdvOut _ := PUnit
  exec {_C} A _ :=
    match A with
    | none =>
      P.jointCoins.map fun c =>
        ⟨fun i _ => some (if i = 0 then P.out₀ (Fin.last r) c else P.out₁ (Fin.last r) c), ()⟩
    | some ⟨strat, _⟩ =>
      P.jointCoins.map fun c => ⟨fun _ _ => some (P.abortOut strat c), ()⟩

/-- **Cleve two-party `Game.guessingAdvantage` lower bound** (`ℝ≥0`): for every `r`-message
two-party coin flip `P`, some fail-stop `AbortStrategy r` induces a post-abort honest bit game
with `Game.guessingAdvantage ≥ (1 / 2 - P.disagreeProb) / (2 * r + 1)`. -/
theorem cleve_twoParty_guessingAdvantage_ge {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r) :
    ∃ strat : AbortStrategy r,
      (1 / 2 - P.disagreeProb) / (2 * r + 1 : ℝ) ≤
        (Game.guessingAdvantage (P.jointCoins.map (P.abortOut strat)) : ℝ) := by
  obtain ⟨strat, hstrat⟩ := cleve_exists_half_biasing_abort P
  refine ⟨strat, ?_⟩
  rw [Game.coe_guessingAdvantage]
  have hsucc : (Game.succProbability (P.jointCoins.map (P.abortOut strat)) : ℝ) =
      P.abortProb strat := by
    rw [← prob_map_abortOut_eq P strat]; rfl
  rwa [hsucc]

private theorem prob_twoPartyFailStop_true {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r)
    {C : Finset (Fin 2)} (strat : AbortStrategy r) (hadm : twoPartyCorruptParty P strat ∈ C)
    (h : Fin 2) (hh : h ∉ C) :
    Pr[(twoPartyFailStopRealModel P).exec (C := C) (some ⟨strat, hadm⟩) (fun _ => ()),
        {o | o.honestOut h hh = some true}] = P.abortProb strat := by
  rw [← prob_map_abortOut_eq P strat]
  let μ := (twoPartyFailStopRealModel P).exec (C := C) (some ⟨strat, hadm⟩) (fun _ => ())
  have hmem : μ.toOuterMeasure {o | o.honestOut h hh = some true} =
      (μ.map fun o => decide (o.honestOut h hh = some true)) true :=
    (PMF.map_decide_apply_true μ _).symm
  have hmap : μ.map (fun o => decide (o.honestOut h hh = some true)) =
      P.jointCoins.map (P.abortOut strat) := by
    simp only [μ, twoPartyFailStopRealModel, PMF.map_comp, Function.comp_def]
    refine congrArg (fun f => P.jointCoins.map f) (funext fun c => ?_)
    cases P.abortOut strat c <;> rfl
  change (μ.toOuterMeasure _).toReal = _
  rw [hmem, hmap]

/-- **Sharp Cleve non-aborting fairness bias lower bound (two-party)**: any non-aborting two-party
fail-stop coin-flipping protocol (`twoPartyFailStopRealModel P`) achieving
`StatisticallyMaliciousSecure .fair 1 ε` must have `(1 / 2 - P.disagreeProb) / (2 * r + 1) ≤ ε`. -/
theorem cleve_twoParty_nonAbortingFair_bias_lower_bound {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r)
    {ε : ℝ≥0}
    (hfair : StatisticallyMaliciousSecure .fair 1 ε (twoPartyFailStopRealModel P)
      (coinFlipFunctionality 2)) :
    (1 / 2 - P.disagreeProb) / (2 * r + 1 : ℝ) ≤ (ε : ℝ) := by
  obtain ⟨strat, hstrat⟩ := cleve_exists_half_biasing_abort P
  let c := twoPartyCorruptParty P strat
  let h := twoPartyHonestParty P strat
  have hh : h ∉ ({c} : Finset (Fin 2)) := twoPartyHonestParty_notMem_singleton P strat
  have hadm : twoPartyCorruptParty P strat ∈ ({c} : Finset (Fin 2)) := Finset.mem_singleton_self c
  obtain ⟨S, hS⟩ := hfair {c} (by simp) (some ⟨strat, hadm⟩)
  have hle := abs_sub_half_le_of_closeTo_idealFair_coinFlip S h hh
    (fun o ho => by supp_cases ho [twoPartyFailStopRealModel]; rfl) (hS (fun _ => ()))
  rw [prob_twoPartyFailStop_true P strat hadm h hh] at hle
  exact hstrat.trans hle

/-- **Sharp Cleve non-aborting fairness impossibility (two-party)**: no non-aborting `r`-message
fail-stop two-party coin-flipping protocol achieves `StatisticallyMaliciousSecure .fair 1 ε` when
`ε < (1 / 2 - P.disagreeProb) / (2 * r + 1)`. -/
theorem not_nonAbortingFair_twoPartyCoinFlip {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r) {ε : ℝ≥0}
    (hε : (ε : ℝ) < (1 / 2 - P.disagreeProb) / (2 * r + 1 : ℝ)) :
    ¬ StatisticallyMaliciousSecure .fair 1 ε (twoPartyFailStopRealModel P)
      (coinFlipFunctionality 2) :=
  fun hfair => not_le_of_gt hε (cleve_twoParty_nonAbortingFair_bias_lower_bound P hfair)

/-- Any two-party fail-stop coin-flipping protocol achieving `StatisticallyMaliciousSecure .delivery
1 ε` must have error `ε ≥ (1 / 2 - P.disagreeProb) / (2 * r + 1)`. -/
theorem cleve_twoParty_god_bias_lower_bound {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r) {ε : ℝ≥0}
    (hgod : StatisticallyMaliciousSecure .delivery 1 ε (twoPartyFailStopRealModel P)
      (coinFlipFunctionality 2)) :
    (1 / 2 - P.disagreeProb) / (2 * r + 1 : ℝ) ≤ (ε : ℝ) :=
  cleve_twoParty_nonAbortingFair_bias_lower_bound P hgod.fair_of_delivery

/-- **Cleve GOD impossibility (two-party)**: no `r`-message two-party coin-flipping protocol with
disagreement `P.disagreeProb` achieves `StatisticallyMaliciousSecure .delivery 1 ε` for
`ε < (1 / 2 - P.disagreeProb) / (2 * r + 1)`. -/
theorem not_god_twoPartyCoinFlip {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r) {ε : ℝ≥0}
    (hε : (ε : ℝ) < (1 / 2 - P.disagreeProb) / (2 * r + 1 : ℝ)) :
    ¬ StatisticallyMaliciousSecure .delivery 1 ε (twoPartyFailStopRealModel P)
      (coinFlipFunctionality 2) :=
  fun hgod => not_le_of_gt hε (cleve_twoParty_god_bias_lower_bound P hgod)

/-! ### 3. Multiparty Representative-Party Fail-Stop Cleve Barrier -/

/-- **Non-aborting representative-party fail-stop projection model** induced by an `m`-party plain
point-to-point protocol `proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool)`
with quit messages `q` under the balanced partition `halfSide m` (`m ≥ 2`). In the fail-stop branch
`some ⟨strat, _⟩`, this model projects every honest slot to the representative honest party's
fail-stop output `protocolOutFailStop` monitored by `CleveMultiparty.mpc_cleve_half_corrupt_bias`.
-/
@[expose] noncomputable def multipartyRepFailStopRealModel {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) :
    RealModel.{0, 0} (Fin m) (fun _ => Unit) (fun _ => Bool) where
  Adv C := Option {strat : AbortStrategy sc.length // strat.corruptCoalition (halfSide m) = C}
  baseline _ := none
  AdvOut _ := PUnit
  exec {_C} A _ :=
    let rep₀ : Fin m := ⟨0, by omega⟩
    let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
    let hrep₀ : halfSide m rep₀ = 0 := by
      simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]; omega
    let hrep₁ : halfSide m rep₁ = 1 := by simp [halfSide, rep₁]
    match A with
    | none =>
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map fun coins =>
        ⟨fun i _ => some (protocolOutDet proto (fun _ => ()) coins i), ()⟩
    | some ⟨strat, _⟩ =>
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map fun coins =>
        ⟨fun _ _ =>
          some (protocolOutFailStop proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁ strat coins), ()⟩

/-- Honest agreement probability between the two canonical balanced-partition representatives
`⟨0, _⟩` and `⟨(m + 1) / 2, _⟩` in `proto`. -/
@[expose] noncomputable def multipartyAgreeProb {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool)) : ℝ :=
  Pr[(proto.evalWith noOracleWorld (fun _ => ())).map
    fun res => decide (res.2 ⟨0, by omega⟩ = res.2 ⟨(m + 1) / 2, by omega⟩)]

private theorem prob_multipartyRepFailStop_true {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (strat : AbortStrategy sc.length)
    (h : Fin m) (hh : h ∉ strat.corruptCoalition (halfSide m)) :
    let rep₀ : Fin m := ⟨0, by omega⟩
    let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
    let hrep₀ : halfSide m rep₀ = 0 := by
      simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]; omega
    let hrep₁ : halfSide m rep₁ = 1 := by simp [halfSide, rep₁]
    Pr[(multipartyRepFailStopRealModel hm proto q).exec
        (C := strat.corruptCoalition (halfSide m)) (some ⟨strat, rfl⟩) (fun _ => ()),
        {o | o.honestOut h hh = some true}] =
      Pr[(ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
        fun coins =>
          protocolOutFailStop proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁ strat coins] := by
  intro rep₀ rep₁ hrep₀ hrep₁
  let μR := (multipartyRepFailStopRealModel hm proto q).exec
    (C := strat.corruptCoalition (halfSide m)) (some ⟨strat, rfl⟩) (fun _ => ())
  have hmem : μR.toOuterMeasure {o | o.honestOut h hh = some true} =
      (μR.map fun o => decide (o.honestOut h hh = some true)) true :=
    (PMF.map_decide_apply_true μR _).symm
  have hmap : μR.map (fun o => decide (o.honestOut h hh = some true)) =
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
        (fun coins =>
          protocolOutFailStop proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁ strat coins) := by
    simp only [μR, multipartyRepFailStopRealModel, PMF.map_comp, Function.comp_def]
    refine congrArg (fun f => (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map f)
      (funext fun coins => ?_)
    cases protocolOutFailStop proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁ strat coins <;> rfl
  change (μR.toOuterMeasure _).toReal = _
  rw [hmem, hmap]

/-- **Sharp Cleve dishonest-majority non-aborting fairness impossibility (multiparty representative
projection)**: for `m ≥ 2` and `k ≥ (m + 1) / 2`, no non-aborting fail-stop point-to-point protocol
achieves `StatisticallyMaliciousSecure .fair k ε` on `multipartyRepFailStopRealModel` when
`ε < (agree - 1 / 2) / (2 * sc.length + 1)`. -/
theorem cleve_multiparty_dishonestMajority_nonAbortingFair_impossibility {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) {k : ℕ} (hk : (m + 1) / 2 ≤ k) {ε : ℝ≥0}
    (hε : (ε : ℝ) < (multipartyAgreeProb hm proto - 1 / 2) / (2 * sc.length + 1 : ℝ)) :
    ¬ StatisticallyMaliciousSecure .fair k ε (multipartyRepFailStopRealModel hm proto q)
      (coinFlipFunctionality m) := by
  intro hfair
  obtain ⟨strat, hcard, hrepNotMem, hbias⟩ := mpc_cleve_half_corrupt_bias hm proto q
  let rep₀ : Fin m := ⟨0, by omega⟩
  let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
  let h := strat.honestRep (halfSide m) rep₀ rep₁
  obtain ⟨S, hS⟩ := hfair (strat.corruptCoalition (halfSide m)) (hcard.trans hk) (some ⟨strat, rfl⟩)
  have hle := abs_sub_half_le_of_closeTo_idealFair_coinFlip S h hrepNotMem
    (fun o ho => by supp_cases ho [multipartyRepFailStopRealModel]; rfl) (hS (fun _ => ()))
  rw [prob_multipartyRepFailStop_true hm proto q strat h hrepNotMem] at hle
  have hbound : (multipartyAgreeProb hm proto - 1 / 2) / (2 * sc.length + 1 : ℝ) ≤ (ε : ℝ) :=
    hbias.trans hle
  linarith

/-- **Cleve dishonest-majority GOD impossibility (multiparty representative projection)**: for
`m ≥ 2` parties and any dishonest-majority corruption threshold `k ≥ (m + 1) / 2`, no
`sc.length`-message point-to-point protocol achieves `StatisticallyMaliciousSecure .delivery k ε`
on `multipartyRepFailStopRealModel` when `ε < (agree - 1 / 2) / (2 * sc.length + 1)`. -/
theorem cleve_multiparty_dishonestMajority_god_impossibility {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) {k : ℕ} (hk : (m + 1) / 2 ≤ k) {ε : ℝ≥0}
    (hε : (ε : ℝ) < (multipartyAgreeProb hm proto - 1 / 2) / (2 * sc.length + 1 : ℝ)) :
    ¬ StatisticallyMaliciousSecure .delivery k ε (multipartyRepFailStopRealModel hm proto q)
      (coinFlipFunctionality m) :=
  fun hgod =>
    cleve_multiparty_dishonestMajority_nonAbortingFair_impossibility hm proto q hk hε
      hgod.fair_of_delivery

/-- Explicit `n = 2 * t` (`t`-corruption) specialization of Cleve's dishonest-majority GOD
impossibility. -/
theorem cleve_two_t_dishonestMajority_god_impossibility {t : ℕ} (ht : 1 ≤ t)
    {sc : Schedule (2 * t) noOracleSpec} {Coins : Fin (2 * t) → Type}
    (proto : Protocol (2 * t) noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) {ε : ℝ≥0}
    (hε : (ε : ℝ) < (multipartyAgreeProb (by omega) proto - 1 / 2) / (2 * sc.length + 1 : ℝ)) :
    ¬ StatisticallyMaliciousSecure .delivery t ε (multipartyRepFailStopRealModel (by omega) proto q)
      (coinFlipFunctionality (2 * t)) :=
  cleve_multiparty_dishonestMajority_god_impossibility (by omega) proto q (by omega) hε

/-! ### 4. Original `F_Com`-Hybrid Commit-and-Reveal Coin Flip with Identifiable Abort -/

private def xorBits {m : ℕ} (b : Fin m → Bool) : Bool :=
  decide ((∑ i : Fin m, if b i then (1 : ZMod 2) else 0) = 1)

private theorem zmod2_ite_decide (z : ZMod 2) :
    (if decide (z = 1) = true then (1 : ZMod 2) else 0) = z := by
  fin_cases z <;> rfl

/-- **Purely public** reveal-to-outcome and blame function for the `F_Com`-hybrid commit-and-reveal
`m`-party coin-flipping protocol (zero coalition `C` and zero adversary `A` parameters):
if every party `i : Fin m` validly opens its committed bit (`(reveals i).isSome`), all parties
receive `some (xor ...)` with `blame = none`; otherwise all parties abort and unanimously blame
the least party index `j* : Fin m` with `reveals j* = none`. -/
@[expose] def fComCoinFlipDecision {m : ℕ} (reveals : Fin m → Option Bool) :
    Option Bool × Option (Fin m) :=
  if h : ∀ i : Fin m, (reveals i).isSome then
    (some (decide ((∑ i : Fin m, if (reveals i).get (h i) then (1 : ZMod 2) else 0) = 1)), none)
  else
    let bad : Finset (Fin m) := Finset.univ.filter fun i => (reveals i).isNone
    if hbad : bad.Nonempty then (none, some (bad.min' hbad)) else (none, none)

/-- Two-phase rushing adversary for the `F_Com`-hybrid commit-and-reveal `m`-party coin-flipping
protocol:
1. `commit`: commits corrupt parties' bits `(j : C) → Bool` to `F_Com` **before** observing any
   honest party's bit (locked by ideal commitment hiding/binding).
2. `decideOpen`: after observing all honest parties' revealed bits `(i ∉ C ↦ b_i)` and its own
   committed bits `b_C`, chooses for each `j ∈ C` whether `F_Com` validly opens `some (b_C j)`
   (`true`) or aborts / fails opening to `none` (`false`). -/
structure FComCoinFlipAdversary (m : ℕ) (C : Finset (Fin m)) where
  /-- Phase 1: commit corrupt bits into `F_Com` independently of honest randomness. -/
  commit : PMF ((j : C) → Bool)
  /-- Phase 2 (rushing): given corrupt commitments and honest openings, choose which corrupt
  parties validly open (`true`) vs. abort (`false`). -/
  decideOpen : ((j : C) → Bool) → ({i : Fin m // i ∉ C} → Bool) → PMF ((j : C) → Bool)

/-- Honest (non-aborting) adversary for `FComCoinFlipAdversary`: commits uniform bits and always
opens validly. -/
@[expose] noncomputable def FComCoinFlipAdversary.honest (m : ℕ) (C : Finset (Fin m)) :
    FComCoinFlipAdversary m C where
  commit := PMF.uniformOfFintype ((j : C) → Bool)
  decideOpen _ _ := PMF.pure (fun _ => true)

private def fComReveals {m : ℕ} {C : Finset (Fin m)} (bC : (j : C) → Bool)
    (bH : {i : Fin m // i ∉ C} → Bool) (openOk : (j : C) → Bool) : Fin m → Option Bool :=
  fun i => if hi : i ∈ C then (if openOk ⟨i, hi⟩ then some (bC ⟨i, hi⟩) else none)
    else some (bH ⟨i, hi⟩)

private theorem fComCoinFlipDecision_blame_mem {m : ℕ} {C : Finset (Fin m)} (bC : (j : C) → Bool)
    (bH : {i : Fin m // i ∉ C} → Bool) (openOk : (j : C) → Bool) {cheater : Fin m}
    (h : (fComCoinFlipDecision (fComReveals bC bH openOk)).2 = some cheater) : cheater ∈ C := by
  unfold fComCoinFlipDecision at h
  by_cases hall : ∀ i : Fin m, (fComReveals bC bH openOk i).isSome
  · simp [dite_eq_left hall] at h
  · rw [dite_eq_right hall] at h
    dsimp only at h
    by_cases hbad : (Finset.univ.filter fun i => (fComReveals bC bH openOk i).isNone).Nonempty
    · rw [dite_eq_left hbad] at h
      have hmem := Finset.min'_mem _ hbad
      rw [Option.some.inj h, Finset.mem_filter] at hmem
      by_contra hnot
      simp [fComReveals, hnot] at hmem
    · rw [dite_eq_right hbad] at h
      cases h

/-- **Original `F_Com`-hybrid `m`-party commit-and-reveal coin-flipping protocol** packaged as a
`TranscriptRealModel`: all `m` parties commit uniform bits into `F_Com`, honest parties open
faithfully, the rushing corrupt coalition chooses which corrupt commitments open validly, and all
parties compute their output via `fComCoinFlipDecision reveals` while emitting the public broadcast
reveal vector `reveals : Fin m → Option Bool`. -/
@[expose] noncomputable def fComCoinFlipTranscriptModel (m : ℕ) :
    TranscriptRealModel.{0} (Fin m) (fun _ => Unit) (fun _ => Bool) where
  Transcript := Fin m → Option Bool
  aborted reveals := decide (∃ i : Fin m, reveals i = none)
  Adv C := FComCoinFlipAdversary m C
  baseline C := FComCoinFlipAdversary.honest m C
  AdvOut _ := PUnit
  exec {C} A _ :=
    A.commit.bind fun bC =>
      (PMF.uniformOfFintype ({i : Fin m // i ∉ C} → Bool)).bind fun bH =>
        (A.decideOpen bC bH).map fun openOk =>
          let reveals : Fin m → Option Bool := fun i =>
            if hi : i ∈ C then (if openOk ⟨i, hi⟩ then some (bC ⟨i, hi⟩) else none)
            else some (bH ⟨i, hi⟩)
          let dec := fComCoinFlipDecision reveals
          (⟨fun _ _ => dec.1, ()⟩, reveals)
  aborted_iff_honest := by
    intro C A _ o tr ho
    supp_cases ho with ⟨bC, -, bH, openOk, -, rfl, rfl⟩
    change (decide (∃ i, fComReveals bC bH openOk i = none) = false → _) ∧
      (decide (∃ i, fComReveals bC bH openOk i = none) = true → _)
    constructor
    · intro hfalse _ _
      have hall : ∀ j : Fin m, (fComReveals bC bH openOk j).isSome := fun j => by
        cases h : fComReveals bC bH openOk j with
        | some _ => rfl
        | none =>
          have htrue : decide (∃ k : Fin m, fComReveals bC bH openOk k = none) = true :=
            decide_eq_true ⟨j, h⟩
          simp [htrue] at hfalse
      dsimp only [fComReveals] at hall
      simp only [fComCoinFlipDecision, dite_eq_left hall]; rfl
    · intro htrue _ _
      obtain ⟨j, hj⟩ := of_decide_eq_true htrue
      have hnotAll : ¬ ∀ k : Fin m, (fComReveals bC bH openOk k).isSome := fun hall => by
        simpa [hj] using hall j
      dsimp only [fComReveals] at hnotAll
      simp only [fComCoinFlipDecision, dite_eq_right hnotAll]
      split_ifs <;> rfl

/-- Purely public blame-audit layer for `fComCoinFlipTranscriptModel m`: inspects *only* the public
reveal transcript `reveals : Fin m → Option Bool` via `(fComCoinFlipDecision reveals).2` (zero
coalition and zero adversary arguments). -/
@[expose] noncomputable def fComPublicBlameLayer (m : ℕ) :
    PublicBlameAuditLayer (fComCoinFlipTranscriptModel m) where
  audit reveals := PMF.pure (fComCoinFlipDecision reveals).2

/-- Exact `0`-error soundness of `fComPublicBlameLayer m` for every corruption threshold `k : ℕ`
(including `C = ∅`, where honest parties never abort). -/
theorem fComPublicBlameLayer_sound (m k : ℕ) : (fComPublicBlameLayer m).Sound k 0 := by
  intro C _ A t
  have hz : (((fComCoinFlipTranscriptModel m).exec A t).bind fun ⟨_, tr⟩ =>
      if (fComCoinFlipTranscriptModel m).aborted tr then
        ((fComPublicBlameLayer m).audit tr).map fun b => (true, b)
      else PMF.pure (false, none)).toOuterMeasure
        {p | p.1 = true ∧ ¬ ∃ c ∈ C, p.2 = some c} = 0 := by
    refine PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun p hp hbad => ?_
    supp_cases hp [fComCoinFlipTranscriptModel] with ⟨⟨o, tr⟩, htr, hp⟩
    rcases htr with ⟨bC, -, bH, openOk, -, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    by_cases hab : (fComCoinFlipTranscriptModel m).aborted (fComReveals bC bH openOk) = true
    · change p ∈ (if (fComCoinFlipTranscriptModel m).aborted (fComReveals bC bH openOk) then
        ((fComPublicBlameLayer m).audit (fComReveals bC bH openOk)).map fun b => (true, b)
        else PMF.pure (false, none)).support at hp
      simp only [hab, ↓reduceIte, fComPublicBlameLayer, PMF.pure_map,
        PMF.mem_support_pure_iff] at hp
      subst hp
      obtain ⟨j, hj⟩ := of_decide_eq_true hab
      have hnotAll : ¬ ∀ r : Fin m, (fComReveals bC bH openOk r).isSome := fun hall => by
        simpa [hj] using hall j
      have hbadSet : (Finset.univ.filter fun r : Fin m =>
          (fComReveals bC bH openOk r).isNone).Nonempty :=
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj]⟩⟩
      have hbl : (fComCoinFlipDecision (fComReveals bC bH openOk)).2 =
          some ((Finset.univ.filter fun r : Fin m =>
            (fComReveals bC bH openOk r).isNone).min' hbadSet) := by
        rw [fComCoinFlipDecision, dite_eq_right hnotAll]; dsimp only; rw [dite_eq_left hbadSet]
      exact hbad.2 ⟨_, fComCoinFlipDecision_blame_mem bC bH openOk hbl, hbl⟩
    · change p ∈ (if (fComCoinFlipTranscriptModel m).aborted (fComReveals bC bH openOk) then
        ((fComPublicBlameLayer m).audit (fComReveals bC bH openOk)).map fun b => (true, b)
        else PMF.pure (false, none)).support at hp
      simp only [hab, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff] at hp
      subst hp
      exact Bool.false_ne_true hbad.1
  change ((((fComCoinFlipTranscriptModel m).exec A t).bind _).toOuterMeasure _).toReal ≤ 0
  rw [hz, ENNReal.toReal_zero]

/-- **Honest completeness (`Pr = 1`)** of the `F_Com`-hybrid coin-flipping protocol: when all
parties open faithfully, every honest party receives a bit and `blame = none` with probability `1`.
-/
theorem fComCoinFlip_honest_complete_prob (m : ℕ) (C : Finset (Fin m)) :
    Pr[(fComPublicBlameLayer m).upgrade.exec (FComCoinFlipAdversary.honest m C) (fun _ => ()),
        {o | o.Delivered}] = 1 := by
  let μ : PMF (DetectableOutcome (Fin m) (fun _ => Bool) C
      (PUnit × Option (Fin m → Option Bool))) :=
    (fComPublicBlameLayer m).upgrade.exec (FComCoinFlipAdversary.honest m C) (fun _ => ())
  have hall : ∀ o ∈ μ.support, o.Delivered := by
    intro o ho
    supp_cases ho [μ, PublicBlameAuditLayer.upgrade, fComCoinFlipTranscriptModel,
      FComCoinFlipAdversary.honest] with ⟨⟨o0, tr⟩, htr, ho⟩
    rcases htr with ⟨bC, bH, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    rcases ho with ⟨hab, _⟩ | ⟨_, rfl⟩
    · obtain ⟨i, hi⟩ := of_decide_eq_true hab
      by_cases hmem : i ∈ C <;> simp [hmem] at hi
    · have hsome : ∀ i : Fin m,
          (if hi : i ∈ C then some (bC ⟨i, hi⟩) else some (bH ⟨i, hi⟩)).isSome := fun i => by
        by_cases hi : i ∈ C <;> simp [hi]
      simp only [fComCoinFlipDecision, dite_eq_left hsome, DetectableOutcome.Delivered,
        ExecutionOutcome.Delivered]
      exact ⟨fun _ _ => rfl, trivial⟩
  have hto : μ.toOuterMeasure {o | o.Delivered} = 1 := by
    rw [PMF.toOuterMeasure_apply]
    have hcongr : (∑' o, {o | o.Delivered}.indicator μ o) = ∑' o, μ o := tsum_congr fun o => by
      by_cases hm : μ o = 0
      · by_cases hmem : o.Delivered <;> simp [Set.indicator, hmem, hm]
      · exact Set.indicator_of_mem (hall o ((PMF.mem_support_iff μ o).mpr hm)) _
    rw [hcongr, μ.tsum_coe]
  exact (congrArg ENNReal.toReal hto).trans ENNReal.toReal_one

/-- **Deterministic zero false accusation (`Pr = 0`)** of `(fComPublicBlameLayer m).upgrade`:
for every coalition `C` and every rushing adversary `A`, no honest party is ever falsely accused. -/
theorem fComCoinFlip_noFalseAccusation_prob (m : ℕ) (C : Finset (Fin m))
    (A : FComCoinFlipAdversary m C) :
    Pr[(fComPublicBlameLayer m).upgrade.exec A (fun _ => ()),
      {o | ¬ o.NoFalseAccusation}] = 0 := by
  have hz : ((fComPublicBlameLayer m).upgrade.exec A (fun _ => ())).toOuterMeasure
      {o | ¬ o.NoFalseAccusation} = 0 := by
    refine PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun o ho hbad => hbad ?_
    supp_cases ho [PublicBlameAuditLayer.upgrade, fComCoinFlipTranscriptModel] with
      ⟨⟨o0, tr⟩, htr, ho⟩
    rcases htr with ⟨bC, -, bH, openOk, -, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    rcases ho with ⟨_, a, ha, rfl⟩ | ⟨_, rfl⟩
    · simp only [fComPublicBlameLayer, PMF.mem_support_pure_iff] at ha
      subst ha
      exact fun _ hc => fComCoinFlipDecision_blame_mem bC bH openOk hc
    · intro _ hc; cases hc
  exact (congrArg ENNReal.toReal hz).trans ENNReal.toReal_zero

private def combineBits {m : ℕ} {C : Finset (Fin m)} (bC : (j : C) → Bool)
    (bH : {i : Fin m // i ∉ C} → Bool) : Fin m → Bool :=
  fun i => if hi : i ∈ C then bC ⟨i, hi⟩ else bH ⟨i, hi⟩

private theorem sum_zmod2_split {m : ℕ} {C : Finset (Fin m)} (i₀ : {i : Fin m // i ∉ C})
    (bC : (j : C) → Bool) (bH : {i : Fin m // i ∉ C} → Bool) :
    (∑ i : Fin m, if combineBits bC bH i then (1 : ZMod 2) else 0) =
      (∑ j : C, if bC j then (1 : ZMod 2) else 0) +
        (∑ j : {i : Fin m // i ∉ C ∧ i ≠ i₀.val},
          if bH ⟨j.val, j.property.1⟩ then (1 : ZMod 2) else 0) +
        (if bH i₀ then (1 : ZMod 2) else 0) := by
  let f : Fin m → ZMod 2 := fun i => if combineBits bC bH i then 1 else 0
  have h1 : (∑ i : Fin m, f i) =
      (∑ i ∈ C, f i) + (∑ i ∈ Finset.univ.filter (fun i => i ∉ C), f i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ C) f]
    congr 1; exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl
  have hC : (∑ i ∈ C, f i) = ∑ j : C, if bC j then 1 else 0 := by
    rw [← Finset.sum_coe_sort C f]
    exact Finset.sum_congr rfl fun j _ => by simp [f, combineBits, j.property]
  have hmem₀ : i₀.val ∈ Finset.univ.filter (fun i : Fin m => i ∉ C) := by simp [i₀.property]
  have hH : (∑ i ∈ Finset.univ.filter (fun i => i ∉ C), f i) =
      (∑ j : {i : Fin m // i ∉ C ∧ i ≠ i₀.val},
        if bH ⟨j.val, j.property.1⟩ then 1 else 0) + (if bH i₀ then 1 else 0) := by
    rw [← Finset.add_sum_erase _ f hmem₀, add_comm]
    congr 1
    · have herase : (Finset.univ.filter fun i : Fin m => i ∉ C).erase i₀.val =
          Finset.univ.filter fun i : Fin m => i ∉ C ∧ i ≠ i₀.val := by ext x; simp [and_comm]
      rw [herase, ← Finset.sum_coe_sort (Finset.univ.filter fun i : Fin m => i ∉ C ∧ i ≠ i₀.val) f]
      refine Finset.sum_equiv (Equiv.subtypeEquivRight fun x => by simp)
        (fun _ => by simp) (fun j _ => ?_)
      simp [f, combineBits, (Finset.mem_filter.mp j.property).2.1]
    · simp [f, combineBits, i₀.property]
  rw [h1, hC, hH, add_assoc]

private def programHonestBits {m : ℕ} {C : Finset (Fin m)} (i₀ : {i : Fin m // i ∉ C})
    (bC : (j : C) → Bool) (p : ({i : Fin m // i ∉ C ∧ i ≠ i₀.val} → Bool) × Bool) :
    {i : Fin m // i ∉ C} → Bool := fun ⟨i, hi⟩ =>
  if h : i = i₀.val then
    decide (((if p.2 then (1 : ZMod 2) else 0) - (∑ j : C, if bC j then (1 : ZMod 2) else 0) -
      ∑ j : {k : Fin m // k ∉ C ∧ k ≠ i₀.val}, if p.1 j then (1 : ZMod 2) else 0) = 1)
  else p.1 ⟨i, hi, h⟩

private theorem programHonestBits_left_inv {m : ℕ} {C : Finset (Fin m)}
    (i₀ : {i : Fin m // i ∉ C}) (bC : (j : C) → Bool)
    (p : ({i : Fin m // i ∉ C ∧ i ≠ i₀.val} → Bool) × Bool) :
    (fun j => programHonestBits i₀ bC p ⟨j.val, j.property.1⟩,
      xorBits (combineBits bC (programHonestBits i₀ bC p))) = p := by
  rcases p with ⟨bRest, y⟩
  apply Prod.ext
  · funext ⟨i, hi, hne⟩; simp [programHonestBits, hne]
  · unfold xorBits
    rw [sum_zmod2_split i₀ bC]
    have hrest : (∑ j : {i : Fin m // i ∉ C ∧ i ≠ i₀.val},
        if programHonestBits i₀ bC (bRest, y) ⟨j.val, j.property.1⟩ then (1 : ZMod 2) else 0) =
        ∑ j : {i : Fin m // i ∉ C ∧ i ≠ i₀.val}, if bRest j then 1 else 0 :=
      Finset.sum_congr rfl fun j _ => by simp [programHonestBits, j.property.2]
    rw [hrest, programHonestBits, dite_eq_left rfl, zmod2_ite_decide]
    have hsub : (∑ j : C, if bC j then (1 : ZMod 2) else 0) +
        (∑ j : {i : Fin m // i ∉ C ∧ i ≠ i₀.val}, if bRest j then (1 : ZMod 2) else 0) +
        ((if y then (1 : ZMod 2) else 0) - (∑ j : C, if bC j then (1 : ZMod 2) else 0) -
          ∑ j : {k : Fin m // k ∉ C ∧ k ≠ i₀.val}, if bRest j then (1 : ZMod 2) else 0) =
        if y then 1 else 0 := by ring
    dsimp only
    rw [hsub]; cases y <;> decide

private theorem programHonestBits_right_inv {m : ℕ} {C : Finset (Fin m)}
    (i₀ : {i : Fin m // i ∉ C}) (bC : (j : C) → Bool) (bH : {i : Fin m // i ∉ C} → Bool) :
    programHonestBits i₀ bC (fun j => bH ⟨j.val, j.property.1⟩, xorBits (combineBits bC bH)) =
      bH := by
  funext ⟨i, hi⟩
  by_cases h : i = i₀.val
  · subst h
    have hEq : (⟨i₀.val, hi⟩ : {j : Fin m // j ∉ C}) = i₀ := Subtype.ext rfl
    rw [programHonestBits, dite_eq_left rfl, xorBits, sum_zmod2_split i₀ bC bH, zmod2_ite_decide,
      hEq]
    have hsub : ((∑ j : C, if bC j then (1 : ZMod 2) else 0) +
        (∑ j : {k : Fin m // k ∉ C ∧ k ≠ i₀.val},
          if bH ⟨j.val, j.property.1⟩ then (1 : ZMod 2) else 0) +
        (if bH i₀ then (1 : ZMod 2) else 0)) -
        (∑ j : C, if bC j then (1 : ZMod 2) else 0) -
        (∑ j : {k : Fin m // k ∉ C ∧ k ≠ i₀.val},
          if bH ⟨j.val, j.property.1⟩ then (1 : ZMod 2) else 0) =
        if bH i₀ then 1 else 0 := by ring
    rw [hsub]; cases bH i₀ <;> decide
  · simp [programHonestBits, h]

private def programHonestBitsEquiv {m : ℕ} {C : Finset (Fin m)} (i₀ : {i : Fin m // i ∉ C})
    (bC : (j : C) → Bool) :
    (({i : Fin m // i ∉ C ∧ i ≠ i₀.val} → Bool) × Bool) ≃ ({i : Fin m // i ∉ C} → Bool) where
  toFun := programHonestBits i₀ bC
  invFun bH := (fun j => bH ⟨j.val, j.property.1⟩, xorBits (combineBits bC bH))
  left_inv := programHonestBits_left_inv i₀ bC
  right_inv := programHonestBits_right_inv i₀ bC

private theorem fComCoinFlipDecision_fst_program {m : ℕ} {C : Finset (Fin m)}
    (i₀ : {i : Fin m // i ∉ C}) (bC : (j : C) → Bool)
    (bRest : {i : Fin m // i ∉ C ∧ i ≠ i₀.val} → Bool) (y : Bool) (openOk : (j : C) → Bool) :
    let bH := programHonestBitsEquiv i₀ bC (bRest, y)
    let reveals := fComReveals bC bH openOk
    (fComCoinFlipDecision reveals).1 =
      if ∀ i : Fin m, (reveals i).isSome then some y else none := by
  intro bH reveals
  by_cases hall : ∀ i : Fin m, (reveals i).isSome
  · have hbits : (fun i => (reveals i).get (hall i)) = combineBits bC bH := funext fun i => by
      by_cases hi : i ∈ C
      · have hok : openOk ⟨i, hi⟩ = true := by
          have hs := hall i
          by_cases h1 : openOk ⟨i, hi⟩ = true <;> simp_all [reveals, fComReveals]
        simp [reveals, fComReveals, combineBits, hi, hok]
      · simp [reveals, fComReveals, combineBits, hi]
    have hxor : xorBits (fun i => (reveals i).get (hall i)) = y := by
      rw [hbits]
      exact congrArg Prod.snd ((programHonestBitsEquiv i₀ bC).left_inv (bRest, y))
    simp only [fComCoinFlipDecision, dite_eq_left hall, ite_eq_left hall]
    exact congrArg some hxor
  · simp only [fComCoinFlipDecision, dite_eq_right hall, ite_eq_right hall]
    split_ifs <;> rfl

/-- **Exact dishonest-majority `UnanimousAbort (m - 1) 0` for the `F_Com`-hybrid coin flip**:
proved directly via honest-bit programming (`programHonestBitsEquiv`), serving as the base
unanimous-abort layer for `fComCoinFlip_identifiableAbort`. -/
theorem fComCoinFlip_unanimousAbort (m : ℕ) [NeZero m] :
    UnanimousAbort (m - 1) 0 (fComCoinFlipTranscriptModel m).toPublicRealModel
      (coinFlipFunctionality m) := by
  intro C hC A
  change FComCoinFlipAdversary m C at A
  have hlt : C.card < (Finset.univ : Finset (Fin m)).card := by
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    simpa using Nat.lt_of_le_of_lt hC (Nat.sub_lt hm Nat.one_pos)
  obtain ⟨i₀val, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let i₀ : {i : Fin m // i ∉ C} := ⟨i₀val, hi₀⟩
  let S : UnanimousAbortSimulator (Fin m) (fun _ => Unit) (fun _ => Bool) C
      (PUnit × Option (Fin m → Option Bool)) :=
    { State := ((j : C) → Bool) × ({i : Fin m // i ∉ C ∧ i ≠ i₀.val} → Bool)
      chooseInput := fun _ =>
        A.commit.bind fun bC =>
          (PMF.uniformOfFintype ({i : Fin m // i ∉ C ∧ i ≠ i₀.val} → Bool)).map fun bRest =>
            (fun _ => some (), (bC, bRest))
      decideUnanimous := fun ⟨bC, bRest⟩ yC =>
        if hCne : C.Nonempty then
          let y := yC ⟨C.min' hCne, C.min'_mem hCne⟩
          let bH := programHonestBitsEquiv i₀ bC (bRest, y)
          (A.decideOpen bC bH).map fun openOk =>
            let reveals := fComReveals bC bH openOk
            (decide (∀ i : Fin m, (reveals i).isSome), ((), some reveals))
        else PMF.pure (true, ((), none)) }
  refine ⟨S, fun _ => ?_⟩
  have heq : (fComCoinFlipTranscriptModel m).toPublicRealModel.exec A (fun _ => ()) =
      idealUnanimousAbort (coinFlipFunctionality m) C S (fun _ => ()) := by
    simp only [TranscriptRealModel.toPublicRealModel, fComCoinFlipTranscriptModel,
      idealUnanimousAbort, coinFlipFunctionality, S, pmf_norm]
    peel_binds bC
    relabel_uniform ← (programHonestBitsEquiv i₀ bC) with p
    rcases p with ⟨bRest, y⟩
    by_cases hCne : C.Nonempty
    · simp only [hCne, ↓reduceDIte, ↓reduceIte, pmf_norm]
      refine congrArg (PMF.map · _) (funext fun openOk => ?_)
      have hfst := fComCoinFlipDecision_fst_program i₀ bC bRest y openOk
      dsimp only at hfst
      unfold fComReveals at hfst
      by_cases hall : ∀ i : Fin m,
          (fComReveals bC (programHonestBitsEquiv i₀ bC (bRest, y)) openOk i).isSome
      · unfold fComReveals at hall
        simp [hfst, hall, fComReveals]; rfl
      · unfold fComReveals at hall
        simp [hfst, hall, fComReveals]; rfl
    · simp only [hCne, ↓reduceDIte, ↓reduceIte, pmf_norm]
      refine (congrArg (PMF.map · _) (funext fun openOk => ?_)).trans (PMF.map_const _ _)
      have hsome : ∀ i : Fin m,
          (fComReveals bC (programHonestBitsEquiv i₀ bC (bRest, y)) openOk i).isSome := fun i => by
        have hnot : i ∉ C := fun hi => hCne ⟨i, hi⟩
        simp [fComReveals, hnot]
      have hfst := fComCoinFlipDecision_fst_program i₀ bC bRest y openOk
      dsimp only at hfst
      unfold fComReveals at hfst hsome
      simp [hfst, hsome]
  rw [heq]
  exact CloseTo.refl _

/-- **Dishonest-majority `F_Com`-hybrid identifiable-abort coin flipping**: unlike non-aborting
plain point-to-point protocols subject to Cleve's barrier, the two-phase `F_Com`-hybrid
commit-and-reveal protocol `(fComPublicBlameLayer m).upgrade` (with purely public blame
`fComCoinFlipDecision`, original to this library) achieves exact (`0`-error) dishonest-majority
`IdentifiableAbort (m - 1) 0` for every `m ≥ 1` via
`PublicBlameAuditLayer.upgrade_identifiableAbort`. -/
theorem fComCoinFlip_identifiableAbort (m : ℕ) [NeZero m] :
    IdentifiableAbort (m - 1) 0 (fComPublicBlameLayer m).upgrade (coinFlipFunctionality m) := by
  simpa only [add_zero] using
    (fComPublicBlameLayer m).upgrade_identifiableAbort
      (fComCoinFlip_unanimousAbort m) (fComPublicBlameLayer_sound m (m - 1))

end Cslib.Crypto.Protocols.MPC.FairnessAndAbort
