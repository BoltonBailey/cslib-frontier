/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.CleveComputational.Concrete
import CslibFrontier.Crypto.Protocols.MPC.CleveLowerBound.Concrete
import CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.CleveBridge
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Checked examples for `CleveLowerBound`

Concrete non-vacuity, regime, tightness, and boundary witnesses for abstract `TwoPartyCoinFlip`
backup tables and the causal `PrefixBackup` bridge for `MPC.Protocol 2 noOracleSpec`:

* A 2-message sequential XOR coin flip sending both sampled bits in the clear (`honestProb = 1 / 2`,
  `disagreeProb = 0`, explicit bias `1 / 4` against the non-trivial lower bound `1 / 10 ∈ (0, 1)`).
* An unbalanced 2-message AND coin flip (`honestProb = 1 / 4`, `disagreeProb = 0`, lower bound
  `1 / 20`, actual bias `1 / 4`).
* A noisy 2-message approximate-agreement XOR protocol (`honestProb = 1 / 2`,
  `disagreeProb = 1 / 4`, `ε = 1 / 4`-consistent, half-bias lower bound `1 / 20 ∈ (0, 1)` vs.
  explicit bias `1 / 8`).
* A tight `0`-message approximate-agreement witness (`honestProb = 3 / 4 = 1 - disagreeProb`,
  `disagreeProb = 1 / 4`, achieving exact equality in `cleve_zero_round_bound` and
  `cleve_exists_half_biasing_abort`).
* Independent fair coins at `r = 0` (`honestProb = 1 / 2`, `disagreeProb = 1 / 2`) achieving zero
  bias against every strategy, witnessing sharpness of `δ < 1 / 2` / `δ < p < 1 - δ`.
* Constant-output protocols (`p = 0` and `p = 1`) showing the `δ < p` and `p < 1 - δ` hypotheses
  of `not_exists_perfectly_fair_twoParty_coinFlip` are essential, plus the `r = 0` boundary.
* The 2-message sequential XOR example realized both directly via `TwoPartyCoinFlip.ofProbComp`
  (checking `honestProb_ofProbComp`, `disagreeProb_ofProbComp`, and `abortProb_ofProbComp` on
  `List Bool` coins) and as a parameterized `MPC.Protocol 2 noOracleSpec` with `PrefixBackup`
  over both `Bool` and infinite-type `List Bool` coins (asserting `agree = 1` without
  `[Finite (Coins i)]`).
* A self-message schedule boundary showing `hneq` is needed to rule out sender fallback changes
  under `PrefixBackup.step_const_of_ne_receiver`.
* Multiparty fail-stop witnesses for `CleveMultiparty`: a 4-party (`n = 2t`, `t = 2`) XOR protocol
  with internal and cross-coalition rounds exercising `mpc_cleve_two_t_bias`, `protocolOutFailStop`,
  `protocolOutQuit_length`, `stepsLocalDefaultOut`, and `mpc_cleve_partition_bias` (exact bias
  `1 / 4` vs. lower bound `1 / 18 ∈ (0, 1)`), plus a 3-party (`m = 3`, `⌈m / 2⌉ = 2`) witness
  exercising `mpc_cleve_half_corrupt_bias` (lower bound `1 / 14 ∈ (0, 1)`).
-/

namespace CslibFrontierTests.Crypto.MPCCleveLowerBound

open Cslib Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.CleveLowerBound
open Cslib.Probability.PMF

private noncomputable def seqXorCoinFlip : TwoPartyCoinFlip 2 where
  Coins₀ := Bool
  Coins₁ := Bool
  coins₀ := uniformOfFintype Bool
  coins₁ := uniformOfFintype Bool
  sender := ![0, 1]
  out₀ := ![fun (c₀, _) => c₀, fun (c₀, _) => c₀, fun (c₀, c₁) => c₀ ^^ c₁]
  out₁ := ![fun (_, c₁) => c₁, fun (c₀, c₁) => c₀ ^^ c₁, fun (c₀, c₁) => c₀ ^^ c₁]
  out₀_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₀_step_const t hs c := by
    fin_cases t
    · rfl
    · simp at hs
  out₁_step_const t hs c := by
    fin_cases t
    · simp at hs
    · rfl

private theorem sum_const_mass {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (ν : PMF β) (m : ℝ) (hm : ∀ a b, (μ a * ν b).toReal = m)
    (f : α × β → ℝ) :
    ∑ c : α × β, (μ c.1 * ν c.2).toReal * f c = m * ∑ a : α, ∑ b : β, f (a, b) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [hm a b]

private theorem uniform_bool_prod_toReal (a b : Bool) :
    (uniformOfFintype Bool a * uniformOfFintype Bool b).toReal = 1 / 4 := by
  rw [ENNReal.toReal_mul]
  simp
  norm_num

/-- A 2-message sequential XOR exchange sending both sampled bits in the clear achieves
`honestProb = 1 / 2`, `disagreeProb = 0`, and explicit fail-stop bias `1 / 4` vs. the non-trivial
lower bound `1 / (4 * 2 + 2) = 1 / 10 ∈ (0, 1)`. -/
example :
    seqXorCoinFlip.honestProb = 1 / 2 ∧
      seqXorCoinFlip.disagreeProb = 0 ∧
      seqXorCoinFlip.honestBias (.condAbort 1 false) = 1 / 4 ∧
      (0 : ℝ) < 1 / (4 * 2 + 2) ∧
      (1 : ℝ) / (4 * 2 + 2) ≤ seqXorCoinFlip.honestBias (.condAbort 1 false) ∧
      seqXorCoinFlip.honestBias (.condAbort 1 false) < 1 := by
  have hprob : seqXorCoinFlip.honestProb = 1 / 2 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype Bool) (uniformOfFintype Bool) (1 / 4)
      uniform_bool_prod_toReal _).trans ?_
    simp only [seqXorCoinFlip, Fintype.sum_bool]
    norm_num
  have hdis : seqXorCoinFlip.disagreeProb = 0 :=
    seqXorCoinFlip.disagreeProb_eq_zero_of_agreement fun _ _ _ _ => rfl
  have habort : seqXorCoinFlip.abortProb (.condAbort 1 false) = 3 / 4 := by
    rw [TwoPartyCoinFlip.abortProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype Bool) (uniformOfFintype Bool) (1 / 4)
      uniform_bool_prod_toReal _).trans ?_
    simp only [seqXorCoinFlip, TwoPartyCoinFlip.abortOut, Fintype.sum_bool]
    norm_num
  have hbias : seqXorCoinFlip.honestBias (.condAbort 1 false) = 1 / 4 := by
    rw [TwoPartyCoinFlip.honestBias_eq, habort, hprob]
    norm_num
  refine ⟨hprob, hdis, hbias, by norm_num, ?_, ?_⟩
  · rw [hbias]
    norm_num
  · rw [hbias]
    norm_num

/-- Sharp Cleve fairness & GOD impossibility witness on `seqXorCoinFlip`: no non-aborting
`StatisticallyMaliciousSecure .fair 1 ε` or `.delivery 1 ε` protocol exists for `ε < 1 / 10`. -/
example (ε : NNReal) (hε : (ε : ℝ) < 1 / 10) :
    ¬ Cslib.Crypto.Protocols.MPC.Malicious.StatisticallyMaliciousSecure .fair 1 ε
        (Cslib.Crypto.Protocols.MPC.FairnessAndAbort.twoPartyFailStopRealModel seqXorCoinFlip)
        (Cslib.Crypto.Protocols.MPC.FairnessAndAbort.coinFlipFunctionality 2) ∧
      ¬ Cslib.Crypto.Protocols.MPC.Malicious.StatisticallyMaliciousSecure .delivery 1 ε
        (Cslib.Crypto.Protocols.MPC.FairnessAndAbort.twoPartyFailStopRealModel seqXorCoinFlip)
        (Cslib.Crypto.Protocols.MPC.FairnessAndAbort.coinFlipFunctionality 2) := by
  have hdis : seqXorCoinFlip.disagreeProb = 0 :=
    seqXorCoinFlip.disagreeProb_eq_zero_of_agreement fun _ _ _ _ => rfl
  have hlt : (ε : ℝ) < (1 / 2 - seqXorCoinFlip.disagreeProb) / (2 * 2 + 1 : ℝ) := by
    rw [hdis]; norm_num; exact hε
  exact ⟨Cslib.Crypto.Protocols.MPC.FairnessAndAbort.not_nonAbortingFair_twoPartyCoinFlip
      seqXorCoinFlip hlt,
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.not_god_twoPartyCoinFlip seqXorCoinFlip hlt⟩

private noncomputable def andCoinFlip : TwoPartyCoinFlip 2 where
  Coins₀ := Bool
  Coins₁ := Bool
  coins₀ := uniformOfFintype Bool
  coins₁ := uniformOfFintype Bool
  sender := ![0, 1]
  out₀ := ![fun _ => false, fun _ => false, fun (c₀, c₁) => c₀ && c₁]
  out₁ := ![fun (_, c₁) => c₁, fun (c₀, c₁) => c₀ && c₁, fun (c₀, c₁) => c₀ && c₁]
  out₀_zero_indep := ⟨fun _ => false, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₀_step_const t hs c := by
    fin_cases t
    · rfl
    · simp at hs
  out₁_step_const t hs c := by
    fin_cases t
    · simp at hs
    · rfl

/-- Unbalanced 2-message AND protocol (`honestProb = 1 / 4`): lower bound is `1 / 20 ∈ (0, 1)`
and initial abort by party `0` induces bias `1 / 4`. -/
example :
    andCoinFlip.honestProb = 1 / 4 ∧
      (1 - |2 * andCoinFlip.honestProb - 1|) / (4 * 2 + 2 : ℝ) = 1 / 20 ∧
      andCoinFlip.honestBias (.abortInitial 0) = 1 / 4 := by
  have hprob : andCoinFlip.honestProb = 1 / 4 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype Bool) (uniformOfFintype Bool) (1 / 4)
      uniform_bool_prod_toReal _).trans ?_
    simp only [andCoinFlip, Fintype.sum_bool]
    norm_num
  have habort : andCoinFlip.abortProb (.abortInitial 0) = 1 / 2 := by
    rw [TwoPartyCoinFlip.abortProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype Bool) (uniformOfFintype Bool) (1 / 4)
      uniform_bool_prod_toReal _).trans ?_
    simp only [andCoinFlip, TwoPartyCoinFlip.abortOut, Fintype.sum_bool]
    norm_num
  refine ⟨hprob, ?_, ?_⟩
  · rw [hprob]
    norm_num
  · rw [TwoPartyCoinFlip.honestBias_eq, habort, hprob]
    norm_num

private noncomputable def noisyXorCoinFlip : TwoPartyCoinFlip 2 where
  Coins₀ := Bool × Bool
  Coins₁ := Bool
  coins₀ := uniformOfFintype (Bool × Bool)
  coins₁ := uniformOfFintype Bool
  sender := ![0, 1]
  out₀ := ![fun ((c₀, _), _) => c₀, fun ((c₀, _), _) => c₀,
    fun ((c₀, e), c₁) => if e && c₀ then !(c₀ ^^ c₁) else c₀ ^^ c₁]
  out₁ := ![fun (_, c₁) => c₁, fun ((c₀, _), c₁) => c₀ ^^ c₁, fun ((c₀, _), c₁) => c₀ ^^ c₁]
  out₀_zero_indep := ⟨fun (c₀, _) => c₀, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₀_step_const t hs c := by
    fin_cases t
    · rfl
    · simp at hs
  out₁_step_const t hs c := by
    fin_cases t
    · simp at hs
    · rfl

private theorem uniform_pair_bool_toReal (a : Bool × Bool) (b : Bool) :
    (uniformOfFintype (Bool × Bool) a * uniformOfFintype Bool b).toReal = 1 / 8 := by
  rw [ENNReal.toReal_mul]
  simp
  norm_num

/-- Approximate-agreement 2-message noisy XOR witness: `honestProb = 1 / 2`,
`disagreeProb = 1 / 4` (so `1 / 4`-consistent with `Pr[out₀ = out₁] = 3 / 4`), Cleve half-bias
lower bound `(1 / 2 - 1 / 4) / (2 * 2 + 1) = 1 / 20 ∈ (0, 1)`, and explicit bias `1 / 8`. -/
example :
    noisyXorCoinFlip.honestProb = 1 / 2 ∧
      noisyXorCoinFlip.disagreeProb = 1 / 4 ∧
      (1 / 2 - noisyXorCoinFlip.disagreeProb) / (2 * 2 + 1 : ℝ) = 1 / 20 ∧
      |noisyXorCoinFlip.abortProb (.condAbort 1 false) - 1 / 2| = 1 / 8 := by
  have hprob : noisyXorCoinFlip.honestProb = 1 / 2 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype (Bool × Bool)) (uniformOfFintype Bool) (1 / 8)
      uniform_pair_bool_toReal _).trans ?_
    simp only [noisyXorCoinFlip, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  have hdis : noisyXorCoinFlip.disagreeProb = 1 / 4 := by
    rw [TwoPartyCoinFlip.disagreeProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype (Bool × Bool)) (uniformOfFintype Bool) (1 / 8)
      uniform_pair_bool_toReal _).trans ?_
    simp only [noisyXorCoinFlip, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  have habort : noisyXorCoinFlip.abortProb (.condAbort 1 false) = 5 / 8 := by
    rw [TwoPartyCoinFlip.abortProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype (Bool × Bool)) (uniformOfFintype Bool) (1 / 8)
      uniform_pair_bool_toReal _).trans ?_
    simp only [noisyXorCoinFlip, TwoPartyCoinFlip.abortOut, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  refine ⟨hprob, hdis, ?_, ?_⟩
  · rw [hdis]
    norm_num
  · rw [habort]
    norm_num

private noncomputable def tightZeroRoundFlip : TwoPartyCoinFlip 0 where
  Coins₀ := Bool × Bool
  Coins₁ := Unit
  coins₀ := uniformOfFintype (Bool × Bool)
  coins₁ := PMF.pure ()
  sender t := t.elim0
  out₀ _ := fun ((a, b), _) => a || b
  out₁ _ _ := true
  out₀_zero_indep := ⟨fun (a, b) => a || b, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨fun _ => true, fun _ _ => rfl⟩
  out₀_step_const t := t.elim0
  out₁_step_const t := t.elim0

/-- Tightness witness at `r = 0` with approximate agreement (`disagreeProb = 1 / 4`):
`honestProb = 3 / 4 = 1 - disagreeProb` achieves exact equality in `cleve_zero_round_bound`, and
`.abortInitial 1` achieves exact equality `(1 / 2 - 1 / 4) / (2 * 0 + 1) = 1 / 4` in
`cleve_exists_half_biasing_abort`. -/
example :
    tightZeroRoundFlip.honestProb = 3 / 4 ∧
      tightZeroRoundFlip.disagreeProb = 1 / 4 ∧
      tightZeroRoundFlip.honestProb = 1 - tightZeroRoundFlip.disagreeProb ∧
      (1 / 2 - tightZeroRoundFlip.disagreeProb) / (2 * 0 + 1 : ℝ) =
        |tightZeroRoundFlip.abortProb (.abortInitial 1) - 1 / 2| := by
  have hmass (a : Bool × Bool) (b : Unit) :
      (uniformOfFintype (Bool × Bool) a * PMF.pure () b).toReal = 1 / 4 := by
    rw [ENNReal.toReal_mul]
    simp
  have hprob : tightZeroRoundFlip.honestProb = 3 / 4 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype (Bool × Bool)) (PMF.pure ()) (1 / 4)
      hmass _).trans ?_
    simp only [tightZeroRoundFlip, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
    norm_num
  have hdis : tightZeroRoundFlip.disagreeProb = 1 / 4 := by
    rw [TwoPartyCoinFlip.disagreeProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype (Bool × Bool)) (PMF.pure ()) (1 / 4)
      hmass _).trans ?_
    simp only [tightZeroRoundFlip, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
    norm_num
  have habort : tightZeroRoundFlip.abortProb (.abortInitial 1) = 3 / 4 := by
    rw [TwoPartyCoinFlip.abortProb_eq]
    rw [TwoPartyCoinFlip.honestProb_eq] at hprob
    exact hprob
  refine ⟨hprob, hdis, by linarith, ?_⟩
  rw [hdis, habort]
  norm_num

private noncomputable def indepFairCoinFlip (r : ℕ) : TwoPartyCoinFlip r where
  Coins₀ := Bool
  Coins₁ := Bool
  coins₀ := uniformOfFintype Bool
  coins₁ := uniformOfFintype Bool
  sender _ := 0
  out₀ _ c := c.1
  out₁ _ c := c.2
  out₀_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₀_step_const _ _ _ := rfl
  out₁_step_const _ _ _ := rfl

/-- Sharpness boundary at `disagreeProb = 1 / 2` (`ε = 0`): independent fair coins achieve
`honestProb = 1 / 2`, `disagreeProb = 1 / 2`, and zero bias (both relative to `honestProb` and
relative to `1 / 2`) against every fail-stop strategy, showing `δ < 1 / 2` / `δ < p < 1 - δ`
cannot be weakened to `≤`. -/
example (r : ℕ) :
    (indepFairCoinFlip r).honestProb = 1 / 2 ∧
      (indepFairCoinFlip r).disagreeProb = 1 / 2 ∧
      ∀ strat : AbortStrategy r,
        (indepFairCoinFlip r).honestBias strat = 0 ∧
          |(indepFairCoinFlip r).abortProb strat - 1 / 2| = 0 := by
  have hprob : (indepFairCoinFlip r).honestProb = 1 / 2 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype Bool) (uniformOfFintype Bool) (1 / 4)
      uniform_bool_prod_toReal _).trans ?_
    simp only [indepFairCoinFlip, Fintype.sum_bool]
    norm_num
  have hprob₁ :
      ∑ c : Bool × Bool,
        (uniformOfFintype Bool c.1 * uniformOfFintype Bool c.2).toReal *
          (if c.2 then 1 else 0) = 1 / 2 := by
    refine (sum_const_mass (uniformOfFintype Bool) (uniformOfFintype Bool) (1 / 4)
      uniform_bool_prod_toReal _).trans ?_
    simp only [Fintype.sum_bool]
    norm_num
  have hdis : (indepFairCoinFlip r).disagreeProb = 1 / 2 := by
    rw [TwoPartyCoinFlip.disagreeProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype Bool) (uniformOfFintype Bool) (1 / 4)
      uniform_bool_prod_toReal _).trans ?_
    simp only [indepFairCoinFlip, Fintype.sum_bool]
    norm_num
  have habort (strat : AbortStrategy r) : (indepFairCoinFlip r).abortProb strat = 1 / 2 := by
    rw [TwoPartyCoinFlip.abortProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    cases strat with
    | abortInitial corrupt =>
      fin_cases corrupt
      · exact hprob₁
      · rw [TwoPartyCoinFlip.honestProb_eq] at hprob
        simp_rw [TwoPartyCoinFlip.jointCoins_apply] at hprob
        exact hprob
    | condAbort t trigger =>
      refine (Finset.sum_congr rfl fun c _ => ?_).trans hprob₁
      dsimp only [TwoPartyCoinFlip.abortOut, indepFairCoinFlip]
      simp only [↓reduceIte, ite_self]
      rfl
  refine ⟨hprob, hdis, fun strat => ?_⟩
  rw [TwoPartyCoinFlip.honestBias_eq, habort strat, hprob]
  norm_num

private noncomputable def constCoinFlip (r : ℕ) (b : Bool) : TwoPartyCoinFlip r where
  Coins₀ := Unit
  Coins₁ := Unit
  coins₀ := PMF.pure ()
  coins₁ := PMF.pure ()
  sender _ := 0
  out₀ _ _ := b
  out₁ _ _ := b
  out₀_zero_indep := ⟨fun _ => b, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨fun _ => b, fun _ _ => rfl⟩
  out₀_step_const _ _ _ := rfl
  out₁_step_const _ _ _ := rfl

private theorem constCoinFlip_abortOut (r : ℕ) (b : Bool) (strat : AbortStrategy r)
    (c : Unit × Unit) :
    (constCoinFlip r b).abortOut strat c = b := by
  cases strat with
  | abortInitial corrupt =>
    fin_cases corrupt <;> rfl
  | condAbort t trigger =>
    dsimp only [TwoPartyCoinFlip.abortOut, constCoinFlip]
    split_ifs <;> rfl

/-- Boundary witnesses for `not_exists_perfectly_fair_twoParty_coinFlip`: at `p = 0` and `p = 1`,
constant-output protocols achieve zero bias against every fail-stop strategy (including `r = 0`).
-/
example (r : ℕ) :
    ((constCoinFlip r false).honestProb = 0 ∧
      ∀ strat, (constCoinFlip r false).honestBias strat = 0) ∧
    ((constCoinFlip r true).honestProb = 1 ∧
      ∀ strat, (constCoinFlip r true).honestBias strat = 0) := by
  have hzero (b : Bool) (strat : AbortStrategy r) :
      (constCoinFlip r b).honestBias strat = 0 := by
    rw [TwoPartyCoinFlip.honestBias_eq, TwoPartyCoinFlip.abortProb_eq,
      TwoPartyCoinFlip.honestProb_eq]
    have hsum : ∑ c, ((constCoinFlip r b).jointCoins c).toReal *
          (if (constCoinFlip r b).abortOut strat c then 1 else 0) =
        ∑ c, ((constCoinFlip r b).jointCoins c).toReal *
          (if (constCoinFlip r b).out₀ (Fin.last r) c then 1 else 0) :=
      Finset.sum_congr rfl fun c _ => by
        rw [constCoinFlip_abortOut r b strat c]
        rfl
    rw [hsum, sub_self, abs_zero]
  have hf : (constCoinFlip r false).honestProb = 0 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simp [constCoinFlip]
  have ht : (constCoinFlip r true).honestProb = 1 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simpa [constCoinFlip] using sum_toReal (constCoinFlip r true).jointCoins
  exact ⟨⟨hf, hzero false⟩, ⟨ht, hzero true⟩⟩

private abbrev seqXorSchedule : Schedule 2 noOracleSpec :=
  [.message 0 1 Bool, .message 1 0 Bool]

private noncomputable def seqXorProtocol (Coin : Type) (samp : ProbComp Coin) (bit : Coin → Bool) :
    Protocol 2 noOracleSpec seqXorSchedule (fun _ => Unit) (fun _ => Coin) (fun _ => Bool) where
  sampleCoins _ := samp
  steps :=
    .message (fun (_, c₀) => bit c₀)
      (.message (fun ((_, c₁), _) => bit c₁)
        (.done fun i st =>
          match i with
          | 0 =>
            let (((_, c₀), _), r₁) := st
            bit c₀ ^^ r₁ rfl
          | 1 =>
            let (((_, c₁), r₀), _) := st
            r₀ rfl ^^ bit c₁))

private def seqXorBackup (Coin : Type) (samp : ProbComp Coin) (bit : Coin → Bool) :
    PrefixBackup (seqXorProtocol Coin samp bit) where
  eval i t v :=
    match i, t, v with
    | 0, ⟨0, _⟩, v => bit v.coins
    | 0, ⟨1, _⟩, v => bit v.coins
    | 0, ⟨2, _⟩, v =>
      let (_, r₁, ()) := v.received
      bit v.coins ^^ r₁ rfl
    | 1, ⟨0, _⟩, v => bit v.coins
    | 1, ⟨1, _⟩, v =>
      let (r₀, ()) := v.received
      r₀ rfl ^^ bit v.coins
    | 1, ⟨2, _⟩, v =>
      let (r₀, _, ()) := v.received
      r₀ rfl ^^ bit v.coins
  step_const_of_ne_receiver i t v hne := by
    fin_cases i <;> fin_cases t
    · rfl
    · exact (hne rfl).elim
    · exact (hne rfl).elim
    · rfl
  final_eq i v := by
    fin_cases i <;> rfl

/-- Direct external witness for `TwoPartyCoinFlip.ofProbComp` and its three transport lemmas
(`honestProb_ofProbComp`, `disagreeProb_ofProbComp`, `abortProb_ofProbComp`) on infinite-type
`List Bool` coins. -/
example :
    let samp : ProbComp (List Bool) := (fun b => [b]) <$> ProbComp.uniform Bool
    let P := TwoPartyCoinFlip.ofProbComp (r := 2) samp samp ![0, 1]
      ![fun (c₀, _) => c₀.headD false, fun (c₀, _) => c₀.headD false,
        fun (c₀, c₁) => c₀.headD false ^^ c₁.headD false]
      ![fun (_, c₁) => c₁.headD false,
        fun (c₀, c₁) => c₀.headD false ^^ c₁.headD false,
        fun (c₀, c₁) => c₀.headD false ^^ c₁.headD false]
      ⟨fun c₀ => c₀.headD false, fun _ _ => rfl⟩
      ⟨fun c₁ => c₁.headD false, fun _ _ => rfl⟩
      (fun t hs _ => by
        fin_cases t
        · rfl
        · simp at hs)
      (fun t hs _ => by
        fin_cases t
        · simp at hs
        · rfl)
    P.honestProb = 1 / 2 ∧
      P.disagreeProb = 0 ∧
      P.abortProb (.condAbort 1 false) = 3 / 4 := by
  intro samp P
  have hprod : ((ProbComp.eval samp).bind fun c₀ => (ProbComp.eval samp).map (c₀, ·)) =
      (uniformOfFintype Bool).bind fun b₀ =>
        (uniformOfFintype Bool).map fun b₁ => ([b₀], [b₁]) := by
    simp only [samp, ProbComp.eval_map, ProbComp.eval_uniform, pmf_norm]
  refine ⟨?_, ?_, ?_⟩
  · rw [TwoPartyCoinFlip.honestProb_ofProbComp, hprod, PMF.map_bind, bind_apply_toReal]
    simp_rw [PMF.map_comp, map_apply_toReal]
    change ∑ b₀ : Bool, (uniformOfFintype Bool b₀).toReal *
      ∑ b₁ : Bool, (if true = (b₀ ^^ b₁) then (uniformOfFintype Bool b₁).toReal else 0) = 1 / 2
    simp
    norm_num
  · rw [TwoPartyCoinFlip.disagreeProb_ofProbComp, hprod, PMF.map_bind, bind_apply_toReal]
    simp_rw [PMF.map_comp, map_apply_toReal]
    change ∑ b₀ : Bool, (uniformOfFintype Bool b₀).toReal *
      ∑ b₁ : Bool, (if true = decide ((b₀ ^^ b₁) ≠ (b₀ ^^ b₁)) then
        (uniformOfFintype Bool b₁).toReal else 0) = 0
    simp
  · rw [TwoPartyCoinFlip.abortProb_ofProbComp, hprod, PMF.map_bind, bind_apply_toReal]
    simp_rw [PMF.map_comp, map_apply_toReal]
    change ∑ b₀ : Bool, (uniformOfFintype Bool b₀).toReal *
      ∑ b₁ : Bool, (if true = (if (b₀ ^^ b₁) = false then b₀ else b₀ ^^ b₁) then
        (uniformOfFintype Bool b₁).toReal else 0) = 3 / 4
    simp
    norm_num

/-- Concrete `MPC.Protocol 2 noOracleSpec` witness via a 2-message sequential XOR protocol sending
both sampled bits in the clear: no self-messages, `disagreeProb = 0`, honest output probability
`1 / 2`, and post-abort bias `1 / 4` on the evaluated view law. -/
example :
    let proto := seqXorProtocol Bool (ProbComp.uniform Bool) id
    let backup := seqXorBackup Bool (ProbComp.uniform Bool) id
    ∃ hneq : ∀ t : Fin seqXorSchedule.length,
        roundSender (seqXorSchedule.get t) ≠ roundReceiver (seqXorSchedule.get t),
      (twoPartyCoinFlipOfMpcProtocol proto backup hneq).honestProb = 1 / 2 ∧
        (twoPartyCoinFlipOfMpcProtocol proto backup hneq).disagreeProb = 0 ∧
        |(((proto.evalWith noOracleWorld (fun _ => ())).map
            fun res => backup.abortOutOfViews (.condAbort 1 false) res.1) true).toReal -
          1 / 2| = 1 / 4 := by
  intro proto backup
  have hneq : ∀ t : Fin seqXorSchedule.length,
      roundSender (seqXorSchedule.get t) ≠ roundReceiver (seqXorSchedule.get t) := by
    intro t
    fin_cases t <;> decide
  have heval : proto.evalWith noOracleWorld (fun _ => ()) =
      (uniformOfFintype Bool).bind fun c₀ =>
        (uniformOfFintype Bool).map fun c₁ =>
          let coins : (i : Fin 2) → Bool := Fin.cons c₀ (Fin.cons c₁ fun i => i.elim0)
          let r0 : (i : Fin 2) → (Round.message (spec := noOracleSpec) 0 1 Bool).Received i :=
            Round.deliverMessage c₀
          let r1 : (i : Fin 2) → (Round.message (spec := noOracleSpec) 1 0 Bool).Received i :=
            Round.deliverMessage c₁
          let views : (i : Fin 2) → PartyView (fun _ => Unit) (fun _ => Bool) seqXorSchedule i :=
            fun i => ⟨(), coins i, (r0 i, r1 i, ())⟩
          (views, fun i => proto.outputOfView i (views i)) := by
    rw [Protocol.evalWith_eq]
    simp only [proto, seqXorProtocol, OracleComp.pi_succ, OracleComp.pi_zero,
      ProbComp.eval_uniform, Steps.evalWith_message, Steps.evalWith_done, pmf_norm]
    rfl
  let P := twoPartyCoinFlipOfMpcProtocol proto backup hneq
  have hprob : P.honestProb = 1 / 2 := by
    rw [honestProb_twoPartyCoinFlipOfMpcProtocol, heval, PMF.map_bind, bind_apply_toReal]
    simp_rw [PMF.map_comp, map_apply_toReal]
    change ∑ c₀ : Bool, (uniformOfFintype Bool c₀).toReal *
      ∑ c₁ : Bool, (if true = (c₀ ^^ c₁) then (uniformOfFintype Bool c₁).toReal else 0) = 1 / 2
    simp
    norm_num
  have hdis : P.disagreeProb = 0 := by
    rw [disagreeProb_twoPartyCoinFlipOfMpcProtocol, heval, PMF.map_bind, bind_apply_toReal]
    simp_rw [PMF.map_comp, map_apply_toReal]
    change ∑ c₀ : Bool, (uniformOfFintype Bool c₀).toReal *
      ∑ c₁ : Bool, (if true = decide (c₀ ^^ c₁ ≠ c₀ ^^ c₁) then
        (uniformOfFintype Bool c₁).toReal else 0) = 0
    simp
  have habort : (((proto.evalWith noOracleWorld (fun _ => ())).map
      fun res => backup.abortOutOfViews (.condAbort 1 false) res.1) true).toReal = 3 / 4 := by
    rw [heval, PMF.map_bind, bind_apply_toReal]
    simp_rw [PMF.map_comp, map_apply_toReal]
    change ∑ c₀ : Bool, (uniformOfFintype Bool c₀).toReal *
      ∑ c₁ : Bool, (if true = (if (c₀ ^^ c₁) = false then c₀ else c₀ ^^ c₁) then
        (uniformOfFintype Bool c₁).toReal else 0) = 3 / 4
    simp
    norm_num
  refine ⟨hneq, hprob, hdis, ?_⟩
  rw [habort]
  norm_num

/-- Infinite coin-type (`List Bool`) witness exercising `mpc_cleve_exists_half_biasing_abort`
without `[Finite (Coins i)]`: verifies exact agreement `agree = 1` and non-trivial lower bound
`(1 - 1 / 2) / (2 * 2 + 1) = 1 / 10 ∈ (0, 1)`. -/
example :
    let samp : ProbComp (List Bool) := (fun b => [b]) <$> ProbComp.uniform Bool
    let proto := seqXorProtocol (List Bool) samp (fun l => l.headD false)
    let backup := seqXorBackup (List Bool) samp (fun l => l.headD false)
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    ((eval.map fun res => decide (res.2 0 = res.2 1)) true).toReal = 1 ∧
      ∃ strat : AbortStrategy seqXorSchedule.length,
        (1 / 10 : ℝ) ≤
          |((eval.map fun res => backup.abortOutOfViews strat res.1) true).toReal - 1 / 2| := by
  intro samp proto backup eval
  have hneq : ∀ t : Fin seqXorSchedule.length,
      roundSender (seqXorSchedule.get t) ≠ roundReceiver (seqXorSchedule.get t) := by
    intro t
    fin_cases t <;> decide
  have hagree : ((eval.map fun res => decide (res.2 0 = res.2 1)) true).toReal = 1 := by
    dsimp only [eval]
    rw [Protocol.evalWith_eq]
    simp only [proto, seqXorProtocol, samp, OracleComp.pi_succ, OracleComp.pi_zero,
      ProbComp.eval_map, ProbComp.eval_uniform, Steps.evalWith_message, Steps.evalWith_done,
      Protocol.outputOfView, Steps.outputAt, Round.deliverMessage, pmf_norm]
    simp [PMF.bind_const]
  refine ⟨hagree, ?_⟩
  rcases mpc_cleve_exists_half_biasing_abort proto backup hneq with ⟨strat, hbound⟩
  refine ⟨strat, ?_⟩
  have hnum : (((eval.map fun res => decide (res.2 0 = res.2 1)) true).toReal - 1 / 2) /
      (2 * seqXorSchedule.length + 1 : ℝ) = 1 / 10 := by
    rw [hagree]
    norm_num [seqXorSchedule]
  simpa only [eval, hnum] using hbound

private abbrev selfMsgSchedule : Schedule 2 noOracleSpec :=
  [.message 0 0 Bool]

private noncomputable def selfMsgProtocol :
    Protocol 2 noOracleSpec selfMsgSchedule (fun _ => Unit) (fun _ => Unit) (fun _ => Bool) where
  sampleCoins _ := pure ()
  steps := .message (fun _ => false) (.done fun _ _ => true)

/-- Boundary witness for the self-message guard `hneq`: on `[.message 0 0 Bool]`,
`roundSender = roundReceiver = 0`, so `PrefixBackup.step_const_of_ne_receiver` does not prevent
party `0`'s fallback bit from jumping from `false` to `true` across its own send round. -/
example :
    ∃ backup : PrefixBackup selfMsgProtocol,
      roundSender (selfMsgSchedule.get 0) = roundReceiver (selfMsgSchedule.get 0) ∧
        backup.eval 0 0 ⟨(), (), ()⟩ = false ∧
        backup.eval 0 1 ⟨(), (), (fun _ => false, ())⟩ = true := by
  refine ⟨{
    eval := fun i t _ =>
      match i, t with
      | 0, ⟨0, _⟩ => false
      | _, _ => true
    step_const_of_ne_receiver := fun i t _ hne => by
      fin_cases i <;> fin_cases t
      · exact (hne rfl).elim
      · rfl
    final_eq := fun i _ => by
      fin_cases i <;> rfl
  }, rfl, rfl, rfl⟩

/-! ### Multiparty fail-stop witnesses (`CleveMultiparty`) -/

private theorem eval_map_const_of_det {m : ℕ} {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (f : ((i : Fin m) → Bool) → Bool) (b : Bool)
    (h : ∀ coins, f (protocolOutDet proto (fun _ => ()) coins) = b) :
    (((proto.evalWith noOracleWorld (fun _ => ())).map fun res => f res.2) true).toReal =
      if b then 1 else 0 := by
  rw [Protocol.evalWith_eq]
  simp_rw [stepsEvalWith_noOracle_eq_pure, PMF.pure_map]
  rw [PMF.map_bind]
  simp_rw [PMF.pure_map]
  have hconst : (fun a : (i : Fin m) → Coins i =>
      PMF.pure (f fun i => proto.outputOfView i
        { input := (), coins := a i, received := stepsExecDet proto.steps (fun j => ((), a j)) i }))
      = fun _ => PMF.pure b :=
    funext fun a => congrArg PMF.pure (h a)
  rw [hconst, PMF.bind_const]
  cases b <;> simp

private theorem eval_agree_one {m : ℕ} {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool)) (i j : Fin m)
    (h : ∀ coins, protocolOutDet proto (fun _ => ()) coins i =
      protocolOutDet proto (fun _ => ()) coins j) :
    (((proto.evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 i = res.2 j)) true).toReal = 1 := by
  simpa using eval_map_const_of_det proto (fun out => decide (out i = out j)) true
    fun coins => decide_eq_true (h coins)

private abbrev seqXor4Schedule : Schedule 4 noOracleSpec :=
  [.message 1 0 Bool, .message 3 2 Bool, .message 0 2 Bool, .message 2 0 Bool]

private noncomputable def seqXor4Protocol :
    Protocol 4 noOracleSpec seqXor4Schedule (fun _ => Unit) (fun _ => Bool) (fun _ => Bool) where
  sampleCoins _ := ProbComp.uniform Bool
  steps :=
    .message (fun (_, c₁) => c₁)
      (.message (fun ((_, c₃), _) => c₃)
        (.message (fun (((_, c₀), r₁), _) => c₀ ^^ r₁ rfl)
          (.message (fun ((((_, c₂), _), r₃), _) => c₂ ^^ r₃ rfl)
            (.done fun i st =>
              match i with
              | 0 =>
                let (((((_, c₀), r₁), _), _), r₂) := st
                (c₀ ^^ r₁ rfl) ^^ r₂ rfl
              | 2 =>
                let (((((_, c₂), _), r₃), r₀), _) := st
                r₀ rfl ^^ (c₂ ^^ r₃ rfl)
              | 1 =>
                let (((((_, c₁), _), _), _), _) := st
                c₁
              | 3 =>
                let (((((_, c₃), _), _), _), _) := st
                c₃))))

private def seqXor4Quit : QuitMsgs seqXor4Schedule :=
  (false, (false, (false, (false, ()))))

private theorem seqXor4_failStop_eval (c₀ c₁ c₂ c₃ : Bool) :
    protocolOutFailStop seqXor4Protocol seqXor4Quit (halfSide 4) 0 (by decide) 2 (by decide)
        (.condAbort ⟨3, by decide⟩ false)
        (Fin.cons c₀ (Fin.cons c₁ (Fin.cons c₂ (Fin.cons c₃ fun i => i.elim0)))) =
      if ((c₀ ^^ c₁) ^^ (c₂ ^^ c₃)) = false then c₀ ^^ c₁ else (c₀ ^^ c₁) ^^ (c₂ ^^ c₃) := by
  cases c₀ <;> cases c₁ <;> cases c₂ <;> cases c₃ <;> rfl

/-- Concrete `n = 2t` (`t = 2`, 4-party) multiparty witness with internal (`1 → 0`, `3 → 2`) and
cross-coalition (`0 → 2`, `2 → 0`) rounds: checks `protocolOutQuit_length`, causal
`stepsLocalDefaultOut`, `mpc_cleve_two_t_bias` (exact coalition size `2`, lower bound `1 / 18`),
and `mpc_cleve_partition_bias` at `p = 1 / 4` (lower bound `1 / 36`). -/
example :
    let hrep₀ : halfSide 4 0 = 0 := by decide
    let hrep₁ : halfSide 4 2 = 1 := by decide
    let prob (s : AbortStrategy seqXor4Schedule.length) : ℝ :=
      (((ProbComp.eval (OracleComp.pi seqXor4Protocol.sampleCoins)).map fun coins =>
        protocolOutFailStop seqXor4Protocol seqXor4Quit (halfSide 4) 0 hrep₀ 2 hrep₁ s coins)
        true).toReal
    (∀ coins, protocolOutQuit seqXor4Protocol seqXor4Quit (fun i => halfSide 4 i == 1) 4 coins 0 =
        protocolOutDet seqXor4Protocol (fun _ => ()) coins 0) ∧
      (∀ c₀ c₁, stepsLocalDefaultOut seqXor4Quit (fun i => halfSide 4 i == 0)
        seqXor4Protocol.steps (fun j _ => ((), if j = 0 then c₀ else c₁)) 0 (by decide) =
          c₀ ^^ c₁) ∧
      (∃ s, (s.corruptCoalition (halfSide 4)).card = 2 ∧
        s.honestRep (halfSide 4) 0 2 ∉ s.corruptCoalition (halfSide 4) ∧
        (1 / 18 : ℝ) ≤ |prob s - 1 / 2|) ∧
      (∃ s, (1 / 36 : ℝ) ≤ |prob s - 1 / 4|) := by
  intro hrep₀ hrep₁ prob
  refine ⟨fun coins => protocolOutQuit_length seqXor4Protocol seqXor4Quit _ coins 0,
    fun c₀ c₁ => by cases c₀ <;> cases c₁ <;> rfl, ?_, ?_⟩
  · rcases mpc_cleve_two_t_bias (t := 2) (by omega) seqXor4Protocol seqXor4Quit with
      ⟨s, hcard, hmem, hbound⟩
    refine ⟨s, hcard, hmem, le_trans ?_ hbound⟩
    rw [eval_agree_one seqXor4Protocol]
    · norm_num [seqXor4Schedule]
    · intro _
      rfl
  · rcases mpc_cleve_partition_bias seqXor4Protocol seqXor4Quit (halfSide 4) 0 hrep₀ 2 hrep₁
      (1 / 4) with ⟨s, hbound⟩
    refine ⟨s, le_trans ?_ hbound⟩
    have hdis : (((seqXor4Protocol.evalWith noOracleWorld (fun _ => ())).map
        fun res => decide (res.2 0 ≠ res.2 2)) true).toReal = 0 := by
      simpa using eval_map_const_of_det seqXor4Protocol (fun out => decide (out 0 ≠ out 2)) false
        fun _ => decide_eq_false (not_not.mpr rfl)
    rw [hdis]
    norm_num [seqXor4Schedule]

/-- Explicit 4-party interactive fail-stop strategy `.condAbort ⟨3, _⟩ false` corrupts `{2, 3}`,
leaves honest representative `0` outside the coalition, and achieves exact bias `1 / 4`. -/
example :
    let hrep₀ : halfSide 4 0 = 0 := by decide
    let hrep₁ : halfSide 4 2 = 1 := by decide
    let strat : AbortStrategy seqXor4Schedule.length := .condAbort ⟨3, by decide⟩ false
    (strat.corruptCoalition (halfSide 4)).card = 2 ∧
      strat.honestRep (halfSide 4) 0 2 ∉ strat.corruptCoalition (halfSide 4) ∧
      |(((ProbComp.eval (OracleComp.pi seqXor4Protocol.sampleCoins)).map fun coins =>
        protocolOutFailStop seqXor4Protocol seqXor4Quit (halfSide 4) 0 hrep₀ 2 hrep₁ strat coins)
        true).toReal - 1 / 2| = 1 / 4 := by
  intro hrep₀ hrep₁ strat
  refine ⟨by decide, strat.honestRep_notMem_corruptCoalition (halfSide 4) hrep₀ hrep₁, ?_⟩
  have hpi : ProbComp.eval (OracleComp.pi seqXor4Protocol.sampleCoins) =
      (uniformOfFintype Bool).bind fun c₀ =>
        (uniformOfFintype Bool).bind fun c₁ =>
          (uniformOfFintype Bool).bind fun c₂ =>
            (uniformOfFintype Bool).bind fun c₃ =>
              PMF.pure
                (Fin.cons c₀ (Fin.cons c₁ (Fin.cons c₂ (Fin.cons c₃ fun i => i.elim0)))) := by
    simp only [seqXor4Protocol, OracleComp.pi_succ, OracleComp.pi_zero, ProbComp.eval_uniform,
      pmf_norm]
  have habort : (((ProbComp.eval (OracleComp.pi seqXor4Protocol.sampleCoins)).map fun coins =>
      protocolOutFailStop seqXor4Protocol seqXor4Quit (halfSide 4) 0 hrep₀ 2 hrep₁ strat coins)
      true).toReal = 3 / 4 := by
    dsimp only [strat]
    rw [hpi, PMF.map_bind, bind_apply_toReal]
    simp_rw [PMF.map_bind, bind_apply_toReal, PMF.pure_map, seqXor4_failStop_eval]
    simp
    norm_num
  rw [habort]
  norm_num

private abbrev seqXor3Schedule : Schedule 3 noOracleSpec :=
  [.message 1 0 Bool, .message 0 2 Bool, .message 2 0 Bool]

private noncomputable def seqXor3Protocol :
    Protocol 3 noOracleSpec seqXor3Schedule (fun _ => Unit) (fun _ => Bool) (fun _ => Bool) where
  sampleCoins _ := ProbComp.uniform Bool
  steps :=
    .message (fun (_, c₁) => c₁)
      (.message (fun ((_, c₀), r₁) => c₀ ^^ r₁ rfl)
        (.message (fun (((_, c₂), _), _) => c₂)
          (.done fun i st =>
            match i with
            | 0 =>
              let ((((_, c₀), r₁), _), r₂) := st
              (c₀ ^^ r₁ rfl) ^^ r₂ rfl
            | 2 =>
              let ((((_, c₂), _), r₀), _) := st
              r₀ rfl ^^ c₂
            | 1 =>
              let ((((_, c₁), _), _), _) := st
              c₁)))

private def seqXor3Quit : QuitMsgs seqXor3Schedule :=
  (false, (false, (false, ())))

/-- Odd-`m` (`m = 3`, `⌈3 / 2⌉ = 2`) multiparty witness exercising `mpc_cleve_half_corrupt_bias`:
coalition size `≤ 2`, honest representative outside the coalition, and non-trivial lower bound
`(1 - 1 / 2) / (2 * 3 + 1) = 1 / 14 ∈ (0, 1)`. -/
example :
    let hrep₀ : halfSide 3 0 = 0 := by decide
    let hrep₁ : halfSide 3 2 = 1 := by decide
    ∃ s : AbortStrategy seqXor3Schedule.length,
      (s.corruptCoalition (halfSide 3)).card ≤ 2 ∧
        s.honestRep (halfSide 3) 0 2 ∉ s.corruptCoalition (halfSide 3) ∧
        (1 / 14 : ℝ) ≤
          |(((ProbComp.eval (OracleComp.pi seqXor3Protocol.sampleCoins)).map fun coins =>
            protocolOutFailStop seqXor3Protocol seqXor3Quit (halfSide 3) 0 hrep₀ 2 hrep₁ s
              coins) true).toReal - 1 / 2| := by
  intro hrep₀ hrep₁
  rcases mpc_cleve_half_corrupt_bias (m := 3) (by omega) seqXor3Protocol seqXor3Quit with
    ⟨s, hcard, hmem, hbound⟩
  refine ⟨s, hcard, hmem, le_trans ?_ hbound⟩
  rw [eval_agree_one seqXor3Protocol]
  · norm_num [seqXor3Schedule]
  · intro _
    rfl

/-- Regression check exercising the exported `NoOracle` and `CleveMultiparty` helpers
(`protocol_evalWith_noOracle_eq` on non-`Unit` inputs, `stepsExecQuit_ge_length` at and after
`sc.length`, and `card_corruptCoalition_halfSide_le`). -/
example (s : AbortStrategy seqXor3Schedule.length) (corrupt : Fin 3 → Bool)
    (st : (i : Fin 3) → Unit × Bool) :
    let p : Protocol 2 noOracleSpec [] (fun _ => Bool) (fun _ => Unit) (fun _ => Bool) :=
      ⟨fun _ => pure (), .done fun _ x => x.1⟩
    p.evalWith noOracleWorld (fun i => decide (i = 0)) =
        (ProbComp.eval (OracleComp.pi p.sampleCoins)).map (fun coins =>
          (fun i => protocolViewDet p (fun j => decide (j = 0)) coins i,
           fun i => protocolOutDet p (fun j => decide (j = 0)) coins i)) ∧
      stepsExecQuit seqXor3Quit corrupt seqXor3Schedule.length seqXor3Protocol.steps st =
        stepsExecDet seqXor3Protocol.steps st ∧
      stepsExecQuit seqXor3Quit corrupt (seqXor3Schedule.length + 1)
          seqXor3Protocol.steps st =
        stepsExecDet seqXor3Protocol.steps st ∧
      (s.corruptCoalition (halfSide 3)).card ≤ 2 :=
  ⟨protocol_evalWith_noOracle_eq _ _,
   stepsExecQuit_ge_length le_rfl,
   stepsExecQuit_ge_length (Nat.le_succ _),
   card_corruptCoalition_halfSide_le s⟩

/-! ### Computational bit-selection witnesses (`CleveComputational.Basic`) -/

private noncomputable def seqXorParty : InteractiveParty where
  State := Bool × Bool
  encState := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
  init _ := (·, false) <$> ProbComp.uniform Bool
  send _ _ st := (st, [st.1])
  recv _ _ st msg := (st.1, msg.getD 0 false)
  output _ st := st.1 ^^ st.2

private noncomputable def seqXorScheme : BitSelectionScheme where
  rounds _ := 1
  partyA := seqXorParty
  partyB := seqXorParty

private theorem isPPT_seqXorParty : seqXorParty.IsPPT := by
  refine ⟨?_, ?_, ?_, ?_, ⟨0, fun _ => 1, by fun_prop, ?_, ?_, ?_⟩⟩
  · dsimp only [seqXorParty]
    realize_ppt
  · dsimp only [seqXorParty]
    realize_ppt
  · dsimp only [seqXorParty]
    realize_ppt
  · dsimp only [seqXorParty]
    realize_ppt
  · intro _ _ st
    exact Nat.le_add_right _ _
  · intro _ _ _
    simp [seqXorParty]
  · intro _ _ ⟨a, b⟩ msg
    change (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
      (a, msg.getD 0 false)).length ≤
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
        (a, b)).length + 0 * msg.length + 1
    simp [Turing.MultiTapeTM.encBool_apply]

private theorem isPPT_seqXorScheme : seqXorScheme.IsPPT := by
  refine ⟨?_, isPPT_seqXorParty, isPPT_seqXorParty⟩
  dsimp only [seqXorScheme]
  realize_ppt

private theorem seqXorScheme_honestRun_agree (n : ℕ) :
    (((ProbComp.eval (seqXorScheme.honestRun n)).map
      fun ab => decide (ab.1 = ab.2)) true).toReal = 1 := by
  simp only [BitSelectionScheme.honestRun, execInteractive, seqXorScheme, seqXorParty,
    execRounds, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.map_bind, PMF.bind_map, PMF.pure_map,
    Function.comp_def, List.getD_cons_zero]
  have hcomm : ∀ a b : Bool, decide ((a ^^ b) = (b ^^ a)) = true := by decide
  simp_rw [hcomm, PMF.bind_const]
  simp

private theorem isEpsConsistent_seqXorScheme : seqXorScheme.IsEpsConsistent (1 / 2) := by
  intro n
  rw [seqXorScheme_honestRun_agree n]
  norm_num

/-- Concrete 1-round sequential XOR `BitSelectionScheme` witness: proves `IsPPT`,
`IsEpsConsistent (1 / 2)`, `length_encAbortAdvice`, and instantiates both uniform PPT aborting
strategy certificates `isPPT_cleveFaultyA` and `isPPT_cleveFaultyB` across the `module` boundary.
-/
example :
    seqXorScheme.IsPPT ∧ seqXorScheme.IsEpsConsistent (1 / 2) ∧
      (cleveFaultyA seqXorScheme).IsPPT ∧ (cleveFaultyB seqXorScheme).IsPPT ∧
      (encAbortAdvice ⟨true, 1, false⟩).length = 7 :=
  ⟨isPPT_seqXorScheme, isEpsConsistent_seqXorScheme,
    isPPT_cleveFaultyA seqXorScheme isPPT_seqXorScheme,
    isPPT_cleveFaultyB seqXorScheme isPPT_seqXorScheme,
    length_encAbortAdvice ⟨true, 1, false⟩⟩

private noncomputable def indepFairParty : InteractiveParty where
  State := Bool
  encState := Turing.MultiTapeTM.encBool
  init _ := ProbComp.uniform Bool
  send _ _ st := (st, [])
  recv _ _ st _ := st
  output _ st := st

private noncomputable def indepFairScheme : BitSelectionScheme where
  rounds _ := 0
  partyA := indepFairParty
  partyB := indepFairParty

private theorem isPPT_indepFairParty : indepFairParty.IsPPT := by
  refine ⟨?_, ?_, ?_, ?_, ⟨0, fun _ => 0, by fun_prop, ?_, ?_, ?_⟩⟩
  · dsimp only [indepFairParty]
    realize_ppt
  · dsimp only [indepFairParty]
    realize_ppt
  · dsimp only [indepFairParty]
    realize_ppt
  · dsimp only [indepFairParty]
    realize_ppt
  · intro _ _ _
    exact Nat.le_add_right _ _
  · intro _ _ _
    simp [indepFairParty]
  · intro _ _ _ _
    simp [indepFairParty]

/-- Concrete `0`-round independent fair-coin `BitSelectionScheme` witness: proves `IsPPT` and
`IsSecure` (with identically zero bias against every `FaultyParty`), demonstrating that `IsSecure`
is satisfiable when `ε = 0`. -/
example : indepFairScheme.IsPPT ∧ indepFairScheme.IsSecure := by
  refine ⟨⟨?_, isPPT_indepFairParty, isPPT_indepFairParty⟩, ?_⟩
  · dsimp only [indepFairScheme]
    realize_ppt
  intro F _ B _
  refine ⟨fun _ => 0, Cslib.Crypto.negligible_zero, fun n adv _ => ⟨?_, ?_⟩⟩
  · simp only [BitSelectionScheme.biasAgainstA, execInteractive, indepFairScheme, indepFairParty,
      execRounds, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_bind,
      PMF.pure_map, PMF.bind_const]
    simp
  · simp only [BitSelectionScheme.biasAgainstB, execInteractive, indepFairScheme, indepFairParty,
      execRounds, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_bind,
      PMF.pure_map, PMF.bind_const]
    simp

/-! ### Computational impossibility witnesses (`CleveComputational`) -/

/-- Checked two-party computational bias lower bound and asymptotic impossibility witness on
`seqXorScheme` (`1` round, `1 / 2`-consistent): instantiates `cleve_twoParty_bias_lower_bound`
(bias `≥ (1 - 1 / 2) / (4 * 1 + 1) = 1 / 10` with advice `adv.target ≤ 1`) and
`cleve_twoParty_impossibility` (`¬ seqXorScheme.IsSecure`) across the `module` boundary. -/
example (n : ℕ) :
    (∃ adv : AbortAdvice, adv.target ≤ 1 ∧
      ((1 / 10 : ℝ) ≤ seqXorScheme.biasAgainstA (cleveFaultyA seqXorScheme) adv n ∨
       (1 / 10 : ℝ) ≤ seqXorScheme.biasAgainstB (cleveFaultyB seqXorScheme) adv n)) ∧
      ¬ seqXorScheme.IsSecure := by
  refine ⟨?_, cleve_twoParty_impossibility seqXorScheme isPPT_seqXorScheme (by norm_num)
    isEpsConsistent_seqXorScheme⟩
  obtain ⟨adv, hle, hbias⟩ := cleve_twoParty_bias_lower_bound seqXorScheme n
  refine ⟨adv, hle, ?_⟩
  rw [seqXorScheme_honestRun_agree n] at hbias
  dsimp only [seqXorScheme] at hbias
  norm_num at hbias
  exact hbias

private noncomputable def multiXor4Party : InteractiveParty where
  State := Bool × Bool
  encState := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
  init _ := (·, false) <$> ProbComp.uniform Bool
  send _ k st := (if k == 0 then (st.1, st.1) else (st.1, st.2 ^^ st.1), [st.1])
  recv _ k st msg := (st.1, if k == 0 then msg.getD 0 false else st.2 ^^ msg.getD 0 false)
  output _ st := st.2

private noncomputable def multiXor4Scheme : MultiBitSelectionScheme 4 where
  rounds _ := 1
  roundSteps := [(0, fun _ => true), (1, fun _ => true), (2, fun _ => true), (3, fun _ => true)]
  party _ := multiXor4Party

private theorem length_encBoolPair_eq (a b c d : Bool) :
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool (a, b)).length
      = (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
        (c, d)).length := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem isPPT_multiXor4Scheme : multiXor4Scheme.IsPPT := by
  have hparty : multiXor4Party.IsPPT := by
    refine ⟨?_, ?_, ?_, ?_, ⟨0, fun _ => 1, by fun_prop, ?_, ?_, ?_⟩⟩
    · dsimp only [multiXor4Party]
      realize_ppt
    · dsimp only [multiXor4Party]
      realize_ppt
    · dsimp only [multiXor4Party]
      realize_ppt
    · dsimp only [multiXor4Party]
      realize_ppt
    · intro n j ⟨a, b⟩
      rcases h : (multiXor4Party.send n j (a, b)).1 with ⟨x, y⟩
      change (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
        (multiXor4Party.send n j (a, b)).1).length ≤
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
          (a, b)).length + 1
      rw [h, length_encBoolPair_eq x y a b]
      omega
    · intro _ _ _
      simp [multiXor4Party]
    · intro _ _ ⟨a, b⟩ msg
      change (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
        (a, _)).length ≤
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
          (a, b)).length + 0 * msg.length + 1
      rw [length_encBoolPair_eq a _ a b]
      omega
  refine ⟨?_, fun _ => hparty⟩
  dsimp only [multiXor4Scheme]
  realize_ppt

private theorem agreeProb_multiXor4Scheme (m : ℕ) (i j : Fin 4) :
    multiXor4Scheme.agreeProb i j m = 1 := by
  dsimp only [MultiBitSelectionScheme.agreeProb]
  simp only [MultiBitSelectionScheme.honestRun, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]
  have hagree : ∀ st : ∀ k : Fin 4, (multiXor4Scheme.party k).State,
      (multiXor4Scheme.party i).output m
          (execMultiRounds multiXor4Scheme m 0
            (multiXor4Scheme.rounds m * multiXor4Scheme.roundSteps.length) st i) =
        (multiXor4Scheme.party j).output m
          (execMultiRounds multiXor4Scheme m 0
            (multiXor4Scheme.rounds m * multiXor4Scheme.roundSteps.length) st j) := by
    intro st
    fin_cases i <;> fin_cases j <;>
      simp [execMultiRounds, execMultiStep, multiXor4Scheme, multiXor4Party]
  have hconst : ∀ st : ∀ k : Fin 4, (multiXor4Scheme.party k).State,
      decide ((multiXor4Scheme.party i).output m
          (execMultiRounds multiXor4Scheme m 0
            (multiXor4Scheme.rounds m * multiXor4Scheme.roundSteps.length) st i) =
        (multiXor4Scheme.party j).output m
          (execMultiRounds multiXor4Scheme m 0
            (multiXor4Scheme.rounds m * multiXor4Scheme.roundSteps.length) st j)) = true :=
    fun st => decide_eq_true (hagree st)
  simp_rw [hconst, PMF.bind_const]
  simp

/-- Checked 4-party (`n = 2t`, `t = 2`) broadcast XOR `MultiBitSelectionScheme 4` witness: proves
`IsPPT`, `IsEpsConsistent (1 / 2)`, PPT preservation `isPPT_twoPartyOfMulti` under `halfSide 4`,
quantitative partition bias `≥ (1 - 1 / 2) / (4 * 4 + 1) = 1 / 34`, and asymptotic impossibility
`¬ multiXor4Scheme.IsCoalitionSecure 2` via `cleve_multiparty_two_t_impossibility` (which reduces
to `cleve_multiparty_half_impossibility`) across the `module` boundary. -/
example (n : ℕ) :
    let side := halfSide 4
    have h0 : side 0 = 0 := by decide
    have h2 : side 2 = 1 := by decide
    let S2 := twoPartyOfMulti multiXor4Scheme side 0 h0 2 h2
    multiXor4Scheme.IsPPT ∧ multiXor4Scheme.IsEpsConsistent (1 / 2) ∧ S2.IsPPT ∧
      (∃ adv : AbortAdvice, adv.target ≤ 4 ∧
        ((1 / 34 : ℝ) ≤ S2.biasAgainstA (cleveFaultyA S2) adv n ∨
         (1 / 34 : ℝ) ≤ S2.biasAgainstB (cleveFaultyB S2) adv n)) ∧
      ¬ multiXor4Scheme.IsCoalitionSecure 2 := by
  intro side h0 h2 S2
  have heval (m : ℕ) (i j : Fin 4) :
      (((ProbComp.eval (multiXor4Scheme.honestRun m)).map
        fun out => decide (out i = out j)) true).toReal = 1 := by
    simpa [MultiBitSelectionScheme.agreeProb] using agreeProb_multiXor4Scheme m i j
  have hcons : multiXor4Scheme.IsEpsConsistent (1 / 2) := by
    intro m i j
    rw [heval m i j]
    norm_num
  refine ⟨isPPT_multiXor4Scheme, hcons,
    isPPT_twoPartyOfMulti multiXor4Scheme isPPT_multiXor4Scheme side 0 h0 2 h2, ?_,
    cleve_multiparty_two_t_impossibility (t := 2) (by omega) multiXor4Scheme
      isPPT_multiXor4Scheme (by norm_num) hcons⟩
  obtain ⟨adv, hle, hbias⟩ :=
    cleve_multiparty_partition_bias multiXor4Scheme side 0 h0 2 h2 n
  refine ⟨adv, hle, ?_⟩
  rw [heval n 0 2] at hbias
  dsimp only [multiXor4Scheme] at hbias
  norm_num at hbias
  exact hbias

/-! ### Concrete-security, finite-control, zero-round, and round-count witnesses -/

section ConcreteCleveWitnesses

open scoped unitInterval NNReal

private theorem prob_or_uniform_bool :
    (ProbComp.eval ((do
      let b₁ ← ProbComp.uniform Bool
      let b₂ ← ProbComp.uniform Bool
      return (b₁ || b₂)) : ProbComp Bool) true).toReal = 3 / 4 := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.bind_apply, PMF.pure_apply, tsum_bool]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    Bool.or_false, Bool.or_true, Bool.true_eq_false, ↓reduceIte, mul_zero, mul_one,
    zero_add, ENNReal.inv_two_add_inv_two]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (by simp)) (by simp),
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num

private noncomputable def zeroBiasedOrParty : InteractiveParty where
  State := Bool
  encState := Turing.MultiTapeTM.encBool
  init _ := do
    let b₁ ← ProbComp.uniform Bool
    let b₂ ← ProbComp.uniform Bool
    return (b₁ || b₂)
  send _ _ st := (st, [])
  recv _ _ st _ := st
  output _ st := st

private noncomputable def zeroBiasedOrScheme : BitSelectionScheme where
  rounds _ := 0
  partyA := zeroBiasedOrParty
  partyB := zeroBiasedOrParty

private theorem isPPT_zeroBiasedOrParty : zeroBiasedOrParty.IsPPT := by
  refine ⟨?_, ?_, ?_, ?_, ⟨0, fun _ => 0, by fun_prop, fun _ _ _ => Nat.le_add_right _ _,
    fun _ _ _ => by simp [zeroBiasedOrParty], fun _ _ _ _ => by simp [zeroBiasedOrParty]⟩⟩
  · dsimp only [zeroBiasedOrParty]; realize_ppt
  · dsimp only [zeroBiasedOrParty]; realize_ppt
  · dsimp only [zeroBiasedOrParty]; realize_ppt
  · dsimp only [zeroBiasedOrParty]; realize_ppt

/-- Soundness and non-vacuity witnesses for the strengthened `InteractiveParty.IsPPT` resource
class:
1. A party doubling its state on non-empty incoming messages (`st ++ st`) is rejected.
2. A party echoing its entire state as an outgoing message (`(st, st)`) is rejected.
3. A non-trivial transcript-recording party reading parameter `n` and appending arbitrary incoming
   messages satisfies `InteractiveParty.IsPPT` and `execRounds_encState_length_le`. -/
private noncomputable def doublingRecvParty : InteractiveParty where
  State := List Bool
  encState := Turing.MultiTapeTM.encBits
  init _ := pure [true]
  send _ _ st := (st, [true])
  recv _ _ st msg := if msg.isEmpty then st else st ++ st
  output _ st := st.headD false

private noncomputable def echoStateMsgParty : InteractiveParty where
  State := List Bool
  encState := Turing.MultiTapeTM.encBits
  init _ := pure [true]
  send _ _ st := (st, st)
  recv _ _ st msg := st ++ msg
  output _ st := st.headD false

private noncomputable def transcriptParty : InteractiveParty where
  State := List Bool
  encState := Turing.MultiTapeTM.encBits
  init n := Cslib.BitString.sampleList (n + 1)
  send n _ st :=
    (st, if st.headD false then List.replicate (n + 1) true else List.replicate (n + 1) false)
  recv _ _ st msg := st ++ msg
  output _ st := st.headD false

private theorem not_isPPT_doublingRecvParty : ¬ doublingRecvParty.IsPPT := by
  intro h
  obtain ⟨C, g, _, _, _, hrecv⟩ := h.state_growth
  have hbad := hrecv 0 0 (List.replicate (C + g 0 + 1) true) [true]
  change (List.replicate (C + g 0 + 1) true ++ List.replicate (C + g 0 + 1) true).length ≤
    (List.replicate (C + g 0 + 1) true).length + C * [true].length + g 0 at hbad
  simp only [List.length_append, List.length_replicate, List.length_singleton] at hbad
  omega

private theorem not_isPPT_echoStateMsgParty : ¬ echoStateMsgParty.IsPPT := by
  intro h
  obtain ⟨_, g, _, _, hmsg, _⟩ := h.state_growth
  have hbad := hmsg 0 0 (List.replicate (g 0 + 1) true)
  simp [echoStateMsgParty] at hbad

private theorem isPPT_transcriptParty : transcriptParty.IsPPT := by
  refine ⟨?_, ?_, ?_, ?_, ⟨1, fun n => n + 1, by fun_prop, ?_, ?_, ?_⟩⟩
  · realize_ppt [transcriptParty]
  · realize_ppt [transcriptParty]
  · realize_ppt [transcriptParty]
  · realize_ppt [transcriptParty]
  · intro _ _ _
    exact Nat.le_add_right _ _
  · intro n _ st
    dsimp only [transcriptParty]
    split_ifs <;> simp
  · intro n _ (st : List Bool) msg
    change (st ++ msg).length ≤ st.length + 1 * msg.length + (n + 1)
    simp only [List.length_append, one_mul]
    omega

example :
    ¬ doublingRecvParty.IsPPT ∧ ¬ echoStateMsgParty.IsPPT ∧ transcriptParty.IsPPT ∧
      ∃ h : ℕ → ℕ, Cslib.PolynomiallyBounded h ∧ ∀ n start rem stA stB,
        (transcriptParty.encState
            (execRounds transcriptParty transcriptParty n start rem stA stB).1).length ≤
          (transcriptParty.encState stA).length + rem * h n ∧
        (transcriptParty.encState
            (execRounds transcriptParty transcriptParty n start rem stA stB).2).length ≤
          (transcriptParty.encState stB).length + rem * h n :=
  ⟨not_isPPT_doublingRecvParty, not_isPPT_echoStateMsgParty, isPPT_transcriptParty,
    execRounds_encState_length_le isPPT_transcriptParty isPPT_transcriptParty⟩

private theorem isPPT_zeroBiasedOrScheme : zeroBiasedOrScheme.IsPPT :=
  ⟨by dsimp only [zeroBiasedOrScheme]; realize_ppt,
    isPPT_zeroBiasedOrParty, isPPT_zeroBiasedOrParty⟩

private theorem honestMarginal_zeroBiasedOrParty (n : ℕ) :
    (((ProbComp.eval (zeroBiasedOrParty.init n)).map (zeroBiasedOrParty.output n)) true).toReal =
      3 / 4 := by
  have hmap : (ProbComp.eval (zeroBiasedOrParty.init n)).map (zeroBiasedOrParty.output n) =
      ProbComp.eval (zeroBiasedOrParty.init n) := by
    exact PMF.map_id _
  rw [hmap]
  exact prob_or_uniform_bool

/-- Concrete finite-control `FaultyControlProfile` non-vacuity and bidirectional `IsPPT` bridge on
`cleveFaultyA seqXorScheme` (`cleveAdviceBound = 5` at `n = 0`), plus zero-state rejection. -/
example :
    (¬ Turing.MultiTapeTM.ComputesFunInControlTime Turing.MultiTapeTM.encBool
        Turing.MultiTapeTM.encBool 1 0 (fun _ => 1) id) ∧
      cleveAdviceBound seqXorScheme 0 = 5 ∧
      ∃ P : FaultyControlProfile, P.IsPolynomial ∧ P.adviceLen = cleveAdviceBound seqXorScheme ∧
        WithinFaultyMachine P (cleveFaultyA seqXorScheme) ∧
        0 < P.init.states ∧ 0 < P.send.states ∧ 0 < P.recv.states ∧ 0 < P.output.states ∧
        (cleveFaultyA seqXorScheme).IsPPT := by
  refine ⟨fun h => Nat.not_lt_zero 0 h.pos_states, rfl, ?_⟩
  obtain ⟨P, hP, hadv, hmach⟩ := exists_faultyControlProfile_of_isPPT (cleveFaultyA seqXorScheme)
    (isPPT_cleveFaultyA seqXorScheme isPPT_seqXorScheme) (cleveAdviceBound seqXorScheme) (by
      change Cslib.PolynomiallyBounded fun _ => 5
      fun_prop)
  obtain ⟨hs0, hs1, hs2, hs3⟩ := hmach.pos_states
  exact ⟨P, hP, hadv, hmach, hs0, hs1, hs2, hs3, hmach.isPPT hP⟩

/-- Concrete reference-`p` (`p = 1 / 4`), tighter `cleveAdviceBound` (`5`), fixed-`n = 0`
`Game.advantage ... (coin (1 / 4))` bound (`1 / 20`), and concrete `1 / 11`-bias refutation on
`seqXorScheme` (`1` round). -/
example :
    (∃ adv : AbortAdvice, (encAbortAdvice adv).length ≤ 5 ∧
      ((1 / 20 : ℝ) ≤
          (Cslib.Crypto.Game.advantage
            (seqXorScheme.corruptAGame ⟨cleveFaultyA seqXorScheme, adv⟩ 0)
            (coin ⟨1 / 4, by norm_num⟩) : ℝ) ∨
       (1 / 20 : ℝ) ≤
          (Cslib.Crypto.Game.advantage
            (seqXorScheme.corruptBGame ⟨cleveFaultyB seqXorScheme, adv⟩ 0)
            (coin ⟨1 / 4, by norm_num⟩) : ℝ))) ∧
      ¬ (∀ adv : AbortAdvice, (encAbortAdvice adv).length ≤ 5 →
          (Cslib.Crypto.Game.advantage
            (seqXorScheme.corruptAGame ⟨cleveFaultyA seqXorScheme, adv⟩ 0)
            (coin ⟨1 / 2, by norm_num⟩) : ℝ) ≤ 1 / 11 ∧
          (Cslib.Crypto.Game.advantage
            (seqXorScheme.corruptBGame ⟨cleveFaultyB seqXorScheme, adv⟩ 0)
            (coin ⟨1 / 2, by norm_num⟩) : ℝ) ≤ 1 / 11) := by
  have hagree : seqXorScheme.agreeProb 0 = 1 := seqXorScheme_honestRun_agree 0
  refine ⟨?_, ?_⟩
  · obtain ⟨adv, hlen, hbias⟩ :=
      cleve_twoParty_advantage_coin_lower_bound seqXorScheme 0 ⟨1 / 4, by norm_num⟩
    have hlen5 : (encAbortAdvice adv).length ≤ 5 := hlen.trans_eq rfl
    rw [hagree] at hbias
    dsimp only [seqXorScheme] at hbias
    norm_num at hbias
    exact ⟨adv, hlen5, hbias⟩
  · rintro hle
    obtain ⟨adv, hlen, hbias⟩ :=
      cleve_twoParty_advantage_coin_lower_bound seqXorScheme 0 ⟨1 / 2, by norm_num⟩
    have hval : (1 - 1 / 2 - |((⟨1 / 2, by norm_num⟩ : I) : ℝ) - 1 / 2|) /
        (4 * (1 : ℕ) + 1 : ℝ) = 1 / 10 := by norm_num
    rw [hagree] at hbias
    change (1 - 1 / 2 - |((⟨1 / 2, by norm_num⟩ : I) : ℝ) - 1 / 2|) /
        (4 * (1 : ℕ) + 1 : ℝ) ≤ _ ∨
      (1 - 1 / 2 - |((⟨1 / 2, by norm_num⟩ : I) : ℝ) - 1 / 2|) /
        (4 * (1 : ℕ) + 1 : ℝ) ≤ _ at hbias
    rw [hval] at hbias
    rcases hbias with h | h <;>
      linarith [(hle adv (hlen.trans_eq rfl)).1, (hle adv (hlen.trans_eq rfl)).2]

/-- Concrete `cleve_twoParty_rounds_lower_bound` contradiction at `δ = 1 / 101` and fixed-`n = 0`
finite-control impossibility (`cleve_twoParty_concrete_impossibility`) on `seqXorScheme`, tying
`(P_A, P_B)` directly to the refuted error surfaces at `p = 1 / 2` (`≤ 1 / 11`) and `p = 1 / 4`
(`≤ 1 / 21`). -/
example :
    (¬ (Cslib.Crypto.Game.IndistinguishableWithin seqXorScheme.corruptAGame
          (fun _ _ => uniformOfFintype Bool) WithinFaultyControl (fun _ _ => (1 / 101 : ℝ≥0)) ∧
        Cslib.Crypto.Game.IndistinguishableWithin seqXorScheme.corruptBGame
          (fun _ _ => uniformOfFintype Bool) WithinFaultyControl (fun _ _ => (1 / 101 : ℝ≥0)))) ∧
      (∃ P_A P_B : FaultyControlProfile, P_A.IsPolynomial ∧ P_B.IsPolynomial ∧
        (∀ εA εB : ℕ → FaultyControlProfile → ℝ≥0,
          max (εA 0 P_A : ℝ) (εB 0 P_B : ℝ) ≤ 1 / 11 →
          ¬ (Cslib.Crypto.Game.IndistinguishableWithin seqXorScheme.corruptAGame
                (fun _ _ => coin ⟨1 / 2, by norm_num⟩) WithinFaultyControl εA ∧
             Cslib.Crypto.Game.IndistinguishableWithin seqXorScheme.corruptBGame
                (fun _ _ => coin ⟨1 / 2, by norm_num⟩) WithinFaultyControl εB)) ∧
        (∀ εA εB : ℕ → FaultyControlProfile → ℝ≥0,
          max (εA 0 P_A : ℝ) (εB 0 P_B : ℝ) ≤ 1 / 21 →
          ¬ (Cslib.Crypto.Game.IndistinguishableWithin seqXorScheme.corruptAGame
                (fun _ _ => coin ⟨1 / 4, by norm_num⟩) WithinFaultyControl εA ∧
             Cslib.Crypto.Game.IndistinguishableWithin seqXorScheme.corruptBGame
                (fun _ _ => coin ⟨1 / 4, by norm_num⟩) WithinFaultyControl εB))) := by
  have hagree : seqXorScheme.agreeProb 0 = 1 := seqXorScheme_honestRun_agree 0
  refine ⟨?_, ?_⟩
  · rintro ⟨hA, hB⟩
    obtain ⟨_, _, _, _, _, _, hrounds⟩ :=
      cleve_twoParty_rounds_lower_bound seqXorScheme isPPT_seqXorScheme
    have hr := hrounds 0 isEpsConsistent_seqXorScheme hA hB (by norm_num)
    rw [max_self] at hr
    dsimp only [seqXorScheme] at hr
    norm_num at hr
  · obtain ⟨P_A, P_B, hPA, hPB, _, _, himp⟩ :=
      cleve_twoParty_concrete_impossibility seqXorScheme isPPT_seqXorScheme
    refine ⟨P_A, P_B, hPA, hPB, fun εA εB hle => himp 0 ⟨1 / 2, by norm_num⟩ εA εB ?_,
      fun εA εB hle => himp 0 ⟨1 / 4, by norm_num⟩ εA εB ?_⟩
    · rw [hagree]
      refine hle.trans_lt ?_
      change _ < (1 - 1 / 2 - |(1 / 2 : ℝ) - 1 / 2|) / (4 * (1 : ℕ) + 1)
      norm_num
    · rw [hagree]
      refine hle.trans_lt ?_
      change _ < (1 - 1 / 2 - |(1 / 4 : ℝ) - 1 / 2|) / (4 * (1 : ℕ) + 1)
      norm_num

/-- Positive `0`-round concrete `0`-error sufficient condition on `indepFairScheme`: proves
concrete `Game.IndistinguishableWithin` against a fair coin under `WithinFaultyControl`, exact
`agreeProb = 1 / 2`, and recovers `indepFairScheme.IsSecure` via `isSecure_of_controlWithin`. -/
example :
    Cslib.Crypto.Game.IndistinguishableWithin indepFairScheme.corruptAGame
        (fun _ _ => uniformOfFintype Bool) WithinFaultyControl (fun _ _ => 0) ∧
      Cslib.Crypto.Game.IndistinguishableWithin indepFairScheme.corruptBGame
        (fun _ _ => uniformOfFintype Bool) WithinFaultyControl (fun _ _ => 0) ∧
      indepFairScheme.agreeProb 0 = 1 / 2 ∧
      indepFairScheme.IsSecure := by
  let pHalf : I := ⟨1 / 2, by norm_num⟩
  have hcoin : ∀ n, (ProbComp.eval (indepFairScheme.partyA.init n)).map
      (indepFairScheme.partyA.output n) = coin pHalf := fun n => by
    have heq : (ProbComp.eval (indepFairScheme.partyA.init n)).map
        (indepFairScheme.partyA.output n) = uniformOfFintype Bool := by
      change PMF.map id (ProbComp.eval (ProbComp.uniform Bool)) = uniformOfFintype Bool
      rw [PMF.map_id, ProbComp.eval_uniform]
    rw [heq, coin_eq_uniformOfFintype (p := pHalf) rfl]
  obtain ⟨hA, hB, hagree⟩ := zero_rounds_indistinguishableWithin_of_honest_coin indepFairScheme
    pHalf (fun _ => rfl) hcoin hcoin WithinFaultyControl
  have hAu : Cslib.Crypto.Game.IndistinguishableWithin indepFairScheme.corruptAGame
      (fun _ _ => uniformOfFintype Bool) WithinFaultyControl (fun _ _ => 0) := by
    simpa [coin_eq_uniformOfFintype (p := pHalf) rfl] using hA
  have hBu : Cslib.Crypto.Game.IndistinguishableWithin indepFairScheme.corruptBGame
      (fun _ _ => uniformOfFintype Bool) WithinFaultyControl (fun _ _ => 0) := by
    simpa [coin_eq_uniformOfFintype (p := pHalf) rfl] using hB
  refine ⟨hAu, hBu, ?_, BitSelectionScheme.isSecure_of_controlWithin indepFairScheme hAu hBu
    fun _ _ => Cslib.Crypto.negligible_zero⟩
  rw [hagree 0]
  norm_num [pHalf]

/-- Zero-round biased coin-flip witness (`zeroBiasedOrScheme`, honest marginals `3 / 4`): verifies
`agreeProb 0 = 5 / 8` (`IsEpsConsistent (1 / 8)`), the centered independent-product identity
`1 / 8 = 2 * (1 / 4) * (1 / 4)`, simultaneous honest bias `1 / 4 ≥ 1 / 8` with length-`5`
non-adaptive advice `⟨false, 0, false⟩`, and fixed-`n = 0` impossibility tied to `(P_A, P_B)` at
`max (εA 0 P_A) (εB 0 P_B) ≤ 1 / 9`. -/
example :
    zeroBiasedOrScheme.IsPPT ∧
      zeroBiasedOrScheme.honestOutAProb 0 = 3 / 4 ∧
      zeroBiasedOrScheme.honestOutBProb 0 = 3 / 4 ∧
      zeroBiasedOrScheme.agreeProb 0 = 5 / 8 ∧
      zeroBiasedOrScheme.agreeProb 0 - 1 / 2 =
        2 * (zeroBiasedOrScheme.honestOutAProb 0 - 1 / 2) *
          (zeroBiasedOrScheme.honestOutBProb 0 - 1 / 2) ∧
      ((1 / 8 : ℝ) ≤
          (Cslib.Crypto.Game.advantage
            (zeroBiasedOrScheme.corruptAGame ⟨cleveFaultyA zeroBiasedOrScheme, ⟨false, 0, false⟩⟩ 0)
            (coin ⟨1 / 2, by norm_num⟩) : ℝ) ∧
       (1 / 8 : ℝ) ≤
          (Cslib.Crypto.Game.advantage
            (zeroBiasedOrScheme.corruptBGame ⟨cleveFaultyB zeroBiasedOrScheme, ⟨false, 0, false⟩⟩ 0)
            (coin ⟨1 / 2, by norm_num⟩) : ℝ)) ∧
      ∃ P_A P_B : FaultyControlProfile, P_A.IsPolynomial ∧ P_B.IsPolynomial ∧
        ∀ εA εB : ℕ → FaultyControlProfile → ℝ≥0,
          max (εA 0 P_A : ℝ) (εB 0 P_B : ℝ) ≤ 1 / 9 →
          ¬ (Cslib.Crypto.Game.IndistinguishableWithin zeroBiasedOrScheme.corruptAGame
                (fun _ _ => coin ⟨1 / 2, by norm_num⟩) WithinFaultyControl εA ∧
             Cslib.Crypto.Game.IndistinguishableWithin zeroBiasedOrScheme.corruptBGame
                (fun _ _ => coin ⟨1 / 2, by norm_num⟩) WithinFaultyControl εB) := by
  have hA : zeroBiasedOrScheme.honestOutAProb 0 = 3 / 4 := by
    rw [honestOutAProb_eq_of_rounds_eq_zero zeroBiasedOrScheme rfl]
    exact honestMarginal_zeroBiasedOrParty 0
  have hB : zeroBiasedOrScheme.honestOutBProb 0 = 3 / 4 := by
    rw [honestOutBProb_eq_of_rounds_eq_zero zeroBiasedOrScheme rfl]
    exact honestMarginal_zeroBiasedOrParty 0
  have hagree : zeroBiasedOrScheme.agreeProb 0 = 5 / 8 := by
    rw [agreeProb_eq_of_rounds_eq_zero zeroBiasedOrScheme rfl, hA, hB]
    norm_num
  have hcent : zeroBiasedOrScheme.agreeProb 0 - 1 / 2 =
      2 * (zeroBiasedOrScheme.honestOutAProb 0 - 1 / 2) *
        (zeroBiasedOrScheme.honestOutBProb 0 - 1 / 2) := by
    rw [hagree, hA, hB]
    norm_num
  obtain ⟨_, hbias⟩ :=
    biasAgainst_cleveFaulty_zero_rounds zeroBiasedOrScheme rfl ⟨1 / 2, by norm_num⟩
  rw [hagree] at hbias
  norm_num at hbias
  obtain ⟨P_A, P_B, hPA, hPB, _, _, himp⟩ :=
    cleve_twoParty_concrete_impossibility zeroBiasedOrScheme isPPT_zeroBiasedOrScheme
  refine ⟨isPPT_zeroBiasedOrScheme, hA, hB, hagree, hcent, hbias, P_A, P_B, hPA, hPB,
    fun εA εB hle => himp 0 ⟨1 / 2, by norm_num⟩ εA εB ?_⟩
  rw [hagree]
  refine hle.trans_lt ?_
  change _ < (5 / 8 - 1 / 2 - |(1 / 2 : ℝ) - 1 / 2|) / (4 * (0 : ℕ) + 1)
  norm_num

/-- Multiparty fixed-`n = 0` concrete finite-control impossibility (`(P_A, P_B)`-tied) and
reference-`p` bounds on `multiXor4Scheme` (`m = 4`, `t = 2`, `4` sequential steps): refutes
`(WithinFaultyControl, εA/εB)` whenever `max (εA 0 P_A) (εB 0 P_B) ≤ 1 / 35` against `coin (1 / 2)`
or `≤ 1 / 69` against `coin (1 / 4)` at `n = 0`. -/
example :
    let rep₀ : Fin 4 := ⟨0, by omega⟩
    let rep₁ : Fin 4 := ⟨2, by omega⟩
    let hrep₀ : halfSide 4 rep₀ = 0 := by decide
    let hrep₁ : halfSide 4 rep₁ = 1 := by decide
    let S2 := twoPartyOfMulti multiXor4Scheme (halfSide 4) rep₀ hrep₀ rep₁ hrep₁
    (multiXor4Scheme.agreeProb rep₀ rep₁ 0 = 1) ∧
      ∃ P_A P_B : FaultyControlProfile, P_A.IsPolynomial ∧ P_B.IsPolynomial ∧
        (∀ εA εB : ℕ → FaultyControlProfile → ℝ≥0,
          max (εA 0 P_A : ℝ) (εB 0 P_B : ℝ) ≤ 1 / 35 →
          ¬ (Cslib.Crypto.Game.IndistinguishableWithin S2.corruptAGame
                (fun _ _ => coin ⟨1 / 2, by norm_num⟩) WithinFaultyControl εA ∧
             Cslib.Crypto.Game.IndistinguishableWithin S2.corruptBGame
                (fun _ _ => coin ⟨1 / 2, by norm_num⟩) WithinFaultyControl εB)) ∧
        (∀ εA εB : ℕ → FaultyControlProfile → ℝ≥0,
          max (εA 0 P_A : ℝ) (εB 0 P_B : ℝ) ≤ 1 / 69 →
          ¬ (Cslib.Crypto.Game.IndistinguishableWithin S2.corruptAGame
                (fun _ _ => coin ⟨1 / 4, by norm_num⟩) WithinFaultyControl εA ∧
             Cslib.Crypto.Game.IndistinguishableWithin S2.corruptBGame
                (fun _ _ => coin ⟨1 / 4, by norm_num⟩) WithinFaultyControl εB)) := by
  intro rep₀ rep₁ hrep₀ hrep₁ S2
  have hagree : multiXor4Scheme.agreeProb rep₀ rep₁ 0 = 1 :=
    agreeProb_multiXor4Scheme 0 rep₀ rep₁
  obtain ⟨_, _, P_A, P_B, hPA, hPB, _, _, himp⟩ :=
    cleve_multiparty_two_t_concrete_impossibility (t := 2) (by omega) multiXor4Scheme
      isPPT_multiXor4Scheme
  have hm : multiXor4Scheme.rounds 0 * multiXor4Scheme.roundSteps.length = 4 := rfl
  refine ⟨hagree, P_A, P_B, hPA, hPB, fun εA εB hle => himp 0 ⟨1 / 2, by norm_num⟩ εA εB ?_,
    fun εA εB hle => himp 0 ⟨1 / 4, by norm_num⟩ εA εB ?_⟩
  · rw [hagree, hm]
    refine hle.trans_lt ?_
    change _ < (1 - 1 / 2 - |(1 / 2 : ℝ) - 1 / 2|) / (4 * (4 : ℕ) + 1)
    norm_num
  · rw [hagree, hm]
    refine hle.trans_lt ?_
    change _ < (1 - 1 / 2 - |(1 / 4 : ℝ) - 1 / 2|) / (4 * (4 : ℕ) + 1)
    norm_num

/-- Concrete multiparty partition `coin (1 / 4)` bound (`1 / 68`) and
`cleve_multiparty_steps_lower_bound` witness on `multiXor4Scheme` (`n = 0`, `4` sequential steps).
-/
example :
    let rep₀ : Fin 4 := ⟨0, by omega⟩
    let rep₁ : Fin 4 := ⟨2, by omega⟩
    let hrep₀ : halfSide 4 rep₀ = 0 := by decide
    let hrep₁ : halfSide 4 rep₁ = 1 := by decide
    let S2 := twoPartyOfMulti multiXor4Scheme (halfSide 4) rep₀ hrep₀ rep₁ hrep₁
    (∃ adv : AbortAdvice, (encAbortAdvice adv).length ≤ cleveAdviceBound S2 0 ∧
      ((1 / 68 : ℝ) ≤
          (Cslib.Crypto.Game.advantage
            (S2.corruptAGame ⟨cleveFaultyA S2, adv⟩ 0)
            (coin ⟨1 / 4, by norm_num⟩) : ℝ) ∨
       (1 / 68 : ℝ) ≤
          (Cslib.Crypto.Game.advantage
            (S2.corruptBGame ⟨cleveFaultyB S2, adv⟩ 0)
            (coin ⟨1 / 4, by norm_num⟩) : ℝ))) ∧
      ¬ (Cslib.Crypto.Game.IndistinguishableWithin S2.corruptAGame
            (fun _ _ => uniformOfFintype Bool) WithinFaultyControl (fun _ _ => (1 / 41 : ℝ≥0)) ∧
         Cslib.Crypto.Game.IndistinguishableWithin S2.corruptBGame
            (fun _ _ => uniformOfFintype Bool) WithinFaultyControl
            (fun _ _ => (1 / 41 : ℝ≥0))) := by
  intro rep₀ rep₁ hrep₀ hrep₁ S2
  refine ⟨?_, ?_⟩
  · obtain ⟨adv, hlen, hbias⟩ := cleve_multiparty_partition_coin_lower_bound multiXor4Scheme
      (halfSide 4) rep₀ hrep₀ rep₁ hrep₁ 0 ⟨1 / 4, by norm_num⟩
    have hm : multiXor4Scheme.rounds 0 * multiXor4Scheme.roundSteps.length = 4 := rfl
    have hval : (1 - 1 / 2 - |((⟨1 / 4, by norm_num⟩ : I) : ℝ) - 1 / 2|) /
        (4 * (4 : ℕ) + 1 : ℝ) = 1 / 68 := by norm_num
    rw [agreeProb_multiXor4Scheme 0 rep₀ rep₁, hm, hval] at hbias
    dsimp only [S2]
    exact ⟨adv, hlen, hbias⟩
  · rintro ⟨hA, hB⟩
    have hcons : multiXor4Scheme.IsEpsConsistent (1 / 2) := fun n i j => by
      have h := agreeProb_multiXor4Scheme n i j
      dsimp only [MultiBitSelectionScheme.agreeProb] at h
      rw [h]
      norm_num
    obtain ⟨_, _, _, _, _, _, hsteps⟩ :=
      cleve_multiparty_steps_lower_bound multiXor4Scheme isPPT_multiXor4Scheme (halfSide 4)
        rep₀ hrep₀ rep₁ hrep₁
    have hs := hsteps 0 hcons hA hB (by norm_num)
    have hm : multiXor4Scheme.rounds 0 * multiXor4Scheme.roundSteps.length = 4 := rfl
    rw [max_self, hm] at hs
    norm_num at hs

private noncomputable def indepFairMulti2 : MultiBitSelectionScheme 2 where
  rounds _ := 0
  roundSteps := []
  party _ := indepFairScheme.partyA

private theorem eval_coalitionInit_indepFairMulti2 (side : Fin 2 → Fin 2) (c : Fin 2)
    (rep : Fin 2) (hrep : side rep = c) (n : ℕ) :
    (ProbComp.eval ((coalitionParty indepFairMulti2 side c rep hrep).init n)).map
        ((coalitionParty indepFairMulti2 side c rep hrep).output n) =
      uniformOfFintype Bool := by
  fin_cases rep
  · have h0 : side 0 = c := hrep
    simp only [coalitionParty, indepFairMulti2, indepFairScheme, indepFairParty, coalitionInit,
      OracleComp.pi_succ, OracleComp.pi_zero, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure, h0, PMF.map_bind, PMF.pure_map]
    split_ifs <;>
      simp [PMF.bind_const, ProbComp.eval_uniform, Function.comp_def, PMF.bind_pure]
  · have h1 : side (Fin.succ 0) = c := hrep
    simp only [coalitionParty, indepFairMulti2, indepFairScheme, indepFairParty, coalitionInit,
      OracleComp.pi_succ, OracleComp.pi_zero, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure, h1, PMF.map_bind, PMF.pure_map]
    split_ifs <;>
      simp [PMF.bind_const, ProbComp.eval_uniform, Function.comp_def, PMF.bind_pure]

private theorem indepFairMulti2_zero_rounds_within (side : Fin 2 → Fin 2)
    (rep₀ : Fin 2) (hrep₀ : side rep₀ = 0) (rep₁ : Fin 2) (hrep₁ : side rep₁ = 1) :
    let S := twoPartyOfMulti indepFairMulti2 side rep₀ hrep₀ rep₁ hrep₁
    Cslib.Crypto.Game.IndistinguishableWithin S.corruptAGame
        (fun _ _ => uniformOfFintype Bool) WithinFaultyControl (fun _ _ => 0) ∧
      Cslib.Crypto.Game.IndistinguishableWithin S.corruptBGame
        (fun _ _ => uniformOfFintype Bool) WithinFaultyControl (fun _ _ => 0) := by
  let pHalf : I := ⟨1 / 2, by norm_num⟩
  obtain ⟨hA, hB, _⟩ := zero_rounds_indistinguishableWithin_of_honest_coin
    (twoPartyOfMulti indepFairMulti2 side rep₀ hrep₀ rep₁ hrep₁) pHalf
    (fun _ => rfl)
    (fun n => by
      dsimp only [twoPartyOfMulti]
      rw [eval_coalitionInit_indepFairMulti2 side 0 rep₀ hrep₀ n]
      exact (coin_eq_uniformOfFintype (p := pHalf) rfl).symm)
    (fun n => by
      dsimp only [twoPartyOfMulti]
      rw [eval_coalitionInit_indepFairMulti2 side 1 rep₁ hrep₁ n]
      exact (coin_eq_uniformOfFintype (p := pHalf) rfl).symm)
    WithinFaultyControl
  exact ⟨by simpa only [coin_eq_uniformOfFintype (p := pHalf) rfl] using hA,
    by simpa only [coin_eq_uniformOfFintype (p := pHalf) rfl] using hB⟩

/-- Positive `0`-round multiparty coalition-security recovery on `indepFairMulti2`. -/
example : indepFairMulti2.IsCoalitionSecure 1 :=
  MultiBitSelectionScheme.isCoalitionSecure_of_controlWithin indepFairMulti2
    (fun side rep₀ hrep₀ rep₁ hrep₁ _ =>
      (indepFairMulti2_zero_rounds_within side rep₀ hrep₀ rep₁ hrep₁).1)
    (fun side rep₀ hrep₀ rep₁ hrep₁ _ =>
      (indepFairMulti2_zero_rounds_within side rep₀ hrep₀ rep₁ hrep₁).2)
    (fun _ _ => Cslib.Crypto.negligible_zero)

end ConcreteCleveWitnesses

section ConcreteMultipartyWitnesses

open scoped ENNReal NNReal

/-- Concrete `Game.advantage` and `Game.IndistinguishableWithin` witnesses on `seqXor4Protocol` and
`seqXor3Protocol`, exercising `mpc_cleve_partition_advantage_lower_bound`,
`mpc_cleve_half_corrupt_not_indistinguishableWithin`, and `WithinCoalitionStep`. -/
example :
    let hrep₀ : halfSide 4 0 = 0 := by decide
    let hrep₁ : halfSide 4 2 = 1 := by decide
    (∀ n : ℕ, ∃ s : AbortStrategy seqXor4Schedule.length,
      (1 / 18 : ℝ) ≤ Cslib.Crypto.Game.advantage
        (failStopPartitionGame seqXor4Protocol seqXor4Quit (halfSide 4) 0 hrep₀ 2 hrep₁ s n)
        (uniformOfFintype Bool)) ∧
      (WithinCoalitionStep (halfSide 3) 0 (2, 3)
          (AbortStrategy.abortInitial 0 : AbortStrategy seqXor3Schedule.length) ∧
        ¬ Cslib.Crypto.Game.IndistinguishableWithin
          (failStopPartitionGame seqXor3Protocol seqXor3Quit (halfSide 3) ⟨0, by decide⟩
            (by decide) ⟨2, by decide⟩ (by decide))
          (fun _ _ => uniformOfFintype Bool) (WithinCoalitionStep (halfSide 3))
          (fun _ _ => (1 / 15 : ℝ≥0))) := by
  intro hrep₀ hrep₁
  refine ⟨fun n => ?_, ?_, ?_⟩
  · rcases mpc_cleve_partition_advantage_lower_bound seqXor4Protocol seqXor4Quit (halfSide 4)
        0 hrep₀ 2 hrep₁ (uniformOfFintype Bool) n with ⟨s, hs⟩
    have hdis : (((seqXor4Protocol.evalWith noOracleWorld (fun _ => ())).map
        fun res => decide (res.2 0 ≠ res.2 2)) true).toReal = 0 := by
      simpa using eval_map_const_of_det seqXor4Protocol (fun out => decide (out 0 ≠ out 2)) false
        fun _ => decide_eq_false (not_not.mpr rfl)
    rw [hdis, Cslib.Crypto.Game.coe_succProbability,
      Cslib.Probability.PMF.uniformOfFintype_bool_apply_toReal] at hs
    refine ⟨s, le_trans ?_ hs⟩
    norm_num [seqXor4Schedule]
  · refine ⟨?_, le_rfl⟩
    have hcard : (Finset.univ.filter fun i : Fin 3 => halfSide 3 i == 0).card = 2 := by decide
    simpa [WithinCoalitionStep, AbortStrategy.corruptCoalition] using hcard.le
  · refine mpc_cleve_half_corrupt_not_indistinguishableWithin (by decide : 2 ≤ 3)
      seqXor3Protocol seqXor3Quit (uniformOfFintype Bool) 0 3 le_rfl ?_
    have hdis : (((seqXor3Protocol.evalWith noOracleWorld (fun _ => ())).map
        fun res => decide (res.2 ⟨0, by decide⟩ ≠ res.2 ⟨(3 + 1) / 2, by decide⟩))
        true).toReal = 0 := by
      simpa using eval_map_const_of_det seqXor3Protocol
        (fun out => decide (out ⟨0, by decide⟩ ≠ out ⟨(3 + 1) / 2, by decide⟩)) false
        fun _ => decide_eq_false (not_not.mpr rfl)
    dsimp only
    rw [hdis, Cslib.Crypto.Game.coe_succProbability,
      Cslib.Probability.PMF.uniformOfFintype_bool_apply_toReal]
    norm_num [seqXor3Schedule]

/-- Concrete step-budget lower bounds (`mpc_cleve_half_corrupt_steps_lower_bound` and
`mpc_cleve_half_steps_lower_bound_fair`): any `3`-party protocol achieving `1 / 14`-fairness against
`⌈3 / 2⌉ = 2` corruptions with `100%` honest agreement (`hagree` between `0` and `2`) must run at
least `3` message rounds. -/
example {sc : Schedule 3 noOracleSpec} {Coins : Fin 3 → Type}
    (proto : Protocol 3 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool)) (q : QuitMsgs sc)
    (hagree : ∀ coins, protocolOutDet proto (fun _ => ()) coins ⟨0, by decide⟩ =
      protocolOutDet proto (fun _ => ()) coins ⟨2, by decide⟩)
    (hsec :
      let rep₀ : Fin 3 := ⟨0, by decide⟩
      let rep₁ : Fin 3 := ⟨(3 + 1) / 2, by decide⟩
      let hrep₀ : halfSide 3 rep₀ = 0 := by decide
      let hrep₁ : halfSide 3 rep₁ = 1 := by decide
      Cslib.Crypto.Game.IndistinguishableWithin
        (failStopPartitionGame proto q (halfSide 3) rep₀ hrep₀ rep₁ hrep₁)
        (fun _ _ => uniformOfFintype Bool) (WithinCoalitionStep (halfSide 3))
        (fun _ _ => (1 / 14 : ℝ≥0))) :
    1 ≤ (1 / 14 : ℝ) * (4 * sc.length + 2) ∧ (3 : ℝ) ≤ sc.length := by
  have hsteps := mpc_cleve_half_corrupt_steps_lower_bound (by decide : 2 ≤ 3) proto q
    (uniformOfFintype Bool) 0 sc.length le_rfl hsec
  have hfair := mpc_cleve_half_steps_lower_bound_fair (by decide : 2 ≤ 3) proto q
    (ε := fun _ _ => (1 / 14 : ℝ≥0)) 0 sc.length le_rfl (by norm_num) hsec
  have hdis : (((proto.evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 ⟨0, by decide⟩ ≠ res.2 ⟨(3 + 1) / 2, by decide⟩))
      true).toReal = 0 := by
    simpa using eval_map_const_of_det proto
      (fun out => decide (out ⟨0, by decide⟩ ≠ out ⟨(3 + 1) / 2, by decide⟩)) false
      fun coins => decide_eq_false (not_not.mpr (hagree coins))
  have hag : (((proto.evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 ⟨0, by decide⟩ = res.2 ⟨(3 + 1) / 2, by decide⟩))
      true).toReal = 1 :=
    eval_agree_one proto ⟨0, by decide⟩ ⟨(3 + 1) / 2, by decide⟩ hagree
  dsimp only at hsteps hfair
  rw [hdis, Cslib.Crypto.Game.coe_succProbability,
    Cslib.Probability.PMF.uniformOfFintype_bool_apply_toReal] at hsteps
  rw [hag] at hfair
  norm_num at hsteps hfair ⊢
  exact ⟨hsteps, hfair⟩

/-- Zero-round concrete witness (`zeroRound_indistinguishableWithin_of_honest_coin`,
`zeroRound_agree_bias_le`, `zeroRoundFairProtocol`, `zeroRoundConstProtocol`,
`zeroRound_sharp_witnesses`): evaluates `m = 3` honest marginals via `ProbComp.eval_pi_eq_piFin`
and `PMF.piFin_map_eval`, and checks the `r = 0` `agree = 1 / 2` vs `agree = 1` witnesses and
bias bound. -/
example (corrupt : Fin 3 → Bool) (i : Fin 3) :
    Cslib.Crypto.Game.IndistinguishableWithin
        (failStopQuitGame (zeroRoundFairProtocol 3) () corrupt i)
        (fun _ _ => uniformOfFintype Bool) (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      ((((zeroRoundFairProtocol 3).evalWith noOracleWorld (fun _ => ())).map
        fun res => decide (res.2 ⟨0, by decide⟩ = res.2 ⟨1, by decide⟩)) true).toReal = 1 / 2 ∧
      ((((zeroRoundConstProtocol 3 true).evalWith noOracleWorld (fun _ => ())).map
        fun res => decide (res.2 ⟨0, by decide⟩ = res.2 ⟨1, by decide⟩)) true).toReal = 1 ∧
      (1 / 2 : ℝ) ≤ Cslib.Crypto.Game.guessingAdvantage
        (((zeroRoundConstProtocol 3 true).evalWith noOracleWorld (fun _ => ())).map
          fun res => res.2 ⟨0, by decide⟩) := by
  have hunif : ∀ p : Fin 3,
      ((zeroRoundFairProtocol 3).evalWith noOracleWorld (fun _ => ())).map (fun res => res.2 p) =
        uniformOfFintype Bool := fun p => by
    rw [protocol_evalWith_noOracle_eq, PMF.map_comp]
    change (ProbComp.eval (OracleComp.pi (zeroRoundFairProtocol 3).sampleCoins)).map
        (fun c => c p) = uniformOfFintype Bool
    rw [ProbComp.eval_pi_eq_piFin, Cslib.Probability.PMF.piFin_map_eval]
    simp [zeroRoundFairProtocol, ProbComp.eval_uniform]
  have hw := zeroRound_sharp_witnesses (by decide : 2 ≤ 3) true
  have hbias := (zeroRound_agree_bias_le (zeroRoundConstProtocol 3 true)
    (by decide : (⟨0, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩)).1
  rw [hw.2.2.2.1] at hbias
  norm_num at hbias
  exact ⟨(zeroRound_indistinguishableWithin_of_honest_coin (zeroRoundFairProtocol 3) ()
    hunif).2.1 corrupt i, hw.2.2.1, hw.2.2.2.1, hbias⟩

/-- Exact `t = 1 < 3 / 2` vs. `t = 2 = ⌈3 / 2⌉` separation witness on `fairCoin3Protocol`,
exercising `fairCoin3Schedule`, `fairCoin3Quit`, `fairCoin3Protocol_agree_quit`,
`fairCoin3Protocol_fair_quit`, `fairCoin3Protocol_fair_le_one_abortStrategy`, and
`fairCoin3Protocol_dishonest_majority_not_indistinguishableWithin` at concrete instances (`t = 2`
quit fairness, `.condAbort ⟨4, _⟩ false`, and `1 / 51 < 1 / 50`). -/
example :
    let hrep₀ : halfSide 3 ⟨0, by decide⟩ = 0 := by decide
    let hrep₁ : halfSide 3 ⟨2, by decide⟩ = 1 := by decide
    fairCoin3Schedule.length = 12 ∧
      (∀ (quitFrom : ℕ) (coins : Fin 3 → Bool × Bool),
        protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k == (1 : Fin 3))
          quitFrom coins 0 =
        protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k == (1 : Fin 3))
          quitFrom coins 2) ∧
      (∀ quitFrom n,
        failStopQuitGame fairCoin3Protocol fairCoin3Quit (fun k => k != (0 : Fin 3)) 0
          quitFrom n = uniformOfFintype Bool) ∧
      failStopPartitionGame fairCoin3Protocol fairCoin3Quit (halfSide 3) ⟨0, by decide⟩
          hrep₀ ⟨2, by decide⟩ hrep₁ (AbortStrategy.condAbort ⟨4, by decide⟩ false) 0 =
          uniformOfFintype Bool ∧
      ¬ Cslib.Crypto.Game.IndistinguishableWithin
          (failStopPartitionGame fairCoin3Protocol fairCoin3Quit (halfSide 3) ⟨0, by decide⟩
            hrep₀ ⟨2, by decide⟩ hrep₁)
          (fun _ _ => uniformOfFintype Bool) (WithinCoalitionStep (halfSide 3))
          (fun _ _ => (1 / 51 : ℝ≥0)) := by
  intro hrep₀ hrep₁
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro quitFrom coins
    exact fairCoin3Protocol_agree_quit (fun k => k == (1 : Fin 3)) quitFrom coins
      (by decide) (by decide)
  · exact (fairCoin3Protocol_fair_quit (fun k => k != (0 : Fin 3)) (0 : Fin 3)).1
  · have hfs := fairCoin3Protocol_fair_le_one_abortStrategy (halfSide 3) ⟨0, by decide⟩ hrep₀
      ⟨2, by decide⟩ hrep₁
    refine hfs.1 (AbortStrategy.condAbort ⟨4, by decide⟩ false) ?_ 0
    dsimp only [AbortStrategy.corruptCoalition, fairCoin3Schedule]
    decide
  · exact fairCoin3Protocol_dishonest_majority_not_indistinguishableWithin
      (ε := fun _ _ => (1 / 51 : ℝ≥0)) 0 12 le_rfl (by norm_num)

end ConcreteMultipartyWitnesses

end CslibFrontierTests.Crypto.MPCCleveLowerBound
