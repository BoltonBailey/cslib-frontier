/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Advantage.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Composition.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.OTPrecomputation.Family
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Crypto.Protocols.MPC.RandomOTConcrete
import CslibFrontier.Crypto.Protocols.MPC.WorldPerturbation
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Security, World Perturbation, Composition, and Breaks for OT Precomputation

This module establishes the concrete-security theory, world-perturbation stability with exact
sharpness, hybrid composition, biased-world family bound, and protocol/correlation failure
separations for `OTPrecomputation`:

1. **Schedule budget, output error, and online-view unpredictability:**
   * `isCostBounded_otPrecompProtocol_run` and `isQueryBounded_run_otPrecompProtocol`:
     `otPrecompProtocol` executes `1` `randomOTSpec` oracle call, draws `0` private coins
     (`isCostBounded_otPrecompProtocol_run`), and closes against `randomOTWorld` within `2` uniform
     samples (reusing `evalWith_otPrecompProtocol_of_world` from `OTPrecomputation`).
   * `otPrecompOutputErrorGame` and `otPrecompOutputError_succWithin_of_oracleCloseTo`: exact `0`
     output error in `randomOTWorld` and `≤ δ n` output error in any `δ n`-`CloseTo` world.
   * `otPrecompChoiceGuess_succWithin`, `otPrecompChoiceCoordGuess_succWithin`, and
     `otPrecompPayloadCoordGuess_succWithin`: exact `2 ^ (-k n)`, `1 / 2`, and `(|R n|)⁻¹`
     `Game.SuccWithin` unpredictability bounds given the *full online protocol views* (extending
     `RandomOTConcrete` from offline oracle answers to online `d`, `u` transcripts).
2. **World perturbation, biased-choice Random-OT, and exact `1 * δ` sharpness:**
   * `otPrecomp_indistinguishableWithin_of_oracleCloseTo` and
     `otPrecomp_inputIndistinguishableWithin`: `δ n` security under any `δ n`-close world and
     `0`-error input privacy in `randomOTWorld`.
   * `biasedChoiceRandomOTWorld`: biased-choice Random-OT drawing coordinate `j₀`'s choice bit
     `b j₀` as `decide (idx.val < a)` from `Fin b` (probability `min a b / b` of `true`), `CloseTo`
     upper bound `|min a b / b - 1 / 2|` matching the tight advantage
     `advantage_otPrecomp_biasedChoice_eq` against `otPrecompChoiceMaskDistinguisher`, while
     preserving exact `0` output error (`otPrecompOutputError_succWithin_biasedChoice`).
3. **Hybrid composition and Random-OT / Chosen-OT equivalence (`Composition.Concrete`):**
   * `otPrecomp_compose_indistinguishableWithin_of_statistical`: `0`-loss composition over
     statistical Random-OT subprotocols.
   * `batchOTToRandomOTProtocol`, `batchOTToRandomOTSim`, and
     `perfectSemiHonestPrivate_batchOTToRandomOT`: exact converse reduction realizing
     `randomOTWorld` from `1` call to `batchOTWorld`, plus composed roundtrip stability under noisy
     `batchOTWorld` (`otPrecompViaBatchOT_indistinguishableWithin_of_oracleCloseTo`).
4. **Biased Random-OT `ProtocolFamily.SemiHonestWithin` bound (`OTPrecomputation.Family`):**
   * `otPrecompFamily_biasedChoice_semiHonestWithin`: combines `isPPT_otPrecompSim` (over
     `BitString (w n)`, from `OTPrecomputation.Family`) with
     `otPrecomp_indistinguishableWithin_biasedChoice` to yield exact
     `|min (a n) (b n) / b n - 1 / 2|` static semi-honest security over
     `biasedChoiceRandomOTWorld`.
5. **Concrete protocol and correlation breaks (`Game.IndistinguishableWithin` / `SuccWithin`):**
   * `otPrecompNoChoiceMaskProtocol` (`d = c`): universal `{0}` simulator impossibility strictly
     below `1 - ((2 : ℝ) ^ k n)⁻¹`.
   * `samePadRandomOTWorld` (`r j false = r j true`): universal `{1}` simulator impossibility
     strictly below `1 - ((Fintype.card (R n) : ℝ) ^ k n)⁻¹`.
   * `fixedChoiceRandomOTWorld` (`b = b₀`): universal `{0}` simulator impossibility strictly below
     `1 - ((2 : ℝ) ^ k n)⁻¹`.
   * `otPrecompNoSwapProtocol` (`u j bit = m j bit + r j bit`): correctness failure at coordinate
     `j₀` with probability at least `(1 - (Fintype.card (R n) : ℝ)⁻¹) / 2`.
   * `shiftedPadRandomOTWorld` (`rb j = Δ j + r j (b j)`): probability-`1` correctness collapse
     whenever `Δ n j₀ ≠ 0`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.otPrecompOutputErrorGame`,
  `Cslib.Crypto.Protocols.MPC.otPrecompChoiceGuessGame`,
  `Cslib.Crypto.Protocols.MPC.otPrecompChoiceCoordGuessGame`,
  `Cslib.Crypto.Protocols.MPC.otPrecompPayloadCoordGuessGame`: online output-correctness and
  full-view unpredictability games.
* `Cslib.Crypto.Protocols.MPC.biasedChoiceRandomOTWorld`,
  `Cslib.Crypto.Protocols.MPC.otPrecompChoiceMaskDistinguisher`: biased-choice Random-OT world and
  tight `{0}` distinguisher.
* `Cslib.Crypto.Protocols.MPC.batchOTToRandomOTProtocol`,
  `Cslib.Crypto.Protocols.MPC.batchOTToRandomOTSim`: chosen-OT-to-Random-OT converse protocol and
  4-coalition simulator.
* `Cslib.Crypto.Protocols.MPC.otPrecompNoChoiceMaskProtocol`,
  `Cslib.Crypto.Protocols.MPC.samePadRandomOTWorld`,
  `Cslib.Crypto.Protocols.MPC.fixedChoiceRandomOTWorld`,
  `Cslib.Crypto.Protocols.MPC.otPrecompNoSwapProtocol`,
  `Cslib.Crypto.Protocols.MPC.shiftedPadRandomOTWorld`: broken protocols and compromised Random-OT
  worlds.

## Main results

* `Cslib.Crypto.Protocols.MPC.isCostBounded_otPrecompProtocol_run`,
  `Cslib.Crypto.Protocols.MPC.isQueryBounded_run_otPrecompProtocol`,
  `Cslib.Crypto.Protocols.MPC.otPrecompOutputError_succWithin_of_oracleCloseTo`,
  `Cslib.Crypto.Protocols.MPC.otPrecompChoiceGuess_succWithin`,
  `Cslib.Crypto.Protocols.MPC.otPrecompChoiceCoordGuess_succWithin`,
  `Cslib.Crypto.Protocols.MPC.otPrecompPayloadCoordGuess_succWithin`.
* `Cslib.Crypto.Protocols.MPC.otPrecomp_indistinguishableWithin_of_oracleCloseTo`,
  `Cslib.Crypto.Protocols.MPC.otPrecomp_inputIndistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.closeTo_randomOTWorld_biasedChoice`,
  `Cslib.Crypto.Protocols.MPC.otPrecomp_indistinguishableWithin_biasedChoice`,
  `Cslib.Crypto.Protocols.MPC.otPrecompOutputError_succWithin_biasedChoice`,
  `Cslib.Crypto.Protocols.MPC.advantage_otPrecomp_biasedChoice_eq`.
* `Cslib.Crypto.Protocols.MPC.otPrecomp_compose_indistinguishableWithin_of_statistical`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_batchOTToRandomOT`,
  `Cslib.Crypto.Protocols.MPC.otPrecompViaBatchOT_indistinguishableWithin_of_oracleCloseTo`.
* `Cslib.Crypto.Protocols.MPC.otPrecompFamily_biasedChoice_semiHonestWithin`.
* `Cslib.Crypto.Protocols.MPC.not_otPrecompNoChoiceMask_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.not_otPrecomp_samePad_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.not_otPrecomp_fixedChoice_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.succProbability_otPrecompNoSwapOutputError_ge`,
  `Cslib.Crypto.Protocols.MPC.not_otPrecompNoSwap_outputError_succWithin_of_lt`,
  `Cslib.Crypto.Protocols.MPC.succProbability_otPrecomp_shiftedPad_outputError_eq_one`,
  `Cslib.Crypto.Protocols.MPC.not_otPrecomp_shiftedPad_outputError_succWithin_of_lt`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC.Composition Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Schedule budget, output correctness, and online-view unpredictability -/

section Core

/-- `otPrecompSchedule k R` performs exactly one offline oracle round (`randomOTSpec k R`). -/
@[simp] theorem oracleRounds_otPrecompSchedule (k : ℕ) (R : Type) :
    (otPrecompSchedule k R).oracleRounds = 1 := rfl

/-- `otPrecompProtocol k R` incurs `0` private-coin samples and `cost ()` oracle cost on every
input `x`. -/
theorem isCostBounded_otPrecompProtocol_run (k : ℕ) (R : Type) [AddGroup R]
    (coinCost : ℕ → ℕ) (cost : Unit → ℕ)
    (x : (i : Fin 2) → (batchOTSpec k R).Query () i) :
    OracleComp.IsCostBounded (Sum.elim coinCost fun r => cost r.1)
      ((otPrecompProtocol k R).run x) (cost ()) := by
  have h := (otPrecompProtocol k R).isCostBounded_run coinCost
    (fun i => by
      rw [otPrecompProtocol_sampleCoins]
      exact .pure _ 0) x cost
  simpa only [Schedule.oracleCost, otPrecompSchedule, List.foldl_cons, List.foldl_nil,
    MulZeroClass.mul_zero, zero_add, add_zero] using h

/-- Closing `(otPrecompProtocol k R).run x` against `randomOTWorld k R` uses at most `2`
uniform-sampling draws (coming solely from the single offline `randomOTWorld` query). -/
theorem isQueryBounded_run_otPrecompProtocol (k : ℕ) (R : Type) [AddGroup R]
    [Fintype R] (x : (i : Fin 2) → (batchOTSpec k R).Query () i) :
    (ProbOracleComp.run ((otPrecompProtocol k R).run x)
      fun r => randomOTWorld k R r.1 r.2).IsQueryBounded 2 := by
  have : Nonempty R := ⟨0⟩
  exact isQueryBounded_run_randomOTWorld
    (isCostBounded_otPrecompProtocol_run k R (fun _ => 1) (fun _ => 0) x)
    (isCostBounded_otPrecompProtocol_run k R (fun _ => 0) (fun _ => 1) x)

/-- Output-correctness failure game for `otPrecompProtocol`: succeeds iff the protocol outputs
differ from `batchOTAnswer (x n)`. -/
@[expose] noncomputable def otPrecompOutputErrorGame (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, AddGroup (R n)]
    (W : ∀ n, MultiOracleWorld (randomOTSpec (k n) (R n)))
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (_adv : Unit) (n : ℕ) : Game :=
  open scoped Classical in
  ((otPrecompProtocol (k n) (R n)).evalWith (W n) (x n)).map fun res =>
    decide (res.2 ≠ batchOTAnswer (x n))

/-- In the ideal `randomOTWorld`, `otPrecompOutputErrorGame` succeeds with probability `0`. -/
theorem succProbability_otPrecompOutputErrorGame_ideal (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (adv : Unit) (n : ℕ) :
    Game.succProbability (otPrecompOutputErrorGame k R
      (fun m => randomOTWorld (k m) (R m)) x adv n) = 0 := by
  rw [Game.succProbability_eq_zero_iff, otPrecompOutputErrorGame, Probability.PMF.map_eq_pure_iff]
  intro res hres
  rw [decide_eq_false_iff_not, not_not]
  exact output_otPrecompProtocol_of_mem_support (k n) (R n) (x n) hres

/-- **Perturbed-world output-correctness bound (`Game.SuccWithin`)**: if `W n` is `δ n`-`CloseTo`
`randomOTWorld (k n) (R n)` on every query, `otPrecompOutputErrorGame` errs with probability at
most `δ n` (since `oracleRounds = 1`). -/
theorem otPrecompOutputError_succWithin_of_oracleCloseTo {Resource : Type*} (k : ℕ → ℕ)
    (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (W : ∀ n, MultiOracleWorld (randomOTSpec (k n) (R n)))
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i) (δ : ℕ → ℝ≥0)
    (hclose : ∀ n op q, CloseTo (ProbComp.eval (randomOTWorld (k n) (R n) op q))
      (ProbComp.eval (W n op q)) (δ n : ℝ≥0∞))
    (Within : ℕ → Resource → Unit → Prop) :
    Game.SuccWithin (otPrecompOutputErrorGame k R W x) Within (fun n _ => δ n) := by
  intro n _ adv _
  have hgame : CloseTo
      (otPrecompOutputErrorGame k R (fun m => randomOTWorld (k m) (R m)) x adv n)
      (otPrecompOutputErrorGame k R W x adv n) (δ n : ℝ≥0∞) := by
    open scoped Classical in
    exact ((closeTo_evalWith_of_oracle (otPrecompProtocol (k n) (R n))
      (randomOTWorld (k n) (R n)) (W n) (δ n) (hclose n) (x n)).mono
      (by simp [oracleRounds_otPrecompSchedule])).map fun res =>
        decide (res.2 ≠ batchOTAnswer (x n))
  have hadv := Game.closeTo_iff_advantage_le.mp hgame
  rwa [Game.succProbability_eq_zero_iff.mp
    (succProbability_otPrecompOutputErrorGame_ideal k R x adv n), Game.advantage_pure_false_left]
    at hadv

/-- Online-view choice guessing game against a corrupted sender (`{0}`): receiver draws a uniform
`Fin (k n) → Bool` choice string `c`, and the adversary `A n` receives party `0`'s full online
`PartyView` (`m, (), (r, d, ())`) and attempts to output `c`. -/
@[expose] noncomputable def otPrecompChoiceGuessGame (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, AddGroup (R n)] (m : ∀ n, Fin (k n) → Bool → R n)
    (W : ∀ n, MultiOracleWorld (randomOTSpec (k n) (R n)))
    (A : ∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
      (otPrecompSchedule (k n) (R n)) 0 → ProbComp (Fin (k n) → Bool))
    (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (k n) → Bool)).bind fun c =>
    ((otPrecompProtocol (k n) (R n)).evalWith (W n)
      (Fin.cases (m n) (fun _ => c))).bind fun res =>
      (ProbComp.eval (A n (res.1 0))).map fun c' => decide (c' = c)

/-- Single-coordinate online-view choice guessing game against a corrupted sender (`{0}`). -/
@[expose] noncomputable def otPrecompChoiceCoordGuessGame (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, AddGroup (R n)] (m : ∀ n, Fin (k n) → Bool → R n)
    (W : ∀ n, MultiOracleWorld (randomOTSpec (k n) (R n))) (j : ∀ n, Fin (k n))
    (A : ∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
      (otPrecompSchedule (k n) (R n)) 0 → ProbComp Bool)
    (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (k n) → Bool)).bind fun c =>
    ((otPrecompProtocol (k n) (R n)).evalWith (W n)
      (Fin.cases (m n) (fun _ => c))).bind fun res =>
      (ProbComp.eval (A n (res.1 0))).map fun b' => decide (b' = c (j n))

private theorem evalWith_otPrecompProtocol_bind_view {k : ℕ} {R α : Type} [AddGroup R]
    [Fintype R] (i : Fin 2) (x : (j : Fin 2) → (batchOTSpec k R).Query () j)
    (f : PartyView ((batchOTSpec k R).Query ()) (fun _ => Unit) (otPrecompSchedule k R) i →
      PMF α) :
    ((otPrecompProtocol k R).evalWith (randomOTWorld k R) x).bind (fun res => f (res.1 i)) =
      (ProbComp.eval (otPrecompSim k R {i} (({i} : Finset (Fin 2)).restrict x)
        (({i} : Finset (Fin 2)).restrict (batchOTAnswer x)))).bind fun v =>
          f (v ⟨i, Finset.mem_singleton_self i⟩) := by
  have hreal : ((otPrecompProtocol k R).evalWith (randomOTWorld k R) x).bind
        (fun res => f (res.1 i)) =
      ((otPrecompProtocol k R).realJoint (randomOTWorld k R) {i} x).bind
        fun res => f (res.1 ⟨i, Finset.mem_singleton_self i⟩) := by
    dsimp only [Protocol.realJoint]
    rw [PMF.bind_map]
    rfl
  rw [hreal, ← perfectSemiHonestPrivate_otPrecomp k R {i} x, eval_idealJoint]
  simp [batchOTFunctionality, Functionality.ofDeterministic, pmf_norm]

private theorem succProbability_uniformChoice_senderOnline {k : ℕ} {R β : Type}
    [AddGroup R] [Fintype R] [Fintype β] [Nonempty β] [DecidableEq β]
    (m : Fin k → Bool → R) (proj : (Fin k → Bool) → β)
    (hproj : PMF.map proj (PMF.uniformOfFintype (Fin k → Bool)) = PMF.uniformOfFintype β)
    (A : PartyView ((batchOTSpec k R).Query ()) (fun _ => Unit)
      (otPrecompSchedule k R) 0 → ProbComp β) :
    Game.succProbability ((PMF.uniformOfFintype (Fin k → Bool)).bind fun c =>
      ((otPrecompProtocol k R).evalWith (randomOTWorld k R) (Fin.cases m fun _ => c)).bind
        fun res => (ProbComp.eval (A (res.1 0))).map fun b' => decide (b' = proj c)) =
      (Fintype.card β : ℝ≥0)⁻¹ := by
  have h1 :
      ((PMF.uniformOfFintype (Fin k → Bool)).bind fun c =>
        ((otPrecompProtocol k R).evalWith (randomOTWorld k R) (Fin.cases m fun _ => c)).bind
          fun res => (ProbComp.eval (A (res.1 0))).map fun b' => decide (b' = proj c)) =
      (PMF.uniformOfFintype (Fin k → Bool → R)).bind fun r =>
        (PMF.uniformOfFintype (Fin k → Bool)).bind fun d =>
          (PMF.uniformOfFintype β).bind fun bit =>
            (ProbComp.eval (A (otPrecompView0 m r d))).map fun b' => decide (b' = bit) := by
    trans (PMF.uniformOfFintype (Fin k → Bool)).bind fun c =>
        (PMF.uniformOfFintype (Fin k → Bool → R)).bind fun r =>
          (PMF.uniformOfFintype (Fin k → Bool)).bind fun d =>
            (ProbComp.eval (A (otPrecompView0 m r d))).map fun b' => decide (b' = proj c)
    · refine congrArg (PMF.bind _) (funext fun c => ?_)
      have hx0 : (Fin.cases (motive := (batchOTSpec k R).Query ()) m fun _ => c) 0 = m := rfl
      generalize (Fin.cases (motive := (batchOTSpec k R).Query ()) m fun _ => c) = x at hx0 ⊢
      rw [evalWith_otPrecompProtocol_bind_view 0 x
        fun v => (ProbComp.eval (A v)).map fun b' => decide (b' = proj c)]
      simp only [otPrecompSim, Finset.mem_singleton, Fin.reduceEq, ↓reduceDIte,
        ProbComp.eval_uniform, pmf_norm, Finset.restrict, hx0]
    · rw [← hproj]
      simp only [pmf_norm]
      pmf_swap
  rw [h1]
  exact Game.succProbability_bind_eq_of_support _ fun r _ =>
    Game.succProbability_bind_uniformOfFintype_decide_eq _
      fun d => ProbComp.eval (A (otPrecompView0 m r d))

/-- Under `randomOTWorld`, party `0`'s full online view `(m, r, d)` is uniform and independent of
`c`, so `otPrecompChoiceGuessGame` equals guessing a fresh uniform `Fin (k n) → Bool`. -/
theorem succProbability_otPrecompChoiceGuessGame {k : ℕ → ℕ} {R : ℕ → Type}
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (m : ∀ n, Fin (k n) → Bool → R n)
    (A : ∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
      (otPrecompSchedule (k n) (R n)) 0 → ProbComp (Fin (k n) → Bool))
    (n : ℕ) :
    Game.succProbability (otPrecompChoiceGuessGame k R m
      (fun l => randomOTWorld (k l) (R l)) A n) = ((2 : ℝ≥0) ^ k n)⁻¹ := by
  simpa [otPrecompChoiceGuessGame, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    succProbability_uniformChoice_senderOnline (m n) id (PMF.map_id _) (A n)

/-- **Concrete online-view choice unpredictability (`Game.SuccWithin`)**: every corrupted sender
given `(m, r, d)` guesses the uniform receiver choice `c` with probability at most `2 ^ (-k n)`
over arbitrary `{Resource, Within}`. -/
theorem otPrecompChoiceGuess_succWithin {Resource : Type*} (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (m : ∀ n, Fin (k n) → Bool → R n)
    (Within : ℕ → Resource →
      (∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        (otPrecompSchedule (k n) (R n)) 0 → ProbComp (Fin (k n) → Bool)) → Prop) :
    Game.SuccWithin (otPrecompChoiceGuessGame k R m (fun l => randomOTWorld (k l) (R l)))
      Within (fun n _ => ((2 : ℝ≥0) ^ k n)⁻¹) :=
  fun n _ A _ => le_of_eq (succProbability_otPrecompChoiceGuessGame m A n)

/-- Exact single-coordinate choice guessing probability `1 / 2` from party `0`'s full online view
under `randomOTWorld`. -/
theorem succProbability_otPrecompChoiceCoordGuessGame {k : ℕ → ℕ} {R : ℕ → Type}
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (m : ∀ n, Fin (k n) → Bool → R n) (j : ∀ n, Fin (k n))
    (A : ∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
      (otPrecompSchedule (k n) (R n)) 0 → ProbComp Bool)
    (n : ℕ) :
    Game.succProbability (otPrecompChoiceCoordGuessGame k R m
      (fun l => randomOTWorld (k l) (R l)) j A n) = (1 / 2 : ℝ≥0) := by
  simpa [otPrecompChoiceCoordGuessGame, Fintype.card_bool, one_div] using
    succProbability_uniformChoice_senderOnline (m n) (fun c => c (j n))
      (Probability.PMF.uniformOfFintype_pi_map_eval (j n)) (A n)

/-- **Concrete single-coordinate online-view choice unpredictability (`Game.SuccWithin`)**: every
corrupted sender guesses `c (j n)` with probability at most `1 / 2`. -/
theorem otPrecompChoiceCoordGuess_succWithin {Resource : Type*} (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (m : ∀ n, Fin (k n) → Bool → R n) (j : ∀ n, Fin (k n))
    (Within : ℕ → Resource →
      (∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        (otPrecompSchedule (k n) (R n)) 0 → ProbComp Bool) → Prop) :
    Game.SuccWithin (otPrecompChoiceCoordGuessGame k R m
      (fun l => randomOTWorld (k l) (R l)) j) Within (fun _ _ => 1 / 2) :=
  fun n _ A _ => le_of_eq (succProbability_otPrecompChoiceCoordGuessGame m j A n)

/-- Online-view unselected-payload guessing game against a corrupted receiver (`{1}`): sender
draws uniform messages `m ← uniform (Fin (k n) → Bool → R n)`, and `A n` receives party `1`'s
full online `PartyView` (`c n, (), ((b, rb), u)`) and tries to predict `m (j n) (!(c n (j n)))`. -/
@[expose] noncomputable def otPrecompPayloadCoordGuessGame (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)]
    (c : ∀ n, Fin (k n) → Bool)
    (W : ∀ n, MultiOracleWorld (randomOTSpec (k n) (R n))) (j : ∀ n, Fin (k n))
    (A : ∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
      (otPrecompSchedule (k n) (R n)) 1 → ProbComp (R n))
    (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (k n) → Bool → R n)).bind fun m =>
    ((otPrecompProtocol (k n) (R n)).evalWith (W n)
      (Fin.cases m (fun _ => c n))).bind fun res =>
      (ProbComp.eval (A n (res.1 1))).map fun v' => decide (v' = m (j n) (!(c n (j n))))

/-- Under `randomOTWorld`, party `1`'s full online view `(c, (b, rb), u)` is completely independent
of the unselected sender messages `m j (!(c j))`, so every receiver guesses `m (j n) (!(c n (j n)))`
with exact probability `(|R n|)⁻¹`. -/
theorem succProbability_otPrecompPayloadCoordGuessGame {k : ℕ → ℕ} {R : ℕ → Type}
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)]
    (c : ∀ n, Fin (k n) → Bool) (j : ∀ n, Fin (k n))
    (A : ∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
      (otPrecompSchedule (k n) (R n)) 1 → ProbComp (R n))
    (n : ℕ) :
    Game.succProbability (otPrecompPayloadCoordGuessGame k R c
      (fun l => randomOTWorld (k l) (R l)) j A n) = (Fintype.card (R n) : ℝ≥0)⁻¹ := by
  have : Nonempty (R n) := ⟨0⟩
  let p₀ : Fin (k n) × Bool := (j n, !(c n (j n)))
  let e : ({p : Fin (k n) × Bool // p ≠ p₀} → R n) × R n ≃ (Fin (k n) → Bool → R n) :=
    ((Equiv.prodComm _ _).trans (Equiv.funSplitAt p₀ (R n)).symm).trans
      (Equiv.curry (Fin (k n)) Bool (R n))
  have hne (i : Fin (k n)) : (i, c n i) ≠ p₀ := fun h => by
    have := congrArg Prod.snd h
    cases c n (j n) <;> simp_all [p₀]
  let guess (rest : {p : Fin (k n) × Bool // p ≠ p₀} → R n) (b : Fin (k n) → Bool)
      (rb rnot : Fin (k n) → R n) : PMF (R n) :=
    ProbComp.eval (A n (otPrecompView1 (c n) b rb fun i bit =>
      if bit = c n i then rest ⟨(i, c n i), hne i⟩ + rb i else rnot i))
  have heq : otPrecompPayloadCoordGuessGame k R c (fun l => randomOTWorld (k l) (R l)) j A n =
      (PMF.uniformOfFintype ({p : Fin (k n) × Bool // p ≠ p₀} → R n)).bind fun rest =>
        (PMF.uniformOfFintype (Fin (k n) → Bool)).bind fun b =>
          (PMF.uniformOfFintype (Fin (k n) → R n)).bind fun rb =>
            (PMF.uniformOfFintype (Fin (k n) → R n)).bind fun rnot =>
              (PMF.uniformOfFintype (R n)).bind fun val =>
                (guess rest b rb rnot).map fun v' => decide (v' = val) := by
    dsimp only [otPrecompPayloadCoordGuessGame]
    trans (PMF.uniformOfFintype (Fin (k n) → Bool → R n)).bind fun m =>
        (PMF.uniformOfFintype (Fin (k n) → Bool)).bind fun b =>
          (PMF.uniformOfFintype (Fin (k n) → R n)).bind fun rb =>
            (PMF.uniformOfFintype (Fin (k n) → R n)).bind fun rnot =>
              (ProbComp.eval (A n (otPrecompView1 (c n) b rb fun i bit =>
                if bit = c n i then m i (c n i) + rb i else rnot i))).map fun v' =>
                  decide (v' = m (j n) (!(c n (j n))))
    · refine congrArg (PMF.bind _) (funext fun m => ?_)
      have hx0 : (Fin.cases (motive := (batchOTSpec (k n) (R n)).Query ()) m fun _ => c n) 0 = m :=
        rfl
      have hx1 : (Fin.cases (motive := (batchOTSpec (k n) (R n)).Query ()) m fun _ => c n) 1 =
          c n := rfl
      generalize (Fin.cases (motive := (batchOTSpec (k n) (R n)).Query ()) m fun _ => c n) = x
        at hx0 hx1 ⊢
      rw [evalWith_otPrecompProtocol_bind_view 1 x
        fun v => (ProbComp.eval (A n v)).map fun v' => decide (v' = m (j n) (!(c n (j n))))]
      simp only [otPrecompSim, Finset.mem_singleton, Fin.reduceEq, ↓reduceDIte,
        ProbComp.eval_uniform, pmf_norm, Finset.restrict, batchOTAnswer, hx0, hx1]
      rfl
    trans (PMF.uniformOfFintype ({p : Fin (k n) × Bool // p ≠ p₀} → R n)).bind fun rest =>
        (PMF.uniformOfFintype (R n)).bind fun val =>
          (PMF.uniformOfFintype (Fin (k n) → Bool)).bind fun b =>
            (PMF.uniformOfFintype (Fin (k n) → R n)).bind fun rb =>
              (PMF.uniformOfFintype (Fin (k n) → R n)).bind fun rnot =>
                (guess rest b rb rnot).map fun v' => decide (v' = val)
    · relabel_uniform e.symm
    · pmf_swap
  rw [heq]
  exact Game.succProbability_bind_eq_of_support _ fun rest _ =>
    Game.succProbability_bind_eq_of_support _ fun b _ =>
      Game.succProbability_bind_eq_of_support _ fun rb _ =>
        Game.succProbability_bind_uniformOfFintype_decide_eq _ (guess rest b rb)

/-- **Concrete online-view unselected-payload unpredictability (`Game.SuccWithin`)**: every
corrupted receiver given `(c, (b, rb), u)` guesses any unselected payload `m (j n) (!(c n (j n)))`
with probability at most `(|R n|)⁻¹` over arbitrary `{Resource, Within}`. -/
theorem otPrecompPayloadCoordGuess_succWithin {Resource : Type*} (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)]
    (c : ∀ n, Fin (k n) → Bool) (j : ∀ n, Fin (k n))
    (Within : ℕ → Resource →
      (∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        (otPrecompSchedule (k n) (R n)) 1 → ProbComp (R n)) → Prop) :
    Game.SuccWithin (otPrecompPayloadCoordGuessGame k R c
      (fun l => randomOTWorld (k l) (R l)) j) Within
      (fun n _ => (Fintype.card (R n) : ℝ≥0)⁻¹) :=
  fun n _ A _ => le_of_eq (succProbability_otPrecompPayloadCoordGuessGame c j A n)

end Core

/-! ### 2. World perturbation, biased Random-OT, and exact `1 * δ` sharpness -/

section Perturbation

/-- **Perturbed Random-OT concrete privacy (`WorldPerturbation`)**: replacing `randomOTWorld` by
any `δ n`-`CloseTo` world `W n` preserves `otPrecompProtocol` security with additive error at most
`1 * δ n = δ n` across all four coalitions `I` and arbitrary `{Resource, Within}`. -/
theorem otPrecomp_indistinguishableWithin_of_oracleCloseTo {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (W : ∀ n, MultiOracleWorld (randomOTSpec (k n) (R n)))
    (I : Finset (Fin 2)) (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (δ : ℕ → ℝ≥0)
    (hclose : ∀ n op q, CloseTo (ProbComp.eval (randomOTWorld (k n) (R n) op q))
      (ProbComp.eval (W n op q)) (δ n : ℝ≥0∞))
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) I) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => jointIdealGame (batchOTFunctionality (k n) (R n)) I
        (otPrecompSim (k n) (R n) I) (x n) (D n) n)
      (fun D n => jointRealGame (otPrecompProtocol (k n) (R n)) (W n) I (x n) (D n) n)
      Within (fun n _ => δ n) := fun n _ D _ => by
  have hadv := semiHonestAdvantage_le_add_mul_of_oracleCloseTo (otPrecompProtocol (k n) (R n))
    (randomOTWorld (k n) (R n)) (W n) (batchOTFunctionality (k n) (R n)) I
    (otPrecompSim (k n) (R n) I) (x n) (D n) (hclose n)
  rwa [(perfectSemiHonestPrivate_otPrecomp (k n) (R n)).semiHonestAdvantage_eq_zero,
    zero_add, oracleRounds_otPrecompSchedule, Nat.cast_one, one_mul] at hadv

/-- Equal-coalition-input and equal-output input indistinguishability (`0`-error) for
`otPrecompProtocol` in `randomOTWorld`. -/
theorem otPrecomp_inputIndistinguishableWithin {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (I : Finset (Fin 2))
    (x₀ x₁ : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (hxI : ∀ n, I.restrict (x₀ n) = I.restrict (x₁ n))
    (hy : ∀ n, batchOTAnswer (x₀ n) = batchOTAnswer (x₁ n))
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) I) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => jointRealGame (otPrecompProtocol (k n) (R n))
        (randomOTWorld (k n) (R n)) I (x₀ n) (D n) n)
      (fun D n => jointRealGame (otPrecompProtocol (k n) (R n))
        (randomOTWorld (k n) (R n)) I (x₁ n) (D n) n)
      Within (fun _ _ => 0) := by
  intro n _ D _
  exact inputIndistinguishableWithin_of_perfectSemiHonestPrivate
    (perfectSemiHonestPrivate_otPrecomp (k n) (R n)) I
    (fun _ (_ : Unit) _ => True) (hxI n)
    (by simp [batchOTFunctionality, Functionality.ofDeterministic, hy n]) n () (D n) trivial

/-- Biased-choice Random-OT world in which coordinate `j₀`'s random choice bit `b j₀` is drawn
as `decide (idx.val < a)` from `Fin b` (equal to `true` with probability `min a b / b`), while all
other bits and all sender pads remain uniformly random. Matches `randomOTWorld k R` when
`a = 1, b = 2`. -/
@[expose] noncomputable def biasedChoiceRandomOTWorld (k : ℕ) (R : Type)
    [Fintype R] [Nonempty R] (j₀ : Fin k) (a b : ℕ) [NeZero b] :
    MultiOracleWorld (randomOTSpec k R) := fun _ _ => do
  let r ← ProbComp.uniform (Fin k → Bool → R)
  let bTail ← ProbComp.uniform ({j : Fin k // j ≠ j₀} → Bool)
  let idx ← ProbComp.uniform (Fin b)
  let bit : Bool := decide (idx.val < a)
  return randomOTAnswer r ((Equiv.funSplitAt j₀ Bool).symm (bit, bTail))

private theorem advantage_uniformBool_uniformFin_decide_lt (a b : ℕ) [NeZero b] :
    Game.advantage (PMF.uniformOfFintype Bool)
        ((PMF.uniformOfFintype (Fin b)).map fun i : Fin b => decide (i.val < a)) =
      ⟨|((min a b : ℕ) : ℝ) / b - 1 / 2|, abs_nonneg _⟩ := by
  apply NNReal.coe_injective
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    Probability.uniformFin_decide_lt, Nat.min_comm, PMF.uniformOfFintype_apply,
    Fintype.card_bool, abs_sub_comm]
  ennreal_to_real
  simp only [one_div]
  rfl

/-- `CloseTo` upper bound `|((min a b : ℕ) : ℝ) / b - 1 / 2|` between `randomOTWorld k R` and
`biasedChoiceRandomOTWorld k R j₀ a b` (proved tight by `advantage_otPrecomp_biasedChoice_eq`). -/
theorem closeTo_randomOTWorld_biasedChoice (k : ℕ) (R : Type)
    [Fintype R] [Nonempty R] (j₀ : Fin k) (a b : ℕ) [NeZero b]
    (q : (s : Fin 2) → (randomOTSpec k R).Query () s) :
    CloseTo (ProbComp.eval (randomOTWorld k R () q))
      (ProbComp.eval (biasedChoiceRandomOTWorld k R j₀ a b () q))
      (ENNReal.ofReal |((min a b : ℕ) : ℝ) / b - 1 / 2|) := by
  let tail (bit : Bool) : PMF ((s : Fin 2) → (randomOTSpec k R).Answer () s) :=
    (PMF.uniformOfFintype (Fin k → Bool → R)).bind fun r =>
      (PMF.uniformOfFintype ({j : Fin k // j ≠ j₀} → Bool)).map fun bTail =>
        randomOTAnswer r ((Equiv.funSplitAt j₀ Bool).symm (bit, bTail))
  have h1 : ProbComp.eval (randomOTWorld k R () q) = (PMF.uniformOfFintype Bool).bind tail := by
    rw [eval_randomOTWorld, randomOTDist, ← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [tail, pmf_norm]
    trans (PMF.uniformOfFintype (Fin k → Bool → R)).bind fun r =>
        (PMF.uniformOfFintype Bool).bind fun bit =>
          (PMF.uniformOfFintype ({j : Fin k // j ≠ j₀} → Bool)).map fun bTail =>
            randomOTAnswer r ((Equiv.funSplitAt j₀ Bool).symm (bit, bTail))
    · refine congrArg (PMF.bind _) (funext fun r => ?_)
      relabel_uniform ← (Equiv.funSplitAt j₀ Bool).symm
    · pmf_swap
  have h2 : ProbComp.eval (biasedChoiceRandomOTWorld k R j₀ a b () q) =
      ((PMF.uniformOfFintype (Fin b)).map fun i : Fin b => decide (i.val < a)).bind tail := by
    simp only [biasedChoiceRandomOTWorld, tail, ProbComp.eval_uniform, pmf_norm]
    pmf_swap
  rw [h1, h2]
  refine CloseTo.bind_left ?_ _
  rw [Game.closeTo_iff_coe_advantage_le, advantage_uniformBool_uniformFin_decide_lt,
    ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)]
  exact le_rfl

/-- Unconditional concrete security of `otPrecompProtocol` over `biasedChoiceRandomOTWorld`:
distinguishing advantage is at most `|((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2|` across all
coalitions `I`, inputs `x`, and `{Resource, Within}`. -/
theorem otPrecomp_indistinguishableWithin_biasedChoice {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (j₀ : ∀ n, Fin (k n)) (a b : ℕ → ℕ) [∀ n, NeZero (b n)]
    (I : Finset (Fin 2)) (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) I) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => jointIdealGame (batchOTFunctionality (k n) (R n)) I
        (otPrecompSim (k n) (R n) I) (x n) (D n) n)
      (fun D n => jointRealGame (otPrecompProtocol (k n) (R n))
        (biasedChoiceRandomOTWorld (k n) (R n) (j₀ n) (a n) (b n)) I (x n) (D n) n)
      Within (fun n _ => ⟨|((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2|, abs_nonneg _⟩) :=
  otPrecomp_indistinguishableWithin_of_oracleCloseTo k R
    (fun n => biasedChoiceRandomOTWorld (k n) (R n) (j₀ n) (a n) (b n)) I x _
    (fun n op q => by
      have : Nonempty (R n) := ⟨0⟩
      obtain rfl := PUnit.ext op ()
      have hc := closeTo_randomOTWorld_biasedChoice (k n) (R n) (j₀ n) (a n) (b n) q
      rwa [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)] at hc)
    Within

/-- Biasing the offline random choice bit `b j₀` in `biasedChoiceRandomOTWorld` preserves exact
`0`-error online output correctness (`otPrecompOutputError_succWithin_biasedChoice`). -/
theorem otPrecompOutputError_succWithin_biasedChoice {Resource : Type*} (k : ℕ → ℕ)
    (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (j₀ : ∀ n, Fin (k n)) (a b : ℕ → ℕ) [∀ n, NeZero (b n)]
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (Within : ℕ → Resource → Unit → Prop) :
    Game.SuccWithin (otPrecompOutputErrorGame k R
      (fun n => biasedChoiceRandomOTWorld (k n) (R n) (j₀ n) (a n) (b n)) x)
      Within (fun _ _ => 0) := by
  intro n _ adv _
  have : Nonempty (R n) := ⟨0⟩
  refine le_of_eq (Game.succProbability_eq_zero_iff.mpr ?_)
  rw [otPrecompOutputErrorGame, evalWith_otPrecompProtocol_of_world,
    Probability.PMF.map_eq_pure_iff]
  intro res hres
  simp only [biasedChoiceRandomOTWorld] at hres
  supp_cases hres with ⟨_, ⟨r, bTail, idx, rfl⟩, rfl⟩
  open scoped Classical in refine decide_eq_false (not_not.mpr (funext fun i => ?_))
  fin_cases i
  · rfl
  · exact otPrecompRecover_eq (x n 0) r (x n 1) _

/-- Sender-coalition (`{0}`) online distinguisher reading the masked choice bit `d j₀` from party
`0`'s `otPrecompSchedule` view. -/
@[expose] def otPrecompChoiceMaskDistinguisher {k : ℕ} {R : Type} (j₀ : Fin k) :
    JointDistinguisher (otPrecompSchedule k R) ((batchOTSpec k R).Query ())
      (fun _ => Unit) ((batchOTSpec k R).Answer ()) {0} :=
  fun (views, _) =>
    match (views ⟨0, Finset.mem_singleton_self 0⟩).received with
    | (_, dRecv, _) => pure (dRecv rfl j₀)

/-- **Exact sharpness of `WorldPerturbation` (`1 * δ`)**: on `c = fun _ => false`, the single-bit
sender distinguisher `otPrecompChoiceMaskDistinguisher j₀` attains exact advantage
`|((min a b : ℕ) : ℝ) / b - 1 / 2|` against `otPrecompSim` in `biasedChoiceRandomOTWorld`. -/
theorem advantage_otPrecomp_biasedChoice_eq (k : ℕ) (R : Type)
    [AddGroup R] [Fintype R] (j₀ : Fin k) (a b : ℕ) [NeZero b]
    (m : Fin k → Bool → R) :
    Game.advantage
      (jointIdealGame (batchOTFunctionality k R) {0} (otPrecompSim k R {0})
        (Fin.cases m fun _ _ => false) (otPrecompChoiceMaskDistinguisher j₀) 0)
      (jointRealGame (otPrecompProtocol k R) (biasedChoiceRandomOTWorld k R j₀ a b) {0}
        (Fin.cases m fun _ _ => false) (otPrecompChoiceMaskDistinguisher j₀) 0) =
      ⟨|((min a b : ℕ) : ℝ) / b - 1 / 2|, abs_nonneg _⟩ := by
  have : Nonempty R := ⟨0⟩
  have hideal :
      jointIdealGame (batchOTFunctionality k R) {0} (otPrecompSim k R {0})
        (Fin.cases m fun _ _ => false) (otPrecompChoiceMaskDistinguisher j₀) 0 =
        PMF.uniformOfFintype Bool := by
    simp only [jointIdealGame, ProbComp.eval_bind, eval_idealJoint, batchOTFunctionality,
      Functionality.ofDeterministic, otPrecompSim, Finset.mem_singleton, Fin.reduceEq, ↓reduceDIte,
      ProbComp.eval_uniform, pmf_norm, otPrecompChoiceMaskDistinguisher, otPrecompView0,
      PMF.bind_const]
    exact Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin k => Bool) j₀
  have hreal :
      jointRealGame (otPrecompProtocol k R) (biasedChoiceRandomOTWorld k R j₀ a b) {0}
        (Fin.cases m fun _ _ => false) (otPrecompChoiceMaskDistinguisher j₀) 0 =
        ((PMF.uniformOfFintype (Fin b)).map fun idx : Fin b => decide (idx.val < a)) := by
    have hr1 (r : Fin k → Bool → R) (b' : Fin k → Bool) : (randomOTAnswer r b' 1).1 = b' := rfl
    have hx1 : (Fin.cases (motive := (batchOTSpec k R).Query ()) m (fun _ _ => false)) 1 =
        fun _ => false := rfl
    generalize (Fin.cases (motive := (batchOTSpec k R).Query ()) m fun _ _ => false) = x at hx1 ⊢
    simp only [jointRealGame, Protocol.realJoint, evalWith_otPrecompProtocol_of_world,
      biasedChoiceRandomOTWorld, ProbComp.eval_uniform, pmf_norm, Prod.map, Finset.restrict,
      otPrecompChoiceMaskDistinguisher, otPrecompView0, otPrecompMaskChoice, Round.deliverMessage,
      hr1, hx1, Bool.false_xor, Equiv.funSplitAt_symm_apply, ↓reduceDIte, PMF.bind_const, PMF.map]
  rw [hideal, hreal, advantage_uniformBool_uniformFin_decide_lt]

end Perturbation

/-! ### 3. Hybrid composition and Random-OT / Chosen-OT equivalence -/

section Composition

/-- **Statistical composition for `otPrecompProtocol`**: substituting any subprotocol family
`Sub n` realizing `randomOTWorld (k n) (R n)` with uniform statistical error `≤ εSub n` yields
`Game.IndistinguishableWithin` advantage at most `εSub n` (since `oracleRounds = 1` and outer error
is `0`). -/
theorem otPrecomp_compose_indistinguishableWithin_of_statistical {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)}
    {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) ((randomOTSpec (k n) (R n)).Query ())
      (Coins₂ n) ((randomOTSpec (k n) (R n)).Answer ()))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) → CoalitionSimulator (sc₂ n)
      ((randomOTSpec (k n) (R n)).Query ()) (Coins₂ n)
      ((randomOTSpec (k n) (R n)).Answer ()) J)
    (I : Finset (Fin 2))
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (εSub : ℕ → ℝ≥0)
    (hSub : ∀ n J q d,
      semiHonestAdvantage (Sub n) (W₂ n) (randomOTWorld (k n) (R n) ()) J (S₂ n J) q d ≤ εSub n)
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher
        (Schedule.compose (fun _ => sc₂ n) (otPrecompSchedule (k n) (R n)))
        ((batchOTSpec (k n) (R n)).Query ())
        (Schedule.ComposedCoins (fun _ => Coins₂ n) (fun _ => Unit)
          (otPrecompSchedule (k n) (R n)))
        ((batchOTSpec (k n) (R n)).Answer ()) I) → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun n => otPrecompProtocol (k n) (R n))
        (fun n => batchOTFunctionality (k n) (R n)) (fun _ => I)
        (fun n => otPrecompSim (k n) (R n)) (fun n _ => S₂ n) x)
      (composeRealGame (fun n => otPrecompProtocol (k n) (R n)) W₂ (fun n _ => Sub n)
        (fun _ => I) x)
      Within (fun n _ => εSub n) := by
  simpa only [zero_add, oracleRounds_otPrecompSchedule, Nat.cast_one, one_mul] using
    compose_indistinguishableWithin_of_outer_and_sub_le
      (fun n => otPrecompProtocol (k n) (R n)) (fun n => randomOTWorld (k n) (R n)) W₂
      (fun n => batchOTFunctionality (k n) (R n)) (fun _ => I)
      (fun n => otPrecompSim (k n) (R n)) (fun n _ => Sub n) (fun n _ => S₂ n) x
      (fun (_ : ℕ) (_ : Unit) _ => True) Within (fun _ _ => 0) εSub
      (fun n _ D _ =>
        ((perfectSemiHonestPrivate_otPrecomp (k n) (R n)).semiHonestAdvantage_eq_zero
          I (x n) (D n)).le)
      (fun n _ J q d => hSub n J q d) (fun _ _ => ()) (fun _ _ _ _ => trivial)

/-- Converse schedule: one call to chosen-input `batchOTSpec k R` along `Function.Embedding.refl`
realizes `randomOTWorld k R`. -/
@[expose, reducible] def batchOTToRandomOTSchedule (k : ℕ) (R : Type) :
    Schedule 2 (batchOTSpec k R) :=
  [.oracle () (Function.Embedding.refl (Fin 2))]

/-- Private coins of `batchOTToRandomOTProtocol`: sender draws uniform `Fin k → Bool → R`, receiver
draws uniform `Fin k → Bool`. -/
@[expose, reducible] def batchOTToRandomOTCoins (k : ℕ) (R : Type) : Fin 2 → Type
  | ⟨0, _⟩ => Fin k → Bool → R
  | ⟨1, _⟩ => Fin k → Bool

/-- Converse protocol realizing `randomOTWorld k R` from one chosen-input `batchOTSpec k R` call. -/
noncomputable def batchOTToRandomOTProtocol (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    Protocol 2 (batchOTSpec k R) (batchOTToRandomOTSchedule k R)
      ((randomOTSpec k R).Query ()) (batchOTToRandomOTCoins k R)
      ((randomOTSpec k R).Answer ()) where
  sampleCoins i := match i with
    | ⟨0, _⟩ => ProbComp.uniform (Fin k → Bool → R)
    | ⟨1, _⟩ => ProbComp.uniform (Fin k → Bool)
  steps :=
    .oracle (fun s => match s with
        | ⟨0, _⟩ => fun (_, c) => c
        | ⟨1, _⟩ => fun (_, c) => c) <|
    .done fun i =>
      match i with
      | ⟨0, _⟩ => fun ((_, r), _) => r
      | ⟨1, _⟩ => fun ((_, b), oracleRecv) => (b, oracleRecv 1 rfl)

/-- Exact 4-coalition static simulator for `batchOTToRandomOTProtocol k R`: copies the party's
portion of the `randomOTSpec k R` output directly into its private coins and oracle receipt. -/
@[expose] def batchOTToRandomOTSim (k : ℕ) (R : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (batchOTToRandomOTSchedule k R)
      ((randomOTSpec k R).Query ()) (batchOTToRandomOTCoins k R)
      ((randomOTSpec k R).Answer ()) I :=
  fun xI yI => pure fun i => match i with
    | ⟨⟨0, _⟩, h0⟩ =>
      { input := xI ⟨0, h0⟩
        coins := yI ⟨0, h0⟩
        received := (Round.receivedOracleRefl (spec := batchOTSpec k R) (op := ()) 0 (), ()) }
    | ⟨⟨1, _⟩, h1⟩ =>
      { input := xI ⟨1, h1⟩
        coins := (yI ⟨1, h1⟩).1
        received := (Round.receivedOracleRefl (spec := batchOTSpec k R) (op := ()) 1
          (yI ⟨1, h1⟩).2, ()) }

/-- `batchOTToRandomOTProtocol k R` realizes `randomOTWorld k R` with `0`-error perfect semi-honest
privacy across all four static coalitions `I` in `batchOTWorld k R`. -/
theorem perfectSemiHonestPrivate_batchOTToRandomOT (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    PerfectSemiHonestPrivate (batchOTToRandomOTProtocol k R) (batchOTWorld k R)
      (randomOTWorld k R ()) (batchOTToRandomOTSim k R) := by
  intro I x
  rw [eval_idealJoint, eval_randomOTWorld, Protocol.realJoint, Protocol.evalWith_eq,
    randomOTDist, ← PMF.uniformOfFintype_prod]
  have hpi : ProbComp.eval (OracleComp.pi (batchOTToRandomOTProtocol k R).sampleCoins) =
      (PMF.uniformOfFintype (Fin k → Bool → R)).bind fun r =>
        (PMF.uniformOfFintype (Fin k → Bool)).map fun b =>
          fun i : Fin 2 => match i with | ⟨0, _⟩ => r | ⟨1, _⟩ => b := by
    rw [OracleComp.pi_succ, OracleComp.pi_succ, OracleComp.pi_zero]
    dsimp only [batchOTToRandomOTProtocol, batchOTToRandomOTCoins, Fin.succ_zero_eq_one]
    simp only [ProbComp.eval_uniform, pmf_norm, PMF.map]
    refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun b =>
      congrArg PMF.pure (funext fun i => ?_)))
    fin_cases i <;> rfl
  rw [hpi]
  simp only [batchOTToRandomOTSim, batchOTToRandomOTProtocol, batchOTWorld, Steps.evalWith_oracle,
    Steps.evalWith_done, pmf_norm, Prod.map, Finset.restrict, randomOTAnswer]
  refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun b =>
    congrArg PMF.pure (Prod.ext (funext fun ⟨i, _⟩ => ?_) (funext fun i => ?_))))
  · fin_cases i <;>
      (dsimp only [Finset.restrict]
       refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
       dsimp only
       rw [Round.deliverOracle_refl_eq]
       rfl)
  · fin_cases i <;> rfl

/-- Roundtrip stability of `otPrecompProtocol` composed with `batchOTToRandomOTProtocol` under any
`δ n`-close perturbation `W₂ n` of `batchOTWorld (k n) (R n)`: total advantage is at most `δ n`. -/
theorem otPrecompViaBatchOT_indistinguishableWithin_of_oracleCloseTo {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (W₂ : ∀ n, MultiOracleWorld (batchOTSpec (k n) (R n)))
    (I : Finset (Fin 2))
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (δ : ℕ → ℝ≥0)
    (hclose : ∀ n op q, CloseTo (ProbComp.eval (batchOTWorld (k n) (R n) op q))
      (ProbComp.eval (W₂ n op q)) (δ n : ℝ≥0∞))
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher
        (Schedule.compose (fun _ => batchOTToRandomOTSchedule (k n) (R n))
          (otPrecompSchedule (k n) (R n)))
        ((batchOTSpec (k n) (R n)).Query ())
        (Schedule.ComposedCoins (fun _ => batchOTToRandomOTCoins (k n) (R n)) (fun _ => Unit)
          (otPrecompSchedule (k n) (R n)))
        ((batchOTSpec (k n) (R n)).Answer ()) I) → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun n => otPrecompProtocol (k n) (R n))
        (fun n => batchOTFunctionality (k n) (R n)) (fun _ => I)
        (fun n => otPrecompSim (k n) (R n)) (fun n _ => batchOTToRandomOTSim (k n) (R n)) x)
      (composeRealGame (fun n => otPrecompProtocol (k n) (R n)) W₂
        (fun n _ => haveI : Nonempty (R n) := ⟨0⟩; batchOTToRandomOTProtocol (k n) (R n))
        (fun _ => I) x)
      Within (fun n _ => δ n) := by
  refine otPrecomp_compose_indistinguishableWithin_of_statistical k R W₂
    (fun n => haveI : Nonempty (R n) := ⟨0⟩; batchOTToRandomOTProtocol (k n) (R n))
    (fun n => batchOTToRandomOTSim (k n) (R n)) I x δ (fun n J q d => ?_) Within
  have : Nonempty (R n) := ⟨0⟩
  simpa only [(perfectSemiHonestPrivate_batchOTToRandomOT (k n) (R n)).semiHonestAdvantage_eq_zero,
    zero_add, show (batchOTToRandomOTSchedule (k n) (R n)).oracleRounds = 1 from rfl,
    Nat.cast_one, one_mul] using
    semiHonestAdvantage_le_add_mul_of_oracleCloseTo (batchOTToRandomOTProtocol (k n) (R n))
      (batchOTWorld (k n) (R n)) (W₂ n) (randomOTWorld (k n) (R n) ()) J
      (batchOTToRandomOTSim (k n) (R n) J) q d (hclose n)

end Composition

/-! ### 4. Biased Random-OT `ProtocolFamily.SemiHonestWithin` bound -/

section Family

/-- **Concrete static `ProtocolFamily.SemiHonestWithin`** for `otPrecompFamily k w` over
`biasedChoiceRandomOTWorld`, combining `isPPT_otPrecompSim` (over `BitString (w n)`, from
`OTPrecomputation.Family`) with `otPrecomp_indistinguishableWithin_biasedChoice`. -/
theorem otPrecompFamily_biasedChoice_semiHonestWithin {Resource : Type*}
    (k w : ℕ → ℕ) (j₀ : ∀ n, Fin (k n)) (a b : ℕ → ℕ) [∀ n, NeZero (b n)]
    (setup : ℕ → PMF Unit) (I : Finset (Fin 2))
    (Within : ℕ → Resource → Environment (otPrecompFamily k w) setup I → Prop) :
    (otPrecompFamily k w).SemiHonestWithin
      (fun n _ => biasedChoiceRandomOTWorld (k n) (BitString (w n)) (j₀ n) (a n) (b n))
      (fun n _ => batchOTFunctionality (k n) (BitString (w n))) setup I
      (otPrecompEncoding k w) Within
      (fun n _ => ⟨|((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2|, abs_nonneg _⟩) := by
  let δ : ℕ → ℝ≥0 := fun n => ⟨|((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2|, abs_nonneg _⟩
  obtain ⟨S, hS, hind⟩ := (otPrecompFamily_semiHonestWithin k w setup I Within).of_oracleCloseTo
    (fun _ => 1) (fun _ _ => le_rfl) (δ := δ) (fun n _ op q => by
      obtain rfl := PUnit.ext op ()
      have hc := closeTo_randomOTWorld_biasedChoice (k n) (BitString (w n)) (j₀ n) (a n) (b n) q
      rwa [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)] at hc)
  exact ⟨S, hS, hind.mono fun n _ => le_of_eq (by rw [zero_add, Nat.cast_one, one_mul])⟩

end Family

/-! ### 5. Concrete protocol and correlation breaks (`IndistinguishableWithin` & `SuccWithin`) -/

section Breaks

private theorem not_otPrecomp_indistinguishableWithin_of_extract {Resource : Type*}
    {α : Type} [Fintype α] [Nonempty α] [DecidableEq α] {k : ℕ → ℕ} {R : ℕ → Type}
    {p : Fin 2}
    {P : ∀ n, Protocol 2 (randomOTSpec (k n) (R n)) (otPrecompSchedule (k n) (R n))
      ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit) ((batchOTSpec (k n) (R n)).Answer ())}
    {W : ∀ n, MultiOracleWorld (randomOTSpec (k n) (R n))}
    {x : α → ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i}
    {Within : ℕ → Resource →
      (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {p}) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (D : α → ∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
      ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
      ((batchOTSpec (k n) (R n)).Answer ()) {p})
    (extractV : ((i : ({p} : Finset (Fin 2))) →
        PartyView ((batchOTSpec (k n₀) (R n₀)).Query ()) (fun _ => Unit)
          (otPrecompSchedule (k n₀) (R n₀)) i) → α)
    (hD : ∀ a, D a n₀ = fun r => pure (decide (extractV r.1 = a)))
    (hadm : ∀ a, Within n₀ r₀ (D a))
    (hε : (ε n₀ r₀ : ℝ) < 1 - (Fintype.card α : ℝ)⁻¹)
    (hin : ∀ a b, x a n₀ p = x b n₀ p)
    (hout : ∀ a b, batchOTAnswer (x a n₀) p = batchOTAnswer (x b n₀) p)
    (hreal : ∀ a, ((P n₀).realJoint (W n₀) {p} (x a n₀)).map (fun r => extractV r.1) =
      PMF.pure a) :
    ¬ ∃ (S : ∀ n, CoalitionSimulator (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {p}),
      ∀ a : α, Game.IndistinguishableWithin
        (fun D' n => jointIdealGame (batchOTFunctionality (k n) (R n)) {p} (S n) (x a n) (D' n) n)
        (fun D' n => jointRealGame (P n) (W n) {p} (x a n) (D' n) n)
        Within ε := by
  rintro ⟨S, hS⟩
  obtain ⟨a₁⟩ := ‹Nonempty α›
  let simDist : PMF α :=
    (ProbComp.eval (S n₀ (({p} : Finset (Fin 2)).restrict (x a₁ n₀))
      (({p} : Finset (Fin 2)).restrict (batchOTAnswer (x a₁ n₀))))).map extractV
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) Finset.univ_nonempty
    (f := fun a : α => (simDist a).toReal) (g := fun _ => (Fintype.card α : ℝ)⁻¹) <| by
      rw [Probability.PMF.sum_toReal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hrg : jointRealGame (P n₀) (W n₀) {p} (x a₀ n₀) (D a₀ n₀) n₀ = PMF.pure true := by
    simp only [jointRealGame, hD, ProbComp.eval_pure]
    change ((P n₀).realJoint (W n₀) {p} (x a₀ n₀)).map
      ((fun a => decide (a = a₀)) ∘ fun r => extractV r.1) = _
    rw [← PMF.map_comp, hreal a₀, PMF.pure_map, decide_eq_true rfl]
  have hig : jointIdealGame (batchOTFunctionality (k n₀) (R n₀)) {p} (S n₀) (x a₀ n₀)
      (D a₀ n₀) n₀ true = simDist a₀ := by
    have hresIn : ({p} : Finset (Fin 2)).restrict (x a₀ n₀) =
        ({p} : Finset (Fin 2)).restrict (x a₁ n₀) :=
      funext fun ⟨_, hi⟩ => Finset.mem_singleton.mp hi ▸ hin a₀ a₁
    have hresOut : ({p} : Finset (Fin 2)).restrict (batchOTAnswer (x a₀ n₀)) =
        ({p} : Finset (Fin 2)).restrict (batchOTAnswer (x a₁ n₀)) :=
      funext fun ⟨_, hi⟩ => Finset.mem_singleton.mp hi ▸ hout a₀ a₁
    rw [jointIdealGame, ProbComp.eval_bind, eval_idealJoint, hD]
    simp only [batchOTFunctionality, Functionality.ofDeterministic, pmf_norm, hresIn, hresOut]
    change ((ProbComp.eval (S n₀ (({p} : Finset (Fin 2)).restrict (x a₁ n₀))
      (({p} : Finset (Fin 2)).restrict (batchOTAnswer (x a₁ n₀))))).map
      ((fun a => decide (a = a₀)) ∘ extractV)) true = _
    rw [← PMF.map_comp]
    exact Probability.PMF.map_decide_eq_apply_true simDist a₀
  have hadv := NNReal.coe_le_coe.mpr (hS a₀ n₀ r₀ (D a₀) (hadm a₀))
  dsimp only at hadv
  rw [Game.advantage_comm, hrg, Game.coe_advantage_pure_true_left, hig] at hadv
  exact not_le_of_gt hε ((sub_le_sub_left ha₀ 1).trans hadv)

/-- Broken OT-precomputation variant in which party `1` sends its choice string `c` directly
in the clear (`d = c`) instead of masking it with `b`. -/
def otPrecompNoChoiceMaskProtocol (k : ℕ) (R : Type) [AddGroup R] :
    Protocol 2 (randomOTSpec k R) (otPrecompSchedule k R)
      ((batchOTSpec k R).Query ()) (fun _ => Unit) ((batchOTSpec k R).Answer ()) where
  sampleCoins _ := pure ()
  steps :=
    .oracle (fun _ _ => ()) <|
    .message (fun st₁ j => let ((c, _), _) := st₁; c j) <|
    .message (fun st₀ =>
      let (((m, _), r₀Recv), dRecv) := st₀
      otPrecompMaskPayload m (r₀Recv 0 rfl) (dRecv rfl)) <|
    .done fun i =>
      match i with
      | ⟨0, _⟩ => fun _ => ()
      | ⟨1, _⟩ => fun st₁ =>
        let ((((c, _), r₀Recv), _), uRecv) := st₁
        otPrecompRecover (uRecv rfl) c (r₀Recv 1 rfl).2

/-- Distinguisher checking whether party `0`'s received choice-mask transcript equals `c`. -/
@[expose] def otPrecompSenderMaskEqDistinguisher {k : ℕ} {R : Type} (c : Fin k → Bool) :
    JointDistinguisher (otPrecompSchedule k R) ((batchOTSpec k R).Query ())
      (fun _ => Unit) ((batchOTSpec k R).Answer ()) {0} :=
  fun (views, _) =>
    match (views ⟨0, Finset.mem_singleton_self 0⟩).received with
    | (_, dRecv, _) => pure (decide (dRecv rfl = c))

/-- **Omitting the choice mask breaks `{0}` security (`otPrecompNoChoiceMaskProtocol`)**: for every
simulator family `S`, no `Game.IndistinguishableWithin` bound holds uniformly over receiver choice
inputs `c` at error strictly below `1 - ((2 : ℝ) ^ k n₀)⁻¹` when `Within` admits
`otPrecompSenderMaskEqDistinguisher`. -/
theorem not_otPrecompNoChoiceMask_indistinguishableWithin {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (m : ∀ n, Fin (k n) → Bool → R n)
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {0}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hadm : ∀ c : Fin (k n₀) → Bool, Within n₀ r₀ fun n =>
      otPrecompSenderMaskEqDistinguisher (if h : n = n₀ then h ▸ c else fun _ => false))
    (hε : (ε n₀ r₀ : ℝ) < 1 - ((2 : ℝ) ^ k n₀)⁻¹) :
    ¬ ∃ (S : ∀ n, CoalitionSimulator (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {0}),
      ∀ c : Fin (k n₀) → Bool, Game.IndistinguishableWithin
        (fun D n => jointIdealGame (batchOTFunctionality (k n) (R n)) {0} (S n)
          (Fin.cases (m n) fun _ => if h : n = n₀ then h ▸ c else fun _ => false) (D n) n)
        (fun D n => jointRealGame (otPrecompNoChoiceMaskProtocol (k n) (R n))
          (randomOTWorld (k n) (R n)) {0}
          (Fin.cases (m n) fun _ => if h : n = n₀ then h ▸ c else fun _ => false) (D n) n)
        Within ε := by
  let extractV : ((i : ({0} : Finset (Fin 2))) →
      PartyView ((batchOTSpec (k n₀) (R n₀)).Query ()) (fun _ => Unit)
        (otPrecompSchedule (k n₀) (R n₀)) i) → Fin (k n₀) → Bool := fun v =>
    match (v ⟨0, Finset.mem_singleton_self 0⟩).received with | (_, dRecv, _) => dRecv rfl
  refine not_otPrecomp_indistinguishableWithin_of_extract
    (fun c n => otPrecompSenderMaskEqDistinguisher (if h : n = n₀ then h ▸ c else fun _ => false))
    extractV
    (fun c => funext fun _ => by simp [otPrecompSenderMaskEqDistinguisher, extractV])
    hadm (by simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hε)
    (fun _ _ => rfl) (fun _ _ => rfl) fun c => ?_
  dsimp only [Protocol.realJoint, otPrecompNoChoiceMaskProtocol, extractV]
  rw [Protocol.evalWith_eq, ProbComp.eval_pi_pure, PMF.pure_bind, Steps.evalWith_oracle]
  simp only [Steps.evalWith_message, Steps.evalWith_done, PMF.map_bind, PMF.pure_map, ↓reduceDIte]
  exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => rfl

/-- Compromised same-pad Random-OT world in which both branches of every coordinate receive the
exact same random pad `s j` (`r j false = r j true = s j`). -/
@[expose] noncomputable def samePadRandomOTWorld (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    MultiOracleWorld (randomOTSpec k R) := fun _ _ => do
  let s ← ProbComp.uniform (Fin k → R)
  let b ← ProbComp.uniform (Fin k → Bool)
  return randomOTAnswer (fun j _ => s j) b

/-- Receiver-coalition (`{1}`) distinguisher extracting the *unselected* payload vector
`fun j => u j (!(c j)) - rb j` at fixed choice `c` and testing equality with `u₀ : Fin k → R`. -/
@[expose] def otPrecompReceiverUnselectedEqDistinguisher {k : ℕ} {R : Type} [Sub R]
    [DecidableEq R] (c : Fin k → Bool) (u₀ : Fin k → R) :
    JointDistinguisher (otPrecompSchedule k R) ((batchOTSpec k R).Query ())
      (fun _ => Unit) ((batchOTSpec k R).Answer ()) {1} :=
  fun (views, _) =>
    match (views ⟨1, Finset.mem_singleton_self 1⟩).received with
    | (oracleRecv, _, uRecv, _) =>
      match oracleRecv 1 rfl with
      | (_, rb) => pure (decide ((fun j => uRecv rfl j (!(c j)) - rb j) = u₀))

/-- **Compromised same-pad Random-OT (`samePadRandomOTWorld`) breaks `{1}` security**: no
simulator family `S` can achieve `Game.IndistinguishableWithin` error strictly below
`1 - ((Fintype.card (R n₀) : ℝ) ^ k n₀)⁻¹` when `Within` admits
`otPrecompReceiverUnselectedEqDistinguisher`. -/
theorem not_otPrecomp_samePad_indistinguishableWithin {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    [∀ n, DecidableEq (R n)] (c : ∀ n, Fin (k n) → Bool) (mSel : ∀ n, Fin (k n) → R n)
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {1}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hadm : ∀ mUnsel : Fin (k n₀) → R n₀, Within n₀ r₀ fun n =>
      otPrecompReceiverUnselectedEqDistinguisher (c n)
        (if h : n = n₀ then h ▸ mUnsel else 0))
    (hε : (ε n₀ r₀ : ℝ) < 1 - ((Fintype.card (R n₀) : ℝ) ^ k n₀)⁻¹) :
    ¬ ∃ (S : ∀ n, CoalitionSimulator (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {1}),
      ∀ mUnsel : Fin (k n₀) → R n₀,
        let mFun : ∀ n, Fin (k n) → Bool → R n := fun n j bit =>
          if bit = c n j then mSel n j
          else (if h : n = n₀ then h ▸ mUnsel else 0) j
        Game.IndistinguishableWithin
          (fun D n => jointIdealGame (batchOTFunctionality (k n) (R n)) {1} (S n)
            (Fin.cases (mFun n) fun _ => c n) (D n) n)
          (fun D n => jointRealGame (otPrecompProtocol (k n) (R n))
            (haveI : Nonempty (R n) := ⟨0⟩; samePadRandomOTWorld (k n) (R n)) {1}
            (Fin.cases (mFun n) fun _ => c n) (D n) n)
          Within ε := by
  have : Nonempty (R n₀) := ⟨0⟩
  let extractV : ((i : ({1} : Finset (Fin 2))) →
      PartyView ((batchOTSpec (k n₀) (R n₀)).Query ()) (fun _ => Unit)
        (otPrecompSchedule (k n₀) (R n₀)) i) → Fin (k n₀) → R n₀ := fun v =>
    match (v ⟨1, Finset.mem_singleton_self 1⟩).received with
    | (oracleRecv, _, uRecv, _) =>
      match oracleRecv 1 rfl with
      | (_, rb) => fun j => uRecv rfl j (!(c n₀ j)) - rb j
  refine not_otPrecomp_indistinguishableWithin_of_extract
    (fun mUnsel n => otPrecompReceiverUnselectedEqDistinguisher (c n)
      (if h : n = n₀ then h ▸ mUnsel else 0))
    extractV
    (fun mUnsel => funext fun ⟨v, _⟩ => by
      obtain ⟨b, rb, h⟩ : ∃ b rb, (v ⟨1, Finset.mem_singleton_self 1⟩).received.1 1 rfl = (b, rb) :=
        ⟨_, _, rfl⟩
      simp [otPrecompReceiverUnselectedEqDistinguisher, extractV, h])
    hadm (by simpa [Fintype.card_fun, Fintype.card_fin] using hε)
    (fun _ _ => rfl)
    (fun _ _ => funext fun j => by
      change (if c n₀ j = c n₀ j then mSel n₀ j else _) =
        (if c n₀ j = c n₀ j then mSel n₀ j else _)
      simp)
    fun mUnsel => ?_
  dsimp only [Protocol.realJoint, extractV]
  rw [evalWith_otPrecompProtocol_of_world, PMF.map_comp]
  simp only [samePadRandomOTWorld, ProbComp.eval_uniform, pmf_norm, ↓reduceDIte]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun b _ =>
      congrArg PMF.pure (funext fun j => ?_)
  change ((if (!c n₀ j) = c n₀ j then mSel n₀ j else mUnsel j) + s j) - s j = mUnsel j
  simp

/-- Compromised fixed-choice Random-OT world in which the receiver's offline choice vector is
fixed deterministically to `b₀ : Fin k → Bool`. -/
@[expose] noncomputable def fixedChoiceRandomOTWorld (k : ℕ) (R : Type) [Fintype R] [Nonempty R]
    (b₀ : Fin k → Bool) : MultiOracleWorld (randomOTSpec k R) := fun _ _ => do
  let r ← ProbComp.uniform (Fin k → Bool → R)
  return randomOTAnswer r b₀

/-- Sender-coalition (`{0}`) distinguisher extracting `d ^^ b₀` from party `0`'s view and testing
equality with `c : Fin k → Bool`. -/
@[expose] def otPrecompFixedChoiceExtractDistinguisher {k : ℕ} {R : Type}
    (b₀ c : Fin k → Bool) :
    JointDistinguisher (otPrecompSchedule k R) ((batchOTSpec k R).Query ())
      (fun _ => Unit) ((batchOTSpec k R).Answer ()) {0} :=
  fun (views, _) =>
    match (views ⟨0, Finset.mem_singleton_self 0⟩).received with
    | (_, dRecv, _) => pure (decide ((fun j => dRecv rfl j ^^ b₀ j) = c))

/-- **Compromised fixed-choice Random-OT (`fixedChoiceRandomOTWorld`) breaks `{0}` security**: no
simulator family `S` can achieve error strictly below `1 - ((2 : ℝ) ^ k n₀)⁻¹` when `Within`
admits `otPrecompFixedChoiceExtractDistinguisher`. -/
theorem not_otPrecomp_fixedChoice_indistinguishableWithin {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (m : ∀ n, Fin (k n) → Bool → R n) (b₀ : ∀ n, Fin (k n) → Bool)
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {0}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hadm : ∀ c : Fin (k n₀) → Bool, Within n₀ r₀ fun n =>
      otPrecompFixedChoiceExtractDistinguisher (b₀ n)
        (if h : n = n₀ then h ▸ c else fun _ => false))
    (hε : (ε n₀ r₀ : ℝ) < 1 - ((2 : ℝ) ^ k n₀)⁻¹) :
    ¬ ∃ (S : ∀ n, CoalitionSimulator (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {0}),
      ∀ c : Fin (k n₀) → Bool, Game.IndistinguishableWithin
        (fun D n => jointIdealGame (batchOTFunctionality (k n) (R n)) {0} (S n)
          (Fin.cases (m n) fun _ => if h : n = n₀ then h ▸ c else fun _ => false) (D n) n)
        (fun D n => jointRealGame (otPrecompProtocol (k n) (R n))
          (haveI : Nonempty (R n) := ⟨0⟩; fixedChoiceRandomOTWorld (k n) (R n) (b₀ n)) {0}
          (Fin.cases (m n) fun _ => if h : n = n₀ then h ▸ c else fun _ => false) (D n) n)
        Within ε := by
  let extractV : ((i : ({0} : Finset (Fin 2))) →
      PartyView ((batchOTSpec (k n₀) (R n₀)).Query ()) (fun _ => Unit)
        (otPrecompSchedule (k n₀) (R n₀)) i) → Fin (k n₀) → Bool := fun v j =>
    match (v ⟨0, Finset.mem_singleton_self 0⟩).received with
    | (_, dRecv, _) => dRecv rfl j ^^ b₀ n₀ j
  refine not_otPrecomp_indistinguishableWithin_of_extract
    (fun c n => otPrecompFixedChoiceExtractDistinguisher (b₀ n)
      (if h : n = n₀ then h ▸ c else fun _ => false))
    extractV
    (fun c => funext fun _ => by simp [otPrecompFixedChoiceExtractDistinguisher, extractV])
    hadm (by simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hε)
    (fun _ _ => rfl) (fun _ _ => rfl) fun c => ?_
  have : Nonempty (R n₀) := ⟨0⟩
  dsimp only [Protocol.realJoint, extractV]
  rw [evalWith_otPrecompProtocol_of_world, PMF.map_comp]
  simp only [fixedChoiceRandomOTWorld, ProbComp.eval_uniform, pmf_norm, ↓reduceDIte]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ =>
    congrArg PMF.pure (funext fun j => ?_)
  change (c j ^^ b₀ n₀ j ^^ b₀ n₀ j) = c j
  simp

/-- Broken OT-precomputation variant in which the sender omits the `d` swap (`u j bit = m j bit +
r j bit` instead of `m j bit + r j (bit ^^ d j)`). -/
def otPrecompNoSwapProtocol (k : ℕ) (R : Type) [AddGroup R] :
    Protocol 2 (randomOTSpec k R) (otPrecompSchedule k R)
      ((batchOTSpec k R).Query ()) (fun _ => Unit) ((batchOTSpec k R).Answer ()) where
  sampleCoins _ := pure ()
  steps :=
    .oracle (fun _ _ => ()) <|
    .message (fun st₁ =>
      let ((c, _), r₀Recv) := st₁
      let (b, _) := r₀Recv 1 rfl
      otPrecompMaskChoice c b) <|
    .message (fun st₀ =>
      let (((m, _), r₀Recv), _) := st₀
      fun j bit => m j bit + (r₀Recv 0 rfl) j bit) <|
    .done fun i =>
      match i with
      | ⟨0, _⟩ => fun _ => ()
      | ⟨1, _⟩ => fun st₁ =>
        let ((((c, _), r₀Recv), _), uRecv) := st₁
        otPrecompRecover (uRecv rfl) c (r₀Recv 1 rfl).2

/-- Output-correctness failure game for `otPrecompNoSwapProtocol`. -/
@[expose] noncomputable def otPrecompNoSwapOutputErrorGame (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, AddGroup (R n)] (W : ∀ n, MultiOracleWorld (randomOTSpec (k n) (R n)))
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (_adv : Unit) (n : ℕ) : Game :=
  open scoped Classical in
  ((otPrecompNoSwapProtocol (k n) (R n)).evalWith (W n) (x n)).map fun res =>
    decide (res.2 ≠ batchOTAnswer (x n))

/-- **Omitting the `d` swap breaks output correctness (`otPrecompNoSwapProtocol`)**: for every
coordinate `j₀ : Fin (k n)` and every input `x n`, `otPrecompNoSwapOutputErrorGame` succeeds with
probability at least `(1 - (Fintype.card (R n) : ℝ)⁻¹) / 2`. -/
theorem succProbability_otPrecompNoSwapOutputError_ge {k : ℕ → ℕ} {R : ℕ → Type}
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (adv : Unit) {n : ℕ} (j₀ : Fin (k n)) :
    (1 - (Fintype.card (R n) : ℝ)⁻¹) / 2 ≤
      (Game.succProbability (otPrecompNoSwapOutputErrorGame k R
        (fun m => randomOTWorld (k m) (R m)) x adv n) : ℝ) := by
  classical
  have : Nonempty (R n) := ⟨0⟩
  let c₀ : Bool := x n 1 j₀
  let ev : (Fin (k n) → Bool → R n) × (Fin (k n) → Bool) → Bool :=
    fun p => !decide (p.1 j₀ false = p.1 j₀ true) && decide (p.2 j₀ = !c₀)
  have hle : ((PMF.uniformOfFintype _).map ev) true ≤
      otPrecompNoSwapOutputErrorGame k R (fun m => randomOTWorld (k m) (R m)) x adv n true := by
    rw [otPrecompNoSwapOutputErrorGame, Protocol.evalWith_eq]
    dsimp only [otPrecompNoSwapProtocol]
    rw [ProbComp.eval_pi_pure (fun _ => ()), PMF.pure_bind, Steps.evalWith_oracle,
      eval_randomOTWorld, randomOTDist]
    simp only [Steps.evalWith_message, Steps.evalWith_done, pmf_norm]
    change ((PMF.uniformOfFintype _).map ev) true ≤ ((PMF.uniformOfFintype _).map _) true
    refine Probability.PMF.map_true_mono _ fun ⟨r, b⟩ _ h => ?_
    simp only [ev, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at h
    refine decide_eq_true fun heq => ?_
    have hj := congrFun (congrFun heq 1) j₀
    change x n 0 j₀ c₀ + r j₀ c₀ - r j₀ (b j₀) = x n 0 j₀ c₀ at hj
    rw [add_sub_assoc, add_eq_left, sub_eq_zero, h.2] at hj
    cases hc : c₀ <;> simp only [hc, Bool.not_false, Bool.not_true] at hj <;>
      [exact h.1 hj; exact h.1 hj.symm]
  have hev : (((PMF.uniformOfFintype _).map ev) true).toReal =
      (1 - (Fintype.card (R n) : ℝ)⁻¹) / 2 := by
    have hr : ((PMF.uniformOfFintype (Fin (k n) → Bool → R n)).map
        fun r => !decide (r j₀ false = r j₀ true)) true = 1 - (Fintype.card (R n) : ℝ≥0∞)⁻¹ := by
      rw [Probability.PMF.map_not_true, ← PMF.bind_pure_comp]
      simp only [Function.comp_def]
      rw [Probability.PMF.bind_uniformOfFintype_pi_eval j₀
          fun r₀ : Bool → R n => PMF.pure (decide (r₀ false = r₀ true)),
        Probability.PMF.eval_uniformOfFintype_pi_eq_pair (by decide : false ≠ true)]
    have hb : ((PMF.uniformOfFintype (Fin (k n) → Bool)).map fun b => decide (b j₀ = !c₀)) true =
        (2 : ℝ≥0∞)⁻¹ := by
      simpa only [← PMF.bind_pure_comp, Function.comp_def, @eq_comm Bool _ (!c₀),
        Fintype.card_bool, Nat.cast_ofNat] using
        Probability.PMF.eval_uniformOfFintype_pi_eq_const (ι := Fin (k n)) (α := Bool) j₀ (!c₀)
    have hcard : (Fintype.card (R n) : ℝ≥0∞)⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [ev, pmf_norm, PMF.map]
    rw [Probability.PMF.bind_and_apply_true _ _
        (fun r : Fin (k n) → Bool → R n => !decide (r j₀ false = r j₀ true))
        (fun b : Fin (k n) → Bool => decide (b j₀ = !c₀)),
      hr, hb]
    ennreal_to_real
    ring
  rw [Game.coe_succProbability, ← hev]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle

/-- Refuting concrete output correctness of `otPrecompNoSwapProtocol` for any `Game.SuccWithin`
bound strictly below `(1 - (Fintype.card (R n₀) : ℝ)⁻¹) / 2`. -/
theorem not_otPrecompNoSwap_outputError_succWithin_of_lt {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (Within : ℕ → Resource → Unit → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource} (j₀ : Fin (k n₀))
    (hadm : Within n₀ r₀ ())
    (hε : (ε n₀ r₀ : ℝ) < (1 - (Fintype.card (R n₀) : ℝ)⁻¹) / 2) :
    ¬ Game.SuccWithin (otPrecompNoSwapOutputErrorGame k R
      (fun m => randomOTWorld (k m) (R m)) x) Within ε := fun hs =>
  not_le_of_gt hε <| (succProbability_otPrecompNoSwapOutputError_ge x () j₀).trans
    (NNReal.coe_le_coe.mpr (hs n₀ r₀ () hadm))

/-- Compromised shifted-pad Random-OT world delivering `Δ j + r j (b j)` to the receiver in
place of `r j (b j)`. -/
@[expose] noncomputable def shiftedPadRandomOTWorld (k : ℕ) (R : Type)
    [AddGroup R] [Fintype R] (Δ : Fin k → R) :
    MultiOracleWorld (randomOTSpec k R) := fun _ _ => do
  have : Nonempty R := ⟨0⟩
  let r ← ProbComp.uniform (Fin k → Bool → R)
  let b ← ProbComp.uniform (Fin k → Bool)
  return fun s => match s with
    | ⟨0, _⟩ => r
    | ⟨1, _⟩ => (b, fun j => Δ j + r j (b j))

/-- Under `shiftedPadRandomOTWorld`, whenever `Δ n j₀ ≠ 0`, `otPrecompOutputErrorGame`
succeeds with probability `1`. -/
theorem succProbability_otPrecomp_shiftedPad_outputError_eq_one {k : ℕ → ℕ} {R : ℕ → Type}
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (Δ : ∀ n, Fin (k n) → R n)
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (adv : Unit) {n : ℕ} (j₀ : Fin (k n)) (hne : Δ n j₀ ≠ 0) :
    Game.succProbability (otPrecompOutputErrorGame k R
      (fun m => shiftedPadRandomOTWorld (k m) (R m) (Δ m)) x adv n) = 1 := by
  have : Nonempty (R n) := ⟨0⟩
  rw [Game.succProbability_eq_one_iff, otPrecompOutputErrorGame,
    evalWith_otPrecompProtocol_of_world, Probability.PMF.map_eq_pure_iff]
  intro res hres
  simp only [shiftedPadRandomOTWorld] at hres
  supp_cases hres with ⟨_, ⟨r, b, rfl⟩, rfl⟩
  open scoped Classical in refine decide_eq_true fun heq => hne ?_
  have hj := congrFun (congrFun heq 1) j₀
  change x n 0 j₀ (x n 1 j₀) + r j₀ (x n 1 j₀ ^^ (x n 1 j₀ ^^ b j₀)) -
    (Δ n j₀ + r j₀ (b j₀)) = x n 0 j₀ (x n 1 j₀) at hj
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, sub_eq_add_neg, neg_add_rev, ← add_assoc,
    add_assoc (x n 0 j₀ (x n 1 j₀)), add_neg_cancel, add_zero, add_eq_left, neg_eq_zero] at hj
  exact hj

/-- Refuting concrete output correctness of `otPrecompProtocol` in `shiftedPadRandomOTWorld` for
any `Game.SuccWithin` bound `< 1` whenever `Δ n₀ j₀ ≠ 0`. -/
theorem not_otPrecomp_shiftedPad_outputError_succWithin_of_lt {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (Δ : ∀ n, Fin (k n) → R n)
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (Within : ℕ → Resource → Unit → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource} (j₀ : Fin (k n₀))
    (hne : Δ n₀ j₀ ≠ 0) (hadm : Within n₀ r₀ ()) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (otPrecompOutputErrorGame k R
      (fun m => shiftedPadRandomOTWorld (k m) (R m) (Δ m)) x) Within ε := fun hs =>
  not_le_of_gt hε <|
    (succProbability_otPrecomp_shiftedPad_outputError_eq_one Δ x () j₀ hne) ▸ hs n₀ r₀ () hadm

end Breaks

end Cslib.Crypto.Protocols.MPC
