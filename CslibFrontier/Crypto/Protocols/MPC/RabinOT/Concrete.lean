/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Crypto.Protocols.MPC.Advantage.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridGame
public import CslibFrontier.Crypto.Protocols.MPC.RabinOT.FromOT
public import CslibFrontier.Crypto.Protocols.MPC.RabinOT.ToOT
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Negligible.Exp
import CslibFrontier.Crypto.Protocols.MPC.Composition.Concrete
import CslibFrontier.Crypto.Protocols.MPC.WorldPerturbation
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.QueryCount.Uniform
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Concrete Security, World Perturbation, and Sharpness for Rabin Oblivious Transfer

This module develops resource-indexed `Game.IndistinguishableWithin` and `Game.SuccWithin`
concrete security bounds, sampling budgets, statistical composition, biased-channel stability, and
sharpness breaks for `CslibFrontier/Crypto/Protocols/MPC/RabinOT.lean`,
`CslibFrontier/Crypto/Protocols/MPC/RabinOT/FromOT.lean`, and
`CslibFrontier/Crypto/Protocols/MPC/RabinOT/ToOT.lean` (`#11047`; general `m`-party
world-perturbation lemmas reside in `CslibFrontier/Crypto/Protocols/MPC/WorldPerturbation.lean`):

1. **Client sampling budget and intrinsic Rabin-OT unpredictability (`Game.SuccWithin`):**
   * `biasedRationalRabinOTWorld a b` flips erasure coins with delivery ratio `min a b / b`
     (matching `rabinOTWorld` for `a = 1, b = 2`), and `isQueryBounded_run_biasedRabinOTWorld`
     shows a client making `c` private draws and `q` Rabin-OT queries uses at most `c + q`
     uniform draws.
   * `rabinErasureGuess_succWithin`: a corrupted sender has exact probability `1 / 2` of guessing
     whether the receiver's transfer succeeded (`isSome`), sharp against `fun _ => pure true`.
   * `rabinSenderBitGuess_succWithin` and `not_rabinSenderBitGuess_succWithin_of_lt`: on a
     uniform sender bit `b`, every unbounded receiver guessing `b` from `ans 1` succeeds with
     probability at most `3 / 4`, and `rabinOptimalBitPredictor` achieves equality `3 / 4`.
2. **Concrete `0`-error privacy and statistical substitution for `FromOT`:**
   * `otToRabin_indistinguishableWithin` and `otBoolToRabin_indistinguishableWithin` lift exact
     OT-hybrid privacy to `Game.IndistinguishableWithin` with error `0`.
   * `otToRabin_compose_indistinguishableWithin` and `otBoolToRabin_compose_indistinguishableWithin`
     bound composing with any statistical `OT` realization of error `≤ ε n` by `ε n` and
     `2 * ε n`, specializing to `crepeauRoundtrip_indistinguishableWithin` (`6 * k` Rabin calls,
     error `2 * toNNReal (2 * exp (-k / 6))`).
3. **Biased Rabin-OT channel distance (`CloseTo`):**
   * `biasedRationalRabinOTWorld a b` flips erasure coins with delivery ratio `min a b / b`,
     whose distance to `rabinOTWorld` is `|((min a b : ℕ) : ℝ) / b - 1 / 2|` unconditionally for
     all `[NeZero b]`.
4. **Concrete security, exact receiver privacy, correctness, and asymptotics for Crépeau OT:**
   * `crepeauOT_indistinguishableWithin` and `crepeauOT_indistinguishableWithin_biased` lift
     statistical semi-honest security to `Game.IndistinguishableWithin` in `rabinOTWorld`
     (`2 * exp (-k / 6)`) and in `biasedRationalRabinOTWorld`
     (`2 * exp (-k / 6) + 3 * k * |((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2|`).
   * `crepeauOT_receiverPrivacy_indistinguishableWithin` lifts exact `0`-error receiver choice-bit
     privacy against corrupted sender views `{0}`.
   * `crepeauOT_outputError_succWithin` and `crepeauOT_outputError_biased_succWithin` package
     statistical correctness as `Game.SuccWithin`, and `negligible_semiHonestAdvantage_crepeauOT` /
     `negligible_crepeauOT_outputError` establish negligibility in `k`.
5. **Sharpness and failure breaks:**
   * Zero-erasure channel `biasedRationalRabinOTWorld 1 1` allows probability-`1` sender-bit
     recovery (`succProbability = 1 > 3 / 4`), and always-erasing channel
     `biasedRationalRabinOTWorld 0 1` allows probability-`1` erasure prediction
     (`succProbability = 1 > 1 / 2`).
   * Sender-input distinguishing break for `rabinOTWorld` / `otToRabinProtocol` against a corrupt
     receiver (`advantage = 1 / 2`).
   * Deterministic zero-coin variant `otToRabinNoCoinsProtocol` breaks ideal simulation
     against `rabinOTFunctionality` with advantage `1 / 2`.

## Scope

* Positive protocol simulation results (`otToRabinSim`, `otBoolToRabinSim`, `crepeauOTSim`,
  `crepeauRoundtripSim`) use unrestricted `noncomputable` `ProbComp` simulators without `IsPPTOn`
  efficiency certificates (`#5293`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.rabinErasureGuessGame`,
  `Cslib.Crypto.Protocols.MPC.rabinSenderBitGuessGame`,
  `Cslib.Crypto.Protocols.MPC.rabinOptimalBitPredictor`: intrinsic Rabin-OT guessing games and
  optimal predictor.
* `Cslib.Crypto.Protocols.MPC.crepeauRoundtripProtocol`,
  `Cslib.Crypto.Protocols.MPC.crepeauRoundtripSim`: self-composition of `otBoolToRabinProtocol`
  with `crepeauOTProtocol k`.
* `Cslib.Crypto.Protocols.MPC.biasedRationalRabinOTWorld`: biased-erasure `MultiOracleWorld` with
  rational delivery rate `min a b / b`.
* `Cslib.Crypto.Protocols.MPC.crepeauSenderViewGame`,
  `Cslib.Crypto.Protocols.MPC.crepeauOTOutputErrorGame`: concrete sender-view and output-error
  games for `crepeauOTProtocol`.
* `Cslib.Crypto.Protocols.MPC.otToRabinNoCoinsProtocol`: deterministic zero-randomness variant
  refuting simulation without fresh receiver randomness.

## Main results

* `Cslib.Crypto.Protocols.MPC.isQueryBounded_run_biasedRabinOTWorld`: `c + q` query budget.
* `Cslib.Crypto.Protocols.MPC.rabinErasureGuess_succWithin`,
  `Cslib.Crypto.Protocols.MPC.rabinSenderBitGuess_succWithin`,
  `Cslib.Crypto.Protocols.MPC.not_rabinSenderBitGuess_succWithin_of_lt`: exact `1 / 2` and sharp
  `3 / 4` guessing bounds.
* `Cslib.Crypto.Protocols.MPC.otToRabin_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.otBoolToRabin_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.otToRabin_compose_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.otBoolToRabin_compose_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.crepeauRoundtrip_indistinguishableWithin`: concrete `FromOT` lifts
  and statistical OT substitutions.
* `Cslib.Crypto.Protocols.MPC.closeTo_rabinOTWorld_biasedRational`: exact `CloseTo` distance of
  `biasedRationalRabinOTWorld a b` from `rabinOTWorld`.
* `Cslib.Crypto.Protocols.MPC.crepeauOT_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.crepeauOT_indistinguishableWithin_biased`,
  `Cslib.Crypto.Protocols.MPC.crepeauOT_receiverPrivacy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.crepeauOT_outputError_succWithin`,
  `Cslib.Crypto.Protocols.MPC.crepeauOT_outputError_biased_succWithin`,
  `Cslib.Crypto.Protocols.MPC.negligible_semiHonestAdvantage_crepeauOT`,
  `Cslib.Crypto.Protocols.MPC.negligible_crepeauOT_outputError`: concrete and asymptotic Crépeau OT
  guarantees.
* `Cslib.Crypto.Protocols.MPC.not_rabinSenderBitGuess_biased_one_succWithin_of_lt`,
  `Cslib.Crypto.Protocols.MPC.not_rabinErasureGuess_biased_zero_succWithin_of_lt`,
  `Cslib.Crypto.Protocols.MPC.not_indistinguishableWithin_otToRabinNoCoins`: concrete
  channel and randomness counterexamples.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability Cslib.ProbComp
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open scoped ENNReal NNReal

/-! ### 1. Client sampling budget and intrinsic Rabin-OT unpredictability -/

/-- Query tuple placing sender input `b` in slot `0` and `()` in slot `1`. -/
@[expose] def rabinQuery (b : Bool) : (s : Fin 2) → rabinOTSpec.Query () s :=
  Fin.cases (motive := fun s => rabinOTSpec.Query () s) b fun _ => ()

/-- Biased-erasure Rabin-OT world with delivery probability `min a b / b` (drawing `i ← Fin b`
and delivering when `i.val < a`). For `a = 1, b = 2` its output distribution matches `rabinOTWorld`;
for `a = 0, b = 1` it always erases; for `a = 1, b = 1` it never erases. -/
@[expose] noncomputable def biasedRationalRabinOTWorld (a b : ℕ) [NeZero b] :
    MultiOracleWorld rabinOTSpec :=
  fun _ q => do
    let i ← ProbComp.uniform (Fin b)
    return rabinOTAnswer q (decide (i.val < a))

/-- Exact uniform-sampling cost of `biasedRationalRabinOTWorld a b`: each call draws from
`Fin b` (`unifFin (b - 1)`), so cost budget `n` suffices iff `cost (b - 1) ≤ n`. -/
theorem isCostBounded_biasedRationalRabinOTWorld_iff (cost : ℕ → ℕ) (a b : ℕ) [NeZero b]
    (op : rabinOTSpec.Op) (q : (s : Fin (rabinOTSpec.arity op)) → rabinOTSpec.Query op s)
    (n : ℕ) :
    OracleComp.IsCostBounded cost (biasedRationalRabinOTWorld a b op q) n ↔ cost (b - 1) ≤ n := by
  have hcard : Fintype.card (Fin b) - 1 = b - 1 := by rw [Fintype.card_fin]
  dsimp only [biasedRationalRabinOTWorld]
  rw [ProbComp.isCostBounded_uniform_bind_iff, hcard]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ => .pure _ _⟩⟩

/-- Exact unit-query threshold for `biasedRationalRabinOTWorld a b`: each activation makes
`1` uniform query. -/
theorem isQueryBounded_biasedRationalRabinOTWorld_iff (a b : ℕ) [NeZero b] (op : rabinOTSpec.Op)
    (q : (s : Fin (rabinOTSpec.arity op)) → rabinOTSpec.Query op s) (n : ℕ) :
    (biasedRationalRabinOTWorld a b op q).IsQueryBounded n ↔ 1 ≤ n :=
  isCostBounded_biasedRationalRabinOTWorld_iff (fun _ => 1) a b op q n

/-- Running a `ProbOracleComp rabinOTSpec.toOracleSpec` client making at most `c` private uniform
draws and `q` Rabin-OT queries against `biasedRationalRabinOTWorld a b` yields a closed `ProbComp`
making at most `c + q` uniform sampling queries. -/
theorem isQueryBounded_run_biasedRabinOTWorld {α : Type} (a b : ℕ) [NeZero b]
    {program : ProbOracleComp rabinOTSpec.toOracleSpec α} {c q : ℕ}
    (hcoin : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) program c)
    (hq : program.IsQueryBounded q) :
    (ProbOracleComp.run program fun r => biasedRationalRabinOTWorld a b r.1 r.2).IsQueryBounded
      (c + q) := by
  have hq' : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) program q := by
    refine hq.of_le fun r => ?_
    cases r <;> simp
  have hsum : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 1)) program (c + q) :=
    (hcoin.add hq').of_le fun r => by cases r <;> simp
  refine hsum.interpret fun r => ?_
  cases r with
  | inl m => exact ProbComp.isQueryBounded_unifFin m
  | inr req =>
    exact (isQueryBounded_biasedRationalRabinOTWorld_iff a b req.1 req.2 1).mpr le_rfl

/-- Concrete game where a corrupted sender with input `b` guesses whether the receiver obtained
`some b` (`true`) or an erasure (`false`) in `W`. -/
@[expose] noncomputable def rabinErasureGuessGame (W : MultiOracleWorld rabinOTSpec)
    (b : ℕ → Bool) (A : (n : ℕ) → Unit → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let ans ← W () (rabinQuery (b n))
    let g ← A n ()
    return g == (ans 1).isSome

/-- Against `rabinOTWorld`, every sender predictor `A : Unit → ProbComp Bool` succeeds with exact
probability `1 / 2`. -/
theorem succProbability_rabinErasureGuessGame (b : ℕ → Bool)
    (A : (n : ℕ) → Unit → ProbComp Bool) (n : ℕ) :
    Game.succProbability (rabinErasureGuessGame rabinOTWorld b A n) = (1 / 2 : ℝ≥0) := by
  dsimp only [rabinErasureGuessGame, Game.succProbability]
  rw [ProbComp.eval_bind, eval_rabinOTWorld, PMF.bind_map]
  dsimp only [Function.comp_def]
  simp_rw [ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.bind_comm]
  simp only [PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat]
  have hisSome : ∀ u : Bool,
      (rabinOTAnswer (rabinQuery (b n)) u 1).isSome = u := fun u => by cases u <;> rfl
  simp_rw [hisSome]
  have hinner : ∀ g : Bool,
      (∑' u : Bool, (2 : ℝ≥0∞)⁻¹ * if true = (g == u) then 1 else 0) =
        (2 : ℝ≥0∞)⁻¹ := fun g => by
    rw [tsum_bool]
    cases g <;> simp
  simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have h2 : (2 : ℝ≥0∞).toNNReal = 2 := rfl
  norm_num [ENNReal.toNNReal_inv, h2]

/-- Concrete `1 / 2` unpredictability (`Game.SuccWithin`) of the receiver's erasure event against a
corrupted sender in `rabinOTWorld`, over arbitrary `{Resource, Within}`. -/
theorem rabinErasureGuess_succWithin {Resource : Type*} (b : ℕ → Bool)
    (Within : ℕ → Resource → ((n : ℕ) → Unit → ProbComp Bool) → Prop) :
    Game.SuccWithin (rabinErasureGuessGame rabinOTWorld b) Within (fun _ _ => (1 / 2 : ℝ≥0)) :=
  fun n _ A _ => (succProbability_rabinErasureGuessGame b A n).le

/-- Concrete game where a corrupted receiver guesses a uniformly random sender input `b ← Bool` from
its Rabin-OT answer `ans 1 : Option Bool` in world `W`. -/
@[expose] noncomputable def rabinSenderBitGuessGame (W : MultiOracleWorld rabinOTSpec)
    (A : (n : ℕ) → Option Bool → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let b ← ProbComp.uniform Bool
    let ans ← W () (rabinQuery b)
    let g ← A n (ans 1)
    return g == b

/-- Optimal corrupted-receiver predictor for `rabinSenderBitGuessGame`: outputs the received bit
when not erased, and defaults to `false` on `none`. -/
@[expose] noncomputable def rabinOptimalBitPredictor (_n : ℕ) (y : Option Bool) : ProbComp Bool :=
  pure (y.getD false)

/-- Against `rabinOTWorld`, every corrupted receiver `A : Option Bool → ProbComp Bool` succeeds at
guessing a uniform sender bit `b` with probability at most `3 / 4`. -/
theorem succProbability_rabinSenderBitGuessGame_le (A : (n : ℕ) → Option Bool → ProbComp Bool)
    (n : ℕ) :
    Game.succProbability (rabinSenderBitGuessGame rabinOTWorld A n) ≤ (3 / 4 : ℝ≥0) := by
  dsimp only [rabinSenderBitGuessGame, Game.succProbability]
  rw [ProbComp.eval_bind, ProbComp.eval_uniform]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  have hmap : ∀ b : Bool,
      ProbComp.eval (rabinOTWorld () (rabinQuery b)) =
      (PMF.uniformOfFintype Bool).map (rabinOTAnswer (rabinQuery b)) :=
    fun b => eval_rabinOTWorld (rabinQuery b)
  simp_rw [hmap, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm]
  have htrue :
      (∑' b : Bool, (PMF.uniformOfFintype Bool b) *
        (ProbComp.eval (A n (rabinOTAnswer (rabinQuery b) true 1))).bind
          (fun g => PMF.pure (g == b)) true) ≤ 1 := by
    calc _ ≤ ∑' b : Bool, PMF.uniformOfFintype Bool b :=
          tsum_le_tsum (fun b => mul_le_of_le_one_right zero_le (PMF.coe_le_one _ true))
      _ = 1 := (PMF.uniformOfFintype Bool).tsum_coe
  have hfalse :
      (∑' b : Bool, (PMF.uniformOfFintype Bool b) *
        (ProbComp.eval (A n (rabinOTAnswer (rabinQuery b) false 1))).bind
          (fun g => PMF.pure (g == b)) true) = (2 : ℝ≥0∞)⁻¹ := by
    have hnone : ∀ b : Bool, rabinOTAnswer (rabinQuery b) false 1 = none := fun _ => rfl
    simp_rw [hnone]
    rw [tsum_bool]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      PMF.bind_apply, PMF.pure_apply, ← mul_add]
    rw [tsum_bool, tsum_bool]
    simp only [beq_self_eq_true, Bool.true_beq, Bool.false_beq, Bool.not_true, Bool.true_eq_false,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    have hp := (ProbComp.eval (A n none)).tsum_coe
    rw [tsum_bool] at hp
    rw [hp, mul_one]
  rw [← ENNReal.coe_le_coe]
  refine (ENNReal.coe_toNNReal_le_self).trans ?_
  rw [PMF.bind_apply, tsum_bool]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  rw [PMF.bind_apply, PMF.bind_apply]
  calc _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * 1 :=
        add_le_add (le_of_eq (congrArg _ hfalse)) (mul_le_mul_of_nonneg_left htrue zero_le)
    _ = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.coe_inv_two, ← ENNReal.coe_one, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
          ← ENNReal.coe_add]
        exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by norm_num)

/-- Concrete `3 / 4` sender-bit unpredictability (`Game.SuccWithin`) against every unbounded
corrupted receiver in `rabinOTWorld`, over arbitrary `{Resource, Within}`. -/
theorem rabinSenderBitGuess_succWithin {Resource : Type*}
    (Within : ℕ → Resource → ((n : ℕ) → Option Bool → ProbComp Bool) → Prop) :
    Game.SuccWithin (rabinSenderBitGuessGame rabinOTWorld) Within (fun _ _ => (3 / 4 : ℝ≥0)) :=
  fun n _ A _ => succProbability_rabinSenderBitGuessGame_le A n

/-- `rabinOptimalBitPredictor` achieves exact success probability `3 / 4` in
`rabinSenderBitGuessGame rabinOTWorld`. -/
theorem succProbability_rabinSenderBitGuessGame_optimal (n : ℕ) :
    Game.succProbability (rabinSenderBitGuessGame rabinOTWorld rabinOptimalBitPredictor n) =
      (3 / 4 : ℝ≥0) := by
  dsimp only [rabinSenderBitGuessGame, rabinOptimalBitPredictor, Game.succProbability]
  rw [ProbComp.eval_bind, ProbComp.eval_uniform]
  have hmap : ∀ b : Bool,
      ProbComp.eval (rabinOTWorld () (rabinQuery b)) =
      (PMF.uniformOfFintype Bool).map (rabinOTAnswer (rabinQuery b)) :=
    fun b => eval_rabinOTWorld (rabinQuery b)
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  simp_rw [hmap, PMF.bind_map, Function.comp_def]
  have hopt : ∀ (b u : Bool),
      (rabinOTAnswer (rabinQuery b) u 1).getD false = if u then b else false :=
    fun b u => by cases b <;> cases u <;> rfl
  simp only [PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, hopt]
  rw [tsum_bool, tsum_bool, tsum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.false_beq, Bool.not_true,
    mul_one]
  rw [show (if true = false then (1 : ℝ≥0∞) else 0) = 0 from rfl, mul_zero, zero_add]
  have hval : (2 : ℝ≥0∞)⁻¹ * (2⁻¹ + 2⁻¹) + 2⁻¹ * 2⁻¹ = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_inv_two, ← ENNReal.coe_add, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
      ← ENNReal.coe_add]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by norm_num)
  rw [hval, ENNReal.toNNReal_coe]

/-- The `3 / 4` bound for `rabinSenderBitGuessGame rabinOTWorld` is sharp: any resource class
admitting `rabinOptimalBitPredictor` at `(n₀, r₀)` refutes every bound `< 3 / 4`. -/
theorem not_rabinSenderBitGuess_succWithin_of_lt {Resource : Type*}
    (Within : ℕ → Resource → ((n : ℕ) → Option Bool → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hadm : Within n₀ r₀ rabinOptimalBitPredictor) (hε : ε n₀ r₀ < 3 / 4) :
    ¬ Game.SuccWithin (rabinSenderBitGuessGame rabinOTWorld) Within ε := by
  rw [← Game.indistinguishableWithin_pure_false_iff]
  refine Game.IndistinguishableWithin.not_of_lt n₀ r₀ rabinOptimalBitPredictor hadm ?_
  simpa [succProbability_rabinSenderBitGuessGame_optimal n₀] using hε

/-! ### 2. Concrete `FromOT` lifts and statistical OT substitution -/

/-- Exact `0`-error concrete semi-honest security of `otToRabinProtocol` in `otWorld (Option Bool)`
against arbitrary `{Resource, Within}` (with uncertified `noncomputable` simulator `otToRabinSim`,
`#5293`). -/
theorem otToRabin_indistinguishableWithin {Resource : Type*} (I : Finset (Fin 2))
    (Within : ℕ → Resource →
      JointDistinguisher (seqBatchOTSchedule 1 (Option Bool)) (rabinOTSpec.Query ())
        RabinOTCoins (rabinOTSpec.Answer ()) I → Prop)
    (x : (i : Fin 2) → rabinOTSpec.Query () i) :
    Game.IndistinguishableWithin
      (jointIdealGame rabinOTFunctionality I (otToRabinSim I) x)
      (jointRealGame otToRabinProtocol (otWorld (Option Bool)) I x)
      Within (fun _ _ => 0) :=
  perfectSemiHonestPrivate_indistinguishableWithin perfectSemiHonestPrivate_otToRabin I Within x

/-- Exact `0`-error concrete semi-honest security of `otBoolToRabinProtocol` in `otWorld Bool`
against arbitrary `{Resource, Within}` (with uncertified `noncomputable` simulator
`otBoolToRabinSim`, `#5293`). -/
theorem otBoolToRabin_indistinguishableWithin {Resource : Type*} (I : Finset (Fin 2))
    (Within : ℕ → Resource →
      JointDistinguisher (seqBatchOTSchedule 2 Bool) (rabinOTSpec.Query ())
        RabinOTCoins (rabinOTSpec.Answer ()) I → Prop)
    (x : (i : Fin 2) → rabinOTSpec.Query () i) :
    Game.IndistinguishableWithin
      (jointIdealGame rabinOTFunctionality I (otBoolToRabinSim I) x)
      (jointRealGame otBoolToRabinProtocol (otWorld Bool) I x)
      Within (fun _ _ => 0) :=
  perfectSemiHonestPrivate_indistinguishableWithin perfectSemiHonestPrivate_otBoolToRabin I Within x

/-- Replacing the single `otSpec (Option Bool)` call of `otToRabinProtocol` by any protocol `Sub n`
with semi-honest advantage at most `ε n` yields concrete `Game.IndistinguishableWithin` advantage at
most `ε n` over arbitrary `{Resource, Within}`. -/
theorem otToRabin_compose_indistinguishableWithin {Resource : Type*}
    {spec₂ : ℕ → MultiOracleSpec} {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)}
    {Coins₂ : (n : ℕ) → Fin 2 → Type} (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) ((otSpec (Option Bool)).Query ())
      (Coins₂ n) ((otSpec (Option Bool)).Answer ()))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) ((otSpec (Option Bool)).Query ()) (Coins₂ n)
        ((otSpec (Option Bool)).Answer ()) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → rabinOTSpec.Query () i)
    (ε : ℕ → ℝ≥0)
    (hε : ∀ n J q d,
      semiHonestAdvantage (Sub n) (W₂ n) (otWorld (Option Bool) ()) J (S₂ n J) q d ≤ ε n)
    (Within : ℕ → Resource →
      ((n : ℕ) → JointDistinguisher
        (Schedule.compose (fun _ => sc₂ n) (seqBatchOTSchedule 1 (Option Bool)))
        (rabinOTSpec.Query ())
        (Schedule.ComposedCoins (fun _ => Coins₂ n) RabinOTCoins
          (seqBatchOTSchedule 1 (Option Bool)))
        (rabinOTSpec.Answer ()) I) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => jointIdealGame rabinOTFunctionality I
        (composeSim otToRabinProtocol (otToRabinSim I) fun _ => S₂ n) (x n) (D n) n)
      (fun D n => jointRealGame (otToRabinProtocol.compose fun _ => Sub n) (W₂ n) I
        (x n) (D n) n)
      Within (fun n _ => ε n) := by
  intro n _ D _
  have hcomp := semiHonestAdvantage_compose_le_add_mul otToRabinProtocol (otWorld (Option Bool))
    (W₂ n) rabinOTFunctionality I (otToRabinSim I) (fun _ => Sub n) (fun _ => S₂ n) (ε n)
    (fun _ => hε n) (x n) (D n)
  rw [perfectSemiHonestPrivate_otToRabin.semiHonestAdvantage_eq_zero, zero_add] at hcomp
  have horacle : (seqBatchOTSchedule 1 (Option Bool)).oracleRounds = 1 :=
    oracleRounds_seqBatchOTSchedule 1 (Option Bool)
  rw [horacle, Nat.cast_one, one_mul] at hcomp
  exact hcomp

/-- Replacing both `otSpec Bool` calls of `otBoolToRabinProtocol` by any protocol `Sub n` with
semi-honest advantage at most `ε n` yields concrete `Game.IndistinguishableWithin` advantage at
most `2 * ε n` over arbitrary `{Resource, Within}`. -/
theorem otBoolToRabin_compose_indistinguishableWithin {Resource : Type*}
    {spec₂ : ℕ → MultiOracleSpec} {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)}
    {Coins₂ : (n : ℕ) → Fin 2 → Type} (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) ((otSpec Bool).Query ())
      (Coins₂ n) ((otSpec Bool).Answer ()))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) ((otSpec Bool).Query ()) (Coins₂ n)
        ((otSpec Bool).Answer ()) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → rabinOTSpec.Query () i)
    (ε : ℕ → ℝ≥0)
    (hε : ∀ n J q d,
      semiHonestAdvantage (Sub n) (W₂ n) (otWorld Bool ()) J (S₂ n J) q d ≤ ε n)
    (Within : ℕ → Resource →
      ((n : ℕ) → JointDistinguisher
        (Schedule.compose (fun _ => sc₂ n) (seqBatchOTSchedule 2 Bool))
        (rabinOTSpec.Query ())
        (Schedule.ComposedCoins (fun _ => Coins₂ n) RabinOTCoins
          (seqBatchOTSchedule 2 Bool))
        (rabinOTSpec.Answer ()) I) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => jointIdealGame rabinOTFunctionality I
        (composeSim otBoolToRabinProtocol (otBoolToRabinSim I) fun _ => S₂ n) (x n) (D n) n)
      (fun D n => jointRealGame (otBoolToRabinProtocol.compose fun _ => Sub n) (W₂ n) I
        (x n) (D n) n)
      Within (fun n _ => 2 * ε n) := by
  intro n _ D _
  have hcomp := semiHonestAdvantage_compose_le_add_mul otBoolToRabinProtocol (otWorld Bool)
    (W₂ n) rabinOTFunctionality I (otBoolToRabinSim I) (fun _ => Sub n) (fun _ => S₂ n) (ε n)
    (fun _ => hε n) (x n) (D n)
  rw [perfectSemiHonestPrivate_otBoolToRabin.semiHonestAdvantage_eq_zero, zero_add] at hcomp
  have horacle : (seqBatchOTSchedule 2 Bool).oracleRounds = 2 :=
    oracleRounds_seqBatchOTSchedule 2 Bool
  rw [horacle, Nat.cast_ofNat] at hcomp
  exact hcomp

/-- Self-composition realizing Rabin-OT from `6 * k` Rabin-OT calls via `otBoolToRabinProtocol`
and `crepeauOTProtocol k`. -/
@[expose] noncomputable def crepeauRoundtripProtocol (k : ℕ) :=
  otBoolToRabinProtocol.compose fun _ => crepeauOTProtocol k

/-- Composed coalition simulator for `crepeauRoundtripProtocol k`. -/
@[expose] noncomputable def crepeauRoundtripSim (k : ℕ) (I : Finset (Fin 2)) :=
  composeSim otBoolToRabinProtocol (otBoolToRabinSim I) fun _ => crepeauOTSim k

/-- `crepeauRoundtripProtocol k` makes exactly `6 * k` Rabin-OT calls. -/
@[simp] theorem oracleRounds_crepeauRoundtrip (k : ℕ) :
    (Schedule.compose (fun _ => crepeauOTSchedule k) (seqBatchOTSchedule 2 Bool)).oracleRounds =
      6 * k := by
  rw [Schedule.oracleRounds_compose_const _ _ _ (fun _ => oracleRounds_crepeauOTSchedule k),
    oracleRounds_seqBatchOTSchedule]
  ring

/-- Concrete statistical semi-honest security of `crepeauRoundtripProtocol (k n)` in
`rabinOTWorld`: distinguishing advantage is at most `2 * Real.toNNReal (2 * Real.exp (-k n / 6))`
over arbitrary `{Resource, Within}`. -/
theorem crepeauRoundtrip_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → rabinOTSpec.Query () i)
    (Within : ℕ → Resource →
      ((n : ℕ) → JointDistinguisher
        (Schedule.compose (fun _ => crepeauOTSchedule (k n)) (seqBatchOTSchedule 2 Bool))
        (rabinOTSpec.Query ())
        (Schedule.ComposedCoins (fun _ => CrepeauCoins (k n)) RabinOTCoins
          (seqBatchOTSchedule 2 Bool))
        (rabinOTSpec.Answer ()) I) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => jointIdealGame rabinOTFunctionality I (crepeauRoundtripSim (k n) I)
        (x n) (D n) n)
      (fun D n => jointRealGame (crepeauRoundtripProtocol (k n)) rabinOTWorld I (x n) (D n) n)
      Within (fun n _ => 2 * Real.toNNReal (2 * Real.exp (-(k n : ℝ) / 6))) :=
  otBoolToRabin_compose_indistinguishableWithin (fun _ => rabinOTWorld)
    (fun n => crepeauOTProtocol (k n)) (fun n => crepeauOTSim (k n)) I x
    (fun n => Real.toNNReal (2 * Real.exp (-(k n : ℝ) / 6)))
    (fun n J q d =>
      NNReal.coe_le_coe.mp <| (semiHonestAdvantage_crepeauOT_le (k n) J q d).trans_eq
        (Real.coe_toNNReal _ (by positivity)).symm)
    Within

/-! ### 3. Biased Rabin-OT channel distance (`CloseTo`) -/

/-- Exact `CloseTo` statistical distance `|((min a b : ℕ) : ℝ) / b - 1 / 2|` between
`rabinOTWorld` and `biasedRationalRabinOTWorld a b` for every `a b : ℕ` with `[NeZero b]`. -/
theorem closeTo_rabinOTWorld_biasedRational (a b : ℕ) [NeZero b]
    (q : (s : Fin 2) → rabinOTSpec.Query () s) :
    CloseTo (ProbComp.eval (rabinOTWorld () q))
      (ProbComp.eval (biasedRationalRabinOTWorld a b () q))
      (ENNReal.ofReal |((min a b : ℕ) : ℝ) / b - 1 / 2|) := by
  have hmap : ProbComp.eval (biasedRationalRabinOTWorld a b () q) =
      ((PMF.uniformOfFintype (Fin b)).map fun i : Fin b => decide (i.val < a)).map
        (rabinOTAnswer q) := by
    dsimp only [biasedRationalRabinOTWorld]
    rw [ProbComp.eval_bind, ProbComp.eval_uniform]
    simp_rw [ProbComp.eval_pure]
    change PMF.map ((rabinOTAnswer q) ∘ fun i : Fin b => decide (i.val < a))
      (PMF.uniformOfFintype (Fin b)) = _
    exact (PMF.map_comp _ _ _).symm
  rw [eval_rabinOTWorld, hmap]
  refine CloseTo.map ?_ (rabinOTAnswer q)
  rw [Game.closeTo_iff_coe_advantage_le, ← ENNReal.ofReal_coe_nnreal, Game.coe_advantage]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (Game.succProbability (PMF.uniformOfFintype Bool) : ℝ) = 1 / 2 := by
    simp [Game.succProbability, ENNReal.toNNReal_ofNat]
  have h2 : (Game.succProbability ((PMF.uniformOfFintype (Fin b)).map fun i : Fin b =>
      decide (i.val < a)) : ℝ) = ((min a b : ℕ) : ℝ) / b := by
    rw [Game.coe_succProbability, Probability.uniformFin_decide_lt, Nat.min_comm,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [h1, h2, abs_sub_comm]

/-! ### 4. Concrete security, exact receiver privacy, correctness, and asymptotics for Crépeau OT -/

/-- Concrete statistical semi-honest security (`Game.IndistinguishableWithin`) of
`crepeauOTProtocol (k n)` in `rabinOTWorld`, with error `2 * exp (-k n / 6)` over arbitrary
`{Resource, Within}` (`#5293`: uncertified `noncomputable` simulator `crepeauOTSim`). -/
theorem crepeauOT_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (s : Fin 2) → (otSpec Bool).Query () s)
    (Within : ℕ → Resource →
      ((n : ℕ) → JointDistinguisher (crepeauOTSchedule (k n)) ((otSpec Bool).Query ())
        (CrepeauCoins (k n)) ((otSpec Bool).Answer ()) I) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => jointIdealGame (otWorld Bool ()) I (crepeauOTSim (k n) I) (x n) (D n) n)
      (fun D n => jointRealGame (crepeauOTProtocol (k n)) rabinOTWorld I (x n) (D n) n)
      Within (fun n _ => Real.toNNReal (2 * Real.exp (-(k n : ℝ) / 6))) := by
  intro n _ D _
  exact NNReal.coe_le_coe.mp <| (semiHonestAdvantage_crepeauOT_le (k n) I (x n) (D n)).trans_eq
    (Real.coe_toNNReal _ (by positivity)).symm

/-- Concrete statistical semi-honest security of `crepeauOTProtocol (k n)` over a biased Rabin-OT
channel `biasedRationalRabinOTWorld (a n) (b n)`: total advantage is bounded unconditionally by
`2 * exp (-k n / 6) + 3 * k n * |((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2|`. -/
theorem crepeauOT_indistinguishableWithin_biased {Resource : Type*} (k a b : ℕ → ℕ)
    [∀ n, NeZero (b n)] (I : Finset (Fin 2))
    (x : (n : ℕ) → (s : Fin 2) → (otSpec Bool).Query () s)
    (Within : ℕ → Resource →
      ((n : ℕ) → JointDistinguisher (crepeauOTSchedule (k n)) ((otSpec Bool).Query ())
        (CrepeauCoins (k n)) ((otSpec Bool).Answer ()) I) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => jointIdealGame (otWorld Bool ()) I (crepeauOTSim (k n) I) (x n) (D n) n)
      (fun D n => jointRealGame (crepeauOTProtocol (k n))
        (biasedRationalRabinOTWorld (a n) (b n)) I (x n) (D n) n)
      Within (fun n _ =>
        Real.toNNReal (2 * Real.exp (-(k n : ℝ) / 6)) +
          (3 * k n : ℝ≥0) * ⟨|((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2|, abs_nonneg _⟩) := by
  intro n _ D _
  let δ : ℝ≥0 := ⟨|((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2|, abs_nonneg _⟩
  have hclose : ∀ op q, CloseTo (ProbComp.eval (rabinOTWorld op q))
      (ProbComp.eval (biasedRationalRabinOTWorld (a n) (b n) op q)) (δ : ℝ≥0∞) :=
    fun op q => by
      obtain rfl := PUnit.ext op ()
      have hδ : (δ : ℝ≥0∞) = ENNReal.ofReal |((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2| :=
        (ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)).symm
      rw [hδ]
      exact closeTo_rabinOTWorld_biasedRational (a n) (b n) q
  have hadv := semiHonestAdvantage_le_add_mul_of_oracleCloseTo (crepeauOTProtocol (k n))
    rabinOTWorld (biasedRationalRabinOTWorld (a n) (b n)) (otWorld Bool ()) I
    (crepeauOTSim (k n) I) (x n) (D n) hclose
  rw [oracleRounds_crepeauOTSchedule] at hadv
  refine hadv.trans (add_le_add ?_ (le_of_eq (by push_cast [δ]; ring)))
  exact NNReal.coe_le_coe.mp <| (semiHonestAdvantage_crepeauOT_le (k n) I (x n) (D n)).trans_eq
    (Real.coe_toNNReal _ (by positivity)).symm

/-- Concrete corrupted-sender (`I = {0}`) view-only distinguishing game for `crepeauOTProtocol` on
sender input `(m₀, m₁)` and receiver choice bit `c`. -/
@[expose] noncomputable def crepeauSenderViewGame (k : ℕ → ℕ) (m₀ m₁ : ℕ → Bool) (c : Bool)
    (D : (n : ℕ) → ((i : ({0} : Finset (Fin 2))) →
      PartyView ((otSpec Bool).Query ()) (CrepeauCoins (k n)) (crepeauOTSchedule (k n)) i) →
      ProbComp Bool)
    (n : ℕ) : Game :=
  (((crepeauOTProtocol (k n)).realJoint rabinOTWorld {0}
      (Fin.cases (motive := fun i => (otSpec Bool).Query () i) (m₀ n, m₁ n) (fun _ => c))).map
      Prod.fst).bind
    fun v => ProbComp.eval (D n v)

/-- Exact (`0`-error) concrete receiver choice-bit privacy against any corrupted sender observing
its view (`I = {0}`) in `crepeauOTProtocol (k n)`, over arbitrary `{Resource, Within}`. -/
theorem crepeauOT_receiverPrivacy_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (m₀ m₁ : ℕ → Bool)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : ({0} : Finset (Fin 2))) →
        PartyView ((otSpec Bool).Query ()) (CrepeauCoins (k n)) (crepeauOTSchedule (k n)) i) →
        ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (crepeauSenderViewGame k m₀ m₁ false)
      (crepeauSenderViewGame k m₀ m₁ true)
      Within (fun _ _ => 0) := by
  intro n _ D _
  dsimp only [crepeauSenderViewGame]
  rw [crepeauOT_receiverPrivacy_exact (k n) (m₀ n) (m₁ n), Game.advantage_self]

/-- Concrete correctness-failure game for `crepeauOTProtocol (k n)` in world `W n`: returns `true`
iff the receiver output differs from `otOutputs (x n) 1`. -/
@[expose] noncomputable def crepeauOTOutputErrorGame (k : ℕ → ℕ)
    (W : (n : ℕ) → MultiOracleWorld rabinOTSpec)
    (x : (n : ℕ) → (i : Fin 2) → (otSpec Bool).Query () i) (_adv : Unit) (n : ℕ) : Game :=
  ((crepeauOTProtocol (k n)).evalWith (W n) (x n)).map fun r =>
    ((show Bool from r.2 1) != (show Bool from otOutputs (x n) 1))

private theorem succProbability_crepeauOTOutputErrorGame (k : ℕ → ℕ)
    (W : (n : ℕ) → MultiOracleWorld rabinOTSpec)
    (x : (n : ℕ) → (i : Fin 2) → (otSpec Bool).Query () i) (n : ℕ) :
    (Game.succProbability (crepeauOTOutputErrorGame k W x () n) : ℝ) ≤
      (((crepeauOTProtocol (k n)).evalWith (W n) (x n)).toOuterMeasure
        {r | r.2 ≠ otOutputs (x n)}).toReal := by
  have hle : ((Game.succProbability (crepeauOTOutputErrorGame k W x () n) : ℝ≥0) : ℝ≥0∞) ≤
      ((crepeauOTProtocol (k n)).evalWith (W n) (x n)).toOuterMeasure
        {r | r.2 ≠ otOutputs (x n)} := by
    dsimp only [Game.succProbability, crepeauOTOutputErrorGame]
    refine ENNReal.coe_toNNReal_le_self.trans ?_
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    refine MeasureTheory.OuterMeasure.mono _ fun r hr => ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ne_eq] at hr ⊢
    intro heq
    rw [heq] at hr
    change ((show Bool from otOutputs (x n) 1) != (show Bool from otOutputs (x n) 1)) = true
      at hr
    rw [bne_self_eq_false] at hr
    exact Bool.noConfusion hr
  ennreal_to_real using hle

/-- Concrete statistical correctness (`Game.SuccWithin`) of `crepeauOTProtocol (k n)` in
`rabinOTWorld`: output mismatch probability is at most `2 * exp (-k n / 6)`. -/
theorem crepeauOT_outputError_succWithin {Resource : Type*} (k : ℕ → ℕ)
    (x : (n : ℕ) → (i : Fin 2) → (otSpec Bool).Query () i)
    (Within : ℕ → Resource → Unit → Prop) :
    Game.SuccWithin (crepeauOTOutputErrorGame k (fun _ => rabinOTWorld) x) Within
      (fun n _ => Real.toNNReal (2 * Real.exp (-(k n : ℝ) / 6))) := by
  intro n _ _ _
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
  exact (succProbability_crepeauOTOutputErrorGame k (fun _ => rabinOTWorld) x n).trans
    (crepeauOT_output_error_le (k n) (x n))

/-- Concrete statistical correctness (`Game.SuccWithin`) of `crepeauOTProtocol (k n)` in the biased
channel `biasedRationalRabinOTWorld (a n) (b n)`: output mismatch probability is at most
`2 * exp (-k n / 6) + 3 * k n * |((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2|` unconditionally. -/
theorem crepeauOT_outputError_biased_succWithin {Resource : Type*} (k a b : ℕ → ℕ)
    [∀ n, NeZero (b n)]
    (x : (n : ℕ) → (i : Fin 2) → (otSpec Bool).Query () i)
    (Within : ℕ → Resource → Unit → Prop) :
    Game.SuccWithin
      (crepeauOTOutputErrorGame k (fun n => biasedRationalRabinOTWorld (a n) (b n)) x)
      Within (fun n _ =>
        Real.toNNReal (2 * Real.exp (-(k n : ℝ) / 6)) +
          (3 * k n : ℝ≥0) * ⟨|((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2|, abs_nonneg _⟩) := by
  intro n _ u _
  rcases u with ⟨⟩
  have hclose := closeTo_evalWith_of_oracle (crepeauOTProtocol (k n)) rabinOTWorld
    (biasedRationalRabinOTWorld (a n) (b n))
    (ENNReal.ofReal |((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2|)
    (fun op q => by
      obtain rfl := PUnit.ext op ()
      exact closeTo_rabinOTWorld_biasedRational (a n) (b n) q)
    (x n)
  rw [oracleRounds_crepeauOTSchedule] at hclose
  have hcloseReal :
      CloseTo ((crepeauOTProtocol (k n)).evalWith rabinOTWorld (x n))
        ((crepeauOTProtocol (k n)).evalWith (biasedRationalRabinOTWorld (a n) (b n)) (x n))
        (ENNReal.ofReal ((3 * k n : ℝ) * |((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2|)) := by
    refine hclose.mono (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    push_cast
    simp
  have hdiff := hcloseReal.symm.abs_toReal_sub_le (by positivity) {r | r.2 ≠ otOutputs (x n)}
  have hbase := crepeauOT_output_error_le (k n) (x n)
  have hprob := succProbability_crepeauOTOutputErrorGame k
    (fun n => biasedRationalRabinOTWorld (a n) (b n)) x n
  have h1 : (Game.succProbability
      (crepeauOTOutputErrorGame k (fun n => biasedRationalRabinOTWorld (a n) (b n)) x () n) : ℝ) ≤
      2 * Real.exp (-(k n : ℝ) / 6) +
        (3 * (k n : ℝ)) * |((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2| := by
    linarith [(abs_le.mp hdiff).2]
  have hle2 : ((Real.toNNReal (2 * Real.exp (-(k n : ℝ) / 6)) : ℝ≥0) : ℝ) =
      2 * Real.exp (-(k n : ℝ) / 6) :=
    Real.coe_toNNReal _ (by positivity)
  have hcoe :
      ((Real.toNNReal (2 * Real.exp (-(k n : ℝ) / 6)) +
          (3 * k n : ℝ≥0) *
            ⟨|((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2|, abs_nonneg _⟩ : ℝ≥0) : ℝ) =
        2 * Real.exp (-(k n : ℝ) / 6) +
          (3 * (k n : ℝ)) * |((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2| := by
    push_cast
    rw [hle2]
    rfl
  rw [← NNReal.coe_le_coe]
  exact h1.trans_eq hcoe.symm

/-- Asymptotic negligibility of `crepeauOTProtocol k` semi-honest distinguishing advantage in `k`
uniformly over arbitrary input and unbounded distinguisher families (with uncertified
`noncomputable` simulator `crepeauOTSim`, `#5293`). -/
theorem negligible_semiHonestAdvantage_crepeauOT (I : Finset (Fin 2))
    (x : (k : ℕ) → (s : Fin 2) → (otSpec Bool).Query () s)
    (D : (k : ℕ) → ((i : I) → PartyView ((otSpec Bool).Query ()) (CrepeauCoins k)
      (crepeauOTSchedule k) i) × ((i : Fin 2) → (otSpec Bool).Answer () i) → ProbComp Bool) :
    Negligible fun k => semiHonestAdvantage (crepeauOTProtocol k) rabinOTWorld (otWorld Bool ()) I
      (crepeauOTSim k I) (x k) (D k) :=
  negligible_of_coe_le (negligible_toNNReal_mul_exp_neg_div 2 (by norm_num)) fun k =>
    semiHonestAdvantage_crepeauOT_le k I (x k) (D k)

/-- Asymptotic negligibility of `crepeauOTProtocol k` correctness failure probability in `k`. -/
theorem negligible_crepeauOT_outputError
    (x : (k : ℕ) → (i : Fin 2) → (otSpec Bool).Query () i) :
    Negligible fun k => Game.succProbability
      (crepeauOTOutputErrorGame id (fun _ => rabinOTWorld) x () k) :=
  negligible_of_coe_le (negligible_toNNReal_mul_exp_neg_div 2 (by norm_num)) fun k =>
    (succProbability_crepeauOTOutputErrorGame id (fun _ => rabinOTWorld) x k).trans
      (crepeauOT_output_error_le k (x k))

/-! ### 5. Sharpness and channel / randomness counterexamples -/

private theorem eval_biasedRational_one_denom (a : ℕ) (q : (s : Fin 2) → rabinOTSpec.Query () s) :
    ProbComp.eval (biasedRationalRabinOTWorld a 1 () q) =
      PMF.pure (rabinOTAnswer q (decide (0 < a))) := by
  dsimp only [biasedRationalRabinOTWorld]
  rw [ProbComp.eval_bind, ProbComp.eval_uniform]
  ext y
  rw [PMF.bind_apply, tsum_fintype, Fin.sum_univ_one]
  simp [PMF.uniformOfFintype_apply, ProbComp.eval_pure]

/-- Against the zero-erasure world `biasedRationalRabinOTWorld 1 1`, `rabinOptimalBitPredictor`
recovers the sender's random bit with probability `1` (strictly exceeding ideal `3 / 4`). -/
theorem succProbability_rabinSenderBitGuessGame_biased_one (n : ℕ) :
    Game.succProbability
      (rabinSenderBitGuessGame (biasedRationalRabinOTWorld 1 1)
        rabinOptimalBitPredictor n) = 1 := by
  dsimp only [rabinSenderBitGuessGame, rabinOptimalBitPredictor, Game.succProbability]
  rw [ProbComp.eval_bind, ProbComp.eval_uniform]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  have hmap : ∀ b : Bool,
      ProbComp.eval (biasedRationalRabinOTWorld 1 1 () (rabinQuery b)) =
        PMF.pure (rabinOTAnswer (rabinQuery b) true) :=
    fun b => eval_biasedRational_one_denom 1 (rabinQuery b)
  have hopt : ∀ b : Bool, (rabinOTAnswer (rabinQuery b) true 1).getD false = b :=
    fun b => by cases b <;> rfl
  simp_rw [hmap, PMF.pure_bind, hopt]
  simp only [PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat]
  rw [tsum_bool]
  simp only [beq_self_eq_true, ↓reduceIte, mul_one]
  have h2 : (2 : ℝ≥0∞).toNNReal = 2 := rfl
  norm_num [ENNReal.toNNReal_add, ENNReal.toNNReal_inv, h2]

/-- Every resource class admitting `rabinOptimalBitPredictor` refutes any bound `< 1` for
`rabinSenderBitGuessGame` over the zero-erasure channel `biasedRationalRabinOTWorld 1 1`. -/
theorem not_rabinSenderBitGuess_biased_one_succWithin_of_lt {Resource : Type*}
    (Within : ℕ → Resource → ((n : ℕ) → Option Bool → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hadm : Within n₀ r₀ rabinOptimalBitPredictor) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (rabinSenderBitGuessGame (biasedRationalRabinOTWorld 1 1))
        Within ε := by
  rw [← Game.indistinguishableWithin_pure_false_iff]
  refine Game.IndistinguishableWithin.not_of_lt n₀ r₀ rabinOptimalBitPredictor hadm ?_
  simpa [succProbability_rabinSenderBitGuessGame_biased_one n₀] using hε

/-- Constant erasure predictor returning `false` (erased). -/
@[expose] noncomputable def rabinAlwaysErasedPredictor (_n : ℕ) (_ : Unit) : ProbComp Bool :=
  pure false

/-- Against the always-erasing world `biasedRationalRabinOTWorld 0 1`, `rabinAlwaysErasedPredictor`
predicts erasure with probability `1` (strictly exceeding ideal `1 / 2`). -/
theorem succProbability_rabinErasureGuessGame_biased_zero (b : ℕ → Bool) (n : ℕ) :
    Game.succProbability
      (rabinErasureGuessGame (biasedRationalRabinOTWorld 0 1) b
        rabinAlwaysErasedPredictor n) = 1 := by
  dsimp only [rabinErasureGuessGame, rabinAlwaysErasedPredictor, Game.succProbability]
  rw [ProbComp.eval_bind, eval_biasedRational_one_denom 0, PMF.pure_bind, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_pure]
  simp

/-- Every resource class admitting `rabinAlwaysErasedPredictor` refutes any bound `< 1` for
`rabinErasureGuessGame` over `biasedRationalRabinOTWorld 0 1`. -/
theorem not_rabinErasureGuess_biased_zero_succWithin_of_lt {Resource : Type*} (b : ℕ → Bool)
    (Within : ℕ → Resource → ((n : ℕ) → Unit → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hadm : Within n₀ r₀ rabinAlwaysErasedPredictor) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (rabinErasureGuessGame (biasedRationalRabinOTWorld 0 1) b)
        Within ε := by
  rw [← Game.indistinguishableWithin_pure_false_iff]
  refine Game.IndistinguishableWithin.not_of_lt n₀ r₀ rabinAlwaysErasedPredictor hadm ?_
  simpa [succProbability_rabinErasureGuessGame_biased_zero b n₀] using hε

/-- Corrupt-receiver (`I = {1}`) distinguisher checking whether the receiver obtained
`some true`. -/
@[expose] def rabinSomeTrueDistinguisher (sc : Schedule 2 (otSpec (Option Bool)))
    (Coins : Fin 2 → Type) :
    JointDistinguisher sc (rabinOTSpec.Query ()) Coins (rabinOTSpec.Answer ()) {1} :=
  fun r => pure ((show Option Bool from r.2 1) == some true)

/-- In `otToRabinProtocol`, a corrupt receiver `{1}` distinguishes `x₀ = (false, ())` from
`x₁ = (true, ())` with exact advantage `1 / 2` (consistent with `rabinOTFunctionality` revealing
the sender bit half the time). -/
theorem advantage_otToRabin_corruptReceiver_eq_half (n : ℕ) :
    Game.advantage
      (jointRealGame otToRabinProtocol (otWorld (Option Bool)) {1} (rabinQuery false)
        (rabinSomeTrueDistinguisher (seqBatchOTSchedule 1 (Option Bool)) RabinOTCoins) n)
      (jointRealGame otToRabinProtocol (otWorld (Option Bool)) {1} (rabinQuery true)
        (rabinSomeTrueDistinguisher (seqBatchOTSchedule 1 (Option Bool)) RabinOTCoins) n) =
      (1 / 2 : ℝ≥0) := by
  have heq : ∀ x,
      jointRealGame otToRabinProtocol (otWorld (Option Bool)) {1} x
        (rabinSomeTrueDistinguisher (seqBatchOTSchedule 1 (Option Bool)) RabinOTCoins) n =
      (ProbComp.eval (rabinOTFunctionality x)).bind
        (fun y => ProbComp.eval (pure ((show Option Bool from y 1) == some true))) := fun x => by
    rw [jointRealGame, Protocol.realJoint, PMF.bind_map]
    dsimp only [rabinSomeTrueDistinguisher, Function.comp_def, Prod.map]
    rw [← map_snd_evalWith_otToRabin x, PMF.bind_map]
    rfl
  rw [heq, heq]
  dsimp only [rabinOTFunctionality]
  rw [eval_rabinOTWorld, eval_rabinOTWorld, PMF.bind_map, PMF.bind_map]
  dsimp only [Function.comp_def]
  simp only [ProbComp.eval_pure, rabinOTAnswer_one, Game.advantage,
    Game.succProbability, PMF.bind_apply, PMF.pure_apply]
  rw [tsum_bool, tsum_bool]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  rw [show (rabinQuery false 0 : Bool) = false from rfl,
    show (rabinQuery true 0 : Bool) = true from rfl]
  have h2 : (2 : ℝ≥0∞).toNNReal = 2 := rfl
  exact NNReal.eq (by simp [nnDist, NNReal.dist_eq, h2]; rfl)

private def otToRabinNoCoinsQuery :
    Fin 1 → (s : Fin 2) → rabinOTSpec.Query () s × RabinOTCoins s → OTIn (Option Bool) s :=
  fun _ s => Fin.cases
    (motive := fun s => rabinOTSpec.Query () s × RabinOTCoins s → OTIn (Option Bool) s)
    (fun st : Bool × Bool => if st.2 then (none, some st.1) else (some st.1, none))
    (fun _ st => st.2) s

private def otToRabinNoCoinsOut :
    (s : Fin 2) → rabinOTSpec.Query () s × RabinOTCoins s →
      (Fin 1 → OTOut (Option Bool) s) → rabinOTSpec.Answer () s :=
  fun s => Fin.cases
    (motive := fun s => rabinOTSpec.Query () s × RabinOTCoins s →
      (Fin 1 → OTOut (Option Bool) s) → rabinOTSpec.Answer () s)
    (fun _ _ => ()) (fun _ _ ans => ans 0) s

/-- Deterministic zero-randomness variant of `otToRabinProtocol`: both `s` and `c` are fixed to
`false`, eliminating erasures completely. -/
noncomputable def otToRabinNoCoinsProtocol :
    Protocol 2 (otSpec (Option Bool)) (seqBatchOTSchedule 1 (Option Bool)) (rabinOTSpec.Query ())
      RabinOTCoins (rabinOTSpec.Answer ()) where
  sampleCoins := fun i => pure (Fin.cases (motive := RabinOTCoins) false (fun _ => false) i)
  steps := seqOTSteps 1 otToRabinNoCoinsQuery otToRabinNoCoinsOut

/-- Output-based distinguisher testing whether party `1` did not experience an erasure
(`isSome`). -/
@[expose] def rabinIsSomeDistinguisher (sc : Schedule 2 (otSpec (Option Bool))) :
    JointDistinguisher sc (rabinOTSpec.Query ()) RabinOTCoins (rabinOTSpec.Answer ()) ∅ :=
  fun r => pure (r.2 1).isSome

/-- Removing fresh protocol coins breaks `rabinOTFunctionality` realization against *every*
simulator `S` and every error `< 1 / 2` whenever `Within` admits `rabinIsSomeDistinguisher`. -/
theorem not_indistinguishableWithin_otToRabinNoCoins {Resource : Type*}
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      JointDistinguisher (seqBatchOTSchedule 1 (Option Bool)) (rabinOTSpec.Query ())
        RabinOTCoins (rabinOTSpec.Answer ()) I → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hadm : Within ∅ n₀ r₀ (rabinIsSomeDistinguisher (seqBatchOTSchedule 1 (Option Bool))))
    (hε : ε n₀ r₀ < 1 / 2) :
    ¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator (seqBatchOTSchedule 1 (Option Bool))
        (rabinOTSpec.Query ()) RabinOTCoins (rabinOTSpec.Answer ()) I),
      ∀ I x, Game.IndistinguishableWithin
        (jointIdealGame rabinOTFunctionality I (S I) x)
        (jointRealGame otToRabinNoCoinsProtocol (otWorld (Option Bool)) I x)
        (Within I) ε := by
  rintro ⟨S, hS⟩
  let x : (i : Fin 2) → rabinOTSpec.Query () i := rabinQuery false
  let D := rabinIsSomeDistinguisher (seqBatchOTSchedule 1 (Option Bool))
  have hideal :
      jointIdealGame rabinOTFunctionality ∅ (S ∅) x D n₀ = PMF.uniformOfFintype Bool := by
    dsimp only [jointIdealGame, rabinOTFunctionality, D]
    rw [ProbComp.eval_bind, eval_idealJoint, eval_rabinOTWorld, PMF.bind_map, PMF.bind_bind]
    dsimp only [Function.comp_def, rabinIsSomeDistinguisher]
    simp only [PMF.bind_map, Function.comp_def, ProbComp.eval_pure, PMF.bind_const,
      rabinOTAnswer_one]
    exact Eq.trans
      (congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun u => by cases u <;> rfl))
      (PMF.bind_pure _)
  have hreal :
      jointRealGame otToRabinNoCoinsProtocol (otWorld (Option Bool)) ∅ x D n₀ = PMF.pure true := by
    dsimp only [jointRealGame, Protocol.realJoint, D]
    rw [Protocol.evalWith_eq]
    let c0 : (i : Fin 2) → RabinOTCoins i :=
      fun i => Fin.cases (motive := RabinOTCoins) false (fun _ => false) i
    have hpi : ProbComp.eval (OracleComp.pi otToRabinNoCoinsProtocol.sampleCoins) =
        PMF.pure c0 := by
      dsimp only [otToRabinNoCoinsProtocol]
      exact ProbComp.eval_pi_pure c0
    have hsteps : otToRabinNoCoinsProtocol.steps =
        seqOTSteps 1 otToRabinNoCoinsQuery otToRabinNoCoinsOut := rfl
    rw [hpi, PMF.pure_bind, hsteps, evalWith_seqOTSteps, PMF.pure_map, PMF.pure_map]
    dsimp only [rabinIsSomeDistinguisher]
    rw [PMF.pure_bind, ProbComp.eval_pure]
    have hout : otToRabinNoCoinsProtocol.outputOfView 1 ⟨x 1, c0 1,
        seqOTReceived 1 1 fun j =>
          otOutputs (fun s => otToRabinNoCoinsQuery j s (x s, c0 s)) 1⟩ = some false := by
      change (seqOTSteps 1 otToRabinNoCoinsQuery otToRabinNoCoinsOut).outputAt 1
        (x 1, c0 1) _ = some false
      rw [outputAt_seqOTSteps]
      rfl
    exact congrArg PMF.pure (by dsimp only [Prod.map, id_eq]; rw [hout]; rfl)
  have hadv :
      Game.advantage (jointIdealGame rabinOTFunctionality ∅ (S ∅) x D n₀)
        (jointRealGame otToRabinNoCoinsProtocol (otWorld (Option Bool)) ∅ x D n₀) =
        (1 / 2 : ℝ≥0) := by
    rw [hideal, hreal]
    simp only [Game.advantage, Game.succProbability, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
    have h2 : (2 : ℝ≥0∞).toNNReal = 2 := rfl
    exact NNReal.eq (by norm_num [nnDist, NNReal.dist_eq, h2]; rfl)
  exact not_le_of_gt hε (hadv ▸ hS ∅ x n₀ r₀ D hadm)

end Cslib.Crypto.Protocols.MPC
