/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Protocols.MPC.Asymptotic
public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridGame
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop

/-!
# Oracle-World and Private-Coin Perturbation Bounds for `m`-Party MPC Protocols

General statistical-distance (`CloseTo`) stability bounds for `Steps.evalWith`,
`Protocol.evalWith`, and `semiHonestAdvantage`:

1. **Oracle-world perturbation:** replacing a `MultiOracleWorld` `W₁` by a `δ`-close oracle world
   `W₂` perturbs execution by at most `sc.oracleRounds * δ`.
2. **Private-coin perturbation:** replacing each party `i`'s coin sampler `proto.sampleCoins i` by
   an `ε i`-close sampler `sampleCoins' i` perturbs `proto.evalWith` and `semiHonestAdvantage` by
   at most `∑ i, ε i`.

## Main results

* `Cslib.Crypto.Protocols.MPC.closeTo_steps_evalWith_of_oracle`: `CloseTo` perturbation of
  `Steps.evalWith` by `sc.oracleRounds * δ`.
* `Cslib.Crypto.Protocols.MPC.closeTo_evalWith_of_oracle`: `CloseTo` perturbation of
  `Protocol.evalWith` by `sc.oracleRounds * δ`.
* `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_le_add_mul_of_oracleCloseTo`: additive `δ`
  oracle perturbation bound (`sc.oracleRounds * δ`) on `semiHonestAdvantage`.
* `Cslib.Crypto.Protocols.MPC.ProtocolFamily.realGame_advantage_le_add_mul_of_oracleCloseTo` and
  `Cslib.Crypto.Protocols.MPC.ProtocolFamily.SemiHonestWithin.of_oracleCloseTo`: generic
  `ProtocolFamily.realGame` and `SemiHonestWithin` perturbation transfers across `δ`-close oracle
  worlds.
* `Cslib.Crypto.Protocols.MPC.closeTo_evalWith_of_sampleCoins`: `CloseTo` perturbation of
  `Protocol.evalWith` by `∑ i, ε i` under per-party coin-sampler perturbations.
* `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_le_add_of_sampleCoinsCloseTo`: additive
  `∑ i, ε i` perturbation bound on `semiHonestAdvantage` under per-party coin-sampler
  perturbations.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability
open scoped ENNReal NNReal

/-- Shifting a `MultiOracleWorld` from `W₁` to `W₂` by at most `δ` in `CloseTo` statistical
distance per oracle call perturbs `steps.evalWith` by at most `sc.oracleRounds * δ`. -/
theorem closeTo_steps_evalWith_of_oracle {m : ℕ} {spec : MultiOracleSpec}
    {State Out : Fin m → Type} {sc : Schedule m spec} (steps : Steps State Out sc)
    (W₁ W₂ : MultiOracleWorld spec) (δ : ℝ≥0∞)
    (hW : ∀ op q, CloseTo (ProbComp.eval (W₁ op q)) (ProbComp.eval (W₂ op q)) δ)
    (st : (i : Fin m) → State i) :
    CloseTo (steps.evalWith W₁ st) (steps.evalWith W₂ st) ((sc.oracleRounds : ℝ≥0∞) * δ) := by
  induction steps with
  | done _ => simp [Steps.evalWith_done, Schedule.oracleRounds]
  | message _ next ih =>
    simpa [Steps.evalWith_message, Schedule.oracleRounds] using (ih _).map _
  | oracle query next ih =>
    rw [Steps.evalWith_oracle, Steps.evalWith_oracle, Schedule.oracleRounds]
    refine ((hW _ _).bind fun _ _ => (ih _).map _).mono ?_
    push_cast
    ring_nf
    rfl

/-- Shifting a `MultiOracleWorld` from `W₁` to `W₂` by at most `δ` per oracle call perturbs
`proto.evalWith` by at most `sc.oracleRounds * δ`. -/
theorem closeTo_evalWith_of_oracle {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W₁ W₂ : MultiOracleWorld spec) (δ : ℝ≥0∞)
    (hW : ∀ op q, CloseTo (ProbComp.eval (W₁ op q)) (ProbComp.eval (W₂ op q)) δ)
    (x : (i : Fin m) → In i) :
    CloseTo (proto.evalWith W₁ x) (proto.evalWith W₂ x) ((sc.oracleRounds : ℝ≥0∞) * δ) := by
  rw [Protocol.evalWith_eq, Protocol.evalWith_eq]
  exact CloseTo.bind_right _ fun _ _ =>
    (closeTo_steps_evalWith_of_oracle proto.steps W₁ W₂ δ hW _).map _

/-- Shifting a protocol's oracle world from `W₁` to `W₂` by `δ` per oracle call adds at most
`sc.oracleRounds * δ` to `semiHonestAdvantage`. -/
theorem semiHonestAdvantage_le_add_mul_of_oracleCloseTo {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W₁ W₂ : MultiOracleWorld spec)
    (f : Functionality m In Out) (I : Finset (Fin m)) (S : CoalitionSimulator sc In Coins Out I)
    (x : (i : Fin m) → In i)
    (D : ((i : I) → PartyView In Coins sc i) × ((i : Fin m) → Out i) → ProbComp Bool)
    {δ : ℝ≥0}
    (hW : ∀ op q, CloseTo (ProbComp.eval (W₁ op q)) (ProbComp.eval (W₂ op q)) δ) :
    semiHonestAdvantage proto W₂ f I S x D ≤
      semiHonestAdvantage proto W₁ f I S x D + (sc.oracleRounds : ℝ≥0) * δ :=
  semiHonestAdvantage_le_add_of_closeTo proto W₁ W₂ f I S x D
    (by simpa [ENNReal.coe_mul] using closeTo_evalWith_of_oracle proto W₁ W₂ δ hW x)

/-- Replacing a `ProtocolFamily` oracle world `W₁` by a `δ`-close world `W₂` perturbs
`P.realGame` by at most `r * δ` in `Game.advantage` when every `(P.sc n d).oracleRounds ≤ r`. -/
theorem ProtocolFamily.realGame_advantage_le_add_mul_of_oracleCloseTo {m : ℕ}
    (P : ProtocolFamily m) (W₁ W₂ : WorldFamily P) (setup : ℕ → PMF P.Desc)
    (I : Finset (Fin m)) (Z : Environment P setup I) (n r : ℕ)
    (hr : ∀ d, (P.sc n d).oracleRounds ≤ r) {δ : ℝ≥0}
    (hW : ∀ d op q,
      CloseTo (ProbComp.eval (W₁ n d op q)) (ProbComp.eval (W₂ n d op q)) (δ : ℝ≥0∞)) :
    Game.advantage (P.realGame W₁ setup I Z n) (P.realGame W₂ setup I Z n) ≤
      (r : ℝ≥0) * δ := by
  simp only [ProtocolFamily.realGame, Protocol.realJoint]
  peel_binds d
  simp only [d_mem, ↓reduceDIte]
  peel_binds c
  have hct : CloseTo
      (PMF.map (Prod.map I.restrict id) ((P.protocol n d).evalWith (W₁ n d) c.inputs))
      (PMF.map (Prod.map I.restrict id) ((P.protocol n d).evalWith (W₂ n d) c.inputs))
      (((r : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) := by
    have hround : (((P.sc n d).oracleRounds : ℝ≥0∞) * (δ : ℝ≥0∞)) ≤
        (((r : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_mul, ENNReal.coe_natCast]
      gcongr
      exact hr d
    exact ((closeTo_evalWith_of_oracle (P.protocol n d) (W₁ n d) (W₂ n d) (δ : ℝ≥0∞)
      (hW d) c.inputs).map (Prod.map I.restrict id)).mono hround
  exact Game.advantage_bind_le_of_closeTo hct fun res => ProbComp.eval (Z.guess n d c.state res)

/-- Transfer concrete `ProtocolFamily.SemiHonestWithin` security from oracle world `W₁` to any
world `W₂` within `δ n` per oracle query, adding `r n * δ n` when
`(P.sc n d).oracleRounds ≤ r n`. -/
theorem ProtocolFamily.SemiHonestWithin.of_oracleCloseTo {m : ℕ} {Resource : Type*}
    {P : ProtocolFamily m} {W₁ W₂ : WorldFamily P} {f : FunctionalityFamily P}
    {setup : ℕ → PMF P.Desc} {I : Finset (Fin m)} {E : P.Encoding}
    {Within : ℕ → Resource → Environment P setup I → Prop} {ε : ℕ → Resource → ℝ≥0}
    (r : ℕ → ℕ) (hr : ∀ n d, (P.sc n d).oracleRounds ≤ r n) {δ : ℕ → ℝ≥0}
    (h : P.SemiHonestWithin W₁ f setup I E Within ε)
    (hW : ∀ n d op q,
      CloseTo (ProbComp.eval (W₁ n d op q)) (ProbComp.eval (W₂ n d op q)) (δ n : ℝ≥0∞)) :
    P.SemiHonestWithin W₂ f setup I E Within (fun n res => ε n res + (r n : ℝ≥0) * δ n) := by
  obtain ⟨S, hS, hind⟩ := h
  refine ⟨S, hS, fun n res Z hZ => ?_⟩
  game_trans using [
    ProtocolFamily.realGame_advantage_le_add_mul_of_oracleCloseTo P W₂ W₁ setup I Z n (r n)
      (hr n) fun d op q => (hW n d op q).symm,
    hind n res Z hZ]

/-- Replacing each party `i`'s private-coin sampler `proto.sampleCoins i` by an `ε i`-close
sampler `sampleCoins' i` perturbs `proto.evalWith W x` by at most `∑ i, ε i`. -/
theorem closeTo_evalWith_of_sampleCoins {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (sampleCoins' : (i : Fin m) → ProbComp (Coins i)) (W : MultiOracleWorld spec)
    (x : (i : Fin m) → In i) (ε : Fin m → ℝ≥0∞)
    (hclose : ∀ i, CloseTo (ProbComp.eval (sampleCoins' i))
      (ProbComp.eval (proto.sampleCoins i)) (ε i)) :
    CloseTo ({ proto with sampleCoins := sampleCoins' }.evalWith W x)
      (proto.evalWith W x) (∑ i : Fin m, ε i) := by
  have hpi : CloseTo (ProbComp.eval (OracleComp.pi sampleCoins'))
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)) (∑ i : Fin m, ε i) := by
    rw [ProbComp.eval_pi_eq_piFin, ProbComp.eval_pi_eq_piFin]
    exact CloseTo.piFin_sum hclose
  rw [Protocol.evalWith_eq, Protocol.evalWith_eq]
  exact hpi.bind_left _

/-- Replacing each party `i`'s private-coin sampler by an `ε i`-close sampler adds at most
`∑ i, ε i` to `semiHonestAdvantage`. -/
theorem semiHonestAdvantage_le_add_of_sampleCoinsCloseTo {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out)
    (sampleCoins' : (i : Fin m) → ProbComp (Coins i)) (W : MultiOracleWorld spec)
    (f : Functionality m In Out) (I : Finset (Fin m)) (S : CoalitionSimulator sc In Coins Out I)
    (x : (i : Fin m) → In i)
    (D : ((i : I) → PartyView In Coins sc i) × ((i : Fin m) → Out i) → ProbComp Bool)
    {ε : Fin m → ℝ≥0}
    (hclose : ∀ i, CloseTo (ProbComp.eval (sampleCoins' i))
      (ProbComp.eval (proto.sampleCoins i)) (ε i : ℝ≥0∞)) :
    semiHonestAdvantage { proto with sampleCoins := sampleCoins' } W f I S x D ≤
      semiHonestAdvantage proto W f I S x D + ∑ i : Fin m, ε i := by
  have hreal :
      CloseTo ({ proto with sampleCoins := sampleCoins' }.realJoint W I x)
        (proto.realJoint W I x) ((∑ i : Fin m, ε i : ℝ≥0) : ℝ≥0∞) := by
    rw [show ((∑ i : Fin m, ε i : ℝ≥0) : ℝ≥0∞) = ∑ i : Fin m, (ε i : ℝ≥0∞) by push_cast; rfl]
    exact (closeTo_evalWith_of_sampleCoins proto sampleCoins' W x
      (fun i => (ε i : ℝ≥0∞)) hclose).map _
  have hle := Game.advantage_bind_le_of_closeTo hreal.symm fun r => ProbComp.eval (D r)
  dsimp only [semiHonestAdvantage]
  exact (Game.advantage_triangle _ _ _).trans (add_le_add le_rfl hle)

end Cslib.Crypto.Protocols.MPC
