/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Game
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Computational Bilinear Diffie–Hellman assumption and reductions

This module formalizes the Computational Bilinear Diffie–Hellman (CBDH) hardness assumption over
prime-order pairing group families (`Cslib.Crypto.PairingGroupFamily`) — the computational
counterpart of `PairingGroupFamily.DecisionBDH` ([BonehShoup2023], Section 15.6.3.2, Attack
Game 15.8 and Definition 15.12, pp. 649–650) and the asymmetric-pairing form of the Bilinear
Diffie–Hellman assumption of [BonehFranklin2003] — together with uniform strict PPT
reductions placing CBDH between Decision BDH and the co-CDH, CDH, and Discrete Logarithm
assumptions:

* **Computational BDH (`cbdhExperiment`, `cbdhAdvantage`, `cbdhGame`, `PairingGroupFamily.CBDH`):**
  draw uniform `α, β, γ : ZMod q`, give `(α • g₀, α • g₁, β • g₀, γ • g₁)` to a uniform strict PPT
  adversary, and require that it output `(α * β * γ) • g_T` with only negligible probability.
  Following `PrimeOrderGroupFamily.CDH` and `PairingGroupFamily.DecisionBDH`, `setup` is an
  arbitrary `ℕ → PMF P.G₀.Desc` and adversaries output group elements in `P.GT.Carrier d`.
* **Decision BDH ⇒ CBDH (`cbdhAdvantage_le_dbdhAdvantage_add`,
  `succProbability_cbdhGame_le_advantage_dbdh_add`, `PairingGroupFamily.DecisionBDH.cbdh`):**
  testing equality of a CBDH adversary's guess against the Decision BDH target candidate loses at
  most `1 / q` per group description, so `DecisionBDH` unconditionally implies `CBDH` via
  `DecisionBDH.negligible_expected_inv_order`.
* **CBDH ⇒ co-CDH, source-group CDH, and DiscreteLog (`PairingGroupFamily.CBDH.coCdh`,
  `CBDH.cdh`, `CBDH.discreteLog`, `CBDH.cdh_sourceOne`, `CBDH.discreteLog_sourceOne`,
  `CBDH.discreteLog_target`):** pairing a `CoCDH` solver's output with `w₁ = γ • g₁` (and
  symmetrically pairing `v₀ = β • g₀` with a `G₁`-CDH solver's output on `(u₁, w₁)`) yields
  uniform strict PPT reductions from `P.G₀.CoCDH P.G₁` and `P.G₁.toFamily.CDH` to `P.CBDH`, and
  hence `CDH` and `DiscreteLog` in both source groups as well as `DiscreteLog` in `P.GT`.

## Main definitions

* `Cslib.Crypto.cbdhExperiment`, `Cslib.Crypto.cbdhAdvantage`: fixed-group Computational BDH
  experiment and advantage.
* `Cslib.Crypto.cbdhToDBDH`, `Cslib.Crypto.coCdhToCBDH`, `Cslib.Crypto.cdhOneToCBDH`: fixed-group
  reductions from CBDH to Decision BDH, from co-CDH to CBDH, and from `G₁`-CDH to CBDH.
* `Cslib.Crypto.PairingGroupFamily.CBDHInput`, `Cslib.Crypto.PairingGroupFamily.encCBDHInput`,
  `Cslib.Crypto.PairingGroupFamily.CBDHAdversary`, `Cslib.Crypto.PairingGroupFamily.cbdhGame`,
  `Cslib.Crypto.PairingGroupFamily.CBDH`: asymptotic CBDH input, encoding, adversary, game, and
  hardness assumption.
* `Cslib.Crypto.PairingGroupFamily.cbdhToDBDHDistinguisher`,
  `Cslib.Crypto.PairingGroupFamily.coCdhToCBDHAdversary`,
  `Cslib.Crypto.PairingGroupFamily.cdhOneToCBDHAdversary`: asymptotic reductions lifted to
  `PairingGroupFamily`.

## Main results

* `Cslib.Crypto.cbdhAdvantage_le_dbdhAdvantage_add`,
  `Cslib.Crypto.PairingGroupFamily.succProbability_cbdhGame_le_advantage_dbdh_add`,
  `Cslib.Crypto.PairingGroupFamily.DecisionBDH.cbdh`: quantitative and asymptotic reductions from
  CBDH to Decision BDH.
* `Cslib.Crypto.coCdhAdvantage_le_cbdhAdvantage_coCdhToCBDH`,
  `Cslib.Crypto.PairingGroupFamily.CBDH.coCdh`, `Cslib.Crypto.PairingGroupFamily.CBDH.cdh`,
  `Cslib.Crypto.PairingGroupFamily.CBDH.discreteLog`: `CBDH` implies co-CDH, CDH, and discrete-log
  hardness in `G₀`.
* `Cslib.Crypto.cdhAdvantage_le_cbdhAdvantage_cdhOneToCBDH`,
  `Cslib.Crypto.PairingGroupFamily.CBDH.cdh_sourceOne`,
  `Cslib.Crypto.PairingGroupFamily.CBDH.discreteLog_sourceOne`,
  `Cslib.Crypto.PairingGroupFamily.CBDH.discreteLog_target`: `CBDH` implies CDH and discrete-log
  hardness in `G₁` and discrete-log hardness in `GT`.

## References

* [D. Boneh, M. Franklin, *Identity-Based Encryption from the Weil Pairing*][BonehFranklin2003].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 15.4, 15.5.1, and 15.6.3.2 (pp. 625, 628–629, 649–650).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Fixed-group Computational Bilinear Diffie–Hellman -/

section FixedCBDH

variable {G₀ G₁ GT : Type} [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
  [DecidableEq GT] (q : ℕ) [NeZero q]
  [Module (ZMod q) G₀] [Module (ZMod q) G₁] [Module (ZMod q) GT]
  (g₀ : G₀) (g₁ : G₁) (gT : GT)

/-- The Computational Bilinear Diffie–Hellman experiment (computational counterpart of
[BonehShoup2023], Attack Game 15.8, p. 649; cf. [BonehFranklin2003]) for supplied `ZMod q`-modules
`G₀, G₁, GT` and base points `g₀ : G₀`, `g₁ : G₁`, `gT : GT` (intended instantiation: prime-order
pairing groups of order `q` with generators `g₀, g₁` and `gT = e(g₀, g₁)`): draw uniform
`α, β, γ : ZMod q`, give `(α • g₀, α • g₁, β • g₀, γ • g₁)` to `A`, and accept when `A` outputs
`(α * β * γ) • gT`. -/
@[expose] noncomputable def cbdhExperiment
    (A : G₀ → G₁ → G₀ → G₁ → ProbComp GT) : Experiment := do
  let a ← $ᵗ ZMod q
  let b ← $ᵗ ZMod q
  let c ← $ᵗ ZMod q
  let z ← A (a • g₀) (a • g₁) (b • g₀) (c • g₁)
  return z = (a * b * c) • gT

/-- The CBDH advantage of `A`: its success probability in `cbdhExperiment`. -/
@[expose] noncomputable def cbdhAdvantage (A : G₀ → G₁ → G₀ → G₁ → ProbComp GT) : ℝ≥0 :=
  Experiment.succProbability (cbdhExperiment q g₀ g₁ gT A)

/-- Fixed-group reduction from CBDH to Decision BDH: given `(u₀, u₁, v₀, w₁, z)`, run
`A u₀ u₁ v₀ w₁` and test equality with `z`. -/
@[expose] def cbdhToDBDH (A : G₀ → G₁ → G₀ → G₁ → ProbComp GT)
    (u₀ : G₀) (u₁ : G₁) (v₀ : G₀) (w₁ : G₁) (z : GT) : ProbComp Bool := do
  let guess ← A u₀ u₁ v₀ w₁
  return guess = z

/-- In the real Decision BDH world, `cbdhToDBDH A` has the exact same law as `cbdhExperiment A`. -/
@[simp] theorem eval_dbdhRealExperiment_cbdhToDBDH (A : G₀ → G₁ → G₀ → G₁ → ProbComp GT) :
    ProbComp.eval (dbdhRealExperiment q g₀ g₁ gT (cbdhToDBDH A)) =
      ProbComp.eval (cbdhExperiment q g₀ g₁ gT A) := by
  simp [dbdhRealExperiment, cbdhExperiment, cbdhToDBDH]

private theorem eval_dbdhRandomExperiment_cbdhToDBDH_le
    (hgT : Function.Injective fun c : ZMod q => c • gT) (A : G₀ → G₁ → G₀ → G₁ → ProbComp GT) :
    ProbComp.eval (dbdhRandomExperiment q g₀ g₁ gT (cbdhToDBDH A)) true ≤ (q : ℝ≥0∞)⁻¹ := by
  simp only [dbdhRandomExperiment, cbdhToDBDH, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform]
  refine PMF.bind_apply_le_on_support _ fun _ _ =>
    PMF.bind_apply_le_on_support _ fun _ _ =>
    PMF.bind_apply_le_on_support _ fun _ _ => ?_
  rw [PMF.bind_comm]
  refine PMF.bind_apply_le_on_support _ fun _ _ =>
    (PMF.uniformOfFintype_bind_pure_apply_true_le fun _ hd _ hd' =>
      hgT ((of_decide_eq_true hd).symm.trans (of_decide_eq_true hd'))).trans_eq ?_
  rw [ZMod.card]

/-- In the random Decision BDH world, `cbdhToDBDH A` accepts with probability at most `1 / q`
when `c ↦ c • gT` is injective, because `d • gT` is independent of `A`'s guess. -/
theorem probability_dbdhRandomExperiment_cbdhToDBDH_le
    (hgT : Function.Injective fun c : ZMod q => c • gT) (A : G₀ → G₁ → G₀ → G₁ → ProbComp GT) :
    Pr[dbdhRandomExperiment q g₀ g₁ gT (cbdhToDBDH A)] ≤ 1 / q := by
  simpa only [one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (by simp [NeZero.ne q])
      (eval_dbdhRandomExperiment_cbdhToDBDH_le q g₀ g₁ gT hgT A)

/-- Fixed-group CBDH advantage is at most the Decision BDH advantage of `cbdhToDBDH` plus `1 / q`
when `c ↦ c • gT` is injective. -/
theorem cbdhAdvantage_le_dbdhAdvantage_add
    (hgT : Function.Injective fun c : ZMod q => c • gT) (A : G₀ → G₁ → G₀ → G₁ → ProbComp GT) :
    cbdhAdvantage q g₀ g₁ gT A ≤ dbdhAdvantage q g₀ g₁ gT (cbdhToDBDH A) + 1 / q := by
  have hreal : (cbdhAdvantage q g₀ g₁ gT A : ℝ) =
      Pr[dbdhRealExperiment q g₀ g₁ gT (cbdhToDBDH A)] := by
    simp only [cbdhAdvantage, Experiment.coe_succProbability, eval_dbdhRealExperiment_cbdhToDBDH]
  have hrand := probability_dbdhRandomExperiment_cbdhToDBDH_le q g₀ g₁ gT hgT A
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [hreal, dbdhAdvantage, Experiment.coe_advantage]
  linarith [le_abs_self (Pr[dbdhRealExperiment q g₀ g₁ gT (cbdhToDBDH A)] -
    Pr[dbdhRandomExperiment q g₀ g₁ gT (cbdhToDBDH A)])]

/-- Fixed-group reduction from co-CDH in `(G₀, G₁)` to CBDH via a pairing `e`: solve co-CDH on
`(u₀, u₁, v₀)` and pair the output with `w₁`. -/
@[expose] def coCdhToCBDH (e : G₀ → G₁ → GT) (A : G₀ → G₁ → G₀ → ProbComp G₀)
    (u₀ : G₀) (u₁ : G₁) (v₀ : G₀) (w₁ : G₁) : ProbComp GT := do
  let w ← A u₀ u₁ v₀
  return e w w₁

/-- Fixed-group co-CDH advantage in `(G₀, G₁)` is bounded by the CBDH advantage of `coCdhToCBDH`
whenever `e (x • g₀) (y • g₁) = (x * y) • gT`. -/
theorem coCdhAdvantage_le_cbdhAdvantage_coCdhToCBDH (e : G₀ → G₁ → GT)
    (he : ∀ x y : ZMod q, e (x • g₀) (y • g₁) = (x * y) • gT)
    [DecidableEq G₀] (A : G₀ → G₁ → G₀ → ProbComp G₀) :
    coCdhAdvantage q g₀ g₁ A ≤ cbdhAdvantage q g₀ g₁ gT (coCdhToCBDH e A) := by
  dsimp only [coCdhAdvantage, cbdhAdvantage, Experiment.succProbability, coCdhExperiment,
    cbdhExperiment, coCdhToCBDH]
  rhl_prob_le
  rhl_step
  rhl_step
  rhl_bind right with c
  rhl_step
  rhl_pure
  simpa only [decide_eq_true_eq] using fun h => h ▸ he (a * b) c

/-- Fixed-group reduction from CDH in `G₁` to CBDH via a pairing `e`: solve CDH on `(u₁, w₁)` and
pair `v₀` with the output. -/
@[expose] def cdhOneToCBDH (e : G₀ → G₁ → GT) (A : G₁ → G₁ → ProbComp G₁)
    (_u₀ : G₀) (u₁ : G₁) (v₀ : G₀) (w₁ : G₁) : ProbComp GT := do
  let w ← A u₁ w₁
  return e v₀ w

/-- Fixed-group CDH advantage in `G₁` is bounded by the CBDH advantage of `cdhOneToCBDH` whenever
`e (x • g₀) (y • g₁) = (x * y) • gT`. -/
theorem cdhAdvantage_le_cbdhAdvantage_cdhOneToCBDH (e : G₀ → G₁ → GT)
    (he : ∀ x y : ZMod q, e (x • g₀) (y • g₁) = (x * y) • gT)
    [DecidableEq G₁] (A : G₁ → G₁ → ProbComp G₁) :
    cdhAdvantage q g₁ A ≤ cbdhAdvantage q g₀ g₁ gT (cdhOneToCBDH e A) := by
  dsimp only [cdhAdvantage, cbdhAdvantage, Experiment.succProbability, cdhExperiment,
    cbdhExperiment, cdhOneToCBDH]
  rhl_prob_le
  rhl_step
  rhl_bind right with r
  rhl_step
  rhl_step
  rhl_pure
  simpa only [decide_eq_true_eq] using fun h => by rw [h, he, mul_left_comm r a b, mul_assoc]

end FixedCBDH

/-! ### Asymptotic Computational BDH over `PairingGroupFamily` -/

namespace PairingGroupFamily

variable (P : PairingGroupFamily)

/-- Input of a Computational BDH adversary: security parameter, public group parameters `d`, and
the four source challenge elements `(u₀, u₁, v₀, w₁) = (α • g₀, α • g₁, β • g₀, γ • g₁)` matching
`DBDHInput` ([BonehShoup2023], Attack Game 15.8, p. 649). -/
structure CBDHInput where
  /-- The security parameter, given to machines in unary. -/
  secParam : ℕ
  /-- Public parameters selecting the pairing groups. -/
  groupParameters : P.G₀.Desc
  /-- First source challenge `α • g₀ ∈ G₀`. -/
  leftZero : P.G₀.Carrier groupParameters
  /-- Second source challenge `α • g₁ ∈ G₁`. -/
  leftOne : P.G₁.Carrier groupParameters
  /-- Second exponent in first group `β • g₀ ∈ G₀`. -/
  rightZero : P.G₀.Carrier groupParameters
  /-- Third exponent in second group `γ • g₁ ∈ G₁`. -/
  thirdOne : P.G₁.Carrier groupParameters

/-- Encoding of a Computational BDH input: unary security parameter, `P.G₀.encDesc`, and the four
encoded group elements, each framed except the last. -/
enc_structure encCBDHInput (P : PairingGroupFamily) : CBDHInput P where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  leftZero : (P.G₀.encode groupParameters) using (P.G₀.encode_injective groupParameters),
  leftOne : (P.G₁.encode groupParameters) using (P.G₁.encode_injective groupParameters),
  rightZero : (P.G₀.encode groupParameters) using (P.G₀.encode_injective groupParameters),
  thirdOne : (P.G₁.encode groupParameters) using (P.G₁.encode_injective groupParameters)

/-- A Computational BDH adversary over `P`: given `(n, d, u₀, u₁, v₀, w₁)`, it outputs an element
of `P.GT.Carrier d`. -/
abbrev CBDHAdversary : Type :=
  ℕ → (d : P.G₀.Desc) → P.G₀.Carrier d → P.G₁.Carrier d → P.G₀.Carrier d → P.G₁.Carrier d →
    ProbComp (P.GT.Carrier d)

variable {P} in
/-- A Computational BDH adversary is PPT when one uniform strict PPT machine reads
`P.encCBDHInput` and writes the encoded target-group output. -/
@[expose] def CBDHAdversary.IsPPT (adversary : P.CBDHAdversary) : Prop :=
  IsPPTOn P.encCBDHInput encBits fun x =>
    P.GT.encode x.groupParameters <$>
      adversary x.secParam x.groupParameters x.leftZero x.leftOne x.rightZero x.thirdOne

/-- The Computational BDH game: draw group parameters `d` from `setup n` and run `cbdhExperiment`
with `gT = P.GT.generator d` (matching `e(g₀, g₁)` by `P.pair_generator d`). -/
@[expose] noncomputable def cbdhGame (setup : ℕ → PMF P.G₀.Desc)
    (adversary : P.CBDHAdversary) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d =>
    cbdhExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d) (P.GT.generator d)
      (adversary n d)

/-- The Computational Bilinear Diffie–Hellman assumption for a pairing group family `P` and setup
law `setup` (computational counterpart of `DecisionBDH`, [BonehShoup2023], Attack Game 15.8 and
Definition 15.12, pp. 649–650; asymmetric generalization of [BonehFranklin2003], Section 3.1,
pp. 8–9 of the author full version `bfibe.pdf`): every uniform strict PPT CBDH adversary wins
`cbdhGame` with negligible probability.

Material differences from the textbook sources: `setup : ℕ → PMF P.G₀.Desc` is an arbitrary
distribution rather than an efficient parameter generator `G(1^k)`; the game uses the generators
supplied by the sampled descriptor in place of [BonehFranklin2003]'s separate random draw of
`P ∈ G₁*`; exponents `α, β, γ : ZMod q` are drawn uniformly including `0` (matching
[BonehShoup2023] Attack Game 15.8, versus `ℤ_q*` in [BonehFranklin2003]); the pairing
`(G₀, G₁, GT)` is asymmetric with challenge `(α • g₀, α • g₁, β • g₀, γ • g₁)` (specializing to
[BonehFranklin2003]'s symmetric form when `P.G₁ = P.G₀.self`); and adversaries output typed target
elements in `P.GT.Carrier d` (matching `PrimeOrderGroupFamily.CDH` and `CoCDH`). -/
@[expose] def CBDH (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ adversary : P.CBDHAdversary, adversary.IsPPT →
    Negligible fun n => Game.succProbability (P.cbdhGame setup adversary n)

/-! #### Decision BDH implies Computational BDH -/

/-- Lift a CBDH adversary to a Decision BDH distinguisher by comparing its output to the target
challenge. -/
@[expose] def cbdhToDBDHDistinguisher (adversary : P.CBDHAdversary) : P.DBDHDistinguisher :=
  fun n d => cbdhToDBDH (adversary n d)

/-- In the real Decision BDH game, `cbdhToDBDHDistinguisher` has the same law as `cbdhGame`. -/
@[simp] theorem dbdhRealGame_cbdhToDBDHDistinguisher (setup : ℕ → PMF P.G₀.Desc)
    (adversary : P.CBDHAdversary) (n : ℕ) :
    P.dbdhRealGame setup (P.cbdhToDBDHDistinguisher adversary) n =
      P.cbdhGame setup adversary n := by
  simp [dbdhRealGame, cbdhGame, cbdhToDBDHDistinguisher, Game.withSetup]

/-- In the random Decision BDH game, `cbdhToDBDHDistinguisher` accepts with probability at most
the expected inverse group order `(∑' d, setup n d * (P.G₀.order d)⁻¹).toNNReal`. -/
theorem succProbability_dbdhRandomGame_cbdhToDBDHDistinguisher_le (setup : ℕ → PMF P.G₀.Desc)
    (adversary : P.CBDHAdversary) (n : ℕ) :
    Game.succProbability (P.dbdhRandomGame setup (P.cbdhToDBDHDistinguisher adversary) n) ≤
      (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
  have hne : (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹
        ≤ ∑' d, setup n d * 1 := tsum_le_tsum fun d =>
          mul_le_mul_of_nonneg_left
            (ENNReal.inv_le_one.mpr (by exact_mod_cast (P.G₀.prime_order d).one_lt.le))
            zero_le
      _ = 1 := by simp [(setup n).tsum_coe]
  refine ENNReal.toNNReal_mono hne ?_
  simp only [dbdhRandomGame, cbdhToDBDHDistinguisher, Game.withSetup, PMF.bind_apply]
  exact tsum_le_tsum fun d => mul_le_mul_of_nonneg_left
    (eval_dbdhRandomExperiment_cbdhToDBDH_le (P.G₀.order d) (P.G₀.generator d)
      (P.G₁.generator d) (P.GT.generator d) (P.GT.toFamily.smul_generator_injective d)
      (adversary n d))
    zero_le

/-- **Quantitative reduction from CBDH to Decision BDH**: any CBDH adversary's success probability
is at most the Decision BDH distinguishing advantage of `cbdhToDBDHDistinguisher` plus the
expected inverse group order `(∑' d, setup n d * (P.G₀.order d)⁻¹).toNNReal`. -/
theorem succProbability_cbdhGame_le_advantage_dbdh_add (setup : ℕ → PMF P.G₀.Desc)
    (adversary : P.CBDHAdversary) (n : ℕ) :
    Game.succProbability (P.cbdhGame setup adversary n) ≤
      Game.advantage (P.dbdhRealGame setup (P.cbdhToDBDHDistinguisher adversary) n)
        (P.dbdhRandomGame setup (P.cbdhToDBDHDistinguisher adversary) n) +
        (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
  game_trans
    [P.dbdhRealGame setup (P.cbdhToDBDHDistinguisher adversary) n,
     P.dbdhRandomGame setup (P.cbdhToDBDHDistinguisher adversary) n]
    using [P.dbdhRealGame_cbdhToDBDHDistinguisher setup adversary n, le_rfl,
      P.succProbability_dbdhRandomGame_cbdhToDBDHDistinguisher_le setup adversary n]

private def dbdhToCBDHInput (x : P.DBDHInput) : P.CBDHInput :=
  ⟨x.secParam, x.groupParameters, x.leftZero, x.leftOne, x.rightZero, x.thirdOne⟩

private theorem computableInPolyTime_dbdhToCBDHInput :
    ComputableInPolyTime P.dbdhToCBDHInput P.encDBDHInput P.encCBDHInput :=
  (P.encCBDHInput_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)).of_enc_eq fun _ => rfl

/-- The CBDH-to-Decision-BDH reduction preserves uniform strict PPT. -/
theorem isPPT_cbdhToDBDHDistinguisher {adversary : P.CBDHAdversary} (hA : adversary.IsPPT) :
    (P.cbdhToDBDHDistinguisher adversary).IsPPT := by
  refine ((IsPPTOn.preprocess hA P.computableInPolyTime_dbdhToCBDHInput).map_with
    (f := fun x z => decide (z = P.GT.encode x.groupParameters x.candidateTarget))
    (by fun_prop)).congr fun x => ?_
  simp [cbdhToDBDHDistinguisher, cbdhToDBDH, dbdhToCBDHInput, (P.GT.encode_injective _).eq_iff]

variable {P} in
/-- **Decision BDH implies Computational BDH** for every setup law `setup` (using
`DecisionBDH.negligible_expected_inv_order`). -/
theorem DecisionBDH.cbdh {setup : ℕ → PMF P.G₀.Desc} (hDBDH : P.DecisionBDH setup) :
    P.CBDH setup := by
  intro adversary hA
  have hdbdh := hDBDH _ (P.isPPT_cbdhToDBDHDistinguisher hA)
  have hinv := hDBDH.negligible_expected_inv_order
  negligible using P.succProbability_cbdhGame_le_advantage_dbdh_add setup adversary

/-! #### Computational BDH implies co-CDH, CDH, and DiscreteLog -/

/-- Lift a co-CDH adversary over `(P.G₀, P.G₁)` to a CBDH adversary over `P`. -/
@[expose] def coCdhToCBDHAdversary (adversary : P.G₀.CoCDHAdversary P.G₁) : P.CBDHAdversary :=
  fun n d => coCdhToCBDH (P.pair d · ·) (adversary n d)

/-- Co-CDH success probability over `(P.G₀, P.G₁)` is bounded by the CBDH success probability of
`coCdhToCBDHAdversary`. -/
theorem succProbability_coCdhGame_le_cbdhGame (setup : ℕ → PMF P.G₀.Desc)
    (adversary : P.G₀.CoCDHAdversary P.G₁) (n : ℕ) :
    Game.succProbability (P.G₀.coCdhGame P.G₁ setup adversary n) ≤
      Game.succProbability (P.cbdhGame setup (P.coCdhToCBDHAdversary adversary) n) := by
  simp only [PrimeOrderGroupFamily.coCdhGame, cbdhGame, Game.withSetup]
  refine Game.succProbability_mono (PMF.bind_apply_mono_on_support _ _ fun d _ => ?_)
  exact (ENNReal.toNNReal_le_toNNReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    (coCdhAdvantage_le_cbdhAdvantage_coCdhToCBDH (P.G₀.order d) (P.G₀.generator d)
      (P.G₁.generator d) (P.GT.generator d) (P.pair d · ·)
      (fun x y => P.pair_smul_generator_smul_generator x y) (adversary n d))

private def cbdhToCoCDHInput (x : P.CBDHInput) : P.G₀.CoCDHInput P.G₁ :=
  ⟨x.secParam, x.groupParameters, x.leftZero, x.leftOne, x.rightZero⟩

private theorem computableInPolyTime_cbdhToCoCDHInput :
    ComputableInPolyTime P.cbdhToCoCDHInput P.encCBDHInput (P.G₀.encCoCDHInput P.G₁) :=
  (P.G₀.encCoCDHInput_mk_polyTime P.G₁ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)).of_enc_eq fun _ => rfl

/-- The co-CDH-to-CBDH reduction preserves uniform strict PPT. -/
theorem isPPT_coCdhToCBDHAdversary {adversary : P.G₀.CoCDHAdversary P.G₁} (hA : adversary.IsPPT) :
    (P.coCdhToCBDHAdversary adversary).IsPPT := by
  have hpost : ComputableInPolyTime
      (fun p : P.CBDHInput × List Bool =>
        P.pairEncoded (p.fst.groupParameters, p.snd,
          P.G₁.encode p.fst.groupParameters p.fst.thirdOne))
      (encProd P.encCBDHInput encBits) encBits :=
    P.computableInPolyTime_pairEncoded.comp (by fun_prop)
  refine ((IsPPTOn.preprocess hA P.computableInPolyTime_cbdhToCoCDHInput).map_with
    (f := fun x w => P.pairEncoded (x.groupParameters, w,
      P.G₁.encode x.groupParameters x.thirdOne))
    hpost).congr fun x => ?_
  simp [coCdhToCBDHAdversary, coCdhToCBDH, cbdhToCoCDHInput, P.pairEncoded_encode]

variable {P} in
/-- **Computational BDH implies co-CDH** over `(P.G₀, P.G₁)`. -/
theorem CBDH.coCdh {setup : ℕ → PMF P.G₀.Desc} (hCBDH : P.CBDH setup) :
    P.G₀.CoCDH P.G₁ setup := by
  intro adversary hA
  have hcbdh := hCBDH _ (P.isPPT_coCdhToCBDHAdversary hA)
  negligible using P.succProbability_coCdhGame_le_cbdhGame setup adversary

variable {P} in
/-- **Computational BDH implies CDH** in the first source group `P.G₀`. -/
theorem CBDH.cdh {setup : ℕ → PMF P.G₀.Desc} (hCBDH : P.CBDH setup) : P.G₀.CDH setup :=
  hCBDH.coCdh.cdh

variable {P} in
/-- **Computational BDH implies DiscreteLog** in the first source group `P.G₀`. -/
theorem CBDH.discreteLog {setup : ℕ → PMF P.G₀.Desc} (hCBDH : P.CBDH setup) :
    P.G₀.DiscreteLog setup :=
  hCBDH.coCdh.discreteLog

variable {P} in
/-- **Computational BDH implies DiscreteLog** in the target group `P.GT` (via
`DiscreteLog.target_of_sourceZero`). -/
theorem CBDH.discreteLog_target {setup : ℕ → PMF P.G₀.Desc} (hCBDH : P.CBDH setup) :
    P.GT.toFamily.DiscreteLog setup :=
  DiscreteLog.target_of_sourceZero P hCBDH.discreteLog

/-- Lift a CDH adversary in the second source group `P.G₁.toFamily` to a CBDH adversary over `P`. -/
@[expose] def cdhOneToCBDHAdversary (adversary : P.G₁.toFamily.CDHAdversary) : P.CBDHAdversary :=
  fun n d => cdhOneToCBDH (P.pair d · ·) (adversary n d)

/-- CDH success probability in `P.G₁.toFamily` is bounded by the CBDH success probability of
`cdhOneToCBDHAdversary`. -/
theorem succProbability_cdhGame_sourceOne_le_cbdhGame (setup : ℕ → PMF P.G₀.Desc)
    (adversary : P.G₁.toFamily.CDHAdversary) (n : ℕ) :
    Game.succProbability (P.G₁.toFamily.cdhGame setup adversary n) ≤
      Game.succProbability (P.cbdhGame setup (P.cdhOneToCBDHAdversary adversary) n) := by
  simp only [PrimeOrderGroupFamily.cdhGame, cbdhGame, Game.withSetup,
    PrimeOrderGroupFamily.Companion.toFamily]
  refine Game.succProbability_mono (PMF.bind_apply_mono_on_support _ _ fun d _ => ?_)
  exact (ENNReal.toNNReal_le_toNNReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    (cdhAdvantage_le_cbdhAdvantage_cdhOneToCBDH (P.G₀.order d) (P.G₀.generator d)
      (P.G₁.generator d) (P.GT.generator d) (P.pair d · ·)
      (fun x y => P.pair_smul_generator_smul_generator x y) (adversary n d))

private def cbdhToCDHOneInput (x : P.CBDHInput) : P.G₁.toFamily.CDHInput :=
  ⟨x.secParam, x.groupParameters, x.leftOne, x.thirdOne⟩

private theorem computableInPolyTime_cbdhToCDHOneInput :
    ComputableInPolyTime P.cbdhToCDHOneInput P.encCBDHInput P.G₁.toFamily.encCDHInput :=
  (P.G₁.toFamily.encCDHInput_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)).of_enc_eq fun _ => rfl

/-- The `G₁`-CDH-to-CBDH reduction preserves uniform strict PPT. -/
theorem isPPT_cdhOneToCBDHAdversary {adversary : P.G₁.toFamily.CDHAdversary}
    (hA : adversary.IsPPT) : (P.cdhOneToCBDHAdversary adversary).IsPPT := by
  have hpost : ComputableInPolyTime
      (fun p : P.CBDHInput × List Bool =>
        P.pairEncoded (p.fst.groupParameters,
          P.G₀.encode p.fst.groupParameters p.fst.rightZero, p.snd))
      (encProd P.encCBDHInput encBits) encBits :=
    P.computableInPolyTime_pairEncoded.comp (by fun_prop)
  refine ((IsPPTOn.preprocess hA P.computableInPolyTime_cbdhToCDHOneInput).map_with
    (f := fun x w => P.pairEncoded (x.groupParameters,
      P.G₀.encode x.groupParameters x.rightZero, w))
    hpost).congr fun x => ?_
  simp [cdhOneToCBDHAdversary, cdhOneToCBDH, cbdhToCDHOneInput, P.pairEncoded_encode]

variable {P} in
/-- **Computational BDH implies CDH** in the second source group `P.G₁.toFamily`. -/
theorem CBDH.cdh_sourceOne {setup : ℕ → PMF P.G₀.Desc} (hCBDH : P.CBDH setup) :
    P.G₁.toFamily.CDH setup := by
  intro adversary hA
  have hcbdh := hCBDH _ (P.isPPT_cdhOneToCBDHAdversary hA)
  negligible using P.succProbability_cdhGame_sourceOne_le_cbdhGame setup adversary

variable {P} in
/-- **Computational BDH implies DiscreteLog** in the second source group `P.G₁.toFamily`. -/
theorem CBDH.discreteLog_sourceOne {setup : ℕ → PMF P.G₀.Desc} (hCBDH : P.CBDH setup) :
    P.G₁.toFamily.DiscreteLog setup :=
  hCBDH.cdh_sourceOne.discreteLog

end PairingGroupFamily

end Cslib.Crypto
