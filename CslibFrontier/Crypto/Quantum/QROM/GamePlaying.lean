/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Quantum.QROM.CompressedOracle
public import CslibFrontier.Crypto.Quantum.QROM.MeasureReprogram
public import CslibFrontier.Crypto.Quantum.QROM.O2HCore
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Crypto.Game.Hop
import CslibFrontier.Crypto.Quantum.QROM.O2H
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classical-Style Game-Playing Interface for the Quantum Random Oracle Model (QROM)

This module lowers Quantum Random Oracle Model (QROM) experiments from
`CslibFrontier/Crypto/Quantum/QROM/` (`QuantumOracle`, `O2HCore`, `O2H`, `CompressedOracle`, and
`MeasureReprogram`) directly into `Cslib.Crypto.Game` via `Cslib.Probability.PMF.coin`, without
introducing a parallel game or advantage type and without exposing `ℝ≥0∞` masses in public
signatures.

Because every constructor returns a `Cslib.Crypto.Game`, standard classical game-playing machinery
(`Game.succProbability`, `Game.advantage`, `Game.Indistinguishable`, `Game.IndistinguishableWithin`,
`Game.advantage_triangle`, `Game.advantage_hybrid_le_sum`, `Game.approxEq_of_advantage_le`,
`Game.advantage_le_of_approxEq`, `Game.advantage_bind_le_nnreal`, and `game_trans`) applies
directly to heterogeneous QROM hops. Exact equivalences (pushforward, isometry, support agreement,
uniform-to-PMF, purified standard oracle, and compressed-oracle lazy sampling) are stated as `Game`
equalities `G₁ = G₂`.

**Model scope:** Original infrastructure unifying existing QROM proof techniques over
`Cslib.Crypto.Game`. All quantum oracle games inherit the purely unitary, sequential, single-query
`QuantumOracleAlg` model from `QuantumOracle.lean` (fixed query count `queries`, table-independent
step isometries `unitary`, subnormalized initial state `‖A.init‖ ≤ 1`, and a single final
computational-basis measurement `measureProb`; no intermediate measurements, parallel query rounds,
or quantum advice). Cited papers credit the underlying techniques formalized in the imported
modules (`[CFHL2021]` full version `arXiv:2010.11658v4`, Sections 4.1-4.3 and 5.1-5.2,
PDF pp. 9-12 and 13-22; `[AHU2019]`, `[Zhandry2019]`, `[DFMS2019]`, locators not verified).

## Main definitions

* `Cslib.Crypto.QROM.stateQromGame`, `Cslib.Crypto.QROM.fixedOracleGame`,
  `Cslib.Crypto.QROM.jointQromGame`, `Cslib.Crypto.QROM.randOracleGame`,
  `Cslib.Crypto.QROM.uniformROGameAt`, `Cslib.Crypto.QROM.uniformROGame`,
  `Cslib.Crypto.QROM.saltedRORealGame`, `Cslib.Crypto.QROM.saltedROIdealGame`,
  `Cslib.Crypto.QROM.stdOracleGame`, `Cslib.Crypto.QROM.compJointGame`,
  `Cslib.Crypto.QROM.compOracleGame`, `Cslib.Crypto.QROM.compBadDBGame`,
  `Cslib.Crypto.QROM.mrRealGame`, `Cslib.Crypto.QROM.mrSimGame`: QROM experiment constructors
  returning `Cslib.Crypto.Game`.
* `Cslib.Crypto.QROM.pmfExpectNNReal`: `ℝ≥0`-valued finite `PMF` expectation combinator backing
  joint QROM extraction and find probabilities.
* `Cslib.Crypto.QROM.qromExtractProb`, `Cslib.Crypto.QROM.qromJointExtractProb`,
  `Cslib.Crypto.QROM.qromFindProb`, `Cslib.Crypto.QROM.qromJointFindProb`: `ℝ≥0` O2H extraction
  and semi-classical find probabilities.

## Main results

* `Cslib.Crypto.QROM.coe_pmfExpectNNReal`,
  `Cslib.Crypto.QROM.pmfExpectNNReal_le_iff`,
  `Cslib.Crypto.QROM.pmfExpectNNReal_le_of_support`,
  `Cslib.Crypto.QROM.abs_sum_toReal_mul_sub_le_of_support`,
  `Cslib.Crypto.QROM.advantage_coinGame_le`,
  `Cslib.Crypto.QROM.advantage_fixedOracleGame_le`,
  `Cslib.Crypto.QROM.advantage_jointQromGame_le`,
  `Cslib.Crypto.QROM.advantage_jointQromGame_le_of_pointwise`: generic finite-PMF `ℝ≥0`
  expectation and real-to-`Game.advantage` bridge lemmas for fixed-oracle and joint QROM games.
* `Cslib.Crypto.QROM.stateQromGame_eq_of_norm_eq`,
  `Cslib.Crypto.QROM.advantage_stateQromGame_le_norm_sub`,
  `Cslib.Crypto.QROM.advantage_stateQromGame_le_bad`,
  `Cslib.Crypto.QROM.stateQromGame_pushState`,
  `Cslib.Crypto.QROM.stateQromGame_isometry`,
  `Cslib.Crypto.QROM.jointQromGame_eq_of_support`,
  `Cslib.Crypto.QROM.randOracleGame_const`,
  `Cslib.Crypto.QROM.uniformROGame_eq_randOracle`,
  `Cslib.Crypto.QROM.saltedRORealGame_eq_jointQromGame`: exact `Game` equalities, state-distance,
  and identical-until-bad hops.
* `Cslib.Crypto.QROM.advantage_o2h_deterministic`,
  `Cslib.Crypto.QROM.advantage_o2h_standard`,
  `Cslib.Crypto.QROM.sqrtDist_o2h_standard`,
  `Cslib.Crypto.QROM.advantage_o2h_multi_target_hiding`,
  `Cslib.Crypto.QROM.advantage_o2h_single_target_hiding`,
  `Cslib.Crypto.QROM.advantage_o2h_salted_embedded_hiding`,
  `Cslib.Crypto.QROM.advantage_o2h_salted_ro_output_hiding`: standard, square-root, and
  target-hiding O2H game hops ([AHU2019], locator not verified).
* `Cslib.Crypto.QROM.advantage_o2h_semiclassical`,
  `Cslib.Crypto.QROM.advantage_o2h_semiclassical_standard`,
  `Cslib.Crypto.QROM.sqrtDist_o2h_semiclassical_standard`: semi-classical O2H `√q` game hops
  ([AHU2019], locator not verified).
* `Cslib.Crypto.QROM.uniformROGameAt_eq_stdOracle`,
  `Cslib.Crypto.QROM.uniformROGameAt_eq_compOracle`,
  `Cslib.Crypto.QROM.succProbability_compBadDBGame_le`: purified standard-oracle and
  compressed-oracle lazy-sampling `Game` equalities and database bad-event bound ([Zhandry2019],
  locator not verified; [CFHL2021], full version `arXiv:2010.11658v4`, Sections 4.1-4.3, PDF
  pp. 9-12, and Section 5.1, Lemma 5.6, PDF p. 14).
* `Cslib.Crypto.QROM.succProbability_measure_and_reprogram`,
  `Cslib.Crypto.QROM.succProbability_fiat_shamir_soundness`: Measure-and-Reprogram and single-round
  non-adaptive Fiat–Shamir soundness hops ([DFMS2019], locator not verified).

## References

* [A. Ambainis, M. Hamburg, D. Unruh,
  *Quantum Security Proofs Using Semi-classical Oracles*][AHU2019],
  CRYPTO 2019 (`ePrint 2018/904`, locator not verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 3.1.
* [K.-M. Chung, S. Fehr, Y.-H. Huang, T.-N. Liao, *On the Compressed-Oracle Technique, and
  Post-Quantum Security of Proofs of Sequential Work*][CFHL2021], EUROCRYPT 2021 (full version
  `arXiv:2010.11658v4`: Sections 4.1-4.3, PDF pp. 9-12, and Sections 5.1-5.2, PDF pp. 13-22).
* [J. Don, S. Fehr, C. Majenz, C. Schaffner,
  *Security of the Fiat–Shamir Transformation in the Quantum Random-Oracle Model*][DFMS2019],
  CRYPTO 2019 (locator not verified).
* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (`ePrint 2018/276`, locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Crypto Cslib.Quantum Cslib.Probability
open scoped BigOperators NNReal

/-! ### `PMF.coin` and Normalization Helpers -/

/-- A Boolean `Game` succeeding with exact real probability `p ∈ [0, 1]`. -/
noncomputable def coinGame (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Game :=
  Cslib.Probability.PMF.coin ⟨p, hp0, hp1⟩

/-- Success probability of `coinGame p` as an `ℝ≥0`. -/
theorem succProbability_coinGame (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Game.succProbability (coinGame p hp0 hp1) = Real.toNNReal p := by
  apply NNReal.coe_injective
  rw [coinGame, Game.coe_succProbability, Cslib.Probability.PMF.coin_apply_toReal, ite_eq_left rfl,
    Real.coe_toNNReal p hp0]

private theorem coe_succProbability_coinGame (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Game.succProbability (coinGame p hp0 hp1) : ℝ) = p := by
  rw [succProbability_coinGame, Real.coe_toNNReal p hp0]

private theorem game_ext_of_coe_succProbability {g₁ g₂ : Game}
    (h : (Game.succProbability g₁ : ℝ) = (Game.succProbability g₂ : ℝ)) : g₁ = g₂ := by
  have hnn : Game.succProbability g₁ = Game.succProbability g₂ := NNReal.coe_injective h
  ext b
  refine (ENNReal.toNNReal_eq_toNNReal_iff' (g₁.apply_ne_top b) (g₂.apply_ne_top b)).mp ?_
  cases b
  · rw [← Game.failProbability, ← Game.failProbability, Game.failProbability_eq,
      Game.failProbability_eq, hnn]
  · exact hnn

private theorem advantage_le_iff_abs_sub_le {g₁ g₂ : Game} {ε : ℝ≥0} :
    Game.advantage g₁ g₂ ≤ ε ↔
      |(Game.succProbability g₁ : ℝ) - (Game.succProbability g₂ : ℝ)| ≤ (ε : ℝ) := by
  rw [← NNReal.coe_le_coe, Game.coe_advantage]

/-- Lift a real-valued probability difference `|p - q| ≤ ε` to `Game.advantage` between
`coinGame`s. -/
theorem advantage_coinGame_le {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {ε : ℝ≥0} (h : |p - q| ≤ (ε : ℝ)) :
    Game.advantage (coinGame p hp0 hp1) (coinGame q hq0 hq1) ≤ ε := by
  rw [advantage_le_iff_abs_sub_le, coe_succProbability_coinGame, coe_succProbability_coinGame]
  exact h

/-- Nonnegative expectation `Real.toNNReal (∑ ω, (μ ω).toReal * f ω)` of a real-valued function
under a finite `PMF`. -/
@[expose] noncomputable def pmfExpectNNReal {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    (f : Ω → ℝ) : ℝ≥0 :=
  Real.toNNReal (∑ ω : Ω, (μ ω).toReal * f ω)

/-- Real coercion of `pmfExpectNNReal` when `f` is nonnegative on `μ.support`. -/
theorem coe_pmfExpectNNReal {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {f : Ω → ℝ}
    (hf : ∀ ω ∈ μ.support, 0 ≤ f ω) :
    (pmfExpectNNReal μ f : ℝ) = ∑ ω : Ω, (μ ω).toReal * f ω :=
  Real.coe_toNNReal _ (Cslib.Probability.PMF.sum_toReal_mul_nonneg μ hf)

/-- `pmfExpectNNReal μ f ≤ ε` iff the finite real expectation is at most `(ε : ℝ)`. -/
theorem pmfExpectNNReal_le_iff {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (f : Ω → ℝ) {ε : ℝ≥0} :
    pmfExpectNNReal μ f ≤ ε ↔ ∑ ω : Ω, (μ ω).toReal * f ω ≤ (ε : ℝ) :=
  Real.toNNReal_le_iff_le_coe

/-- If `f ω ≤ c` on `μ.support`, then `pmfExpectNNReal μ f ≤ c`. -/
theorem pmfExpectNNReal_le_of_support {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {f : Ω → ℝ}
    {c : ℝ≥0} (hf : ∀ ω ∈ μ.support, f ω ≤ (c : ℝ)) :
    pmfExpectNNReal μ f ≤ c :=
  (pmfExpectNNReal_le_iff μ f).mpr (Cslib.Probability.PMF.sum_toReal_mul_le_of_support μ hf)

/-- Support-restricted triangle inequality for differences of finite `PMF` real expectations:
if `|f ω - g ω| ≤ bound ω` on `μ.support`, then
`|(∑ ω, (μ ω).toReal * f ω) - (∑ ω, (μ ω).toReal * g ω)| ≤ ∑ ω, (μ ω).toReal * bound ω`. -/
theorem abs_sum_toReal_mul_sub_le_of_support {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    {f g bound : Ω → ℝ} (h : ∀ ω ∈ μ.support, |f ω - g ω| ≤ bound ω) :
    |(∑ ω : Ω, (μ ω).toReal * f ω) - (∑ ω : Ω, (μ ω).toReal * g ω)| ≤
      ∑ ω : Ω, (μ ω).toReal * bound ω := by
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  exact ((abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])).trans
    (Cslib.Probability.PMF.sum_toReal_mul_mono_support μ h)

private theorem measureProb_le_one_of_norm_le_one {κ : Type*} [Fintype κ]
    {ψ : EuclideanSpace ℂ κ} (hψ : ‖ψ‖ ≤ 1) (acc : Finset κ) :
    measureProb ψ acc ≤ 1 :=
  (measureProb_le_measureProb_univ ψ acc).trans (by
    rw [measureProb_univ]
    exact pow_le_one₀ (norm_nonneg ψ) hψ)

private theorem expect_measureProb_le_one {Ω κ : Type*} [Fintype Ω] [Nonempty Ω] [Fintype κ]
    (ψ : Ω → EuclideanSpace ℂ κ) (hψ : ∀ ω, ‖ψ ω‖ ≤ 1) (acc : Ω → Finset κ) :
    (𝔼 ω : Ω, measureProb (ψ ω) (acc ω)) ≤ 1 :=
  (expect_le_expect fun ω _ => measureProb_le_one_of_norm_le_one (hψ ω) (acc ω)).trans_eq
    (Fintype.expect_const (1 : ℝ))

private theorem norm_stdJointRun {ι Y W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W] [AddCommGroup Y]
    (A : QuantumOracleAlg ι Y W) (t : ℕ) :
    ‖stdJointRun A t‖ = ‖A.init‖ := by
  classical
  rw [stdJointRun_eq_decompAll_compJointRun, decompAll.norm_map, norm_compJointRun]

/-! ### Concrete QROM Game Constructors and Exact Hops -/

section ConcreteGames

/-- QROM game measuring a subnormalized quantum state `ψ` (`‖ψ‖ ≤ 1`) against acceptance set
`acc`. -/
noncomputable def stateQromGame {κ : Type*} [Fintype κ]
    (ψ : EuclideanSpace ℂ κ) (hψ : ‖ψ‖ ≤ 1) (acc : Finset κ) : Game :=
  coinGame (measureProb ψ acc) (measureProb_nonneg ψ acc)
    (measureProb_le_one_of_norm_le_one hψ acc)

/-- Success probability of `stateQromGame`. -/
@[simp, scoped grind =]
theorem succProbability_stateQromGame {κ : Type*} [Fintype κ]
    (ψ : EuclideanSpace ℂ κ) (hψ : ‖ψ‖ ≤ 1) (acc : Finset κ) :
    Game.succProbability (stateQromGame ψ hψ acc) = Real.toNNReal (measureProb ψ acc) :=
  succProbability_coinGame ..

/-- **Exact state-equivalence hop**: states with identical amplitudes on `acc` define the same
`Game`. -/
theorem stateQromGame_eq_of_norm_eq {κ : Type*} [Fintype κ]
    {ψ₁ ψ₂ : EuclideanSpace ℂ κ} (h₁ : ‖ψ₁‖ ≤ 1) (h₂ : ‖ψ₂‖ ≤ 1) (acc : Finset κ)
    (heq : ∀ x ∈ acc, ‖ψ₁.ofLp x‖ = ‖ψ₂.ofLp x‖) :
    stateQromGame ψ₁ h₁ acc = stateQromGame ψ₂ h₂ acc := by
  refine game_ext_of_coe_succProbability ?_
  simp only [stateQromGame, coe_succProbability_coinGame, measureProb]
  exact sum_congr rfl fun x hx => by rw [heq x hx]

/-- **State-distance game hop**: equal-norm subnormalized states (`‖ψ₁‖ = ‖ψ₂‖ ≤ 1`) have
`Game.advantage` at most `‖ψ₁ - ψ₂‖`. -/
theorem advantage_stateQromGame_le_norm_sub {κ : Type*} [Fintype κ]
    {ψ₁ ψ₂ : EuclideanSpace ℂ κ} (heq : ‖ψ₁‖ = ‖ψ₂‖) (h₁ : ‖ψ₁‖ ≤ 1) (acc : Finset κ) :
    (Game.advantage (stateQromGame ψ₁ h₁ acc)
      (stateQromGame ψ₂ (heq ▸ h₁) acc) : ℝ) ≤ ‖ψ₁ - ψ₂‖ := by
  rw [Game.coe_advantage]
  simp only [stateQromGame, coe_succProbability_coinGame]
  exact abs_measureProb_sub_le_norm_sub_of_norm_eq_le_one heq h₁ acc

/-- **Identical-until-bad hop on a shared quantum state**: if predicates `P₁` and `P₂` agree
outside `Bad`, then `Game.advantage` between measuring `P₁` and `P₂` on the same subnormalized
state `ψ` is bounded by `Game.succProbability (stateQromGame ψ hψ (univ.filter Bad))`. -/
theorem advantage_stateQromGame_le_bad {κ : Type*} [Fintype κ]
    (ψ : EuclideanSpace ℂ κ) (hψ : ‖ψ‖ ≤ 1)
    (P₁ P₂ Bad : κ → Prop) [DecidablePred P₁] [DecidablePred P₂] [DecidablePred Bad]
    (hagree : ∀ x, ¬ Bad x → (P₁ x ↔ P₂ x)) :
    Game.advantage (stateQromGame ψ hψ (univ.filter P₁))
      (stateQromGame ψ hψ (univ.filter P₂)) ≤
      Game.succProbability (stateQromGame ψ hψ (univ.filter Bad)) := by
  classical
  rw [advantage_le_iff_abs_sub_le]
  simp only [stateQromGame, coe_succProbability_coinGame]
  have hdir (R₁ R₂ : κ → Prop) [DecidablePred R₁] [DecidablePred R₂]
      (h : ∀ x, ¬ Bad x → R₁ x → R₂ x) :
      measureProb ψ (univ.filter R₁) ≤
        measureProb ψ (univ.filter R₂) + measureProb ψ (univ.filter Bad) := by
    have hsub : univ.filter R₁ ⊆ univ.filter R₂ ∪ univ.filter Bad := by
      intro x hx
      rw [mem_union, mem_filter, mem_filter]
      by_cases hb : Bad x
      · exact Or.inr ⟨mem_univ _, hb⟩
      · exact Or.inl ⟨mem_univ _, h x hb (mem_filter.mp hx).2⟩
    refine (measureProb_mono ψ hsub).trans ?_
    simp only [measureProb]
    exact Finset.sum_union_le_of_nonneg (fun _ _ => sq_nonneg _)
  have h1 := hdir P₁ P₂ (fun x hb => (hagree x hb).mp)
  have h2 := hdir P₂ P₁ (fun x hb => (hagree x hb).mpr)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Exact basis-embedding pushforward hop**: pushing a state along an injection `f` via
`pushState` preserves the `Game` identically. -/
theorem stateQromGame_pushState {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) (ψ : EuclideanSpace ℂ α) (hψ : ‖ψ‖ ≤ 1)
    (P : β → Prop) [DecidablePred P] :
    stateQromGame (pushState f ψ) ((norm_pushState hf ψ).le.trans hψ) (univ.filter P) =
      stateQromGame ψ hψ (univ.filter fun a => P (f a)) := by
  refine game_ext_of_coe_succProbability ?_
  simp only [stateQromGame, coe_succProbability_coinGame, measureProb_pushState hf ψ P]

/-- **Exact unitary/isometry equivalence hop**: any linear isometry `U` intertwining the acceptance
projectors `projOutcomes P₁` and `projOutcomes P₂` defines the same `Game`. -/
theorem stateQromGame_isometry {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (ψ : EuclideanSpace ℂ α) (hψ : ‖ψ‖ ≤ 1)
    (P₁ : α → Prop) [DecidablePred P₁] (P₂ : β → Prop) [DecidablePred P₂]
    (hcomm : projOutcomes P₂ (U ψ) = U (projOutcomes P₁ ψ)) :
    stateQromGame (U ψ) ((U.norm_map ψ).le.trans hψ) (univ.filter P₂) =
      stateQromGame ψ hψ (univ.filter P₁) := by
  refine game_ext_of_coe_succProbability ?_
  simp only [stateQromGame, coe_succProbability_coinGame, ← norm_projOutcomes_sq, hcomm, U.norm_map]

/-- Fixed-oracle QROM game executing sequential unitary algorithm `A` (`‖A.init‖ ≤ 1`) against
fixed oracle table `H` and accepting on `acc`. -/
noncomputable abbrev fixedOracleGame {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (acc : Finset (ι × V × W)) : Game :=
  stateQromGame (A.run step H) ((A.norm_run step H).le.trans hinit) acc

/-- Lift a real-valued acceptance-probability difference `|Pr[A^G ∈ acc] - Pr[A^H ∈ acc]| ≤ ε`
directly to `Game.advantage (fixedOracleGame ...) (fixedOracleGame ...) ≤ ε`. -/
theorem advantage_fixedOracleGame_le {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    {step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)}
    {A : QuantumOracleAlg ι V W} {hinit : ‖A.init‖ ≤ 1}
    {G H : ι → α} {acc : Finset (ι × V × W)} {ε : ℝ≥0}
    (h : |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤ (ε : ℝ)) :
    Game.advantage (fixedOracleGame step A hinit G acc)
      (fixedOracleGame step A hinit H acc) ≤ ε :=
  advantage_coinGame_le _ _ _ _ h

/-- A `0`-query quantum oracle algorithm yields the same `fixedOracleGame` on any oracle table. -/
theorem fixedOracleGame_eq_of_queries_zero {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1) (hq : A.queries = 0)
    (G H : ι → α) (acc : Finset (ι × V × W)) :
    fixedOracleGame step A hinit G acc = fixedOracleGame step A hinit H acc := by
  refine game_ext_of_coe_succProbability ?_
  simp only [stateQromGame, coe_succProbability_coinGame, QuantumOracleAlg.run,
    QuantumOracleAlg.runAt, hq, runValue]

/-- Joint-distribution QROM game: sample `ω ← μ`, run `A (z ω)` against oracle `H ω`, and test
acceptance in `acc (z ω)`. -/
noncomputable def jointQromGame {Ω Z ι V W α : Type*}
    [Fintype Ω] [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W))
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1) : Game :=
  coinGame
    (∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (H ω)) (acc (z ω)))
    (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (measureProb_nonneg _ _))
    (Cslib.Probability.PMF.sum_toReal_mul_le_of_support μ fun ω hmem =>
      measureProb_le_one_of_norm_le_one (((A (z ω)).norm_run step (H ω)).le.trans (hinit ω hmem)) _)

/-- Success probability of `jointQromGame`. -/
@[simp, scoped grind =]
theorem succProbability_jointQromGame {Ω Z ι V W α : Type*}
    [Fintype Ω] [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W))
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1) :
    Game.succProbability (jointQromGame step μ H z A acc hinit) =
      Real.toNNReal
        (∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (H ω)) (acc (z ω))) :=
  succProbability_coinGame ..

/-- Lift a real-valued joint-expectation difference between `G` and `H` directly to
`Game.advantage (jointQromGame ...) (jointQromGame ...) ≤ ε`. -/
theorem advantage_jointQromGame_le {Ω Z ι V W α : Type*}
    [Fintype Ω] [Fintype ι] [Fintype V] [Fintype W]
    {step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)}
    {μ : PMF Ω} {G H : Ω → ι → α} {z : Ω → Z}
    {A : Z → QuantumOracleAlg ι V W} {acc : Z → Finset (ι × V × W)}
    {hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1} {ε : ℝ≥0}
    (h : |(∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (G ω)) (acc (z ω))) -
        (∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (H ω)) (acc (z ω)))| ≤
        (ε : ℝ)) :
    Game.advantage (jointQromGame step μ G z A acc hinit)
      (jointQromGame step μ H z A acc hinit) ≤ ε :=
  advantage_coinGame_le _ _ _ _ h

/-- Lift pointwise acceptance-probability bounds on `μ.support` directly to
`Game.advantage (jointQromGame ...) (jointQromGame ...) ≤ pmfExpectNNReal μ b`. -/
theorem advantage_jointQromGame_le_of_pointwise {Ω Z ι V W α : Type*}
    [Fintype Ω] [Fintype ι] [Fintype V] [Fintype W]
    {step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)}
    {μ : PMF Ω} {G H : Ω → ι → α} {z : Ω → Z}
    {A : Z → QuantumOracleAlg ι V W} {acc : Z → Finset (ι × V × W)}
    {hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1} {b : Ω → ℝ}
    (h : ∀ ω ∈ μ.support,
      |measureProb ((A (z ω)).run step (G ω)) (acc (z ω)) -
        measureProb ((A (z ω)).run step (H ω)) (acc (z ω))| ≤ b ω) :
    Game.advantage (jointQromGame step μ G z A acc hinit)
      (jointQromGame step μ H z A acc hinit) ≤
      pmfExpectNNReal μ b := by
  refine advantage_jointQromGame_le ?_
  rw [coe_pmfExpectNNReal μ fun ω hmem => (abs_nonneg _).trans (h ω hmem)]
  exact abs_sum_toReal_mul_sub_le_of_support μ h

/-- Binding `fixedOracleGame` over a finite distribution `μ` equals `jointQromGame`. -/
theorem bind_fixedOracleGame_eq_jointQromGame {Ω Z ι V W α : Type*}
    [Fintype Ω] [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W))
    (hinit : ∀ ω, ‖(A (z ω)).init‖ ≤ 1) :
    (μ.bind fun ω => fixedOracleGame step (A (z ω)) (hinit ω) (H ω) (acc (z ω))) =
      jointQromGame step μ H z A acc (fun ω _ => hinit ω) := by
  refine game_ext_of_coe_succProbability ?_
  rw [Game.coe_succProbability, Cslib.Probability.PMF.bind_apply_toReal]
  simp only [jointQromGame, stateQromGame, coe_succProbability_coinGame, ← Game.coe_succProbability]

/-- **Exact joint-distribution hop**: oracles agreeing on `μ.support` define the same `Game`. -/
theorem jointQromGame_eq_of_support {Ω Z ι V W α : Type*}
    [Fintype Ω] [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) {G H : Ω → ι → α} (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W))
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (heq : ∀ ω ∈ μ.support, ∀ i, G ω i = H ω i) :
    jointQromGame step μ G z A acc hinit = jointQromGame step μ H z A acc hinit := by
  refine game_ext_of_coe_succProbability ?_
  simp only [jointQromGame, coe_succProbability_coinGame]
  exact Cslib.Probability.PMF.sum_toReal_mul_congr_support μ fun ω hmem => by
    rw [show G ω = H ω from funext (heq ω hmem)]

/-- Reparametrizing the side-information channel of `jointQromGame` through `g : Aux → Aux'`
yields the exact same `Game`. -/
theorem jointQromGame_comp {Ω Aux Aux' ι V W α : Type*}
    [Fintype Ω] [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (z : Ω → Aux) (g : Aux → Aux')
    (A : Aux' → QuantumOracleAlg ι V W) (acc : Aux' → Finset (ι × V × W))
    (hinit : ∀ ω, ω ∈ μ.support → ‖(A (g (z ω))).init‖ ≤ 1) :
    jointQromGame step μ H (fun ω => g (z ω)) A acc hinit =
      jointQromGame step μ H z (fun a => A (g a)) (fun a => acc (g a)) hinit := by
  refine game_ext_of_coe_succProbability ?_
  simp only [jointQromGame, coe_succProbability_coinGame]

/-- Random-oracle QROM game: sample an oracle `G ω` from `ν : PMF Ω` independently of `A` and
`acc`, execute `A` against `G ω`, and accept on `acc`. -/
noncomputable abbrev randOracleGame {Ω ι V W α : Type*}
    [Fintype Ω] [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (ν : PMF Ω) (G : Ω → ι → α) (acc : Finset (ι × V × W)) : Game :=
  jointQromGame step ν G (fun _ => ()) (fun _ => A) (fun _ => acc) (fun _ _ => hinit)

/-- Constant-oracle averaging equals the fixed-oracle game. -/
theorem randOracleGame_const {Ω ι V W α : Type*}
    [Fintype Ω] [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (ν : PMF Ω) (H : ι → α) (acc : Finset (ι × V × W)) :
    randOracleGame step A hinit ν (fun _ => H) acc = fixedOracleGame step A hinit H acc := by
  refine game_ext_of_coe_succProbability ?_
  simp only [jointQromGame, stateQromGame, coe_succProbability_coinGame,
    Cslib.Probability.PMF.sum_toReal_mul_const]

/-- Uniform QROM game executing `A` for `t` queries against a uniformly random oracle `H : ι → α`
and testing the (possibly oracle-dependent) acceptance set `acc H`. -/
noncomputable def uniformROGameAt {ι V W α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α] [Nonempty α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (acc : (ι → α) → Finset (ι × V × W)) : Game :=
  coinGame
    (𝔼 H : ι → α, measureProb (A.runAt step H t) (acc H))
    (expect_nonneg fun _ _ => measureProb_nonneg _ _)
    (expect_measureProb_le_one (fun H => A.runAt step H t)
      (fun H => (A.norm_runAt step H t).le.trans hinit) acc)

/-- Uniform QROM game executing `A` for all `A.queries` queries against a uniformly random oracle
`H : ι → α` and accepting on `acc H`. -/
noncomputable abbrev uniformROGame {ι V W α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α] [Nonempty α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (acc : (ι → α) → Finset (ι × V × W)) : Game :=
  uniformROGameAt step A hinit A.queries acc

/-- Success probability of `uniformROGameAt`. -/
@[simp, scoped grind =]
theorem succProbability_uniformROGameAt {ι V W α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α] [Nonempty α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (acc : (ι → α) → Finset (ι × V × W)) :
    Game.succProbability (uniformROGameAt step A hinit t acc) =
      Real.toNNReal (𝔼 H : ι → α, measureProb (A.runAt step H t) (acc H)) :=
  succProbability_coinGame ..

/-- Exact `Game` equality between `uniformROGame` (for a fixed acceptance set `acc`) and
`randOracleGame` under `PMF.uniformOfFintype (ι → α)`. -/
theorem uniformROGame_eq_randOracle {ι V W α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α] [Nonempty α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1) (acc : Finset (ι × V × W)) :
    uniformROGame step A hinit (fun _ => acc) =
      randOracleGame step A hinit (PMF.uniformOfFintype (ι → α)) id acc := by
  refine game_ext_of_coe_succProbability ?_
  simp only [uniformROGameAt, jointQromGame, coe_succProbability_coinGame, id_eq,
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum, QuantumOracleAlg.run]

/-- Real salted shared-RO game: sample uniform `H : ι → α` and uniform salts `s : Fin τ → ι₀`,
pass `y_j = H (emb (j, s j))` to `A`, and run `A y` against `H`. -/
noncomputable def saltedRORealGame {τ : ℕ} {ι₀ ι V W α : Type*}
    [Fintype ι₀] [Nonempty ι₀] [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    [Fintype α] [Nonempty α]
    (emb : Fin τ × ι₀ ↪ ι)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → α) → QuantumOracleAlg ι V W)
    (acc : (Fin τ → α) → Finset (ι × V × W))
    (hinit : ∀ y : Fin τ → α, ‖(A y).init‖ ≤ 1) : Game :=
  coinGame
    (𝔼 H : ι → α, 𝔼 s : Fin τ → ι₀,
      measureProb ((A (fun j => H (emb (j, s j)))).run step H)
        (acc (fun j => H (emb (j, s j)))))
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => measureProb_nonneg _ _)
    ((expect_le_expect fun H _ =>
      expect_measureProb_le_one
        (fun s : Fin τ → ι₀ => (A (fun j => H (emb (j, s j)))).run step H)
        (fun _ => ((A _).norm_run step H).le.trans (hinit _))
        (fun s => acc (fun j => H (emb (j, s j))))).trans_eq (Fintype.expect_const (1 : ℝ)))

/-- Success probability of `saltedRORealGame`. -/
@[simp, scoped grind =]
theorem succProbability_saltedRORealGame {τ : ℕ} {ι₀ ι V W α : Type*}
    [Fintype ι₀] [Nonempty ι₀] [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    [Fintype α] [Nonempty α]
    (emb : Fin τ × ι₀ ↪ ι)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → α) → QuantumOracleAlg ι V W)
    (acc : (Fin τ → α) → Finset (ι × V × W))
    (hinit : ∀ y : Fin τ → α, ‖(A y).init‖ ≤ 1) :
    Game.succProbability (saltedRORealGame emb step A acc hinit) =
      Real.toNNReal
        (𝔼 H : ι → α, 𝔼 s : Fin τ → ι₀,
          measureProb ((A (fun j => H (emb (j, s j)))).run step H)
            (acc (fun j => H (emb (j, s j))))) :=
  succProbability_coinGame ..

/-- Exact `Game` equality between `saltedRORealGame` and `jointQromGame` under the uniform product
distribution `(ι → α) × (Fin τ → ι₀)`. -/
theorem saltedRORealGame_eq_jointQromGame {τ : ℕ} {ι₀ ι V W α : Type*}
    [Fintype ι₀] [Nonempty ι₀] [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    [Fintype α] [Nonempty α]
    (emb : Fin τ × ι₀ ↪ ι)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → α) → QuantumOracleAlg ι V W)
    (acc : (Fin τ → α) → Finset (ι × V × W))
    (hinit : ∀ y : Fin τ → α, ‖(A y).init‖ ≤ 1) :
    saltedRORealGame emb step A acc hinit =
      jointQromGame step (PMF.uniformOfFintype ((ι → α) × (Fin τ → ι₀)))
        Prod.fst (fun p => fun j => p.1 (emb (j, p.2 j))) A acc (fun _ _ => hinit _) := by
  refine game_ext_of_coe_succProbability ?_
  simp only [saltedRORealGame, jointQromGame, coe_succProbability_coinGame,
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul, mul_inv, mul_assoc]

/-- Ideal salted shared-RO game: sample uniform `H : ι → α` and fresh independent uniform outputs
`y : Fin τ → α`, and run `A y` against `H`. -/
noncomputable def saltedROIdealGame {τ : ℕ} {ι V W α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α] [Nonempty α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → α) → QuantumOracleAlg ι V W)
    (acc : (Fin τ → α) → Finset (ι × V × W))
    (hinit : ∀ y : Fin τ → α, ‖(A y).init‖ ≤ 1) : Game :=
  coinGame
    (𝔼 H : ι → α, 𝔼 y : Fin τ → α, measureProb ((A y).run step H) (acc y))
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => measureProb_nonneg _ _)
    ((expect_le_expect fun H _ =>
      expect_measureProb_le_one
        (fun y : Fin τ → α => (A y).run step H)
        (fun y => ((A y).norm_run step H).le.trans (hinit y))
        acc).trans_eq (Fintype.expect_const (1 : ℝ)))

/-- Success probability of `saltedROIdealGame`. -/
@[simp, scoped grind =]
theorem succProbability_saltedROIdealGame {τ : ℕ} {ι V W α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α] [Nonempty α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → α) → QuantumOracleAlg ι V W)
    (acc : (Fin τ → α) → Finset (ι × V × W))
    (hinit : ∀ y : Fin τ → α, ‖(A y).init‖ ≤ 1) :
    Game.succProbability (saltedROIdealGame step A acc hinit) =
      Real.toNNReal (𝔼 H : ι → α, 𝔼 y : Fin τ → α, measureProb ((A y).run step H) (acc y)) :=
  succProbability_coinGame ..

end ConcreteGames

/-! ### Standard and Target-Hiding O2H Game Hops (`[AHU2019]`) -/

section O2HHops

variable {Ω Z ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- Nonnegative O2H extraction probability `P_guess ∈ ℝ≥0` of the truncated extractor
`o2hExtractor A t` (`t < A.queries`) hitting `S`. -/
noncomputable def qromExtractProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) : ℝ≥0 :=
  ⟨extractProb step A H S, extractProb_nonneg step A H S⟩

/-- Real coercion of `qromExtractProb`. -/
@[simp, scoped grind =]
theorem coe_qromExtractProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) :
    (qromExtractProb step A H S : ℝ) = extractProb step A H S := by
  rfl

/-- For subnormalized initial state `‖A.init‖ ≤ 1`, `qromExtractProb` is at most `1`. -/
theorem qromExtractProb_le_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1) (H : ι → α) (S : Finset ι) :
    qromExtractProb step A H S ≤ 1 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_qromExtractProb]
  unfold extractProb
  split_ifs with hq
  · exact zero_le_one
  · have hqpos : (0 : ℝ) < A.queries := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    calc (A.queries : ℝ)⁻¹ * ∑ t ∈ range A.queries, ‖setQueryProj S (A.runAt step H t)‖ ^ 2
        ≤ (A.queries : ℝ)⁻¹ * ∑ _t ∈ range A.queries, (1 : ℝ) := by
          gcongr with t _
          rw [norm_sq_setQueryProj_eq_measureProb]
          exact measureProb_le_one_of_norm_le_one ((A.norm_runAt step H t).le.trans hinit) _
      _ = 1 := by
          rw [sum_const, card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hqpos.ne']

/-- Nonnegative expected O2H extraction probability over a joint distribution `μ : PMF Ω`. -/
noncomputable def qromJointExtractProb [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) : ℝ≥0 :=
  pmfExpectNNReal μ fun ω => extractProb step (A (z ω)) (H ω) (S ω)

/-- Real coercion of `qromJointExtractProb`. -/
@[simp, scoped grind =]
theorem coe_qromJointExtractProb [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) :
    (qromJointExtractProb step μ H S z A : ℝ) =
      ∑ ω : Ω, (μ ω).toReal * extractProb step (A (z ω)) (H ω) (S ω) :=
  coe_pmfExpectNNReal μ fun _ _ => extractProb_nonneg ..

/-- For subnormalized initial states on `μ.support`, `qromJointExtractProb` is at most `1`. -/
theorem qromJointExtractProb_le_one [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1) :
    qromJointExtractProb step μ H S z A ≤ 1 :=
  pmfExpectNNReal_le_of_support μ fun ω hmem =>
    NNReal.coe_le_one.mpr (qromExtractProb_le_one step (A (z ω)) (hinit ω hmem) (H ω) (S ω))

/-- **Deterministic standard O2H game hop (`[AHU2019]`)**:
reprogramming `H` to `G` inside `S` shifts any subnormalized `q`-query algorithm by at most
`2 * q * √(qromExtractProb step A H S)` in `ℝ≥0`. -/
theorem advantage_o2h_deterministic
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    {G H : ι → α} {S : Finset ι} (hagree : ∀ i ∉ S, G i = H i)
    (acc : Finset (ι × V × W)) :
    Game.advantage (fixedOracleGame step A hinit G acc)
      (fixedOracleGame step A hinit H acc) ≤
      2 * (A.queries : ℝ≥0) * NNReal.sqrt (qromExtractProb step A H S) :=
  advantage_fixedOracleGame_le (by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, Real.coe_sqrt,
      coe_qromExtractProb] using o2h_deterministic_prob step A hinit hagree acc)

/-- **General probabilistic standard O2H game hop (`[AHU2019]`, linear form)**:
for any joint distribution `μ : PMF Ω` with `G ω = H ω` outside `S ω` and `(A (z ω)).queries ≤ q`,
`Game.advantage G_G G_H ≤ 2 * q * √(qromJointExtractProb step μ H S z A)` in `ℝ≥0`. -/
theorem advantage_o2h_standard [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    Game.advantage (jointQromGame step μ G z A acc hinit)
      (jointQromGame step μ H z A acc hinit) ≤
      2 * (q : ℝ≥0) * NNReal.sqrt (qromJointExtractProb step μ H S z A) :=
  advantage_jointQromGame_le (by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, Real.coe_sqrt,
      coe_qromJointExtractProb] using o2h_standard step μ G H S z A acc q hq hinit hagree)

/-- **General probabilistic standard O2H game hop (`[AHU2019]`, outer square-root form)**:
`nnDist (√(Game.succProbability G_G)) (√(Game.succProbability G_H)) ≤
2 * q * √(qromJointExtractProb ...)` in `ℝ≥0`. -/
theorem sqrtDist_o2h_standard [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    nnDist (NNReal.sqrt (Game.succProbability (jointQromGame step μ G z A acc hinit)))
      (NNReal.sqrt (Game.succProbability (jointQromGame step μ H z A acc hinit))) ≤
      2 * (q : ℝ≥0) * NNReal.sqrt (qromJointExtractProb step μ H S z A) := by
  rw [← NNReal.coe_le_coe, coe_nnDist, NNReal.dist_eq]
  simpa only [Real.coe_sqrt, jointQromGame, coe_succProbability_coinGame, NNReal.coe_mul,
    NNReal.coe_ofNat, NNReal.coe_natCast, coe_qromJointExtractProb] using
    o2h_standard_sqrt step μ G H S z A acc q hq hagree

/-- **Multi-target O2H hiding game hop (`[AHU2019]`)**:
reprogramming fixed base oracle `H` on random target sets `S ω` (`ω ← ν`) with marginal hit
probability `≤ δ` shifts any subnormalized `q`-query algorithm by at most `2 * q * √δ` in `ℝ≥0`. -/
theorem advantage_o2h_multi_target_hiding [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (ν : PMF Ω) (G : Ω → ι → α) (S : Ω → Finset ι)
    (hagree : ∀ ω ∈ ν.support, ∀ i ∉ S ω, G ω i = H i)
    {δ : ℝ≥0}
    (hmarg : ∀ i : ι, (∑ ω : Ω, if i ∈ S ω then (ν ω).toReal else 0) ≤ (δ : ℝ))
    (acc : Finset (ι × V × W)) :
    Game.advantage (randOracleGame step A hinit ν G acc)
      (fixedOracleGame step A hinit H acc) ≤
      2 * (A.queries : ℝ≥0) * NNReal.sqrt δ :=
  advantage_coinGame_le _ _ _ _ (by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, Real.coe_sqrt] using
      o2h_multi_target_hiding step A hinit H ν G S hagree hmarg acc)

/-- **Single-target uniform O2H hiding game hop (`[AHU2019]`)**:
reprogramming `H` at a uniformly random point `x : ι` shifts any subnormalized `q`-query algorithm
by at most `2 * q / √|ι|` in `ℝ≥0`. -/
theorem advantage_o2h_single_target_hiding [Nonempty ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (v : ι → α) (acc : Finset (ι × V × W)) :
    Game.advantage
      (randOracleGame step A hinit (PMF.uniformOfFintype ι)
        (fun x => Function.update H x (v x)) acc)
      (fixedOracleGame step A hinit H acc) ≤
      2 * (A.queries : ℝ≥0) / NNReal.sqrt (Fintype.card ι) :=
  advantage_coinGame_le _ _ _ _ (by
    simpa only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, Real.coe_sqrt] using
      o2h_single_target_hiding step A hinit H v acc)

omit [DecidableEq ι] in
/-- **Salted multi-target O2H hiding game hop (`[AHU2019]`, zero `√τ` loss)**:
simultaneously reprogramming `H` at `τ` independent uniform secrets embedded via
`emb : Fin τ × ι₀ ↪ ι` shifts any static `q`-query algorithm by at most `2 * q / √|ι₀|` in
`ℝ≥0`. -/
theorem advantage_o2h_salted_embedded_hiding {τ : ℕ} {ι₀ : Type*} [Fintype ι₀] [Nonempty ι₀]
    (emb : Fin τ × ι₀ ↪ ι)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (G : (Fin τ → ι₀) → ι → α)
    (hagree : ∀ s : Fin τ → ι₀, ∀ i : ι, (∀ j : Fin τ, emb (j, s j) ≠ i) → G s i = H i)
    (acc : Finset (ι × V × W)) :
    Game.advantage
      (randOracleGame step A hinit (PMF.uniformOfFintype (Fin τ → ι₀)) G acc)
      (fixedOracleGame step A hinit H acc) ≤
      2 * (A.queries : ℝ≥0) / NNReal.sqrt (Fintype.card ι₀) :=
  advantage_coinGame_le _ _ _ _ (by
    simpa only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, Real.coe_sqrt] using
      o2h_salted_embedded_hiding emb step A hinit H G hagree acc)

/-- **Uniform shared-RO salted output-hiding game hop (`[AHU2019]`)**:
replacing `τ` salted random-oracle outputs `H (emb (j, s j))` by fresh independent uniform values
`y : Fin τ → α` shifts any static `q`-query quantum distinguisher by at most `2 * q / √|ι₀|` in
`ℝ≥0`. -/
theorem advantage_o2h_salted_ro_output_hiding {τ : ℕ} {ι₀ : Type*}
    [Fintype ι₀] [Nonempty ι₀] [Fintype α] [Nonempty α]
    (emb : Fin τ × ι₀ ↪ ι)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → α) → QuantumOracleAlg ι V W)
    (acc : (Fin τ → α) → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ y : Fin τ → α, (A y).queries ≤ q)
    (hinit : ∀ y : Fin τ → α, ‖(A y).init‖ ≤ 1) :
    Game.advantage
      (saltedRORealGame emb step A acc hinit)
      (saltedROIdealGame step A acc hinit) ≤
      2 * (q : ℝ≥0) / NNReal.sqrt (Fintype.card ι₀) :=
  advantage_coinGame_le _ _ _ _ (by
    simpa only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
      Real.coe_sqrt] using o2h_salted_ro_output_hiding emb step A acc q hq hinit)

end O2HHops

/-! ### Semi-Classical O2H and Find-Event Game Hops (`[AHU2019]`) -/

section SemiClassicalHops

variable {Ω Z ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- Nonnegative semi-classical cumulative find probability `P_find ∈ ℝ≥0` of querying `S` across
the punctured execution of `A` against `H`. -/
noncomputable def qromFindProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) : ℝ≥0 :=
  ⟨semiClassicalFindProb step A H S, semiClassicalFindProb_nonneg step A H S⟩

/-- Real coercion of `qromFindProb`. -/
@[simp, scoped grind =]
theorem coe_qromFindProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) :
    (qromFindProb step A H S : ℝ) = semiClassicalFindProb step A H S := by
  rfl

/-- For subnormalized initial state `‖A.init‖ ≤ 1`, `qromFindProb` is at most `1`. -/
theorem qromFindProb_le_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1) (H : ι → α) (S : Finset ι) :
    qromFindProb step A H S ≤ 1 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_qromFindProb]
  have h := norm_sq_runPunctured_add_findProb step A H S A.queries
  unfold semiClassicalFindProb
  nlinarith [norm_nonneg (runPunctured step A H S A.queries), norm_nonneg A.init]

/-- Oracles agreeing outside `S` induce identical `qromFindProb`. -/
theorem qromFindProb_eq_of_agree_compl
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) :
    qromFindProb step A G S = qromFindProb step A H S :=
  NNReal.coe_injective (semiClassicalFindProb_eq_of_agree_compl step A hagree)

/-- Nonnegative expected semi-classical find probability over a joint distribution `μ : PMF Ω`. -/
noncomputable def qromJointFindProb [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) : ℝ≥0 :=
  pmfExpectNNReal μ fun ω => semiClassicalFindProb step (A (z ω)) (H ω) (S ω)

/-- Real coercion of `qromJointFindProb`. -/
@[simp, scoped grind =]
theorem coe_qromJointFindProb [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) :
    (qromJointFindProb step μ H S z A : ℝ) =
      ∑ ω : Ω, (μ ω).toReal * semiClassicalFindProb step (A (z ω)) (H ω) (S ω) :=
  coe_pmfExpectNNReal μ fun _ _ => semiClassicalFindProb_nonneg ..

/-- For subnormalized initial states on `μ.support`, `qromJointFindProb` is at most `1`. -/
theorem qromJointFindProb_le_one [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1) :
    qromJointFindProb step μ H S z A ≤ 1 :=
  pmfExpectNNReal_le_of_support μ fun ω hmem =>
    NNReal.coe_le_one.mpr (qromFindProb_le_one step (A (z ω)) (hinit ω hmem) (H ω) (S ω))

/-- **Deterministic semi-classical O2H game hop (`[AHU2019]`)**:
`Game.advantage G_G G_H ≤ 2 * √(q * qromFindProb step A H S)` with the quadratic `√q` saving. -/
theorem advantage_o2h_semiclassical
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    {G H : ι → α} {S : Finset ι} (hagree : ∀ i ∉ S, G i = H i)
    (acc : Finset (ι × V × W)) :
    Game.advantage (fixedOracleGame step A hinit G acc)
      (fixedOracleGame step A hinit H acc) ≤
      2 * NNReal.sqrt ((A.queries : ℝ≥0) * qromFindProb step A H S) :=
  advantage_fixedOracleGame_le (by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_sqrt, NNReal.coe_natCast,
      coe_qromFindProb] using o2h_semiclassical_prob step A hinit hagree acc)

/-- **Probabilistic semi-classical O2H game hop (`[AHU2019]`)**:
`Game.advantage G_G G_H ≤ 2 * √(q * qromJointFindProb step μ H S z A)`. -/
theorem advantage_o2h_semiclassical_standard [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    Game.advantage (jointQromGame step μ G z A acc hinit)
      (jointQromGame step μ H z A acc hinit) ≤
      2 * NNReal.sqrt ((q : ℝ≥0) * qromJointFindProb step μ H S z A) :=
  advantage_jointQromGame_le (by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_sqrt, NNReal.coe_natCast,
      coe_qromJointFindProb] using
      o2h_semiclassical_standard step μ G H S z A acc q hq hinit hagree)

/-- **Probabilistic semi-classical O2H game hop (`[AHU2019]`, outer square-root form)**:
`nnDist (√(Game.succProbability G_G)) (√(Game.succProbability G_H)) ≤
2 * √(q * qromJointFindProb ...)` in `ℝ≥0`. -/
theorem sqrtDist_o2h_semiclassical_standard [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    nnDist (NNReal.sqrt (Game.succProbability (jointQromGame step μ G z A acc hinit)))
      (NNReal.sqrt (Game.succProbability (jointQromGame step μ H z A acc hinit))) ≤
      2 * NNReal.sqrt ((q : ℝ≥0) * qromJointFindProb step μ H S z A) := by
  rw [← NNReal.coe_le_coe, coe_nnDist, NNReal.dist_eq]
  simpa only [Real.coe_sqrt, jointQromGame, coe_succProbability_coinGame, NNReal.coe_mul,
    NNReal.coe_ofNat, NNReal.coe_natCast, coe_qromJointFindProb] using
    o2h_semiclassical_standard_sqrt step μ G H S z A acc q hq hagree

end SemiClassicalHops

/-! ### Compressed-Oracle Lazy-Sampling and Bad-Event Game Hops (`[Zhandry2019]`, `[CFHL2021]`) -/

section CompressedOracleHops

variable {ι Y W : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W] [AddCommGroup Y]

/-- Purified standard-QROM game executing `A` for `t` queries in `stdJointRun` and testing joint
adversary/oracle event `E`. -/
noncomputable def stdOracleGame (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (E : (ι × Y × W) → (ι → Y) → Prop)
    [DecidablePred fun p : (ι × Y × W) × OracleDB ι Y =>
      ∃ H : ι → Y, p.2 = Option.some ∘ H ∧ E p.1 H] : Game :=
  stateQromGame (stdJointRun A t) ((norm_stdJointRun A t).le.trans hinit)
    (univ.filter fun p : (ι × Y × W) × OracleDB ι Y =>
      ∃ H : ι → Y, p.2 = Option.some ∘ H ∧ E p.1 H)

/-- Success probability of `stdOracleGame`. -/
@[simp, scoped grind =]
theorem succProbability_stdOracleGame (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (E : (ι × Y × W) → (ι → Y) → Prop)
    [DecidablePred fun p : (ι × Y × W) × OracleDB ι Y =>
      ∃ H : ι → Y, p.2 = Option.some ∘ H ∧ E p.1 H] :
    Game.succProbability (stdOracleGame A hinit t E) =
      Real.toNNReal (measureProb (stdJointRun A t)
        (univ.filter fun p : (ι × Y × W) × OracleDB ι Y =>
          ∃ H : ι → Y, p.2 = Option.some ∘ H ∧ E p.1 H)) :=
  succProbability_stateQromGame ..

/-- **Purified standard-oracle exact hop**: standard uniform QROM execution equals purified
`stdOracleGame` as a `Game`. -/
theorem uniformROGameAt_eq_stdOracle (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (E : (ι × Y × W) → (ι → Y) → Prop)
    [∀ H, DecidablePred fun a => E a H]
    [DecidablePred fun p : (ι × Y × W) × OracleDB ι Y =>
      ∃ H : ι → Y, p.2 = Option.some ∘ H ∧ E p.1 H] :
    uniformROGameAt addStep A hinit t (fun H => univ.filter fun a => E a H) =
      stdOracleGame A hinit t E := by
  refine game_ext_of_coe_succProbability ?_
  simp only [uniformROGameAt, stdOracleGame, stateQromGame, coe_succProbability_coinGame]
  have hstd := measureProb_stdJointRun_eq_expect A t E
  refine (expect_congr rfl fun H _ => congrArg (measureProb _)
    (Finset.ext fun _ => by simp only [mem_filter])).trans (hstd.symm.trans
    (congrArg (measureProb _) (Finset.ext fun _ => by simp only [mem_filter])))

variable [DecidableEq Y]

/-- Purified compressed-oracle QROM game executing `A` for `t` queries in Zhandry's compressed
standard oracle (`compJointRun`) and testing joint adversary/database predicate `E`. -/
noncomputable abbrev compJointGame (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (E : (ι × Y × W) × OracleDB ι Y → Prop) [DecidablePred E] : Game :=
  stateQromGame (compJointRun A t) ((norm_compJointRun A t).le.trans hinit) (univ.filter E)

/-- Purified compressed-oracle QROM game executing `A` for `t` queries in Zhandry's compressed
standard oracle (`compJointRun`) and testing adversary-register predicate `P`. -/
noncomputable abbrev compOracleGame (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (P : ι × Y × W → Prop) [DecidablePred P] : Game :=
  compJointGame A hinit t fun p => P p.1

/-- Compressed-oracle database bad-event game: execute `A` for `t` queries in Zhandry's compressed
standard oracle and test whether the recorded database satisfies `Bad`. -/
noncomputable abbrev compBadDBGame (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (Bad : OracleDB ι Y → Prop) [DecidablePred Bad] : Game :=
  compJointGame A hinit t fun p => Bad p.2

/-- **Compressed-oracle lazy-sampling exact hop (`[Zhandry2019]`, `[CFHL2021]`)**:
for any adversary-register acceptance predicate `P`, standard uniform QROM execution equals
Zhandry's compressed standard oracle `compOracleGame` as a `Game`. -/
theorem uniformROGameAt_eq_compOracle (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (P : ι × Y × W → Prop) [DecidablePred P] :
    uniformROGameAt addStep A hinit t (fun _ => univ.filter P) =
      compOracleGame A hinit t P := by
  refine game_ext_of_coe_succProbability ?_
  simp only [uniformROGameAt, stateQromGame, coe_succProbability_coinGame,
    measureProb_compJointRun_adv_eq_expect]

/-- **Compressed-oracle database bad-event bound (`[Zhandry2019]`, `[CFHL2021]`)**:
if `Bad` is false on the empty database and step `t` has single-slot stability budget `B t : ℝ≥0`
on databases of support size `≤ t`, then `compBadDBGame A hinit q Bad` succeeds with `ℝ≥0`
probability at most `(∑ t ∈ range q, √(6 * B t / |Y|))²`. -/
theorem succProbability_compBadDBGame_le (R : QromRange Y)
    (Bad : OracleDB ι Y → Prop) [DecidablePred Bad]
    (hinit_notBad : ¬ Bad (fun _ => none)) (B : ℕ → ℝ≥0)
    (hstable : ∀ (t : ℕ) (x : ι) (D : OracleDB ι Y), (dbSupport D).card ≤ t →
      ∃ F : Finset Y, (F.card : ℝ≥0) ≤ B t ∧
        ((∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → ¬ Bad (Function.update D x d)) ∨
         (∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → Bad (Function.update D x d))))
    (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1) (q : ℕ) :
    Game.succProbability (compBadDBGame A hinit q Bad) ≤
      (∑ t ∈ range q, NNReal.sqrt (6 * B t / (Fintype.card Y : ℝ≥0))) ^ 2 := by
  rw [← NNReal.coe_le_coe]
  simp only [stateQromGame, coe_succProbability_coinGame, ← norm_projOutcomes_sq]
  have hnb := (norm_projDB_compJointRun_le R Bad hinit_notBad (fun t => (B t : ℝ))
    (fun t x D hc => by
      obtain ⟨F, hFc, hstab⟩ := hstable t x D hc
      exact ⟨F, by exact_mod_cast hFc, hstab⟩) A q).trans
    (mul_le_of_le_one_right (sum_nonneg fun _ _ => Real.sqrt_nonneg _) hinit)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnb 2
  simpa only [projDB, NNReal.coe_pow, NNReal.coe_sum, Real.coe_sqrt, NNReal.coe_div,
    NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast] using hsq

end CompressedOracleHops

/-! ### Measure-and-Reprogram Game-Playing Hops (`[DFMS2019]`) -/

section MeasureReprogramHops

variable {ι V W α Z : Type*} [Fintype ι] [Fintype V] [Fintype W] [Fintype α] [Nonempty α]
  [DecidableEq ι]

/-- Real-QROM game for Measure-and-Reprogram: sample uniform `H : ι → α`, run `A` against `H`,
and accept when `pred (outX p) (H (outX p)) (outZ p) = true`. -/
noncomputable abbrev mrRealGame
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool) : Game :=
  uniformROGame step A hinit fun H =>
    univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true

/-- Algebraic Measure-and-Reprogram branch-average game: uniform expectation over `(H, Θ)` of
`∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀`. -/
noncomputable def mrSimGame
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool) : Game :=
  coinGame
    (𝔼 hΘ : (ι → α) × α, ∑ x₀ : ι, mrSimProb step A outX outZ pred hΘ.1 hΘ.2 x₀)
    (expect_nonneg fun _ _ => sum_nonneg fun _ _ => mrSimProb_nonneg ..)
    ((expect_le_expect fun hΘ _ =>
      (sum_mrSimProb_le_norm_sq step A outX outZ pred hΘ.1 hΘ.2).trans
        (pow_le_one₀ (norm_nonneg A.init) hinit)).trans_eq (Fintype.expect_const (1 : ℝ)))

/-- Success probability of `mrSimGame`. -/
@[simp, scoped grind =]
theorem succProbability_mrSimGame
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool) :
    Game.succProbability (mrSimGame step A hinit outX outZ pred) =
      Real.toNNReal
        (𝔼 hΘ : (ι → α) × α, ∑ x₀ : ι, mrSimProb step A outX outZ pred hΘ.1 hΘ.2 x₀) :=
  succProbability_coinGame ..

/-- **Measure-and-Reprogram game-playing bound (`[DFMS2019]`)**:
the real-QROM acceptance probability `Game.succProbability (mrRealGame ...)` is at most
`(2 * A.queries + 1)² * Game.succProbability (mrSimGame ...)`. -/
theorem succProbability_measure_and_reprogram
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool) :
    Game.succProbability (mrRealGame step A hinit outX outZ pred) ≤
      ((2 * A.queries + 1 : ℕ) : ℝ≥0) ^ 2 *
        Game.succProbability (mrSimGame step A hinit outX outZ pred) := by
  rw [← NNReal.coe_le_coe]
  simpa only [uniformROGameAt, mrSimGame, coe_succProbability_coinGame, QuantumOracleAlg.run,
    NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast] using
    dfms19_measure_and_reprogram step A outX outZ pred

/-- **Single-round non-adaptive Fiat–Shamir QROM soundness game hop (`[DFMS2019]`)**:
from statistical challenge soundness `∀ x₀, Pr_Θ[∃ z, pred x₀ Θ z = true] ≤ ε` (`ε : ℝ≥0`),
every subnormalized `q`-query algorithm satisfies
`Game.succProbability (mrRealGame ...) ≤ (2 * A.queries + 1)² * ε`. -/
theorem succProbability_fiat_shamir_soundness
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) [∀ x₀ Θ, Decidable (∃ z : Z, pred x₀ Θ z = true)] {ε : ℝ≥0}
    (hsound : ∀ x₀ : ι,
      (𝔼 Θ : α, (if ∃ z : Z, pred x₀ Θ z = true then (1 : ℝ) else 0)) ≤ (ε : ℝ)) :
    Game.succProbability (mrRealGame step A hinit outX outZ pred) ≤
      ((2 * A.queries + 1 : ℕ) : ℝ≥0) ^ 2 * ε := by
  rw [← NNReal.coe_le_coe]
  simpa only [uniformROGameAt, coe_succProbability_coinGame, QuantumOracleAlg.run,
    NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast] using
    dfms19_fiat_shamir_soundness step A hinit outX outZ pred ε.coe_nonneg hsound

end MeasureReprogramHops

/-! ### Concise Attack, Boundary, and Multi-Hop Composition Witnesses -/

section Witnesses

-- 1-query distinguisher over `ZMod 2` separating constant-0 from constant-1 oracle with
-- exact `Game.advantage = 1` (refuting `≤ 1/2` and `Game.Indistinguishable`).
private example :
    let A : QuantumOracleAlg (Fin 1) (ZMod 2) Unit :=
      { queries := 1, init := ket ((0 : Fin 1), (0 : ZMod 2), ())
        unitary := fun _ => LinearIsometry.id }
    let G₀ := fixedOracleGame addStep A (norm_ket _).le (fun _ => (0 : ZMod 2)) {(0, 1, ())}
    let G₁ := fixedOracleGame addStep A (norm_ket _).le (fun _ => (1 : ZMod 2)) {(0, 1, ())}
    Game.advantage G₀ G₁ = 1 ∧
      ¬ Game.Indistinguishable (fun (_ : Unit) _ => G₀) (fun _ _ => G₁) (fun _ => True) := by
  intro A G₀ G₁
  have hrun (c : ZMod 2) : A.run addStep (fun _ => c) = ket ((0 : Fin 1), c, ()) := by
    simp only [A, QuantumOracleAlg.run, QuantumOracleAlg.runAt, runValue,
      LinearIsometry.id_apply, valueOracle_addStep_ket, zero_add]
  have h0 : Game.succProbability G₀ = 0 := by
    apply NNReal.coe_injective
    simp only [G₀, stateQromGame, coe_succProbability_coinGame, hrun, measureProb_ket,
      mem_singleton, Prod.mk.injEq, true_and, and_true, show ((0 : ZMod 2) ≠ 1) by decide,
      ↓reduceIte, NNReal.coe_zero]
  have h1 : Game.succProbability G₁ = 1 := by
    apply NNReal.coe_injective
    simp only [G₁, stateQromGame, coe_succProbability_coinGame, hrun, measureProb_ket,
      mem_singleton, ↓reduceIte, NNReal.coe_one]
  have hadv : Game.advantage G₀ G₁ = 1 := by
    apply NNReal.coe_injective
    rw [Game.coe_advantage, h0, h1]
    norm_num
  refine ⟨hadv, fun hind => ?_⟩
  have hconst : Filter.Tendsto (fun _ : ℕ => (1 : ℝ≥0)) Filter.atTop (nhds 0) := by
    simpa only [hadv, pow_zero, one_mul] using hind () trivial 0
  exact one_ne_zero (tendsto_const_nhds_iff.mp hconst)

-- Boundary checks: `q = 0` gives zero advantage across distinct oracles, and `‖A.init‖ = 0`
-- gives zero success probability and zero O2H advantage.
private example :
    let A₀ : QuantumOracleAlg (Fin 2) (ZMod 2) Unit :=
      { queries := 0, init := ket ((0 : Fin 2), (0 : ZMod 2), ())
        unitary := fun _ => LinearIsometry.id }
    let A_zero : QuantumOracleAlg (Fin 2) (ZMod 2) Unit :=
      { queries := 1, init := 0, unitary := fun _ => LinearIsometry.id }
    Game.advantage (fixedOracleGame addStep A₀ (norm_ket _).le (fun _ => 0) {(0, 0, ())})
        (fixedOracleGame addStep A₀ (norm_ket _).le (fun _ => 1) {(0, 0, ())}) = 0 ∧
      Game.succProbability
        (fixedOracleGame addStep A_zero (by simp [A_zero]) (fun _ => 1) {(0, 1, ())}) = 0 := by
  intro A₀ A_zero
  refine ⟨?_, ?_⟩
  · rw [fixedOracleGame_eq_of_queries_zero addStep A₀ (norm_ket _).le rfl (fun _ => (0 : ZMod 2))
        (fun _ => (1 : ZMod 2)) {(0, 0, ())}, Game.advantage_self]
  · apply NNReal.coe_injective
    have hrun : A_zero.run addStep (fun _ => (1 : ZMod 2)) = 0 :=
      norm_eq_zero.mp ((A_zero.norm_run addStep _).trans (by simp [A_zero]))
    simp only [stateQromGame, coe_succProbability_coinGame, hrun, measureProb, WithLp.ofLp_zero,
      Pi.zero_apply, norm_zero, zero_pow two_ne_zero, sum_const_zero, NNReal.coe_zero]

-- Negative witness showing equal norms `‖ψ₁‖ = ‖ψ₂‖` cannot be dropped in
-- `advantage_stateQromGame_le_norm_sub`: `3/4 > 1/2 = ‖ψ - φ‖`.
private example :
    let ψ : EuclideanSpace ℂ Unit := ((1 / 2 : ℝ) : ℂ) • ket ()
    let φ : EuclideanSpace ℂ Unit := ket ()
    ∃ (hψ : ‖ψ‖ ≤ 1) (hφ : ‖φ‖ ≤ 1),
      ‖ψ - φ‖ < (Game.advantage (stateQromGame ψ hψ {()}) (stateQromGame φ hφ {()}) : ℝ) := by
  intro ψ φ
  have hψn : ‖ψ‖ = 1 / 2 := by
    simp only [ψ, norm_smul, norm_ket, mul_one, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hφn : ‖φ‖ = 1 := norm_ket ()
  have hdist : ‖ψ - φ‖ = 1 / 2 := by
    have hsub : ψ - φ = ((-1 / 2 : ℝ) : ℂ) • ket () := by
      dsimp only [ψ, φ]
      rw [show ((-1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) - 1 by push_cast; ring, sub_smul, one_smul]
    rw [hsub, norm_smul, norm_ket, mul_one, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  refine ⟨by linarith, hφn.le, ?_⟩
  rw [hdist, Game.coe_advantage]
  simp only [stateQromGame, coe_succProbability_coinGame, ψ, φ, measureProb_smul,
    measureProb_ket, mem_singleton, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
  norm_num

-- 4-hop `Cslib.Crypto.Game` composition (`compOracleGame` = `uniformROGame` = `randOracleGame`
-- `≈[1/4]` standard O2H `≈[1/4]` semi-classical O2H) via `Game.approxEq_of_advantage_le` and
-- `Game.advantage_le_of_approxEq`, with zero `.toGame` glue.
private example :
    let ψ₀ : ValueState (Fin 64) (ZMod 2) Unit :=
      WithLp.toLp 2 fun (_, y, _) => if y = 0 then (((1 : ℝ) / 8 : ℝ) : ℂ) else 0
    let A : QuantumOracleAlg (Fin 64) (ZMod 2) Unit :=
      { queries := 1, init := ψ₀, unitary := fun _ => LinearIsometry.id }
    let P : Fin 64 × ZMod 2 × Unit → Prop := fun (x, y, _) => x = 0 ∧ y = 1
    let μ := PMF.uniformOfFintype (Fin 64 → ZMod 2)
    let G₂ (H : Fin 64 → ZMod 2) := Function.update (Function.update H 0 0) 1 0
    ∃ (hinit : ‖A.init‖ ≤ 1),
      Game.advantage (compOracleGame A hinit 1 P)
        (randOracleGame addStep A hinit μ G₂ (univ.filter P)) ≤ (1 / 2 : ℝ≥0) := by
  intro ψ₀ A P μ G₂
  let G₁ (H : Fin 64 → ZMod 2) := Function.update H 0 0
  have hinner (i : Fin 64) : ∑ vw : ZMod 2 × Unit, ‖ψ₀.ofLp (i, vw)‖ ^ 2 = (1 : ℝ) / 64 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_unique]
    rw [Finset.sum_eq_single (0 : ZMod 2)
      (fun y _ hy => by simp only [ψ₀, hy, ↓reduceIte, norm_zero, zero_pow two_ne_zero])
      (fun h => absurd (mem_univ _) h)]
    simp only [ψ₀, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hinit : ‖A.init‖ ≤ 1 := by
    refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_)
    dsimp only [A]
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hslice (i : Fin 64) : ‖setQueryProj {i} ψ₀‖ ^ 2 = (1 : ℝ) / 64 := by
    rw [norm_sq_setQueryProj, sum_singleton, EuclideanSpace.norm_sq_eq]
    exact (sum_congr rfl fun ⟨_, _⟩ _ => by rw [querySlice_apply]).trans (hinner i)
  have hhop1 : Game.advantage (randOracleGame addStep A hinit μ id (univ.filter P))
      (randOracleGame addStep A hinit μ G₁ (univ.filter P)) ≤ (1 / 4 : ℝ≥0) := by
    have hstd := advantage_o2h_standard addStep μ id G₁ (fun _ => {0}) (fun _ => ())
      (fun _ => A) (fun _ => univ.filter P) 1 (fun _ _ => le_rfl) (fun _ _ => hinit)
      (fun H _ i hi => (Function.update_of_ne (by simpa [mem_singleton] using hi) 0 H).symm)
    refine hstd.trans (NNReal.coe_le_coe.mp ?_)
    have hex (H : Fin 64 → ZMod 2) : extractProb addStep A (G₁ H) {0} = (1 : ℝ) / 64 := by
      simp only [extractProb, A, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, inv_one, one_mul,
        range_one, sum_singleton, QuantumOracleAlg.runAt, runValue, LinearIsometry.id_apply, hslice]
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, Real.coe_sqrt,
      coe_qromJointExtractProb, hex, Cslib.Probability.PMF.sum_toReal_mul_const, NNReal.coe_div]
    rw [show (1 : ℝ) / 64 = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hhop2 : Game.advantage (randOracleGame addStep A hinit μ G₁ (univ.filter P))
      (randOracleGame addStep A hinit μ G₂ (univ.filter P)) ≤ (1 / 4 : ℝ≥0) := by
    have hsc := advantage_o2h_semiclassical_standard addStep μ G₁ G₂ (fun _ => {1}) (fun _ => ())
      (fun _ => A) (fun _ => univ.filter P) 1 (fun _ _ => le_rfl) (fun _ _ => hinit)
      (fun H _ i hi => (Function.update_of_ne (by simpa [mem_singleton] using hi) 0 (G₁ H)).symm)
    refine hsc.trans (NNReal.coe_le_coe.mp ?_)
    have hfp (H : Fin 64 → ZMod 2) : semiClassicalFindProb addStep A (G₂ H) {1} = (1 : ℝ) / 64 := by
      simp only [semiClassicalFindProb, A, range_one, sum_singleton, runPunctured,
        LinearIsometry.id_apply, hslice]
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_sqrt,
      coe_qromJointFindProb, hfp, Cslib.Probability.PMF.sum_toReal_mul_const, NNReal.coe_div,
      NNReal.coe_one, Nat.cast_one]
    rw [show (1 : ℝ) * (1 / 64) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hinit, Game.advantage_le_of_approxEq (δ := ((1 / 4 : ℝ≥0) : ℝ) + (1 / 4 : ℝ≥0)) ?_
    (by norm_num)⟩
  calc Pr[compOracleGame A hinit 1 P]
      = Pr[uniformROGameAt addStep A hinit 1 fun _ => univ.filter P] := by
        rw [uniformROGameAt_eq_compOracle]
    _ = Pr[randOracleGame addStep A hinit μ id (univ.filter P)] := by
        rw [show uniformROGameAt addStep A hinit 1 (fun _ => univ.filter P) =
          uniformROGame addStep A hinit (fun _ => univ.filter P) from rfl,
          uniformROGame_eq_randOracle]
    _ ≈[(1 / 4 : ℝ≥0)] Pr[randOracleGame addStep A hinit μ G₁ (univ.filter P)] :=
        Game.approxEq_of_advantage_le hhop1
    _ ≈[(1 / 4 : ℝ≥0)] Pr[randOracleGame addStep A hinit μ G₂ (univ.filter P)] :=
        Game.approxEq_of_advantage_le hhop2

-- Positive witness on `Unit` oracle and salt types: a `0`-query always-accepting algorithm gives
-- `saltedRORealGame = saltedROIdealGame = PMF.pure true` (advantage `0`); empty oracle or salt
-- types are now rejected by `[Nonempty α]` / `[Nonempty ι₀]` typeclass synthesis.
private example :
    let emb : Fin 1 × Unit ↪ Fin 1 × Unit := Function.Embedding.refl _
    let step : Unit → (EuclideanSpace ℂ Unit ≃ₗᵢ[ℂ] EuclideanSpace ℂ Unit) :=
      fun _ => LinearIsometryEquiv.refl ℂ _
    let A : (Fin 1 → Unit) → QuantumOracleAlg (Fin 1 × Unit) Unit Unit := fun _ =>
      { queries := 0, init := ket ((0, ()), (), ()), unitary := fun _ => LinearIsometry.id }
    let acc : (Fin 1 → Unit) → Finset ((Fin 1 × Unit) × Unit × Unit) :=
      fun _ => {((0, ()), (), ())}
    let hinit : ∀ y, ‖(A y).init‖ ≤ 1 := fun _ => (norm_ket _).le
    let gReal := saltedRORealGame emb step A acc hinit
    let gIdeal := saltedROIdealGame step A acc hinit
    gReal = PMF.pure true ∧ gIdeal = PMF.pure true ∧ Game.advantage gReal gIdeal = 0 := by
  intro emb step A acc hinit gReal gIdeal
  have hmeas (H : Fin 1 × Unit → Unit) (y : Fin 1 → Unit) :
      measureProb ((A y).run step H) (acc y) = 1 := by
    simp only [A, acc, QuantumOracleAlg.run, QuantumOracleAlg.runAt, runValue,
      LinearIsometry.id_apply, measureProb_ket, mem_singleton, ↓reduceIte]
  have hpure : (Game.succProbability (PMF.pure true) : ℝ) = 1 := by
    simp only [Game.coe_succProbability, PMF.pure_apply_self, ENNReal.toReal_one]
  have hReal : gReal = PMF.pure true := game_ext_of_coe_succProbability (by
    simp only [gReal, saltedRORealGame, coe_succProbability_coinGame, hmeas, Fintype.expect_const,
      hpure])
  have hIdeal : gIdeal = PMF.pure true := game_ext_of_coe_succProbability (by
    simp only [gIdeal, saltedROIdealGame, coe_succProbability_coinGame, hmeas, Fintype.expect_const,
      hpure])
  exact ⟨hReal, hIdeal, by rw [hReal, hIdeal, Game.advantage_self]⟩

end Witnesses

end Cslib.Crypto.QROM
