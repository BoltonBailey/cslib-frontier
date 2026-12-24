/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.Plonk

import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.ENNRealToNNReal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Concrete Completeness, Ideal-PIOP Soundness, and Known-Polynomial KZG Bounds for PLONK

This module is an original step lift of the univariate PLONK PIOP bounds
(`CslibFrontier.Crypto.Protocols.Plonk.PIOP`) and known-polynomial KZG-compiled algebraic PLONK
bounds (`CslibFrontier.Crypto.Protocols.Plonk.KZG`) into concrete
`Cslib.Crypto.Game.SuccWithin` and `Cslib.Crypto.Game.IndistinguishableWithin` statements over
arbitrary concrete resource predicates `Within`, together with asymptotic `Game.Indistinguishable`
recovery and sharpness / non-vacuity witnesses:

1. **PLONK univariate PIOP games (`PlonkPIOPStrategy`, `PlonkPIOPProver`,
   `plonkPIOPVerifyGame`, `plonkPIOPSoundnessGame`):**
   * `indistinguishableWithin_plonkPIOPVerifyGame_valid` proves completeness of the honest strategy
     `plonkPIOPHonestStrategy` against `PMF.pure true` within `(3 * n : ℝ≥0) / |F|` (bounding the
     grand-product denominator failure event without assuming nonzero denominators externally).
   * `succWithin_plonkPIOPSoundnessGame` lifts `plonkPIOP_sound_le` to `Game.SuccWithin` in the
     ideal-PIOP model with concrete soundness bound `(7 * n + 2 : ℝ≥0) / |F|` for arbitrary
     degree-bounded adaptive prover strategies.
   * `indistinguishable_plonkPIOPSoundnessGame` recovers asymptotic `Game.Indistinguishable` against
     `PMF.pure false` when `N` is polynomially bounded and `(|F m| : ℝ≥0)⁻¹` is negligible.
2. **Known-polynomial KZG-compiled PLONK games (`PlonkKZGStrategy`, `PlonkKZGProver`,
   `plonkKZGVerifyGame`, `plonkKZGCheatGame`, `plonkKZGExtractGame`, `plonkKZGBatchCollGame`,
   `plonkKZGEscapeGame`):**
   * `indistinguishableWithin_plonkKZGVerifyGame_valid` proves completeness against `PMF.pure true`
     within `(3 * n : ℝ≥0) * (∑' desc, setup m desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal`.
   * `succWithin_plonkKZGBatchCollGame` bounds adaptive batch-evaluation collisions committed
     before the batching challenge `r` (`CommitBeforeBatch`) by
     `(∑' desc, setup m desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal`.
   * `succProbability_plonkKZGCheatGame_le_escape_add_extract` and
     `succProbability_plonkKZGCheatGame_le_add_extract_batchColl` lift the known-polynomial
     trichotomy `plonkKZGVerify_piop_or_extractTrapdoor_or_batchColl` directly to `Game` success
     probabilities: `Pr[Cheat] ≤ Pr[Escape] + Pr[Extract]` and
     `Pr[Cheat] ≤ (3 * n + 4 * tSrs + 2) * E[1 / q] + Pr[Extract] + Pr[BatchColl]`.
   * `succWithin_plonkKZGEscapeGame` and `indistinguishable_plonkKZGEscapeGame` lift
     `plonkKZG_escape_prob_le` to `(3 * n + 4 * tSrs + 3) * (∑' desc, setup m desc *
     (P.G₀.order desc)⁻¹)` under `SRSDegreeBounded (tSrs m)` (`N m ≤ tSrs m`) and recover
     asymptotic `Game.Indistinguishable` for `plonkKZGEscapeGame` whenever `tSrs` is
     polynomially bounded and the expected inverse group order is negligible.
3. **Sharpness and non-vacuity witnesses (`not_succWithin_*`, `toOuterMeasure_plonkQuot_*`,
   `succProbability_plonkKZGExtractGame_ge`):** exhibits explicit strategies refuting concrete
   soundness/escape/batch-collision bounds when tag injectivity (`hinj`), wire degree (`ha`),
   quotient degree (`ht`), SRS degree bound (`SRSDegreeBounded`, via `plonkKZGSrsShortStrategy` /
   `plonkKZGSrsShortStrategy_valid`), polynomial SRS growth (`PolynomiallyBounded tSrs`, via
   `plonkKZGLargeSrsStrategy` / `not_succWithin_plonkKZGEscapeGame_of_largeSrs`), or pre-batching
   commitment (`CommitBeforeBatch`, via `plonkKZGAdaptiveStrategy` /
   `plonkKZGAdaptiveStrategy_valid`) is dropped, proves `toOuterMeasure_plonkQuot_Z_degree_sharp`
   refuting `toOuterMeasure_plonkQuot_eval_eq_le` at `D = n` when `Z.natDegree ≤ n` is dropped,
   and exhibits trapdoor extraction via `plonkKZGExtractWitnessStrategy`.

## Scope

* **Original step lift (no `register_result`):** all definitions and theorems here compose the
  standalone bounds of `Plonk.PIOP` and `Plonk.KZG`; no `CslibFrontierResults/` claim is made,
  and remaining gaps toward full computational PLONK soundness (AGM knowledge extraction, uniform
  PPT `q`-SDH reductions, Fiat-Shamir / random-oracle compilation, and zero-knowledge blinding) are
  tracked under `#4088`.
* **Ideal PIOP and known-polynomial (algebraic-prover) model boundaries:** `plonkPIOPSoundnessGame`
  is stated in the ideal-PIOP information-theoretic model where the prover outputs bounded-degree
  polynomials `(a, b, c, zStrat, tStrat)` satisfying `PlonkPIOPStrategy.WithinDegree`.
  `plonkKZGEscapeGame` and the KZG cheat decompositions operate in the known-polynomial
  algebraic-step model where `PlonkKZGStrategy` carries explicit polynomials
  `(a, b, c, zStrat, tStrat)` matching `pf.comA .. pf.comT` (`FaithfulCommitments`) and bounded
  only by the SRS degree `tSrs m` (`SRSDegreeBounded (tSrs m)`, with no sub-SRS degree check),
  leaving strict-PPT single-point KZG reductions to
  `CslibFrontier.Crypto.Protocols.KZG.Concrete` (unilateral `BonehBoyenSig.QSDHHard`) and
  `CslibFrontier.Crypto.Computational.KZG.Security` (bilateral `PairingGroupFamily.TSDH`).
* **KZG SRS & experiment conventions (`plonkKZGEventGame`):** `PlonkKZGProver` receives the full
  bilateral `KZGSRS` (including `g1Pow`, unlike unilateral `BonehBoyenSig.QSDHInput` in
  `KZG.Concrete` and `Plookup.AGM`), trapdoor `τ` is sampled from exact uniform
  `ZMod (P.G₀.order desc)` (including `0`), challenges `(ch, r)` are exact uniform,
  `plonkKZGCheatGame` / `plonkKZGEscapeGame` evaluate `PlonkSat` on `st.toPIOPStrategy.witness`
  supplied by `st.a, st.b, st.c` (tied to commitments only via `FaithfulCommitments`), and
  `plonkKZGExtractGame` tests `plonkKZGExtractOk` without checking `plonkKZGVerify`.
* **Primitive root hypothesis (`hω`):** `subgroupInterp`, `lagrangeZero`, and `permSigPoly` are
  exposed only via their `IsPrimitiveRoot ω n` evaluation interfaces in `Plonk.PIOP`, so an
  external witness directly unfolding `subgroupInterp` at a non-primitive root is outside the
  public PIOP module interface.
* **`[NeZero n]` guard:** at `n = 0`, `Fin 0` is empty so `PlonkSat C w` holds vacuously for every
  circuit and witness; `[NeZero n]` excludes that degenerate case.

## Main definitions

* `Cslib.Crypto.Protocols.Plonk.PlonkPIOPStrategy`, `Cslib.Crypto.Protocols.Plonk.PlonkPIOPProver`,
  `Cslib.Crypto.Protocols.Plonk.plonkPIOPHonestStrategy`,
  `Cslib.Crypto.Protocols.Plonk.plonkPIOPHonestProver`,
  `Cslib.Crypto.Protocols.Plonk.plonkPIOPVerifyGame`,
  `Cslib.Crypto.Protocols.Plonk.plonkPIOPSoundnessGame`: strategy interface, honest strategy and
  prover, and verification / soundness games for the PLONK PIOP.
* `Cslib.Crypto.Protocols.Plonk.PlonkKZGStrategy`, `Cslib.Crypto.Protocols.Plonk.PlonkKZGProver`,
  `Cslib.Crypto.Protocols.Plonk.PlonkPIOPStrategy.toKZGStrategy`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGHonestStrategy`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGHonestProver`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGEventGame`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGVerifyGame`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGCheatGame`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGExtractOk`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGExtractGame`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGBatchCollGame`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGEscapeGame`: KZG prover strategy interface, honest-opening
  PIOP-to-KZG strategy compiler, honest KZG strategy/prover, extraction predicate, and compiled
  verification, cheating, trapdoor-extraction, batch-collision, and escape `Game`s.
* `Cslib.Crypto.Protocols.Plonk.plonkPermQuot`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGSrsShortStrategy`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGLargeSrsStrategy`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGAdaptiveStrategy`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGExtractWitnessStrategy`: explicit quadratic permutation
  quotient polynomial and cheating / trapdoor-extraction witness strategies.

## Main results

* `Cslib.Crypto.Protocols.Plonk.indistinguishableWithin_plonkPIOPVerifyGame_valid`,
  `Cslib.Crypto.Protocols.Plonk.succWithin_plonkPIOPSoundnessGame`,
  `Cslib.Crypto.Protocols.Plonk.indistinguishable_plonkPIOPSoundnessGame`: concrete completeness,
  concrete `(7 * n + 2) / |F|` ideal-PIOP soundness, and asymptotic soundness recovery.
* `Cslib.Crypto.Protocols.Plonk.indistinguishableWithin_plonkKZGVerifyGame_valid`,
  `Cslib.Crypto.Protocols.Plonk.succWithin_plonkKZGBatchCollGame`,
  `Cslib.Crypto.Protocols.Plonk.succProbability_plonkKZGCheatGame_le_add_extract_batchColl`,
  `Cslib.Crypto.Protocols.Plonk.succWithin_plonkKZGEscapeGame`,
  `Cslib.Crypto.Protocols.Plonk.succProbability_plonkKZGCheatGame_le_escape_add_extract`,
  `Cslib.Crypto.Protocols.Plonk.indistinguishable_plonkKZGEscapeGame`: concrete completeness,
  batch-collision bound, probability-level known-polynomial decompositions,
  `(3 * n + 4 * tSrs + 3) * E[1 / q]` escape bound, and asymptotic escape-game indistinguishability.
* `Cslib.Crypto.Protocols.Plonk.not_succWithin_plonkPIOPSoundnessGame_of_not_injective`,
  `Cslib.Crypto.Protocols.Plonk.not_succWithin_plonkPIOPSoundnessGame_of_degreeExceeded`,
  `Cslib.Crypto.Protocols.Plonk.not_succWithin_plonkPIOPSoundnessGame_of_quotDegreeExceeded`,
  `Cslib.Crypto.Protocols.Plonk.toOuterMeasure_plonkQuot_Z_degree_sharp`,
  `Cslib.Crypto.Protocols.Plonk.not_succWithin_plonkKZGEscapeGame_of_srsShort`,
  `Cslib.Crypto.Protocols.Plonk.not_succWithin_plonkKZGEscapeGame_of_largeSrs`,
  `Cslib.Crypto.Protocols.Plonk.not_succWithin_plonkKZGBatchCollGame_of_adaptive`,
  `Cslib.Crypto.Protocols.Plonk.not_succWithin_plonkKZGEscapeGame_of_adaptive`,
  `Cslib.Crypto.Protocols.Plonk.succProbability_plonkKZGExtractGame_ge`: sharpness and non-vacuity
  witnesses.
-/

public section

namespace Cslib.Crypto.Protocols.Plonk

open Polynomial Finset Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.KZG Cslib.Crypto.Protocols.PolynomialIOP
open scoped BigOperators ENNReal NNReal

section PIOPConcrete

private theorem decide_eq_true_classical (p : Prop) :
    @decide p (Classical.propDecidable p) = true ↔ p :=
  @decide_eq_true_iff p (Classical.propDecidable p)

private theorem denBad_prob_le {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (k : Fin 3 → F) (ω : F) (σ : Equiv.Perm (Fin 3 × Fin n)) (w : PlonkWitness F n) :
    (PMF.uniformOfFintype (GrandProdChallenges F)).toOuterMeasure
        {ch : GrandProdChallenges F |
          ¬ ∀ p : Fin 3 × Fin n, wireVal w p + ch.β * tag k ω (σ p) + ch.γ ≠ 0} ≤
      ((3 * n : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  let φ : (F × F × F) × (Fin 3 × Fin n) → GrandProdChallenges F :=
    fun ⟨(β, α, ζ), p⟩ => ⟨β, -(wireVal w p + β * tag k ω (σ p)), α, ζ⟩
  have hsub : (Finset.univ.filter fun ch : GrandProdChallenges F =>
      ¬ ∀ p : Fin 3 × Fin n, wireVal w p + ch.β * tag k ω (σ p) + ch.γ ≠ 0) ⊆
      Finset.univ.image φ := by
    intro ch hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hmem
    rcases hmem with ⟨p, hp⟩
    refine Finset.mem_image.mpr ⟨((ch.β, ch.α, ch.ζ), p), Finset.mem_univ _, ?_⟩
    cases ch
    simp only [φ, GrandProdChallenges.mk.injEq, true_and, and_true]
    linear_combination -hp
  have hcard : (Finset.univ.filter fun ch : GrandProdChallenges F =>
      ¬ ∀ p : Fin 3 × Fin n, wireVal w p + ch.β * tag k ω (σ p) + ch.γ ≠ 0).card ≤
      Fintype.card F ^ 3 * (3 * n) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    simp [Fintype.card_prod, Fintype.card_fin, pow_three, mul_assoc]
  have htot : Fintype.card (GrandProdChallenges F) = Fintype.card F ^ 3 * Fintype.card F := by
    rw [Fintype.card_congr (GrandProdChallenges.equivProd F)]
    simp [Fintype.card_prod]
    ring
  refine PMF.toOuterMeasure_uniformOfFintype_le_div Fintype.card_pos ?_
  rw [htot]
  calc Fintype.card F *
        (Finset.univ.filter fun ch : GrandProdChallenges F =>
          ch ∈ {ch : GrandProdChallenges F |
            ¬ ∀ p : Fin 3 × Fin n, wireVal w p + ch.β * tag k ω (σ p) + ch.γ ≠ 0}).card
      ≤ Fintype.card F * (Fintype.card F ^ 3 * (3 * n)) :=
        Nat.mul_le_mul_left _ (by simpa [Set.mem_ofPred_eq] using hcard)
    _ = 3 * n * (Fintype.card F ^ 3 * Fintype.card F) := by ring

/-- Ideal-PIOP PLONK prover strategy consisting of wire polynomials `(a, b, c)`, an adaptive
grand-product polynomial `zStrat β γ`, and an adaptive quotient polynomial `tStrat β γ α`. -/
structure PlonkPIOPStrategy (F : Type*) [Semiring F] (n : ℕ) where
  /-- Left-wire polynomial `a(X)`. -/
  a : F[X]
  /-- Right-wire polynomial `b(X)`. -/
  b : F[X]
  /-- Output-wire polynomial `c(X)`. -/
  c : F[X]
  /-- Adaptive grand-product polynomial strategy after `(β, γ)` are sampled. -/
  zStrat : F → F → F[X]
  /-- Adaptive quotient polynomial strategy after `(β, γ, α)` are sampled. -/
  tStrat : F → F → F → F[X]

/-- Witness extracted from `st : PlonkPIOPStrategy F n` by evaluating `(a, b, c)` over
`subgroupNodes n ω`. -/
@[expose] def PlonkPIOPStrategy.witness {F : Type*} [CommRing F] {n : ℕ}
    (ω : F) (st : PlonkPIOPStrategy F n) : PlonkWitness F n where
  a i := st.a.eval (subgroupNodes n ω i)
  b i := st.b.eval (subgroupNodes n ω i)
  c i := st.c.eval (subgroupNodes n ω i)

/-- Standard PLONK PIOP degree bounds on `PlonkPIOPStrategy`: wire and grand-product polynomials
have degree at most `n - 1` and the quotient polynomial has degree at most `3 * n`. -/
@[expose] def PlonkPIOPStrategy.WithinDegree {F : Type*} [Semiring F] {n : ℕ}
    (st : PlonkPIOPStrategy F n) : Prop :=
  st.a.natDegree ≤ n - 1 ∧ st.b.natDegree ≤ n - 1 ∧ st.c.natDegree ≤ n - 1 ∧
    (∀ β γ, (st.zStrat β γ).natDegree ≤ n - 1) ∧
    (∀ β γ α, (st.tStrat β γ α).natDegree ≤ 3 * n)

/-- Randomized PLONK PIOP prover outputting distributions over `PlonkPIOPStrategy`. -/
structure PlonkPIOPProver (F : ℕ → Type) [∀ m, Semiring (F m)] (N : ℕ → ℕ) where
  /-- Distribution over ideal-PIOP strategies at parameter `m`. -/
  prove : ∀ m, PMF (PlonkPIOPStrategy (F m) (N m))

/-- Honest ideal-PIOP strategy built from witness `w` via `subgroupInterp`, `plonkGrandProd`, and
`plonkQuotPoly`. -/
@[expose] noncomputable def plonkPIOPHonestStrategy {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (C : PlonkCircuit F n) (k : Fin 3 → F) (ω : F) (w : PlonkWitness F n) :
    PlonkPIOPStrategy F n where
  a := subgroupInterp n ω w.a
  b := subgroupInterp n ω w.b
  c := subgroupInterp n ω w.c
  zStrat := plonkGrandProd k ω C.σ w
  tStrat β γ α := plonkQuotPoly C k ω (subgroupInterp n ω w.a) (subgroupInterp n ω w.b)
    (subgroupInterp n ω w.c) (plonkGrandProd k ω C.σ w β γ) β γ α

/-- Deterministic honest `PlonkPIOPProver` for witness family `w`. -/
@[expose] noncomputable def plonkPIOPHonestProver {F : ℕ → Type} [∀ m, Field (F m)]
    {N : ℕ → ℕ} [∀ m, NeZero (N m)] (C : ∀ m, PlonkCircuit (F m) (N m))
    (k : ∀ m, Fin 3 → F m) (ω : ∀ m, F m) (w : ∀ m, PlonkWitness (F m) (N m)) :
    PlonkPIOPProver F N where
  prove m := PMF.pure (plonkPIOPHonestStrategy (C m) (k m) (ω m) (w m))

@[simp]
theorem plonkPIOPHonestStrategy_witness {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (C : PlonkCircuit F n) (k : Fin 3 → F) {ω : F} (hω : IsPrimitiveRoot ω n)
    (w : PlonkWitness F n) :
    (plonkPIOPHonestStrategy C k ω w).witness ω = w := by
  cases w
  simp [plonkPIOPHonestStrategy, PlonkPIOPStrategy.witness, eval_subgroupInterp hω]

/-- Verification `Game` for the PLONK univariate PIOP against fixed circuit `(C, k, ω)`. -/
@[expose] noncomputable def plonkPIOPVerifyGame {F : ℕ → Type} [∀ m, Field (F m)]
    [∀ m, DecidableEq (F m)] [∀ m, Fintype (F m)] {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (C : ∀ m, PlonkCircuit (F m) (N m)) (k : ∀ m, Fin 3 → F m) (ω : ∀ m, F m)
    (prover : PlonkPIOPProver F N) (m : ℕ) : Game :=
  (prover.prove m).bind fun st =>
    (PMF.uniformOfFintype (GrandProdChallenges (F m))).map fun ch =>
      plonkPIOPVerify (C m) (k m) (ω m) st.a st.b st.c (st.zStrat ch.β ch.γ)
        (st.tStrat ch.β ch.γ ch.α) ch

/-- Soundness `Game` for the PLONK univariate PIOP: the prover wins if `plonkPIOPVerify`
accepts on an extracted witness `st.witness (ω m)` that fails `PlonkSat (C m)`. -/
@[expose] noncomputable def plonkPIOPSoundnessGame {F : ℕ → Type} [∀ m, Field (F m)]
    [∀ m, DecidableEq (F m)] [∀ m, Fintype (F m)] {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (C : ∀ m, PlonkCircuit (F m) (N m)) (k : ∀ m, Fin 3 → F m) (ω : ∀ m, F m)
    (prover : PlonkPIOPProver F N) (m : ℕ) : Game :=
  (prover.prove m).bind fun st =>
    (PMF.uniformOfFintype (GrandProdChallenges (F m))).map fun ch =>
      decide (plonkPIOPVerify (C m) (k m) (ω m) st.a st.b st.c (st.zStrat ch.β ch.γ)
        (st.tStrat ch.β ch.γ ch.α) ch = true ∧ ¬ PlonkSat (C m) (st.witness (ω m)))

/-- **PLONK PIOP concrete completeness:** whenever `Within m r P` guarantees `IsPrimitiveRoot`
and that every strategy in `(P.prove m).support` equals `plonkPIOPHonestStrategy` on a satisfied
witness `w`, `plonkPIOPVerifyGame` differs from `PMF.pure true` by at most `(3 * N m) / |F m|`
(from the probability of hitting a zero grand-product denominator). -/
theorem indistinguishableWithin_plonkPIOPVerifyGame_valid {F : ℕ → Type} {Resource : Type*}
    [∀ m, Field (F m)] [∀ m, DecidableEq (F m)] [∀ m, Fintype (F m)]
    {N : ℕ → ℕ} [∀ m, NeZero (N m)] (C : ∀ m, PlonkCircuit (F m) (N m))
    (k : ∀ m, Fin 3 → F m) (ω : ∀ m, F m) {Within : ℕ → Resource → PlonkPIOPProver F N → Prop}
    (hsat : ∀ m r P, Within m r P → IsPrimitiveRoot (ω m) (N m) ∧
      ∀ st ∈ (P.prove m).support,
        ∃ w, PlonkSat (C m) w ∧ st = plonkPIOPHonestStrategy (C m) (k m) (ω m) w) :
    Game.IndistinguishableWithin (plonkPIOPVerifyGame C k ω) (fun _ _ => PMF.pure true) Within
      (fun m _ => ((3 * N m : ℕ) : ℝ≥0) / (Fintype.card (F m) : ℝ≥0)) := by
  intro m r P hw
  obtain ⟨hω, hsupp⟩ := hsat m r P hw
  have hne : (Fintype.card (F m) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Game.advantage_pure_true, Game.failProbability_le_iff_apply_false_le,
    ENNReal.coe_div hne, ENNReal.coe_natCast, ENNReal.coe_natCast]
  refine PMF.bind_apply_le_on_support (P.prove m) fun st hst => ?_
  obtain ⟨w, ⟨hgate, hcopy⟩, rfl⟩ := hsupp st hst
  rw [show (PMF.map _ _ false) =
      (PMF.uniformOfFintype (GrandProdChallenges (F m))).toOuterMeasure
        {ch | plonkPIOPVerify (C m) (k m) (ω m) (plonkPIOPHonestStrategy (C m) (k m) (ω m) w).a
          (plonkPIOPHonestStrategy (C m) (k m) (ω m) w).b
          (plonkPIOPHonestStrategy (C m) (k m) (ω m) w).c
          ((plonkPIOPHonestStrategy (C m) (k m) (ω m) w).zStrat ch.β ch.γ)
          ((plonkPIOPHonestStrategy (C m) (k m) (ω m) w).tStrat ch.β ch.γ ch.α) ch ≠ true} by
      rw [Cslib.Probability.PMF.map_apply_eq_toOuterMeasure]
      congr 1; ext ch; simp]
  refine (MeasureTheory.measure_mono (t := {ch : GrandProdChallenges (F m) |
      ¬ ∀ p : Fin 3 × Fin (N m), wireVal w p + ch.β * tag (k m) (ω m) (C m |>.σ p) + ch.γ ≠ 0})
    fun ch hbad hden => ?_).trans (denBad_prob_le (k m) (ω m) (C m).σ w)
  obtain ⟨_, hqm, _⟩ := plonkPIOP_complete (C m) (k m) hω w hgate hcopy ch.β ch.γ ch.α hden
  refine hbad ?_
  rw [plonkPIOPVerify_eq_true_iff]
  simpa [plonkPIOPHonestStrategy, eval_mul, eval_sub, eval_pow, eval_X, eval_one] using
    congrArg (eval ch.ζ) hqm.symm

private theorem plonkPIOPVerify_measure_le {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {n D : ℕ} [NeZero n] (hD : n ≤ D) (C : PlonkCircuit F n) (k : Fin 3 → F) {ω : F}
    (hω : IsPrimitiveRoot ω n) (hinj : Function.Injective (tag (n := n) k ω))
    (st : PlonkPIOPStrategy F n) (ha : st.a.natDegree ≤ D) (hb : st.b.natDegree ≤ D)
    (hc : st.c.natDegree ≤ D) (hZ : ∀ β γ, (st.zStrat β γ).natDegree ≤ D)
    (ht : ∀ β γ α, (st.tStrat β γ α).natDegree + n ≤ 4 * D) :
    (PMF.uniformOfFintype (GrandProdChallenges F)).toOuterMeasure
        {ch | plonkPIOPVerify C k ω st.a st.b st.c (st.zStrat ch.β ch.γ)
            (st.tStrat ch.β ch.γ ch.α) ch = true ∧ ¬ PlonkSat C (st.witness ω)} ≤
      ((3 * n + 4 * D + 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  by_cases hsat : PlonkSat C (st.witness ω)
  · have hemp : {ch : GrandProdChallenges F |
        plonkPIOPVerify C k ω st.a st.b st.c (st.zStrat ch.β ch.γ)
          (st.tStrat ch.β ch.γ ch.α) ch = true ∧ ¬ PlonkSat C (st.witness ω)} = ∅ := by
      ext ch; simp [hsat]
    simp [hemp]
  · refine (MeasureTheory.measure_mono (t := {ch : GrandProdChallenges F |
        plonkPIOPVerify C k ω st.a st.b st.c (st.zStrat ch.β ch.γ)
          (st.tStrat ch.β ch.γ ch.α) ch = true}) fun _ h => by
        simp only [Set.mem_ofPred_eq] at h ⊢; exact h.1).trans ?_
    exact plonkPIOP_sound_le hD C k hω hinj st.a st.b st.c ha hb hc st.zStrat hZ st.tStrat ht hsat

/-- **PLONK ideal-PIOP concrete soundness:** in the information-theoretic ideal-PIOP model, for
any primitive root `ω m`, injective coset tags `tag (k m) (ω m)`, and degree-bounded prover
strategy support (`WithinDegree`), cheating in `plonkPIOPSoundnessGame` succeeds with probability
at most `(7 * N m + 2) / |F m|`. -/
theorem succWithin_plonkPIOPSoundnessGame {F : ℕ → Type} {Resource : Type*}
    [∀ m, Field (F m)] [∀ m, DecidableEq (F m)] [∀ m, Fintype (F m)]
    {N : ℕ → ℕ} [∀ m, NeZero (N m)] (C : ∀ m, PlonkCircuit (F m) (N m))
    (k : ∀ m, Fin 3 → F m) (ω : ∀ m, F m) {Within : ℕ → Resource → PlonkPIOPProver F N → Prop}
    (hvalid : ∀ m r P, Within m r P →
      IsPrimitiveRoot (ω m) (N m) ∧ Function.Injective (tag (n := N m) (k m) (ω m)) ∧
        ∀ st ∈ (P.prove m).support, st.WithinDegree) :
    Game.SuccWithin (plonkPIOPSoundnessGame C k ω) Within
      (fun m _ => ((7 * N m + 2 : ℕ) : ℝ≥0) / (Fintype.card (F m) : ℝ≥0)) := by
  intro m r P hw
  obtain ⟨hω, hinj, hdeg⟩ := hvalid m r P hw
  rw [Game.succProbability, plonkPIOPSoundnessGame]
  have hle : ((P.prove m).bind fun st =>
      (PMF.uniformOfFintype (GrandProdChallenges (F m))).map fun ch =>
        decide (plonkPIOPVerify (C m) (k m) (ω m) st.a st.b st.c (st.zStrat ch.β ch.γ)
          (st.tStrat ch.β ch.γ ch.α) ch = true ∧ ¬ PlonkSat (C m) (st.witness (ω m)))) true ≤
      ((7 * N m + 2 : ℕ) : ℝ≥0∞) / Fintype.card (F m) := by
    refine PMF.bind_apply_le_on_support (P.prove m) fun st hst => ?_
    obtain ⟨ha, hb, hc, hZ, ht⟩ := hdeg st hst
    rw [PMF.map_decide_apply_true]
    simpa only [show 3 * N m + 4 * N m + 2 = 7 * N m + 2 by omega] using
      plonkPIOPVerify_measure_le le_rfl (C m) (k m) hω hinj st (ha.trans (Nat.sub_le _ _))
        (hb.trans (Nat.sub_le _ _)) (hc.trans (Nat.sub_le _ _))
        (fun β γ => (hZ β γ).trans (Nat.sub_le _ _))
        (fun β γ α => (Nat.add_le_add_right (ht β γ α) _).trans (by omega))
  ennreal_to_nnreal using hle

/-- **Asymptotic recovery for ideal-PIOP PLONK soundness:** in the information-theoretic ideal-PIOP
model, when every `Admissible` prover eventually produces bounded-degree strategies over a
primitive root and injective coset tags, `N` is polynomially bounded, and `(|F m| : ℝ≥0)⁻¹` is
negligible, `plonkPIOPSoundnessGame` is `Game.Indistinguishable` from `PMF.pure false`. -/
theorem indistinguishable_plonkPIOPSoundnessGame {F : ℕ → Type}
    [∀ m, Field (F m)] [∀ m, DecidableEq (F m)] [∀ m, Fintype (F m)]
    {N : ℕ → ℕ} [∀ m, NeZero (N m)] (C : ∀ m, PlonkCircuit (F m) (N m))
    (k : ∀ m, Fin 3 → F m) (ω : ∀ m, F m)
    {Admissible : PlonkPIOPProver F N → Prop}
    (hvalid : ∀ P, Admissible P → ∀ᶠ m in Filter.atTop,
      IsPrimitiveRoot (ω m) (N m) ∧ Function.Injective (tag (n := N m) (k m) (ω m)) ∧
        ∀ st ∈ (P.prove m).support, st.WithinDegree)
    (hN : PolynomiallyBounded N)
    (hF : Negligible (fun m => (Fintype.card (F m) : ℝ≥0)⁻¹)) :
    Game.Indistinguishable (plonkPIOPSoundnessGame C k ω) (fun _ _ => PMF.pure false)
      Admissible := by
  refine ((Game.indistinguishableWithin_pure_false_iff _ _ _).mpr
    (succWithin_plonkPIOPSoundnessGame C k ω (Within := fun m (_ : Unit) P =>
      IsPrimitiveRoot (ω m) (N m) ∧ Function.Injective (tag (n := N m) (k m) (ω m)) ∧
        ∀ st ∈ (P.prove m).support, st.WithinDegree)
      fun _ _ _ h => h)).indistinguishable (fun _ => True)
    (fun P hP => ⟨fun _ => (), trivial, hvalid P hP⟩) fun _ _ => ?_
  have hpoly : PolynomiallyBounded (fun m => 7 * N m + 2) :=
    ((PolynomiallyBounded.const 7).mul hN).add (.const 2)
  simpa only [div_eq_mul_inv] using hF.polynomiallyBounded_mul hpoly

end PIOPConcrete

section KZGConcrete

/-- Algebraic known-polynomial strategy for KZG-compiled PLONK: specifies explicit polynomials
`(a, b, c, zStrat, tStrat)` together with an adaptive proof selector `pf ch r`. -/
structure PlonkKZGStrategy (P : PairingGroupFamily) (desc : P.G₀.Desc) (n : ℕ) where
  /-- Left-wire polynomial `a(X)`. -/
  a : Polynomial (ZMod (P.G₀.order desc))
  /-- Right-wire polynomial `b(X)`. -/
  b : Polynomial (ZMod (P.G₀.order desc))
  /-- Output-wire polynomial `c(X)`. -/
  c : Polynomial (ZMod (P.G₀.order desc))
  /-- Adaptive grand-product polynomial strategy after `(β, γ)` are sampled. -/
  zStrat : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) → Polynomial (ZMod (P.G₀.order desc))
  /-- Adaptive quotient polynomial strategy after `(β, γ, α)` are sampled. -/
  tStrat : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) →
    Polynomial (ZMod (P.G₀.order desc))
  /-- Proof emitted given challenges `ch` and batching weights `r`. -/
  pf : GrandProdChallenges (ZMod (P.G₀.order desc)) → (Fin 13 → ZMod (P.G₀.order desc)) →
    PlonkKZGProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)

/-- Underlying ideal-PIOP strategy projected from `st : PlonkKZGStrategy P desc n`. -/
@[expose] noncomputable def PlonkKZGStrategy.toPIOPStrategy {P : PairingGroupFamily}
    {desc : P.G₀.Desc} {n : ℕ} (st : PlonkKZGStrategy P desc n) :
    PlonkPIOPStrategy (ZMod (P.G₀.order desc)) n where
  a := st.a
  b := st.b
  c := st.c
  zStrat := st.zStrat
  tStrat := st.tStrat

/-- Honest-commitment, honest-opening KZG compilation of an ideal-PIOP strategy `st` via
`plonkKZGProofOfPolys` (requiring no trapdoor `τ`). -/
@[expose] noncomputable def PlonkPIOPStrategy.toKZGStrategy {P : PairingGroupFamily}
    {desc : P.G₀.Desc} {n tSrs : ℕ} (srs : KZGSRS P desc tSrs)
    (C : PlonkCircuit (ZMod (P.G₀.order desc)) n) (k : Fin 3 → ZMod (P.G₀.order desc))
    (ω : ZMod (P.G₀.order desc))
    (st : PlonkPIOPStrategy (ZMod (P.G₀.order desc)) n) :
    PlonkKZGStrategy P desc n where
  a := st.a
  b := st.b
  c := st.c
  zStrat := st.zStrat
  tStrat := st.tStrat
  pf ch r := plonkKZGProofOfPolys srs C k ω st.a st.b st.c (st.zStrat ch.β ch.γ)
    (st.tStrat ch.β ch.γ ch.α) ch r

/-- SRS degree-bound predicate: all polynomials carried by `st` have degree at most `tSrs`. -/
@[expose] def PlonkKZGStrategy.SRSDegreeBounded {P : PairingGroupFamily} {desc : P.G₀.Desc} {n : ℕ}
    (tSrs : ℕ) (st : PlonkKZGStrategy P desc n) : Prop :=
  st.a.natDegree ≤ tSrs ∧ st.b.natDegree ≤ tSrs ∧ st.c.natDegree ≤ tSrs ∧
    (∀ β γ, (st.zStrat β γ).natDegree ≤ tSrs) ∧
    (∀ β γ α, (st.tStrat β γ α).natDegree ≤ tSrs)

/-- Known-polynomial commitment faithfulness: `pf.comA .. pf.comT` match `kzgCommit srs` of
`(a, b, c, zStrat ch.β ch.γ, tStrat ch.β ch.γ ch.α)` for every `(ch, r)`. -/
@[expose] def PlonkKZGStrategy.FaithfulCommitments {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {n tSrs : ℕ} (srs : KZGSRS P desc tSrs) (st : PlonkKZGStrategy P desc n) : Prop :=
  ∀ ch r, (st.pf ch r).comA = kzgCommit srs st.a ∧ (st.pf ch r).comB = kzgCommit srs st.b ∧
    (st.pf ch r).comC = kzgCommit srs st.c ∧
    (st.pf ch r).comZ = kzgCommit srs (st.zStrat ch.β ch.γ) ∧
    (st.pf ch r).comT = kzgCommit srs (st.tStrat ch.β ch.γ ch.α)

/-- Pre-batching commitment discipline: every field of `st.pf ch r` except the batched opening
proof `πζ` is fixed independently of the batching vector `r`. -/
@[expose] def PlonkKZGStrategy.CommitBeforeBatch {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {n : ℕ} (st : PlonkKZGStrategy P desc n) : Prop :=
  ∀ ch r, { st.pf ch r with πζ := 0 } = { st.pf ch 0 with πζ := 0 }

private theorem commitBeforeBatch_eq {P : PairingGroupFamily} {desc : P.G₀.Desc} {n : ℕ}
    {st : PlonkKZGStrategy P desc n} (hcb : st.CommitBeforeBatch)
    (ch : GrandProdChallenges (ZMod (P.G₀.order desc))) (r : Fin 13 → ZMod (P.G₀.order desc)) :
    { st.pf ch 0 with πζ := (st.pf ch r).πζ } = st.pf ch r := by
  have h := hcb ch r
  have h1 : { st.pf ch 0 with πζ := (st.pf ch r).πζ } =
      { { st.pf ch 0 with πζ := 0 } with πζ := (st.pf ch r).πζ } := by cases st.pf ch 0; rfl
  rw [h1, ← h]

/-- Randomized KZG-compiled PLONK prover taking `(m, desc, srs)`. -/
structure PlonkKZGProver (P : PairingGroupFamily) (tSrs N : ℕ → ℕ) where
  /-- Distribution over KZG-compiled PLONK prover strategies at `(m, desc, srs)`. -/
  prove : ∀ (m : ℕ) (desc : P.G₀.Desc), KZGSRS P desc (tSrs m) → PMF (PlonkKZGStrategy P desc (N m))

/-- Honest KZG-compiled PLONK strategy compiling `plonkPIOPHonestStrategy` via
`PlonkPIOPStrategy.toKZGStrategy`. -/
@[expose] noncomputable def plonkKZGHonestStrategy {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {n tSrs : ℕ} [NeZero n] (srs : KZGSRS P desc tSrs)
    (C : PlonkCircuit (ZMod (P.G₀.order desc)) n) (k : Fin 3 → ZMod (P.G₀.order desc))
    (ω : ZMod (P.G₀.order desc)) (w : PlonkWitness (ZMod (P.G₀.order desc)) n) :
    PlonkKZGStrategy P desc n :=
  (plonkPIOPHonestStrategy C k ω w).toKZGStrategy srs C k ω

/-- Deterministic honest KZG-compiled PLONK prover for `(C, k, ω, w)`. -/
@[expose] noncomputable def plonkKZGHonestProver (P : PairingGroupFamily) (tSrs N : ℕ → ℕ)
    [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    (w : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkWitness (ZMod (P.G₀.order desc)) (N m)) :
    PlonkKZGProver P tSrs N where
  prove m desc srs :=
    PMF.pure (plonkKZGHonestStrategy srs (C m desc) (k m desc) (ω m desc) (w m desc))

/-- Parameterized experiment template for KZG-compiled PLONK security games: samples `desc ← setup`,
samples ideal trapdoor `τ`, sets up `srs := KZGSRS.setup P desc (tSrs m) τ`, runs `prover.prove`,
and samples uniform challenges `(ch, r)` before evaluating `pred`. -/
@[expose] noncomputable def plonkKZGEventGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (pred : ∀ (m : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc) → KZGSRS P desc (tSrs m) →
      PlonkKZGStrategy P desc (N m) → GrandProdChallenges (ZMod (P.G₀.order desc)) →
      (Fin 13 → ZMod (P.G₀.order desc)) → Bool)
    (prover : PlonkKZGProver P tSrs N) (m : ℕ) : Game :=
  (setup m).bind fun desc =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun τ =>
      let srs := KZGSRS.setup P desc (tSrs m) τ
      (prover.prove m desc srs).bind fun st =>
        (PMF.uniformOfFintype (GrandProdChallenges (ZMod (P.G₀.order desc)))).bind fun ch =>
          (PMF.uniformOfFintype (Fin 13 → ZMod (P.G₀.order desc))).map fun r =>
            pred m desc τ srs st ch r

/-- KZG-compiled PLONK verification `Game`. -/
@[expose] noncomputable def plonkKZGVerifyGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc)) :
    PlonkKZGProver P tSrs N → ℕ → Game :=
  plonkKZGEventGame P setup tSrs N fun m desc _ srs st ch r =>
    plonkKZGVerify (N m) srs (k m desc) (ω m desc)
      (plonkKZGPreprocess srs (C m desc) (k m desc) (ω m desc)) (st.pf ch r) ch r

/-- KZG-compiled PLONK cheating `Game`: `plonkKZGVerify` accepts on an extracted witness that
fails `PlonkSat`. -/
@[expose] noncomputable def plonkKZGCheatGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc)) :
    PlonkKZGProver P tSrs N → ℕ → Game :=
  plonkKZGEventGame P setup tSrs N fun m desc _ srs st ch r =>
    plonkKZGVerify (N m) srs (k m desc) (ω m desc)
      (plonkKZGPreprocess srs (C m desc) (k m desc) (ω m desc)) (st.pf ch r) ch r &&
      decide (¬ PlonkSat (C m desc) (st.toPIOPStrategy.witness (ω m desc)))

/-- Trapdoor-extraction predicate on `st` at `(τ, srs, ch, r)`. -/
@[expose] def plonkKZGExtractOk {P : PairingGroupFamily} {desc : P.G₀.Desc} {n tSrs : ℕ}
    (τ : ZMod (P.G₀.order desc)) (srs : KZGSRS P desc tSrs)
    (C : PlonkCircuit (ZMod (P.G₀.order desc)) n) (k : Fin 3 → ZMod (P.G₀.order desc))
    (ω : ZMod (P.G₀.order desc)) (st : PlonkKZGStrategy P desc n)
    (ch : GrandProdChallenges (ZMod (P.G₀.order desc)))
    (r : Fin 13 → ZMod (P.G₀.order desc)) : Prop :=
  ∃ z w, plonkKZGExtract srs C k ω st.a st.b st.c (st.zStrat ch.β ch.γ)
      (st.tStrat ch.β ch.γ ch.α) (st.pf ch r) ch.ζ r = some (z, w) ∧
    τ ≠ z ∧ w = (τ - z)⁻¹ • P.G₀.generator desc ∧
    P.pair desc w (srs.g1Tau - z • P.G₁.generator desc) = P.GT.generator desc

/-- Shifted-trapdoor extraction `Game` via `plonkKZGExtract`. -/
@[expose] noncomputable def plonkKZGExtractGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc)) :
    PlonkKZGProver P tSrs N → ℕ → Game :=
  plonkKZGEventGame P setup tSrs N fun m desc τ srs st ch r =>
    let := Classical.propDecidable
    decide (plonkKZGExtractOk τ srs (C m desc) (k m desc) (ω m desc) st ch r)

/-- Linear-combination batch-evaluation collision `Game` at `ch.ζ`. -/
@[expose] noncomputable def plonkKZGBatchCollGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc)) :
    PlonkKZGProver P tSrs N → ℕ → Game :=
  plonkKZGEventGame P setup tSrs N fun m desc _ _ st ch r =>
    let := Classical.propDecidable
    let polys := plonkKZGPolys (C m desc) (k m desc) (ω m desc) st.a st.b st.c
      (st.zStrat ch.β ch.γ) (st.tStrat ch.β ch.γ ch.α)
    decide ((∃ i : Fin 13, (polys i).eval ch.ζ ≠ plonkKZGEvals (st.pf ch r) i) ∧
      (∑ i : Fin 13, r i * (polys i).eval ch.ζ =
        ∑ i : Fin 13, r i * plonkKZGEvals (st.pf ch r) i))

/-- Escape `Game` for KZG-compiled PLONK: `plonkKZGVerify` accepts an unsatisfied witness without
`plonkKZGExtract` returning a valid shifted-trapdoor witness. -/
@[expose] noncomputable def plonkKZGEscapeGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc)) :
    PlonkKZGProver P tSrs N → ℕ → Game :=
  plonkKZGEventGame P setup tSrs N fun m desc τ srs st ch r =>
    let := Classical.propDecidable
    decide (plonkKZGVerify (N m) srs (k m desc) (ω m desc)
        (plonkKZGPreprocess srs (C m desc) (k m desc) (ω m desc)) (st.pf ch r) ch r = true ∧
      ¬ PlonkSat (C m desc) (st.toPIOPStrategy.witness (ω m desc)) ∧
      ¬ plonkKZGExtractOk τ srs (C m desc) (k m desc) (ω m desc) st ch r)

private theorem plonkKZGEventGame_inner_apply_le (P : PairingGroupFamily)
    (tSrs N : ℕ → ℕ)
    (pred : ∀ (m : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc) → KZGSRS P desc (tSrs m) →
      PlonkKZGStrategy P desc (N m) → GrandProdChallenges (ZMod (P.G₀.order desc)) →
      (Fin 13 → ZMod (P.G₀.order desc)) → Bool)
    (prover : PlonkKZGProver P tSrs N) (m c : ℕ) (desc : P.G₀.Desc) (b : Bool)
    (hpt : ∀ τ : ZMod (P.G₀.order desc),
      let srs := KZGSRS.setup P desc (tSrs m) τ
      ∀ st ∈ (prover.prove m desc srs).support,
        (PMF.uniformOfFintype (GrandProdChallenges (ZMod (P.G₀.order desc)) ×
            (Fin 13 → ZMod (P.G₀.order desc)))).toOuterMeasure
          {x | pred m desc τ srs st x.1 x.2 = b} ≤
          (c : ℝ≥0∞) / P.G₀.order desc) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun τ =>
      let srs := KZGSRS.setup P desc (tSrs m) τ
      (prover.prove m desc srs).bind fun st =>
        (PMF.uniformOfFintype (GrandProdChallenges (ZMod (P.G₀.order desc)))).bind fun ch =>
          (PMF.uniformOfFintype (Fin 13 → ZMod (P.G₀.order desc))).map fun r =>
            pred m desc τ srs st ch r) b ≤ (c : ℝ≥0∞) / P.G₀.order desc := by
  refine PMF.bind_apply_le_on_support _ fun τ _ => PMF.bind_apply_le_on_support _ fun st hst => ?_
  rw [PMF.uniformOfFintype_bind_map
      (fun ch r => pred m desc τ (KZGSRS.setup P desc (tSrs m) τ) st ch r),
    Cslib.Probability.PMF.map_apply_eq_toOuterMeasure]
  exact hpt τ st hst

private theorem plonkKZGEventGame_advantage_pure_true_le (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (pred : ∀ (m : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc) → KZGSRS P desc (tSrs m) →
      PlonkKZGStrategy P desc (N m) → GrandProdChallenges (ZMod (P.G₀.order desc)) →
      (Fin 13 → ZMod (P.G₀.order desc)) → Bool)
    (prover : PlonkKZGProver P tSrs N) (m c : ℕ)
    (hpt : ∀ desc ∈ (setup m).support, ∀ τ : ZMod (P.G₀.order desc),
      let srs := KZGSRS.setup P desc (tSrs m) τ
      ∀ st ∈ (prover.prove m desc srs).support,
        (PMF.uniformOfFintype (GrandProdChallenges (ZMod (P.G₀.order desc)) ×
            (Fin 13 → ZMod (P.G₀.order desc)))).toOuterMeasure
          {x | pred m desc τ srs st x.1 x.2 = false} ≤
          (c : ℝ≥0∞) / P.G₀.order desc) :
    Game.advantage (plonkKZGEventGame P setup tSrs N pred prover m) (PMF.pure true) ≤
      (c : ℝ≥0) * (∑' desc : P.G₀.Desc, setup m desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal := by
  rw [plonkKZGEventGame]
  simpa only [PMF.bind_const] using
    P.G₀.advantage_bind_le_mul_expected_inv_order (setup m) c _ (fun _ => PMF.pure true)
      fun desc hdesc => by
        rw [Game.advantage_pure_true, Game.failProbability_le_iff_apply_false_le]
        have h :=
          plonkKZGEventGame_inner_apply_le P tSrs N pred prover m c desc false (hpt desc hdesc)
        simpa [ENNReal.coe_div (Nat.cast_ne_zero.mpr (P.G₀.prime_order desc).ne_zero)] using h

private theorem plonkKZGEventGame_succ_le (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (pred : ∀ (m : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc) → KZGSRS P desc (tSrs m) →
      PlonkKZGStrategy P desc (N m) → GrandProdChallenges (ZMod (P.G₀.order desc)) →
      (Fin 13 → ZMod (P.G₀.order desc)) → Bool)
    (prover : PlonkKZGProver P tSrs N) (m c : ℕ)
    (hpt : ∀ desc ∈ (setup m).support, ∀ τ : ZMod (P.G₀.order desc),
      let srs := KZGSRS.setup P desc (tSrs m) τ
      ∀ st ∈ (prover.prove m desc srs).support,
        (PMF.uniformOfFintype (GrandProdChallenges (ZMod (P.G₀.order desc)) ×
            (Fin 13 → ZMod (P.G₀.order desc)))).toOuterMeasure
          {x | pred m desc τ srs st x.1 x.2 = true} ≤
          (c : ℝ≥0∞) / P.G₀.order desc) :
    Game.succProbability (plonkKZGEventGame P setup tSrs N pred prover m) ≤
      (c : ℝ≥0) * (∑' desc : P.G₀.Desc, setup m desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal := by
  rw [plonkKZGEventGame]
  refine P.G₀.succProbability_bind_le_mul_expected_inv_order (setup m) c _ fun desc hdesc => ?_
  rw [Game.succProbability_le_iff_apply_true_le]
  have h := plonkKZGEventGame_inner_apply_le P tSrs N pred prover m c desc true (hpt desc hdesc)
  simpa [ENNReal.coe_div (Nat.cast_ne_zero.mpr (P.G₀.prime_order desc).ne_zero)] using h

private theorem plonkKZGEventGame_le_add (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (tSrs N : ℕ → ℕ)
    (pred pred₁ pred₂ : ∀ (m : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc) →
      KZGSRS P desc (tSrs m) → PlonkKZGStrategy P desc (N m) →
      GrandProdChallenges (ZMod (P.G₀.order desc)) → (Fin 13 → ZMod (P.G₀.order desc)) → Bool)
    (prover : PlonkKZGProver P tSrs N) (m : ℕ)
    (himp : ∀ desc ∈ (setup m).support, ∀ τ, let srs := KZGSRS.setup P desc (tSrs m) τ
      ∀ st ∈ (prover.prove m desc srs).support, ∀ ch r,
        pred m desc τ srs st ch r = true →
          pred₁ m desc τ srs st ch r = true ∨ pred₂ m desc τ srs st ch r = true) :
    Game.succProbability (plonkKZGEventGame P setup tSrs N pred prover m) ≤
      Game.succProbability (plonkKZGEventGame P setup tSrs N pred₁ prover m) +
        Game.succProbability (plonkKZGEventGame P setup tSrs N pred₂ prover m) := by
  rw [Game.succProbability_le_iff_apply_true_le]
  have hle : (plonkKZGEventGame P setup tSrs N pred prover m) true ≤
      (plonkKZGEventGame P setup tSrs N pred₁ prover m) true +
        (plonkKZGEventGame P setup tSrs N pred₂ prover m) true :=
    PMF.bind_apply_le_add_on_support (setup m) true fun desc hdesc =>
      PMF.bind_apply_le_add_on_support _ true fun τ _ =>
        PMF.bind_apply_le_add_on_support _ true fun st hst =>
          PMF.bind_apply_le_add_on_support _ true fun ch _ =>
            PMF.map_true_le_add _ fun r _ hr => himp desc hdesc τ st hst ch r hr
  exact hle.trans (by simp [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)])

/-- **KZG-compiled PLONK concrete completeness:** when `Within m r prover` ensures `3 * N m - 1 ≤
tSrs m`, `IsPrimitiveRoot`, and honest strategies on satisfied witnesses, `plonkKZGVerifyGame`
differs from `PMF.pure true` by at most `(3 * N m : ℝ≥0)` times the expected inverse group order
`(∑' desc, setup m desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal`. -/
theorem indistinguishableWithin_plonkKZGVerifyGame_valid (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    {Resource : Type*} {Within : ℕ → Resource → PlonkKZGProver P tSrs N → Prop}
    (hsat : ∀ m r prover, Within m r prover → 3 * N m - 1 ≤ tSrs m ∧
      ∀ desc ∈ (setup m).support, IsPrimitiveRoot (ω m desc) (N m) ∧
        ∀ τ, ∀ st ∈ (prover.prove m desc (KZGSRS.setup P desc (tSrs m) τ)).support,
          ∃ w, PlonkSat (C m desc) w ∧
            st = plonkKZGHonestStrategy (KZGSRS.setup P desc (tSrs m) τ)
              (C m desc) (k m desc) (ω m desc) w) :
    Game.IndistinguishableWithin (plonkKZGVerifyGame P setup tSrs N C k ω)
      (fun _ _ => PMF.pure true) Within
      (fun m _ => ((3 * N m : ℕ) : ℝ≥0) *
        (∑' desc : P.G₀.Desc, setup m desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal) := by
  intro m r prover hw
  obtain ⟨htSrs, hdesc⟩ := hsat m r prover hw
  refine plonkKZGEventGame_advantage_pure_true_le P setup tSrs N _ prover m (3 * N m)
    fun desc hmem τ st hst => ?_
  obtain ⟨hω, hsupp⟩ := hdesc desc hmem
  obtain ⟨w, ⟨hgate, hcopy⟩, rfl⟩ := hsupp τ st hst
  have _ : Fact (Nat.Prime (P.G₀.order desc)) := ⟨P.G₀.prime_order desc⟩
  refine (MeasureTheory.measure_mono (t := {x : GrandProdChallenges (ZMod (P.G₀.order desc)) ×
      (Fin 13 → ZMod (P.G₀.order desc)) | ¬ ∀ p : Fin 3 × Fin (N m),
        wireVal w p + ((Equiv.refl _) x).1.β * tag (k m desc) (ω m desc) ((C m desc).σ p) +
          ((Equiv.refl _) x).1.γ ≠ 0})
    fun x hx hden => ?_).trans ?_
  · simp only [Set.mem_ofPred_eq] at hx ⊢
    have hcomp := plonkKZG_complete (P := P) (desc := desc) htSrs τ (C m desc) (k m desc) hω w
      hgate hcopy x.1 x.2 hden
    exact Bool.false_ne_true (hx ▸ hcomp)
  · rw [PMF.toOuterMeasure_uniformOfFintype_fst (Equiv.refl _)
      (fun ch : GrandProdChallenges (ZMod (P.G₀.order desc)) => ¬ ∀ p : Fin 3 × Fin (N m),
        wireVal w p + ch.β * tag (k m desc) (ω m desc) ((C m desc).σ p) + ch.γ ≠ 0)]
    simpa only [ZMod.card] using denBad_prob_le (k m desc) (ω m desc) (C m desc).σ w

/-- **Concrete batch-evaluation collision bound:** under `CommitBeforeBatch`, any cheating proof's
batched scalar combination matches the true linear combination at `ch.ζ` while disagreeing on some
coordinate with probability at most
`(∑' desc, setup m desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal`. -/
theorem succWithin_plonkKZGBatchCollGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    {Resource : Type*} {Within : ℕ → Resource → PlonkKZGProver P tSrs N → Prop}
    (hvalid : ∀ m r prover, Within m r prover →
      ∀ desc ∈ (setup m).support, ∀ τ,
        ∀ st ∈ (prover.prove m desc (KZGSRS.setup P desc (tSrs m) τ)).support,
          st.CommitBeforeBatch) :
    Game.SuccWithin (plonkKZGBatchCollGame P setup tSrs N C k ω) Within
      (fun m _ =>
        (∑' desc : P.G₀.Desc, setup m desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal) := by
  intro m r prover hw
  have hcb := hvalid m r prover hw
  refine (plonkKZGEventGame_succ_le P setup tSrs N _ prover m 1 fun desc hmem τ st hst =>
    ?_).trans_eq (by simp)
  have hcb_st := hcb desc hmem τ st hst
  have _ : Fact (Nat.Prime (P.G₀.order desc)) := ⟨P.G₀.prime_order desc⟩
  refine (PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _) (fun _ => True) _
    (p_top := 0) (p_bot := (1 : ℝ≥0∞) / P.G₀.order desc) (by simp) fun ch _ => ?_).trans
    (by simp)
  dsimp only
  let polys := plonkKZGPolys (C m desc) (k m desc) (ω m desc) st.a st.b st.c
    (st.zStrat ch.β ch.γ) (st.tStrat ch.β ch.γ ch.α)
  have hev : ∀ r' : Fin 13 → ZMod (P.G₀.order desc),
      plonkKZGEvals (st.pf ch r') = plonkKZGEvals (st.pf ch 0) := fun r' => by
    have h0 := commitBeforeBatch_eq hcb_st ch r'
    ext i
    rw [← h0]
    fin_cases i <;> rfl
  have hsub_set : {r' : Fin 13 → ZMod (P.G₀.order desc) |
      @decide ((∃ i : Fin 13, (polys i).eval ch.ζ ≠ plonkKZGEvals (st.pf ch r') i) ∧
        ∑ i : Fin 13, r' i * (polys i).eval ch.ζ =
          ∑ i : Fin 13, r' i * plonkKZGEvals (st.pf ch r') i)
        (Classical.propDecidable _) = true} ⊆
      {r' : Fin 13 → ZMod (P.G₀.order desc) |
        (∃ i : Fin 13, (polys i).eval ch.ζ ≠ plonkKZGEvals (st.pf ch 0) i) ∧
        ∑ i : Fin 13, r' i * (polys i).eval ch.ζ =
          ∑ i : Fin 13, r' i * plonkKZGEvals (st.pf ch 0) i} := by
    intro r' hr'
    simp only [Set.mem_ofPred_eq, decide_eq_true_classical] at hr' ⊢
    rw [hev r'] at hr'
    exact hr'
  refine (MeasureTheory.measure_mono hsub_set).trans ?_
  by_cases hall : ∀ i : Fin 13, (polys i).eval ch.ζ = plonkKZGEvals (st.pf ch 0) i
  · have hemp : {r' : Fin 13 → ZMod (P.G₀.order desc) |
        (∃ i : Fin 13, (polys i).eval ch.ζ ≠ plonkKZGEvals (st.pf ch 0) i) ∧
          ∑ i : Fin 13, r' i * (polys i).eval ch.ζ =
            ∑ i : Fin 13, r' i * plonkKZGEvals (st.pf ch 0) i} = ∅ := by
      ext r'; simp [hall]
    simp [hemp]
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hsub2 : {r' : Fin 13 → ZMod (P.G₀.order desc) |
        (∃ i : Fin 13, (polys i).eval ch.ζ ≠ plonkKZGEvals (st.pf ch 0) i) ∧
          ∑ i : Fin 13, r' i * (polys i).eval ch.ζ =
            ∑ i : Fin 13, r' i * plonkKZGEvals (st.pf ch 0) i} ⊆
        {r' : Fin 13 → ZMod (P.G₀.order desc) |
          ∑ i : Fin 13, r' i * (polys i).eval ch.ζ =
            ∑ i : Fin 13, r' i * plonkKZGEvals (st.pf ch 0) i} := fun _ h => h.2
    refine (MeasureTheory.measure_mono hsub2).trans ?_
    rw [toOuterMeasure_batchEval_eq (fun p z => Polynomial.eval z p) polys ch.ζ
      (plonkKZGEvals (st.pf ch 0)) hi₀, ZMod.card, one_div]

/-- Every cheat event either escapes `plonkKZGExtract` or triggers valid shifted-trapdoor
extraction. -/
theorem succProbability_plonkKZGCheatGame_le_escape_add_extract (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    (prover : PlonkKZGProver P tSrs N) (m : ℕ) :
    Game.succProbability (plonkKZGCheatGame P setup tSrs N C k ω prover m) ≤
      Game.succProbability (plonkKZGEscapeGame P setup tSrs N C k ω prover m) +
        Game.succProbability (plonkKZGExtractGame P setup tSrs N C k ω prover m) := by
  unfold plonkKZGCheatGame plonkKZGEscapeGame plonkKZGExtractGame
  refine plonkKZGEventGame_le_add P setup tSrs N _ _ _ prover m
    fun desc _ τ st _ ch r hcheat => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheat
  let := Classical.propDecidable
  by_cases hext : plonkKZGExtractOk τ (KZGSRS.setup P desc (tSrs m) τ)
      (C m desc) (k m desc) (ω m desc) st ch r
  · right; exact decide_eq_true hext
  · left; exact decide_eq_true ⟨hcheat.1, hcheat.2, hext⟩

/-- **Known-polynomial algebraic-step PLONK extraction trichotomy:** in the known-polynomial
algebraic prover model (not full AGM knowledge extraction or computational `q`-SDH security),
whenever `N m ≤ tSrs m`, every supported group description `desc` has primitive `ω m desc`
and injective tags `tag (k m desc) (ω m desc)`, and every strategy in `prover`'s support has
`SRSDegreeBounded (tSrs m)` and `FaithfulCommitments`, cheating probability is bounded by
`(3 * N m + 4 * tSrs m + 2) * E[1 / order]` plus the concrete extraction and batch-collision
probabilities on the *same* `prover`. -/
theorem succProbability_plonkKZGCheatGame_le_add_extract_batchColl (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    (prover : PlonkKZGProver P tSrs N) (m : ℕ) (htSrs : N m ≤ tSrs m)
    (hvalid : ∀ desc ∈ (setup m).support, IsPrimitiveRoot (ω m desc) (N m) ∧
      Function.Injective (tag (n := N m) (k m desc) (ω m desc)) ∧
      ∀ τ, let srs := KZGSRS.setup P desc (tSrs m) τ
        ∀ st ∈ (prover.prove m desc srs).support,
          st.SRSDegreeBounded (tSrs m) ∧ st.FaithfulCommitments srs) :
    Game.succProbability (plonkKZGCheatGame P setup tSrs N C k ω prover m) ≤
      ((3 * N m + 4 * tSrs m + 2 : ℕ) : ℝ≥0) *
          (∑' desc : P.G₀.Desc, setup m desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal +
        Game.succProbability (plonkKZGExtractGame P setup tSrs N C k ω prover m) +
        Game.succProbability (plonkKZGBatchCollGame P setup tSrs N C k ω prover m) := by
  let piopPred (m : ℕ) (desc : P.G₀.Desc) (_ : ZMod (P.G₀.order desc))
      (_ : KZGSRS P desc (tSrs m)) (st : PlonkKZGStrategy P desc (N m))
      (ch : GrandProdChallenges (ZMod (P.G₀.order desc)))
      (_ : Fin 13 → ZMod (P.G₀.order desc)) : Bool :=
    decide (plonkPIOPVerify (C m desc) (k m desc) (ω m desc) st.a st.b st.c
        (st.zStrat ch.β ch.γ) (st.tStrat ch.β ch.γ ch.α) ch = true ∧
      ¬ PlonkSat (C m desc) (st.toPIOPStrategy.witness (ω m desc)))
  have hsplit : Game.succProbability (plonkKZGEscapeGame P setup tSrs N C k ω prover m) ≤
      Game.succProbability (plonkKZGEventGame P setup tSrs N piopPred prover m) +
        Game.succProbability (plonkKZGBatchCollGame P setup tSrs N C k ω prover m) := by
    refine plonkKZGEventGame_le_add P setup tSrs N _ piopPred _ prover m
      fun desc hdesc τ st hst ch r hesc => ?_
    obtain ⟨⟨haS, hbS, hcS, hZS, htS⟩, hfc⟩ := (hvalid desc hdesc).2.2 τ st hst
    obtain ⟨hcomA, hcomB, hcomC, hcomZ, hcomT⟩ := hfc ch r
    simp only [decide_eq_true_classical] at hesc
    rcases plonkKZGVerify_piop_or_extractTrapdoor_or_batchColl (by omega) τ (C m desc) (k m desc)
      (ω m desc) st.a st.b st.c (st.zStrat ch.β ch.γ) (st.tStrat ch.β ch.γ ch.α)
      haS hbS hcS (hZS _ _) (htS _ _ _) (st.pf ch r) hcomA hcomB hcomC hcomZ hcomT ch r
      hesc.1 with hpiop | hext | hbc
    · exact Or.inl (decide_eq_true ⟨hpiop, hesc.2.1⟩)
    · exact False.elim (hesc.2.2 hext)
    · exact Or.inr (by let := Classical.propDecidable; exact decide_eq_true hbc)
  have hpiop : Game.succProbability (plonkKZGEventGame P setup tSrs N piopPred prover m) ≤
      ((3 * N m + 4 * tSrs m + 2 : ℕ) : ℝ≥0) *
        (∑' desc : P.G₀.Desc, setup m desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal := by
    refine plonkKZGEventGame_succ_le P setup tSrs N piopPred prover m
      (3 * N m + 4 * tSrs m + 2) fun desc hdesc τ st hst => ?_
    obtain ⟨hω, hinj, hsupp⟩ := hvalid desc hdesc
    obtain ⟨⟨haS, hbS, hcS, hZS, htS⟩, _⟩ := hsupp τ st hst
    have _ : Fact (Nat.Prime (P.G₀.order desc)) := ⟨P.G₀.prime_order desc⟩
    rw [show {x : GrandProdChallenges (ZMod (P.G₀.order desc)) ×
          (Fin 13 → ZMod (P.G₀.order desc)) |
          piopPred m desc τ (KZGSRS.setup P desc (tSrs m) τ) st x.1 x.2 = true} =
        {x | plonkPIOPVerify (C m desc) (k m desc) (ω m desc) st.a st.b st.c
          (st.zStrat ((Equiv.refl _) x).1.β ((Equiv.refl _) x).1.γ)
          (st.tStrat ((Equiv.refl _) x).1.β ((Equiv.refl _) x).1.γ ((Equiv.refl _) x).1.α)
          ((Equiv.refl _) x).1 = true ∧
          ¬ PlonkSat (C m desc) (st.toPIOPStrategy.witness (ω m desc))}
      from Set.ext fun ⟨_, _⟩ => by simp [piopPred], PMF.toOuterMeasure_uniformOfFintype_fst
      (Equiv.refl _) (fun ch => plonkPIOPVerify (C m desc) (k m desc) (ω m desc) st.a st.b st.c
        (st.zStrat ch.β ch.γ) (st.tStrat ch.β ch.γ ch.α) ch = true ∧
        ¬ PlonkSat (C m desc) (st.toPIOPStrategy.witness (ω m desc)))]
    simpa only [PlonkKZGStrategy.toPIOPStrategy, ZMod.card] using
      plonkPIOPVerify_measure_le htSrs (C m desc) (k m desc) hω hinj st.toPIOPStrategy
        haS hbS hcS hZS (fun β γ α => by
          dsimp [PlonkKZGStrategy.toPIOPStrategy]
          have := htS β γ α
          omega)
  refine
    (succProbability_plonkKZGCheatGame_le_escape_add_extract P setup tSrs N C k ω prover m).trans
      ?_
  refine (add_le_add hsplit le_rfl).trans ?_
  exact (add_le_add (add_le_add hpiop le_rfl) le_rfl).trans_eq (by ring)

/-- **Known-polynomial algebraic-step PLONK escape-probability bound:** in the known-polynomial
algebraic prover model (strategy-supplied polynomials matching commitments via
`FaithfulCommitments` and bounded only by the SRS degree `tSrs m`, not full AGM extraction or
computational `q`-SDH security), when `N m ≤ tSrs m`, every supported group description `desc` has
primitive `ω m desc` and injective coset tags `tag (k m desc) (ω m desc)`, and every strategy in
`prover`'s support has `SRSDegreeBounded (tSrs m)`, `FaithfulCommitments`, and `CommitBeforeBatch`,
winning `plonkKZGEscapeGame` (which excludes `plonkKZGExtractOk`) has probability at most
`(3 * N m + 4 * tSrs m + 3 : ℝ≥0)` times
`(∑' desc, setup m desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal`. -/
theorem succWithin_plonkKZGEscapeGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    {Resource : Type*} {Within : ℕ → Resource → PlonkKZGProver P tSrs N → Prop}
    (hvalid : ∀ m r prover, Within m r prover → N m ≤ tSrs m ∧
      ∀ desc ∈ (setup m).support, IsPrimitiveRoot (ω m desc) (N m) ∧
        Function.Injective (tag (n := N m) (k m desc) (ω m desc)) ∧
        ∀ τ, let srs := KZGSRS.setup P desc (tSrs m) τ
          ∀ st ∈ (prover.prove m desc srs).support,
            st.SRSDegreeBounded (tSrs m) ∧ st.FaithfulCommitments srs ∧ st.CommitBeforeBatch) :
    Game.SuccWithin (plonkKZGEscapeGame P setup tSrs N C k ω) Within
      (fun m _ => ((3 * N m + 4 * tSrs m + 3 : ℕ) : ℝ≥0) *
        (∑' desc : P.G₀.Desc, setup m desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal) := by
  intro m r prover hw
  obtain ⟨htSrs, hdesc⟩ := hvalid m r prover hw
  refine plonkKZGEventGame_succ_le P setup tSrs N _ prover m (3 * N m + 4 * tSrs m + 3)
    fun desc hmem τ st hst => ?_
  obtain ⟨hω, hinj, hsupp⟩ := hdesc desc hmem
  obtain ⟨⟨ha, hb, hc, hZ, ht⟩, hfc, hcb⟩ := hsupp τ st hst
  have _ : Fact (Nat.Prime (P.G₀.order desc)) := ⟨P.G₀.prime_order desc⟩
  by_cases hsat : PlonkSat (C m desc) (st.toPIOPStrategy.witness (ω m desc))
  · have hsub0 : {x : GrandProdChallenges (ZMod (P.G₀.order desc)) ×
        (Fin 13 → ZMod (P.G₀.order desc)) |
        @decide (plonkKZGVerify (N m) (KZGSRS.setup P desc (tSrs m) τ) (k m desc) (ω m desc)
              (plonkKZGPreprocess (KZGSRS.setup P desc (tSrs m) τ) (C m desc) (k m desc) (ω m desc))
              (st.pf x.1 x.2) x.1 x.2 = true ∧
            ¬ PlonkSat (C m desc) (st.toPIOPStrategy.witness (ω m desc)) ∧
            ¬ plonkKZGExtractOk τ (KZGSRS.setup P desc (tSrs m) τ) (C m desc) (k m desc) (ω m desc)
              st x.1 x.2) (Classical.propDecidable _) = true} ⊆ ∅ := fun x hx => by
      simp only [Set.mem_ofPred_eq, decide_eq_true_classical] at hx
      exact hx.2.1 hsat
    exact le_trans (MeasureTheory.measure_mono hsub0) (by simp)
  · refine (MeasureTheory.measure_mono (t := {x |
        plonkKZGEscape (tSrs := tSrs m) τ (C m desc) (k m desc) (ω m desc) st.a st.b st.c
          st.zStrat st.tStrat (fun ch => st.pf ch 0) (fun ch r' => (st.pf ch r').πζ)
          x}) fun x hx => ?_).trans ?_
    · rw [Set.mem_ofPred_eq, decide_eq_true_classical] at hx
      obtain ⟨hver, _, hne⟩ := hx
      have hpf : { st.pf x.1 0 with πζ := (st.pf x.1 x.2).πζ } = st.pf x.1 x.2 :=
        commitBeforeBatch_eq hcb x.1 x.2
      exact ⟨by simpa only [hpf] using hver,
        fun z w hext hrest => hne ⟨z, w, by simpa only [hpf] using hext, hrest⟩⟩
    · exact plonkKZG_escape_prob_le htSrs τ (C m desc) (k m desc) hω hinj st.a st.b st.c ha hb hc
        st.zStrat hZ st.tStrat ht (fun ch => st.pf ch 0) (fun ch r' => (st.pf ch r').πζ)
        (fun ch => (hfc ch 0).1) (fun ch => (hfc ch 0).2.1) (fun ch => (hfc ch 0).2.2.1)
        (fun ch => (hfc ch 0).2.2.2.1) (fun ch => (hfc ch 0).2.2.2.2) hsat

/-- **Asymptotic recovery for `plonkKZGEscapeGame` in the known-polynomial algebraic-step model:**
for known-polynomial algebraic provers whose supported strategies satisfy
`SRSDegreeBounded (tSrs m)`, `FaithfulCommitments`, and `CommitBeforeBatch` over supported group
descriptions with primitive roots and injective coset tags (with `N m ≤ tSrs m`, not full AGM
extraction or computational `q`-SDH security), when `tSrs` is polynomially bounded and the
expected inverse group order is negligible, `plonkKZGEscapeGame` (excluding `plonkKZGExtractOk`)
is `Game.Indistinguishable` from `PMF.pure false`. -/
theorem indistinguishable_plonkKZGEscapeGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    {Admissible : PlonkKZGProver P tSrs N → Prop}
    (hvalid : ∀ P', Admissible P' → ∀ᶠ m in Filter.atTop, N m ≤ tSrs m ∧
      ∀ desc ∈ (setup m).support, IsPrimitiveRoot (ω m desc) (N m) ∧
        Function.Injective (tag (n := N m) (k m desc) (ω m desc)) ∧
        ∀ τ, let srs := KZGSRS.setup P desc (tSrs m) τ
          ∀ st ∈ (P'.prove m desc srs).support,
            st.SRSDegreeBounded (tSrs m) ∧ st.FaithfulCommitments srs ∧ st.CommitBeforeBatch)
    (htSrs : PolynomiallyBounded tSrs)
    (hinv : Negligible (fun m =>
      (∑' desc : P.G₀.Desc, setup m desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal)) :
    Game.Indistinguishable (plonkKZGEscapeGame P setup tSrs N C k ω) (fun _ _ => PMF.pure false)
      Admissible := by
  intro P' hP'
  have hpoly : PolynomiallyBounded (fun m => 7 * tSrs m + 3) :=
    ((PolynomiallyBounded.const 7).mul htSrs).add (.const 3)
  refine negligible_of_eventually_le (hinv.polynomiallyBounded_mul hpoly)
    ((hvalid P' hP').mono fun m hw => ?_)
  dsimp only
  rw [Game.advantage_pure_false]
  refine (succWithin_plonkKZGEscapeGame P setup tSrs N C k ω
    (Within := fun m' (_ : Unit) P'' => m' = m ∧ P'' = P')
    (fun _ _ _ ⟨h1, h2⟩ => h1 ▸ h2 ▸ hw) m () P' ⟨rfl, rfl⟩).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by have := hw.1; omega)) zero_le

end KZGConcrete

section SharpnessAndNonVacuity

private theorem subgroupInterp_one {F : Type*} [Field F] {n : ℕ} (hn : n = 1) {ω : F}
    (hω : IsPrimitiveRoot ω n) (f : Fin n → F) :
    subgroupInterp n ω f = C (f ⟨0, hn.symm ▸ Nat.zero_lt_one⟩) := by
  have hdeg : (subgroupInterp n ω f).natDegree ≤ 0 := by
    have := natDegree_subgroupInterp_le ω f; omega
  have hev := eval_subgroupInterp hω f ⟨0, hn.symm ▸ Nat.zero_lt_one⟩
  rw [Polynomial.eq_C_of_natDegree_le_zero hdeg] at hev ⊢
  simpa using hev

private theorem permSigPoly_one {F : Type*} [Field F] {n : ℕ} (hn : n = 1) {ω : F}
    (hω : IsPrimitiveRoot ω n) (k : Fin 3 → F) (σ : Equiv.Perm (Fin 3 × Fin n)) (r : Fin 3) :
    permSigPoly k ω σ r = C (tag k ω (σ (r, ⟨0, hn.symm ▸ Nat.zero_lt_one⟩))) := by
  have hdeg : (permSigPoly k ω σ r).natDegree ≤ 0 := by
    have := natDegree_permSigPoly_le k ω σ r; omega
  have hev := eval_permSigPoly_subgroupNodes k hω σ r ⟨0, hn.symm ▸ Nat.zero_lt_one⟩
  rw [Polynomial.eq_C_of_natDegree_le_zero hdeg] at hev ⊢
  simpa using hev

private theorem eval_permSigPoly_one_id {F : Type*} [Field F] {n : ℕ} (hn : n = 1) {ω : F}
    (hω₁ : ω = 1) (k : Fin 3 → F) (r : Fin 3) :
    permSigPoly k ω (1 : Equiv.Perm (Fin 3 × Fin n)) r = C (k r) := by
  have hω : IsPrimitiveRoot ω n := by rw [hω₁, hn]; exact IsPrimitiveRoot.one
  rw [permSigPoly_one hn hω]
  simp [tag]

private theorem toOuterMeasure_uniformOfFintype_not_mem_list_le {α : Type*} [Fintype α]
    [Nonempty α] (targets : List α) (hle : targets.length ≤ Fintype.card α) :
    ((Fintype.card α - targets.length : ℕ) : ℝ≥0∞) / Fintype.card α ≤
      (PMF.uniformOfFintype α).toOuterMeasure {a | a ∉ targets} := by
  have hne : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hadd : ((Fintype.card α - targets.length : ℕ) : ℝ≥0∞) / Fintype.card α +
      (targets.length : ℝ≥0∞) * (1 / Fintype.card α) = 1 := by
    rw [div_eq_mul_inv, one_div, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hle,
      ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _)]
  have hb : (targets.length : ℝ≥0∞) * (1 / Fintype.card α) ≠ ⊤ := by
    rw [one_div]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr hne)
  have hsub : ((Fintype.card α - targets.length : ℕ) : ℝ≥0∞) / Fintype.card α =
      1 - (targets.length : ℝ≥0∞) * (1 / Fintype.card α) := by
    conv_rhs => arg 1; rw [← hadd]
    exact (ENNReal.add_sub_cancel_right hb).symm
  rw [hsub]
  exact PMF.one_sub_le_toOuterMeasure_compl (PMF.uniformOfFintype α) {a | a ∈ targets}
    (PMF.toOuterMeasure_uniformOfFintype_mem_list_le targets)

private theorem toOuterMeasure_grandProd_ζ_ne_one_le {F : Type*} [Field F] [Fintype F]
    {S : Set (GrandProdChallenges F)} (hS : ∀ ch, ch.ζ ≠ 1 → ch ∈ S) :
    ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      (PMF.uniformOfFintype (GrandProdChallenges F)).toOuterMeasure S := by
  let e : GrandProdChallenges F ≃ F × (F × F × F) :=
    ⟨fun ch => (ch.ζ, (ch.β, ch.γ, ch.α)), fun ⟨ζ, (β, γ, α)⟩ => ⟨β, γ, α, ζ⟩,
      fun ⟨_, _, _, _⟩ => rfl, fun ⟨_, (_, _, _)⟩ => rfl⟩
  refine (toOuterMeasure_uniformOfFintype_not_mem_list_le [(1 : F)] Fintype.card_pos).trans ?_
  rw [show {a : F | a ∉ [(1 : F)]} = {a : F | (fun x : F => x ≠ 1) a} by ext a; simp,
    ← Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst e (fun x : F => x ≠ 1)]
  exact MeasureTheory.measure_mono fun ch h => hS ch h

private def grandProdBatchSplitEquiv (F : Type*) :
    GrandProdChallenges F × (Fin 13 → F) ≃ F × ((F × F × F) × (Fin 13 → F)) :=
  ⟨fun (ch, r) => (ch.ζ, ((ch.β, ch.γ, ch.α), r)),
    fun (ζ, ((β, γ, α), r)) => (⟨β, γ, α, ζ⟩, r),
    fun (⟨_, _, _, _⟩, _) => rfl, fun (_, ((_, _, _), _)) => rfl⟩

private theorem toOuterMeasure_grandProdBatch_ζ_not_mem_le {F : Type*} [Fintype F] [Nonempty F]
    (bad : List F) (hle : bad.length ≤ Fintype.card F)
    {S : Set (GrandProdChallenges F × (Fin 13 → F))} (hS : ∀ ch r, ch.ζ ∉ bad → (ch, r) ∈ S) :
    ((Fintype.card F - bad.length : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      (PMF.uniformOfFintype (GrandProdChallenges F × (Fin 13 → F))).toOuterMeasure S := by
  have hfst := PMF.toOuterMeasure_uniformOfFintype_fst
    (grandProdBatchSplitEquiv F) (fun ζ : F => ζ ∉ bad)
  refine (le_trans (toOuterMeasure_uniformOfFintype_not_mem_list_le bad hle) hfst.symm.le).trans
    (MeasureTheory.measure_mono fun ⟨ch, r⟩ h =>
      hS ch r (by simpa [grandProdBatchSplitEquiv] using h))

private abbrev permPDiff {F : Type*} [Ring F] (k : Fin 3 → F) (ch : GrandProdChallenges F) : F :=
  (ch.β * (k 0 * ch.ζ) + ch.γ) * (ch.β * (k 1 * ch.ζ) + ch.γ) * (ch.β * (k 2 * ch.ζ) + ch.γ) -
    (ch.β * k 0 + ch.γ) * (ch.β * k 1 + ch.γ) * (ch.β * k 2 + ch.γ)

/-- Explicit quadratic polynomial satisfying `(ζ - 1) * eval ζ (plonkPermQuot k β γ)` equals
`(β * (k 0 * ζ) + γ) * (β * (k 1 * ζ) + γ) * (β * (k 2 * ζ) + γ) -`
`(β * k 0 + γ) * (β * k 1 + γ) * (β * k 2 + γ)` for `n = 1, ω = 1, σ = 1`. -/
noncomputable def plonkPermQuot {F : Type*} [CommRing F] (k : Fin 3 → F) (β γ : F) : F[X] :=
  C (β ^ 3 * k 0 * k 1 * k 2) * (X ^ 2 + X + 1) +
    C (β ^ 2 * γ * (k 0 * k 1 + k 0 * k 2 + k 1 * k 2)) * (X + 1) +
    C (β * γ ^ 2 * (k 0 + k 1 + k 2))

/-- `plonkPermQuot` has degree at most `2` (so `≤ 3 * n` for every `n ≥ 1`). -/
theorem natDegree_plonkPermQuot_le {F : Type*} [CommRing F] (k : Fin 3 → F) (β γ : F) :
    (plonkPermQuot k β γ).natDegree ≤ 2 := by
  dsimp [plonkPermQuot]
  compute_degree!

private theorem eval_plonkPermQuot_mul {F : Type*} [CommRing F] (k : Fin 3 → F)
    (ch : GrandProdChallenges F) :
    (plonkPermQuot k ch.β ch.γ).eval ch.ζ * (ch.ζ - 1) = permPDiff k ch := by
  simp only [plonkPermQuot, permPDiff, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one]
  ring

private theorem not_succWithin_of_apply_ge {Adversary Resource : Type*}
    {game : Adversary → ℕ → Game} {Within : ℕ → Resource → Adversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {m₀ : ℕ} {r₀ : Resource} {P : Adversary} {a b : ℕ}
    (hb : b ≠ 0) (hw : Within m₀ r₀ P) (hε : ε m₀ r₀ < (a : ℝ≥0) / (b : ℝ≥0))
    (hge : ((a : ℝ≥0∞) / b) ≤ (game P m₀) true) :
    ¬ Game.SuccWithin game Within ε :=
  Game.SuccWithin.not_of_lt m₀ r₀ P hw (hε.trans_le
    (Game.le_succProbability_iff_le_apply_true.mpr
      (by simpa [ENNReal.coe_div (Nat.cast_ne_zero.mpr hb)] using hge)))

private theorem not_succWithin_plonkPIOP_of_pure_zeta_ne_one {Resource : Type*} (q : ℕ → ℕ)
    [∀ m, Fact (Nat.Prime (q m))] {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (C : ∀ m, PlonkCircuit (ZMod (q m)) (N m)) (k : ∀ m, Fin 3 → ZMod (q m))
    (ω : ∀ m, ZMod (q m)) (Within : ℕ → Resource → PlonkPIOPProver (fun m => ZMod (q m)) N → Prop)
    (ε : ℕ → Resource → ℝ≥0) {m₀ : ℕ} {r₀ : Resource}
    {P : PlonkPIOPProver (fun m => ZMod (q m)) N} {st : PlonkPIOPStrategy (ZMod (q m₀)) (N m₀)}
    (hw : Within m₀ r₀ P) (hε : ε m₀ r₀ < ((q m₀ - 1 : ℕ) : ℝ≥0) / (q m₀ : ℝ≥0))
    (hP : P.prove m₀ = PMF.pure st)
    (hwin : ∀ ch : GrandProdChallenges (ZMod (q m₀)), ch.ζ ≠ 1 →
      plonkPIOPVerify (C m₀) (k m₀) (ω m₀) st.a st.b st.c (st.zStrat ch.β ch.γ)
        (st.tStrat ch.β ch.γ ch.α) ch = true ∧ ¬ PlonkSat (C m₀) (st.witness (ω m₀))) :
    ¬ Game.SuccWithin (plonkPIOPSoundnessGame C k ω) Within ε := by
  refine not_succWithin_of_apply_ge (Fact.out : Nat.Prime (q m₀)).ne_zero hw hε ?_
  rw [plonkPIOPSoundnessGame, hP, PMF.pure_bind, PMF.map_decide_apply_true]
  exact le_trans (by simp [ZMod.card]) (toOuterMeasure_grandProd_ζ_ne_one_le hwin)

private theorem plonkKZGEventGame_pure_desc_ge (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (pred : ∀ (m : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc) → KZGSRS P desc (tSrs m) →
      PlonkKZGStrategy P desc (N m) → GrandProdChallenges (ZMod (P.G₀.order desc)) →
      (Fin 13 → ZMod (P.G₀.order desc)) → Bool)
    (prover : PlonkKZGProver P tSrs N) (m₀ : ℕ) (desc₀ : P.G₀.Desc)
    (hsetup : setup m₀ = PMF.pure desc₀)
    (strat : KZGSRS P desc₀ (tSrs m₀) → PlonkKZGStrategy P desc₀ (N m₀))
    (hP : ∀ τ : ZMod (P.G₀.order desc₀),
      let srs := KZGSRS.setup P desc₀ (tSrs m₀) τ
      prover.prove m₀ desc₀ srs = PMF.pure (strat srs))
    {T_good : Set (ZMod (P.G₀.order desc₀))} {p_ch : ℝ≥0∞}
    (hch : ∀ τ ∈ T_good,
      let srs := KZGSRS.setup P desc₀ (tSrs m₀) τ
      p_ch ≤ (PMF.uniformOfFintype (GrandProdChallenges (ZMod (P.G₀.order desc₀)) ×
          (Fin 13 → ZMod (P.G₀.order desc₀)))).toOuterMeasure
        {x | pred m₀ desc₀ τ srs (strat srs) x.1 x.2 = true}) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc₀))).toOuterMeasure T_good * p_ch ≤
      (plonkKZGEventGame P setup tSrs N pred prover m₀) true := by
  have _ : Fact (Nat.Prime (P.G₀.order desc₀)) := ⟨P.G₀.prime_order desc₀⟩
  rw [plonkKZGEventGame, hsetup, PMF.pure_bind, PMF.toOuterMeasure_apply,
    ← ENNReal.tsum_mul_right, PMF.bind_apply]
  refine tsum_le_tsum fun τ => ?_
  dsimp only at hP ⊢
  rw [hP τ, PMF.pure_bind]
  by_cases hτ : τ ∈ T_good
  · simp only [Set.indicator_of_mem hτ]
    gcongr
    have hpair : ((PMF.uniformOfFintype (GrandProdChallenges (ZMod (P.G₀.order desc₀)))).bind
        fun ch => (PMF.uniformOfFintype (Fin 13 → ZMod (P.G₀.order desc₀))).map fun r =>
          pred m₀ desc₀ τ (KZGSRS.setup P desc₀ (tSrs m₀) τ)
            (strat (KZGSRS.setup P desc₀ (tSrs m₀) τ)) ch r) true =
        (PMF.uniformOfFintype (GrandProdChallenges (ZMod (P.G₀.order desc₀)) ×
            (Fin 13 → ZMod (P.G₀.order desc₀)))).toOuterMeasure
          {x | pred m₀ desc₀ τ (KZGSRS.setup P desc₀ (tSrs m₀) τ)
            (strat (KZGSRS.setup P desc₀ (tSrs m₀) τ)) x.1 x.2 = true} := by
      rw [PMF.uniformOfFintype_bind_map, Cslib.Probability.PMF.map_apply_eq_toOuterMeasure]
    exact hpair.symm ▸ hch τ hτ
  · simp [hτ]

/-- **Tag-injectivity sharpness (`hinj`):** when `k m₀ = 0` and `ω m₀ = 1` on `N m₀ = 1`, tag
injectivity fails and the degree-`0` cheating strategy `(C 1, 0, 0, C 1, 0)` violates `PlonkCopySat`
for `σ = Equiv.swap (0, 0) (1, 0)` while achieving cheating probability `1`. -/
theorem not_succWithin_plonkPIOPSoundnessGame_of_not_injective {F : ℕ → Type} {Resource : Type*}
    [∀ m, Field (F m)] [∀ m, DecidableEq (F m)] [∀ m, Fintype (F m)]
    {N : ℕ → ℕ} [∀ m, NeZero (N m)] (C : ∀ m, PlonkCircuit (F m) (N m))
    (k : ∀ m, Fin 3 → F m) (ω : ∀ m, F m) (Within : ℕ → Resource → PlonkPIOPProver F N → Prop)
    (ε : ℕ → Resource → ℝ≥0) {m₀ : ℕ} {r₀ : Resource} (P : PlonkPIOPProver F N)
    (hN₀ : N m₀ = 1) (hk₀ : k m₀ = 0) (hω₀ : ω m₀ = 1)
    (hC₀ : C m₀ = ⟨0, 0, 0, 0, 0, Equiv.swap (0, (0 : Fin (N m₀))) (1, 0)⟩)
    (hP : P.prove m₀ =
      PMF.pure ⟨Polynomial.C 1, 0, 0, fun _ _ => Polynomial.C 1, fun _ _ _ => 0⟩)
    (hw : Within m₀ r₀ P) (hε : ε m₀ r₀ < 1) :
    ¬ Game.SuccWithin (plonkPIOPSoundnessGame C k ω) Within ε := by
  intro hsucc
  have h1 : Game.succProbability (plonkPIOPSoundnessGame C k ω P m₀) = 1 := by
    rw [Game.succProbability_eq_one_iff, plonkPIOPSoundnessGame, hP, PMF.pure_bind]
    have hω1 : IsPrimitiveRoot (ω m₀) (N m₀) := by rw [hω₀, hN₀]; exact IsPrimitiveRoot.one
    have hpred : ∀ ch : GrandProdChallenges (F m₀),
        decide (plonkPIOPVerify (C m₀) (k m₀) (ω m₀) (Polynomial.C 1) 0 0 (Polynomial.C 1) 0 ch =
          true ∧ ¬ PlonkSat (C m₀) (PlonkPIOPStrategy.witness (ω m₀)
            ⟨Polynomial.C 1, 0, 0, fun _ _ => Polynomial.C 1, fun _ _ _ => 0⟩)) = true := by
      intro ch
      refine decide_eq_true ⟨?_, fun ⟨_, hcopy⟩ => ?_⟩
      · have hperm : ∀ r' : Fin 3, permSigPoly (k m₀) (ω m₀) (C m₀).σ r' = 0 := fun r' => by
          rw [permSigPoly_one hN₀ hω1]
          simp [hk₀, tag]
        rw [plonkPIOPVerify_eq_true_iff, eval_plonkAggPoly]
        simp only [hperm, eval_zero, mul_zero, zero_add, add_zero]
        simp [hC₀, hk₀, subgroupInterp_one hN₀ hω1, hN₀]
      · have h01 := hcopy (1, 0)
        simp [hC₀, PlonkPIOPStrategy.witness, wireVal] at h01
    rw [show (fun ch : GrandProdChallenges (F m₀) =>
        decide (plonkPIOPVerify (C m₀) (k m₀) (ω m₀)
          (⟨Polynomial.C 1, 0, 0, fun _ _ => Polynomial.C 1, fun _ _ _ => 0⟩ :
            PlonkPIOPStrategy (F m₀) (N m₀)).a _ _ _ _ ch = true ∧ _)) =
        Function.const _ true from funext hpred, PMF.map_const]
  exact not_le_of_gt hε (h1 ▸ hsucc m₀ r₀ P hw)

/-- **Witness-degree sharpness (`ha`):** dropping `a.natDegree ≤ n - 1` over `ZMod (q m₀)` allows
`a = 1 - (X - 1)^(q m₀ - 1)` with `tStrat β γ α = C α * plonkPermQuot (k m₀) β γ` (degree
`≤ 2 ≤ 3 * 1`) on `N m₀ = 1, ω m₀ = 1, qL = 1`, keeping `hω`, `hinj` (for injective `k m₀`), `hb`,
`hc`, `hZ`, and `ht` satisfied while winning `plonkPIOPSoundnessGame` with probability at least
`(q m₀ - 1) / q m₀` (exceeding `(7 * 1 + 2) / q m₀` whenever `q m₀ ≥ 11`). -/
theorem not_succWithin_plonkPIOPSoundnessGame_of_degreeExceeded {Resource : Type*} (q : ℕ → ℕ)
    [∀ m, Fact (Nat.Prime (q m))] {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (C : ∀ m, PlonkCircuit (ZMod (q m)) (N m)) (k : ∀ m, Fin 3 → ZMod (q m))
    (ω : ∀ m, ZMod (q m)) (Within : ℕ → Resource → PlonkPIOPProver (fun m => ZMod (q m)) N → Prop)
    (ε : ℕ → Resource → ℝ≥0) {m₀ : ℕ} {r₀ : Resource}
    (P : PlonkPIOPProver (fun m => ZMod (q m)) N) (hN₀ : N m₀ = 1)
    (hω₀ : ω m₀ = 1) (hC₀ : C m₀ = ⟨fun _ => 1, 0, 0, 0, 0, 1⟩)
    (hP : P.prove m₀ = PMF.pure ⟨1 - (X - 1) ^ (q m₀ - 1), 0, 0, fun _ _ => Polynomial.C 1,
      fun β γ α => Polynomial.C α * plonkPermQuot (k m₀) β γ⟩)
    (hw : Within m₀ r₀ P) (hε : ε m₀ r₀ < ((q m₀ - 1 : ℕ) : ℝ≥0) / (q m₀ : ℝ≥0)) :
    ¬ Game.SuccWithin (plonkPIOPSoundnessGame C k ω) Within ε := by
  refine not_succWithin_plonkPIOP_of_pure_zeta_ne_one q C k ω Within ε hw hε hP fun ch hζ => ?_
  have hω1 : IsPrimitiveRoot (1 : ZMod (q m₀)) (N m₀) := by rw [hN₀]; exact IsPrimitiveRoot.one
  have haζ : (1 - (X - 1 : (ZMod (q m₀))[X]) ^ (q m₀ - 1)).eval ch.ζ = 0 := by
    simp [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hζ)]
  refine ⟨?_, fun ⟨hgate, _⟩ => ?_⟩
  · rw [plonkPIOPVerify_eq_true_iff, eval_plonkAggPoly, hC₀, hω₀]
    conv_rhs => rw [hN₀]
    simp only [haζ, eval_zero, eval_C, eval_mul, mul_zero, zero_add, add_zero, sub_self,
      subgroupInterp_one hN₀ hω1, Pi.zero_apply, eval_permSigPoly_one_id hN₀ rfl, pow_one,
      mul_assoc, eval_plonkPermQuot_mul (k m₀) ch]
    simp only [permPDiff]; ring
  · have h0 := hgate ⟨0, hN₀.symm ▸ Nat.zero_lt_one⟩
    have hne : q m₀ - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : Nat.Prime (q m₀)).one_lt
    simp [hC₀, PlonkPIOPStrategy.witness, subgroupNodes, hω₀, hne] at h0

private theorem plonkPIOPVerify_fermatQuot {q n : ℕ} [Fact (Nat.Prime q)] [NeZero n]
    (hn : n = 1) {C : PlonkCircuit (ZMod q) n} (hC : C = ⟨0, 0, 0, 0, fun _ => 1, 1⟩)
    (k : Fin 3 → ZMod q) {ω : ZMod q} (hω : ω = 1)
    {ch : GrandProdChallenges (ZMod q)} (hζ : ch.ζ ≠ 1) :
    plonkPIOPVerify C k ω 0 0 0 (Polynomial.C 1)
      ((X - 1) ^ (q - 2) + Polynomial.C ch.α * plonkPermQuot k ch.β ch.γ) ch = true := by
  have hω1 : IsPrimitiveRoot (1 : ZMod q) n := by rw [hn]; exact IsPrimitiveRoot.one
  have h2 : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  rw [plonkPIOPVerify_eq_true_iff, eval_plonkAggPoly, hC, hω]
  conv_rhs => rw [hn]
  simp only [eval_zero, mul_zero, zero_add, add_zero, eval_C, eval_add, eval_mul, eval_sub,
    sub_self, eval_one, one_mul, subgroupInterp_one hn hω1, eval_permSigPoly_one_id hn rfl,
    pow_one, eval_pow, eval_X, add_mul _ _ (ch.ζ - 1), mul_assoc ch.α _ (ch.ζ - 1),
    eval_plonkPermQuot_mul k ch]
  rw [← pow_succ, show q - 2 + 1 = q - 1 by omega,
    ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hζ)]

/-- **Quotient-degree sharpness (`ht`):** dropping `tStrat.natDegree ≤ 3 * n` over `ZMod (q m₀)`
with `qC = 1` on `N m₀ = 1, ω m₀ = 1` allows
`tStrat β γ α = (X - 1)^(q m₀ - 2) + C α * plonkPermQuot (k m₀) β γ` (degree `q m₀ - 2 > 3` for
`q m₀ ≥ 7`), keeping `hω`, `hinj` (for injective `k m₀`), `ha`, `hb`, `hc`, and `hZ` satisfied
while winning `plonkPIOPSoundnessGame` with probability at least `(q m₀ - 1) / q m₀` (exceeding
`(7 * 1 + 2) / q m₀` whenever `q m₀ ≥ 11`). -/
theorem not_succWithin_plonkPIOPSoundnessGame_of_quotDegreeExceeded {Resource : Type*} (q : ℕ → ℕ)
    [∀ m, Fact (Nat.Prime (q m))] {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (C : ∀ m, PlonkCircuit (ZMod (q m)) (N m)) (k : ∀ m, Fin 3 → ZMod (q m))
    (ω : ∀ m, ZMod (q m)) (Within : ℕ → Resource → PlonkPIOPProver (fun m => ZMod (q m)) N → Prop)
    (ε : ℕ → Resource → ℝ≥0) {m₀ : ℕ} {r₀ : Resource}
    (P : PlonkPIOPProver (fun m => ZMod (q m)) N) (hN₀ : N m₀ = 1)
    (hω₀ : ω m₀ = 1) (hC₀ : C m₀ = ⟨0, 0, 0, 0, fun _ => 1, 1⟩)
    (hP : P.prove m₀ = PMF.pure ⟨0, 0, 0, fun _ _ => Polynomial.C 1,
      fun β γ α => (X - 1) ^ (q m₀ - 2) + Polynomial.C α * plonkPermQuot (k m₀) β γ⟩)
    (hw : Within m₀ r₀ P) (hε : ε m₀ r₀ < ((q m₀ - 1 : ℕ) : ℝ≥0) / (q m₀ : ℝ≥0)) :
    ¬ Game.SuccWithin (plonkPIOPSoundnessGame C k ω) Within ε := by
  refine not_succWithin_plonkPIOP_of_pure_zeta_ne_one q C k ω Within ε hw hε hP fun ch hζ =>
    ⟨plonkPIOPVerify_fermatQuot hN₀ hC₀ (k m₀) hω₀ hζ, fun ⟨hgate, _⟩ => ?_⟩
  have h0 := hgate ⟨0, hN₀.symm ▸ Nat.zero_lt_one⟩
  simp [hC₀, PlonkPIOPStrategy.witness] at h0

/-- **Grand-product degree sharpness (`hZ` on `toOuterMeasure_plonkQuot_eval_eq_le`):** dropping
`Z.natDegree ≤ D` (i.e., `Z.natDegree ≤ n` at `D = n = 1`) allows `Z = 2 - (X - 1)^(q - 1)` with
`C = 0, a = b = c = 0, t = 0, α = 1`, violating `(X - 1) ∣ plonkAggPoly` while passing
`plonkPIOPVerify` at every `ζ ≠ 1` (probability at least `(q - 1) / q`, exceeding `4 / q` whenever
`q > 5`). -/
theorem toOuterMeasure_plonkQuot_Z_degree_sharp (q : ℕ) [Fact (Nat.Prime q)] :
    let circ : PlonkCircuit (ZMod q) 1 := ⟨0, 0, 0, 0, 0, 1⟩
    let Z : (ZMod q)[X] := 2 - (X - 1) ^ (q - 1)
    ¬ ((X ^ 1 - 1) ∣ plonkAggPoly circ 0 1 0 0 0 Z 0 0 1) ∧
      ((q - 1 : ℕ) : ℝ≥0∞) / q ≤ (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
        {ζ : ZMod q | plonkPIOPVerify circ 0 1 0 0 0 Z 0 ⟨0, 0, 1, ζ⟩ = true} := by
  intro circ Z
  have hω1 : IsPrimitiveRoot (1 : ZMod q) 1 := IsPrimitiveRoot.one
  have hne : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : Nat.Prime q).one_lt
  have hperm : ∀ r' : Fin 3,
      permSigPoly (0 : Fin 3 → ZMod q) 1 (1 : Equiv.Perm (Fin 3 × Fin 1)) r' = 0 := fun r' => by
    rw [eval_permSigPoly_one_id rfl rfl]; simp
  refine ⟨fun ⟨Q, hQ⟩ => ?_, ?_⟩
  · have h0 : (plonkAggPoly circ 0 1 0 0 0 Z 0 0 1).eval 1 = 0 := by
      simpa using congrArg (eval (1 : ZMod q)) hQ
    rw [eval_plonkAggPoly] at h0
    have hL0 : (lagrangeZero (n := 1) (1 : ZMod q)).eval 1 = 1 := by
      simpa [subgroupNodes] using eval_lagrangeZero_zero (n := 1) hω1
    have hZ1 : Z.eval 1 = 2 := by simp [Z, hne]
    simp only [circ, hZ1, subgroupInterp_one rfl hω1, hperm, hL0, eval_zero, eval_C,
      Pi.zero_apply, add_zero, zero_add, mul_zero, mul_one, one_mul, sub_self] at h0
    have h10 : (1 : ZMod q) = 0 := by linear_combination h0
    exact one_ne_zero h10
  · refine le_trans ?_
      ((toOuterMeasure_uniformOfFintype_not_mem_list_le [(1 : ZMod q)] Fintype.card_pos).trans
        (MeasureTheory.measure_mono fun ζ hζ => ?_))
    · simp [ZMod.card]
    · have hζ' : ζ ≠ 1 := by simpa using hζ
      have hZζ : Z.eval ζ = 1 := by
        simp only [Z, eval_sub, eval_ofNat, eval_pow, eval_X, eval_one,
          ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hζ')]
        ring
      rw [Set.mem_ofPred_eq, plonkPIOPVerify_eq_true_iff, eval_plonkAggPoly]
      simp [circ, subgroupInterp_one rfl hω1, hperm, hZζ]

/-- **Short-SRS (`SRSDegreeBounded` dropped) KZG cheating strategy (`tSrs = 2 < 3` on `n = 1`):**
`noncomputable` unbounded strategy recovering ideal trapdoor `τ` from `srs.g0Pow 1` via
`Classical.choose` on `P.G₀.smul_generator_surjective` (not an efficient attacker), committing
honestly to `tStrat = X^3` (which truncates to `0` under a degree-`2` SRS), and setting
`evalT = (1 + α * Δ) * (ζ - 1)⁻¹` where `Δ` is the `n = 1, ω = 1, σ = 1` permutation polynomial
difference `(β * (k 0 * ζ) + γ) * (β * (k 1 * ζ) + γ) * (β * (k 2 * ζ) + γ) -`
`(β * k 0 + γ) * (β * k 1 + γ) * (β * k 2 + γ)` while forging `πζ` against the truncated
commitment. -/
noncomputable def plonkKZGSrsShortStrategy {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {n tSrs : ℕ} (ht : 1 ≤ tSrs) (srs : KZGSRS P desc tSrs)
    (k : Fin 3 → ZMod (P.G₀.order desc)) : PlonkKZGStrategy P desc n where
  a := 0
  b := 0
  c := 0
  zStrat _ _ := C 1
  tStrat _ _ _ := X ^ 3
  pf ch r :=
    let τ := Classical.choose (P.G₀.smul_generator_surjective desc (srs.g0Pow ⟨1, by omega⟩))
    let evalT := if ch.ζ = 1 then 0 else (1 + ch.α * permPDiff k ch) * (ch.ζ - 1)⁻¹
    { comA := 0
      comB := 0
      comC := 0
      comZ := P.G₀.generator desc
      comT := 0
      evalA := 0
      evalB := 0
      evalC := 0
      evalZ := 1
      evalT := evalT
      evalQL := 0
      evalQR := 0
      evalQM := 0
      evalQO := 0
      evalQC := 1
      evalSσ := k
      evalZω := 1
      πζ := if ch.ζ = 1 ∨ τ = ch.ζ then 0 else
        (-(r 4 * evalT * (τ - ch.ζ)⁻¹)) • P.G₀.generator desc
      πZω := 0 }

private theorem choose_srs_tau_eq {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}
    (hd : 1 ≤ d) (τ : ZMod (P.G₀.order desc)) :
    Classical.choose (P.G₀.smul_generator_surjective desc
      ((KZGSRS.setup P desc d τ).g0Pow ⟨1, by omega⟩)) = τ :=
  P.G₀.smul_generator_injective desc <|
    (Classical.choose_spec (P.G₀.smul_generator_surjective desc
      ((KZGSRS.setup P desc d τ).g0Pow ⟨1, by omega⟩))).trans (by simp [KZGSRS.setup])

/-- `plonkKZGSrsShortStrategy` satisfies `st.toPIOPStrategy.WithinDegree`, `FaithfulCommitments`,
and `CommitBeforeBatch`, while violating `SRSDegreeBounded tSrs`, whenever `1 ≤ n`, `1 ≤ tSrs`,
and `tSrs ≤ 2`. -/
theorem plonkKZGSrsShortStrategy_valid {P : PairingGroupFamily} {desc : P.G₀.Desc} {n tSrs : ℕ}
    (hn : 1 ≤ n) (ht1 : 1 ≤ tSrs) (ht2 : tSrs ≤ 2) (τ : ZMod (P.G₀.order desc))
    (k : Fin 3 → ZMod (P.G₀.order desc)) :
    let srs := KZGSRS.setup P desc tSrs τ
    let st : PlonkKZGStrategy P desc n := plonkKZGSrsShortStrategy ht1 srs k
    st.toPIOPStrategy.WithinDegree ∧ ¬ st.SRSDegreeBounded tSrs ∧
      st.FaithfulCommitments srs ∧ st.CommitBeforeBatch := by
  intro srs st
  have _ : Fact (Nat.Prime (P.G₀.order desc)) := ⟨P.G₀.prime_order desc⟩
  have hX3 : kzgCommit srs ((X : (ZMod (P.G₀.order desc))[X]) ^ 3) = 0 := by
    simp only [kzgCommit]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : i.val ≠ 3 := by omega
    simp [coeff_X_pow, hi]
  rw [PlonkPIOPStrategy.WithinDegree, PlonkKZGStrategy.SRSDegreeBounded,
    PlonkKZGStrategy.FaithfulCommitments, PlonkKZGStrategy.CommitBeforeBatch]
  refine ⟨⟨by simp [st, plonkKZGSrsShortStrategy, PlonkKZGStrategy.toPIOPStrategy],
      by simp [st, plonkKZGSrsShortStrategy, PlonkKZGStrategy.toPIOPStrategy],
      by simp [st, plonkKZGSrsShortStrategy, PlonkKZGStrategy.toPIOPStrategy],
      fun _ _ => by simp [st, plonkKZGSrsShortStrategy, PlonkKZGStrategy.toPIOPStrategy],
      fun _ _ _ => by
        dsimp [st, plonkKZGSrsShortStrategy, PlonkKZGStrategy.toPIOPStrategy]
        exact (natDegree_X_pow_le 3).trans (by omega)⟩,
    fun h => by
      have h3 := h.2.2.2.2 0 0 0
      dsimp [st, plonkKZGSrsShortStrategy] at h3
      rw [natDegree_X_pow] at h3
      omega,
    fun _ _ => ⟨by simp [st, plonkKZGSrsShortStrategy, kzgCommit_zero],
      by simp [st, plonkKZGSrsShortStrategy, kzgCommit_zero],
      by simp [st, plonkKZGSrsShortStrategy, kzgCommit_zero],
      by simpa [st, plonkKZGSrsShortStrategy, srs, KZGSRS.setup] using
        (kzgCommit_C srs (1 : ZMod (P.G₀.order desc))).symm,
      by simp [st, plonkKZGSrsShortStrategy, hX3]⟩,
    fun _ _ => rfl⟩

private theorem plonkKZGPolys_C1_ne {F : Type*} [Field F] {n : ℕ} (hn : n = 1)
    (k : Fin 3 → F) (tPoly : F[X]) {i : Fin 13} (hi : i ≠ 4) :
    plonkKZGPolys (⟨0, 0, 0, 0, fun _ => 1, 1⟩ : PlonkCircuit F n) k 1 0 0 0 (C 1) tPoly i =
      if i = 3 ∨ i = 9 then C 1 else if i = 10 then C (k 0) else if i = 11 then C (k 1) else
        if i = 12 then C (k 2) else 0 := by
  have hω1 : IsPrimitiveRoot (1 : F) n := by rw [hn]; exact IsPrimitiveRoot.one
  fin_cases i <;> first
    | exact absurd rfl hi
    | simp [plonkKZGPolys, subgroupInterp_one hn hω1, eval_permSigPoly_one_id hn rfl]

private theorem plonkKZGComms_C1 {P : PairingGroupFamily} {desc : P.G₀.Desc} {n tSrs : ℕ}
    (hn : n = 1) (τ : ZMod (P.G₀.order desc)) (k : Fin 3 → ZMod (P.G₀.order desc))
    {pf : PlonkKZGProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)}
    (hA : pf.comA = 0) (hB : pf.comB = 0) (hC : pf.comC = 0)
    (hZ : pf.comZ = P.G₀.generator desc) (hT : pf.comT = 0) (i : Fin 13) :
    let srs := KZGSRS.setup P desc tSrs τ
    plonkKZGComms (plonkKZGPreprocess srs
        (⟨0, 0, 0, 0, fun _ => 1, 1⟩ : PlonkCircuit _ n) k 1) pf i =
      (if i = 3 ∨ i = 9 then 1 else if i = 10 then k 0 else if i = 11 then k 1 else
        if i = 12 then k 2 else 0) • P.G₀.generator desc := by
  intro srs
  have hω1 : IsPrimitiveRoot (1 : ZMod (P.G₀.order desc)) n := by rw [hn]; exact IsPrimitiveRoot.one
  have h1 : kzgCommit srs (1 : Polynomial (ZMod (P.G₀.order desc))) = P.G₀.generator desc := by
    simpa [srs, KZGSRS.setup] using kzgCommit_C srs (1 : ZMod (P.G₀.order desc))
  have hk : ∀ j : Fin 3, kzgCommit srs (C (k j)) = k j • P.G₀.generator desc := fun j => by
    simpa [srs, KZGSRS.setup] using kzgCommit_C srs (k j)
  fin_cases i <;> simp [plonkKZGComms, plonkKZGPreprocess, hA, hB, hC, hZ, hT,
    subgroupInterp_one hn hω1, eval_permSigPoly_one_id hn rfl, kzgCommit_zero, h1, hk]

private theorem plonkKZGSrsShort_verify {P : PairingGroupFamily} {desc : P.G₀.Desc} {n tSrs : ℕ}
    (hn : n = 1) (ht1 : 1 ≤ tSrs) (τ : ZMod (P.G₀.order desc))
    (k : Fin 3 → ZMod (P.G₀.order desc))
    {ch : GrandProdChallenges (ZMod (P.G₀.order desc))} (hζ1 : ch.ζ ≠ 1) (hζτ : ch.ζ ≠ τ)
    (r : Fin 13 → ZMod (P.G₀.order desc)) :
    let _ : NeZero n := ⟨by omega⟩
    let srs := KZGSRS.setup P desc tSrs τ
    let circ : PlonkCircuit (ZMod (P.G₀.order desc)) n := ⟨0, 0, 0, 0, fun _ => 1, 1⟩
    plonkKZGVerify n srs k 1 (plonkKZGPreprocess srs circ k 1)
      ((plonkKZGSrsShortStrategy (n := n) ht1 srs k).pf ch r) ch r = true := by
  intro _ srs circ
  have _ : Fact (Nat.Prime (P.G₀.order desc)) := ⟨P.G₀.prime_order desc⟩
  have hτeq := choose_srs_tau_eq (P := P) (desc := desc) ht1 τ
  have hcomm : ∀ i, plonkKZGComms (plonkKZGPreprocess srs circ k 1)
      ((plonkKZGSrsShortStrategy (n := n) ht1 srs k).pf ch r) i = _ :=
    fun i => plonkKZGComms_C1 (tSrs := tSrs) hn τ k rfl rfl rfl rfl rfl i
  rw [plonkKZGVerify_eq_true_iff]
  refine ⟨?_, ?_, by simp [kzgVerifySingle_eq_true_iff, plonkKZGSrsShortStrategy]⟩
  · simp only [plonkKZGEvalCheck, plonkKZGSrsShortStrategy, hn, pow_one, hζ1, ↓reduceIte,
      mul_zero, zero_add, add_zero, sub_self, sq, one_mul, decide_eq_true_eq]
    rw [mul_assoc _ (ch.ζ - 1)⁻¹ (ch.ζ - 1), inv_mul_cancel₀ (sub_ne_zero.mpr hζ1), mul_one]
  · rw [kzgVerifySingle_eq_true_iff, Finset.sum_smul, ← Finset.sum_sub_distrib]
    simp_rw [← smul_smul, ← smul_sub, hcomm]
    rw [Finset.sum_eq_single (4 : Fin 13) (fun i _ hi => by fin_cases i <;>
      first | exact absurd rfl hi | simp [plonkKZGEvals, plonkKZGSrsShortStrategy]) (by simp)]
    conv_lhs => simp only [Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, zero_smul, plonkKZGEvals,
      plonkKZGSrsShortStrategy, map_one, mul_ite, mul_zero, ite_mul, zero_mul, neg_smul, ite_smul,
      hζ1, false_or, zero_sub, smul_neg, smul_smul, map_neg, map_smul, LinearMap.neg_apply,
      LinearMap.smul_apply]
    simp only [plonkKZGSrsShortStrategy, hζ1]
    rw [hτeq]
    simp only [hζτ.symm, or_self, ↓reduceIte, srs, KZGSRS.setup, ← sub_smul]
    conv_lhs => rw [← one_smul (ZMod (P.G₀.order desc)) (P.G₀.generator desc),
      ← one_smul (ZMod (P.G₀.order desc)) (P.G₁.generator desc)]
    rw [P.pair_smul_generator_smul_generator, P.pair_smul_generator_smul_generator, one_mul,
      one_smul, neg_mul, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hζτ.symm), mul_one, neg_smul]

private theorem plonkKZGSrsShort_no_extract {P : PairingGroupFamily} {desc : P.G₀.Desc} {n tSrs : ℕ}
    (hn : n = 1) (ht2 : tSrs = 2) (τ : ZMod (P.G₀.order desc)) (hτ0 : τ ≠ 0)
    (k : Fin 3 → ZMod (P.G₀.order desc))
    {ch : GrandProdChallenges (ZMod (P.G₀.order desc))} (hζ1 : ch.ζ ≠ 1) (hζτ : ch.ζ ≠ τ)
    (r : Fin 13 → ZMod (P.G₀.order desc)) :
    let srs := KZGSRS.setup P desc tSrs τ
    let circ : PlonkCircuit (ZMod (P.G₀.order desc)) n := ⟨0, 0, 0, 0, fun _ => 1, 1⟩
    let st : PlonkKZGStrategy P desc n := plonkKZGSrsShortStrategy (by omega : 1 ≤ tSrs) srs k
    ¬ plonkKZGExtractOk τ srs circ k 1 st ch r := by
  intro srs circ st ⟨z, w, hext, _, hw, _⟩
  have _ : Fact (Nat.Prime (P.G₀.order desc)) := ⟨P.G₀.prime_order desc⟩
  have hτeq := choose_srs_tau_eq (P := P) (desc := desc) (by omega : 1 ≤ tSrs) τ
  simp only [plonkKZGExtract, show (st.pf ch r).evalZω = (st.zStrat ch.β ch.γ).eval (1 * ch.ζ) by
    simp [st, plonkKZGSrsShortStrategy], ne_eq, not_true_eq_false, ↓reduceIte] at hext
  split_ifs at hext with hne
  simp only [Option.some.injEq, Prod.mk.injEq] at hext
  rcases hext with ⟨rfl, rfl⟩
  let p3 : (ZMod (P.G₀.order desc))[X] := X ^ 3
  let polys := plonkKZGPolys circ k 1 st.a st.b st.c
    (st.zStrat ch.β ch.γ) (st.tStrat ch.β ch.γ ch.α)
  let comb := ∑ i : Fin 13, r i • polys i
  let eT := (1 + ch.α * permPDiff k ch) * (ch.ζ - 1)⁻¹
  have hpoly : ∀ i ≠ 4, polys i = C (plonkKZGEvals (st.pf ch r) i) := fun i hi => by
    rw [show polys i = _ from plonkKZGPolys_C1_ne hn k _ hi]
    fin_cases i <;> first | exact absurd rfl hi | simp [plonkKZGEvals, st, plonkKZGSrsShortStrategy]
  have hqdeg : (kzgQuotient p3 ch.ζ).natDegree ≤ tSrs := by
    rw [kzgQuotient, ← Polynomial.divByMonic_eq_div _ (monic_X_sub_C ch.ζ),
      Polynomial.natDegree_divByMonic _ (monic_X_sub_C ch.ζ), natDegree_sub_C,
      natDegree_X_sub_C, show p3.natDegree = 3 from natDegree_X_pow 3]
    omega
  have hopen : (kzgOpenSingle srs comb ch.ζ).proof =
      (r 4 * (kzgQuotient p3 ch.ζ).eval τ) • P.G₀.generator desc := by
    rw [kzgOpenSingle_sum_smul_proof, Finset.sum_eq_single 4 (fun i _ hi => by
      simp [hpoly i hi, kzgOpenSingle, kzgQuotient, kzgCommit_zero]) (by simp)]
    simpa [kzgOpenSingle, polys, plonkKZGPolys, st, plonkKZGSrsShortStrategy, smul_smul] using
      congrArg (r 4 • ·) (kzgCommit_setup (P := P) (desc := desc) (d := tSrs) (τ := τ) hqdeg)
  have hdiff : comb.eval ch.ζ - ∑ i, r i * plonkKZGEvals (st.pf ch r) i =
      r 4 * (ch.ζ ^ 3 - eT) := by
    rw [Polynomial.eval_finsetSum, ← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_single 4 (fun i _ hi => by simp [hpoly i hi]) (by simp)).trans ?_
    simp [polys, plonkKZGPolys, plonkKZGEvals, st, plonkKZGSrsShortStrategy, hζ1, mul_sub, eT,
      permPDiff, Polynomial.eval_smul]
  have hne_d : comb.eval ch.ζ - ∑ i, r i * plonkKZGEvals (st.pf ch r) i ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hne)
  have hpi : (st.pf ch r).πζ = (-(r 4 * eT * (τ - ch.ζ)⁻¹)) • P.G₀.generator desc := by
    simp only [st, plonkKZGSrsShortStrategy, hτeq, hζ1, hζτ.symm, or_self, ↓reduceIte]
    rfl
  rw [kzgExtractTrapdoor, hopen, hpi] at hw
  simp only [smul_smul, ← sub_smul] at hw
  replace hw := P.G₀.smul_generator_injective desc hw
  have hq3 : (τ - ch.ζ) * (kzgQuotient p3 ch.ζ).eval τ = τ ^ 3 - ch.ζ ^ 3 := by
    simpa [p3, mul_comm] using congrArg (eval τ) (kzgQuotient_mul_X_sub_C p3 ch.ζ)
  field_simp [hne_d, sub_ne_zero.mpr hζτ.symm] at hw
  exact pow_ne_zero 3 hτ0 ((mul_eq_zero.mp (show r 4 * τ ^ 3 = 0 by
    linear_combination -hw - hdiff - r 4 * hq3)).resolve_left fun hr0 =>
    hne_d (by rw [hdiff, hr0, zero_mul]))

/-- **SRS-degree sharpness (`SRSDegreeBounded`):** when `tSrs m₀ = 2 < 3` on `N m₀ = 1` with
`setup m₀ = PMF.pure desc₀` (so `N m₀ ≤ tSrs m₀` holds), `plonkKZGSrsShortStrategy` satisfies
`st.toPIOPStrategy.WithinDegree`, `FaithfulCommitments`, and `CommitBeforeBatch` while violating
`SRSDegreeBounded 2`, and wins `plonkKZGEscapeGame` with probability at least
`((q - 1) * (q - 2) : ℕ) / q ^ 2` (exceeding `(3 * 1 + 4 * 2 + 3) / q = 14 / q` for every prime
`q ≥ 17`), refuting `succWithin_plonkKZGEscapeGame` when `SRSDegreeBounded` is dropped. -/
theorem not_succWithin_plonkKZGEscapeGame_of_srsShort {P : PairingGroupFamily}
    {Resource : Type*} (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    (Within : ℕ → Resource → PlonkKZGProver P tSrs N → Prop)
    (ε : ℕ → Resource → ℝ≥0) {m₀ : ℕ} {r₀ : Resource} (desc₀ : P.G₀.Desc)
    (prover : PlonkKZGProver P tSrs N) (hsetup : setup m₀ = PMF.pure desc₀)
    (ht₀ : tSrs m₀ = 2) (hN₀ : N m₀ = 1) (hω₀ : ω m₀ desc₀ = 1)
    (hC₀ : C m₀ desc₀ = ⟨0, 0, 0, 0, fun _ => 1, 1⟩)
    (hP : ∀ τ : ZMod (P.G₀.order desc₀),
      let srs := KZGSRS.setup P desc₀ (tSrs m₀) τ
      prover.prove m₀ desc₀ srs =
        PMF.pure (plonkKZGSrsShortStrategy (by omega : 1 ≤ tSrs m₀) srs (k m₀ desc₀)))
    (hw : Within m₀ r₀ prover)
    (hε : ε m₀ r₀ <
      (((P.G₀.order desc₀ - 1) * (P.G₀.order desc₀ - 2) : ℕ) : ℝ≥0) /
        ((P.G₀.order desc₀ ^ 2 : ℕ) : ℝ≥0)) :
    ¬ Game.SuccWithin (plonkKZGEscapeGame P setup tSrs N C k ω) Within ε := by
  have _ : Fact (Nat.Prime (P.G₀.order desc₀)) := ⟨P.G₀.prime_order desc₀⟩
  let q := P.G₀.order desc₀
  refine not_succWithin_of_apply_ge (pow_ne_zero 2 (P.G₀.prime_order desc₀).ne_zero) hw hε ?_
  unfold plonkKZGEscapeGame
  refine le_trans ?_ (plonkKZGEventGame_pure_desc_ge P setup tSrs N _ prover m₀ desc₀ hsetup
    (fun srs => plonkKZGSrsShortStrategy (by omega : 1 ≤ tSrs m₀) srs (k m₀ desc₀)) hP
    (T_good := {τ : ZMod q | τ ≠ 0}) (p_ch := ((q - 2 : ℕ) : ℝ≥0∞) / q) fun τ hτ => ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (show (((q - 1 : ℕ) : ℝ≥0∞) / q) ≤
        (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {τ : ZMod q | τ ≠ 0} by
      simpa [ZMod.card, q] using toOuterMeasure_uniformOfFintype_not_mem_list_le
        [(0 : ZMod q)] Fintype.card_pos) (zero_le : (0 : ℝ≥0∞) ≤ ((q - 2 : ℕ) : ℝ≥0∞) / q))
    dsimp only [q]
    push_cast
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sq, ENNReal.mul_inv
      (Or.inl (Nat.cast_ne_zero.mpr (P.G₀.prime_order desc₀).ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
    exact le_of_eq (by ring)
  · refine le_trans ?_ (toOuterMeasure_grandProdBatch_ζ_not_mem_le
        [1, τ] (by simpa [ZMod.card] using (Fact.out : Nat.Prime q).two_le) fun ch r hζ => ?_)
    · simp [ZMod.card, q]
    · have hζ' : ch.ζ ≠ 1 ∧ ch.ζ ≠ τ := by simpa using hζ
      simp only [Set.mem_ofPred_eq, decide_eq_true_classical, hω₀, hC₀]
      exact ⟨plonkKZGSrsShort_verify hN₀ (by omega : 1 ≤ tSrs m₀) τ (k m₀ desc₀) hζ'.1 hζ'.2 r,
        fun ⟨hg, _⟩ => by
          simpa [PlonkPIOPStrategy.witness, plonkKZGSrsShortStrategy] using
            hg ⟨0, hN₀.symm ▸ Nat.zero_lt_one⟩,
        plonkKZGSrsShort_no_extract hN₀ ht₀ τ hτ (k m₀ desc₀) hζ'.1 hζ'.2 r⟩

/-- **Large-SRS trapdoor-free KZG cheating strategy (`q - 2 ≤ tSrs` on `n = 1`):** compiles the
Fermat quotient `tStrat β γ α = (X - 1) ^ (q - 2) + C α * plonkPermQuot k β γ` via
`PlonkPIOPStrategy.toKZGStrategy` using only honest `kzgCommit` and `kzgOpenSingle` (no trapdoor
`τ`). -/
@[expose] noncomputable def plonkKZGLargeSrsStrategy {P : PairingGroupFamily}
    {desc : P.G₀.Desc} {n tSrs : ℕ} (srs : KZGSRS P desc tSrs)
    (C : PlonkCircuit (ZMod (P.G₀.order desc)) n) (k : Fin 3 → ZMod (P.G₀.order desc))
    (ω : ZMod (P.G₀.order desc)) : PlonkKZGStrategy P desc n :=
  PlonkPIOPStrategy.toKZGStrategy srs C k ω
    ⟨0, 0, 0, fun _ _ => Polynomial.C 1,
      fun β γ α => (X - 1) ^ (P.G₀.order desc - 2) + Polynomial.C α * plonkPermQuot k β γ⟩

/-- `plonkKZGLargeSrsStrategy` satisfies `SRSDegreeBounded tSrs`, `FaithfulCommitments srs`, and
`CommitBeforeBatch` whenever `2 ≤ tSrs` and `P.G₀.order desc - 2 ≤ tSrs`. -/
theorem plonkKZGLargeSrsStrategy_valid {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {n tSrs : ℕ} (ht2 : 2 ≤ tSrs) (htq : P.G₀.order desc - 2 ≤ tSrs)
    (srs : KZGSRS P desc tSrs) (C : PlonkCircuit (ZMod (P.G₀.order desc)) n)
    (k : Fin 3 → ZMod (P.G₀.order desc)) (ω : ZMod (P.G₀.order desc)) :
    let st := plonkKZGLargeSrsStrategy srs C k ω
    st.SRSDegreeBounded tSrs ∧ st.FaithfulCommitments srs ∧ st.CommitBeforeBatch := by
  intro st
  refine ⟨⟨by simp [st, plonkKZGLargeSrsStrategy, PlonkPIOPStrategy.toKZGStrategy],
      by simp [st, plonkKZGLargeSrsStrategy, PlonkPIOPStrategy.toKZGStrategy],
      by simp [st, plonkKZGLargeSrsStrategy, PlonkPIOPStrategy.toKZGStrategy],
      fun _ _ => by simp [st, plonkKZGLargeSrsStrategy, PlonkPIOPStrategy.toKZGStrategy],
      fun β γ α => (natDegree_add_le _ _).trans (max_le ?_ ?_)⟩,
    fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  · refine (natDegree_pow_le.trans ?_).trans htq
    have hx1 : (X - (1 : (ZMod (P.G₀.order desc))[X])).natDegree ≤ 1 := by
      rw [← C_1]
      exact natDegree_X_sub_C_le 1
    exact (Nat.mul_le_mul_left _ hx1).trans (by omega)
  · exact ((natDegree_C_mul_le _ _).trans (natDegree_plonkPermQuot_le k β γ)).trans ht2

/-- **Large-SRS / `PolynomiallyBounded tSrs` sharpness (`q - 2 ≤ tSrs` on `n = 1`):** when
`N m₀ = 1`, `2 ≤ tSrs m₀`, and `P.G₀.order desc₀ - 2 ≤ tSrs m₀`, `plonkKZGLargeSrsStrategy`
satisfies `SRSDegreeBounded (tSrs m₀)`, `FaithfulCommitments`, and `CommitBeforeBatch` without
using `τ`, yet wins `plonkKZGEscapeGame` at every `ch.ζ ≠ 1` (probability at least `(q - 1) / q`,
exceeding `(7 * 1 + 3) / q` for every prime `q ≥ 13` and approaching `1` when `tSrs` is not
polynomially bounded). -/
theorem not_succWithin_plonkKZGEscapeGame_of_largeSrs {P : PairingGroupFamily}
    {Resource : Type*} (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    (Within : ℕ → Resource → PlonkKZGProver P tSrs N → Prop)
    (ε : ℕ → Resource → ℝ≥0) {m₀ : ℕ} {r₀ : Resource} (desc₀ : P.G₀.Desc)
    (prover : PlonkKZGProver P tSrs N) (hsetup : setup m₀ = PMF.pure desc₀)
    (ht2 : 2 ≤ tSrs m₀) (htq : P.G₀.order desc₀ - 2 ≤ tSrs m₀)
    (hN₀ : N m₀ = 1) (hω₀ : ω m₀ desc₀ = 1)
    (hC₀ : C m₀ desc₀ = ⟨0, 0, 0, 0, fun _ => 1, 1⟩)
    (hP : ∀ τ : ZMod (P.G₀.order desc₀),
      let srs := KZGSRS.setup P desc₀ (tSrs m₀) τ
      prover.prove m₀ desc₀ srs =
        PMF.pure (plonkKZGLargeSrsStrategy srs (C m₀ desc₀) (k m₀ desc₀) (ω m₀ desc₀)))
    (hw : Within m₀ r₀ prover)
    (hε : ε m₀ r₀ <
      ((P.G₀.order desc₀ - 1 : ℕ) : ℝ≥0) / (P.G₀.order desc₀ : ℝ≥0)) :
    ¬ Game.SuccWithin (plonkKZGEscapeGame P setup tSrs N C k ω) Within ε := by
  have _ : Fact (Nat.Prime (P.G₀.order desc₀)) := ⟨P.G₀.prime_order desc₀⟩
  let q := P.G₀.order desc₀
  refine not_succWithin_of_apply_ge (P.G₀.prime_order desc₀).ne_zero hw hε ?_
  unfold plonkKZGEscapeGame
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order desc₀).ne_zero
  refine le_trans ?_ (plonkKZGEventGame_pure_desc_ge P setup tSrs N _ prover m₀ desc₀ hsetup
    (fun srs => plonkKZGLargeSrsStrategy srs (C m₀ desc₀) (k m₀ desc₀) (ω m₀ desc₀)) hP
    (T_good := Set.univ) (p_ch := ((q - 1 : ℕ) : ℝ≥0∞) / q) fun τ _ => ?_)
  · rw [(PMF.uniformOfFintype (ZMod q)).toOuterMeasure_apply]
    simp [q, ENNReal.mul_inv_cancel hq0 (ENNReal.natCast_ne_top _)]
  · refine le_trans ?_ (toOuterMeasure_grandProdBatch_ζ_not_mem_le
        [(1 : ZMod q)] Fintype.card_pos fun ch r hζ => ?_)
    · simp [ZMod.card, q]
    · have hζ1 : ch.ζ ≠ 1 := by simpa using hζ
      obtain ⟨⟨_, _, _, _, ht⟩, _, _⟩ := plonkKZGLargeSrsStrategy_valid ht2 htq
        (KZGSRS.setup P desc₀ (tSrs m₀) τ) (C m₀ desc₀) (k m₀ desc₀) (ω m₀ desc₀)
      have ht' : ((X - 1 : (ZMod q)[X]) ^ (q - 2) +
          Polynomial.C ch.α * plonkPermQuot (k m₀ desc₀) ch.β ch.γ).natDegree ≤ tSrs m₀ :=
        ht ch.β ch.γ ch.α
      simp only [decide_eq_true_classical]
      refine ⟨?_, fun ⟨hg, _⟩ => ?_, fun ⟨z, w, hext, _⟩ => ?_⟩
      · change plonkKZGVerify (N m₀) (KZGSRS.setup P desc₀ (tSrs m₀) τ) (k m₀ desc₀)
          (ω m₀ desc₀) (plonkKZGPreprocess (KZGSRS.setup P desc₀ (tSrs m₀) τ) (C m₀ desc₀)
            (k m₀ desc₀) (ω m₀ desc₀))
          (plonkKZGProofOfPolys (KZGSRS.setup P desc₀ (tSrs m₀) τ) (C m₀ desc₀) (k m₀ desc₀)
            (ω m₀ desc₀) 0 0 0 (Polynomial.C 1)
            ((X - 1) ^ (q - 2) + Polynomial.C ch.α * plonkPermQuot (k m₀ desc₀) ch.β ch.γ)
            ch r) ch r = true
        rw [plonkKZGVerify_proofOfPolys (by omega) τ (C m₀ desc₀) (k m₀ desc₀) (ω m₀ desc₀)
          (by simp) (by simp) (by simp) (by simp) ht' ch r]
        exact plonkPIOPVerify_fermatQuot hN₀ hC₀ (k m₀ desc₀) hω₀ hζ1
      · have h0 := hg ⟨0, hN₀.symm ▸ Nat.zero_lt_one⟩
        simp [hC₀, PlonkPIOPStrategy.witness, plonkKZGLargeSrsStrategy,
          PlonkPIOPStrategy.toKZGStrategy] at h0
      · simp [plonkKZGLargeSrsStrategy, PlonkPIOPStrategy.toKZGStrategy,
          plonkKZGExtract_proofOfPolys] at hext

/-- **Adaptive pre-batching cheating strategy (`CommitBeforeBatch` dropped):** chooses circuit
`qC = 1` on `n = 1` with `a = b = c = 0, Z = C 1, t = 0`, forges `evalQC = 0` and
`evalT = α * Δ * (ζ - 1)⁻¹` where `Δ` is the `n = 1, ω = 1, σ = 1` permutation polynomial
difference `(β * (k 0 * ζ) + γ) * (β * (k 1 * ζ) + γ) * (β * (k 2 * ζ) + γ) -`
`(β * k 0 + γ) * (β * k 1 + γ) * (β * k 2 + γ)`, and compensates in
`evalQL := (r 5)⁻¹ * (r 9 - r 4 * evalT)` after seeing `r` (killed by `evalA = 0`). -/
noncomputable def plonkKZGAdaptiveStrategy {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {n : ℕ} (k : Fin 3 → ZMod (P.G₀.order desc)) : PlonkKZGStrategy P desc n where
  a := 0
  b := 0
  c := 0
  zStrat _ _ := C 1
  tStrat _ _ _ := 0
  pf ch r :=
    let evalT := if ch.ζ = 1 then 0 else (ch.α * permPDiff k ch) * (ch.ζ - 1)⁻¹
    { comA := 0
      comB := 0
      comC := 0
      comZ := P.G₀.generator desc
      comT := 0
      evalA := 0
      evalB := 0
      evalC := 0
      evalZ := 1
      evalT := evalT
      evalQL := if r 5 = 0 then 0 else (r 5)⁻¹ * (r 9 - r 4 * evalT)
      evalQR := 0
      evalQM := 0
      evalQO := 0
      evalQC := 0
      evalSσ := k
      evalZω := 1
      πζ := 0
      πZω := 0 }

/-- `plonkKZGAdaptiveStrategy` satisfies `SRSDegreeBounded tSrs` and `FaithfulCommitments` for
every `n : ℕ` and every `tSrs : ℕ`. -/
theorem plonkKZGAdaptiveStrategy_valid {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {n tSrs : ℕ} (τ : ZMod (P.G₀.order desc)) (k : Fin 3 → ZMod (P.G₀.order desc)) :
    let srs := KZGSRS.setup P desc tSrs τ
    let st : PlonkKZGStrategy P desc n := plonkKZGAdaptiveStrategy k
    st.SRSDegreeBounded tSrs ∧ st.FaithfulCommitments srs := by
  intro srs st
  rw [PlonkKZGStrategy.SRSDegreeBounded, PlonkKZGStrategy.FaithfulCommitments]
  exact ⟨⟨by simp [st, plonkKZGAdaptiveStrategy],
      by simp [st, plonkKZGAdaptiveStrategy],
      by simp [st, plonkKZGAdaptiveStrategy],
      fun _ _ => by simp [st, plonkKZGAdaptiveStrategy],
      fun _ _ _ => by simp [st, plonkKZGAdaptiveStrategy]⟩,
    fun _ _ => ⟨by simp [st, plonkKZGAdaptiveStrategy, kzgCommit_zero],
      by simp [st, plonkKZGAdaptiveStrategy, kzgCommit_zero],
      by simp [st, plonkKZGAdaptiveStrategy, kzgCommit_zero],
      by simpa [st, plonkKZGAdaptiveStrategy, srs, KZGSRS.setup] using
        (kzgCommit_C srs (1 : ZMod (P.G₀.order desc))).symm,
      by simp [st, plonkKZGAdaptiveStrategy, kzgCommit_zero]⟩⟩

private theorem plonkKZGAdaptive_batch_verify {P : PairingGroupFamily} {desc : P.G₀.Desc} {n : ℕ}
    (hn : n = 1) (tSrs : ℕ) (τ : ZMod (P.G₀.order desc))
    (k : Fin 3 → ZMod (P.G₀.order desc)) {ch : GrandProdChallenges (ZMod (P.G₀.order desc))}
    (hζ1 : ch.ζ ≠ 1) {r : Fin 13 → ZMod (P.G₀.order desc)} (hr5 : r 5 ≠ 0) :
    let _ : NeZero n := ⟨by omega⟩
    let srs := KZGSRS.setup P desc tSrs τ
    let circ : PlonkCircuit (ZMod (P.G₀.order desc)) n := ⟨0, 0, 0, 0, fun _ => 1, 1⟩
    let st : PlonkKZGStrategy P desc n := plonkKZGAdaptiveStrategy k
    let polys := plonkKZGPolys circ k 1 st.a st.b st.c
      (st.zStrat ch.β ch.γ) (st.tStrat ch.β ch.γ ch.α)
    plonkKZGVerify n srs k 1 (plonkKZGPreprocess srs circ k 1) (st.pf ch r) ch r = true ∧
      ((∃ i : Fin 13, (polys i).eval ch.ζ ≠ plonkKZGEvals (st.pf ch r) i) ∧
        ∑ i : Fin 13, r i * (polys i).eval ch.ζ =
          ∑ i : Fin 13, r i * plonkKZGEvals (st.pf ch r) i) := by
  intro _ srs circ st polys
  have _ : Fact (Nat.Prime (P.G₀.order desc)) := ⟨P.G₀.prime_order desc⟩
  let eT := (ch.α * permPDiff k ch) * (ch.ζ - 1)⁻¹
  have hev : ∑ i : Fin 13, r i * (polys i).eval ch.ζ =
      ∑ i : Fin 13, r i * plonkKZGEvals (st.pf ch r) i := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin 13, r i * (polys i).eval ch.ζ - r i * plonkKZGEvals (st.pf ch r) i =
        (if i = 4 then -(r 4 * eT) else 0) + (if i = 5 then -(r 9 - r 4 * eT) else 0) +
          (if i = 9 then r 9 else 0) := fun i => by
      by_cases hi4 : i = 4
      · subst hi4
        simp [polys, plonkKZGPolys, st, plonkKZGAdaptiveStrategy, plonkKZGEvals, hζ1, eT, permPDiff]
      · rw [show polys i = _ from plonkKZGPolys_C1_ne hn k _ hi4]
        fin_cases i <;> first
          | exact absurd rfl hi4
          | simp [plonkKZGEvals, st, plonkKZGAdaptiveStrategy, hr5, hζ1, eT, permPDiff]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  refine ⟨?_, ⟨9, by
      dsimp only [circ, polys, st, plonkKZGAdaptiveStrategy]
      rw [plonkKZGPolys_C1_ne hn k _ (by decide : (9 : Fin 13) ≠ 4)]
      simp [plonkKZGEvals]⟩, hev⟩
  rw [plonkKZGVerify_eq_true_iff]
  refine ⟨?_, ?_, by simp [kzgVerifySingle_eq_true_iff, st, plonkKZGAdaptiveStrategy]⟩
  · simp only [plonkKZGEvalCheck, st, plonkKZGAdaptiveStrategy, hn, pow_one, hζ1, ↓reduceIte,
      mul_zero, zero_add, add_zero, sub_self, decide_eq_true_eq]
    rw [mul_assoc _ (ch.ζ - 1)⁻¹ (ch.ζ - 1), inv_mul_cancel₀ (sub_ne_zero.mpr hζ1), mul_one]
    ring
  · have hcomms : ∀ i : Fin 13, plonkKZGComms (plonkKZGPreprocess srs circ k 1) (st.pf ch r) i =
        (polys i).eval ch.ζ • P.G₀.generator desc := fun i => by
      dsimp only [circ]
      rw [plonkKZGComms_C1 hn τ k (pf := st.pf ch r) rfl rfl rfl rfl rfl]
      by_cases hi4 : i = 4
      · subst hi4; simp [polys, plonkKZGPolys, st, plonkKZGAdaptiveStrategy]
      · rw [show polys i = _ from plonkKZGPolys_C1_ne hn k _ hi4]
        fin_cases i <;> first | exact absurd rfl hi4 | simp
    rw [kzgVerifySingle_eq_true_iff]
    simp_rw [hcomms, smul_smul, ← Finset.sum_smul, hev, sub_self, map_zero, LinearMap.zero_apply]
    simp [st, plonkKZGAdaptiveStrategy]

private theorem plonkKZGAdaptive_r5_ge {P : PairingGroupFamily}
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (pred : ∀ (m : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc) → KZGSRS P desc (tSrs m) →
      PlonkKZGStrategy P desc (N m) → GrandProdChallenges (ZMod (P.G₀.order desc)) →
      (Fin 13 → ZMod (P.G₀.order desc)) → Bool)
    (prover : PlonkKZGProver P tSrs N) (m₀ : ℕ) (desc₀ : P.G₀.Desc)
    (hsetup : setup m₀ = PMF.pure desc₀)
    (strat : KZGSRS P desc₀ (tSrs m₀) → PlonkKZGStrategy P desc₀ (N m₀))
    (hP : ∀ τ : ZMod (P.G₀.order desc₀),
      let srs := KZGSRS.setup P desc₀ (tSrs m₀) τ
      prover.prove m₀ desc₀ srs = PMF.pure (strat srs))
    (hgood : ∀ τ ch (r : Fin 13 → ZMod (P.G₀.order desc₀)), ch.ζ ≠ 1 → r 5 ≠ 0 →
      pred m₀ desc₀ τ (KZGSRS.setup P desc₀ (tSrs m₀) τ)
        (strat (KZGSRS.setup P desc₀ (tSrs m₀) τ)) ch r = true) :
    (((P.G₀.order desc₀ - 1) ^ 2 : ℕ) : ℝ≥0∞) / ((P.G₀.order desc₀ ^ 2 : ℕ) : ℝ≥0∞) ≤
      (plonkKZGEventGame P setup tSrs N pred prover m₀) true := by
  classical
  have _ : Fact (Nat.Prime (P.G₀.order desc₀)) := ⟨P.G₀.prime_order desc₀⟩
  let q := P.G₀.order desc₀
  have hge := plonkKZGEventGame_pure_desc_ge P setup tSrs N pred prover m₀ desc₀ hsetup strat hP
    (T_good := Set.univ) (p_ch := ((q - 1 : ℕ) : ℝ≥0∞) ^ 2 / (q : ℝ≥0∞) ^ 2) fun τ _ => ?_
  · simp only [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe, one_mul] at hge
    simpa [q] using hge
  · let e : GrandProdChallenges (ZMod q) × (Fin 13 → ZMod q) ≃
        (ZMod q × ZMod q) × ((ZMod q × ZMod q × ZMod q) × ({i : Fin 13 // i ≠ 5} → ZMod q)) :=
      ⟨fun (ch, r) => ((ch.ζ, r 5), ((ch.β, ch.γ, ch.α), fun i => r i.val)),
        fun ((ζ, v), ((β, γ, α), r')) =>
          (⟨β, γ, α, ζ⟩, fun i => if h : i = 5 then v else r' ⟨i, h⟩),
        fun (⟨_, _, _, _⟩, r) => Prod.ext rfl (funext fun i => by by_cases h : i = 5 <;> simp [h]),
        fun ((_, _), ((_, _, _), r')) =>
          Prod.ext (by simp) (Prod.ext rfl (funext fun i => by simp [i.property]))⟩
    have hsub : {x : GrandProdChallenges (ZMod q) × (Fin 13 → ZMod q) |
          (e x).1.1 ≠ 1 ∧ (e x).1.2 ≠ 0} ⊆
        {x | pred m₀ desc₀ τ (KZGSRS.setup P desc₀ (tSrs m₀) τ)
          (strat (KZGSRS.setup P desc₀ (tSrs m₀) τ)) x.1 x.2 = true} :=
      fun (ch, r) ⟨hζ1, hr5⟩ => hgood τ ch r hζ1 hr5
    refine le_trans ?_ (MeasureTheory.measure_mono hsub)
    rw [PMF.toOuterMeasure_uniformOfFintype_fst e (fun p => p.1 ≠ 1 ∧ p.2 ≠ 0),
      PMF.toOuterMeasure_uniformOfFintype, Fintype.card_prod, ZMod.card, ← div_eq_mul_inv]
    have hfilt : (Finset.univ.filter fun p : ZMod q × ZMod q =>
        p ∈ {p : ZMod q × ZMod q | p.1 ≠ 1 ∧ p.2 ≠ 0}) =
        ((Finset.univ.erase (1 : ZMod q)) ×ˢ (Finset.univ.erase (0 : ZMod q))) := by
      ext ⟨a, b⟩; simp [and_comm]
    rw [hfilt, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, ← sq, ← sq]
    simpa only [Nat.cast_pow] using (le_rfl : ((q - 1 : ℕ) : ℝ≥0∞) ^ 2 / (q : ℝ≥0∞) ^ 2 ≤
      ((q - 1 : ℕ) : ℝ≥0∞) ^ 2 / (q : ℝ≥0∞) ^ 2)

/-- **Pre-batching commitment sharpness (`CommitBeforeBatch` on `plonkKZGBatchCollGame`):**
adaptive strategies `plonkKZGAdaptiveStrategy` violate `CommitBeforeBatch` and force a batch
collision whenever `ch.ζ ≠ 1` and `r 5 ≠ 0` (with probability at least
`((q - 1) ^ 2 : ℕ) / q ^ 2`, exceeding `1 / q` for every prime `q ≥ 3`). -/
theorem not_succWithin_plonkKZGBatchCollGame_of_adaptive {P : PairingGroupFamily}
    {Resource : Type*} (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    (Within : ℕ → Resource → PlonkKZGProver P tSrs N → Prop)
    (ε : ℕ → Resource → ℝ≥0) {m₀ : ℕ} {r₀ : Resource} (desc₀ : P.G₀.Desc)
    (prover : PlonkKZGProver P tSrs N) (hsetup : setup m₀ = PMF.pure desc₀)
    (hN₀ : N m₀ = 1) (hω₀ : ω m₀ desc₀ = 1)
    (hC₀ : C m₀ desc₀ = ⟨0, 0, 0, 0, fun _ => 1, 1⟩)
    (hP : ∀ τ : ZMod (P.G₀.order desc₀),
      let srs := KZGSRS.setup P desc₀ (tSrs m₀) τ
      prover.prove m₀ desc₀ srs = PMF.pure (plonkKZGAdaptiveStrategy (k m₀ desc₀)))
    (hw : Within m₀ r₀ prover)
    (hε : ε m₀ r₀ <
      (((P.G₀.order desc₀ - 1) ^ 2 : ℕ) : ℝ≥0) / ((P.G₀.order desc₀ ^ 2 : ℕ) : ℝ≥0)) :
    ¬ Game.SuccWithin (plonkKZGBatchCollGame P setup tSrs N C k ω) Within ε := by
  refine not_succWithin_of_apply_ge (pow_ne_zero 2 (P.G₀.prime_order desc₀).ne_zero) hw hε ?_
  unfold plonkKZGBatchCollGame
  refine plonkKZGAdaptive_r5_ge setup tSrs N _ prover m₀ desc₀ hsetup
    (fun _ => plonkKZGAdaptiveStrategy (k m₀ desc₀)) hP fun τ ch r hζ1 hr5 => ?_
  let := Classical.propDecidable
  simp only [hω₀, hC₀, decide_eq_true_eq]
  exact (plonkKZGAdaptive_batch_verify hN₀ (tSrs m₀) τ (k m₀ desc₀) hζ1 hr5).2

/-- **Pre-batching commitment sharpness (`CommitBeforeBatch` on `plonkKZGEscapeGame`):**
`plonkKZGAdaptiveStrategy` satisfies `SRSDegreeBounded` and `FaithfulCommitments` even at
`tSrs = 3`, yet passes `plonkKZGVerify` with `plonkKZGExtract = none` whenever `ch.ζ ≠ 1` and
`r 5 ≠ 0` (with probability at least `((q - 1) ^ 2 : ℕ) / q ^ 2`, exceeding
`(3 * 1 + 4 * 3 + 3) / q = 18 / q` for every prime `q ≥ 23`). -/
theorem not_succWithin_plonkKZGEscapeGame_of_adaptive {P : PairingGroupFamily}
    {Resource : Type*} (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    (Within : ℕ → Resource → PlonkKZGProver P tSrs N → Prop)
    (ε : ℕ → Resource → ℝ≥0) {m₀ : ℕ} {r₀ : Resource} (desc₀ : P.G₀.Desc)
    (prover : PlonkKZGProver P tSrs N) (hsetup : setup m₀ = PMF.pure desc₀)
    (hN₀ : N m₀ = 1) (hω₀ : ω m₀ desc₀ = 1)
    (hC₀ : C m₀ desc₀ = ⟨0, 0, 0, 0, fun _ => 1, 1⟩)
    (hP : ∀ τ : ZMod (P.G₀.order desc₀),
      let srs := KZGSRS.setup P desc₀ (tSrs m₀) τ
      prover.prove m₀ desc₀ srs = PMF.pure (plonkKZGAdaptiveStrategy (k m₀ desc₀)))
    (hw : Within m₀ r₀ prover)
    (hε : ε m₀ r₀ <
      (((P.G₀.order desc₀ - 1) ^ 2 : ℕ) : ℝ≥0) / ((P.G₀.order desc₀ ^ 2 : ℕ) : ℝ≥0)) :
    ¬ Game.SuccWithin (plonkKZGEscapeGame P setup tSrs N C k ω) Within ε := by
  refine not_succWithin_of_apply_ge (pow_ne_zero 2 (P.G₀.prime_order desc₀).ne_zero) hw hε ?_
  unfold plonkKZGEscapeGame
  refine plonkKZGAdaptive_r5_ge setup tSrs N _ prover m₀ desc₀ hsetup
    (fun _ => plonkKZGAdaptiveStrategy (k m₀ desc₀)) hP fun τ ch r hζ1 hr5 => ?_
  have hbv := plonkKZGAdaptive_batch_verify hN₀ (tSrs m₀) τ (k m₀ desc₀) hζ1 hr5
  rw [hω₀, hC₀, decide_eq_true_classical]
  refine ⟨hbv.1, fun ⟨hgate, _⟩ => ?_, fun ⟨z, w, hext, _⟩ => ?_⟩
  · have h0 := hgate ⟨0, hN₀.symm ▸ Nat.zero_lt_one⟩
    simp [PlonkPIOPStrategy.witness, plonkKZGAdaptiveStrategy] at h0
  · rw [plonkKZGExtract] at hext
    let st : PlonkKZGStrategy P desc₀ (N m₀) := plonkKZGAdaptiveStrategy (k m₀ desc₀)
    have hZeq : ¬ (st.pf ch r).evalZω ≠ (st.zStrat ch.β ch.γ).eval (1 * ch.ζ) := by
      simp [st, plonkKZGAdaptiveStrategy]
    have hceq : ¬ (∑ i : Fin 13, r i * plonkKZGEvals (st.pf ch r) i) ≠
        (∑ i : Fin 13, r i • plonkKZGPolys
          (⟨0, 0, 0, 0, fun _ => 1, 1⟩ : PlonkCircuit _ (N m₀)) (k m₀ desc₀) 1
          st.a st.b st.c (st.zStrat ch.β ch.γ) (st.tStrat ch.β ch.γ ch.α) i).eval ch.ζ := by
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]
      exact not_not.mpr hbv.2.2.symm
    dsimp only [st] at hZeq hceq
    dsimp only at hext
    simp only [eq_false hZeq, eq_false hceq, ↓reduceIte] at hext
    cases hext

/-- **Trapdoor-extraction non-vacuity strategy:** `noncomputable` unbounded witness strategy
recovering ideal trapdoor `τ` from `srs.g0Pow 1` via `Classical.choose` on
`P.G₀.smul_generator_surjective` (not an efficient attacker), committing honestly to
`(0, 0, 0, C 1, 0)`, and submitting a forged shifted evaluation `evalZω = 0` with
`πZω = (τ - ζ)⁻¹ • g₀` for `ω = 1` (not satisfying `plonkKZGVerify`, which `plonkKZGExtractGame`
omits), causing `plonkKZGExtractOk` to hold for every `ζ ≠ τ`. -/
noncomputable def plonkKZGExtractWitnessStrategy {P : PairingGroupFamily}
    {desc : P.G₀.Desc} {n tSrs : ℕ} (ht : 1 ≤ tSrs) (srs : KZGSRS P desc tSrs)
    (k : Fin 3 → ZMod (P.G₀.order desc)) : PlonkKZGStrategy P desc n where
  a := 0
  b := 0
  c := 0
  zStrat _ _ := C 1
  tStrat _ _ _ := 0
  pf ch _ :=
    let τ := Classical.choose (P.G₀.smul_generator_surjective desc (srs.g0Pow ⟨1, by omega⟩))
    { comA := 0
      comB := 0
      comC := 0
      comZ := P.G₀.generator desc
      comT := 0
      evalA := 0
      evalB := 0
      evalC := 0
      evalZ := 1
      evalT := 0
      evalQL := 0
      evalQR := 0
      evalQM := 0
      evalQO := 0
      evalQC := 0
      evalSσ := k
      evalZω := 0
      πζ := 0
      πZω := if τ = ch.ζ then 0 else (τ - ch.ζ)⁻¹ • P.G₀.generator desc }

/-- **Non-vacuity of `plonkKZGExtractGame`:** at `ω m₀ desc₀ = 1`, `plonkKZGExtractWitnessStrategy`
triggers `plonkKZGExtractOk` (and thus `plonkKZGExtractGame`, which omits `plonkKZGVerify`)
whenever `ch.ζ ≠ τ`, yielding `Pr[Extract] ≥ (q - 1) / q`. -/
theorem succProbability_plonkKZGExtractGame_ge {P : PairingGroupFamily}
    (setup : ℕ → PMF P.G₀.Desc) (tSrs N : ℕ → ℕ)
    (C : ∀ (m : ℕ) (desc : P.G₀.Desc), PlonkCircuit (ZMod (P.G₀.order desc)) (N m))
    (k : ∀ (_ : ℕ) (desc : P.G₀.Desc), Fin 3 → ZMod (P.G₀.order desc))
    (ω : ∀ (_ : ℕ) (desc : P.G₀.Desc), ZMod (P.G₀.order desc))
    {m₀ : ℕ} (desc₀ : P.G₀.Desc) (prover : PlonkKZGProver P tSrs N)
    (hsetup : setup m₀ = PMF.pure desc₀) (ht₀ : 1 ≤ tSrs m₀) (hω₀ : ω m₀ desc₀ = 1)
    (hP : ∀ τ : ZMod (P.G₀.order desc₀),
      let srs := KZGSRS.setup P desc₀ (tSrs m₀) τ
      prover.prove m₀ desc₀ srs = PMF.pure (plonkKZGExtractWitnessStrategy ht₀ srs (k m₀ desc₀))) :
    ((P.G₀.order desc₀ - 1 : ℕ) : ℝ≥0) / (P.G₀.order desc₀ : ℝ≥0) ≤
      Game.succProbability (plonkKZGExtractGame P setup tSrs N C k ω prover m₀) := by
  have _ : Fact (Nat.Prime (P.G₀.order desc₀)) := ⟨P.G₀.prime_order desc₀⟩
  let q := P.G₀.order desc₀
  have hge : ((q - 1 : ℕ) : ℝ≥0∞) / q ≤
      (plonkKZGExtractGame P setup tSrs N C k ω prover m₀) true := by
    unfold plonkKZGExtractGame
    have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order desc₀).ne_zero
    refine le_trans ?_ (plonkKZGEventGame_pure_desc_ge P setup tSrs N
      (fun m desc τ srs st ch r =>
        let := Classical.propDecidable
        decide (plonkKZGExtractOk τ srs (C m desc) (k m desc) (ω m desc) st ch r))
      prover m₀ desc₀ hsetup
      (fun srs => plonkKZGExtractWitnessStrategy ht₀ srs (k m₀ desc₀)) hP
      (T_good := Set.univ) (p_ch := ((q - 1 : ℕ) : ℝ≥0∞) / q) fun τ _ => ?_)
    · rw [(PMF.uniformOfFintype (ZMod q)).toOuterMeasure_apply]
      simp [q, ENNReal.mul_inv_cancel hq0 (ENNReal.natCast_ne_top _)]
    · refine le_trans ?_ (toOuterMeasure_grandProdBatch_ζ_not_mem_le
          [τ] Fintype.card_pos fun ch r hζτ => ?_)
      · simp [ZMod.card, q]
      · have hζτ' : ch.ζ ≠ τ := by simpa using hζτ
        let srs := KZGSRS.setup P desc₀ (tSrs m₀) τ
        have hopen : (kzgOpenSingle (KZGSRS.setup P desc₀ (tSrs m₀) τ)
            (1 : (ZMod q)[X]) ch.ζ).proof = 0 := by
          simp [kzgOpenSingle, kzgQuotient, kzgCommit_zero]
        rw [Set.mem_ofPred_eq, decide_eq_true_classical, plonkKZGExtractOk, hω₀]
        refine ⟨1 * ch.ζ, (τ - ch.ζ)⁻¹ • P.G₀.generator desc₀, ?_, by simpa using hζτ'.symm,
          by simp, ?_⟩
        · simp [plonkKZGExtract, plonkKZGExtractWitnessStrategy, kzgExtractTrapdoor,
            choose_srs_tau_eq (P := P) (desc := desc₀) ht₀ τ, hζτ'.symm, hopen]
        · rw [show srs.g1Tau - (1 * ch.ζ) • P.G₁.generator desc₀ =
              (τ - ch.ζ) • P.G₁.generator desc₀ by simp [srs, KZGSRS.setup, sub_smul],
            P.pair_smul_generator_smul_generator, inv_mul_cancel₀ (sub_ne_zero.mpr hζτ'.symm),
            one_smul]
  rw [Game.succProbability]
  have hq : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order desc₀).ne_zero
  ennreal_to_nnreal at hge
  exact hge

end SharpnessAndNonVacuity

end Cslib.Crypto.Protocols.Plonk
