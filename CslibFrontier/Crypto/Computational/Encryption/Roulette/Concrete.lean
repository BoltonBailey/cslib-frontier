/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.Roulette
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Bounds and Spin-Recovery Attacks for Internet Roulette

Quantitative winning-probability bounds and deterministic spin-recovery attacks complementing
`CslibFrontier.Crypto.Computational.Encryption.Roulette` ([BonehShoup2023], Section 2.2.4,
Attack Game 2.1, Figure 2.4, Theorem 2.9, pp. 22-24):

* **Explicit winning-probability bounds** (`succProbability_rouletteExperiment_le`,
  `succProbability_rouletteDEMExperiment_le`):
  `Pr[W] ≤ Rouladv[A, E] + 18 / 37`.
* **Deterministic spin-recovery attacks** (`winningRouletteBet`, `rouletteWin_winningRouletteBet`,
  `spinBetAdversary`, `isPPT_spinBetAdversary`,
  `succProbability_rouletteDEMExperiment_spinBetAdversary`,
  `rouletteDEMAdvantage_spinBetAdversary`, `le_advantage_demKeyGame_add_spinBetAdversary`): when a
  deterministic decoder `spinDec n` recovers the `Fin 37` wheel spin from supported ciphertexts,
  `spinBetAdversary spinDec` wins with probability `36 / 37` and advantage `18 / 37`, forcing
  `18 / 37 ≤ SSadv[B, E](n) + 74 / 2 ^ width n` for the Theorem 2.9 DEM reduction `B` (yielding
  concrete refutations via `Game.IndistinguishableWithin.not_of_lt`).

## Model notes

Because `rouletteDEMExperiment` runs on non-oracle adversaries (`ProbComp`), meaningful concrete
`Game.IndistinguishableWithin`/`Game.SuccWithin` refutations use bounded-description machine models
(#5285) rather than query-only or time-without-size `Within` predicates.
-/

public section

namespace Cslib.Crypto.Encryption

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

section ConcreteBoundsAndAttacks

/-- Concrete roulette winning probability is at most `rouletteAdvantage E sampleKey A + 18 / 37`. -/
theorem succProbability_rouletteExperiment_le {K C : Type}
    (E : Cipher K (Fin 37) C) (sampleKey : ProbComp K) (A : C → ProbComp RouletteBet) :
    Game.succProbability (ProbComp.eval (rouletteExperiment E sampleKey A)) ≤
      rouletteAdvantage E sampleKey A + (18 / 37 : ℝ≥0) := by
  have hEq : nnDist (Game.succProbability (ProbComp.eval (rouletteExperiment E sampleKey A)))
      (18 / 37 : ℝ≥0) = rouletteAdvantage E sampleKey A := by
    apply NNReal.eq
    rw [rouletteAdvantage, coe_nnDist, coe_nnDist, Real.dist_eq, NNReal.dist_eq,
      Game.coe_succProbability]
    norm_num
  exact (NNReal.le_add_nnDist _ (18 / 37 : ℝ≥0)).trans_eq
    ((add_comm _ _).trans (congrArg (· + (18 / 37 : ℝ≥0)) hEq))

/-- Concrete DEM roulette winning probability is at most
`rouletteDEMAdvantage keyLen encryptSym A n + 18 / 37`. -/
theorem succProbability_rouletteDEMExperiment_le (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Fin 37 → ProbComp (List Bool))
    (A : ℕ → List Bool → ProbComp RouletteBet) (n : ℕ) :
    Game.succProbability (ProbComp.eval (rouletteDEMExperiment keyLen encryptSym A n)) ≤
      rouletteDEMAdvantage keyLen encryptSym A n + (18 / 37 : ℝ≥0) :=
  succProbability_rouletteExperiment_le _ _ _

/-- Deterministic winning bet against a known roulette outcome `r : Fin 37`: bets `.low` on
`r ≤ 18` and `.high` on `19 ≤ r`, winning on all `36` nonzero pockets and losing only on `0`. -/
@[expose] def winningRouletteBet (r : Fin 37) : RouletteBet :=
  if r.val ≤ 18 then .low else .high

/-- `winningRouletteBet r` wins `rouletteWin r` for every nonzero outcome `r ≠ 0`. -/
theorem rouletteWin_winningRouletteBet (r : Fin 37) :
    rouletteWin r (winningRouletteBet r) = decide (r ≠ 0) := by
  revert r
  decide

private theorem succProbability_uniform_ne_zero :
    (Game.succProbability ((PMF.uniformOfFintype (Fin 37)).map fun r => decide (r ≠ 0)) : ℝ) =
      36 / 37 := by
  change (((PMF.uniformOfFintype (Fin 37)).map fun r : Fin 37 => decide (r ≠ 0)) true).toReal =
    36 / 37
  rw [Probability.PMF.toReal_uniformOfFintype_map_apply_true, Finset.dens_eq_card_div_card]
  have hcard : ({r : Fin 37 | decide (r ≠ 0) = true} : Finset (Fin 37)).card = 36 := by decide
  rw [hcard, Fintype.card_fin]
  norm_num

/-- Deterministic roulette player choosing `winningRouletteBet (spinDec n ct)` from the
ciphertext. -/
@[expose] def spinBetAdversary (spinDec : ℕ → List Bool → Fin 37) :
    ℕ → List Bool → ProbComp RouletteBet :=
  fun n ct => pure (winningRouletteBet (spinDec n ct))

/-- Any polynomial-time wheel-spin decoder induces a uniform strict PPT `spinBetAdversary`. -/
theorem isPPT_spinBetAdversary {encIndex : Fin 37 ↪ List Bool} {encBet : RouletteBet ↪ List Bool}
    {spinDec : ℕ → List Bool → Fin 37}
    (hspin : ComputableInPolyTime (fun p : ℕ × List Bool => spinDec p.1 p.2)
      (encProd encUnary encBits) encIndex) :
    Probability.IsPPT encBet (spinBetAdversary spinDec) :=
  IsPPTOn.isPPT ((ComputableInPolyTime.of_finite winningRouletteBet).comp hspin).isPPTOn

private theorem eval_rouletteDEMExperiment_spinBetAdversary (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Fin 37 → ProbComp (List Bool))
    (spinDec : ℕ → List Bool → Fin 37) {n : ℕ}
    (hspin : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ r : Fin 37, ∀ ct ∈ (ProbComp.eval (encryptSym n k r)).support, spinDec n ct = r) :
    ProbComp.eval (rouletteDEMExperiment keyLen encryptSym (spinBetAdversary spinDec) n) =
      (PMF.uniformOfFintype (Fin 37)).map fun r => decide (r ≠ 0) := by
  simp only [rouletteDEMExperiment, rouletteExperiment, wordCipher, spinBetAdversary,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [← PMF.bind_pure_comp]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  simp only [Function.comp_def]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
  simp only [PMF.pure_bind]
  rw [hspin k hk r ct hct, rouletteWin_winningRouletteBet]

/-- Exact winning probability `36 / 37` for `spinBetAdversary spinDec` whenever `spinDec n`
recovers the wheel spin `r` from supported ciphertexts. -/
theorem succProbability_rouletteDEMExperiment_spinBetAdversary (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Fin 37 → ProbComp (List Bool))
    (spinDec : ℕ → List Bool → Fin 37) {n : ℕ}
    (hspin : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ r : Fin 37, ∀ ct ∈ (ProbComp.eval (encryptSym n k r)).support, spinDec n ct = r) :
    Game.succProbability (ProbComp.eval
      (rouletteDEMExperiment keyLen encryptSym (spinBetAdversary spinDec) n)) =
      (36 / 37 : ℝ≥0) := by
  apply NNReal.coe_injective
  rw [Game.coe_succProbability,
    eval_rouletteDEMExperiment_spinBetAdversary keyLen encryptSym spinDec hspin,
    ← Game.coe_succProbability, succProbability_uniform_ne_zero]
  norm_num

/-- Exact Internet roulette advantage `18 / 37` for `spinBetAdversary spinDec` whenever
`spinDec n` recovers the wheel spin from supported ciphertexts. -/
theorem rouletteDEMAdvantage_spinBetAdversary (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Fin 37 → ProbComp (List Bool))
    (spinDec : ℕ → List Bool → Fin 37) {n : ℕ}
    (hspin : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ r : Fin 37, ∀ ct ∈ (ProbComp.eval (encryptSym n k r)).support, spinDec n ct = r) :
    rouletteDEMAdvantage keyLen encryptSym (spinBetAdversary spinDec) n = (18 / 37 : ℝ≥0) := by
  apply NNReal.eq
  rw [rouletteDEMAdvantage, coe_nnDist, Real.dist_eq, ← Game.coe_succProbability,
    succProbability_rouletteDEMExperiment_spinBetAdversary keyLen encryptSym spinDec hspin]
  norm_num

/-- Quantitative semantic-security lower bound `18 / 37 ≤ SSadv[rouletteToDEMAdversary width
(spinBetAdversary spinDec), E](n) + 74 / 2 ^ width n` whenever `spinDec n` recovers the wheel
spin from supported ciphertexts (`hspin`). Callers obtain concrete `Game.IndistinguishableWithin`
refutations directly via `Game.IndistinguishableWithin.not_of_lt`. -/
theorem le_advantage_demKeyGame_add_spinBetAdversary (width keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Fin 37 → ProbComp (List Bool))
    (spinDec : ℕ → List Bool → Fin 37) {n : ℕ}
    (hspin : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ r : Fin 37, ∀ ct ∈ (ProbComp.eval (encryptSym n k r)).support, spinDec n ct = r) :
    (18 / 37 : ℝ≥0) ≤
      Experiment.advantage
        (demKeyGame keyLen encryptSym
          (rouletteToDEMAdversary width (spinBetAdversary spinDec)) false n)
        (demKeyGame keyLen encryptSym
          (rouletteToDEMAdversary width (spinBetAdversary spinDec)) true n) +
        (74 : ℝ≥0) / 2 ^ width n :=
  (rouletteDEMAdvantage_spinBetAdversary keyLen encryptSym spinDec hspin).symm.le.trans
    (rouletteDEMAdvantage_le_demKeyGame_add width keyLen encryptSym
      (spinBetAdversary spinDec) n)

end ConcreteBoundsAndAttacks

end Cslib.Crypto.Encryption
