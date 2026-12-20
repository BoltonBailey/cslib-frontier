/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CompositeResiduosity
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap

/-!
# Concrete distinguishing bounds for decisional composite residuosity

Exact fixed-modulus and factoring-induced concrete distinguishing probabilities for decisional
composite residuosity (`CslibFrontier/Crypto/Computational/CompositeResiduosity.lean` and
`CslibFrontier/Crypto/Computational/CompositeResiduosity/Finite.lean`):

* Fixed-modulus totient distinguisher `dcrFiniteDistinguisher`: achieves acceptance probability `1`
  in `dcrRealExperiment d.modulus` (`eval_dcrRealExperiment_dcrFiniteDistinguisher`), exact
  acceptance `(d.modulus : ℝ≥0∞)⁻¹` in `dcrRandomExperiment d.modulus`
  (`eval_dcrRandomExperiment_dcrFiniteDistinguisher_true`), and exact advantage
  `1 - (d.modulus : ℝ≥0)⁻¹` (`dcrAdvantage_dcrFiniteDistinguisher`).
* Setup-indexed reduction `factorToDCR F`: when `F n d.modulus` outputs nontrivial factors on
  every `d ∈ (setup n).support`, `dcrRealGame setup (factorToDCR F) n = PMF.pure true`
  (`dcrRealGame_factorToDCR_eq_pure_true`), `dcrRandomGame setup (factorToDCR F) n true` equals
  `∑' d, setup n d * (d.modulus : ℝ≥0∞)⁻¹` (`dcrRandomGame_factorToDCR_apply_true`), and whenever
  supported moduli are at least `Nmin > 0`, `Game.advantage` is at least `1 - (Nmin : ℝ≥0)⁻¹`
  (`advantage_dcrGame_factorToDCR_ge`). No halting-step `Within` predicate is defined here
  (`#5285`).

## Main definitions

* `Cslib.Crypto.dcrFiniteDistinguisher`: fixed-modulus totient test `dcrTotientTest` packaged as a
  DCR experiment distinguisher.

## Main results

* `Cslib.Crypto.eval_dcrRealExperiment_dcrFiniteDistinguisher`,
  `Cslib.Crypto.eval_dcrRandomExperiment_dcrFiniteDistinguisher_true`,
  `Cslib.Crypto.dcrAdvantage_dcrFiniteDistinguisher`: exact fixed-modulus probabilities and
  `1 - (d.modulus : ℝ≥0)⁻¹` advantage for `dcrFiniteDistinguisher`.
* `Cslib.Crypto.dcrRealGame_factorToDCR_eq_pure_true`,
  `Cslib.Crypto.dcrRandomGame_factorToDCR_apply_true`,
  `Cslib.Crypto.succProbability_dcrRandomGame_factorToDCR_le`,
  `Cslib.Crypto.advantage_dcrGame_factorToDCR_ge`: unconditional random-world upper bound and
  exact probability / `1 - Nmin⁻¹` DCR advantage lower bound for `factorToDCR` on valid factorers.

## References

* [P. Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity
  Classes*][Paillier1999], Section 2, Definition 1 and Conjecture 1, p. 3 (author postprint).
* [I. B. Damgård, M. J. Jurik, *A Generalisation, a Simplification and some Applications of
  Paillier's Probabilistic Public-Key System*][DamgardJurik2001], Section 3, Conjecture 1,
  p. 6 (PDF p. 8, BRICS RS-00-45).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 11.8, Exercise 11.13(b), p. 462.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15,
  Section 15.2 (textbook context; Section 15.2 title confirmed from the 3rd-edition TOC,
  Definition 15.10 locator not verified).
-/

public section

namespace Cslib.Crypto

open Probability BalancedModulus
open scoped NNReal ENNReal

section TotientAttack

@[local simp]
private theorem one_lt_p (d : BalancedModulus.Desc) : 1 < d.p :=
  Nat.lt_trans Nat.one_lt_two d.property.two_lt_fst

@[local simp]
private theorem one_lt_q (d : BalancedModulus.Desc) : 1 < d.q :=
  Nat.lt_trans Nat.one_lt_two d.property.two_lt_snd

/-- Fixed-modulus totient distinguisher for `dcrRealExperiment` and `dcrRandomExperiment`: tests
`dcrTotientTest d.modulus y.val d.p d.q`. -/
@[expose] def dcrFiniteDistinguisher (d : BalancedModulus.Desc) :
    (ZMod (d.modulus ^ 2))ˣ → Experiment :=
  fun y => pure (dcrTotientTest d.modulus (y : ZMod (d.modulus ^ 2)).val d.p d.q)

/-- In `dcrRealExperiment`, `dcrFiniteDistinguisher d` always outputs `true`. -/
theorem eval_dcrRealExperiment_dcrFiniteDistinguisher (d : BalancedModulus.Desc) :
    ProbComp.eval (dcrRealExperiment d.modulus (dcrFiniteDistinguisher d)) = PMF.pure true := by
  rw [eval_dcrRealExperiment]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
  rw [dcrFiniteDistinguisher, ProbComp.eval_pure, dcrTotientTest_eq_decide d _ d.p d.q,
    powSelfHom_pow_totient]
  simp

/-- In `dcrRandomExperiment`, `dcrFiniteDistinguisher d` outputs `true` with exact probability
`(d.modulus : ℝ≥0∞)⁻¹`. -/
theorem eval_dcrRandomExperiment_dcrFiniteDistinguisher_true (d : BalancedModulus.Desc) :
    ProbComp.eval (dcrRandomExperiment d.modulus (dcrFiniteDistinguisher d)) true =
      (d.modulus : ℝ≥0∞)⁻¹ := by
  have he := Fintype.card_congr (Paillier.unitsEquiv d.modulus d.coprime_totient).toEquiv
  rw [Fintype.card_prod, Fintype.card_congr Multiplicative.toAdd, ZMod.card] at he
  have hphi_ne : (Fintype.card (ZMod d.modulus)ˣ : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [dcrRandomExperiment, dcrFiniteDistinguisher, ProbComp.eval_uniform, pmf_norm,
    dcrTotientTest_eq_decide d _ d.p d.q, one_lt_p, one_lt_q, true_and,
    PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, eq_comm (a := true),
    decide_eq_true_eq, tsum_fintype, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, ← he, Nat.cast_mul, card_filter_pow_totient_eq_one]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr hphi_ne),
    ← mul_assoc, mul_comm (Fintype.card _ : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel hphi_ne (ENNReal.natCast_ne_top _), mul_one]

/-- At any balanced modulus description `d`, `dcrFiniteDistinguisher d` has exact DCR advantage
`1 - (d.modulus : ℝ≥0)⁻¹`. -/
theorem dcrAdvantage_dcrFiniteDistinguisher (d : BalancedModulus.Desc) :
    dcrAdvantage d.modulus (dcrFiniteDistinguisher d) = 1 - (d.modulus : ℝ≥0)⁻¹ := by
  rw [dcrAdvantage, Experiment.advantage, eval_dcrRealExperiment_dcrFiniteDistinguisher,
    Game.advantage_pure_true_left, Game.failProbability_eq]
  ennreal_to_nnreal [Game.succProbability, eval_dcrRandomExperiment_dcrFiniteDistinguisher_true]

/-- On `dcrRealGame`, `factorToDCR F` returns `true` with probability `1` whenever every output
of `F n d.modulus` factors `d.modulus` nontrivially on every `d` in `(setup n).support`. -/
theorem dcrRealGame_factorToDCR_eq_pure_true (setup : ℕ → PMF BalancedModulus.Desc)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ)
    (hfac : ∀ d ∈ (setup n).support, ∀ ab ∈ (ProbComp.eval (F n d.modulus)).support,
      1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus) :
    dcrRealGame setup (factorToDCR F) n = PMF.pure true := by
  rw [dcrRealGame_factorToDCR, modulusFactoringGame]
  simp only [pmf_norm]
  exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun d hd =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun ab hab => by
      obtain ⟨h1, h2, h3⟩ := hfac d hd ab hab
      simp [h1, h2, h3]

private theorem dcrRandomGame_factorToDCR_eq (setup : ℕ → PMF BalancedModulus.Desc)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    dcrRandomGame setup (factorToDCR F) n =
      (setup n).bind fun d => (ProbComp.eval (F n d.modulus)).bind fun ab =>
        if 1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus then
          ProbComp.eval (dcrRandomExperiment d.modulus (dcrFiniteDistinguisher d))
        else PMF.pure false := by
  simp only [dcrRandomGame, Game.withSetup, factorToDCR, dcrRandomExperiment,
    dcrFiniteDistinguisher, ProbComp.eval_uniform, pmf_norm]
  pmf_swap with d ab
  split_ifs with h
  · exact congrArg (PMF.bind _) <| funext fun y => by
      simp [dcrTotientTest_eq_decide d y ab.1 ab.2, dcrTotientTest_eq_decide d y d.p d.q, h]
  · refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun y _ => ?_
    rw [dcrTotientTest_eq_decide d y ab.1 ab.2]
    grind

/-- In `dcrRandomGame`, `factorToDCR F` outputs `true` with exact probability
`∑' d, setup n d * (d.modulus : ℝ≥0∞)⁻¹` when `F n d.modulus` outputs nontrivial factors of
every supported modulus. -/
theorem dcrRandomGame_factorToDCR_apply_true (setup : ℕ → PMF BalancedModulus.Desc)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ)
    (hfac : ∀ d ∈ (setup n).support, ∀ ab ∈ (ProbComp.eval (F n d.modulus)).support,
      1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus) :
    dcrRandomGame setup (factorToDCR F) n true =
      ∑' d : BalancedModulus.Desc, setup n d * (d.modulus : ℝ≥0∞)⁻¹ := by
  rw [dcrRandomGame_factorToDCR_eq, PMF.bind_apply]
  refine tsum_congr fun d => ?_
  by_cases hd : d ∈ (setup n).support
  · rw [(Probability.PMF.bind_congr_on_support _ _
        (fun _ => ProbComp.eval (dcrRandomExperiment d.modulus (dcrFiniteDistinguisher d)))
        fun ab hab => ite_eq_left_of_eq_true _ _ (eq_true (hfac d hd ab hab))).trans
        (PMF.bind_const _ _),
      eval_dcrRandomExperiment_dcrFiniteDistinguisher_true]
  · simp [(_root_.PMF.apply_eq_zero_iff _ _).mpr hd]

/-- When every supported modulus at security parameter `n` is at least `Nmin > 0`, `factorToDCR F`
outputs `true` in `dcrRandomGame` with probability at most `(Nmin : ℝ≥0)⁻¹` for every
`F : ℕ → ℕ → ProbComp (ℕ × ℕ)`. -/
theorem succProbability_dcrRandomGame_factorToDCR_le
    (setup : ℕ → PMF BalancedModulus.Desc) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n Nmin : ℕ)
    (hNmin : 0 < Nmin) (hle : ∀ d ∈ (setup n).support, Nmin ≤ d.modulus) :
    Game.succProbability (dcrRandomGame setup (factorToDCR F) n) ≤ (Nmin : ℝ≥0)⁻¹ := by
  rw [dcrRandomGame_factorToDCR_eq]
  refine Game.succProbability_bind_le_of_support _ _ fun d hd =>
    Game.succProbability_bind_le_of_support _ _ fun ab _ =>
      Game.succProbability_le_iff_apply_true_le.mpr ?_
  split_ifs
  · rw [eval_dcrRandomExperiment_dcrFiniteDistinguisher_true,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr hNmin.ne'), ENNReal.coe_natCast]
    exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hle d hd))
  · simp

/-- **Lower bound on DCR advantage of `factorToDCR F`.** When `F n d.modulus` produces nontrivial
factors of every supported modulus and every supported modulus is at least `Nmin > 0`, the DCR
distinguishing advantage of `factorToDCR F` at parameter `n` is at least `1 - (Nmin : ℝ≥0)⁻¹`. -/
theorem advantage_dcrGame_factorToDCR_ge
    (setup : ℕ → PMF BalancedModulus.Desc) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n Nmin : ℕ)
    (hNmin : 0 < Nmin) (hle : ∀ d ∈ (setup n).support, Nmin ≤ d.modulus)
    (hfac : ∀ d ∈ (setup n).support, ∀ ab ∈ (ProbComp.eval (F n d.modulus)).support,
      1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus) :
    1 - (Nmin : ℝ≥0)⁻¹ ≤
      Game.advantage (dcrRealGame setup (factorToDCR F) n)
        (dcrRandomGame setup (factorToDCR F) n) :=
  Game.tsub_le_advantage_of_le
    (by simp [dcrRealGame_factorToDCR_eq_pure_true setup F n hfac, Game.succProbability])
    (succProbability_dcrRandomGame_factorToDCR_le setup F n Nmin hNmin hle)

end TotientAttack

end Cslib.Crypto
