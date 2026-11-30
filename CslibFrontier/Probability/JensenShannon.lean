/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.ChiSquare
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jensen–Shannon divergence and squared Hellinger distance

Defines the Jensen–Shannon divergence in bits (`jensenShannon`) for arbitrary finite probability
mass functions, establishes its entropy decomposition (`jensenShannon_eq_entropy_sub`), and proves
the quadratic Hellinger comparison `hellingerSq p q / 2 ≤ jensenShannon p q`
(`half_hellingerSq_le_jensenShannon`).

## Main definitions

* `Cslib.Probability.PMF.jensenShannon`: Jensen–Shannon divergence in bits between two finite PMFs.

## Main results

* `Cslib.Probability.PMF.jensenShannon_eq_entropy_sub`: entropy decomposition of `jensenShannon`.
* `Cslib.Probability.PMF.half_hellingerSq_le_jensenShannon`:
  `hellingerSq p q / 2 ≤ jensenShannon p q`.
-/

public section

namespace Cslib.Probability.PMF

open Cslib.Probability Finset
open scoped ENNReal

/-! ## Jensen–Shannon divergence and squared Hellinger distance -/

/-- The Jensen–Shannon divergence (in bits) between two finite distributions `p` and `q`,
defined as the mutual information `I(B : Z)` when `B ~ Unif(Bool)` selects `p` (`false`) or
`q` (`true`). -/
noncomputable def jensenShannon {α : Type*} [Finite α] (p q : PMF α) : ℝ :=
  mutualInfo ((PMF.uniformOfFintype Bool).bind fun b ↦ (cond b q p).map (b, ·))

/-- Explicit entropy formula for Jensen–Shannon divergence:
`JS(p, q) = H((p + q) / 2) - (H(p) + H(q)) / 2`. -/
theorem jensenShannon_eq_entropy_sub {α : Type*} [Finite α] (p q : PMF α) :
    jensenShannon p q =
      entropy ((PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p) -
        (entropy p + entropy q) / 2 := by
  have hmix : ((PMF.uniformOfFintype Bool).bind fun b ↦ (cond b q p).map (b, ·)).map Prod.snd =
      (PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p := by
    rw [PMF.map_bind]
    refine congrArg _ (funext fun b ↦ ?_)
    rw [PMF.map_comp]
    exact PMF.map_id (cond b q p)
  rw [jensenShannon, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, hmix,
    conditionalEntropy_bind_pair]
  simp only [Fintype.sum_bool, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, Bool.cond_true, Bool.cond_false]
  ring

/-- Jensen–Shannon divergence (in bits) is at least half the squared Hellinger distance:
`hellingerSq p q / 2 ≤ jensenShannon p q`. -/
theorem half_hellingerSq_le_jensenShannon {α : Type*} [Finite α] (p q : PMF α) :
    hellingerSq p q / 2 ≤ jensenShannon p q := by
  classical
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let μ : PMF Bool := PMF.uniformOfFintype Bool
  let P : Bool → PMF α := fun b ↦ cond b q p
  let m : PMF α := μ.bind P
  have hsupp : ∀ b ∈ μ.support, (P b).support ⊆ m.support :=
    fun b hb a ha ↦ (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ha⟩
  have hswap : jensenShannon p q = mutualInfo (μ.bind fun b ↦ (P b).map (·, b)) := by
    let j₁ : PMF (Bool × α) := μ.bind fun b ↦ (P b).map (b, ·)
    have hmap : j₁.map Prod.swap = μ.bind fun b ↦ (P b).map (·, b) := by
      simp only [j₁, PMF.map_bind]
      refine congrArg _ (funext fun b ↦ ?_)
      rw [PMF.map_comp]
      rfl
    rw [jensenShannon, ← hmap, mutualInfo_map_swap]
  have hkl := mutualInfo_bind_mul_log_two_eq_sum_klDiv_sub μ P (Q := m) hsupp
  rw [← hswap, InformationTheory.klDiv_self, ENNReal.toReal_zero, sub_zero, Fintype.sum_bool] at hkl
  simp only [μ, P, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, Bool.cond_true, Bool.cond_false] at hkl
  have hpm : 2 * hellingerSq p m ≤ (InformationTheory.klDiv p.toMeasure m.toMeasure).toReal :=
    two_mul_hellingerSq_le_toReal_klDiv (hsupp false (by simp [μ]))
  have hqm : 2 * hellingerSq q m ≤ (InformationTheory.klDiv q.toMeasure m.toMeasure).toReal :=
    two_mul_hellingerSq_le_toReal_klDiv (hsupp true (by simp [μ]))
  have htri : hellingerDist p q ≤ hellingerDist p m + hellingerDist q m := by
    simpa only [hellingerDist_comm m q] using hellingerDist_triangle p m q
  have hsq : hellingerSq p q ≤ 2 * (hellingerSq p m + hellingerSq q m) := by
    have h1 : hellingerDist p q ^ 2 ≤ (hellingerDist p m + hellingerDist q m) ^ 2 :=
      pow_le_pow_left₀ (hellingerDist_nonneg p q) htri 2
    have h2 : (hellingerDist p m + hellingerDist q m) ^ 2 ≤
        2 * (hellingerDist p m ^ 2 + hellingerDist q m ^ 2) := by
      nlinarith [sq_nonneg (hellingerDist p m - hellingerDist q m)]
    have hle := h1.trans h2
    simp only [hellingerDist_eq_sqrt_hellingerSq,
      Real.sq_sqrt (hellingerSq_nonneg _ _)] at hle
    exact hle
  have hjs_log : hellingerSq p q / 2 ≤ jensenShannon p q * Real.log 2 := by
    linarith
  have hlog_le : Real.log 2 ≤ 1 := Real.log_two_lt_one.le
  have hjs_nn : 0 ≤ jensenShannon p q := mutualInfo_nonneg _
  nlinarith

end Cslib.Probability.PMF
