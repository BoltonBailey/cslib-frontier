/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.SelfCompositionLowerBound
import CslibFrontier.Computability.Circuit.Boolean.Spira
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity

/-!
# Depth Lower Bounds for Random Self-Composition

Depth consequences of the leaf-size bounds of
`CslibFrontier/Computability/Circuit/Boolean/Formula/SelfCompositionLowerBound.lean`, through
`leafSize ≤ 2 ^ depth` for formulas with binary gates.

* The unconditional bound has the form `n + 2 * log₂ n - 5 * log₂ (log₂ n) = n + o(n)`. It improves
  on `n` by a lower-order additive term and is not super-linear: every `g` has
  `formulaDepth (g ⋄ g) ≤ 2 * formulaDepth g`.
* The cut-sharing bound applies to every cut `Φ_top.bind ψ` of `g ⋄ g` whose top formula has depth
  at most `p_cut` with `k ≤ p_cut ≤ n - 10 * ⌈log₂ n⌉`, whose at most `S ≤ 2 ^ (p_cut - k)` parts
  `ψ r` (not necessarily distinct) have depth at most `h`. It bounds the sum of the two depth
  budgets: `n + k < p_cut + h`. This is not a bound on the depth of `Φ_top.bind ψ`, which can be
  smaller, for instance when the deepest parts `ψ r` sit at shallow leaves of `Φ_top`.

**Scope note.** The gap `k` comes from the sharing assumption on `S`. The unrestricted bound
`formulaDepth (g ⋄ g) ≥ 17 * n / 16` without a sharing hypothesis, and Question 7.4 of
[ChukhinKulikovMihajlinSmal2026], remain open and are not claimed here.

## Main results

* `Cslib.Circuits.Boolean.selfComposition_formulaDepth_lower_bound_density`: with density `1 - ε`,
  `formulaDepth (g ⋄ g) ≥ n + 2 * log₂ n - 5 * log₂ (log₂ n)`.
* `Cslib.Circuits.Boolean.selfComposition_cutSharing_depth_lower_bound_density`: with density
  `1 - ε`, every shared cut as above with sharing deficit `k` has `n + k < p_cut + h`.
* `Cslib.Circuits.Boolean.selfComposition_cutSharing_depth_gt_seventeen_sixteenths`: the case
  `k = n / 16`, giving `17 * n / 16 < p_cut + h`.

## References

* [N. Chukhin, A. S. Kulikov, I. Mihajlin and A. V. Smal, *Solving One of Many Instances is
  Almost as Hard as Solving One*][ChukhinKulikovMihajlinSmal2026], Question 7.4
  (`arXiv:2611.36230v1`, Section 7, p. 23, PDF p. 24; STOC submission 865).
-/

public section

open Cslib.ForMathlib (eventually_mul_add_one_pow_lt_pow)

namespace Cslib.Circuits.Boolean

open Cslib.Circuits Cslib.Circuits.Formula Cslib.BitString
open Finset Filter

/-- **Additive depth lower bound for random self-composition.** For any `ε > 0`, eventually at
least a `1 - ε` fraction of `g : BooleanFunction n` satisfy
`formulaDepth (g ⋄ g) ≥ n + 2 * log₂ n - 5 * log₂ (log₂ n)`, which is `n + o(n)`. -/
theorem selfComposition_formulaDepth_lower_bound_density :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 - ε) * (2 : ℝ) ^ (2 ^ n) ≤
        ((Finset.univ.filter fun g : BooleanFunction n =>
            (n : ℝ) + 2 * Real.logb 2 (n : ℝ) - 5 * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
              (formulaDepth (BooleanFunction.blockCompose g g) : ℝ)).card : ℝ) := by
  intro ε hε
  filter_upwards [selfComposition_formulaSize_lower_bound_density ε hε, eventually_ge_atTop 4]
    with n hdens hn4
  refine hdens.trans (Nat.cast_le.mpr (Finset.card_le_card fun g hg => ?_))
  rw [Finset.mem_filter] at hg ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n))
  have hpow : (formulaSize (BooleanFunction.blockCompose g g) : ℝ) ≤
      (2 : ℝ) ^ formulaDepth (BooleanFunction.blockCompose g g) := by
    obtain ⟨F, hF, hFL⟩ :=
      exists_computes_leafSize_le_two_pow_formulaDepth (BooleanFunction.blockCompose g g)
    exact_mod_cast (formulaSize_le hF).trans hFL
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) (hg.2.trans hpow)
  rw [Real.logb_div (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_two_pow, Real.logb_pow, Real.logb_two_pow] at hlog
  cast_linarith [hlog]

open Classical in
/-- **Cut-sharing bound on the sum of depth budgets.** For any `ε > 0`, eventually at least a
`1 - ε` fraction of `g : BooleanFunction n` satisfy the following for every sharing deficit `k`.
Let `Φ_top.bind ψ` compute `g ⋄ g`, where `k ≤ p_cut ≤ n - 10 * ⌈log₂ n⌉`, `Φ_top` has depth at
most `p_cut`, and the `S ≤ 2 ^ (p_cut - k)` cut subformulas `ψ r` (not necessarily distinct) have
depth at most `h`. Then `n + k < p_cut + h`. -/
theorem selfComposition_cutSharing_depth_lower_bound_density :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 - ε) * (2 : ℝ) ^ (2 ^ n) ≤
        ((Finset.univ.filter fun g : BooleanFunction n =>
            ∀ (k p_cut h S : ℕ) (Φ_top : Formula signature S)
              (ψ : Fin S → Formula signature (n * n)),
              k ≤ p_cut → p_cut ≤ n - 10 * Nat.clog 2 n →
              S ≤ 2 ^ (p_cut - k) →
              Φ_top.depthWith binaryCost ≤ p_cut →
              (∀ r : Fin S, (ψ r).depthWith binaryCost ≤ h) →
              (Φ_top.bind ψ).Computes interpretation (BooleanFunction.blockCompose g g) →
              n + k < p_cut + h).card : ℝ) := by
  intro ε hε
  filter_upwards [selfComposition_cutSharing_leafSize_lower_bound_density ε hε,
    eventually_ge_atTop 2,
    (Nat.tendsto_log_atTop one_lt_two).eventually
      (eventually_mul_add_one_pow_lt_pow (1 : ℝ) 5 (by norm_num : (1 : ℝ) < 4))]
    with n hdens hn2 hlt_4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n))
  have ha_lt : Real.logb 2 (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
    have h := Real.natFloor_logb_natCast 2 n
    simp only [Nat.cast_ofNat] at h
    rw [← h]
    exact (Nat.lt_floor_add_one _).le
  have hlog5_lt : (Real.logb 2 (n : ℝ)) ^ 5 < (n : ℝ) ^ 2 := by
    have h4 : ((Nat.log 2 n : ℝ) + 1) ^ 5 < (4 : ℝ) ^ (Nat.log 2 n) := by
      simpa only [one_mul] using hlt_4
    have h2sq : (4 : ℝ) ^ (Nat.log 2 n) = ((2 : ℝ) ^ (Nat.log 2 n)) ^ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    have h2le : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    calc (Real.logb 2 (n : ℝ)) ^ 5 ≤ ((Nat.log 2 n : ℝ) + 1) ^ 5 := by gcongr
      _ < (4 : ℝ) ^ (Nat.log 2 n) := h4
      _ = ((2 : ℝ) ^ (Nat.log 2 n)) ^ 2 := h2sq
      _ ≤ (n : ℝ) ^ 2 := by gcongr
  have h2n_lt : (2 : ℝ) ^ n < ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) / (Real.logb 2 (n : ℝ)) ^ 5 := by
    rw [lt_div_iff₀ (by positivity), mul_comm ((2 : ℝ) ^ n)]
    exact mul_lt_mul_of_pos_right hlog5_lt (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
  refine hdens.trans (Nat.cast_le.mpr (Finset.card_le_card fun g hg => ?_))
  rw [Finset.mem_filter] at hg ⊢
  refine ⟨Finset.mem_univ _, fun k p_cut h S Φ_top ψ hp_lo hp_hi hS hd_top hψd hcomp => ?_⟩
  have hsum_lb := hg.2 p_cut S Φ_top ψ hp_hi hd_top hcomp
  have hsum_le : ∑ r : Fin S, ((ψ r).leafSize : ℝ) ≤ (2 : ℝ) ^ (p_cut - k + h) := by
    have hleaf_r : ∀ r : Fin S, ((ψ r).leafSize : ℝ) ≤ (2 : ℝ) ^ h := fun r => by
      exact_mod_cast (leafSize_le_two_pow_depthWith_binaryCost (ψ r)).trans
        (Nat.pow_le_pow_right (by decide) (hψd r))
    calc ∑ r : Fin S, ((ψ r).leafSize : ℝ)
        ≤ ∑ _r : Fin S, (2 : ℝ) ^ h := Finset.sum_le_sum fun r _ => hleaf_r r
      _ = (S : ℝ) * (2 : ℝ) ^ h := by simp
      _ ≤ (2 : ℝ) ^ (p_cut - k) * (2 : ℝ) ^ h := by gcongr; exact_mod_cast hS
      _ = (2 : ℝ) ^ (p_cut - k + h) := by rw [← pow_add]
  by_contra hle
  push Not at hle
  have hexp_le : p_cut - k + h ≤ n := by omega
  have hpow_le : (2 : ℝ) ^ (p_cut - k + h) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) hexp_le
  linarith [h2n_lt, hsum_lb, hsum_le, hpow_le]

open Classical in
/-- **Seventeen-sixteenths cut-sharing bound.** The case `k = n / 16` of
`selfComposition_cutSharing_depth_lower_bound_density`: for any `ε > 0`, eventually at least a
`1 - ε` fraction of `g` satisfy `17 * n / 16 < p_cut + h` for every cut as there with
`S ≤ 2 ^ (p_cut - n / 16)`. -/
theorem selfComposition_cutSharing_depth_gt_seventeen_sixteenths :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 - ε) * (2 : ℝ) ^ (2 ^ n) ≤
        ((Finset.univ.filter fun g : BooleanFunction n =>
            ∀ (p_cut h S : ℕ) (Φ_top : Formula signature S) (ψ : Fin S → Formula signature (n * n)),
              n / 16 ≤ p_cut → p_cut ≤ n - 10 * Nat.clog 2 n →
              S ≤ 2 ^ (p_cut - n / 16) →
              Φ_top.depthWith binaryCost ≤ p_cut →
              (∀ r : Fin S, (ψ r).depthWith binaryCost ≤ h) →
              (Φ_top.bind ψ).Computes interpretation (BooleanFunction.blockCompose g g) →
              17 * n / 16 < p_cut + h).card : ℝ) := by
  intro ε hε
  filter_upwards [selfComposition_cutSharing_depth_lower_bound_density ε hε] with n hdens
  refine hdens.trans (Nat.cast_le.mpr (Finset.card_le_card fun g hg => ?_))
  rw [Finset.mem_filter] at hg ⊢
  refine ⟨Finset.mem_univ _, fun p_cut h S Φ_top ψ hp_lo hp_hi hS hd_top hψd hcomp => ?_⟩
  have := hg.2 (n / 16) p_cut h S Φ_top ψ hp_lo hp_hi hS hd_top hψd hcomp
  omega

end Cslib.Circuits.Boolean
