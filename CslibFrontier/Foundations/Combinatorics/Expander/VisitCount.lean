/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.HittingProduct
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# Visit counts of expander walks

Selected-time hitting, factorial moments and integer tails for the uniform-start walk.
The walk has `t + 1` vertices and `t` independently uniform ports. Loops and parallel
edges are allowed. This is the analytic step in [Goldreich2007DraftR4], Exercise 8.44
(PDF p. 117, printed p. 381).

For `L = t + 1`, `ρ = dens W`, `η = spectralExpansion`, and `q = ρ + η²`,
the selected-time probability is at most `q^(|S|/2)`, and
`E choose(visitCount,m) ≤ choose(L,m) q^(m/2)`. The strict integer tail gains
`1/(m+1)`. The source's strict inequality therefore requires `1 ≤ m ≤ L` and
`q > 0`; without these hypotheses an empty set and `η = 0` would demand `0 < 0`.
The printed `αL` binomial parameter needs an integer convention. The half-visits
corollary uses integer division for `N > L/2`, including odd `L`.

The guideline's full-set masks in (8.24) introduce factors `sqrt(1+η²)`;
these cannot be dropped. Unrestricted norm contraction supplies factor one instead.
See source qualifications in issue #4781. No sampler or runtime claim is made.

## Main results

* `Cslib.RotationMap.dens_filter_selected_walkAt_mem_le`
* `Cslib.RotationMap.expect_choose_visitCount_le`
* `Cslib.RotationMap.dens_filter_visitCount_ge_le`
* `Cslib.RotationMap.dens_filter_visitCount_gt_le`
* `Cslib.RotationMap.dens_filter_visitCount_half_lt`
-/

public section
namespace Cslib.RotationMap
open Finset
open scoped BigOperators
variable {V D : Type*} [Fintype V] [Fintype D] [Nonempty V] [Nonempty D]
  [DecidableEq V] (G : RotationMap V D)

/-- Number of visits to `W`, including the initial vertex. -/
@[expose] def visitCount (W : Finset V) {t : ℕ} (p : V × (Fin t → D)) : ℕ :=
  ((range (t + 1)).filter fun i => G.walkAt p i ∈ W).card

omit [Fintype V] [Fintype D] [Nonempty V] [Nonempty D] in
/-- A walk cannot have more visits than vertex times. -/
theorem visitCount_le (W : Finset V) {t : ℕ} (p : V × (Fin t → D)) :
    G.visitCount W p ≤ t + 1 :=
  (card_filter_le _ _).trans_eq (card_range _)

omit [Fintype V] [Fintype D] [Nonempty V] [Nonempty D] in
/-- No vertex time visits the empty set. -/
@[simp] theorem visitCount_empty {t : ℕ} (p : V × (Fin t → D)) :
    G.visitCount ∅ p = 0 := by simp [visitCount]

omit [Fintype D] [Nonempty V] [Nonempty D] in
/-- Every vertex time visits the full vertex set. -/
@[simp] theorem visitCount_univ {t : ℕ} (p : V × (Fin t → D)) :
    G.visitCount univ p = t + 1 := by simp [visitCount]

omit [Fintype V] [Fintype D] [Nonempty V] [Nonempty D] in
/-- A zero-edge walk counts only its initial vertex. -/
theorem visitCount_zero (W : Finset V) (p : V × (Fin 0 → D)) :
    G.visitCount W p = if p.1 ∈ W then 1 else 0 := by
  by_cases hp : p.1 ∈ W <;> simp [visitCount, filter_singleton, walkAt_zero, hp]

/-- The selected-time hitting estimate in squared form. Unselected steps use
norm contraction, rather than the weaker full-set mask estimate from Exercise 8.43. -/
theorem sq_dens_filter_selected_walkAt_mem_le (W : Finset V) (t : ℕ)
    (S : Finset ℕ) (hS : S ⊆ range (t + 1)) :
    (dens {p : V × (Fin t → D) | ∀ i ∈ S, G.walkAt p i ∈ W} : ℝ) ^ 2 ≤
      ((dens W : ℝ) + G.spectralExpansion ^ 2) ^ S.card := by
  let B (i : ℕ) : Finset V := if i ∈ S then W else univ
  let c (i : ℕ) : ℝ := if i ∈ S then (dens W : ℝ) + G.spectralExpansion ^ 2 else 1
  have hc (i : ℕ) : 0 ≤ c i := by
    by_cases hi : i ∈ S <;> simp only [c, hi, ↓reduceIte] <;> positivity
  have h := G.sq_dens_filter_forall_walkAt_mem_le_of_step_bounds B t (fun i => c (i + 1))
    (fun i => hc (i + 1)) fun i f => by
      by_cases hi : i + 1 ∈ S <;>
        [simpa [B, c, hi] using G.expect_mask_walk_sq_le W f;
         simpa [B, c, hi] using G.expect_walk_sq_le f]
  have hevent (p : V × (Fin t → D)) : (∀ i ≤ t, G.walkAt p i ∈ B i) ↔ ∀ i ∈ S, G.walkAt p i ∈ W :=
    ⟨fun hp i hi => by simpa [B, hi] using hp i (Nat.lt_succ_iff.mp (mem_range.mp (hS hi))),
      fun hp i _ => by by_cases hi : i ∈ S <;> simp [B, hi, hp i]⟩
  simp only [hevent] at h
  refine h.trans ((mul_le_mul_of_nonneg_right
    (show (dens (B 0) : ℝ) ≤ c 0 by by_cases hi : 0 ∈ S <;> simp [B, c, hi, sq_nonneg])
    (prod_nonneg fun i _ => hc (i + 1))).trans_eq ?_)
  rw [mul_comm, ← prod_range_succ' c t]
  simp only [c, ← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr hS, prod_const]

/-- Selected-time hitting for any subset of the `t + 1` vertex times. -/
theorem dens_filter_selected_walkAt_mem_le (W : Finset V) (t : ℕ)
    (S : Finset ℕ) (hS : S ⊆ range (t + 1)) :
    (dens {p : V × (Fin t → D) | ∀ i ∈ S, G.walkAt p i ∈ W} : ℝ) ≤
      ((dens W : ℝ) + G.spectralExpansion ^ 2) ^ ((S.card : ℝ) / 2) :=
  (abs_le_of_sq_le_sq' (by
    rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    exact G.sq_dens_filter_selected_walkAt_mem_le W t S hS) (by positivity)).2

/-- The binomial factorial moment of the number of visits. -/
theorem expect_choose_visitCount_le (W : Finset V) (t m : ℕ) :
    (𝔼 p : V × (Fin t → D), (Nat.choose (G.visitCount W p) m : ℝ)) ≤
      Nat.choose (t + 1) m *
        ((dens W : ℝ) + G.spectralExpansion ^ 2) ^ ((m : ℝ) / 2) := by
  let T := (range (t + 1)).powersetCard m
  have hcount (p : V × (Fin t → D)) : (Nat.choose (G.visitCount W p) m : ℝ) =
      ∑ S ∈ T, if ∀ i ∈ S, G.walkAt p i ∈ W then (1 : ℝ) else 0 := by
    rw [sum_boole, visitCount, ← card_powersetCard]
    congr 2
    ext S
    simp only [T, mem_filter, mem_powersetCard, subset_iff]
    grind
  simp only [hcount, expect_sum_comm, Fintype.expect_boole]
  refine (sum_le_sum (g := fun _ => ((dens W : ℝ) + G.spectralExpansion ^ 2) ^ ((m : ℝ) / 2))
    fun S hS => ?_).trans_eq (by simp [T])
  simpa only [(mem_powersetCard.mp hS).2] using
    G.dens_filter_selected_walkAt_mem_le W t S (mem_powersetCard.mp hS).1

/-- Integer upper tail, including threshold zero and impossible thresholds. -/
theorem dens_filter_visitCount_ge_le (W : Finset V) (t m : ℕ) :
    (dens {p : V × (Fin t → D) | m ≤ G.visitCount W p} : ℝ) ≤
      Nat.choose (t + 1) m *
        ((dens W : ℝ) + G.spectralExpansion ^ 2) ^ ((m : ℝ) / 2) := by
  refine le_trans ?_ (G.expect_choose_visitCount_le W t m)
  rw [← Fintype.expect_boole]
  exact expect_le_expect fun p _ => by
    split_ifs with hp <;> first | exact_mod_cast Nat.choose_pos hp | positivity

/-- Strict integer upper tail with the factorial-moment improvement `1 / (m + 1)`. -/
theorem dens_filter_visitCount_gt_le (W : Finset V) (t m : ℕ) :
    (dens {p : V × (Fin t → D) | m < G.visitCount W p} : ℝ) ≤
      (Nat.choose (t + 1) m *
        ((dens W : ℝ) + G.spectralExpansion ^ 2) ^ ((m : ℝ) / 2)) / (m + 1) := by
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (G.expect_choose_visitCount_le W t m)
  rw [← Fintype.expect_boole, expect_mul]
  exact expect_le_expect fun p _ => by
    split_ifs with hp <;>
      [simpa [Nat.choose_succ_self_right] using
        (Nat.cast_le (α := ℝ)).mpr (Nat.choose_le_choose m hp); simp]

/-- The source's strictly-smaller bound, with the required nondegenerate hypotheses. -/
theorem dens_filter_visitCount_gt_lt (W : Finset V) (t m : ℕ)
    (hm : 1 ≤ m) (hmL : m ≤ t + 1)
    (hq : 0 < (dens W : ℝ) + G.spectralExpansion ^ 2) :
    (dens {p : V × (Fin t → D) | m < G.visitCount W p} : ℝ) <
      Nat.choose (t + 1) m *
        ((dens W : ℝ) + G.spectralExpansion ^ 2) ^ ((m : ℝ) / 2) :=
  (G.dens_filter_visitCount_gt_le W t m).trans_lt
    (div_lt_self (mul_pos (mod_cast Nat.choose_pos hmL) (Real.rpow_pos_of_pos hq _))
      (by exact_mod_cast Nat.lt_succ_of_le hm))

/-- Goldreich's half-visits example for every positive vertex length `t + 1`.
The event uses integer division, so odd lengths have their usual strict-majority meaning. -/
theorem dens_filter_visitCount_half_lt (W : Finset V) (t : ℕ)
    (hη : G.spectralExpansion < Real.sqrt (dens W : ℝ)) :
    (dens {p : V × (Fin t → D) | (t + 1) / 2 < G.visitCount W p} : ℝ) <
      (32 * (dens W : ℝ)) ^ (((t + 1 : ℕ) : ℝ) / 4) := by
  let ρ : ℝ := dens W
  have hρ : 0 < ρ := Real.sqrt_pos.mp (G.spectralExpansion_nonneg.trans_lt hη)
  have hq : ρ + G.spectralExpansion ^ 2 < 2 * ρ := by
    nlinarith [Real.sq_sqrt hρ.le, G.spectralExpansion_nonneg]
  by_cases hsmall : ρ ≤ 1 / 32
  · set k := (t + 2) / 2
    have hk : 0 < k := by omega
    calc (dens {p : V × (Fin t → D) | (t + 1) / 2 < G.visitCount W p} : ℝ)
        ≤ dens {p : V × (Fin t → D) | k ≤ G.visitCount W p} :=
          mod_cast dens_mono fun p hp => mem_filter.2 ⟨mem_univ _, by
            have := (mem_filter.1 hp).2
            omega⟩
      _ ≤ Nat.choose (t + 1) k * ((dens W : ℝ) + G.spectralExpansion ^ 2) ^ ((k : ℝ) / 2) :=
          G.dens_filter_visitCount_ge_le W t k
      _ < (Nat.choose (t + 1) k : ℝ) * (2 * ρ) ^ ((k : ℝ) / 2) :=
          mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity) hq (by positivity))
            (mod_cast Nat.choose_pos (show k ≤ t + 1 by omega))
      _ ≤ (2 : ℝ) ^ (t + 1) * (2 * ρ) ^ (((t + 1 : ℕ) : ℝ) / 4) :=
          mul_le_mul (mod_cast Nat.choose_le_two_pow (t + 1) k)
            (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith)
              (by cast_linarith [show t + 1 ≤ 2 * k by omega]))
            (by positivity) (by positivity)
      _ = (32 * ρ) ^ (((t + 1 : ℕ) : ℝ) / 4) := by real_log
  · exact (show (_ : ℝ) ≤ 1 from mod_cast dens_le_one).trans_lt
      (Real.one_lt_rpow (show 1 < 32 * ρ by linarith) (by positivity))

/-- Selected-time hitting with an explicit upper bound on the normalized eigenvalue. -/
theorem dens_filter_selected_walkAt_mem_le_of_spectralExpansion_le
    (W : Finset V) (t : ℕ) (S : Finset ℕ) (hS : S ⊆ range (t + 1))
    (lambda d : ℝ) (h : G.spectralExpansion ≤ lambda / d) :
    (dens {p : V × (Fin t → D) | ∀ i ∈ S, G.walkAt p i ∈ W} : ℝ) ≤
      ((dens W : ℝ) + (lambda / d) ^ 2) ^ ((S.card : ℝ) / 2) := by
  refine (G.dens_filter_selected_walkAt_mem_le W t S hS).trans ?_
  gcongr

end Cslib.RotationMap
