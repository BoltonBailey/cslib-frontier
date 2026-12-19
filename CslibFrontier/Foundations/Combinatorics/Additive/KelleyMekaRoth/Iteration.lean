/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.TorusBohrSet
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Combinatorics.Additive.KelleyMekaRoth.Alignment
import CslibFrontier.Foundations.Combinatorics.Additive.KelleyMekaRoth.AlmostPeriodicity
import CslibFrontier.Foundations.Combinatorics.Additive.KelleyMekaRoth.LocalChang
import CslibFrontier.Foundations.Combinatorics.Additive.KelleyMekaRoth.Sifting
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 2.7: Constant Chain, Density-Increment Iteration, and Master Threshold

Combines Lemmas 2.1–2.6 with an explicit constant chain (`constant_chain_k2`, `constant_chain_q`,
`logb_new_radius_le`) and iterates the `(1 + 2^{-22})`-factor density increment on bundled
regular-Bohr states (`IterState`) to prove `master_kelleyMeka_threshold`:
`log₂(M ^ n) < 2 ^ 117 * (log₂(2 * M ^ n / |A|)) ^ 9` for every nonempty `ThreeAPFree` set `A`
in `Fin n → ZMod M` with odd `M`.
-/

namespace Cslib.Combinatorics.Additive.KelleyMeka

open Finset Real TorusBohr
open scoped BigOperators

section Iteration

variable {n M : ℕ}

private structure IterState (n M : ℕ) [NeZero M] (α₀ L₀ : ℝ) (t : ℕ) where
  Γ : Finset (Vec n M)
  ρ : ℝ
  A : Finset (Vec n M)
  reg : IsRegularBohr Γ ρ
  free : ThreeAPFree (A : Set (Vec n M))
  dens_lb : α₀ * (1 + (2 : ℝ) ^ (-22 : ℤ)) ^ t ≤ dens (A ∩ bohr Γ ρ) (bohr Γ ρ)
  card_le : (Γ.card : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ 58 * L₀ ^ 6
  log_rad_le : Real.logb 2 (1 / ρ) ≤ 2 + (t : ℝ) * (2 : ℝ) ^ 10 * L₀

private structure ScaleChain [NeZero M] (Γ : Finset (Vec n M)) (ρ α L₀ : ℝ) where
  ρ₂ : ℝ
  ρ₃ : ℝ
  ρ₄ : ℝ
  reg₂ : IsRegularBohr Γ ρ₂
  reg₃ : IsRegularBohr Γ ρ₃
  reg₄ : IsRegularBohr Γ ρ₄
  hρ₂_hi : ρ₂ ≤ ((2 : ℝ) ^ (-25 : ℤ) * α / (200 * maxRank Γ)) * ρ
  hρ₃_hi : ρ₃ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * maxRank Γ)) * ρ₂
  hρ₄_hi : ρ₄ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α ^ 2 / (200 * maxRank Γ)) * ρ₃
  hρ₄_le_ρ₃ : ρ₄ ≤ ρ₃
  hlog_ρ2 : Real.logb 2 (ρ / ρ₂) < 34 + 89 * L₀
  hlog_ρ3 : Real.logb 2 (ρ₂ / ρ₃) < 16 + 89 * L₀
  hlog_ρ4 : Real.logb 2 (ρ₃ / ρ₄) < 16 + 90 * L₀

section StateMethods

variable [NeZero M] {α₀ L₀ : ℝ} {t : ℕ}

private noncomputable abbrev IterState.B (st : IterState n M α₀ L₀ t) : Finset (Vec n M) :=
  bohr st.Γ st.ρ

private noncomputable abbrev IterState.α (st : IterState n M α₀ L₀ t) : ℝ :=
  dens (st.A ∩ st.B) st.B

private lemma IterState.hα_ge (st : IterState n M α₀ L₀ t) (hα₀ : 0 < α₀) : α₀ ≤ st.α :=
  (le_mul_of_one_le_right hα₀.le (one_le_pow₀ (by norm_num))).trans st.dens_lb

private lemma IterState.hα_pos (st : IterState n M α₀ L₀ t) (hα₀ : 0 < α₀) : 0 < st.α :=
  lt_of_lt_of_le hα₀ (st.hα_ge hα₀)

private lemma IterState.hα_le1 (st : IterState n M α₀ L₀ t) : st.α ≤ 1 :=
  dens_le_one inter_subset_right (bohr_nonempty st.Γ st.reg.left.le)

private lemma IterState.hL_le (st : IterState n M α₀ L₀ t) (hα₀ : 0 < α₀)
    (hL₀_eq : L₀ = Real.logb 2 (2 / α₀)) : Real.logb 2 (2 / st.α) ≤ L₀ :=
  (Real.logb_le_logb_of_le one_lt_two (div_pos two_pos (st.hα_pos hα₀))
    (div_le_div_of_nonneg_left zero_le_two hα₀ (st.hα_ge hα₀))).trans_eq hL₀_eq.symm

private lemma IterState.ht_lt (st : IterState n M α₀ L₀ t) (hα₀ : 0 < α₀)
    (hL₀_eq : L₀ = Real.logb 2 (2 / α₀)) : (t : ℝ) < (2 : ℝ) ^ 23 * L₀ := by
  have hlog_pow : (t : ℝ) * Real.logb 2 (1 + (2 : ℝ) ^ (-22 : ℤ)) ≤ Real.logb 2 (1 / α₀) := by
    rw [← Real.logb_pow]
    exact Real.logb_le_logb_of_le one_lt_two (by positivity)
      ((le_div_iff₀ hα₀).mpr (mul_comm _ α₀ ▸ st.dens_lb.trans st.hα_le1))
  have ht22 : (t : ℝ) * (2 : ℝ) ^ (-22 : ℤ) < L₀ :=
    (mul_le_mul_of_nonneg_left (logb_two_one_add_ge (by norm_num) (by norm_num))
      (Nat.cast_nonneg t)).trans_lt (hlog_pow.trans_lt (hL₀_eq ▸
        Real.logb_lt_logb one_lt_two (by positivity) (div_lt_div_of_pos_right (by norm_num) hα₀)))
  have hmul22 := mul_lt_mul_of_pos_left ht22 (by positivity : (0 : ℝ) < (2 : ℝ) ^ 22)
  linarith only [hmul22, show (2 : ℝ) ^ 22 * ((t : ℝ) * (2 : ℝ) ^ (-22 : ℤ)) = (t : ℝ) by
    rw [← mul_assoc, mul_comm ((2 : ℝ) ^ 22), mul_assoc,
      show (2 : ℝ) ^ 22 * (2 : ℝ) ^ (-22 : ℤ) = 1 by norm_num, mul_one]]

private lemma IterState.hlog_D (st : IterState n M α₀ L₀ t) (hL₀ : 1 ≤ L₀)
    (ht : (t : ℝ) < (2 : ℝ) ^ 23 * L₀) : Real.logb 2 (maxRank st.Γ) < 88 * L₀ := by
  have hL0_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀
  have hD_le : maxRank st.Γ ≤ (2 : ℝ) ^ 81 * L₀ ^ 7 := max_le
    (by linarith only [one_le_pow₀ (n := 7) hL₀, show (1 : ℝ) ≤ (2 : ℝ) ^ 81 by norm_num])
    (st.card_le.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht.le (by positivity)) (by positivity)).trans_eq (by ring)))
  have h1 := Real.logb_le_logb_of_le one_lt_two (maxRank_pos st.Γ) hD_le
  rw [logb_two_pow_mul (pow_pos hL0_pos 7), Real.logb_pow] at h1
  norm_num at h1
  linarith only [h1, hL₀, logb_two_lt_self hL0_pos]

private def IterState.advance (st : IterState n M α₀ L₀ t) {Γ' A' : Finset (Vec n M)} {ρ' : ℝ}
    (hreg' : IsRegularBohr Γ' ρ') (hfree' : ThreeAPFree (A' : Set (Vec n M)))
    (hdens : (1 + (2 : ℝ) ^ (-22 : ℤ)) * st.α ≤ dens (A' ∩ bohr Γ' ρ') (bohr Γ' ρ'))
    (hcard : (Γ'.card : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 58 * L₀ ^ 6)
    (hlog : Real.logb 2 (1 / ρ') ≤ 2 + ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 10 * L₀) :
    IterState n M α₀ L₀ (t + 1) :=
  ⟨Γ', ρ', A', hreg', hfree', by
    rw [pow_succ, show α₀ * ((1 + (2 : ℝ) ^ (-22 : ℤ)) ^ t * (1 + (2 : ℝ) ^ (-22 : ℤ))) =
      (1 + (2 : ℝ) ^ (-22 : ℤ)) * (α₀ * (1 + (2 : ℝ) ^ (-22 : ℤ)) ^ t) by ring]
    exact (mul_le_mul_of_nonneg_left st.dens_lb (by norm_num)).trans hdens, hcard, hlog⟩

end StateMethods

private lemma constant_chain_k2 {L α₂ : ℝ} (hL_lo : 1 ≤ L) (hα₂_pos : 0 < α₂) (hα₂_le1 : α₂ ≤ 1)
    (hlog_α₂ : Real.logb 2 (2 / α₂) < 2 * L) :
    let k₂ := Nat.ceil (9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂))
    9 ≤ k₂ ∧ (k₂ : ℝ) < 11 * L := by
  dsimp only
  set k₂ := Nat.ceil (9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂))
  have hlog_nn : 0 ≤ Real.logb 2 (1 / α₂) :=
    Real.logb_nonneg one_lt_two ((one_le_div hα₂_pos).mpr hα₂_le1)
  refine ⟨by exact_mod_cast (show (9 : ℝ) ≤ 9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂) by
    linarith only [hlog_nn]).trans (Nat.le_ceil _), ?_⟩
  have h12 : Real.logb 2 (1 / α₂) ≤ Real.logb 2 (2 / α₂) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity)
      (div_le_div_of_nonneg_right one_le_two hα₂_pos.le)
  have hc : (k₂ : ℝ) < 9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂) + 1 :=
    Nat.ceil_lt_add_one (by linarith only [hlog_nn])
  linarith only [h12, hc, hlog_α₂, hL_lo]

private lemma constant_chain_q {L₀ L α₂ α₃ σ τ : ℝ}
    (hL₀ : 1 ≤ L₀) (hL_lo : 1 ≤ L) (hL_hi : L ≤ L₀)
    (hα₂_pos : 0 < α₂) (hα₂_le1 : α₂ ≤ 1) (hα₃_pos : 0 < α₃) (hα₃_le1 : α₃ ≤ 1)
    (hlog_α₂ : Real.logb 2 (2 / α₂) < 2 * L) (hlog_α₃ : Real.logb 2 (2 / α₃) < 2 * L)
    (hσ_pos : 0 < σ) (hσ_le1 : σ ≤ 1)
    (hσ_lb : (1 / 2 : ℝ) * (α₂ / 2) ^ (max (8 * (2 * Nat.ceil (Real.logb 2 (2 / α₃)))) 256) ≤ σ)
    (hτ_pos : 0 < τ) (hτ_le1 : τ ≤ 1)
    (hτ_lb : (1 / 2 : ℝ) * (σ / 2) ^
        (Nat.ceil (24 * ((2 * Nat.ceil (Real.logb 2 (2 / σ)) : ℕ) : ℝ) /
          (1 / (512 * ((Nat.ceil (9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂)) : ℕ) : ℝ))) ^ 2)) ≤
      τ) :
    ((Nat.floor (16 * Real.log (5 / (2 * τ))) + 1 : ℕ) : ℝ) < (2 : ℝ) ^ 58 * L₀ ^ 6 := by
  set p₁ := 2 * Nat.ceil (Real.logb 2 (2 / α₃))
  set p₃ := max (8 * p₁) 256
  set k₂ := Nat.ceil (9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂))
  set r_cs := 2 * Nat.ceil (Real.logb 2 (2 / σ))
  set K := Nat.ceil (24 * (r_cs : ℝ) / (1 / (512 * (k₂ : ℝ))) ^ 2)
  set Rmax := Nat.floor (16 * Real.log (5 / (2 * τ)))
  have hk₂_lt : (k₂ : ℝ) < 11 * L := (constant_chain_k2 hL_lo hα₂_pos hα₂_le1 hlog_α₂).right
  have hlog_σ_nn : 0 ≤ Real.logb 2 (2 / σ) :=
    le_trans zero_le_one (one_le_logb_two_div hσ_pos hσ_le1)
  have hp₁_lt : (p₁ : ℝ) < 6 * L := by
    have hc := Nat.ceil_lt_add_one (le_trans zero_le_one (one_le_logb_two_div hα₃_pos hα₃_le1))
    dsimp only [p₁]
    cast_linarith [hc]
  have hp₃_le : (p₃ : ℝ) ≤ 256 * L := by
    dsimp only [p₃]
    rw [Nat.cast_max]
    exact max_le (by cast_linarith [hp₁_lt]) (by cast_linarith [hL_lo])
  have hlog_σ_lt : Real.logb 2 (2 / σ) < (2 : ℝ) ^ 10 * L ^ 2 := by
    have h1 := logb_div_le_of_pow_lb two_pos hσ_pos hα₂_pos hσ_lb
    rw [show (2 : ℝ) * 2 = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_two_pow] at h1
    have hprod := mul_le_mul hp₃_le hlog_α₂.le
      (le_trans zero_le_one (one_le_logb_two_div hα₂_pos hα₂_le1)) (by positivity)
    norm_num at h1
    linarith only [h1, hprod, one_le_pow₀ (n := 2) hL_lo]
  have hrcs_lt : (r_cs : ℝ) < (2 : ℝ) ^ 12 * L ^ 2 := by
    have hc := Nat.ceil_lt_add_one hlog_σ_nn
    dsimp only [r_cs]
    cast_linarith [hc, hlog_σ_lt, one_le_pow₀ (n := 2) hL_lo]
  have hK_lt : (K : ℝ) < (2 : ℝ) ^ 43 * L ^ 4 := by
    have hc : (K : ℝ) < 24 * (r_cs : ℝ) / (1 / (512 * (k₂ : ℝ))) ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [show 24 * (r_cs : ℝ) / (1 / (512 * (k₂ : ℝ))) ^ 2 =
        24 * 512 ^ 2 * ((k₂ : ℝ) ^ 2 * (r_cs : ℝ)) by
      rw [one_div_pow, div_div_eq_mul_div, div_one, mul_pow]
      ring] at hc
    have hlt1 : 24 * 512 ^ 2 * ((k₂ : ℝ) ^ 2 * (r_cs : ℝ)) <
        (24 * 512 ^ 2 * 121 * 2 ^ 12 : ℝ) * L ^ 4 :=
      (mul_lt_mul_of_pos_left (mul_lt_mul'' (pow_lt_pow_left₀ hk₂_lt (Nat.cast_nonneg _)
        (by norm_num : 2 ≠ 0)) hrcs_lt (by positivity) (Nat.cast_nonneg _))
        (by norm_num)).trans_eq (by ring)
    linarith only [hc, hlt1, one_le_pow₀ (n := 4) hL_lo,
      show (24 * 512 ^ 2 * 121 * 2 ^ 12 : ℝ) + 1 ≤ (2 : ℝ) ^ 43 by norm_num]
  have hlog_τ_lt : Real.logb 2 (4 / τ) < (2 : ℝ) ^ 54 * L ^ 6 := by
    have h1 := logb_div_le_of_pow_lb (by norm_num : (0 : ℝ) < 4) hτ_pos hσ_pos hτ_lb
    rw [show (2 : ℝ) * 4 = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_two_pow] at h1
    have hprod := mul_le_mul hK_lt.le hlog_σ_lt.le hlog_σ_nn (by positivity)
    norm_num at h1
    linarith only [h1, hprod, show ((2 : ℝ) ^ 43 * L ^ 4) * ((2 : ℝ) ^ 10 * L ^ 2) =
      (2 : ℝ) ^ 53 * L ^ 6 by ring, one_le_pow₀ (n := 6) hL_lo]
  have hRmax_le : (Rmax : ℝ) ≤ 12 * Real.logb 2 (4 / τ) := by
    have hfl : (Rmax : ℝ) ≤ 16 * Real.log (5 / (2 * τ)) :=
      Nat.floor_le (mul_nonneg (by norm_num)
        (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith only [hτ_le1]))))
    have h54 : Real.log (5 / (2 * τ)) ≤ Real.log (4 / τ) :=
      Real.log_le_log (by positivity)
        ((div_le_div_iff₀ (by positivity) hτ_pos).mpr (by linarith only [hτ_pos]))
    have hlog2 : Real.log (4 / τ) ≤ (3 / 4 : ℝ) * Real.logb 2 (4 / τ) := by
      rw [Real.logb, ← mul_div_assoc, le_div_iff₀ (Real.log_pos one_lt_two)]
      have hnn : 0 ≤ Real.log (4 / τ) :=
        Real.log_nonneg ((one_le_div hτ_pos).mpr (by linarith only [hτ_le1]))
      nlinarith only [hnn, Real.log_two_lt_d9]
    linarith only [hfl, h54, hlog2]
  have hL6_le : L ^ 6 ≤ L₀ ^ 6 := pow_le_pow_left₀ (by linarith only [hL_lo]) hL_hi 6
  have hL₀6 : 1 ≤ L₀ ^ 6 := one_le_pow₀ hL₀
  have hmul58 := mul_lt_mul_of_pos_right
    (show (12 : ℝ) * (2 : ℝ) ^ 54 + 1 < (2 : ℝ) ^ 58 by norm_num) (lt_of_lt_of_le zero_lt_one hL₀6)
  cast_linarith [hRmax_le, hlog_τ_lt, hL6_le, hL₀6, hmul58]

private lemma logb_div_lt_of_half_scale {L₀ D r₁ r₂ u : ℝ} {e j : ℕ}
    (hL₀ : 1 ≤ L₀) (hD_pos : 0 < D) (hlog_D : Real.logb 2 D < 88 * L₀)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hu : 0 < u)
    (hlo : (1 / (u * 200 * D)) * r₁ / 2 ≤ r₂) (hu_le : 2 * u ≤ (2 : ℝ) ^ e * L₀ ^ j) :
    Real.logb 2 (r₁ / r₂) < (e : ℝ) + 8 + ((j : ℝ) + 88) * L₀ := by
  have hL0_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀
  have hrat : r₁ / r₂ ≤ (2 : ℝ) ^ e * L₀ ^ j * 200 * D :=
    (div_le_two_mul_of_half_div_le hr₂ (by positivity) hlo).trans
      ((show 2 * (u * 200 * D) = (2 * u) * (200 * D) by ring).trans_le
        ((mul_le_mul_of_nonneg_right hu_le (by positivity)).trans_eq (by ring)))
  have hj := mul_le_mul_of_nonneg_left (logb_two_lt_self hL0_pos).le (Nat.cast_nonneg j)
  have h1 := Real.logb_le_logb_of_le one_lt_two (div_pos hr₁ hr₂) hrat
  rw [Real.logb_mul (by positivity) hD_pos.ne', Real.logb_mul (by positivity) (by norm_num),
    logb_two_pow_mul (pow_pos hL0_pos j), Real.logb_pow] at h1
  linarith only [h1, hj, logb_200_lt_eight, hlog_D]

private lemma logb_new_radius_le [NeZero M] {Γ : Finset (Vec n M)} {L₀ L α α₂ ρ : ℝ}
    (sc : ScaleChain Γ ρ α L₀) {ρ_R ρ_R' ρ_B1 ρ_new : ℝ} {t k₂ q Λ_card : ℕ}
    (hL₀ : 1 ≤ L₀) (hL_le : L ≤ L₀) (hlog_D : Real.logb 2 (maxRank Γ) < 88 * L₀)
    (hρ_pos : 0 < ρ) (hρR_pos : 0 < ρ_R) (hρR'_pos : 0 < ρ_R') (hρB1_pos : 0 < ρ_B1)
    (hρnew_pos : 0 < ρ_new) (hρ₄_le_ρR : sc.ρ₄ ≤ ρ_R) (hα₂_pos : 0 < α₂)
    (hlog_α₂ : Real.logb 2 (2 / α₂) < 2 * L) (hk₂_pos : (0 : ℝ) < (k₂ : ℝ))
    (hk₂_lt : (k₂ : ℝ) < (2 : ℝ) ^ 4 * L) (hq_pos : (0 : ℝ) < (q : ℝ))
    (hq_lt : (q : ℝ) < (2 : ℝ) ^ 58 * L₀ ^ 6) (hΛ_le : (Λ_card : ℝ) < (q : ℝ))
    (hρ_lb : Real.logb 2 (1 / ρ) ≤ 2 + (t : ℝ) * (2 : ℝ) ^ 10 * L₀)
    (hρR'_lo : (1 / (16 * (k₂ : ℝ) * 200 * maxRank Γ)) * ρ_R / 2 ≤ ρ_R')
    (hρB1_lo : (1 / (8 * (q : ℝ) * 200 * maxRank Γ)) * ρ_R' / 2 ≤ ρ_B1)
    (hρnew_lo : (1 / 2 : ℝ) * min (ρ_B1 / (32 * 200 * maxRank Γ))
      (min (1 / (64 * max (1 : ℝ) (Λ_card : ℝ)))
        (((2 : ℝ) ^ (-23 : ℤ) * α₂ ^ 2 / (200 * maxRank Γ)) * sc.ρ₂)) ≤ ρ_new) :
    Real.logb 2 (1 / ρ_new) ≤ 2 + ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 10 * L₀ := by
  set D := maxRank Γ
  have hD_pos : 0 < D := maxRank_pos Γ
  have hlog_ρR' : Real.logb 2 (ρ_R / ρ_R') < 17 + 89 * L₀ := by
    have h := logb_div_lt_of_half_scale (e := 9) (j := 1) hL₀ hD_pos hlog_D hρR_pos hρR'_pos
      (by positivity : 0 < 16 * (k₂ : ℝ)) hρR'_lo (by
        have hk2 := hk₂_lt.trans_le (mul_le_mul_of_nonneg_left hL_le (by norm_num))
        linarith only [hk2, show (2 : ℝ) ^ 9 * L₀ ^ 1 = 32 * ((2 : ℝ) ^ 4 * L₀) by ring])
    norm_num at h
    linarith only [h]
  have hlog_ρB1 : Real.logb 2 (ρ_R' / ρ_B1) < 70 + 94 * L₀ := by
    have h := logb_div_lt_of_half_scale (e := 62) (j := 6) hL₀ hD_pos hlog_D hρR'_pos hρB1_pos
      (by positivity : 0 < 8 * (q : ℝ)) hρB1_lo
      (by linarith only [hq_lt, show (2 : ℝ) ^ 62 * L₀ ^ 6 = 16 * ((2 : ℝ) ^ 58 * L₀ ^ 6) by ring])
    norm_num at h
    linarith only [h]
  rw [mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num),
    min_le_iff, min_le_iff] at hρnew_lo
  rcases hρnew_lo with hbr1 | hbr2 | hbr3
  · have hlog_br1 : Real.logb 2 (ρ_B1 / ρ_new) < 14 + 88 * L₀ := by
      have h := logb_div_lt_of_half_scale (e := 6) (j := 0) hL₀ hD_pos hlog_D hρB1_pos hρnew_pos
        (by norm_num : (0 : ℝ) < 32)
        (by linarith only [hbr1, show (1 / (32 * 200 * D)) * ρ_B1 / 2 =
          (1 / 2 : ℝ) * (ρ_B1 / (32 * 200 * D)) by ring]) (by norm_num)
      norm_num at h
      linarith only [h]
    have hρ4R : Real.logb 2 (sc.ρ₄ / ρ_R) ≤ 0 := by
      rw [← Real.logb_one (b := 2)]
      exact Real.logb_le_logb_of_le one_lt_two (div_pos sc.reg₄.left hρR_pos)
        ((div_le_one hρR_pos).mpr hρ₄_le_ρR)
    rw [logb_one_div_eq_add_div hρ_pos hρnew_pos, logb_div_eq_add hρ_pos sc.reg₂.left hρnew_pos,
      logb_div_eq_add sc.reg₂.left sc.reg₃.left hρnew_pos,
      logb_div_eq_add sc.reg₃.left sc.reg₄.left hρnew_pos,
      logb_div_eq_add sc.reg₄.left hρR_pos hρnew_pos, logb_div_eq_add hρR_pos hρR'_pos hρnew_pos,
      logb_div_eq_add hρR'_pos hρB1_pos hρnew_pos]
    cast_linarith [hρ_lb, hL₀, hρ4R, sc.hlog_ρ2, sc.hlog_ρ3, sc.hlog_ρ4,
      hlog_ρR', hlog_ρB1, hlog_br1]
  · have hinv : 1 / ρ_new ≤ L₀ ^ 6 * (2 : ℝ) ^ 65 := by
      have hmax_le : max (1 : ℝ) (Λ_card : ℝ) ≤ (2 : ℝ) ^ 58 * L₀ ^ 6 := max_le
        (by linarith only [one_le_pow₀ (n := 6) hL₀, show (1 : ℝ) ≤ (2 : ℝ) ^ 58 by norm_num])
        (by linarith only [hΛ_le, hq_lt])
      have hrat := div_le_two_mul_of_half_div_le (a := 1) hρnew_pos
        (by positivity : (0 : ℝ) < 64 * max (1 : ℝ) (Λ_card : ℝ))
        (by linarith only [hbr2, show (1 / (64 * max (1 : ℝ) (Λ_card : ℝ))) * 1 / 2 =
          (1 / 2 : ℝ) * (1 / (64 * max (1 : ℝ) (Λ_card : ℝ))) by ring])
      linarith only [hrat, hmax_le]
    have h1 := Real.logb_le_logb_add_of_le_mul_pow one_lt_two (one_div_pos.mpr hρnew_pos) hinv
    rw [Real.logb_pow] at h1
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ 10 * L₀ := by positivity
    cast_linarith [h1, logb_two_lt_self (lt_of_lt_of_le zero_lt_one hL₀), ht_nn, hL₀]
  · have hlog_br3 : Real.logb 2 (sc.ρ₂ / ρ_new) < 34 + 92 * L₀ := by
      have hrat : sc.ρ₂ / ρ_new ≤ (200 * D * (2 / α₂) ^ 2) * (2 : ℝ) ^ 24 := by
        have h1 : sc.ρ₂ / ρ_new ≤ (200 * D * (1 / α₂) ^ 2) * (2 : ℝ) ^ 24 := by
          rw [div_le_iff₀ hρnew_pos, show sc.ρ₂ = ((200 * D * (1 / α₂) ^ 2) * (2 : ℝ) ^ 24) *
              ((1 / 2 : ℝ) * (((2 : ℝ) ^ (-23 : ℤ) * α₂ ^ 2 / (200 * D)) * sc.ρ₂)) by
            field_simp [hD_pos.ne', hα₂_pos.ne']]
          exact mul_le_mul_of_nonneg_left hbr3 (by positivity)
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right one_le_two hα₂_pos.le) 2)
          (by positivity)) (by positivity))
      have h1 := Real.logb_le_logb_add_of_le_mul_pow one_lt_two
        (div_pos sc.reg₂.left hρnew_pos) hrat
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by norm_num) hD_pos.ne',
        Real.logb_pow] at h1
      linarith only [h1, logb_200_lt_eight, hlog_D, hlog_α₂, hL_le]
    rw [logb_one_div_eq_add_div hρ_pos hρnew_pos, logb_div_eq_add hρ_pos sc.reg₂.left hρnew_pos]
    cast_linarith [hρ_lb, sc.hlog_ρ2, hlog_br3, hL₀]

private lemma exists_regularBohr_pow2_alpha [NeZero M] (Γ : Finset (Vec n M))
    {ρ α L₀ : ℝ} (hreg : IsRegularBohr Γ ρ) (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hL_le : Real.logb 2 (2 / α) ≤ L₀) (hlog_D : Real.logb 2 (maxRank Γ) < 88 * L₀)
    {k m : ℕ} (hm : m ≤ k + 1) :
    let η := (2 : ℝ) ^ (-(k : ℤ)) * α ^ m / (200 * maxRank Γ)
    ∃ ρ', (η * ρ / 2 ≤ ρ' ∧ ρ' ≤ η * ρ) ∧ IsRegularBohr Γ ρ' ∧
      Real.logb 2 (ρ / ρ') < ((k + 1 - m : ℕ) : ℝ) + 8 + 88 * L₀ + (m : ℝ) * L₀ := by
  dsimp only
  set D := maxRank Γ
  set η := (2 : ℝ) ^ (-(k : ℤ)) * α ^ m / (200 * D)
  have hD_pos := maxRank_pos Γ
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]
    rw [div_le_one (by positivity)]
    have h2k : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    linarith only [mul_le_mul h2k (pow_le_one₀ hα_pos.le hα_le1) (pow_nonneg hα_pos.le m)
      zero_le_one, one_le_maxRank Γ]
  obtain ⟨ρ', ⟨hρ'_lo, hρ'_hi⟩, hreg'⟩ := exists_isRegularBohr Γ
    (mul_pos (by
      dsimp only [η]
      positivity) hreg.left)
    ((mul_le_of_le_one_left hreg.left.le hη_le1).trans hreg.right.left)
  refine ⟨ρ', ⟨hρ'_lo, hρ'_hi⟩, hreg', ?_⟩
  have hrat : ρ / ρ' ≤ (2 : ℝ) ^ (k + 1 - m) * 200 * D * (2 / α) ^ m := by
    rw [div_le_iff₀ hreg'.left]
    have hpow : (2 : ℝ) ^ (k + 1 - m) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(k : ℤ)) = 2 := by
      rw [← pow_add, show k + 1 - m + m = k + 1 by omega, ← zpow_natCast,
        ← zpow_add₀ two_ne_zero]
      norm_num
    have h1 : ρ = ((2 : ℝ) ^ (k + 1 - m) * 200 * D * (2 / α) ^ m) * (η * ρ / 2) := by
      dsimp only [η, D]
      rw [div_pow]
      have hαm : α ^ m ≠ 0 := pow_ne_zero m hα_pos.ne'
      calc ρ = ((2 : ℝ) ^ (k + 1 - m) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(k : ℤ)) / 2) * ρ := by
              rw [hpow]
              ring
        _ = _ := by field_simp [hD_pos.ne', hαm]
    rw [h1]
    exact mul_le_mul_of_nonneg_left hρ'_lo (by positivity)
  have h1 := Real.logb_le_logb_of_le one_lt_two (div_pos hreg.left hreg'.left) hrat
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) hD_pos.ne',
    logb_two_pow_mul (by norm_num : (0 : ℝ) < 200), Real.logb_pow] at h1
  linarith only [h1, logb_200_lt_eight, hlog_D, mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg m)]

private lemma logb_two_div_lt_two_mul {α α' : ℝ} (hα : 0 < α) (hα_le1 : α ≤ 1)
    (hgt : (7 / 8 : ℝ) * α < α') : Real.logb 2 (2 / α') < 2 * Real.logb 2 (2 / α) := by
  have hα' : 0 < α' := lt_trans (by positivity) hgt
  have hlt : 2 / α' < 2 * (2 / α) := by
    rw [div_lt_iff₀ hα', show 2 * (2 / α) * α' = (4 * α') / α by ring, lt_div_iff₀ hα]
    linarith only [hgt, hα]
  have h1 := Real.logb_lt_logb one_lt_two (by positivity) hlt
  rw [Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two] at h1
  linarith only [h1, one_le_logb_two_div hα hα_le1]

private lemma density_increment_main_pipeline [NeZero M] (hodd : Odd M)
    {α₀ L₀ : ℝ} {t : ℕ} (st : IterState n M α₀ L₀ t) (sc : ScaleChain st.Γ st.ρ st.α L₀)
    (hL₀ : 1 ≤ L₀) (hα₀ : 0 < α₀) (hL_le : Real.logb 2 (2 / st.α) ≤ L₀)
    (hlog_D : Real.logb 2 (maxRank st.Γ) < 88 * L₀)
    {A' : Finset (Vec n M)} (hfree' : ThreeAPFree (A' : Set (Vec n M)))
    (hα₂_lo : (1 - (2 : ℝ) ^ (-21 : ℤ)) * st.α < dens (A' ∩ bohr st.Γ sc.ρ₂) (bohr st.Γ sc.ρ₂))
    (hα₃_lo : (1 - (2 : ℝ) ^ (-21 : ℤ)) * st.α < dens (A' ∩ bohr st.Γ sc.ρ₃) (bohr st.Γ sc.ρ₃))
    (hp₁_ge2 : 2 ≤ 2 * Nat.ceil (Real.logb 2 (2 / dens (A' ∩ bohr st.Γ sc.ρ₃) (bohr st.Γ sc.ρ₃))))
    (hconv : (1 / 2 : ℝ) ^
        (2 * Nat.ceil (Real.logb 2 (2 / dens (A' ∩ bohr st.Γ sc.ρ₃) (bohr st.Γ sc.ρ₃)))) <
      avg (bohr (st.Γ.image halfG) sc.ρ₄) fun r₁ => avg (bohr (st.Γ.image halfG) sc.ρ₃) fun r₂ =>
        (convB (bohr st.Γ sc.ρ₂) (balInd (A' ∩ bohr st.Γ sc.ρ₂) (bohr st.Γ sc.ρ₂))
          (balInd (A' ∩ bohr st.Γ sc.ρ₂) (bohr st.Γ sc.ρ₂)) (r₁ + r₂)) ^
          (2 * Nat.ceil (Real.logb 2 (2 / dens (A' ∩ bohr st.Γ sc.ρ₃) (bohr st.Γ sc.ρ₃))))) :
    Nonempty (IterState n M α₀ L₀ (t + 1)) := by
  classical
  set B₂ := bohr st.Γ sc.ρ₂
  set B₃ := bohr st.Γ sc.ρ₃
  set A₂ := A' ∩ B₂
  set A₃ := A' ∩ B₃
  set α₂ := dens A₂ B₂
  set α₃ := dens A₃ B₃
  have hα_pos := st.hα_pos hα₀
  have hα_le1 := st.hα_le1
  have hL_ge1 := one_le_logb_two_div hα_pos hα_le1
  have hB₂_ne : B₂.Nonempty := bohr_nonempty st.Γ sc.reg₂.left.le
  have hα₂_gt78 := seven_eighths_lt_of_one_sub_pow21 hα_pos hα₂_lo
  have hα₃_gt78 := seven_eighths_lt_of_one_sub_pow21 hα_pos hα₃_lo
  have hα₂_pos : 0 < α₂ := lt_trans (by positivity) hα₂_gt78
  have hα₃_pos : 0 < α₃ := lt_trans (by positivity) hα₃_gt78
  have hA₂_ne : A₂.Nonempty := nonempty_of_dens_pos hα₂_pos
  set p₁ := 2 * Nat.ceil (Real.logb 2 (2 / α₃))
  obtain ⟨ρ_R, hρR_mem, hLp2⟩ := lemma_2_3_repaired_unbalancing hodd sc.reg₂ sc.reg₃ sc.reg₄
    hα_pos hα_le1 sc.hρ₃_hi sc.hρ₄_le_ρ₃ inter_subset_right hα₂_gt78 hp₁_ge2 hconv
  set Γ_R := st.Γ.image halfG
  have hΓR_card : Γ_R.card = st.Γ.card := card_image_of_injective st.Γ (halfG_injective hodd)
  have hregR := isRegularBohr_image_halfG hodd (hρR_mem.elim (· ▸ sc.reg₄) (· ▸ sc.reg₃))
  obtain ⟨S, hS_sub, hS_ne, hσ_lb, hheavy⟩ := lemma_2_4_sifting hodd sc.reg₂ hregR.left
    (hρR_mem.elim (· ▸ sc.hρ₄_le_ρ₃) (· ▸ le_rfl)) hα_pos hα_le1 sc.hρ₃_hi inter_subset_right
    hA₂_ne (by omega : 1 ≤ 8 * p₁) hLp2
  have hlog_α₂ := logb_two_div_lt_two_mul hα_pos hα_le1 hα₂_gt78
  set k₂ := Nat.ceil (9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂))
  obtain ⟨hk₂_ge9, hk₂_lt11⟩ := constant_chain_k2 hL_ge1 hα₂_pos
    (dens_le_one inter_subset_right hB₂_ne) hlog_α₂
  obtain ⟨ρ_R', ⟨hρR'_lo, hρR'_hi⟩, hregR'⟩ :=
    exists_regularBohr_div_mul_200 Γ_R hregR (c := 16 * (k₂ : ℝ)) (by cast_linarith [hk₂_ge9])
  obtain ⟨T₀, z₀, hT₀_sub, hT₀_ne, hτ_lb, hcorr_gt⟩ := lemma_2_5_croot_sisask hregR hregR'
    (corrB_normInd_nonneg B₂ A₂) hS_sub hS_ne hk₂_ge9 hρR'_hi hheavy
  have hR_ne := bohr_nonempty Γ_R hregR.left.le
  have hR'_ne := bohr_nonempty Γ_R hregR'.left.le
  have hq_lt := constant_chain_q hL₀ hL_ge1 hL_le hα₂_pos (dens_le_one inter_subset_right hB₂_ne)
    hα₃_pos (dens_le_one inter_subset_right (bohr_nonempty st.Γ sc.reg₃.left.le)) hlog_α₂
    (logb_two_div_lt_two_mul hα_pos hα_le1 hα₃_gt78) (dens_pos hS_ne hR_ne)
    (dens_le_one hS_sub hR_ne) hσ_lb (dens_pos hT₀_ne hR'_ne) (dens_le_one hT₀_sub hR'_ne) hτ_lb
  have hΔ_mass := lemma_2_6_step1_large_spectrum hB₂_ne inter_subset_right hA₂_ne hT₀_ne z₀
    (Nat.le_ceil _) hcorr_gt
  set Rmax := Nat.floor (16 * Real.log (5 / (2 * dens T₀ (bohr Γ_R ρ_R'))))
  set q := Rmax + 1
  obtain ⟨ρ_B1, ⟨hρB1_lo, hρB1_hi⟩, hregB1⟩ :=
    exists_regularBohr_div_mul_200 Γ_R hregR' (c := 8 * (q : ℝ))
      (by
        dsimp only [q]
        cast_linarith [Nat.succ_pos Rmax])
  set ρ_cap : ℝ := ((2 : ℝ) ^ (-23 : ℤ) * α₂ ^ 2 / (200 * maxRank st.Γ)) * sc.ρ₂
  obtain ⟨Λ, ρ_new, _, hΛ_card, hreg_new, hρnew_lo, hρnew_hi, hΔ_flat⟩ :=
    lemma_2_6_step2_maximal_chang (ρ_cap := ρ_cap) hregR' hregB1 hT₀_sub hT₀_ne hρB1_hi
      (by
        have := sc.reg₂.left
        have := maxRank_pos st.Γ
        dsimp only [ρ_cap]
        positivity)
  obtain ⟨xStar, hxStar_gt⟩ := lemma_2_6_step3_density_increment hodd sc.reg₂ hreg_new hα_pos
    inter_subset_right (hρnew_hi.trans ((min_le_right _ _).trans (min_le_right _ _)))
    hα₂_lo hΔ_mass hΔ_flat
  have hΛ_lt_q : (Λ.card : ℝ) < (q : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_of_le hΛ_card)
  refine ⟨st.advance hreg_new (threeAPFree_image_sub hfree' xStar) ?_ ?_ ?_⟩
  · rw [dens_inter_image_sub]
    exact hxStar_gt.le.trans (dens_mono_left (inter_subset_inter inter_subset_left Subset.rfl))
  · cast_linarith [show (Γ_R ∪ Λ).card ≤ st.Γ.card + Λ.card from hΓR_card ▸ card_union_le Γ_R Λ,
      st.card_le, hΛ_lt_q, hq_lt]
  · have hDR_eq : maxRank Γ_R = maxRank st.Γ := by simp only [maxRank, hΓR_card]
    rw [hDR_eq] at hρR'_lo hρB1_lo hρnew_lo
    exact logb_new_radius_le sc hL₀ hL_le hlog_D st.reg.left hregR.left hregR'.left hregB1.left
      hreg_new.left (hρR_mem.elim (· ▸ le_rfl) (· ▸ sc.hρ₄_le_ρ₃)) hα₂_pos hlog_α₂
      (Nat.cast_pos.mpr (by omega)) (by linarith only [hk₂_lt11, hL_ge1])
      (Nat.cast_pos.mpr (Nat.succ_pos _)) hq_lt hΛ_lt_q st.log_rad_le hρR'_lo hρB1_lo hρnew_lo

private lemma density_increment_step [NeZero M] (hodd : Odd M) {α₀ L₀ : ℝ} {t : ℕ}
    (st : IterState n M α₀ L₀ t) (hL₀ : 1 ≤ L₀) (hα₀ : 0 < α₀)
    (hL₀_eq : L₀ = Real.logb 2 (2 / α₀)) :
    (∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ρ₂ ≤ 1 / 2 ∧ Real.logb 2 (1 / ρ₂) < (2 : ℝ) ^ 35 * L₀ ^ 2 ∧
      st.α ^ 2 * ((bohr st.Γ ρ₂).card : ℝ) < 32) ∨
    Nonempty (IterState n M α₀ L₀ (t + 1)) := by
  classical
  have ht := st.ht_lt hα₀ hL₀_eq
  have hα_pos := st.hα_pos hα₀
  have hα_le1 := st.hα_le1
  have hL_le := st.hL_le hα₀ hL₀_eq
  have hlog_D := st.hlog_D hL₀ ht
  obtain ⟨ρ₂, ⟨_, hρ₂_hi⟩, hreg₂, hlog_ρ2_raw⟩ :=
    exists_regularBohr_pow2_alpha st.Γ st.reg hα_pos hα_le1 hL_le hlog_D (k := 25) (m := 1)
      (by omega)
  have hlog_ρ2 : Real.logb 2 (st.ρ / ρ₂) < 34 + 89 * L₀ := by
    norm_num at hlog_ρ2_raw
    linarith only [hlog_ρ2_raw]
  by_cases hHB : 32 ≤ st.α ^ 2 * ((bohr st.Γ ρ₂).card : ℝ)
  · right
    obtain ⟨ρ₃, ⟨_, hρ₃_hi⟩, hreg₃, hlog_ρ3_raw⟩ :=
      exists_regularBohr_pow2_alpha st.Γ hreg₂ hα_pos hα_le1 hL_le hlog_D (k := 7) (m := 1)
        (by omega)
    obtain ⟨ρ₄, ⟨_, hρ₄_hi⟩, hreg₄, hlog_ρ4_raw⟩ :=
      exists_regularBohr_pow2_alpha st.Γ hreg₃ hα_pos hα_le1 hL_le hlog_D (k := 7) (m := 2)
        (by omega)
    have hlog_ρ3 : Real.logb 2 (ρ₂ / ρ₃) < 16 + 89 * L₀ := by
      norm_num at hlog_ρ3_raw
      linarith only [hlog_ρ3_raw]
    have hlog_ρ4 : Real.logb 2 (ρ₃ / ρ₄) < 16 + 90 * L₀ := by
      norm_num at hlog_ρ4_raw
      linarith only [hlog_ρ4_raw]
    simp only [pow_one, Nat.cast_ofNat] at hρ₂_hi hρ₃_hi
    simp only [Nat.cast_ofNat] at hρ₄_hi
    have hρ₄_le_ρ₃ : ρ₄ ≤ ρ₃ := hρ₄_hi.trans (mul_le_of_le_one_left hreg₃.left.le
      (regularBohr_eta_bounds st.Γ (c := (2 : ℝ) ^ (-7 : ℤ) * st.α ^ 2) (by positivity)
        (by nlinarith only [show (2 : ℝ) ^ (-7 : ℤ) ≤ 1 by norm_num, hα_pos, hα_le1])).2.2.2)
    have hstep_inc {ρ' : ℝ} (hreg' : IsRegularBohr st.Γ ρ')
        (hlog' : Real.logb 2 (1 / ρ') ≤ 2 + ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 10 * L₀)
        (hinc : ∃ x₀ ∈ st.B, (1 + (2 : ℝ) ^ (-22 : ℤ)) * st.α ≤
          dens (st.A ∩ (bohr st.Γ ρ').image (· + x₀)) (bohr st.Γ ρ')) :
        Nonempty (IterState n M α₀ L₀ (t + 1)) := by
      obtain ⟨x₀, _, hx₀⟩ := hinc
      exact ⟨st.advance hreg' (threeAPFree_image_sub st.free x₀) (by rwa [dens_inter_image_sub])
        (by
          have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ 58 * L₀ ^ 6 := by positivity
          cast_linarith [st.card_le, hnn])
        hlog'⟩
    rcases lemma_2_2_alignment_and_holder hodd st.reg st.free hreg₂ hreg₃ hreg₄ hα_pos
        hρ₂_hi hρ₃_hi hρ₄_hi hHB with hinc2 | hinc3 | ⟨x₀, hα₂_lo, _, hα₃_lo, _, hp₁_ge2, hconv⟩
    · exact hstep_inc hreg₂ (by
        rw [logb_one_div_eq_add_div st.reg.left hreg₂.left]
        cast_linarith [st.log_rad_le, hlog_ρ2, hL₀]) hinc2
    · exact hstep_inc hreg₃ (by
        rw [logb_one_div_eq_add_div st.reg.left hreg₃.left,
          logb_div_eq_add st.reg.left hreg₂.left hreg₃.left]
        cast_linarith [st.log_rad_le, hlog_ρ2, hlog_ρ3, hL₀]) hinc3
    · exact density_increment_main_pipeline hodd st
        ⟨ρ₂, ρ₃, ρ₄, hreg₂, hreg₃, hreg₄, hρ₂_hi, hρ₃_hi, hρ₄_hi, hρ₄_le_ρ₃,
          hlog_ρ2, hlog_ρ3, hlog_ρ4⟩
        hL₀ hα₀ hL_le hlog_D (threeAPFree_image_sub st.free x₀) hα₂_lo hα₃_lo hp₁_ge2 hconv
  · left
    push Not at hHB
    refine ⟨ρ₂, hreg₂.left, hreg₂.right.left.trans (by norm_num), ?_, hHB⟩
    rw [logb_one_div_eq_add_div st.reg.left hreg₂.left]
    have h1 : (t : ℝ) * (2 : ℝ) ^ 10 * L₀ ≤ (2 : ℝ) ^ 33 * L₀ ^ 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.le (by positivity))
        (by linarith only [hL₀])).trans_eq (by ring)
    linarith only [st.log_rad_le, hlog_ρ2, h1, one_le_pow₀ (n := 2) hL₀,
      le_self_pow₀ hL₀ (by decide : 2 ≠ 0)]

private lemma logb_card_lt_of_small_bohr [NeZero M] {Γ : Finset (Vec n M)} {ρ₂ α₀ L₀ : ℝ}
    (hL₀ : 1 ≤ L₀) (hα₀_pos : 0 < α₀) (hL₀_eq : L₀ = Real.logb 2 (2 / α₀))
    (hρ₂_pos : 0 < ρ₂) (hρ₂_le : ρ₂ ≤ 1 / 2)
    (hlog_ρ₂ : Real.logb 2 (1 / ρ₂) < (2 : ℝ) ^ 35 * L₀ ^ 2)
    (hΓ_lt : (Γ.card : ℝ) < (2 : ℝ) ^ 81 * L₀ ^ 7)
    (hsmall : α₀ ^ 2 * ((bohr Γ ρ₂).card : ℝ) < 32) :
    Real.logb 2 ((M : ℝ) ^ n) < (2 : ℝ) ^ 117 * L₀ ^ 9 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) n
  have hlog_B2 : Real.logb 2 ((bohr Γ ρ₂).card : ℝ) < 3 + 2 * L₀ := by
    have h1 := Real.logb_lt_logb one_lt_two (card_bohr_pos Γ hρ₂_pos.le)
      (show ((bohr Γ ρ₂).card : ℝ) < (2 : ℝ) ^ 3 * (2 / α₀) ^ 2 by
        rw [show (2 : ℝ) ^ 3 * (2 / α₀) ^ 2 = 32 / α₀ ^ 2 by ring,
          lt_div_iff₀ (sq_pos_of_pos hα₀_pos), mul_comm]
        exact hsmall)
    rw [logb_two_pow_mul (by positivity), Real.logb_pow, ← hL₀_eq] at h1
    norm_num at h1
    exact h1
  have hlog_dir : Real.logb 2 ((M : ℝ) ^ n) ≤
      Real.logb 2 ((bohr Γ ρ₂).card : ℝ) + (Γ.card : ℝ) * (1 + Real.logb 2 (1 / ρ₂)) := by
    have h1 := Real.logb_le_logb_of_le one_lt_two (by positivity)
      (card_bohr_ge_dirichlet Γ hρ₂_pos hρ₂_le)
    rw [Real.logb_mul hM_pos.ne' (by positivity), Real.logb_pow (b := 2) (x := ρ₂ / 2),
      Real.logb_div hρ₂_pos.ne' two_ne_zero, Real.logb_self_eq_one one_lt_two,
      show Real.logb 2 ρ₂ = -Real.logb 2 (1 / ρ₂) by rw [one_div, Real.logb_inv, neg_neg]] at h1
    linarith only [h1]
  have h1ρ₂_nn : 0 ≤ 1 + Real.logb 2 (1 / ρ₂) := by
    have hge1 : (1 : ℝ) ≤ 1 / ρ₂ := (one_le_div hρ₂_pos).mpr (by linarith only [hρ₂_le])
    linarith only [Real.logb_nonneg (b := 2) one_lt_two hge1]
  have hprod : (Γ.card : ℝ) * (1 + Real.logb 2 (1 / ρ₂)) ≤
      ((2 : ℝ) ^ 81 * L₀ ^ 7) * (1 + (2 : ℝ) ^ 35 * L₀ ^ 2) :=
    mul_le_mul hΓ_lt.le (by linarith only [hlog_ρ₂]) h1ρ₂_nn (by positivity)
  have h1_L9 : 1 ≤ L₀ ^ 9 := one_le_pow₀ hL₀
  have hnum_L9 := mul_lt_mul_of_pos_right
    (show (3 : ℝ) + 2 + (2 : ℝ) ^ 81 + (2 : ℝ) ^ 116 < (2 : ℝ) ^ 117 by norm_num)
    (lt_of_lt_of_le zero_lt_one h1_L9)
  linarith only [hlog_dir, hlog_B2, hprod, le_self_pow₀ hL₀ (by decide : 9 ≠ 0),
    pow_le_pow_right₀ hL₀ (by decide : 7 ≤ 9), h1_L9,
    show ((2 : ℝ) ^ 81 * L₀ ^ 7) * (1 + (2 : ℝ) ^ 35 * L₀ ^ 2) =
      (2 : ℝ) ^ 81 * L₀ ^ 7 + (2 : ℝ) ^ 116 * L₀ ^ 9 by ring, hnum_L9]

/-- Master iteration theorem (internal): proves Theorem 2.7(1) over `Fin n → ZMod M`. -/
public lemma master_kelleyMeka_threshold (hodd : Odd M) {A : Finset (Vec n M)} (hA : A.Nonempty)
    (hfree : ThreeAPFree (A : Set (Vec n M))) :
    Real.logb 2 ((M : ℝ) ^ n) <
      (2 : ℝ) ^ 117 * (Real.logb 2 (2 * (M : ℝ) ^ n / (A.card : ℝ))) ^ 9 := by
  have : NeZero M := ⟨hodd.pos.ne'⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) n
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hA_le_G : (A.card : ℝ) ≤ (M : ℝ) ^ n := by
    exact_mod_cast (card_le_univ A).trans_eq (card_vec n M)
  set α₀ : ℝ := (A.card : ℝ) / ((M : ℝ) ^ n)
  have hα₀_pos : 0 < α₀ := div_pos hA_pos hM_pos
  set L₀ : ℝ := Real.logb 2 (2 * (M : ℝ) ^ n / (A.card : ℝ))
  have hL₀_eq : L₀ = Real.logb 2 (2 / α₀) := by
    dsimp only [L₀, α₀]
    congr 1
    field_simp [hM_pos.ne', hA_pos.ne']
  have hL₀_ge1 : 1 ≤ L₀ := hL₀_eq ▸ one_le_logb_two_div hα₀_pos ((div_le_one hM_pos).mpr hA_le_G)
  set Tmax : ℕ := Nat.ceil ((2 : ℝ) ^ 23 * L₀)
  have hind : ∀ k ≤ Tmax, Nonempty (IterState n M α₀ L₀ (Tmax - k)) →
      Real.logb 2 ((M : ℝ) ^ n) < (2 : ℝ) ^ 117 * L₀ ^ 9 := by
    intro k
    induction k with
    | zero =>
      intro _ ⟨st⟩
      rw [Nat.sub_zero] at st
      linarith [st.ht_lt hα₀_pos hL₀_eq, Nat.le_ceil ((2 : ℝ) ^ 23 * L₀)]
    | succ k ih =>
      intro hk ⟨st⟩
      rcases density_increment_step hodd st hL₀_ge1 hα₀_pos hL₀_eq
        with ⟨ρ₂, hρ₂_pos, hρ₂_le, hlog_ρ₂, hsmall⟩ | hnext
      · exact logb_card_lt_of_small_bohr hL₀_ge1 hα₀_pos hL₀_eq hρ₂_pos hρ₂_le hlog_ρ₂
          (st.card_le.trans_lt ((mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
            (st.ht_lt hα₀_pos hL₀_eq) (by positivity)) (by positivity)).trans_eq (by ring)))
          ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα₀_pos.le (st.hα_ge hα₀_pos) 2)
            (Nat.cast_nonneg _)).trans_lt hsmall)
      · obtain ⟨st'⟩ := hnext
        exact ih (by omega) ⟨show Tmax - (k + 1) + 1 = Tmax - k by omega ▸ st'⟩
  refine hind Tmax le_rfl ⟨by
    rw [Nat.sub_self]
    refine ⟨∅, 1 / 4, A, isRegularBohr_empty (by norm_num) le_rfl, hfree, ?_, by simp, ?_⟩
    · simp only [α₀, dens, pow_zero, mul_one, bohr_empty, inter_univ, card_univ, card_vec,
        Nat.cast_pow, le_rfl]
    · simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [show (1 : ℝ) / (1 / 4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_two_pow,
        Nat.cast_ofNat]⟩

end Iteration

end Cslib.Combinatorics.Additive.KelleyMeka
