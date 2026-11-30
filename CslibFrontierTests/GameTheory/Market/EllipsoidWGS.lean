/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Market.EllipsoidWGS
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous WGS tâtonnement and ellipsoid WGS solver: checked witnesses

This test module imports only the public surface of `CslibFrontier.GameTheory.Market.EllipsoidWGS`
(no `import all`) and exercises every headline theorem on concrete instances:

1. **§6.1.2 Continuous Walrasian tâtonnement ODE (`Eq. (6.1)`) and WGS Lyapunov decay:**
   constructs an explicit degree-`0` homogeneous, Walras's-law, WGS excess-demand system `quadWGSZ`
   on `Fin 2` and an exact closed-form positive trajectory
   `p(t) = ![√(2 + exp (-t)), √(2 - exp (-t))]` solving
   `IsContinuousTatonnementOn quadWGSZ (fun g z => (![1/2, 1/2] : Fin 2 → ℝ) g * z) (Icc 0 1) p`,
   verifying strict Lyapunov decay `tatonnementLyapunov_strictAntiOn_of_not_isWalrasianEquilibrium`
   away from the equilibrium `![√2, √2]`.
2. **§6.7 Ellipsoid WGS method (`O(|G|^2 log(|G| / ε))` iterations):**
   verifies the polynomial inner-radius lower bound `wgsEllipsoidRadius_ge` and instantiates
   `CobbDouglasExchangeMarket.exists_ellipsoid_weakApproxEquilibrium` on an asymmetric 2-trader,
   2-good Cobb–Douglas exchange economy.
-/

public section

namespace CslibFrontierTests.GameTheory.Market.EllipsoidWGS

open Cslib.GameTheory.Market
open Finset Set

/-! ### 1. Exact continuous WGS tâtonnement trajectory and strict Lyapunov decay (`§6.1.2`) -/

/-- Explicit degree-`0` homogeneous, Walras's-law, WGS excess-demand map on `Fin 2`:
`Z p 0 = (p 1^2 - p 0^2) / (p 0 * √(p 0^2 + p 1^2))` and
`Z p 1 = (p 0^2 - p 1^2) / (p 1 * √(p 0^2 + p 1^2))`. -/
noncomputable def quadWGSZ (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(p 1 ^ 2 - p 0 ^ 2) / (p 0 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2)),
    (p 0 ^ 2 - p 1 ^ 2) / (p 1 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2))]

/-- Explicit positive trajectory `p(t) = ![√(2 + exp (-t)), √(2 - exp (-t))]` solving
`d(p_g)/dt = (1/2) * quadWGSZ (p t) g` on `[0, 1]`. -/
noncomputable def quadTraj (t : ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt (2 + Real.exp (-t)), Real.sqrt (2 - Real.exp (-t))]

theorem quadTraj_strict_lyapunov_decay :
    tatonnementLyapunov ![1 / 2, 1 / 2] ![Real.sqrt 2, Real.sqrt 2] (quadTraj 1) <
      tatonnementLyapunov ![1 / 2, 1 / 2] ![Real.sqrt 2, Real.sqrt 2] (quadTraj 0) := by
  have hH : IsHomogeneousDegZero quadWGSZ := by
    intro c hc p hp
    funext g
    have hsq : (c * p 0) ^ 2 + (c * p 1) ^ 2 = c ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by ring
    have hrt : Real.sqrt ((c * p 0) ^ 2 + (c * p 1) ^ 2) =
        c * Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
      rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    have hsum_pos : 0 < Real.sqrt (p 0 ^ 2 + p 1 ^ 2) :=
      Real.sqrt_pos.2 (by nlinarith [hp 0, hp 1])
    fin_cases g
    · change ((c * p 1) ^ 2 - (c * p 0) ^ 2) /
          ((c * p 0) * Real.sqrt ((c * p 0) ^ 2 + (c * p 1) ^ 2)) =
        (p 1 ^ 2 - p 0 ^ 2) / (p 0 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2))
      rw [hrt]; field_simp [hc.ne', (hp 0).ne', hsum_pos.ne']
    · change ((c * p 0) ^ 2 - (c * p 1) ^ 2) /
          ((c * p 1) * Real.sqrt ((c * p 0) ^ 2 + (c * p 1) ^ 2)) =
        (p 0 ^ 2 - p 1 ^ 2) / (p 1 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2))
      rw [hrt]; field_simp [hc.ne', (hp 1).ne', hsum_pos.ne']
  have hW : SatisfiesWalrasLaw quadWGSZ := by
    intro p hp
    have hrt : 0 < Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := Real.sqrt_pos.2 (by nlinarith [hp 0, hp 1])
    rw [expenditure_eq_sum, Fin.sum_univ_two]
    simp only [quadWGSZ, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    field_simp [(hp 0).ne', (hp 1).ne', hrt.ne']
    ring
  have hmono_fn : ∀ {x y₁ y₂ : ℝ}, 0 < x → 0 < y₁ → y₁ ≤ y₂ →
      (y₁ ^ 2 - x ^ 2) / (x * Real.sqrt (x ^ 2 + y₁ ^ 2)) ≤
        (y₂ ^ 2 - x ^ 2) / (x * Real.sqrt (x ^ 2 + y₂ ^ 2)) := by
    intro x y₁ y₂ hx hy₁ hy
    set r₁ := Real.sqrt (x ^ 2 + y₁ ^ 2)
    set r₂ := Real.sqrt (x ^ 2 + y₂ ^ 2)
    have hr₁_pos : 0 < r₁ := Real.sqrt_pos.2 (by nlinarith)
    have hr₂_pos : 0 < r₂ := Real.sqrt_pos.2 (by nlinarith)
    have hr_le : r₁ ≤ r₂ := Real.sqrt_le_sqrt (by nlinarith)
    have hdecomp : ∀ (y r : ℝ), 0 < r → r ^ 2 = x ^ 2 + y ^ 2 →
        (y ^ 2 - x ^ 2) / (x * r) = (r - 2 * x ^ 2 / r) / x := fun y r hr hsq => by
      field_simp [hx.ne', hr.ne']
      nlinarith
    rw [hdecomp y₁ r₁ hr₁_pos (Real.sq_sqrt (by positivity)),
      hdecomp y₂ r₂ hr₂_pos (Real.sq_sqrt (by positivity))]
    refine div_le_div_of_nonneg_right ?_ hx.le
    have hinv : 2 * x ^ 2 / r₂ ≤ 2 * x ^ 2 / r₁ :=
      div_le_div_of_nonneg_left (by positivity) hr₁_pos hr_le
    linarith
  have hWGS : IsWeakGrossSubstitutes quadWGSZ := by
    intro p p' hp hle g hfg
    fin_cases g
    · have h0 : p' 0 = p 0 := hfg
      change (p 1 ^ 2 - p 0 ^ 2) / (p 0 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) ≤
        (p' 1 ^ 2 - p' 0 ^ 2) / (p' 0 * Real.sqrt (p' 0 ^ 2 + p' 1 ^ 2))
      rw [h0]
      exact hmono_fn (hp 0) (hp 1) (hle 1)
    · have h1 : p' 1 = p 1 := hfg
      change (p 0 ^ 2 - p 1 ^ 2) / (p 1 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) ≤
        (p' 0 ^ 2 - p' 1 ^ 2) / (p' 1 * Real.sqrt (p' 0 ^ 2 + p' 1 ^ 2))
      rw [h1, add_comm (p 0 ^ 2), add_comm (p' 0 ^ 2)]
      exact hmono_fn (hp 1) (hp 0) (hle 0)
  have heq : IsWalrasianEquilibrium quadWGSZ ![Real.sqrt 2, Real.sqrt 2] :=
    ⟨fun g => by fin_cases g <;> exact Real.sqrt_pos.2 two_pos,
      fun g => by fin_cases g <;> simp [quadWGSZ]⟩
  have hpos_t : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 2 - Real.exp (-t) := fun t ht => by
    have hle1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
    linarith
  have hpos_traj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ g : Fin 2, 0 < quadTraj t g := fun t ht g => by
    fin_cases g
    · exact Real.sqrt_pos.2 (by linarith [Real.exp_pos (-t)])
    · exact Real.sqrt_pos.2 (hpos_t t ht)
  have hode : IsContinuousTatonnementOn quadWGSZ
      (fun g z => (![1 / 2, 1 / 2] : Fin 2 → ℝ) g * z) (Icc 0 1) quadTraj := by
    intro t ht g
    have he_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have h2p : 0 < 2 + Real.exp (-t) := by linarith
    have h2m : 0 < 2 - Real.exp (-t) := hpos_t t ht
    have hsq_sum : (quadTraj t 0) ^ 2 + (quadTraj t 1) ^ 2 = 4 := by
      simp only [quadTraj, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        Real.sq_sqrt h2p.le, Real.sq_sqrt h2m.le]
      ring
    have hrt4 : Real.sqrt ((quadTraj t 0) ^ 2 + (quadTraj t 1) ^ 2) = 2 := by
      rw [hsq_sum, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hderiv_neg_exp : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      have h1 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg
      simpa only [Function.comp_def, mul_neg_one] using h1
    fin_cases g
    · have hinner : HasDerivAt (fun s => 2 + Real.exp (-s)) (-Real.exp (-t)) t :=
        hderiv_neg_exp.const_add 2
      have hsqrt := hinner.sqrt h2p.ne'
      have hval : (1 / 2 : ℝ) * (((quadTraj t 1) ^ 2 - (quadTraj t 0) ^ 2) /
            (quadTraj t 0 * Real.sqrt ((quadTraj t 0) ^ 2 + (quadTraj t 1) ^ 2))) =
          -Real.exp (-t) / (2 * Real.sqrt (2 + Real.exp (-t))) := by
        rw [hrt4]
        simp only [quadTraj, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          Real.sq_sqrt h2m.le, Real.sq_sqrt h2p.le]
        field_simp [(Real.sqrt_pos.2 h2p).ne']; ring
      change HasDerivAt (fun s => Real.sqrt (2 + Real.exp (-s)))
        ((1 / 2 : ℝ) * (((quadTraj t 1) ^ 2 - (quadTraj t 0) ^ 2) /
          (quadTraj t 0 * Real.sqrt ((quadTraj t 0) ^ 2 + (quadTraj t 1) ^ 2)))) t
      rwa [hval]
    · have hinner : HasDerivAt (fun s => 2 - Real.exp (-s)) (Real.exp (-t)) t := by
        simpa only [neg_neg] using hderiv_neg_exp.const_sub 2
      have hsqrt := hinner.sqrt h2m.ne'
      have hval : (1 / 2 : ℝ) * (((quadTraj t 0) ^ 2 - (quadTraj t 1) ^ 2) /
            (quadTraj t 1 * Real.sqrt ((quadTraj t 0) ^ 2 + (quadTraj t 1) ^ 2))) =
          Real.exp (-t) / (2 * Real.sqrt (2 - Real.exp (-t))) := by
        rw [hrt4]
        simp only [quadTraj, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          Real.sq_sqrt h2p.le, Real.sq_sqrt h2m.le]
        field_simp [(Real.sqrt_pos.2 h2m).ne']; ring
      change HasDerivAt (fun s => Real.sqrt (2 - Real.exp (-s)))
        ((1 / 2 : ℝ) * (((quadTraj t 0) ^ 2 - (quadTraj t 1) ^ 2) /
          (quadTraj t 1 * Real.sqrt ((quadTraj t 0) ^ 2 + (quadTraj t 1) ^ 2)))) t
      rwa [hval]
  refine tatonnementLyapunov_strictAntiOn_of_not_isWalrasianEquilibrium hH hW hWGS heq hode
    (fun g => by fin_cases g <;> norm_num) hpos_traj (fun t ht hq => ?_)
    (by simp) (by simp) zero_lt_one
  have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hle0 := hq.2 1
  have h2p : 0 < 2 + Real.exp (-t) := by linarith [Real.exp_pos (-t)]
  have h2m : 0 < 2 - Real.exp (-t) := hpos_t t htIcc
  have hnum_pos : 0 < (quadTraj t 0) ^ 2 - (quadTraj t 1) ^ 2 := by
    simp only [quadTraj, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      Real.sq_sqrt h2p.le, Real.sq_sqrt h2m.le]
    linarith [Real.exp_pos (-t)]
  have hden_pos : 0 < quadTraj t 1 * Real.sqrt ((quadTraj t 0) ^ 2 + (quadTraj t 1) ^ 2) :=
    mul_pos (hpos_traj t htIcc 1)
      (Real.sqrt_pos.2 (by nlinarith [hpos_traj t htIcc 0, hpos_traj t htIcc 1]))
  have hgt0 : 0 < quadWGSZ (quadTraj t) 1 := div_pos hnum_pos hden_pos
  linarith

/-! ### 2. Ellipsoid WGS method on an asymmetric Cobb–Douglas exchange economy (`§6.7`) -/

/-- Asymmetric 2-trader, 2-good Cobb–Douglas exchange economy. -/
noncomputable def asymCDMarket : CobbDouglasExchangeMarket (Fin 2) (Fin 2) where
  endowment := ![![2, 1], ![1, 3]]
  weight := ![![1 / 4, 3 / 4], ![2 / 3, 1 / 3]]
  endowment_nonneg i g := by fin_cases i <;> fin_cases g <;> norm_num
  weight_nonneg i g := by fin_cases i <;> fin_cases g <;> norm_num
  sum_weight i := by fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num

theorem asymCDMarket_ellipsoid_approx_equilibrium {N : ℕ}
    (hN : 2 * (Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) + 1) *
      Real.log (Real.sqrt (Fintype.card (Fin 2) : ℝ) /
        wgsEllipsoidRadius (Fintype.card (Fin 2)) ((1 / 2 : ℝ) / 3) ((1 / 2 : ℝ) / 3)) < N) :
    let W := asymCDMarket.toExchangeMarket.totalSupply
    let Z' : (Fin 2 → ℝ) → Fin 2 → ℝ := fun p g =>
      asymCDMarket.excessDemandFn (fun l => p l / W l) g / W g
    let η : ℝ := (1 / 2 : ℝ) / 3
    let R : ℝ := Real.sqrt (Fintype.card (Fin 2) : ℝ)
    ∃ k ≤ N,
      let pk : Fin 2 → ℝ :=
        (Cslib.Algorithms.Ellipsoid.run (wgsEllipsoidOracle Z' η)
          ((R ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ => 1 / 2) k).center
      asymCDMarket.toExchangeMarket.IsWeakApproxEquilibrium (1 + (1 / 2 : ℝ))
        (fun g => pk g / W g) :=
  asymCDMarket.exists_ellipsoid_weakApproxEquilibrium
    (fun g => by
      fin_cases g <;>
        simp [asymCDMarket, ExchangeMarket.totalSupply_eq_sum, Fin.sum_univ_two] <;> norm_num)
    (by norm_num) (by norm_num) hN

theorem wgsEllipsoidRadius_concrete_bound :
    (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 3 / (3456 * (2 : ℝ) ^ 6) ≤
      wgsEllipsoidRadius 2 (1 / 2) (1 / 2) :=
  wgsEllipsoidRadius_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end CslibFrontierTests.GameTheory.Market.EllipsoidWGS
