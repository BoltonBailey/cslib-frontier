/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.NetworkUtilityMax
public import Mathlib.Algebra.Module.LinearMap.Defs
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global trajectory existence and uniqueness for projected dual congestion control

This module closes the Carathéodory trajectory well-posedness gap for Section 22.1 of
[OzdaglarSrikant2007] (pp. 575–578; Eqs. (22.13)–(22.15) and (22.21)):

1. **Monotonicity of `projDrift` and global uniqueness**:
   `sub_mul_projDrift_sub_le` establishes `(p - q) * (projDrift a p - projDrift b q) ≤
   (p - q) * (a - b)` for `0 ≤ p, q`. Applied to the quadratic Lyapunov distance between two
   Carathéodory trajectories, `eqOn_of_monotone_projDrift_traj` proves global uniqueness on
   `[0, ∞)` whenever the unprojected excess-demand drift is monotone (covering wireline fixed-bid,
   wireline myopic, and wireless Max-Weight trajectories).
2. **Projected Euler + diagonal Arzelà–Ascoli global existence engine**:
   For any bounded continuous arrival map `g` on the nonnegative orthant, constant baseline
   capacity `c₀`, linear service map `svc : (S → ℝ) →ₗ[ℝ] (L → ℝ)`, compact convex nonempty
   selection set `K`, and maximizing selector `sel p ∈ K` of `∑ l, p l * svc f l`,
   `exists_projDrift_trajectory_of_compactSelection` constructs a globally Lipschitz Carathéodory
   trajectory `p : ℝ → L → ℝ` on `[0, ∞)` and a maximizing selection `f : ℝ → S → ℝ` solving
   `p_l(t) = p_l(0) + ∫_0^t projDrift (g (p s) l - (c₀ l + svc (f s) l)) (p s l) ds` as the
   uniform-on-compacts limit of a subsequence of explicit projected Euler interpolants
   `projEulerInterp (projEulerSeq ...)`.
3. **Wireline fixed-bid and myopic global existence, uniqueness, and unconditional convergence**:
   * **Fixed bids** (`x_r = w_r / q_r`, Eqs. (22.13)–(22.14)):
     `NetworkUtilityModel.exists_isDualPriceTrajectory_of_fixedBids`,
     `IsDualPriceTrajectory.eqOn_of_fixedBids`, and
     `exists_isDualPriceTrajectory_tendsto_of_fixedBids` yield unconditional global existence,
     uniqueness, and convergence on `[0, ∞)` from every nonnegative initial price `p₀` with
     strictly positive route prices `0 < M.routePrice p₀ r`.
   * **Myopic rate control** (`U'_r(x_r) ≤ q_r` with equality at `0 < x_r`, Eqs. (22.13), (22.15)):
     using `clampedMyopicRate` and the automatic route-price barrier,
     `NetworkUtilityModel.exists_isDualPriceTrajectory_of_myopic`,
     `IsDualPriceTrajectory.eqOn_of_myopic`, and
     `exists_isDualPriceTrajectory_tendsto_of_myopic` yield unconditional global existence,
     uniqueness, and convergence for arbitrary strictly concave admissible utilities without
     requiring strong concavity or Lipschitz inverse demand.

## Main definitions

* `Cslib.GameTheory.projEulerSeq`, `projEulerInterp`: explicit projected Euler sequence and
  piecewise-linear interpolant on the nonnegative orthant.
* `Cslib.GameTheory.clampedMyopicRate`: bounded continuous myopic rate response on `[0, X]` for a
  strictly concave admissible utility.

## Main results

* `Cslib.GameTheory.sub_mul_projDrift_sub_le`, `eqOn_of_monotone_projDrift_traj`: monotonicity
  and global uniqueness for projected orthant Carathéodory trajectories.
* `Cslib.GameTheory.exists_projDrift_trajectory_of_compactSelection`: global Carathéodory
  trajectory existence via projected Euler and diagonal Arzelà–Ascoli.
* `Cslib.GameTheory.NetworkUtilityModel.exists_isDualPriceTrajectory_of_fixedBids`,
  `IsDualPriceTrajectory.eqOn_of_fixedBids`,
  `exists_isDualPriceTrajectory_tendsto_of_fixedBids`: unconditional fixed-bid well-posedness and
  convergence ([OzdaglarSrikant2007], §22.1, Eqs. (22.13)–(22.14), pp. 575–576).
* `Cslib.GameTheory.NetworkUtilityModel.exists_isDualPriceTrajectory_of_myopic`,
  `IsDualPriceTrajectory.eqOn_of_myopic`,
  `exists_isDualPriceTrajectory_tendsto_of_myopic`: unconditional myopic well-posedness and
  convergence ([OzdaglarSrikant2007], §22.1, Eqs. (22.13), (22.15), pp. 575–576).

## References

* [OzdaglarSrikant2007]
-/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction NNReal Topology

namespace Cslib.GameTheory

/-! ### Part 1: Monotonicity of `projDrift` and global uniqueness -/

/-- Two-point monotonicity inequality for the orthant projection `projDrift`: for `0 ≤ p` and
`0 ≤ q`, `(p - q) * (projDrift a p - projDrift b q) ≤ (p - q) * (a - b)`. -/
theorem sub_mul_projDrift_sub_le {a b p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p - q) * (projDrift a p - projDrift b q) ≤ (p - q) * (a - b) := by
  have h1 : (p - q) * projDrift a p ≤ (p - q) * a := mul_projDrift_le hp hq
  have h2 : (q - p) * projDrift b q ≤ (q - p) * b := mul_projDrift_le hq hp
  linarith

/-- Global uniqueness of Carathéodory projected-orthant trajectories under a monotone unprojected
drift: if `p₁ 0 = p₂ 0` and `∑ l, (p₁ s l - p₂ s l) * (F₁ s l - F₂ s l) ≤ 0` for all `s ≥ 0`, then
`p₁ t = p₂ t` for all `t ≥ 0`. -/
theorem eqOn_of_monotone_projDrift_traj {L : Type*} [Fintype L]
    {p₁ p₂ F₁ F₂ : ℝ → L → ℝ}
    (hp₁0 : ∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ p₁ t l)
    (hp₂0 : ∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ p₂ t l)
    (hp₁ : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => projDrift (F₁ s l) (p₁ s l)) volume 0 t ∧
        p₁ t l = p₁ 0 l + ∫ s in (0 : ℝ)..t, projDrift (F₁ s l) (p₁ s l))
    (hp₂ : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => projDrift (F₂ s l) (p₂ s l)) volume 0 t ∧
        p₂ t l = p₂ 0 l + ∫ s in (0 : ℝ)..t, projDrift (F₂ s l) (p₂ s l))
    (hinit : p₁ 0 = p₂ 0)
    (hmono : ∀ s ∈ Ici (0 : ℝ), ∑ l, (p₁ s l - p₂ s l) * (F₁ s l - F₂ s l) ≤ 0) :
    ∀ t ∈ Ici (0 : ℝ), p₁ t = p₂ t := by
  let q : ℝ → L → ℝ := fun t l => p₁ t l - p₂ t l
  let dq : ℝ → L → ℝ := fun s l => projDrift (F₁ s l) (p₁ s l) - projDrift (F₂ s l) (p₂ s l)
  have hq_traj : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => dq s l) volume 0 t ∧
        q t l = q 0 l + ∫ s in (0 : ℝ)..t, dq s l := fun l t ht => by
    refine ⟨(hp₁ l t ht).1.sub (hp₂ l t ht).1, ?_⟩
    rw [intervalIntegral.integral_sub (hp₁ l t ht).1 (hp₂ l t ht).1]
    dsimp only [q]
    linarith [(hp₁ l t ht).2, (hp₂ l t ht).2]
  intro t ht
  obtain ⟨hint, heq⟩ := lyapunov_sub_eq_integral (pStar := (0 : L → ℝ)) hq_traj le_rfl ht
  simp only [Pi.zero_apply] at heq hint
  have hq0_eq : q 0 = 0 := funext fun l => by simp [q, hinit]
  have hV0 : lyapunov (0 : L → ℝ) (q 0) = 0 := by rw [hq0_eq, lyapunov_eq_zero_iff]
  have hint_nonpos : ∫ s in (0 : ℝ)..t, ∑ l, (q s l - 0) * dq s l ≤ 0 := by
    have hle := intervalIntegral.integral_mono_on ht hint intervalIntegrable_const fun s hs => by
      have hs0 : s ∈ Ici (0 : ℝ) := hs.1
      calc ∑ l, (q s l - 0) * dq s l
          = ∑ l, (p₁ s l - p₂ s l) * (projDrift (F₁ s l) (p₁ s l) - projDrift (F₂ s l) (p₂ s l)) :=
            Finset.sum_congr rfl fun l _ => by simp [q, dq]
        _ ≤ ∑ l, (p₁ s l - p₂ s l) * (F₁ s l - F₂ s l) :=
            Finset.sum_le_sum fun l _ => sub_mul_projDrift_sub_le (hp₁0 s hs0 l) (hp₂0 s hs0 l)
        _ ≤ 0 := hmono s hs0
    rwa [intervalIntegral.integral_zero] at hle
  have hVt0 : lyapunov (0 : L → ℝ) (q t) = 0 :=
    le_antisymm (by linarith) (lyapunov_nonneg 0 (q t))
  have hqt0 : q t = 0 := lyapunov_eq_zero_iff.mp hVt0
  funext l
  have hl := congrFun hqt0 l
  simp only [q, Pi.zero_apply, sub_eq_zero] at hl
  exact hl

/-! ### Part 2: Explicit projected Euler and diagonal Arzelà–Ascoli existence engine -/

/-- Explicit projected Euler sequence with step size `h` on the nonnegative orthant:
`p_{k + 1, l} = max 0 (p_{k, l} + h * (g (p_k) l - (c₀ l + svc (sel p_k) l)))`. -/
@[expose] noncomputable def projEulerSeq {L S : Type*}
    (g : (L → ℝ) → L → ℝ) (c₀ : L → ℝ) (svc : (S → ℝ) →ₗ[ℝ] (L → ℝ))
    (sel : (L → ℝ) → (S → ℝ)) (p₀ : L → ℝ) (h : ℝ) : ℕ → L → ℝ
  | 0 => p₀
  | k + 1 => fun l =>
      let pk := projEulerSeq g c₀ svc sel p₀ h k
      max 0 (pk l + h * (g pk l - (c₀ l + svc (sel pk) l)))

/-- Piecewise-linear interpolation of an Euler sequence `seq` with uniform step size `h > 0`,
extended constantly by `seq 0` for `t ≤ 0`. -/
@[expose] noncomputable def projEulerInterp {L : Type*}
    (seq : ℕ → L → ℝ) (h t : ℝ) (l : L) : ℝ :=
  if t ≤ 0 then seq 0 l
  else
    let k : ℕ := Nat.floor (t / h)
    let θ : ℝ := t / h - (k : ℝ)
    (1 - θ) * seq k l + θ * seq (k + 1) l

private theorem projEulerSeq_nonneg {L S : Type*}
    (g : (L → ℝ) → L → ℝ) (c₀ : L → ℝ) (svc : (S → ℝ) →ₗ[ℝ] (L → ℝ))
    (sel : (L → ℝ) → (S → ℝ)) {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l) (h : ℝ) :
    ∀ k l, 0 ≤ projEulerSeq g c₀ svc sel p₀ h k l
  | 0, l => hp₀ l
  | _ + 1, _ => le_max_left 0 _

private theorem abs_max_zero_add_sub_le {a d h B : ℝ} (ha : 0 ≤ a) (hh : 0 < h)
    (hd : |d| ≤ B) : |max 0 (a + h * d) - a| ≤ h * B := by
  rcases le_or_gt 0 (a + h * d) with hpos | hneg
  · rw [max_eq_right hpos, add_sub_cancel_left, abs_mul, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left hd hh.le
  · rw [max_eq_left hneg.le, zero_sub, abs_neg, abs_of_nonneg ha]
    have h1 : a ≤ h * (-d) := by linarith
    have h2 : -d ≤ B := (neg_le_abs d).trans hd
    have h3 : h * (-d) ≤ h * B := mul_le_mul_of_nonneg_left h2 hh.le
    linarith

private theorem projEulerInterp_zero {L : Type*} (seq : ℕ → L → ℝ) (h : ℝ) :
    projEulerInterp seq h 0 = seq 0 := by
  funext l
  simp [projEulerInterp]

private theorem projEulerInterp_nat_mul {L : Type*} (seq : ℕ → L → ℝ) {h : ℝ} (hh : 0 < h)
    (k : ℕ) (l : L) : projEulerInterp seq h ((k : ℝ) * h) l = seq k l := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [projEulerInterp]
  · have hpos : 0 < (k : ℝ) * h := mul_pos (Nat.cast_pos.mpr hk) hh
    simp only [projEulerInterp, not_le.mpr hpos, ↓reduceIte, mul_div_cancel_right₀ _ hh.ne',
      Nat.floor_natCast, sub_self, sub_zero, one_mul, zero_mul, add_zero]

private theorem projEulerInterp_nonneg {L : Type*} {seq : ℕ → L → ℝ}
    (hseq : ∀ k l, 0 ≤ seq k l) {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (l : L) :
    0 ≤ projEulerInterp seq h t l := by
  unfold projEulerInterp
  split_ifs with hle
  · exact hseq 0 l
  · have hdiv : 0 ≤ t / h := div_nonneg ht hh.le
    have hθ0 : 0 ≤ t / h - (Nat.floor (t / h) : ℝ) := sub_nonneg.mpr (Nat.floor_le hdiv)
    have hθ1 : t / h - (Nat.floor (t / h) : ℝ) ≤ 1 := by
      linarith [Nat.lt_floor_add_one (t / h)]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) (hseq _ l)) (mul_nonneg hθ0 (hseq _ l))

private theorem sum_Ico_succ_sub_self (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show a + (m + 1) = (a + m) + 1 by omega, Finset.sum_Ico_succ_top (Nat.le_add_right a m),
      ih]
    ring

private theorem abs_seq_sub_le_of_step {L : Type*} {seq : ℕ → L → ℝ} {C : ℝ}
    (hstep : ∀ k l, |seq (k + 1) l - seq k l| ≤ C) {a b : ℕ} (hab : a ≤ b) (l : L) :
    |seq b l - seq a l| ≤ ((b - a : ℕ) : ℝ) * C := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : seq (a + (m + 1)) l - seq a l =
        (seq (a + m + 1) l - seq (a + m) l) + (seq (a + m) l - seq a l) := by
      rw [← Nat.add_assoc]; ring
    rw [hsplit]
    calc |seq (a + m + 1) l - seq (a + m) l + (seq (a + m) l - seq a l)|
        ≤ |seq (a + m + 1) l - seq (a + m) l| + |seq (a + m) l - seq a l| := abs_add_le _ _
      _ ≤ C + (m : ℝ) * C := add_le_add (hstep (a + m) l) ih
      _ = ((m + 1 : ℕ) : ℝ) * C := by push_cast; ring

private theorem abs_projEulerInterp_sub_le_of_le {L : Type*} {seq : ℕ → L → ℝ} {h B : ℝ}
    (hh : 0 < h) (hstep : ∀ k l, |seq (k + 1) l - seq k l| ≤ h * B)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (l : L) :
    |projEulerInterp seq h t l - projEulerInterp seq h s l| ≤ B * (t - s) := by
  have hformula : ∀ u : ℝ, 0 ≤ u →
      projEulerInterp seq h u l =
        (1 - (u / h - (Nat.floor (u / h) : ℝ))) * seq (Nat.floor (u / h)) l +
        (u / h - (Nat.floor (u / h) : ℝ)) * seq (Nat.floor (u / h) + 1) l := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hpos
    · simp [projEulerInterp]
    · simp [projEulerInterp, not_le.mpr hpos]
  rw [hformula t (hs.trans hst), hformula s hs]
  set k₁ : ℕ := Nat.floor (s / h)
  set k₂ : ℕ := Nat.floor (t / h)
  set θ₁ : ℝ := s / h - (k₁ : ℝ)
  set θ₂ : ℝ := t / h - (k₂ : ℝ)
  have hθ₁0 : 0 ≤ θ₁ := sub_nonneg.mpr (Nat.floor_le (div_nonneg hs hh.le))
  have hθ₁1 : θ₁ ≤ 1 := by dsimp only [θ₁, k₁]; linarith [Nat.lt_floor_add_one (s / h)]
  have hθ₂0 : 0 ≤ θ₂ := sub_nonneg.mpr (Nat.floor_le (div_nonneg (hs.trans hst) hh.le))
  have hθ₂1 : θ₂ ≤ 1 := by dsimp only [θ₂, k₂]; linarith [Nat.lt_floor_add_one (t / h)]
  have hk_le : k₁ ≤ k₂ := Nat.floor_mono (div_le_div_of_nonneg_right hst hh.le)
  rcases eq_or_lt_of_le hk_le with heq | hlt
  · rw [heq]
    have hdiff : ((1 - θ₂) * seq k₂ l + θ₂ * seq (k₂ + 1) l) -
        ((1 - θ₁) * seq k₂ l + θ₁ * seq (k₂ + 1) l) =
        ((t - s) / h) * (seq (k₂ + 1) l - seq k₂ l) := by
      have hθ : θ₂ - θ₁ = (t - s) / h := by
        dsimp only [θ₁, θ₂]; rw [heq]; ring
      calc ((1 - θ₂) * seq k₂ l + θ₂ * seq (k₂ + 1) l) -
              ((1 - θ₁) * seq k₂ l + θ₁ * seq (k₂ + 1) l)
          = (θ₂ - θ₁) * (seq (k₂ + 1) l - seq k₂ l) := by ring
        _ = ((t - s) / h) * (seq (k₂ + 1) l - seq k₂ l) := by rw [hθ]
    rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hst) hh.le)]
    calc (t - s) / h * |seq (k₂ + 1) l - seq k₂ l|
        ≤ (t - s) / h * (h * B) :=
          mul_le_mul_of_nonneg_left (hstep k₂ l) (div_nonneg (sub_nonneg.mpr hst) hh.le)
      _ = B * (t - s) := by field_simp [hh.ne']
  · have hsplit : ((1 - θ₂) * seq k₂ l + θ₂ * seq (k₂ + 1) l) -
        ((1 - θ₁) * seq k₁ l + θ₁ * seq (k₁ + 1) l) =
        θ₂ * (seq (k₂ + 1) l - seq k₂ l) +
        (seq k₂ l - seq (k₁ + 1) l) +
        (1 - θ₁) * (seq (k₁ + 1) l - seq k₁ l) := by ring
    rw [hsplit]
    have h1 : |θ₂ * (seq (k₂ + 1) l - seq k₂ l)| ≤ θ₂ * (h * B) := by
      rw [abs_mul, abs_of_nonneg hθ₂0]
      exact mul_le_mul_of_nonneg_left (hstep k₂ l) hθ₂0
    have h2 : |seq k₂ l - seq (k₁ + 1) l| ≤ ((k₂ - (k₁ + 1) : ℕ) : ℝ) * (h * B) :=
      abs_seq_sub_le_of_step hstep hlt l
    have h3 : |(1 - θ₁) * (seq (k₁ + 1) l - seq k₁ l)| ≤ (1 - θ₁) * (h * B) := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ₁1)]
      exact mul_le_mul_of_nonneg_left (hstep k₁ l) (sub_nonneg.mpr hθ₁1)
    have htri : |θ₂ * (seq (k₂ + 1) l - seq k₂ l) + (seq k₂ l - seq (k₁ + 1) l) +
          (1 - θ₁) * (seq (k₁ + 1) l - seq k₁ l)| ≤
        |θ₂ * (seq (k₂ + 1) l - seq k₂ l)| + |seq k₂ l - seq (k₁ + 1) l| +
          |(1 - θ₁) * (seq (k₁ + 1) l - seq k₁ l)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hcast : ((k₂ - (k₁ + 1) : ℕ) : ℝ) = (k₂ : ℝ) - ((k₁ : ℝ) + 1) := by
      rw [Nat.cast_sub hlt]
      push_cast
      ring
    have hsum : θ₂ * (h * B) + ((k₂ - (k₁ + 1) : ℕ) : ℝ) * (h * B) + (1 - θ₁) * (h * B) =
        B * (t - s) := by
      rw [hcast]
      dsimp only [θ₁, θ₂]
      field_simp [hh.ne']
      ring
    linarith

private theorem abs_projEulerInterp_sub_le {L : Type*} {seq : ℕ → L → ℝ} {h B : ℝ}
    (hh : 0 < h) (hstep : ∀ k l, |seq (k + 1) l - seq k l| ≤ h * B)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (l : L) :
    |projEulerInterp seq h t l - projEulerInterp seq h s l| ≤ B * |t - s| := by
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact abs_projEulerInterp_sub_le_of_le hh hstep hs hst l
  · rw [abs_sub_comm (projEulerInterp seq h t l), abs_sub_comm t s,
      abs_of_nonneg (sub_nonneg.mpr hts)]
    exact abs_projEulerInterp_sub_le_of_le hh hstep ht hts l

/-- Single-interval Arzelà–Ascoli extraction on `[0, T]` for uniformly Lipschitz functions. -/
private theorem exists_subseq_tendstoUniformly_Icc {L : Type*} [Finite L]
    {u : ℕ → ℝ → L → ℝ} {p₀ : L → ℝ} {B T : ℝ} (hB : 0 ≤ B)
    (hu0 : ∀ n, u n 0 = p₀)
    (hlip : ∀ n l, ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), |u n t l - u n s l| ≤ B * |t - s|)
    (φ : ℕ → ℕ) :
    ∃ (ψ : ℕ → ℕ) (g : Icc (0 : ℝ) T → L → ℝ), StrictMono ψ ∧
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t : Icc (0 : ℝ) T, ∀ l, |u (φ (ψ n)) t.val l - g t l| < ε := by
  let : Fintype L := Fintype.ofFinite L
  have hdist_u : ∀ (n : ℕ) (x y : Icc (0 : ℝ) T),
      dist (u (φ n) x.val) (u (φ n) y.val) ≤ B * dist x y := by
    intro n x y
    rw [dist_pi_le_iff (mul_nonneg hB dist_nonneg)]
    intro l
    simpa only [Real.dist_eq, Subtype.dist_eq] using hlip (φ n) l y.val y.prop.1 x.val x.prop.1
  have hbound_eps : ∀ {a ε : ℝ}, 0 < ε → a < ε / (B + 1) → B * a < ε := by
    intro a ε hε ha
    have hB1 : (0 : ℝ) < B + 1 := by linarith
    have hmul : (B + 1) * (ε / (B + 1)) = ε := mul_div_cancel₀ ε hB1.ne'
    rcases eq_or_lt_of_le hB with rfl | hBpos
    · simpa using hε
    · have h1 : B * a < B * (ε / (B + 1)) := mul_lt_mul_of_pos_left ha hBpos
      have h2 : B * (ε / (B + 1)) ≤ (B + 1) * (ε / (B + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le hB1.le)
      linarith
  let f : ℕ → BoundedContinuousFunction (Icc (0 : ℝ) T) (L → ℝ) := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => u (φ n) x.val, continuous_iff_continuousAt.mpr fun x =>
        Metric.continuousAt_iff.mpr fun ε hε => ⟨ε / (B + 1), by positivity, fun y hy =>
          (hdist_u n y x).trans_lt (hbound_eps hε hy)⟩⟩
  let s : Set (L → ℝ) := Set.pi Set.univ fun l => Icc (p₀ l - B * T) (p₀ l + B * T)
  have hs : IsCompact s := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ (fn : BoundedContinuousFunction (Icc (0 : ℝ) T) (L → ℝ)) (x : Icc (0 : ℝ) T),
      fn ∈ Set.range f → fn x ∈ s := by
    rintro _ x ⟨n, rfl⟩ l _
    have h1 := hlip (φ n) l 0 le_rfl x.val x.prop.1
    rw [hu0 (φ n), sub_zero, abs_of_nonneg x.prop.1] at h1
    have h2 : B * x.val ≤ B * T := mul_le_mul_of_nonneg_left x.prop.2 hB
    rw [abs_le] at h1
    change u (φ n) x.val l ∈ Icc (p₀ l - B * T) (p₀ l + B * T)
    exact ⟨by linarith, by linarith⟩
  have hequi : Equicontinuous ((↑) : Set.range f → Icc (0 : ℝ) T → (L → ℝ)) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (B + 1), by positivity, fun y hy fn => ?_⟩
    obtain ⟨n, hn⟩ := fn.prop
    rw [← hn]
    change dist (u (φ n) x.val) (u (φ n) y.val) < ε
    exact (hdist_u n x y).trans_lt (hbound_eps hε (dist_comm y x ▸ hy))
  have hcomp : IsCompact (closure (Set.range f)) :=
    BoundedContinuousFunction.arzela_ascoli s hs (Set.range f) hmem hequi
  obtain ⟨g, _, ψ, hψ_mono, hψ_lim⟩ :=
    hcomp.tendsto_subseq fun n => subset_closure (Set.mem_range_self n)
  refine ⟨ψ, g, hψ_mono, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hψ_lim ε hε
  refine ⟨N, fun n hn t l => ?_⟩
  have h1 : dist (f (ψ n) t) (g t) ≤ dist (f (ψ n)) g :=
    BoundedContinuousFunction.dist_coe_le_dist t
  have h2 : dist (f (ψ n) t l) (g t l) ≤ dist (f (ψ n) t) (g t) := dist_le_pi_dist _ _ l
  have h3 : dist (f (ψ n)) g < ε := hN n hn
  have hlt : dist (f (ψ n) t l) (g t l) < ε := (h2.trans h1).trans_lt h3
  rw [Real.dist_eq] at hlt
  exact hlt

/-- Named record for one step of the diagonal Arzelà–Ascoli subsequence chain. -/
private structure DiagStep (L : Type*) (u : ℕ → ℝ → L → ℝ) (k : ℕ) (φ : ℕ → ℕ) where
  sub : ℕ → ℕ
  lim : Icc (0 : ℝ) ((k : ℝ) + 1) → L → ℝ
  strictMono : StrictMono sub
  conv : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t : Icc (0 : ℝ) ((k : ℝ) + 1), ∀ l,
    |u (φ (sub n)) t.val l - lim t l| < ε

/-- Named record for the `k`-th cumulative strictly monotone subsequence index map. -/
private structure MonoSeq where
  fn : ℕ → ℕ
  strictMono : StrictMono fn

/-- Diagonal Arzelà–Ascoli extraction on `[0, ∞)` for a sequence of uniformly `B`-Lipschitz
trajectories starting at `p₀`. -/
private theorem exists_subseq_tendstoUniformly_on_Icc {L : Type*} [Finite L]
    {u : ℕ → ℝ → L → ℝ} {p₀ : L → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu0 : ∀ n, u n 0 = p₀)
    (hlip : ∀ n l, ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), |u n t l - u n s l| ≤ B * |t - s|) :
    ∃ (diag : ℕ → ℕ) (p : ℝ → L → ℝ), StrictMono diag ∧
      p 0 = p₀ ∧
      (∀ l, ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), |p t l - p s l| ≤ B * |t - s|) ∧
      ∀ T ∈ Ici (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ l,
        |u (diag n) t l - p t l| < ε := by
  let chooseStep : (k : ℕ) → (φ : ℕ → ℕ) → DiagStep L u k φ := fun k φ =>
    let hex := exists_subseq_tendstoUniformly_Icc (T := (k : ℝ) + 1) hB hu0 hlip φ
    let hspec := Classical.choose_spec (Classical.choose_spec hex)
    { sub := Classical.choose hex
      lim := Classical.choose (Classical.choose_spec hex)
      strictMono := hspec.1
      conv := hspec.2 }
  let recData : ℕ → MonoSeq :=
    Nat.rec ⟨id, strictMono_id⟩ fun k prev =>
      let s := chooseStep k prev.fn
      ⟨prev.fn ∘ s.sub, prev.strictMono.comp s.strictMono⟩
  let chain : ℕ → ℕ → ℕ := fun k => (recData k).fn
  let limFn : (k : ℕ) → Icc (0 : ℝ) ((k : ℝ) + 1) → L → ℝ := fun k =>
    (chooseStep k (recData k).fn).lim
  have hchain_mono : ∀ k : ℕ, StrictMono (chain k) := fun k => (recData k).strictMono
  have hchain_conv : ∀ (k : ℕ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t : Icc (0 : ℝ) ((k : ℝ) + 1), ∀ l,
      |u (chain (k + 1) n) t.val l - limFn k t l| < ε := fun k =>
    (chooseStep k (recData k).fn).conv
  have hchain_sub : ∀ (k m : ℕ), k ≤ m → ∀ n : ℕ, ∃ j ≥ n, chain m n = chain k j := by
    intro k m hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    clear hkm
    induction d with
    | zero => intro n; exact ⟨n, le_rfl, rfl⟩
    | succ d ih =>
      intro n
      let s := chooseStep (k + d) (recData (k + d)).fn
      have hstep_eq : chain (k + d + 1) n = chain (k + d) (s.sub n) := rfl
      obtain ⟨j, hj, hjeq⟩ := ih (s.sub n)
      exact ⟨j, (s.strictMono.id_le n).trans hj, hstep_eq.trans hjeq⟩
  let diag : ℕ → ℕ := fun n => chain n n
  have hdiag_mono : StrictMono diag := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    let s := chooseStep n (recData n).fn
    have hlt : n < s.sub (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) (s.strictMono.id_le (n + 1))
    exact hchain_mono n hlt
  have hdiag_conv : ∀ (k : ℕ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t : Icc (0 : ℝ) ((k : ℝ) + 1), ∀ l,
      |u (diag n) t.val l - limFn k t l| < ε := by
    intro k ε hε
    obtain ⟨N, hN⟩ := hchain_conv k ε hε
    refine ⟨max N (k + 1), fun n hn t l => ?_⟩
    obtain ⟨j, hj, hjeq⟩ := hchain_sub (k + 1) n (le_trans (le_max_right _ _) hn) n
    have hjN : N ≤ j := (le_trans (le_max_left _ _) hn).trans hj
    change |u (chain n n) t.val l - limFn k t l| < ε
    rw [hjeq]
    exact hN j hjN t l
  have hlim_agree : ∀ (k₁ k₂ : ℕ) (t : ℝ) (ht₁ : t ∈ Icc (0 : ℝ) ((k₁ : ℝ) + 1))
      (ht₂ : t ∈ Icc (0 : ℝ) ((k₂ : ℝ) + 1)) l,
      limFn k₁ ⟨t, ht₁⟩ l = limFn k₂ ⟨t, ht₂⟩ l := by
    intro k₁ k₂ t ht₁ ht₂ l
    by_contra hne
    set ε : ℝ := |limFn k₁ ⟨t, ht₁⟩ l - limFn k₂ ⟨t, ht₂⟩ l| / 2
    have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    obtain ⟨N₁, hN₁⟩ := hdiag_conv k₁ ε hε
    obtain ⟨N₂, hN₂⟩ := hdiag_conv k₂ ε hε
    let n : ℕ := max N₁ N₂
    have h1 := hN₁ n (le_max_left _ _) ⟨t, ht₁⟩ l
    have h2 := hN₂ n (le_max_right _ _) ⟨t, ht₂⟩ l
    have htri : |limFn k₁ ⟨t, ht₁⟩ l - limFn k₂ ⟨t, ht₂⟩ l| ≤
        |u (diag n) t l - limFn k₁ ⟨t, ht₁⟩ l| + |u (diag n) t l - limFn k₂ ⟨t, ht₂⟩ l| := by
      have hsub : limFn k₁ ⟨t, ht₁⟩ l - limFn k₂ ⟨t, ht₂⟩ l =
          -(u (diag n) t l - limFn k₁ ⟨t, ht₁⟩ l) + (u (diag n) t l - limFn k₂ ⟨t, ht₂⟩ l) := by
        ring
      rw [hsub]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    dsimp only [ε] at h1 h2
    linarith
  let p : ℝ → L → ℝ := fun t =>
    let t' : ℝ := max t 0
    limFn (Nat.floor t') ⟨t', le_max_right t 0, (Nat.lt_floor_add_one t').le⟩
  have hp_eq_lim : ∀ (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) ((k : ℝ) + 1)) l,
      p t l = limFn k ⟨t, ht⟩ l := by
    intro k t ht l
    have hmax : max t 0 = t := max_eq_left ht.1
    have hmem : t ∈ Icc (0 : ℝ) ((Nat.floor t : ℝ) + 1) := ⟨ht.1, (Nat.lt_floor_add_one t).le⟩
    have hcongr : ∀ a (ha : 0 ≤ a), a = t →
        limFn (Nat.floor a) ⟨a, ha, (Nat.lt_floor_add_one a).le⟩ l =
          limFn (Nat.floor t) ⟨t, hmem⟩ l := by
      rintro _ _ rfl; rfl
    exact (hcongr (max t 0) (le_max_right t 0) hmax).trans (hlim_agree (Nat.floor t) k t hmem ht l)
  have hp_unif : ∀ T ∈ Ici (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ l,
      |u (diag n) t l - p t l| < ε := by
    intro T _ ε hε
    let k : ℕ := Nat.floor T
    have hTk : T ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one T).le
    obtain ⟨N, hN⟩ := hdiag_conv k ε hε
    refine ⟨N, fun n hn t ht l => ?_⟩
    have htk : t ∈ Icc (0 : ℝ) ((k : ℝ) + 1) := ⟨ht.1, ht.2.trans hTk⟩
    rw [hp_eq_lim k t htk l]
    exact hN n hn ⟨t, htk⟩ l
  have hp0 : p 0 = p₀ := by
    funext l
    by_contra hne
    set ε : ℝ := |p₀ l - p 0 l|
    have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    obtain ⟨N, hN⟩ := hp_unif 0 le_rfl ε hε
    have h1 := hN N le_rfl 0 ⟨le_rfl, le_rfl⟩ l
    rw [hu0 (diag N)] at h1
    linarith
  have hp_lip : ∀ l, ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), |p t l - p s l| ≤ B * |t - s| := by
    intro l s hs t ht
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := hp_unif (max s t) (le_trans hs (le_max_left s t)) (ε / 2) (half_pos hε)
    have h1 := hN N le_rfl t ⟨ht, le_max_right s t⟩ l
    have h2 := hN N le_rfl s ⟨hs, le_max_left s t⟩ l
    have h3 := hlip (diag N) l s hs t ht
    have htri : |p t l - p s l| ≤ |u (diag N) t l - p t l| + |u (diag N) s l - p s l| +
        |u (diag N) t l - u (diag N) s l| := by
      have hsub : p t l - p s l = -(u (diag N) t l - p t l) + (u (diag N) s l - p s l) +
          (u (diag N) t l - u (diag N) s l) := by ring
      rw [hsub]
      calc |-(u (diag N) t l - p t l) + (u (diag N) s l - p s l) +
              (u (diag N) t l - u (diag N) s l)|
          ≤ |-(u (diag N) t l - p t l) + (u (diag N) s l - p s l)| +
              |u (diag N) t l - u (diag N) s l| := abs_add_le _ _
        _ ≤ |-(u (diag N) t l - p t l)| + |u (diag N) s l - p s l| +
              |u (diag N) t l - u (diag N) s l| := add_le_add (abs_add_le _ _) le_rfl
        _ = _ := by rw [abs_neg]
    linarith
  exact ⟨diag, p, hdiag_mono, hp0, hp_lip, hp_unif⟩

/-- Finite uniform average `(1 / (k₂ - k₁)) ∑_{k ∈ Ico k₁ k₂} v k` of points in a convex set `K`
lies in `K`. -/
private theorem avg_mem_of_convex {S : Type*} {K : Set (S → ℝ)} (hK : Convex ℝ K)
    {k₁ k₂ : ℕ} (hk : k₁ < k₂) {v : ℕ → S → ℝ} (hv : ∀ k ∈ Finset.Ico k₁ k₂, v k ∈ K) :
    (((k₂ - k₁ : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.Ico k₁ k₂, v k) ∈ K := by
  have hcard : (Finset.Ico k₁ k₂).card = k₂ - k₁ := Nat.card_Ico k₁ k₂
  have hpos : (0 : ℝ) < ((k₂ - k₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  have hsum_w : ∑ _k ∈ Finset.Ico k₁ k₂, (((k₂ - k₁ : ℕ) : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  have hmem := hK.sum_mem (t := Finset.Ico k₁ k₂) (w := fun _ => (((k₂ - k₁ : ℕ) : ℝ)⁻¹))
    (z := v) (fun _ _ => inv_nonneg.mpr hpos.le) hsum_w hv
  simpa only [Finset.smul_sum] using hmem

/-- Enlarging a modulus radius `r` on the nonnegative orthant by a small margin `ρ > 0` increases
oscillation of a continuous function `g` by at most `η`. -/
private theorem exists_enlarged_orthant_modulus {L : Type*} [Finite L]
    {g : (L → ℝ) → L → ℝ} (hg_cont : ContinuousOn g {q | ∀ l', 0 ≤ q l'})
    {p₀ : L → ℝ} (hp₀ : ∀ l', 0 ≤ p₀ l') {r ε η : ℝ} (hr : 0 ≤ r) (hη : 0 < η) (l : L)
    (hg_mod : ∀ q, (∀ l', 0 ≤ q l') → (∀ l', |q l' - p₀ l'| ≤ r) → |g q l - g p₀ l| ≤ ε) :
    ∃ ρ > 0, ∀ q, (∀ l', 0 ≤ q l') → (∀ l', |q l' - p₀ l'| ≤ ρ + r) →
      |g q l - g p₀ l| ≤ ε + η := by
  let : Fintype L := Fintype.ofFinite L
  let bigBox : Set (L → ℝ) := Set.pi Set.univ fun l' => Icc 0 (p₀ l' + r + 1)
  have hbig_comp : IsCompact bigBox := isCompact_univ_pi fun _ => isCompact_Icc
  have hbig_cont : ContinuousOn (fun q => g q l) bigBox :=
    ((continuous_apply l).continuousOn.comp hg_cont (mapsTo_univ _ _)).mono
      fun q hq l' => (hq l' (Set.mem_univ l')).1
  have huc := hbig_comp.uniformContinuousOn_of_continuous hbig_cont
  obtain ⟨ρ, hρ_pos, hρ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨min (ρ / 2) 1, lt_min (half_pos hρ_pos) zero_lt_one, fun q hq0 hq_dist => ?_⟩
  let q' : L → ℝ := fun l' => max (max 0 (p₀ l' - r)) (min (p₀ l' + r) (q l'))
  have hq'_nn : ∀ l', 0 ≤ q' l' := fun l' => (le_max_left 0 _).trans (le_max_left _ _)
  have hq'_le : ∀ l', q' l' ≤ p₀ l' + r := fun l' =>
    max_le (max_le (by linarith [hp₀ l']) (by linarith)) (min_le_left _ _)
  have hq'_ge : ∀ l', p₀ l' - r ≤ q' l' := fun l' => (le_max_right 0 _).trans (le_max_left _ _)
  have hq'_big : q' ∈ bigBox := fun l' _ => ⟨hq'_nn l', (hq'_le l').trans (by linarith)⟩
  have hq_big : q ∈ bigBox := fun l' _ =>
    ⟨hq0 l', by linarith [(abs_le.mp (hq_dist l')).2, (min_le_right (ρ / 2) 1 : min (ρ / 2) 1 ≤ 1)]⟩
  have hdist_qq' : dist q q' < ρ := by
    rw [dist_pi_lt_iff hρ_pos]
    intro l'
    rw [Real.dist_eq]
    have hd := abs_le.mp (hq_dist l')
    have hρ2 : min (ρ / 2) 1 ≤ ρ / 2 := min_le_left _ _
    dsimp only [q']
    rcases le_or_gt (q l') (p₀ l' - r) with hlo | hmid1
    · have hmax_eq : max 0 (p₀ l' - r) = p₀ l' - r := max_eq_right (by linarith [hq0 l'])
      have hmin_eq : min (p₀ l' + r) (q l') = q l' := min_eq_right (by linarith)
      rw [hmax_eq, hmin_eq, max_eq_left hlo, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith
    · rcases le_or_gt (q l') (p₀ l' + r) with hmid2 | hhi
      · have hmin_eq : min (p₀ l' + r) (q l') = q l' := min_eq_right hmid2
        have hmax_eq : max (max 0 (p₀ l' - r)) (q l') = q l' :=
          max_eq_right (max_le (hq0 l') hmid1.le)
        rw [hmin_eq, hmax_eq, sub_self, abs_zero]
        exact hρ_pos
      · have hmin_eq : min (p₀ l' + r) (q l') = p₀ l' + r := min_eq_left hhi.le
        have hmax_eq : max (max 0 (p₀ l' - r)) (p₀ l' + r) = p₀ l' + r :=
          max_eq_right (max_le (by linarith [hp₀ l']) (by linarith))
        rw [hmin_eq, hmax_eq, abs_of_nonneg (by linarith)]
        linarith
  have hg_qq' := hρ_uc q hq_big q' hq'_big hdist_qq'
  rw [Real.dist_eq] at hg_qq'
  have hg_q' := hg_mod q' hq'_nn fun l' =>
    abs_le.mpr ⟨by linarith [hq'_ge l'], by linarith [hq'_le l']⟩
  have htri : |g q l - g p₀ l| ≤ |g q l - g q' l| + |g q' l - g p₀ l| := by
    have hsub : g q l - g p₀ l = (g q l - g q' l) + (g q' l - g p₀ l) := by ring
    rw [hsub]; exact abs_add_le _ _
  linarith

/-- Endpoint approximation relating `p (t + δ) l - p t l` to Euler grid endpoints
`seq k₂ l - seq k₁ l` when `k₁ = ⌈t / h⌉` and `k₂ = ⌊(t + δ) / h⌋`. -/
private theorem abs_sub_euler_endpoints_le {L : Type*} {seq : ℕ → L → ℝ} {p : ℝ → L → ℝ}
    {h t δ B tol : ℝ} (l : L) (hh : 0 < h) (ht : 0 ≤ t) (hB : 0 ≤ B) (hh3 : h < δ / 3)
    (hlip : ∀ s ∈ Ici (0 : ℝ), ∀ u ∈ Ici (0 : ℝ), |p u l - p s l| ≤ B * |u - s|)
    (hunif : ∀ s ∈ Icc (0 : ℝ) (t + δ), |projEulerInterp seq h s l - p s l| < tol) :
    |(p (t + δ) l - p t l) - (seq (Nat.floor ((t + δ) / h)) l - seq (Nat.ceil (t / h)) l)| ≤
      2 * tol + 2 * B * h := by
  let k₁ : ℕ := Nat.ceil (t / h)
  let k₂ : ℕ := Nat.floor ((t + δ) / h)
  have hδ : 0 < δ := by linarith
  have hk1_lo : t ≤ (k₁ : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hk1_hi : (k₁ : ℝ) * h ≤ t + h := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg ht hh.le)
    have h2 := mul_le_mul_of_nonneg_right h1.le hh.le
    have h3 : (t / h + 1) * h = t + h := by field_simp [hh.ne']
    linarith
  have hk2_hi : (k₂ : ℝ) * h ≤ t + δ :=
    (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (by linarith) hh.le))
  have hk2_lo : t + δ - h ≤ (k₂ : ℝ) * h := by
    have h1 := Nat.lt_floor_add_one ((t + δ) / h)
    have h2 := mul_le_mul_of_nonneg_right h1.le hh.le
    have h3 : ((t + δ) / h) * h = t + δ := div_mul_cancel₀ _ hh.ne'
    linarith
  have hu1 := hunif ((k₁ : ℝ) * h) ⟨ht.trans hk1_lo, by linarith⟩
  have hu2 := hunif ((k₂ : ℝ) * h) ⟨by linarith, hk2_hi⟩
  rw [projEulerInterp_nat_mul _ hh] at hu1 hu2
  have hp1 := hlip t ht ((k₁ : ℝ) * h) (ht.trans hk1_lo)
  rw [abs_of_nonneg (sub_nonneg.mpr hk1_lo)] at hp1
  have hp2 := hlip ((k₂ : ℝ) * h) (Set.mem_Ici.mpr (by linarith)) (t + δ)
    (Set.mem_Ici.mpr (by linarith))
  rw [abs_of_nonneg (sub_nonneg.mpr hk2_hi)] at hp2
  have hlip1 : |p ((k₁ : ℝ) * h) l - p t l| ≤ B * h :=
    hp1.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
  have hlip2 : |p (t + δ) l - p ((k₂ : ℝ) * h) l| ≤ B * h :=
    hp2.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
  have hsub : (p (t + δ) l - p t l) - (seq k₂ l - seq k₁ l) =
      (p (t + δ) l - p ((k₂ : ℝ) * h) l) - (seq k₂ l - p ((k₂ : ℝ) * h) l) +
      (p ((k₁ : ℝ) * h) l - p t l) + (seq k₁ l - p ((k₁ : ℝ) * h) l) := by ring
  rw [hsub]
  have htri1 := abs_add_le
    ((p (t + δ) l - p ((k₂ : ℝ) * h) l) - (seq k₂ l - p ((k₂ : ℝ) * h) l) +
      (p ((k₁ : ℝ) * h) l - p t l))
    (seq k₁ l - p ((k₁ : ℝ) * h) l)
  have htri2 := abs_add_le
    ((p (t + δ) l - p ((k₂ : ℝ) * h) l) - (seq k₂ l - p ((k₂ : ℝ) * h) l))
    (p ((k₁ : ℝ) * h) l - p t l)
  have htri3 := abs_sub
    (p (t + δ) l - p ((k₂ : ℝ) * h) l)
    (seq k₂ l - p ((k₂ : ℝ) * h) l)
  have hlip_sum : |p (t + δ) l - p ((k₂ : ℝ) * h) l| + |seq k₂ l - p ((k₂ : ℝ) * h) l| +
      |p ((k₁ : ℝ) * h) l - p t l| + |seq k₁ l - p ((k₁ : ℝ) * h) l| ≤ 2 * tol + 2 * B * h := by
    linarith
  linarith

private theorem ceil_div_lt_floor_add_div {t δ h : ℝ} (ht : 0 ≤ t) (hh : 0 < h)
    (hh3 : h < δ / 3) : Nat.ceil (t / h) < Nat.floor ((t + δ) / h) := by
  have h1 : (Nat.ceil (t / h) : ℝ) < t / h + 1 := Nat.ceil_lt_add_one (div_nonneg ht hh.le)
  have h2 : (t + δ) / h - 1 < (Nat.floor ((t + δ) / h) : ℝ) := by
    linarith [Nat.lt_floor_add_one ((t + δ) / h)]
  have h3 : (t + δ) / h - t / h = δ / h := by ring
  have h4 : 3 < δ / h := (lt_div_iff₀ hh).mpr (by linarith)
  exact_mod_cast (by linarith : (Nat.ceil (t / h) : ℝ) < (Nat.floor ((t + δ) / h) : ℝ))

private theorem mul_step_mem_Icc_of_mem_Ico {t δ h : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hh : 0 < h)
    {k : ℕ} (hk : k ∈ Finset.Ico (Nat.ceil (t / h)) (Nat.floor ((t + δ) / h))) :
    t ≤ (k : ℝ) * h ∧ (k : ℝ) * h ≤ t + δ := by
  have hk1 : (Nat.ceil (t / h) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1
  have hk2 : (k : ℝ) ≤ (Nat.floor ((t + δ) / h) : ℝ) :=
    Nat.cast_le.mpr (Finset.mem_Ico.mp hk).2.le
  have hlo : t / h ≤ (Nat.ceil (t / h) : ℝ) := Nat.le_ceil _
  have hhi : (Nat.floor ((t + δ) / h) : ℝ) ≤ (t + δ) / h :=
    Nat.floor_le (div_nonneg (by linarith) hh.le)
  exact ⟨(div_le_iff₀ hh).mp (hlo.trans hk1), (le_div_iff₀ hh).mp (hk2.trans hhi)⟩

private theorem sub_ceil_floor_mul_bounds {t δ h : ℝ} (ht : 0 ≤ t) (hh : 0 < h)
    (hh3 : h < δ / 3) :
    δ - 2 * h ≤ ((Nat.floor ((t + δ) / h) - Nat.ceil (t / h) : ℕ) : ℝ) * h ∧
      ((Nat.floor ((t + δ) / h) - Nat.ceil (t / h) : ℕ) : ℝ) * h ≤ δ := by
  have hδ : 0 < δ := by linarith
  have hlt := ceil_div_lt_floor_add_div ht hh hh3
  rw [Nat.cast_sub hlt.le]
  have h1 : (Nat.ceil (t / h) : ℝ) < t / h + 1 := Nat.ceil_lt_add_one (div_nonneg ht hh.le)
  have h2 : t / h ≤ (Nat.ceil (t / h) : ℝ) := Nat.le_ceil _
  have h3 : (Nat.floor ((t + δ) / h) : ℝ) ≤ (t + δ) / h :=
    Nat.floor_le (div_nonneg (by linarith) hh.le)
  have h4 : (t + δ) / h - 1 < (Nat.floor ((t + δ) / h) : ℝ) := by
    linarith [Nat.lt_floor_add_one ((t + δ) / h)]
  have hdiv : (t + δ) / h - t / h = δ / h := by ring
  constructor
  · have hmul := mul_le_mul_of_nonneg_right
      (by linarith : δ / h - 2 ≤ (Nat.floor ((t + δ) / h) : ℝ) - (Nat.ceil (t / h) : ℝ)) hh.le
    have h6 : (δ / h - 2) * h = δ - 2 * h := by field_simp [hh.ne']
    linarith
  · have hmul := mul_le_mul_of_nonneg_right
      (by linarith : (Nat.floor ((t + δ) / h) : ℝ) - (Nat.ceil (t / h) : ℝ) ≤ δ / h) hh.le
    have h6 : δ / h * h = δ := div_mul_cancel₀ δ hh.ne'
    linarith

private theorem abs_eulerSeq_sub_limit_le {L : Type*} {seq : ℕ → L → ℝ} {p : ℝ → L → ℝ}
    {h t δ B tol : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hlip : ∀ l', ∀ s ∈ Ici (0 : ℝ), ∀ u ∈ Ici (0 : ℝ), |p u l' - p s l'| ≤ B * |u - s|)
    (hunif : ∀ s ∈ Icc (0 : ℝ) (t + δ), ∀ l', |projEulerInterp seq h s l' - p s l'| < tol)
    {k : ℕ} (hk : k ∈ Finset.Ico (Nat.ceil (t / h)) (Nat.floor ((t + δ) / h))) (l' : L) :
    |seq k l' - p t l'| ≤ tol + B * δ := by
  obtain ⟨hk_lo, hk_hi⟩ := mul_step_mem_Icc_of_mem_Ico ht hδ hh hk
  have hu_eq : projEulerInterp seq h ((k : ℝ) * h) l' = seq k l' :=
    projEulerInterp_nat_mul seq hh k l'
  have h1 := hunif ((k : ℝ) * h) ⟨ht.trans hk_lo, hk_hi⟩ l'
  have h2 := hlip l' t ht ((k : ℝ) * h) (ht.trans hk_lo)
  rw [abs_of_nonneg (sub_nonneg.mpr hk_lo)] at h2
  have h3 : B * ((k : ℝ) * h - t) ≤ B * δ := mul_le_mul_of_nonneg_left (by linarith) hB
  have htri : |seq k l' - p t l'| ≤
      |projEulerInterp seq h ((k : ℝ) * h) l' - p ((k : ℝ) * h) l'| +
      |p ((k : ℝ) * h) l' - p t l'| := by
    rw [← hu_eq]
    have hsub : projEulerInterp seq h ((k : ℝ) * h) l' - p t l' =
        (projEulerInterp seq h ((k : ℝ) * h) l' - p ((k : ℝ) * h) l') +
        (p ((k : ℝ) * h) l' - p t l') := by ring
    rw [hsub]; exact abs_add_le _ _
  linarith

/-- Bundled state and invariants for extracting a limiting selection and Carathéodory derivative
along a convergent subsequence of projected Euler interpolants. -/
private structure CompactSelEuler (L S : Type*) [Fintype L] where
  K : Set (S → ℝ)
  g : (L → ℝ) → L → ℝ
  c₀ : L → ℝ
  svc : (S → ℝ) →ₗ[ℝ] (L → ℝ)
  sel : (L → ℝ) → (S → ℝ)
  p₀ : L → ℝ
  B : ℝ
  Msvc : ℝ
  hK_compact : IsCompact K
  hK_convex : Convex ℝ K
  hB0 : 0 ≤ B
  hMsvc0 : 0 ≤ Msvc
  hg_cont : ContinuousOn g {p | ∀ l, 0 ≤ p l}
  hsvc_cont : Continuous svc
  hsel_mem : ∀ p, (∀ l, 0 ≤ p l) → sel p ∈ K
  hsel_max : ∀ p, (∀ l, 0 ≤ p l) → ∀ f' ∈ K, ∑ l, p l * svc f' l ≤ ∑ l, p l * svc (sel p) l
  hB : ∀ p, (∀ l, 0 ≤ p l) → ∀ f ∈ K, ∀ l, |g p l - (c₀ l + svc f l)| ≤ B
  hMsvc : ∀ f ∈ K, ∀ l, |svc f l| ≤ Msvc
  hp₀ : ∀ l, 0 ≤ p₀ l
  hn : ℕ → ℝ
  hhn_pos : ∀ n, 0 < hn n
  hhn_lim : Tendsto hn atTop (𝓝 0)
  seq : ℕ → ℕ → L → ℝ
  hseq_nn : ∀ n k l, 0 ≤ seq n k l
  hseq_step : ∀ n k l, seq n (k + 1) l =
    max 0 (seq n k l + hn n * (g (seq n k) l - (c₀ l + svc (sel (seq n k)) l)))
  p : ℝ → L → ℝ
  hp_nn : ∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ p t l
  hp_lip : ∀ l, ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), |p t l - p s l| ≤ B * |t - s|
  hp_unif : ∀ T ∈ Ici (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ l,
    |projEulerInterp (seq n) (hn n) t l - p t l| < ε

namespace CompactSelEuler

private noncomputable abbrev k₁ {L S : Type*} [Fintype L] (ctx : CompactSelEuler L S)
    (t : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (t / ctx.hn n)

private noncomputable abbrev k₂ {L S : Type*} [Fintype L] (ctx : CompactSelEuler L S)
    (t δ : ℝ) (n : ℕ) : ℕ :=
  Nat.floor ((t + δ) / ctx.hn n)

private noncomputable def fAvg {L S : Type*} [Fintype L] (ctx : CompactSelEuler L S)
    (t δ : ℝ) (n : ℕ) : S → ℝ :=
  if _ : ctx.k₁ t n < ctx.k₂ t δ n then
    (((ctx.k₂ t δ n - ctx.k₁ t n : ℕ) : ℝ)⁻¹ •
      ∑ k ∈ Finset.Ico (ctx.k₁ t n) (ctx.k₂ t δ n), ctx.sel (ctx.seq n k))
  else ctx.sel ctx.p₀

private theorem fAvg_mem {L S : Type*} [Fintype L] (ctx : CompactSelEuler L S)
    (t δ : ℝ) (n : ℕ) : ctx.fAvg t δ n ∈ ctx.K := by
  dsimp only [fAvg]
  split_ifs with hlt
  · exact avg_mem_of_convex ctx.hK_convex hlt fun k _ => ctx.hsel_mem _ (ctx.hseq_nn n k)
  · exact ctx.hsel_mem ctx.p₀ ctx.hp₀

private theorem sum_svc_fAvg_eq {L S : Type*} [Fintype L] (ctx : CompactSelEuler L S)
    {t δ : ℝ} {n : ℕ} (hlt : ctx.k₁ t n < ctx.k₂ t δ n) (l : L) :
    ∑ k ∈ Finset.Ico (ctx.k₁ t n) (ctx.k₂ t δ n), ctx.svc (ctx.sel (ctx.seq n k)) l =
      ((ctx.k₂ t δ n - ctx.k₁ t n : ℕ) : ℝ) * ctx.svc (ctx.fAvg t δ n) l := by
  have hcard_pos : (0 : ℝ) < ((ctx.k₂ t δ n - ctx.k₁ t n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  simp only [fAvg, hlt, ↓reduceDIte, map_smul, map_sum, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply]
  rw [mul_inv_cancel_left₀ hcard_pos.ne']

private theorem sum_linear_eq {L S : Type*} [Fintype L] (ctx : CompactSelEuler L S)
    {t δ : ℝ} {n : ℕ} (hlt : ctx.k₁ t n < ctx.k₂ t δ n) (l : L) :
    ∑ k ∈ Finset.Ico (ctx.k₁ t n) (ctx.k₂ t δ n),
        ctx.hn n * (ctx.g (ctx.seq n k) l - (ctx.c₀ l + ctx.svc (ctx.sel (ctx.seq n k)) l)) =
      ctx.hn n * ((∑ k ∈ Finset.Ico (ctx.k₁ t n) (ctx.k₂ t δ n), ctx.g (ctx.seq n k) l) -
        ((ctx.k₂ t δ n - ctx.k₁ t n : ℕ) : ℝ) * (ctx.c₀ l + ctx.svc (ctx.fAvg t δ n) l)) := by
  have hsum_c : ∑ _k ∈ Finset.Ico (ctx.k₁ t n) (ctx.k₂ t δ n), ctx.c₀ l =
      ((ctx.k₂ t δ n - ctx.k₁ t n : ℕ) : ℝ) * ctx.c₀ l := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_c,
    ctx.sum_svc_fAvg_eq hlt l]
  ring

private theorem bilinear_maxWeight_approx {L S : Type*} [Fintype L] (ctx : CompactSelEuler L S)
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) {N₀ : ℕ} (hN₀ : ∀ n ≥ N₀, ctx.hn n < δ / 3)
    {ψ : ℕ → ℕ} (hψ_mono : StrictMono ψ) {fm : S → ℝ}
    (hψ_lim : Tendsto (fun r => ctx.fAvg t δ (ψ r)) atTop (𝓝 fm)) :
    ∀ f' ∈ ctx.K, ∑ l, ctx.p t l * ctx.svc f' l ≤
      ∑ l, ctx.p t l * ctx.svc fm l + 2 * (Fintype.card L : ℝ) * ctx.Msvc * (ctx.B * δ) := by
  intro f' hf'
  refine le_of_forall_pos_le_add fun η hη => ?_
  let Cη : ℝ := (Fintype.card L : ℝ) * ctx.Msvc + 1
  have hCη : 0 < Cη := by dsimp only [Cη]; have := ctx.hMsvc0; positivity
  obtain ⟨Nu, hNu⟩ := ctx.hp_unif (t + δ) (Set.mem_Ici.mpr (by linarith))
    (η / (4 * Cη)) (by positivity)
  have hsvc_lim : Tendsto (fun r => ∑ l, ctx.p t l * ctx.svc (ctx.fAvg t δ (ψ r)) l) atTop
      (𝓝 (∑ l, ctx.p t l * ctx.svc fm l)) :=
    tendsto_finsetSum Finset.univ fun l _ =>
      tendsto_const_nhds.mul
        (((continuous_apply l).comp ctx.hsvc_cont).continuousAt.tendsto.comp hψ_lim)
  obtain ⟨Nf, hNf⟩ := Metric.tendsto_atTop.mp hsvc_lim (η / 2) (half_pos hη)
  let r : ℕ := max (max N₀ Nu) Nf
  have hr0 : N₀ ≤ ψ r := ((le_max_left _ _).trans (le_max_left _ _)).trans (hψ_mono.id_le r)
  have hrNu : Nu ≤ ψ r := ((le_max_right _ _).trans (le_max_left _ _)).trans (hψ_mono.id_le r)
  have hrNf : Nf ≤ r := le_max_right _ _
  have hlt : ctx.k₁ t (ψ r) < ctx.k₂ t δ (ψ r) :=
    ceil_div_lt_floor_add_div ht.le (ctx.hhn_pos (ψ r)) (hN₀ (ψ r) hr0)
  have hcard_pos : (0 : ℝ) < ((ctx.k₂ t δ (ψ r) - ctx.k₁ t (ψ r) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  have hper_k : ∀ k ∈ Finset.Ico (ctx.k₁ t (ψ r)) (ctx.k₂ t δ (ψ r)),
      ∑ l, ctx.p t l * ctx.svc f' l ≤
        ∑ l, ctx.p t l * ctx.svc (ctx.sel (ctx.seq (ψ r) k)) l +
          2 * (Fintype.card L : ℝ) * ctx.Msvc * (η / (4 * Cη) + ctx.B * δ) := by
    intro k hk
    have hdist_k : ∀ l, |ctx.seq (ψ r) k l - ctx.p t l| ≤ η / (4 * Cη) + ctx.B * δ :=
      abs_eulerSeq_sub_limit_le (ctx.hhn_pos (ψ r)) ht.le hδ.le ctx.hB0 ctx.hp_lip
        (hNu (ψ r) hrNu) hk
    have hopt_k := ctx.hsel_max (ctx.seq (ψ r) k) (ctx.hseq_nn (ψ r) k) f' hf'
    have hpert : ∀ f'' ∈ ctx.K,
        |∑ l, ctx.p t l * ctx.svc f'' l - ∑ l, ctx.seq (ψ r) k l * ctx.svc f'' l| ≤
          (Fintype.card L : ℝ) * ctx.Msvc * (η / (4 * Cη) + ctx.B * δ) := by
      intro f'' hf''
      rw [← Finset.sum_sub_distrib]
      calc |∑ l, (ctx.p t l * ctx.svc f'' l - ctx.seq (ψ r) k l * ctx.svc f'' l)|
          ≤ ∑ l, |ctx.p t l * ctx.svc f'' l - ctx.seq (ψ r) k l * ctx.svc f'' l| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : L, ctx.Msvc * (η / (4 * Cη) + ctx.B * δ) := by
            refine Finset.sum_le_sum fun l _ => ?_
            have hfac : ctx.p t l * ctx.svc f'' l - ctx.seq (ψ r) k l * ctx.svc f'' l =
                -(ctx.seq (ψ r) k l - ctx.p t l) * ctx.svc f'' l := by ring
            rw [hfac, abs_mul, abs_neg]
            have hM := ctx.hMsvc f'' hf'' l
            have hmul := mul_le_mul (hdist_k l) hM (abs_nonneg _)
              (by have := ctx.hB0; positivity)
            linarith
        _ = (Fintype.card L : ℝ) * ctx.Msvc * (η / (4 * Cη) + ctx.B * δ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hp1 := (abs_le.mp (hpert f' hf')).2
    have hp2 := (abs_le.mp (hpert (ctx.sel (ctx.seq (ψ r) k))
      (ctx.hsel_mem _ (ctx.hseq_nn (ψ r) k)))).1
    linarith
  have hsum_k := Finset.sum_le_sum hper_k
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_k
  have hlin_avg : (((ctx.k₂ t δ (ψ r) - ctx.k₁ t (ψ r) : ℕ) : ℝ)⁻¹) *
      ∑ k ∈ Finset.Ico (ctx.k₁ t (ψ r)) (ctx.k₂ t δ (ψ r)),
        ∑ l, ctx.p t l * ctx.svc (ctx.sel (ctx.seq (ψ r) k)) l =
      ∑ l, ctx.p t l * ctx.svc (ctx.fAvg t δ (ψ r)) l := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum, ctx.sum_svc_fAvg_eq hlt l]
    field_simp [hcard_pos.ne']
  have hmul_inv := mul_le_mul_of_nonneg_left hsum_k (inv_nonneg.mpr hcard_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul, mul_add, hlin_avg,
    ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul] at hmul_inv
  have hf_close := hNf r hrNf
  rw [Real.dist_eq, abs_lt] at hf_close
  have hsmall : 2 * (Fintype.card L : ℝ) * ctx.Msvc * (η / (4 * Cη)) ≤ η / 2 := by
    have h1 : (Fintype.card L : ℝ) * ctx.Msvc ≤ Cη := by dsimp only [Cη]; linarith
    have h2 : 2 * ((Fintype.card L : ℝ) * ctx.Msvc) * (η / (4 * Cη)) ≤
        2 * Cη * (η / (4 * Cη)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : 2 * Cη * (η / (4 * Cη)) = η / 2 := by field_simp [hCη.ne']; ring
    linarith
  linarith

private theorem diffQuot_of_euler_endpoint_le {L S : Type*} [Fintype L]
    (ctx : CompactSelEuler L S) {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, ctx.hn n < δ / 3) (ψ : ℕ → ℕ) {fm : S → ℝ}
    (l : L) {ε : ℝ} (hε : 0 < ε)
    (hg_mod : ∀ q, (∀ l', 0 ≤ q l') → (∀ l', |q l' - ctx.p t l'| ≤ ctx.B * δ) →
      |ctx.g q l - ctx.g (ctx.p t) l| ≤ ε)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (hgrid : ∀ {η : ℝ}, 0 < η → ∀ {ρ : ℝ}, 0 < ρ →
      ∃ r₀ : ℕ, ∀ r ≥ r₀, N₀ ≤ ψ r ∧
        (∀ s ∈ Icc (0 : ℝ) (t + δ), ∀ l',
          |projEulerInterp (ctx.seq (ψ r)) (ctx.hn (ψ r)) s l' - ctx.p s l'| <
            min ρ (η * δ / 16)) ∧
        |ctx.svc (ctx.fAvg t δ (ψ r)) l - ctx.svc fm l| < η / 4 ∧
        ctx.hn (ψ r) < η * δ / (16 * (ctx.B + |ctx.g (ctx.p t) l| + |ctx.c₀ l| +
          ctx.Msvc + ε + 1)) ∧
        sgn * (ctx.seq (ψ r) (ctx.k₂ t δ (ψ r)) l - ctx.seq (ψ r) (ctx.k₁ t (ψ r)) l) ≤
          sgn * (((ctx.k₂ t δ (ψ r) - ctx.k₁ t (ψ r) : ℕ) : ℝ) * ctx.hn (ψ r) *
            (ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc (ctx.fAvg t δ (ψ r)) l))) +
          ((ctx.k₂ t δ (ψ r) - ctx.k₁ t (ψ r) : ℕ) : ℝ) * ctx.hn (ψ r) * (ε + η / 4)) :
    sgn * ((ctx.p (t + δ) l - ctx.p t l) / δ) ≤
      sgn * (ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc fm l)) + ε := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ρ, hρ_pos, _⟩ := exists_enlarged_orthant_modulus ctx.hg_cont (ctx.hp_nn t ht.le)
    (mul_nonneg ctx.hB0 hδ.le) (by positivity : (0 : ℝ) < η / 4) l hg_mod
  obtain ⟨r, hr_spec⟩ := hgrid hη hρ_pos
  obtain ⟨hr0, hunif, hsvc_close, hhn_small, hmain⟩ := hr_spec r le_rfl
  have hpos := ctx.hhn_pos (ψ r)
  have hgrid_end := abs_sub_euler_endpoints_le l hpos ht.le ctx.hB0 (hN₀ (ψ r) hr0)
    (ctx.hp_lip l) fun s hs => (hunif s hs l).trans_le (min_le_right _ _)
  set D : ℝ := ctx.B + |ctx.g (ctx.p t) l| + |ctx.c₀ l| + ctx.Msvc + ε + 1
  have hD_pos : 0 < D := by
    dsimp only [D]; have := ctx.hB0; have := ctx.hMsvc0; positivity
  have hhnD : ctx.hn (ψ r) * D < η * δ / 16 := by
    have h1 := mul_lt_mul_of_pos_right hhn_small hD_pos
    have h2 : η * δ / (16 * D) * D = η * δ / 16 := by field_simp [hD_pos.ne']
    linarith
  obtain ⟨hlen_lo, hlen_hi⟩ := sub_ceil_floor_mul_bounds ht.le hpos (hN₀ (ψ r) hr0)
  set Llen : ℝ := ((ctx.k₂ t δ (ψ r) - ctx.k₁ t (ψ r) : ℕ) : ℝ) * ctx.hn (ψ r)
  set cval : ℝ := ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc (ctx.fAvg t δ (ψ r)) l)
  have hcval_abs : |cval| ≤ D := by
    have h1 : |ctx.svc (ctx.fAvg t δ (ψ r)) l| ≤ ctx.Msvc := ctx.hMsvc _ (ctx.fAvg_mem t δ _) l
    have h2 : |ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc (ctx.fAvg t δ (ψ r)) l)| ≤
        |ctx.g (ctx.p t) l| + |ctx.c₀ l| + |ctx.svc (ctx.fAvg t δ (ψ r)) l| := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (ctx.g (ctx.p t) l), le_abs_self (ctx.g (ctx.p t) l),
        neg_abs_le (ctx.c₀ l), le_abs_self (ctx.c₀ l),
        neg_abs_le (ctx.svc (ctx.fAvg t δ (ψ r)) l), le_abs_self (ctx.svc (ctx.fAvg t δ (ψ r)) l)]
    dsimp only [cval, D]; have := ctx.hB0; linarith
  have hL_diff : |Llen * cval - δ * cval| ≤ 2 * ctx.hn (ψ r) * D := by
    have hfac : Llen * cval - δ * cval = -(δ - Llen) * cval := by ring
    rw [hfac, abs_mul, abs_neg, abs_of_nonneg (by dsimp only [Llen]; linarith)]
    exact mul_le_mul (by dsimp only [Llen]; linarith) hcval_abs (abs_nonneg _) (by positivity)
  have h2Bhn : 2 * ctx.B * ctx.hn (ψ r) ≤ 2 * (η * δ / 16) := by
    have hBD : ctx.B ≤ D := by
      dsimp only [D]; have := ctx.hMsvc0
      linarith [abs_nonneg (ctx.g (ctx.p t) l), abs_nonneg (ctx.c₀ l)]
    nlinarith
  have hLε : Llen * (ε + η / 4) ≤ δ * (ε + η / 4) :=
    mul_le_mul_of_nonneg_right hlen_hi (by positivity)
  have hmul_step : sgn * (ctx.p (t + δ) l - ctx.p t l) ≤
      δ * (sgn * (ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc fm l)) + ε + η) := by
    have he1 := abs_le.mp hgrid_end
    have he2 := abs_le.mp hL_diff
    have he3 := abs_lt.mp hsvc_close
    dsimp only [Llen, cval] at he2 hmain hLε
    rcases hsgn with rfl | rfl <;> nlinarith
  have hdiv := (div_le_iff₀ hδ).mpr (by linarith :
    sgn * (ctx.p (t + δ) l - ctx.p t l) ≤
      (sgn * (ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc fm l)) + ε + η) * δ)
  have hrew : sgn * ((ctx.p (t + δ) l - ctx.p t l) / δ) =
      sgn * (ctx.p (t + δ) l - ctx.p t l) / δ := (mul_div_assoc sgn _ δ).symm
  linarith

private theorem diffQuot_bounds {L S : Type*} [Fintype L] (ctx : CompactSelEuler L S)
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) {N₀ : ℕ} (hN₀ : ∀ n ≥ N₀, ctx.hn n < δ / 3)
    {ψ : ℕ → ℕ} (hψ_mono : StrictMono ψ) {fm : S → ℝ}
    (hψ_lim : Tendsto (fun r => ctx.fAvg t δ (ψ r)) atTop (𝓝 fm))
    (l : L) {ε : ℝ} (hε : 0 < ε)
    (hg_mod : ∀ q, (∀ l', 0 ≤ q l') → (∀ l', |q l' - ctx.p t l'| ≤ ctx.B * δ) →
      |ctx.g q l - ctx.g (ctx.p t) l| ≤ ε) :
    ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc fm l) - ε ≤ (ctx.p (t + δ) l - ctx.p t l) / δ ∧
      (4 * ctx.B * δ < ctx.p t l →
        (ctx.p (t + δ) l - ctx.p t l) / δ ≤ ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc fm l) + ε) := by
  have hsvc_l : Tendsto (fun r => ctx.svc (ctx.fAvg t δ (ψ r)) l) atTop (𝓝 (ctx.svc fm l)) :=
    ((continuous_apply l).comp ctx.hsvc_cont).continuousAt.tendsto.comp hψ_lim
  have hwindow : ∀ {η uTol hnTol : ℝ}, 0 < η → 0 < uTol → 0 < hnTol →
      ∃ r₀ : ℕ, ∀ r ≥ r₀, N₀ ≤ ψ r ∧
        (∀ s ∈ Icc (0 : ℝ) (t + δ), ∀ l',
          |projEulerInterp (ctx.seq (ψ r)) (ctx.hn (ψ r)) s l' - ctx.p s l'| < uTol) ∧
        |ctx.svc (ctx.fAvg t δ (ψ r)) l - ctx.svc fm l| < η / 4 ∧
        ctx.hn (ψ r) < hnTol := by
    intro η uTol hnTol hη huTol hhnTol
    obtain ⟨Nu, hNu⟩ := ctx.hp_unif (t + δ) (Set.mem_Ici.mpr (by linarith)) uTol huTol
    obtain ⟨Nf, hNf⟩ := Metric.tendsto_atTop.mp hsvc_l (η / 4) (by positivity)
    obtain ⟨Nh, hNh⟩ := Metric.tendsto_atTop.mp ctx.hhn_lim hnTol hhnTol
    refine ⟨max (max N₀ Nu) (max Nf Nh), fun r hr => ?_⟩
    have hr0 : N₀ ≤ ψ r :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans hr).trans (hψ_mono.id_le r)
    have hrNu : Nu ≤ ψ r :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans hr).trans (hψ_mono.id_le r)
    have hrNf : Nf ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
    have hrNh : Nh ≤ ψ r :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans hr).trans (hψ_mono.id_le r)
    have hsvc_c : |ctx.svc (ctx.fAvg t δ (ψ r)) l - ctx.svc fm l| < η / 4 := by
      simpa only [Real.dist_eq] using hNf r hrNf
    have hhn_c : ctx.hn (ψ r) < hnTol := by
      have h1 := hNh (ψ r) hrNh
      rwa [Real.dist_eq, sub_zero, abs_of_pos (ctx.hhn_pos (ψ r))] at h1
    exact ⟨hr0, hNu (ψ r) hrNu, hsvc_c, hhn_c⟩
  constructor
  · have hneg := ctx.diffQuot_of_euler_endpoint_le ht hδ hN₀ ψ l hε hg_mod (-1) (Or.inr rfl)
      fun {η} hη {ρ} hρ => by
        obtain ⟨ρg, hρg_pos, hρg⟩ := exists_enlarged_orthant_modulus ctx.hg_cont (ctx.hp_nn t ht.le)
          (mul_nonneg ctx.hB0 hδ.le) (by positivity : (0 : ℝ) < η / 4) l hg_mod
        have hD_pos : 0 < ctx.B + |ctx.g (ctx.p t) l| + |ctx.c₀ l| + ctx.Msvc + ε + 1 := by
          have := ctx.hB0; have := ctx.hMsvc0; positivity
        obtain ⟨r₀, hr₀⟩ := hwindow hη
          (lt_min (lt_min hρ hρg_pos) (by positivity : (0 : ℝ) < η * δ / 16))
          (by positivity :
            (0 : ℝ) < η * δ / (16 * (ctx.B + |ctx.g (ctx.p t) l| + |ctx.c₀ l| + ctx.Msvc + ε + 1)))
        refine ⟨r₀, fun r hr => ?_⟩
        obtain ⟨hr0, hunif, hsvc_c, hhn_c⟩ := hr₀ r hr
        have hlt := ceil_div_lt_floor_add_div ht.le (ctx.hhn_pos (ψ r)) (hN₀ (ψ r) hr0)
        have hpos := ctx.hhn_pos (ψ r)
        refine ⟨hr0, fun s hs l' => (hunif s hs l').trans_le
          (min_le_min_right _ (min_le_left _ _)), hsvc_c, hhn_c, ?_⟩
        have htele : ∑ k ∈ Finset.Ico (ctx.k₁ t (ψ r)) (ctx.k₂ t δ (ψ r)),
            ctx.hn (ψ r) * (ctx.g (ctx.seq (ψ r) k) l -
              (ctx.c₀ l + ctx.svc (ctx.sel (ctx.seq (ψ r) k)) l)) ≤
            ctx.seq (ψ r) (ctx.k₂ t δ (ψ r)) l - ctx.seq (ψ r) (ctx.k₁ t (ψ r)) l := by
          rw [← sum_Ico_succ_sub_self (fun k => ctx.seq (ψ r) k l) hlt.le]
          refine Finset.sum_le_sum fun k _ => ?_
          have hmax : ctx.seq (ψ r) k l + ctx.hn (ψ r) * (ctx.g (ctx.seq (ψ r) k) l -
              (ctx.c₀ l + ctx.svc (ctx.sel (ctx.seq (ψ r) k)) l)) ≤
              ctx.seq (ψ r) (k + 1) l := by
            rw [ctx.hseq_step]
            exact le_max_right 0 _
          linarith
        have hsum_g : ((ctx.k₂ t δ (ψ r) - ctx.k₁ t (ψ r) : ℕ) : ℝ) *
              (ctx.g (ctx.p t) l - (ε + η / 4)) ≤
            ∑ k ∈ Finset.Ico (ctx.k₁ t (ψ r)) (ctx.k₂ t δ (ψ r)), ctx.g (ctx.seq (ψ r) k) l := by
          have h1 : ∀ k ∈ Finset.Ico (ctx.k₁ t (ψ r)) (ctx.k₂ t δ (ψ r)),
              ctx.g (ctx.p t) l - (ε + η / 4) ≤ ctx.g (ctx.seq (ψ r) k) l := fun k hk => by
            have hd := hρg (ctx.seq (ψ r) k) (ctx.hseq_nn (ψ r) k)
              (abs_eulerSeq_sub_limit_le hpos ht.le hδ.le ctx.hB0 ctx.hp_lip
                (fun s hs l' => (hunif s hs l').trans_le
                  ((min_le_left _ _).trans (min_le_right _ _))) hk)
            linarith [(abs_le.mp hd).1]
          have h2 := Finset.sum_le_sum h1
          rwa [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
        rw [ctx.sum_linear_eq hlt l] at htele
        have hmul := mul_le_mul_of_nonneg_left hsum_g hpos.le
        nlinarith
    linarith
  · intro hpt_gt
    have hpt_pos : 0 < ctx.p t l := lt_of_le_of_lt (by have := ctx.hB0; positivity) hpt_gt
    have hpos_res := ctx.diffQuot_of_euler_endpoint_le ht hδ hN₀ ψ l hε hg_mod 1 (Or.inl rfl)
      fun {η} hη {ρ} hρ => by
        obtain ⟨ρg, hρg_pos, hρg⟩ := exists_enlarged_orthant_modulus ctx.hg_cont (ctx.hp_nn t ht.le)
          (mul_nonneg ctx.hB0 hδ.le) (by positivity : (0 : ℝ) < η / 4) l hg_mod
        let uTol : ℝ := min (min (min ρ ρg) (η * δ / 16)) (ctx.p t l / 4)
        have huTol_pos : 0 < uTol := by dsimp only [uTol]; positivity
        have hD_pos : 0 < ctx.B + |ctx.g (ctx.p t) l| + |ctx.c₀ l| + ctx.Msvc + ε + 1 := by
          have := ctx.hB0; have := ctx.hMsvc0; positivity
        have hB1_pos : 0 < ctx.B + 1 := by linarith [ctx.hB0]
        obtain ⟨r₀, hr₀⟩ := hwindow hη huTol_pos
          (lt_min (div_pos (mul_pos hη hδ)
              (by positivity :
                (0 : ℝ) < 16 * (ctx.B + |ctx.g (ctx.p t) l| + |ctx.c₀ l| + ctx.Msvc + ε + 1)))
            (div_pos hpt_pos (by positivity : (0 : ℝ) < 4 * (ctx.B + 1))))
        refine ⟨r₀, fun r hr => ?_⟩
        obtain ⟨hr0, hunif, hsvc_c, hhn_both⟩ := hr₀ r hr
        have hlt := ceil_div_lt_floor_add_div ht.le (ctx.hhn_pos (ψ r)) (hN₀ (ψ r) hr0)
        have hpos := ctx.hhn_pos (ψ r)
        have hBhn_lt : ctx.B * ctx.hn (ψ r) < ctx.p t l / 4 := by
          have h1 : ctx.hn (ψ r) < ctx.p t l / (4 * (ctx.B + 1)) :=
            hhn_both.trans_le (min_le_right _ _)
          have h2 : ctx.B * ctx.hn (ψ r) < (ctx.B + 1) * (ctx.p t l / (4 * (ctx.B + 1))) := by
            have := ctx.hB0; nlinarith
          have h3 : (ctx.B + 1) * (ctx.p t l / (4 * (ctx.B + 1))) = ctx.p t l / 4 := by
            field_simp [hB1_pos.ne']
          linarith
        refine ⟨hr0, fun s hs l' => (hunif s hs l').trans_le
          ((min_le_left _ _).trans (min_le_min_right _ (min_le_left _ _))),
          hsvc_c, hhn_both.trans_le (min_le_left _ _), ?_⟩
        have htele_eq : ctx.seq (ψ r) (ctx.k₂ t δ (ψ r)) l - ctx.seq (ψ r) (ctx.k₁ t (ψ r)) l =
            ∑ k ∈ Finset.Ico (ctx.k₁ t (ψ r)) (ctx.k₂ t δ (ψ r)),
              ctx.hn (ψ r) * (ctx.g (ctx.seq (ψ r) k) l -
                (ctx.c₀ l + ctx.svc (ctx.sel (ctx.seq (ψ r) k)) l)) := by
          rw [← sum_Ico_succ_sub_self (fun k => ctx.seq (ψ r) k l) hlt.le]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hdk := abs_eulerSeq_sub_limit_le hpos ht.le hδ.le ctx.hB0 ctx.hp_lip
            (fun s hs l' => (hunif s hs l').trans_le (min_le_right _ _)) hk l
          have hpk_pos : ctx.B * ctx.hn (ψ r) < ctx.seq (ψ r) k l := by
            linarith [(abs_le.mp hdk).1]
          have hd_bound := (abs_le.mp (ctx.hB (ctx.seq (ψ r) k) (ctx.hseq_nn (ψ r) k)
            (ctx.sel (ctx.seq (ψ r) k)) (ctx.hsel_mem _ (ctx.hseq_nn (ψ r) k)) l)).1
          have harg_nn : 0 ≤ ctx.seq (ψ r) k l + ctx.hn (ψ r) * (ctx.g (ctx.seq (ψ r) k) l -
              (ctx.c₀ l + ctx.svc (ctx.sel (ctx.seq (ψ r) k)) l)) := by
            have h1 := mul_le_mul_of_nonneg_left hd_bound hpos.le
            linarith
          rw [ctx.hseq_step, max_eq_right harg_nn, add_sub_cancel_left]
        have hsum_g : ∑ k ∈ Finset.Ico (ctx.k₁ t (ψ r)) (ctx.k₂ t δ (ψ r)),
              ctx.g (ctx.seq (ψ r) k) l ≤
            ((ctx.k₂ t δ (ψ r) - ctx.k₁ t (ψ r) : ℕ) : ℝ) *
              (ctx.g (ctx.p t) l + (ε + η / 4)) := by
          have h1 : ∀ k ∈ Finset.Ico (ctx.k₁ t (ψ r)) (ctx.k₂ t δ (ψ r)),
              ctx.g (ctx.seq (ψ r) k) l ≤ ctx.g (ctx.p t) l + (ε + η / 4) := fun k hk => by
            have hd := hρg (ctx.seq (ψ r) k) (ctx.hseq_nn (ψ r) k)
              (abs_eulerSeq_sub_limit_le hpos ht.le hδ.le ctx.hB0 ctx.hp_lip
                (fun s hs l' => (hunif s hs l').trans_le
                  ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) hk)
            linarith [(abs_le.mp hd).2]
          have h2 := Finset.sum_le_sum h1
          rwa [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
        rw [htele_eq, ctx.sum_linear_eq hlt l]
        have hmul := mul_le_mul_of_nonneg_left hsum_g hpos.le
        nlinarith
    linarith

private theorem exists_delta_approx {L S : Type*} [Fintype L] [Finite S]
    (ctx : CompactSelEuler L S) {t : ℝ} (ht_pos : 0 < t) (m : ℕ) :
    ∃ fm ∈ ctx.K,
      let δ : ℝ := 1 / ((m : ℝ) + 1)
      (∀ f' ∈ ctx.K, ∑ l, ctx.p t l * ctx.svc f' l ≤
        ∑ l, ctx.p t l * ctx.svc fm l + 2 * (Fintype.card L : ℝ) * ctx.Msvc * (ctx.B * δ)) ∧
      (∀ l, ∀ ε > 0, (∀ q, (∀ l', 0 ≤ q l') → (∀ l', |q l' - ctx.p t l'| ≤ ctx.B * δ) →
          |ctx.g q l - ctx.g (ctx.p t) l| ≤ ε) →
        ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc fm l) - ε ≤
          (ctx.p (t + δ) l - ctx.p t l) / δ ∧
        (4 * ctx.B * δ < ctx.p t l →
          (ctx.p (t + δ) l - ctx.p t l) / δ ≤
            ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc fm l) + ε)) := by
  let δ : ℝ := 1 / ((m : ℝ) + 1)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp ctx.hhn_lim) (δ / 3) (by positivity)
  have hhn_lt : ∀ n ≥ N₀, ctx.hn n < δ / 3 := fun n hge => by
    have h1 := hN₀ n hge
    rwa [Real.dist_eq, sub_zero, abs_of_pos (ctx.hhn_pos n)] at h1
  obtain ⟨fm, hfm_mem, ψ, hψ_mono, hψ_lim⟩ :=
    ctx.hK_compact.tendsto_subseq fun n => ctx.fAvg_mem t δ n
  exact ⟨fm, hfm_mem,
    ctx.bilinear_maxWeight_approx ht_pos hδ_pos hhn_lt hψ_mono hψ_lim,
    fun l _ hε hg_mod =>
      ctx.diffQuot_bounds ht_pos hδ_pos hhn_lt hψ_mono hψ_lim l hε hg_mod⟩

private theorem exists_deriv_eq_projDrift {L S : Type*} [Fintype L] [Finite S]
    (ctx : CompactSelEuler L S) {t : ℝ} (ht_pos : 0 < t)
    (hdiff_t : ∀ l, DifferentiableAt ℝ (fun s => ctx.p s l) t) :
    ∃ fStar ∈ ctx.K,
      (∀ f' ∈ ctx.K, ∑ l, ctx.p t l * ctx.svc f' l ≤ ∑ l, ctx.p t l * ctx.svc fStar l) ∧
      (∀ l, deriv (fun s => ctx.p s l) t =
        projDrift (ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc fStar l)) (ctx.p t l)) := by
  choose fm hfm_mem hfm_opt hfm_deriv using fun m => ctx.exists_delta_approx ht_pos m
  obtain ⟨fStar, hfStar_mem, χ, hχ_mono, hχ_lim⟩ := ctx.hK_compact.tendsto_subseq hfm_mem
  have hδ_lim : Tendsto (fun r => (1 : ℝ) / ((χ r : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hχ_mono.tendsto_atTop
  have hfStar_opt : ∀ f' ∈ ctx.K,
      ∑ l, ctx.p t l * ctx.svc f' l ≤ ∑ l, ctx.p t l * ctx.svc fStar l := by
    intro f' hf'
    have hrhs : Tendsto (fun r => ∑ l, ctx.p t l * ctx.svc (fm (χ r)) l +
          2 * (Fintype.card L : ℝ) * ctx.Msvc * (ctx.B * (1 / ((χ r : ℝ) + 1))))
        atTop (𝓝 (∑ l, ctx.p t l * ctx.svc fStar l)) := by
      have h1 : Tendsto (fun r => ∑ l, ctx.p t l * ctx.svc (fm (χ r)) l) atTop
          (𝓝 (∑ l, ctx.p t l * ctx.svc fStar l)) :=
        tendsto_finsetSum Finset.univ fun l _ =>
          tendsto_const_nhds.mul
            (((continuous_apply l).comp ctx.hsvc_cont).continuousAt.tendsto.comp hχ_lim)
      have h2 : Tendsto (fun r => 2 * (Fintype.card L : ℝ) * ctx.Msvc *
            (ctx.B * (1 / ((χ r : ℝ) + 1)))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (hδ_lim.const_mul ctx.B).const_mul (2 * (Fintype.card L : ℝ) * ctx.Msvc)
      simpa only [add_zero] using h1.add h2
    exact ge_of_tendsto hrhs (Eventually.of_forall fun r => hfm_opt (χ r) f' hf')
  refine ⟨fStar, hfStar_mem, hfStar_opt, fun l => ?_⟩
  have hslope_lim : Tendsto (fun r => (ctx.p (t + 1 / ((χ r : ℝ) + 1)) l - ctx.p t l) /
        (1 / ((χ r : ℝ) + 1))) atTop (𝓝 (deriv (fun s => ctx.p s l) t)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp (hdiff_t l).hasDerivAt
    have harg : Tendsto (fun r => t + 1 / ((χ r : ℝ) + 1)) atTop (𝓝[≠] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [add_zero] using tendsto_const_nhds.add hδ_lim)
        (Eventually.of_forall fun r => ne_of_gt (lt_add_of_pos_right t (by positivity)))
    exact (h1.comp harg).congr fun r => by simp [slope_def_field]
  have hsvc_l_lim : Tendsto (fun r => ctx.svc (fm (χ r)) l) atTop (𝓝 (ctx.svc fStar l)) :=
    ((continuous_apply l).comp ctx.hsvc_cont).continuousAt.tendsto.comp hχ_lim
  have hg_cont_l : ContinuousWithinAt (fun q => ctx.g q l) {q | ∀ l', 0 ≤ q l'} (ctx.p t) :=
    (continuous_apply l).continuousAt.continuousWithinAt.comp
      (ctx.hg_cont (ctx.p t) (ctx.hp_nn t ht_pos.le)) (mapsTo_univ _ _)
  have hg_ball : ∀ {ε ρ δr : ℝ}, 0 < ρ → δr < ρ / (ctx.B + 1) →
      (∀ q, (∀ l', 0 ≤ q l') → dist q (ctx.p t) < ρ → |ctx.g q l - ctx.g (ctx.p t) l| < ε) →
      ∀ q, (∀ l', 0 ≤ q l') → (∀ l', |q l' - ctx.p t l'| ≤ ctx.B * δr) →
        |ctx.g q l - ctx.g (ctx.p t) l| ≤ ε := by
    intro ε ρ δr hρ hδr hcont q hq0 hq_dist
    have hdist : dist q (ctx.p t) < ρ := by
      rw [dist_pi_lt_iff hρ]
      intro l'
      rw [Real.dist_eq]
      have h1 := hq_dist l'
      have hB1 : (0 : ℝ) < ctx.B + 1 := by linarith [ctx.hB0]
      have h3 : (ctx.B + 1) * (ρ / (ctx.B + 1)) = ρ := by field_simp [hB1.ne']
      rcases eq_or_lt_of_le ctx.hB0 with hB0 | hBpos
      · rw [← hB0, zero_mul] at h1; linarith
      · have hmul : ctx.B * δr < ctx.B * (ρ / (ctx.B + 1)) := mul_lt_mul_of_pos_left hδr hBpos
        have hle2 : ctx.B * (ρ / (ctx.B + 1)) ≤ (ctx.B + 1) * (ρ / (ctx.B + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
    exact (hcont q hq0 hdist).le
  have hlower : ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc fStar l) ≤
      deriv (fun s => ctx.p s l) t := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousWithinAt_iff.mp hg_cont_l (ε / 2) (half_pos hε)
    have hB1 : 0 < ctx.B + 1 := by linarith [ctx.hB0]
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hδ_lim (ρ / (ctx.B + 1)) (by positivity)
    have hev : ∀ᶠ r in atTop,
        ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc (fm (χ r)) l) - ε / 2 ≤
          (ctx.p (t + 1 / ((χ r : ℝ) + 1)) l - ctx.p t l) / (1 / ((χ r : ℝ) + 1)) := by
      filter_upwards [eventually_ge_atTop R] with r hr
      have hδr : 1 / ((χ r : ℝ) + 1) < ρ / (ctx.B + 1) := by
        have h1 := hR r hr
        rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
      exact (hfm_deriv (χ r) l (ε / 2) (half_pos hε)
        (hg_ball hρ_pos hδr fun q hq0 hd => by simpa only [Real.dist_eq] using hρ hq0 hd)).1
    have hlim_le := le_of_tendsto_of_tendsto
      ((tendsto_const_nhds.sub (tendsto_const_nhds.add hsvc_l_lim)).sub tendsto_const_nhds)
      hslope_lim hev
    linarith
  rcases (ctx.hp_nn t ht_pos.le l).eq_or_lt with hpz | hppos
  · have hloc_min : IsLocalMin (fun s => ctx.p s l) t := by
      filter_upwards [Ioi_mem_nhds ht_pos] with s hs
      rw [← hpz]
      exact ctx.hp_nn s (mem_Ioi.mp hs).le l
    have hd0 : deriv (fun s => ctx.p s l) t = 0 := hloc_min.deriv_eq_zero
    rw [hd0, ← hpz]
    simp only [projDrift, le_rfl, ↓reduceIte]
    rw [hd0] at hlower
    exact (max_eq_right hlower).symm
  · have hupper : deriv (fun s => ctx.p s l) t ≤
        ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc fStar l) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousWithinAt_iff.mp hg_cont_l (ε / 2) (half_pos hε)
      have hB1 : 0 < ctx.B + 1 := by linarith [ctx.hB0]
      obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hδ_lim
        (min (ρ / (ctx.B + 1)) (ctx.p t l / (4 * (ctx.B + 1)))) (by positivity)
      have hev : ∀ᶠ r in atTop,
          (ctx.p (t + 1 / ((χ r : ℝ) + 1)) l - ctx.p t l) / (1 / ((χ r : ℝ) + 1)) ≤
            ctx.g (ctx.p t) l - (ctx.c₀ l + ctx.svc (fm (χ r)) l) + ε / 2 := by
        filter_upwards [eventually_ge_atTop R] with r hr
        have hδr : 1 / ((χ r : ℝ) + 1) <
            min (ρ / (ctx.B + 1)) (ctx.p t l / (4 * (ctx.B + 1))) := by
          have h1 := hR r hr
          rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
        have h4B : 4 * ctx.B * (1 / ((χ r : ℝ) + 1)) < ctx.p t l := by
          have h1 : 1 / ((χ r : ℝ) + 1) < ctx.p t l / (4 * (ctx.B + 1)) :=
            hδr.trans_le (min_le_right _ _)
          have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < 4 * (ctx.B + 1))
          rw [mul_div_cancel₀ _ (by positivity : (4 * (ctx.B + 1) : ℝ) ≠ 0)] at h2
          have h3 : 0 ≤ 4 * (1 / ((χ r : ℝ) + 1)) := by positivity
          linarith
        exact (hfm_deriv (χ r) l (ε / 2) (half_pos hε)
          (hg_ball hρ_pos (hδr.trans_le (min_le_left _ _))
            fun q hq0 hd => by simpa only [Real.dist_eq] using hρ hq0 hd)).2 h4B
      have hlim_le := le_of_tendsto_of_tendsto hslope_lim
        ((tendsto_const_nhds.sub (tendsto_const_nhds.add hsvc_l_lim)).add tendsto_const_nhds)
        hev
      linarith
    simp only [projDrift, not_le.mpr hppos, ↓reduceIte]
    exact le_antisymm hupper hlower

end CompactSelEuler

private theorem projDrift_integral_eq_of_ae_deriv {L : Type*} [Finite L]
    {p : ℝ → L → ℝ} {p₀ : L → ℝ} {F : ℝ → L → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hp0 : p 0 = p₀)
    (hp_lip : ∀ l, ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), |p t l - p s l| ≤ B * |t - s|)
    (hf_deriv : ∀ t, 0 < t → (∀ l, DifferentiableAt ℝ (fun s => p s l) t) →
      ∀ l, deriv (fun s => p s l) t = projDrift (F t l) (p t l)) :
    ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => projDrift (F s l) (p s l)) volume 0 t ∧
      p t l = p₀ l + ∫ s in (0 : ℝ)..t, projDrift (F s l) (p s l) := by
  intro l t ht
  have hp_ac : ∀ l', AbsolutelyContinuousOnInterval (fun s => p s l') 0 t := fun l' => by
    have hlipOn : LipschitzOnWith (Real.toNNReal B) (fun s => p s l') (uIcc 0 t) :=
      lipschitzOnWith_iff_dist_le_mul.mpr fun a ha b hb => by
        rw [uIcc_of_le (mem_Ici.mp ht)] at ha hb
        simpa only [Real.dist_eq, Real.coe_toNNReal B hB0] using hp_lip l' b hb.1 a ha.1
    exact hlipOn.absolutelyContinuousOnInterval
  have hae_all : ∀ᵐ s, s ∈ uIcc (0 : ℝ) t → ∀ l', DifferentiableAt ℝ (fun v => p v l') s := by
    have hall : ∀ l' : L, ∀ᵐ s, s ∈ uIcc (0 : ℝ) t → DifferentiableAt ℝ (fun v => p v l') s :=
      fun l' => (hp_ac l').ae_differentiableAt
    filter_upwards [ae_all_iff.mpr hall] with s hs hs_mem l'
    exact hs l' hs_mem
  have hae_eq : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) t →
      deriv (fun v => p v l) s = projDrift (F s l) (p s l) := by
    filter_upwards [hae_all] with s hs hs_uIoc
    rw [uIoc_of_le (mem_Ici.mp ht)] at hs_uIoc
    have hs_uIcc : s ∈ uIcc (0 : ℝ) t := by rw [uIcc_of_le ht]; exact Ioc_subset_Icc_self hs_uIoc
    exact hf_deriv s hs_uIoc.1 (hs hs_uIcc) l
  have hproj_int : IntervalIntegrable (fun s => projDrift (F s l) (p s l)) volume 0 t := by
    refine (hp_ac l).intervalIntegrable_deriv.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    exact hae_eq
  have hint_eq : ∫ s in (0 : ℝ)..t, projDrift (F s l) (p s l) = p t l - p₀ l := by
    rw [← intervalIntegral.integral_congr_ae hae_eq, (hp_ac l).integral_deriv_eq_sub, hp0]
  exact ⟨hproj_int, by linarith⟩

/-- **Global Carathéodory existence for projected-orthant dynamics with compact convex selection**
(covering wireline fixed-bid, wireline myopic, and wireless Max-Weight dual dynamics):
given a bounded continuous arrival map `g` on the nonnegative orthant, constant baseline `c₀`,
linear service map `svc : (S → ℝ) →ₗ[ℝ] (L → ℝ)`, compact convex `K ⊆ S → ℝ`, and a maximizer
selector `sel p ∈ K` of `f ↦ ∑ l, p l * svc f l`, there exist a globally `B`-Lipschitz
Carathéodory trajectory `p : ℝ → L → ℝ` on `[0, ∞)` and a selection `f : ℝ → S → ℝ` solving
`p t l = p₀ l + ∫_0^t projDrift (g (p s) l - (c₀ l + svc (f s) l)) (p s l) ds`, realized as the
uniform-on-compacts limit of a subsequence of explicit projected Euler interpolants. -/
theorem exists_projDrift_trajectory_of_compactSelection {L S : Type*} [Fintype L] [Finite S]
    {K : Set (S → ℝ)} (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    {g : (L → ℝ) → L → ℝ} {c₀ : L → ℝ} {svc : (S → ℝ) →ₗ[ℝ] (L → ℝ)}
    {sel : (L → ℝ) → (S → ℝ)} {B : ℝ} (hB0 : 0 ≤ B)
    (hg_cont : ContinuousOn g {p | ∀ l, 0 ≤ p l})
    (hsel_mem : ∀ p, (∀ l, 0 ≤ p l) → sel p ∈ K)
    (hsel_max : ∀ p, (∀ l, 0 ≤ p l) → ∀ f' ∈ K,
      ∑ l, p l * svc f' l ≤ ∑ l, p l * svc (sel p) l)
    (hB : ∀ p, (∀ l, 0 ≤ p l) → ∀ f ∈ K, ∀ l, |g p l - (c₀ l + svc f l)| ≤ B)
    {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l) :
    ∃ (f : ℝ → S → ℝ) (p : ℝ → L → ℝ),
      p 0 = p₀ ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ p t l) ∧
      (∀ t ∈ Ici (0 : ℝ), f t ∈ K ∧
        ∀ f' ∈ K, ∑ l, p t l * svc f' l ≤ ∑ l, p t l * svc (f t) l) ∧
      (∀ l, ∀ t ∈ Ici (0 : ℝ),
        IntervalIntegrable
          (fun s => projDrift (g (p s) l - (c₀ l + svc (f s) l)) (p s l)) volume 0 t ∧
        p t l = p₀ l +
          ∫ s in (0 : ℝ)..t, projDrift (g (p s) l - (c₀ l + svc (f s) l)) (p s l)) ∧
      ∃ diag : ℕ → ℕ, StrictMono diag ∧
        ∀ T ∈ Ici (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ l,
          |projEulerInterp
              (projEulerSeq g c₀ svc sel p₀ (1 / ((diag n : ℝ) + 1)))
              (1 / ((diag n : ℝ) + 1)) t l - p t l| < ε := by
  let hseq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hh_pos : ∀ n, 0 < hseq n := fun n => by dsimp only [hseq]; positivity
  let seq : ℕ → ℕ → L → ℝ := fun n => projEulerSeq g c₀ svc sel p₀ (hseq n)
  let u : ℕ → ℝ → L → ℝ := fun n => projEulerInterp (seq n) (hseq n)
  have hseq_nn : ∀ n k l, 0 ≤ seq n k l := fun n =>
    projEulerSeq_nonneg g c₀ svc sel hp₀ (hseq n)
  have hstep : ∀ n k l, |seq n (k + 1) l - seq n k l| ≤ hseq n * B := fun n k l =>
    abs_max_zero_add_sub_le (hseq_nn n k l) (hh_pos n)
      (hB (seq n k) (hseq_nn n k) (sel (seq n k)) (hsel_mem _ (hseq_nn n k)) l)
  have hu0 : ∀ n, u n 0 = p₀ := fun n => projEulerInterp_zero (seq n) (hseq n)
  have hu_lip : ∀ n l, ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      |u n t l - u n s l| ≤ B * |t - s| := fun n l s hs t ht =>
    abs_projEulerInterp_sub_le (hh_pos n) (hstep n) hs ht l
  obtain ⟨diag, p, hdiag_mono, hp0, hp_lip, hp_unif⟩ :=
    exists_subseq_tendstoUniformly_on_Icc hB0 hu0 hu_lip
  have hp_nn : ∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ p t l := by
    intro t ht l
    by_contra hlt
    push Not at hlt
    obtain ⟨N, hN⟩ := hp_unif t ht (-p t l) (neg_pos.mpr hlt)
    have h1 := hN N le_rfl t ⟨ht, le_rfl⟩ l
    have h2 : 0 ≤ u (diag N) t l := projEulerInterp_nonneg (hseq_nn (diag N)) (hh_pos _) ht l
    rw [abs_lt] at h1
    linarith
  have hsvc_cont : Continuous svc := svc.continuous_of_finiteDimensional
  obtain ⟨Msvc, hMsvc0, hMsvc⟩ : ∃ M ≥ 0, ∀ f ∈ K, ∀ l, |svc f l| ≤ M := by
    have hK_ne : K.Nonempty := ⟨sel p₀, hsel_mem p₀ hp₀⟩
    have hcont_norm : Continuous (fun f : S → ℝ => ∑ l : L, |svc f l|) :=
      continuous_finsetSum _ fun l _ => ((continuous_apply l).comp hsvc_cont).abs
    obtain ⟨fMax, _, hfMax⟩ := hK_compact.exists_isMaxOn hK_ne hcont_norm.continuousOn
    refine ⟨∑ l : L, |svc fMax l|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun f hf l => ?_⟩
    exact (Finset.single_le_sum (fun l' _ => abs_nonneg (svc f l')) (Finset.mem_univ l)).trans
      (hfMax hf)
  let ctx : CompactSelEuler L S :=
    { K, g, c₀, svc, sel, p₀, B, Msvc, hK_compact, hK_convex, hB0, hMsvc0, hg_cont, hsvc_cont,
      hsel_mem, hsel_max, hB, hMsvc, hp₀,
      hn := fun n => hseq (diag n),
      hhn_pos := fun n => hh_pos (diag n),
      hhn_lim := tendsto_one_div_add_atTop_nhds_zero_nat.comp hdiag_mono.tendsto_atTop,
      seq := fun n => seq (diag n),
      hseq_nn := fun n => hseq_nn (diag n),
      hseq_step := fun _ _ _ => rfl,
      p, hp_nn, hp_lip, hp_unif }
  classical
  let good : ℝ → Prop := fun t => 0 < t ∧ ∀ l, DifferentiableAt ℝ (fun s => p s l) t
  have hgood_extract : ∀ t, good t → ∃ fStar ∈ K,
      (∀ f' ∈ K, ∑ l, p t l * svc f' l ≤ ∑ l, p t l * svc fStar l) ∧
      (∀ l, deriv (fun s => p s l) t =
        projDrift (g (p t) l - (c₀ l + svc fStar l)) (p t l)) := fun t ht =>
    ctx.exists_deriv_eq_projDrift ht.1 ht.2
  let f : ℝ → S → ℝ := fun t =>
    if h : good t then Classical.choose (hgood_extract t h) else sel (p t)
  have hf_prop : ∀ t ∈ Ici (0 : ℝ), f t ∈ K ∧
      ∀ f' ∈ K, ∑ l, p t l * svc f' l ≤ ∑ l, p t l * svc (f t) l := by
    intro t ht
    dsimp only [f]
    split_ifs with h
    · exact ⟨(Classical.choose_spec (hgood_extract t h)).1,
        (Classical.choose_spec (hgood_extract t h)).2.1⟩
    · exact ⟨hsel_mem (p t) (hp_nn t ht), hsel_max (p t) (hp_nn t ht)⟩
  have hf_deriv : ∀ t, 0 < t → (∀ l, DifferentiableAt ℝ (fun s => p s l) t) → ∀ l,
      deriv (fun s => p s l) t = projDrift (g (p t) l - (c₀ l + svc (f t) l)) (p t l) := by
    intro t ht hdiff l
    dsimp only [f]
    rw [dite_eq_left ⟨ht, hdiff⟩]
    exact (Classical.choose_spec (hgood_extract t ⟨ht, hdiff⟩)).2.2 l
  exact ⟨f, p, hp0, hp_nn, hf_prop,
    projDrift_integral_eq_of_ae_deriv hB0 hp0 hp_lip hf_deriv, diag, hdiag_mono, hp_unif⟩

/-! ### Part 3: Clamped myopic rate map for strictly concave admissible utilities -/

open Classical in
/-- Bounded myopic rate response on `[0, X]` for a strictly concave admissible utility `u`:
* returns `0` when `derivWithin u (Ici 0) 0 ≤ q`,
* returns `X` when `q ≤ derivWithin u (Ici 0) X`, and
* returns the unique `x ∈ [0, X]` solving `derivWithin u (Ici 0) x = q` otherwise. -/
noncomputable def clampedMyopicRate (u : ℝ → ℝ) (X q : ℝ) : ℝ :=
  if derivWithin u (Ici 0) 0 ≤ q then 0
  else if q ≤ derivWithin u (Ici 0) X then X
  else if h : ∃ x ∈ Icc (0 : ℝ) X, derivWithin u (Ici 0) x = q then Classical.choose h else 0

theorem clampedMyopicRate_spec {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    {X : ℝ} (hX : 0 ≤ X) (q : ℝ) :
    let x := clampedMyopicRate u X q
    x ∈ Icc (0 : ℝ) X ∧
    derivWithin u (Ici 0) x = max (derivWithin u (Ici 0) X) (min q (derivWithin u (Ici 0) 0)) := by
  classical
  have hcont : ContinuousOn (derivWithin u (Ici 0)) (Icc 0 X) := fun z hz =>
    (continuousWithinAt_derivWithin_of_admissible hu hz.1).mono fun w hw => hw.1
  have hanti : AntitoneOn (derivWithin u (Ici 0)) (Ici 0) := hu.derivWithin_antitoneOn
  have hle_end : derivWithin u (Ici 0) X ≤ derivWithin u (Ici 0) 0 := hanti le_rfl hX hX
  dsimp only [clampedMyopicRate]
  split_ifs with hhi hlo hex
  · refine ⟨⟨le_rfl, hX⟩, ?_⟩
    rw [min_eq_right hhi, max_eq_right hle_end]
  · refine ⟨⟨hX, le_rfl⟩, ?_⟩
    have hlt_hi : q < derivWithin u (Ici 0) 0 := not_le.mp hhi
    rw [min_eq_left hlt_hi.le, max_eq_left hlo]
  · obtain ⟨hmem, heq⟩ := Classical.choose_spec hex
    have hlt_hi : q < derivWithin u (Ici 0) 0 := not_le.mp hhi
    have hgt_lo : derivWithin u (Ici 0) X < q := not_le.mp hlo
    refine ⟨hmem, ?_⟩
    rw [heq, min_eq_left hlt_hi.le, max_eq_right hgt_lo.le]
  · exfalso
    have hlt_hi : q < derivWithin u (Ici 0) 0 := not_le.mp hhi
    have hgt_lo : derivWithin u (Ici 0) X < q := not_le.mp hlo
    exact hex (intermediate_value_Icc' hX hcont ⟨hgt_lo.le, hlt_hi.le⟩)

theorem continuous_clampedMyopicRate {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    (hstrict : StrictConcaveOn ℝ (Ici 0) u) {X : ℝ} (hX : 0 ≤ X) :
    Continuous (clampedMyopicRate u X) := by
  have hanti := strictAntiOn_derivWithin_of_strictConcaveOn hstrict hu.differentiableOn
  rw [Metric.continuous_iff]
  intro q ε hε
  obtain ⟨η, hη_pos, hmod⟩ := uniform_modulus_of_strictAntiOn hanti hX hε
  refine ⟨η, hη_pos, fun q' hq' => ?_⟩
  rw [Real.dist_eq] at hq' ⊢
  obtain ⟨hmem, heq⟩ := clampedMyopicRate_spec hu hX q
  obtain ⟨hmem', heq'⟩ := clampedMyopicRate_spec hu hX q'
  have hclamp_lip : ∀ a b lo hi : ℝ,
      |max lo (min a hi) - max lo (min b hi)| ≤ |a - b| := fun a b lo hi =>
    calc |max lo (min a hi) - max lo (min b hi)|
        ≤ max |lo - lo| |min a hi - min b hi| := abs_max_sub_max_le_max lo (min a hi) lo (min b hi)
      _ = |min a hi - min b hi| := by simp
      _ ≤ max |a - b| |hi - hi| := abs_min_sub_min_le_max a hi b hi
      _ = |a - b| := by simp
  have hg_lt : |derivWithin u (Ici 0) (clampedMyopicRate u X q') -
      derivWithin u (Ici 0) (clampedMyopicRate u X q)| < η := by
    rw [heq', heq]
    exact (hclamp_lip q' q _ _).trans_lt hq'
  exact hmod _ hmem' _ hmem hg_lt

theorem clampedMyopicRate_eq_cap_of_lt {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    {X q : ℝ} (hX : 0 ≤ X) (hlt : q < derivWithin u (Ici 0) X) :
    clampedMyopicRate u X q = X := by
  have hle_end : derivWithin u (Ici 0) X ≤ derivWithin u (Ici 0) 0 :=
    hu.derivWithin_antitoneOn le_rfl hX hX
  dsimp only [clampedMyopicRate]
  rw [ite_eq_right (not_le.mpr (hlt.trans_le hle_end)), ite_eq_left hlt.le]

theorem clampedMyopicRate_myopic_of_ge {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    {X q : ℝ} (hX : 0 ≤ X) (hge : derivWithin u (Ici 0) X ≤ q) :
    derivWithin u (Ici 0) (clampedMyopicRate u X q) ≤ q ∧
      (0 < clampedMyopicRate u X q → derivWithin u (Ici 0) (clampedMyopicRate u X q) = q) := by
  obtain ⟨_, heq⟩ := clampedMyopicRate_spec hu hX q
  constructor
  · rw [heq]
    exact max_le hge (min_le_left _ _)
  · intro hpos
    by_cases hhi : derivWithin u (Ici 0) 0 ≤ q
    · exfalso
      have : clampedMyopicRate u X q = 0 := by simp [clampedMyopicRate, hhi]
      linarith
    · rw [heq, min_eq_left (not_le.mp hhi).le, max_eq_right hge]

/-- First-order variational inequality for `clampedMyopicRate`: for any `y ∈ [0, X]`,
`u y - u (clampedMyopicRate u X q) ≤ q * (y - clampedMyopicRate u X q)` regardless of whether `q`
lies below `u'(X)`, above `u'(0)`, or in between. -/
theorem utility_sub_clampedMyopicRate_le {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    {X q y : ℝ} (hX : 0 ≤ X) (hy : y ∈ Icc (0 : ℝ) X) :
    u y - u (clampedMyopicRate u X q) ≤ q * (y - clampedMyopicRate u X q) := by
  set x := clampedMyopicRate u X q
  obtain ⟨hx_mem, hderiv⟩ := clampedMyopicRate_spec hu hX q
  have htan :=
    hu.concaveOn.le_add_mul_of_hasDerivWithinAt hx_mem.1 hy.1 (hu.hasDerivWithinAt hx_mem.1)
  have hle : derivWithin u (Ici 0) x * (y - x) ≤ q * (y - x) := by
    by_cases hhi : derivWithin u (Ici 0) 0 ≤ q
    · have hx0 : x = 0 := by simp [x, clampedMyopicRate, hhi]
      rw [hx0, sub_zero]
      exact mul_le_mul_of_nonneg_right hhi hy.1
    · by_cases hlo : q ≤ derivWithin u (Ici 0) X
      · have hxX : x = X := by
          dsimp only [x, clampedMyopicRate]
          rw [ite_eq_right hhi, ite_eq_left hlo]
        rw [hxX]
        have hsub : y - X ≤ 0 := sub_nonpos.mpr hy.2
        have := mul_le_mul_of_nonpos_right hlo hsub
        linarith
      · have hq_eq : derivWithin u (Ici 0) x = q := by
          rw [hderiv, min_eq_left (not_le.mp hhi).le, max_eq_right (not_le.mp hlo).le]
        rw [hq_eq]
  linarith

/-- Uniqueness of a myopic price-taking rate vector at equal route prices for strictly concave
admissible utilities. -/
theorem myopic_rate_eq_of_routePrice_eq {u : ℝ → ℝ}
    (hu : IsAdmissibleUtility u) (hstrict : StrictConcaveOn ℝ (Ici 0) u)
    {x₁ x₂ q : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hle₁ : derivWithin u (Ici 0) x₁ ≤ q) (heq₁ : 0 < x₁ → derivWithin u (Ici 0) x₁ = q)
    (hle₂ : derivWithin u (Ici 0) x₂ ≤ q) (heq₂ : 0 < x₂ → derivWithin u (Ici 0) x₂ = q) :
    x₁ = x₂ := by
  have hanti := strictAntiOn_derivWithin_of_strictConcaveOn hstrict hu.differentiableOn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hanti hx₁ hx₂ hlt, hle₁, heq₂ (lt_of_le_of_lt hx₁ hlt)]
  · linarith [hanti hx₂ hx₁ hgt, hle₂, heq₁ (lt_of_le_of_lt hx₂ hgt)]

/-! ### Part 4: Wireline fixed-bid and myopic trajectory existence, uniqueness & convergence -/

namespace NetworkUtilityModel

variable {R L : Type*} (M : NetworkUtilityModel R L)

private theorem sum_price_sub_mul_dualDrift_sub_eq [Fintype R] [Fintype L] [DecidableEq L]
    (p₁ p₂ : L → ℝ) (x₁ x₂ : R → ℝ) :
    ∑ l, (p₁ l - p₂ l) * ((M.linkLoad x₁ l - M.capacity l) - (M.linkLoad x₂ l - M.capacity l)) =
      ∑ r, (M.routePrice p₁ r - M.routePrice p₂ r) * (x₁ r - x₂ r) := by
  have h1 : ∀ l, (p₁ l - p₂ l) *
      ((M.linkLoad x₁ l - M.capacity l) - (M.linkLoad x₂ l - M.capacity l)) =
      (p₁ l - p₂ l) * M.linkLoad (fun r => x₁ r - x₂ r) l := fun l => by
    rw [M.linkLoad_sub]; ring
  simp_rw [h1]
  simpa only [M.routePrice_sub] using
    (M.sum_routePrice_mul_eq_sum_price_mul_linkLoad (fun l => p₁ l - p₂ l)
      (fun r => x₁ r - x₂ r)).symm

private theorem abs_linkLoad_sub_capacity_le [Fintype R] [Fintype L] [DecidableEq L]
    (hcap : ∀ l, 0 ≤ M.capacity l) {x X : R → ℝ}
    (hx : ∀ r, 0 ≤ x r ∧ x r ≤ X r) (l : L) :
    |M.linkLoad x l - M.capacity l| ≤ (∑ r : R, X r) + ∑ l' : L, M.capacity l' := by
  have hX0 : ∀ r, 0 ≤ X r := fun r => (hx r).1.trans (hx r).2
  have hload_nn : 0 ≤ M.linkLoad x l := Finset.sum_nonneg fun r _ => (hx r).1
  have hload_le : M.linkLoad x l ≤ ∑ r : R, X r :=
    (Finset.sum_le_sum fun r _ => (hx r).2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ => hX0 r)
  have hcap_le : M.capacity l ≤ ∑ l' : L, M.capacity l' :=
    Finset.single_le_sum (fun l' _ => hcap l') (Finset.mem_univ l)
  have hsum_r_nn : 0 ≤ ∑ r : R, X r := Finset.sum_nonneg fun r _ => hX0 r
  have hsum_l_nn : 0 ≤ ∑ l' : L, M.capacity l' := Finset.sum_nonneg fun l' _ => hcap l'
  rw [abs_le]
  exact ⟨by linarith [hcap l], by linarith [hcap l]⟩

/-- **Global uniqueness of fixed-bid dual congestion-control trajectories**
([OzdaglarSrikant2007], §22.1, Eqs. (22.13)–(22.14), pp. 575–576): any two Carathéodory
trajectories starting at `p₁ 0 = p₂ 0` with `x_r = w_r / q_r` coincide on `[0, ∞)`. -/
theorem IsDualPriceTrajectory.eqOn_of_fixedBids [Fintype R] [Finite L] [DecidableEq L]
    {M : NetworkUtilityModel R L} {w : R → ℝ} {x₁ x₂ : ℝ → R → ℝ} {p₁ p₂ : ℝ → L → ℝ}
    (hw : ∀ r, 0 < w r)
    (h₁ : M.IsDualPriceTrajectory x₁ p₁) (h₂ : M.IsDualPriceTrajectory x₂ p₂)
    (hq₁ : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 < M.routePrice (p₁ t) r)
    (hq₂ : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 < M.routePrice (p₂ t) r)
    (hctrl₁ : ∀ t ∈ Ici (0 : ℝ), ∀ r, x₁ t r = w r / M.routePrice (p₁ t) r)
    (hctrl₂ : ∀ t ∈ Ici (0 : ℝ), ∀ r, x₂ t r = w r / M.routePrice (p₂ t) r)
    (hinit : p₁ 0 = p₂ 0) :
    (∀ t ∈ Ici (0 : ℝ), p₁ t = p₂ t) ∧ ∀ t ∈ Ici (0 : ℝ), x₁ t = x₂ t := by
  let : Fintype L := Fintype.ofFinite L
  have hp_eq : ∀ t ∈ Ici (0 : ℝ), p₁ t = p₂ t :=
    eqOn_of_monotone_projDrift_traj h₁.1 h₂.1 h₁.2 h₂.2 hinit fun s hs => by
      rw [M.sum_price_sub_mul_dualDrift_sub_eq]
      refine Finset.sum_nonpos fun r _ => ?_
      rw [hctrl₁ s hs r, hctrl₂ s hs r]
      have hid : (M.routePrice (p₁ s) r - M.routePrice (p₂ s) r) *
            (w r / M.routePrice (p₁ s) r - w r / M.routePrice (p₂ s) r) =
          -((M.routePrice (p₁ s) r - M.routePrice (p₂ s) r) ^ 2 *
            (w r / (M.routePrice (p₁ s) r * M.routePrice (p₂ s) r))) := by
        field_simp [(hq₁ s hs r).ne', (hq₂ s hs r).ne']
        ring
      rw [hid]
      exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _)
        (div_nonneg (hw r).le (mul_nonneg (hq₁ s hs r).le (hq₂ s hs r).le)))
  refine ⟨hp_eq, fun t ht => funext fun r => ?_⟩
  rw [hctrl₁ t ht r, hctrl₂ t ht r, hp_eq t ht]

/-- Shared existence engine for wireline dual price trajectories driven by a bounded continuous
state-feedback rate map `rate : (L → ℝ) → R → ℝ`. -/
private theorem exists_isDualPriceTrajectory_of_rate [Fintype R] [Finite L] [DecidableEq L]
    (hcap : ∀ l, 0 ≤ M.capacity l)
    {rate : (L → ℝ) → R → ℝ} {X : R → ℝ}
    (hrate_cont : ∀ r, Continuous (fun p : L → ℝ => rate p r))
    (hrate_bounds : ∀ p, (∀ l, 0 ≤ p l) → ∀ r, 0 ≤ rate p r ∧ rate p r ≤ X r)
    {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l) :
    ∃ p, p 0 = p₀ ∧ M.IsDualPriceTrajectory (fun t => rate (p t)) p := by
  let : Fintype L := Fintype.ofFinite L
  let g : (L → ℝ) → L → ℝ := fun p l => M.linkLoad (rate p) l
  let B : ℝ := (∑ r : R, X r) + ∑ l : L, M.capacity l
  have hX0 : ∀ r, 0 ≤ X r := fun r =>
    (hrate_bounds p₀ hp₀ r).1.trans (hrate_bounds p₀ hp₀ r).2
  have hB0 : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun r _ => hX0 r)
    (Finset.sum_nonneg fun l _ => hcap l)
  have hg_cont : ContinuousOn g {p | ∀ l, 0 ≤ p l} :=
    (continuous_pi fun l => continuous_finsetSum _ fun r _ => hrate_cont r).continuousOn
  have hB : ∀ p, (∀ l, 0 ≤ p l) → ∀ _f ∈ (Set.univ : Set (Empty → ℝ)), ∀ l,
      |g p l - (M.capacity l + (0 : (Empty → ℝ) →ₗ[ℝ] (L → ℝ)) _f l)| ≤ B := by
    intro p hp _ _ l
    simp only [LinearMap.zero_apply, Pi.zero_apply, add_zero]
    exact M.abs_linkLoad_sub_capacity_le hcap (hrate_bounds p hp) l
  obtain ⟨_, p, hp0_eq, hp_nn, _, hp_traj, _⟩ :=
    exists_projDrift_trajectory_of_compactSelection (K := (Set.univ : Set (Empty → ℝ)))
      isCompact_univ convex_univ hB0 hg_cont (fun _ _ => Set.mem_univ _)
      (fun _ _ _ _ => le_rfl) hB hp₀ (sel := fun _ => isEmptyElim)
  refine ⟨p, hp0_eq, hp_nn, fun l t ht => ?_⟩
  simpa only [hp0_eq, LinearMap.zero_apply, Pi.zero_apply, add_zero, g] using hp_traj l t ht

/-- **Global existence of fixed-bid dual congestion-control trajectories** ([OzdaglarSrikant2007],
§22.1, Eqs. (22.13)–(22.14), pp. 575–576): for nonempty routes, positive capacities, positive bids
`w`, and any nonnegative initial price `p₀` with `0 < M.routePrice p₀ r`, there exists a global
Carathéodory trajectory `(x, p)` on `[0, ∞)` starting at `p 0 = p₀` with `0 < M.routePrice (p t) r`
and `x t r = w r / M.routePrice (p t) r`. -/
theorem exists_isDualPriceTrajectory_of_fixedBids [Fintype R] [Finite L] [DecidableEq L]
    (hroute : ∀ r, (M.route r).Nonempty) (hcap : ∀ l, 0 < M.capacity l)
    {w : R → ℝ} (hw : ∀ r, 0 < w r)
    {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l) (hq₀ : ∀ r, 0 < M.routePrice p₀ r) :
    ∃ x p, p 0 = p₀ ∧ M.IsDualPriceTrajectory x p ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r, 0 < M.routePrice (p t) r) ∧
      ∀ t ∈ Ici (0 : ℝ), ∀ r, x t r = w r / M.routePrice (p t) r := by
  let : Fintype L := Fintype.ofFinite L
  let qMin : R → ℝ := fun r =>
    min (M.routePrice p₀ r) (Finset.inf' (M.route r) (hroute r) fun l => w r / M.capacity l)
  have hqMin_pos : ∀ r, 0 < qMin r := fun r =>
    lt_min (hq₀ r) ((Finset.lt_inf'_iff (hroute r)).mpr fun l _ => div_pos (hw r) (hcap l))
  let rate : (L → ℝ) → R → ℝ := fun p r => w r / max (M.routePrice p r) (qMin r / 2)
  have hrate_cont : ∀ r, Continuous (fun p : L → ℝ => rate p r) := fun r => by
    have hq_cont : Continuous (fun p : L → ℝ => M.routePrice p r) :=
      continuous_finsetSum _ fun l _ => continuous_apply l
    exact continuous_const.div (hq_cont.max continuous_const) fun p =>
      (lt_of_lt_of_le (half_pos (hqMin_pos r)) (le_max_right _ _)).ne'
  obtain ⟨p, hp0_eq, htraj⟩ := M.exists_isDualPriceTrajectory_of_rate (fun l => (hcap l).le)
    hrate_cont (fun p _ r =>
      ⟨div_nonneg (hw r).le (le_trans (half_pos (hqMin_pos r)).le (le_max_right _ _)),
        div_le_div_of_nonneg_left (hw r).le (half_pos (hqMin_pos r)) (le_max_right _ _)⟩) hp₀
  let x : ℝ → R → ℝ := fun t r => rate (p t) r
  have hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r := fun t _ r =>
    div_nonneg (hw r).le (le_trans (half_pos (hqMin_pos r)).le (le_max_right _ _))
  have hq_ge : ∀ t ∈ Ici (0 : ℝ), ∀ r, qMin r ≤ M.routePrice (p t) r := by
    intro t ht r
    refine M.routePrice_ge_of_barrier htraj.2 (fun _ _ _ => le_rfl) hx0
      (by rw [hp0_eq]; exact min_le_left _ _) ?_ t ht
    intro s _ hlt l hl
    have hmax_lt : max (M.routePrice (p s) r) (qMin r / 2) < qMin r :=
      max_lt hlt (half_lt_self (hqMin_pos r))
    have hq_le_wc : qMin r ≤ w r / M.capacity l :=
      (min_le_right _ _).trans (Finset.inf'_le (f := fun l' => w r / M.capacity l') hl)
    have hmax_pos : 0 < max (M.routePrice (p s) r) (qMin r / 2) :=
      lt_of_lt_of_le (half_pos (hqMin_pos r)) (le_max_right _ _)
    dsimp only [x, rate]
    rw [lt_div_iff₀ hmax_pos]
    have h1 := (le_div_iff₀ (hcap l)).mp hq_le_wc
    have h2 : M.capacity l * max (M.routePrice (p s) r) (qMin r / 2) < M.capacity l * qMin r :=
      mul_lt_mul_of_pos_left hmax_lt (hcap l)
    linarith
  refine ⟨x, p, hp0_eq, htraj,
    fun t ht r => (hqMin_pos r).trans_le (hq_ge t ht r), fun t ht r => ?_⟩
  have hmax_eq : max (M.routePrice (p t) r) (qMin r / 2) = M.routePrice (p t) r :=
    max_eq_left ((half_lt_self (hqMin_pos r)).le.trans (hq_ge t ht r))
  simp only [x, rate, hmax_eq]

/-- **Unconditional global convergence of fixed-bid dual congestion control**
([OzdaglarSrikant2007], §22.1, Eqs. (22.13)–(22.14), pp. 575–576): combines global trajectory
existence, uniqueness, and Lyapunov convergence without assuming a trajectory exists. -/
theorem exists_isDualPriceTrajectory_tendsto_of_fixedBids [Fintype R] [Finite L] [DecidableEq L]
    (hroute : ∀ r, (M.route r).Nonempty) (hcap : ∀ l, 0 < M.capacity l)
    {w : R → ℝ} (hw : ∀ r, 0 < w r)
    {xStar : R → ℝ} {pStar : L → ℝ} (hkkt : M.IsWeightedPropFairKKT w xStar pStar)
    {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l) (hq₀ : ∀ r, 0 < M.routePrice p₀ r) :
    ∃ x p, p 0 = p₀ ∧ M.IsDualPriceTrajectory x p ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r, 0 < M.routePrice (p t) r) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r, x t r = w r / M.routePrice (p t) r) ∧
      Tendsto (fun t => M.routePrice (p t)) atTop (𝓝 (M.routePrice pStar)) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (Function.Injective M.routePrice → Tendsto p atTop (𝓝 pStar)) := by
  obtain ⟨x, p, hp0_eq, htraj, hqpos, hctrl⟩ :=
    M.exists_isDualPriceTrajectory_of_fixedBids hroute hcap hw hp₀ hq₀
  obtain ⟨hqlim, hxlim, hplim⟩ := htraj.tendsto_of_fixedBids hroute hcap hw hkkt hqpos hctrl
  exact ⟨x, p, hp0_eq, htraj, hqpos, hctrl, hqlim, hxlim, hplim⟩

/-- **Global uniqueness of myopic dual congestion-control trajectories** ([OzdaglarSrikant2007],
§22.1, Eqs. (22.13), (22.15), pp. 575–576): for strictly concave admissible utilities, any two
Carathéodory trajectories starting at `p₁ 0 = p₂ 0` under myopic price-taking rate control have
identical link prices and source rates for all `t ≥ 0`. -/
theorem IsDualPriceTrajectory.eqOn_of_myopic [Fintype R] [Finite L] [DecidableEq L]
    {M : NetworkUtilityModel R L} {x₁ x₂ : ℝ → R → ℝ} {p₁ p₂ : ℝ → L → ℝ}
    (hU : ∀ r, IsAdmissibleUtility (M.utility r))
    (hstrict : ∀ r, StrictConcaveOn ℝ (Ici 0) (M.utility r))
    (h₁ : M.IsDualPriceTrajectory x₁ p₁) (h₂ : M.IsDualPriceTrajectory x₂ p₂)
    (hx₁0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x₁ t r)
    (hx₂0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x₂ t r)
    (hctrl₁_le : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      derivWithin (M.utility r) (Ici 0) (x₁ t r) ≤ M.routePrice (p₁ t) r)
    (hctrl₁_eq : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      0 < x₁ t r → derivWithin (M.utility r) (Ici 0) (x₁ t r) = M.routePrice (p₁ t) r)
    (hctrl₂_le : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      derivWithin (M.utility r) (Ici 0) (x₂ t r) ≤ M.routePrice (p₂ t) r)
    (hctrl₂_eq : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      0 < x₂ t r → derivWithin (M.utility r) (Ici 0) (x₂ t r) = M.routePrice (p₂ t) r)
    (hinit : p₁ 0 = p₂ 0) :
    (∀ t ∈ Ici (0 : ℝ), p₁ t = p₂ t) ∧ ∀ t ∈ Ici (0 : ℝ), x₁ t = x₂ t := by
  let : Fintype L := Fintype.ofFinite L
  have hp_eq : ∀ t ∈ Ici (0 : ℝ), p₁ t = p₂ t :=
    eqOn_of_monotone_projDrift_traj h₁.1 h₂.1 h₁.2 h₂.2 hinit fun s hs => by
      rw [M.sum_price_sub_mul_dualDrift_sub_eq]
      refine Finset.sum_nonpos fun r _ => ?_
      have h := myopic_rate_term_le (hU r) (hx₁0 s hs r) (hx₂0 s hs r)
        (hctrl₁_le s hs r) (hctrl₁_eq s hs r) (hctrl₂_le s hs r) (hctrl₂_eq s hs r)
      exact h.1.trans h.2
  refine ⟨hp_eq, fun t ht => funext fun r => ?_⟩
  have hq_eq : M.routePrice (p₁ t) r = M.routePrice (p₂ t) r := by rw [hp_eq t ht]
  exact myopic_rate_eq_of_routePrice_eq (hU r) (hstrict r) (hx₁0 t ht r) (hx₂0 t ht r)
    (hctrl₁_le t ht r) (hctrl₁_eq t ht r)
    (hq_eq ▸ hctrl₂_le t ht r) (fun h => hq_eq ▸ hctrl₂_eq t ht r h)

/-- **Global existence of myopic dual congestion-control trajectories** ([OzdaglarSrikant2007],
§22.1, Eqs. (22.13), (22.15), pp. 575–576): for nonnegative capacities, strictly concave admissible
utilities, and any nonnegative initial price `p₀` admitting an initial myopic rate `x₀ ≥ 0`
(`U'_r(x₀ r) ≤ q_r(p₀)`), there exists a global Carathéodory trajectory `(x, p)` on `[0, ∞)` with
`p 0 = p₀` and myopic complementary slackness `U'_r(x_r(t)) ≤ q_r(t)` (equality at `0 < x_r(t)`).
-/
theorem exists_isDualPriceTrajectory_of_myopic [Fintype R] [Finite L] [DecidableEq L]
    (hcap : ∀ l, 0 ≤ M.capacity l)
    (hU : ∀ r, IsAdmissibleUtility (M.utility r))
    (hstrict : ∀ r, StrictConcaveOn ℝ (Ici 0) (M.utility r))
    {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l)
    {x₀ : R → ℝ} (hx₀0 : ∀ r, 0 ≤ x₀ r)
    (hx₀_le : ∀ r, derivWithin (M.utility r) (Ici 0) (x₀ r) ≤ M.routePrice p₀ r) :
    ∃ x p, p 0 = p₀ ∧ M.IsDualPriceTrajectory x p ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r,
        derivWithin (M.utility r) (Ici 0) (x t r) ≤ M.routePrice (p t) r) ∧
      ∀ t ∈ Ici (0 : ℝ), ∀ r,
        0 < x t r → derivWithin (M.utility r) (Ici 0) (x t r) = M.routePrice (p t) r := by
  let : Fintype L := Fintype.ofFinite L
  let X : R → ℝ := fun r => max (x₀ r) ((∑ l ∈ M.route r, M.capacity l) + 1)
  have hX0 : ∀ r, 0 ≤ X r := fun r => (hx₀0 r).trans (le_max_left _ _)
  let rate : (L → ℝ) → R → ℝ := fun p r => clampedMyopicRate (M.utility r) (X r) (M.routePrice p r)
  have hrate_cont : ∀ r, Continuous (fun p : L → ℝ => rate p r) := fun r =>
    (continuous_clampedMyopicRate (hU r) (hstrict r) (hX0 r)).comp
      (continuous_finsetSum _ fun l' _ => continuous_apply l')
  obtain ⟨p, hp0_eq, htraj⟩ := M.exists_isDualPriceTrajectory_of_rate hcap hrate_cont
    (fun p _ r => (clampedMyopicRate_spec (hU r) (hX0 r) (M.routePrice p r)).1) hp₀
  let x : ℝ → R → ℝ := fun t r => rate (p t) r
  have hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r := fun t _ r =>
    (clampedMyopicRate_spec (hU r) (hX0 r) (M.routePrice (p t) r)).1.1
  have hq_ge : ∀ t ∈ Ici (0 : ℝ), ∀ r, derivWithin (M.utility r) (Ici 0) (X r) ≤
      M.routePrice (p t) r := by
    intro t ht r
    have hq0 : derivWithin (M.utility r) (Ici 0) (X r) ≤ M.routePrice (p 0) r := by
      rw [hp0_eq]
      exact ((hU r).derivWithin_antitoneOn (hx₀0 r) (hX0 r) (le_max_left _ _)).trans (hx₀_le r)
    refine M.routePrice_ge_of_barrier htraj.2 (fun _ _ _ => le_rfl) hx0 hq0 ?_ t ht
    intro s _ hlt l hl
    have hx_eq : rate (p s) r = X r := clampedMyopicRate_eq_cap_of_lt (hU r) (hX0 r) hlt
    have hcap_le : M.capacity l ≤ ∑ l' ∈ M.route r, M.capacity l' :=
      Finset.single_le_sum (fun l' _ => hcap l') hl
    rw [hx_eq]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨x, p, hp0_eq, htraj, hx0,
    fun t ht r => (clampedMyopicRate_myopic_of_ge (hU r) (hX0 r) (hq_ge t ht r)).1,
    fun t ht r => (clampedMyopicRate_myopic_of_ge (hU r) (hX0 r) (hq_ge t ht r)).2⟩

/-- **Unconditional global convergence of myopic dual congestion control**
([OzdaglarSrikant2007], §22.1, Eqs. (22.13), (22.15), pp. 575–576): combines global trajectory
existence, uniqueness, and Lyapunov convergence without assuming a trajectory exists. -/
theorem exists_isDualPriceTrajectory_tendsto_of_myopic [Fintype R] [Finite L] [DecidableEq L]
    (hcap : ∀ l, 0 ≤ M.capacity l)
    (hU : ∀ r, IsAdmissibleUtility (M.utility r))
    (hstrict : ∀ r, StrictConcaveOn ℝ (Ici 0) (M.utility r))
    {xStar : R → ℝ} {pStar : L → ℝ} (hkkt : M.IsKKT xStar pStar)
    {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l)
    {x₀ : R → ℝ} (hx₀0 : ∀ r, 0 ≤ x₀ r)
    (hx₀_le : ∀ r, derivWithin (M.utility r) (Ici 0) (x₀ r) ≤ M.routePrice p₀ r) :
    ∃ x p, p 0 = p₀ ∧ M.IsDualPriceTrajectory x p ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r,
        derivWithin (M.utility r) (Ici 0) (x t r) ≤ M.routePrice (p t) r) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r,
        0 < x t r → derivWithin (M.utility r) (Ici 0) (x t r) = M.routePrice (p t) r) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (∀ r, 0 < xStar r →
        Tendsto (fun t => M.routePrice (p t) r) atTop (𝓝 (M.routePrice pStar r))) ∧
      ((∀ r, 0 < xStar r) → Function.Injective M.routePrice → Tendsto p atTop (𝓝 pStar)) := by
  obtain ⟨x, p, hp0_eq, htraj, hx0, hctrl_le, hctrl_eq⟩ :=
    M.exists_isDualPriceTrajectory_of_myopic hcap hU hstrict hp₀ hx₀0 hx₀_le
  obtain ⟨hxlim, hqlim, hplim⟩ :=
    htraj.tendsto_of_myopic hcap hU hstrict hkkt hx0 hctrl_le hctrl_eq
  exact ⟨x, p, hp0_eq, htraj, hx0, hctrl_le, hctrl_eq, hxlim, hqlim, hplim⟩

end NetworkUtilityModel

end Cslib.GameTheory
