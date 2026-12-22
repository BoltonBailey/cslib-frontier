/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.GateError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The columns of a narrow table

The table of a narrow task is a row table times a gate and a multiplier of the column. The gate
closes a column with too many auxiliary scores, and the multiplier is a function of detectors. Here
the error of the table is bounded by those of the row table, of the scores and of the multiplier.

## Main results

* `Cslib.rootDistPow_narrow_le`: the error of a narrow table.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib

variable {Ω V : Type*} [Fintype Ω] [Fintype V] {N u f : ℝ} {X Y : Ω → V → Prop}
  [∀ σ x, Decidable (X σ x)] [∀ σ y, Decidable (Y σ y)]

/-- The gate of a column with the scores `I`. -/
@[expose] noncomputable def columnGate (X : Ω → V → Prop) [∀ σ x, Decidable (X σ x)]
    (τ : ℝ → ℝ) (k : ℕ) (I : Ω → V → V → ℝ) (σ : Ω) (y : V) : ℝ :=
  τ (kthLargest k {x | X σ x} fun x => I σ x y)

omit [Fintype Ω] in
/-- The column gate closes when at least its rank cutoff many retained sources have unit
score or higher. -/
theorem columnGate_eq_zero_of_card_le {τ : ℝ → ℝ} {k : ℕ} (hk : 0 < k)
    (hτ : ∀ r, 1 ≤ r → τ r = 0) {I : Ω → V → V → ℝ} (σ : Ω) (y : V) {S : Finset V}
    (hcard : k ≤ S.card) (hX : ∀ x ∈ S, X σ x) (hI : ∀ x ∈ S, 1 ≤ I σ x y) :
    columnGate X τ k I σ y = 0 := by
  have hfull : k ≤ #{x ∈ ({x | X σ x} : Finset V) | 1 ≤ I σ x y} :=
    hcard.trans (card_le_card fun x hx => mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, hX x hx⟩, hI x hx⟩)
  exact hτ _ ((le_kthLargest_iff hk one_pos).2 hfull)

/-- Fourth-root product splitting in `vertexNormPow`. -/
private theorem vertexNormPow_root_mul_sub_le (hNf : 0 ≤ N * f) {a a' b b' : Ω → V → ℝ}
    (ha : ∀ σ y, 0 ≤ a σ y) (ha' : ∀ σ y, a' σ y ∈ Set.Icc 0 1)
    (hb : ∀ σ y, b σ y ∈ Set.Icc 0 1) (hb' : ∀ σ y, 0 ≤ b' σ y) :
    vertexNormPow 4 N f Y (fun σ y =>
      (a σ y * b σ y) ^ (4⁻¹ : ℝ) - (a' σ y * b' σ y) ^ (4⁻¹ : ℝ)) ≤
      8 * (vertexNormPow 4 N f Y (fun σ y => a σ y ^ (4⁻¹ : ℝ) - a' σ y ^ (4⁻¹ : ℝ)) +
        vertexNormPow 4 N f Y fun σ y => b σ y ^ (4⁻¹ : ℝ) - b' σ y ^ (4⁻¹ : ℝ)) := by
  simp only [vertexNormPow]
  rw [← mul_add, ← expect_add_distrib, mul_left_comm, mul_expect (s := univ) (a := (8 : ℝ))]
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun σ _ => ?_) (inv_nonneg.2 hNf)
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h := root_mul_sub_pow_le (s := 4) (by decide)
    (ha σ y) (ha' σ y).1 (hb σ y).1 (hb' σ y)
  norm_num only [Nat.reduceSub, Nat.reducePow, Nat.cast_ofNat] at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_left (by positivity) (hb σ y).2)
    (mul_le_of_le_one_left (by positivity) (ha' σ y).2)) (by norm_num))

/-- **The error of a narrow table.** A column has at most `k` nonzero entries with an open gate. The
multiplier does not depend on the row, so it is paid at the rate `f` of the column. -/
theorem rootDistPow_narrow_le (hN : 0 < N) (hu : 0 < u) (hf : 0 < f) {k : ℕ} (hk : 0 < k) {L C : ℝ}
    (hL : 0 ≤ L) {τ : ℝ → ℝ} (hτ0 : ∀ r, τ r ∈ Set.Icc 0 1)
    (hτ : ∀ a b, |τ a ^ (4⁻¹ : ℝ) - τ b ^ (4⁻¹ : ℝ)| ≤ L * |a - b|)
    {A A' I I' : Ω → V → V → ℝ} {g g' : Ω → V → ℝ} (hA : ∀ σ x y, 0 ≤ A σ x y)
    (hA' : ∀ σ x y, A' σ x y ∈ Set.Icc 0 C) (hI : ∀ σ x y, I σ x y ∈ Set.Icc 0 1)
    (hI' : ∀ σ x y, I' σ x y ∈ Set.Icc 0 1) (hg : ∀ σ y, g σ y ∈ Set.Icc 0 1)
    (hg' : ∀ σ y, g' σ y ∈ Set.Icc 0 1)
    (hcol : ∀ σ y, Y σ y →
      #{x ∈ ({x | X σ x} : Finset V) | A σ x y * (columnGate X τ k I σ y * g σ y) ≠ 0} ≤ k)
    (hcol' : ∀ σ y, Y σ y →
      #{x ∈ ({x | X σ x} : Finset V) | A' σ x y * (columnGate X τ k I' σ y * g' σ y) ≠ 0} ≤ k) :
    rootDistPow 4 N u X Y (fun σ x y => A σ x y * (columnGate X τ k I σ y * g σ y))
        (fun σ x y => A' σ x y * (columnGate X τ k I' σ y * g' σ y)) ≤
      8 * (rootDistPow 4 N u X Y A A' + 16 * C * k * (256 * L ^ 4 * rootDistPow 4 N u X Y I I' +
        f / u * vertexNormPow 4 N f Y fun σ y =>
          g σ y ^ (4⁻¹ : ℝ) - g' σ y ^ (4⁻¹ : ℝ))) := by
  have hNu : 0 ≤ N * u := by positivity
  have hNf : 0 ≤ N * f := by positivity
  have hmem {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
      a * b ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg ha.1 hb.1,
    (mul_le_mul_of_nonneg_left hb.2 ha.1).trans (by linarith [ha.2])⟩
  have h := rootDistPow_mul_gate_le (s := 4) (N := N) (u := u) (f := f) (X := X) (Y := Y) (K := k)
    (by decide) hN hu hf hA hA' (fun σ y => hmem (hτ0 _) (hg σ y))
    (fun σ y => hmem (hτ0 _) (hg' σ y)) hcol hcol'
  refine h.trans ?_
  norm_num only [Nat.reduceSub, Nat.reducePow, Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by norm_num)
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨σ₀⟩⟩
  · simp [rootDistPow, rowNormPow, vertexNormPow]
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · simp [rootDistPow, rowNormPow, vertexNormPow]
  have hC : 0 ≤ C := (hA' σ₀ v₀ v₀).1.trans (hA' σ₀ v₀ v₀).2
  have hG := vertexNormPow_gate_le (s := 4) (N := N) (u := u) (f := f) (X := X) (Y := Y) (by decide)
    hN hu hf hk hL (τ := fun r => τ r ^ (4⁻¹ : ℝ)) hτ I I'
  have hroot : rowNormPow 4 N u X Y (fun σ x y => I σ x y - I' σ x y) ≤
      256 * rootDistPow 4 N u X Y I I' := by
    refine (rowNormPow_sub_le_rootDistPow (by decide) hNu (C := 1) (fun σ x y _ _ => hI σ x y)
      fun σ x y _ _ => hI' σ x y).trans_eq ?_
    norm_num
  have hsplit := vertexNormPow_root_mul_sub_le (N := N) (f := f) (Y := Y) hNf
    (a := columnGate X τ k I) (a' := columnGate X τ k I')
    (fun _ _ => (hτ0 _).1) (fun _ _ => hτ0 _) hg (fun σ y => (hg' σ y).1)
  have hfu : 0 ≤ f / u := by positivity
  have hbound : f / u * vertexNormPow 4 N f Y (fun σ y =>
      (columnGate X τ k I σ y * g σ y) ^ (4⁻¹ : ℝ) -
        (columnGate X τ k I' σ y * g' σ y) ^ (4⁻¹ : ℝ)) ≤
      8 * (256 * L ^ 4 * rootDistPow 4 N u X Y I I' + f / u * vertexNormPow 4 N f Y fun σ y =>
        g σ y ^ (4⁻¹ : ℝ) - g' σ y ^ (4⁻¹ : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left hsplit hfu).trans ?_
    rw [mul_left_comm, mul_add]
    refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by norm_num)
    exact hG.trans ((mul_le_mul_of_nonneg_left hroot (by positivity)).trans_eq (by ring))
  calc _ = C * (2 * k) * (f / u * vertexNormPow 4 N f Y (fun σ y =>
      (columnGate X τ k I σ y * g σ y) ^ (4⁻¹ : ℝ) -
        (columnGate X τ k I' σ y * g' σ y) ^ (4⁻¹ : ℝ))) := by
        dsimp only [columnGate]
        ring_nf
    _ ≤ C * (2 * k) * (8 * (256 * L ^ 4 * rootDistPow 4 N u X Y I I' + f / u *
        vertexNormPow 4 N f Y fun σ y => g σ y ^ (4⁻¹ : ℝ) - g' σ y ^ (4⁻¹ : ℝ))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by
        simp only [one_div]; ring

end Cslib
