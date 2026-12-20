/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tensorizing nonnegative splittings

This original argument expands a product's output profile using a one-coordinate split.
The suffix of each input indexes a list of nonnegative functions on the first coordinate.
The split produces new products on the suffixes. Cauchy–Schwarz controls their total cost.

## Main definitions

* `profile` averages a product against the density for a prescribed output word.
* `subcube` is the indicator of a partial assignment, whose `width` counts its fixed bits.

## Main results

* `HasSplit.tensor` proves this implication for arbitrary finite powers. The split is a
  hypothesis on the gadget, so this theorem does not require a specific gadget construction.
-/

public section

namespace Cslib.Communication.Conical

open Finset
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

/-- The number of coordinates fixed by a partial assignment. -/
@[expose] def width (τ : Fin n → Option Bool) : ℕ :=
  (univ.filter fun i => (τ i).isSome).card

/-- Indicator of the set of Boolean words extending a partial assignment. -/
@[expose] def subcube (τ : Fin n → Option Bool) (z : Fin n → Bool) : ℝ :=
  if ∀ i, τ i = none ∨ τ i = some (z i) then 1 else 0

/-- Average of a product weighted by the gadget output densities. For a balanced gadget
this is the conditional average on the fiber of `z`. -/
@[expose] noncomputable def profile (G : X → Y → Bool) (u : (Fin n → X) → ℝ)
    (v : (Fin n → Y) → ℝ) (z : Fin n → Bool) : ℝ :=
  𝔼 x, 𝔼 y, (∏ i, if G (x i) (y i) = z i then (2 : ℝ) else 0) * u x * v y

private theorem expect_cons (f : (Fin (n + 1) → X) → ℝ) :
    (𝔼 x, f x) = 𝔼 x : Fin n → X, 𝔼 a, f (Fin.cons a x) := by
  rw [expect_comm, ← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv fun _ => X) _ _ (fun _ => rfl)).symm

/-- Separating the first coordinate permits a split with the two suffixes as indices. -/
theorem profile_cons (G : X → Y → Bool) (u : (Fin (n + 1) → X) → ℝ)
    (v : (Fin (n + 1) → Y) → ℝ) (e : Bool) (z : Fin n → Bool) :
    profile G u v (Fin.cons e z) =
      𝔼 x : Fin n → X, 𝔼 y : Fin n → Y,
        (∏ i, if G (x i) (y i) = z i then (2 : ℝ) else 0) *
          (𝔼 a, 𝔼 b, (if G a b = e then (2 : ℝ) else 0) *
            u (Fin.cons a x) * v (Fin.cons b y)) := by
  unfold profile
  rw [expect_cons]
  refine expect_congr rfl fun x _ => ?_
  simp_rw [expect_cons (X := Y) (n := n)]
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  simp only [mul_expect, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc,
    mul_left_comm]

private theorem width_cons (L : ℝ) (t : Option Bool) (τ : Fin n → Option Bool) :
    L ^ width (Fin.cons t τ) = (if t = none then 1 else L) * L ^ width τ := by
  unfold width
  rw [card_filter, card_filter, Fin.sum_univ_succ, pow_add]
  cases t <;> simp

private theorem subcube_cons (t : Option Bool) (τ : Fin n → Option Bool) (e : Bool)
    (z : Fin n → Bool) :
    subcube (Fin.cons t τ) (Fin.cons e z) =
      (if t = none ∨ t = some e then 1 else 0) * subcube τ z := by
  unfold subcube
  simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  split_ifs <;> simp_all

variable {Ω : Type} [Fintype Ω]

/-- Collect contributions giving the same partial assignment after prefixing a tag. -/
private noncomputable def assemble (tag : Ω → Option Bool)
    (c : Ω → (Fin n → Option Bool) → ℝ) (τ : Fin (n + 1) → Option Bool) : ℝ :=
  ∑ o, ∑ σ, if Fin.cons (tag o) σ = τ then c o σ else 0

private theorem sum_assemble (tag : Ω → Option Bool) (c : Ω → (Fin n → Option Bool) → ℝ)
    (f : (Fin (n + 1) → Option Bool) → ℝ) :
    (∑ τ, assemble tag c τ * f τ) = ∑ o, ∑ σ, c o σ * f (Fin.cons (tag o) σ) := by
  simp only [assemble, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_comm]
  simp [ite_mul]

private theorem sum_energy (w : Ω → ℝ) (A : Ω → (Fin n → X) → ℝ)
    (u : (Fin (n + 1) → X) → ℝ)
    (h : ∀ x, (∑ o, w o * A o x ^ 2) ≤ 𝔼 a, u (Fin.cons a x) ^ 2) :
    (∑ o, w o * (𝔼 x, A o x ^ 2)) ≤ 𝔼 x, u x ^ 2 := by
  simp only [mul_expect]
  rw [← expect_sum_comm, expect_cons]
  exact expect_le_expect fun x _ => h x

private theorem weighted_cauchy (w a b : Ω → ℝ)
    (hw : ∀ o, 0 ≤ w o) (ha : ∀ o, 0 ≤ a o) (hb : ∀ o, 0 ≤ b o) :
    (∑ o, w o * (Real.sqrt (a o) * Real.sqrt (b o))) ≤
      Real.sqrt (∑ o, w o * a o) * Real.sqrt (∑ o, w o * b o) := by
  refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le univ
    (fun o => mul_nonneg (hw o) (ha o)) (fun o => mul_nonneg (hw o) (hb o)))
  refine le_of_eq (sum_congr rfl fun o _ => ?_)
  rw [Real.sqrt_mul (hw o), Real.sqrt_mul (hw o), mul_mul_mul_comm,
    Real.mul_self_sqrt (hw o)]

private theorem profile_step (G : X → Y → Bool) (u : (Fin (n + 1) → X) → ℝ)
    (v : (Fin (n + 1) → Y) → ℝ) (tag : Ω → Option Bool)
    (A : Ω → (Fin n → X) → ℝ) (B : Ω → (Fin n → Y) → ℝ)
    (h : ∀ x y e, (𝔼 a, 𝔼 b, (if G a b = e then (2 : ℝ) else 0) *
        u (Fin.cons a x) * v (Fin.cons b y)) =
      ∑ o, (if tag o = none ∨ tag o = some e then (1 : ℝ) else 0) * A o x * B o y)
    (e : Bool) (z : Fin n → Bool) :
    profile G u v (Fin.cons e z) =
      ∑ o, (if tag o = none ∨ tag o = some e then (1 : ℝ) else 0) *
        profile G (A o) (B o) z := by
  rw [profile_cons]
  simp_rw [h, Finset.mul_sum, expect_sum_comm]
  simp only [profile, mul_expect, mul_assoc, mul_left_comm]

/-- An exact nonnegative subcube expansion for every finite power of a gadget with a split.
Each fixed bit costs a factor `L`. The budget uses the uniform mean square on each input. -/
theorem HasSplit.tensor {G : X → Y → Bool} {L : ℝ} (h : HasSplit G L) (hL : 0 ≤ L)
    {u : (Fin n → X) → ℝ} {v : (Fin n → Y) → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    ∃ c : (Fin n → Option Bool) → ℝ, (∀ τ, 0 ≤ c τ) ∧
      (∀ z, profile G u v z = ∑ τ, c τ * subcube τ z) ∧
      (∑ τ, L ^ width τ * c τ) ≤ Real.sqrt (𝔼 x, u x ^ 2) * Real.sqrt (𝔼 y, v y ^ 2) := by
  induction n with
  | zero =>
    refine ⟨fun _ => u default * v default, fun _ => mul_nonneg (hu _) (hv _), ?_, ?_⟩
    · intro z
      simp [profile, subcube]
    · simp [width, Real.sqrt_sq (hu _), Real.sqrt_sq (hv _)]
  | succ n ih =>
    obtain ⟨Ω, inst, tag, A, B, ha, hb, heq, hA, hB⟩ :=
      h (Fin n → X) (Fin n → Y)
        (fun x a => u (Fin.cons a x)) (fun y b => v (Fin.cons b y))
        (fun _ _ => hu _) (fun _ _ => hv _)
    choose c hc hr hk using fun o => ih (ha o) (hb o)
    refine ⟨assemble tag c, ?_, ?_, ?_⟩
    · intro τ
      refine sum_nonneg fun o _ => sum_nonneg fun σ _ => ?_
      split
      · exact hc o σ
      · exact le_rfl
    · intro z
      rw [← Fin.cons_self_tail z, profile_step G u v tag A B heq, sum_assemble]
      simp_rw [hr, Finset.mul_sum, subcube_cons]
      simp only [mul_left_comm]
    · let w (o : Ω) : ℝ := if tag o = none then 1 else L
      have hw (o : Ω) : 0 ≤ w o := by
        unfold w
        split
        · exact zero_le_one
        · exact hL
      simp_rw [mul_comm (L ^ _)]
      rw [sum_assemble]
      refine le_trans ?_ ((weighted_cauchy w (fun o => 𝔼 x, A o x ^ 2)
        (fun o => 𝔼 y, B o y ^ 2) hw (fun _ => expect_nonneg fun _ _ => sq_nonneg _)
        (fun _ => expect_nonneg fun _ _ => sq_nonneg _)).trans ?_)
      · refine sum_le_sum fun o _ => ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hk o) (hw o))
        rw [Finset.mul_sum]
        refine le_of_eq (sum_congr rfl fun σ _ => ?_)
        rw [width_cons, mul_comm, mul_assoc]
      · exact mul_le_mul (Real.sqrt_le_sqrt (sum_energy w A u hA))
          (Real.sqrt_le_sqrt (sum_energy w B v hB)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end Cslib.Communication.Conical
