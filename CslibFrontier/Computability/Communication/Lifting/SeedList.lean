/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.PairAverage
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import Mathlib.Tactic.Linarith

/-!
# Short seed lists for pair restrictions

A seed selects one position in each pair and applies a fixed XOR offset.
Each row of the smaller cube needs a seed for which every test in a given
family has small mean on the restricted cube. A single list of length one
more than the dimension suffices. Alice can then announce the index of a
suitable seed using logarithmically many bits.

## Main results

* `Cslib.Communication.Lifting.exists_seed_list` obtains a common list from
  the second moment bound for pair restrictions.
-/

public section

namespace Cslib.Communication

open Finset
open scoped BigOperators

namespace Lifting

/-- For each row the product of the costs of independent seeds has small mean.
Averaging the sum over all rows gives one list with a low-cost entry for each row. -/
theorem exists_low_cost_list {B S : Type*} [Fintype B] [Fintype S] [Nonempty S]
    (g : B → S → ℝ) (hg : ∀ b s, 0 ≤ g b s) {v : ℝ} (hv : 0 < v)
    (he : ∀ b, 𝔼 s, g b s ≤ v / 2)
    {m : ℕ} (hm : Fintype.card B < 2 ^ m) :
    ∃ p : Fin m → S, ∀ b, ∃ i, g b (p i) < v := by
  have h : (𝔼 p : Fin m → S, ∑ b, ∏ i, g b (p i)) < v ^ m := by
    rw [expect_sum_comm]
    calc
      _ ≤ ∑ _b : B, (v / 2) ^ m := by
        refine sum_le_sum fun b _ => ?_
        rw [← Cslib.ForMathlib.Fintype.prod_expect (α := fun _ : Fin m => S) (fun _ => g b)]
        rw [prod_const, card_univ, Fintype.card_fin]
        exact pow_le_pow_left₀ (expect_nonneg fun _ _ => hg b _) (he b) m
      _ < _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, div_pow, ← mul_div_assoc,
          div_lt_iff₀ (by positivity), mul_comm (v ^ m)]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hm) (by positivity)
  obtain ⟨p, _, hp⟩ := exists_lt_of_expect_lt univ_nonempty h
  refine ⟨p, fun b => ?_⟩
  by_contra! hbad
  apply hp.not_ge
  calc
    _ = ∏ _i : Fin m, v := by rw [prod_const, card_univ, Fintype.card_fin]
    _ ≤ ∏ i, g b (p i) := prod_le_prod₀ (fun _ _ => hv.le) (fun i _ => hbad i)
    _ ≤ _ := single_le_sum (f := fun y => ∏ i, g y (p i))
      (fun _ _ => prod_nonneg fun _ _ => hg _ _) (mem_univ b)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One list of selector and offset pairs serves every small row `b`. For a given row
the same list entry works simultaneously for every test in `U`. -/
theorem exists_seed_list (U : Finset ((ι × Bool → Bool) → ℝ)) {u α : ℝ} (hu : 0 < u)
    (hcard : 2 * U.card * α ^ (4 / 3 : ℝ) ≤ u ^ 2)
    (hf : ∀ f ∈ U, ∀ x, f x ∈ Set.Icc 0 1)
    (ha : ∀ f ∈ U, 𝔼 x, f x ≤ α) :
    ∃ (s : Fin (Fintype.card ι + 1) → ι → Bool)
      (x : Fin (Fintype.card ι + 1) → ι × Bool → Bool),
      ∀ b : ι → Bool, ∃ i, ∀ f ∈ U,
        (𝔼 z, f ((selected (s i)).piecewise (fun p => x i p ^^ b p.1) z)) < u := by
  let cost (b : ι → Bool) (r : (ι → Bool) × (ι × Bool → Bool)) :=
    ∑ f ∈ U, (𝔼 z, f ((selected r.1).piecewise (fun p => r.2 p ^^ b p.1) z)) ^ 2
  have hmean (b) : 𝔼 r, cost b r ≤ u ^ 2 / 2 := by
    let shift (x : ι × Bool → Bool) (p : ι × Bool) := x p ^^ b p.1
    have hshift : Function.Involutive shift := by
      intro x
      funext p
      simp [shift]
    unfold cost
    rw [expect_sum_comm]
    calc
      _ ≤ ∑ _f ∈ U, α ^ (4 / 3 : ℝ) := by
        refine sum_le_sum fun f h => ?_
        rw [Fintype.expect_prod_type]
        refine le_trans ?_ ((expect_sq_pairAverage_le f (hf f h)).trans
          (Real.rpow_le_rpow (expect_nonneg fun x _ => (hf f h x).1) (ha f h) (by norm_num)))
        apply expect_le_expect
        intro s _
        exact le_of_eq (Fintype.expect_equiv (hshift.toPerm shift) _ _ fun _ => rfl)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        linarith
  have hm : Fintype.card (ι → Bool) < 2 ^ (Fintype.card ι + 1) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    exact Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)
  obtain ⟨p, hp⟩ := exists_low_cost_list cost
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity) hmean hm
  refine ⟨fun i => (p i).1, fun i => (p i).2, fun b => ?_⟩
  obtain ⟨i, hi⟩ := hp b
  refine ⟨i, fun f h => ?_⟩
  by_contra! hge
  apply hi.not_ge
  refine (pow_le_pow_left₀ hu.le hge 2).trans ?_
  unfold cost
  exact single_le_sum (f := fun g => (𝔼 z,
    g ((selected (p i).1).piecewise (fun j => (p i).2 j ^^ b j.1) z)) ^ 2)
    (fun _ _ => sq_nonneg _) h

end Lifting

end Cslib.Communication
