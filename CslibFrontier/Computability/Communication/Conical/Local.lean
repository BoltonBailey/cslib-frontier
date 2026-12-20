/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.Basic
public import CslibFrontier.Computability.Communication.Conical.Tensor
import CslibFrontier.Computability.Communication.Conical.Budget
import CslibFrontier.Computability.Communication.Conical.Density
import CslibFrontier.Computability.Communication.Conical.Free
import CslibFrontier.Computability.Communication.Conical.Row
import CslibFrontier.Computability.Communication.Conical.SideSigns
import CslibFrontier.Computability.Communication.Conical.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conical lifting from balance and a spectral bound

The free vector and the three groups charged to each bit value form a single
nonnegative factorization. Both fixed signs are included in each player's cost.
The split can therefore be iterated without a loss depending on the input length.
-/

public section

namespace Cslib.Communication.Conical

open Finset
open scoped BigOperators

variable {X Y Ω : Type} [Fintype X] [Fintype Y] [Fintype Ω]
  {G : X → Y → Bool} {m P Q : ℝ} {p : X → ℝ} {q : Y → ℝ} {a : Y → ℝ} {b : X → ℝ}
  {w σ τ : Ω → ℝ}

private abbrev Fixed (X Y Ω : Type) :=
  (Fin 100 → X) ⊕ (Fin 100 → Y) ⊕ SmallIndex Ω

private abbrev Features (X Y Ω : Type) :=
  FreeIndex X Y ⊕ Bool × Fixed X Y Ω

private def tag : Features X Y Ω → Option Bool :=
  Sum.elim (fun _ => none) fun t => some t.1

private noncomputable def alice (p : X → ℝ) (a : Y → ℝ) (P m : ℝ) (w σ : Ω → ℝ) :
    Features X Y Ω → ℝ :=
  Sum.elim (freeA p a P m) fun t =>
    Sum.elim (rowA p P m) (Sum.elim (rowB a P m t.1) (smallA a P m w σ)) t.2

private noncomputable def bob (q : Y → ℝ) (b : X → ℝ) (Q m : ℝ) (w τ : Ω → ℝ) :
    Features X Y Ω → ℝ :=
  Sum.elim (freeB q b Q m) fun t =>
    Sum.elim (rowB b Q m t.1) (Sum.elim (rowA q Q m) (smallB b Q m w τ t.1)) t.2

omit [Fintype Ω] in
private theorem alice_nonneg (hp : Side p a P m)
    (hs : ∀ o, σ o = 1 ∨ σ o = -1) (k : Features X Y Ω) :
    0 ≤ alice p a P m w σ k := by
  rcases k with i | ⟨e, i | i | i⟩
  · exact freeA_nonneg hp i
  · exact rowA_nonneg hp i
  · exact rowB_nonneg hp e i
  · exact smallA_nonneg (w := w) hp hs i

omit [Fintype Ω] in
private theorem bob_nonneg (hq : Side q b Q m)
    (ht : ∀ o, τ o = 1 ∨ τ o = -1) (k : Features X Y Ω) :
    0 ≤ bob q b Q m w τ k := by
  rcases k with i | ⟨e, i | i | i⟩
  · exact freeB_nonneg hq i
  · exact rowB_nonneg hq e i
  · exact rowA_nonneg hq i
  · exact smallB_nonneg (w := w) hq ht e i

variable [Nonempty X] [Nonempty Y]

private theorem interaction (hp : Side p (bias G p) P m)
    (hq : Side q (bias (flip G) q) Q m) (hw : ∀ o, 0 ≤ w o) (hw1 : (∑ o, w o) = 1)
    (hc : 2 * P * Q / m ^ 2 * (∑ o, w o * (σ o * τ o)) =
      𝔼 x, p x * bias (flip G) q x) (e : Bool) :
    (∑ o, (if tag o = none ∨ tag o = some e then (1 : ℝ) else 0) *
      alice p (bias G p) P m w σ o * bob q (bias (flip G) q) Q m w τ o) =
      1 + sign e * (𝔼 x, p x * bias (flip G) q x) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [tag, alice, bob, Sum.elim_inl, Sum.elim_inr, Option.some.injEq, reduceCtorEq,
    false_or, true_or, ↓reduceIte, one_mul, ite_mul, zero_mul, free_mul hp hq]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, row_mul hp hq,
    mul_comm (rowB (bias G p) P m e _) (rowA q Q m _), row_mul hq hp,
    small_mul (bias G p) (bias (flip G) q) P Q m σ τ hw hw1 e, hc, bias_swap G p q]
  by_cases hP : P ≤ m / 2 <;> by_cases hQ : Q ≤ m / 2 <;>
    simp only [← not_le, hP, hQ, not_true_eq_false, not_false_eq_true, and_false, and_true,
      ↓reduceIte] <;> ring

private theorem charge {u r s t : ℝ} (hm : 10 ≤ m)
    (hu : P ≤ m / 2 → u ≤ 1 + (50 / m ^ 4 + 2 / m ^ 2) * P ^ 2)
    (hv : m / 2 < P → u ≤ 4 * (1 + P ^ 2 / 100))
    (hr : r = if m / 2 < P then (1 + P ^ 2) / m else 0)
    (hs : s ≤ if P ≤ m / 2 then 2 * m * 101 * (P ^ 2 / m ^ 4) else m / 2 * (1 + P ^ 2 / m ^ 4))
    (ht : t ≤ 2 * (if P ≤ m / 2 then 50 * P ^ 2 / m ^ 4 + 4 * P ^ 2 / m ^ 2 else 0)) :
    u + m / 5 * (2 * r + s + t) ≤ 1 + P ^ 2 := by
  have hn : 0 ≤ m / 5 := by linarith
  rw [hr]
  by_cases h : P ≤ m / 2
  · simp only [ite_eq_left h, ite_eq_right (not_lt.mpr h), mul_zero, zero_add] at hs ht ⊢
    exact (add_le_add (hu h) (mul_le_mul_of_nonneg_left (add_le_add hs ht) hn)).trans
      (small_budget hm)
  · have hl := lt_of_not_ge h
    simp only [ite_eq_left hl, ite_eq_right h, mul_zero] at hs ht ⊢
    refine le_trans ?_ (large_budget hm hl)
    exact add_le_add (hv hl) (mul_le_mul_of_nonneg_left
      ((add_le_of_nonpos_right ht).trans (add_le_add le_rfl hs)) hn)

omit [Nonempty X] [Nonempty Y] in
private theorem sum_features_sq (f : FreeIndex X Y → ℝ)
    (g : Bool → (Fin 100 → X) → ℝ) (h : Bool → (Fin 100 → Y) → ℝ)
    (k : Bool → SmallIndex Ω → ℝ) :
    (∑ o : Features X Y Ω, (if tag o = none then (1 : ℝ) else m / 5) *
        (Sum.elim f (fun t => Sum.elim (g t.1) (Sum.elim (h t.1) (k t.1)) t.2) o) ^ 2) =
      (∑ i, f i ^ 2) + m / 5 *
        ((∑ e : Bool, ∑ i, g e i ^ 2) + (∑ e : Bool, ∑ i, h e i ^ 2) +
          ∑ e : Bool, ∑ i, k e i ^ 2) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [tag, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte, one_mul, ← mul_sum]
  congr 2
  calc
    (∑ e : Bool, ∑ x : Fixed X Y Ω,
        (Sum.elim (g e) (Sum.elim (h e) (k e)) x) ^ 2) =
      ∑ e : Bool, ((∑ i, g e i ^ 2) + ((∑ i, h e i ^ 2) + ∑ i, k e i ^ 2)) :=
      sum_congr rfl fun e _ => by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        rfl
    _ = _ := by
      simp only [sum_add_distrib, add_assoc]

private theorem alice_sq (hp : Side p a P m) (hw : ∀ o, 0 ≤ w o) (hw1 : (∑ o, w o) = 1)
    (hs : ∀ o, σ o = 1 ∨ σ o = -1) :
    (∑ o, (if tag o = none then (1 : ℝ) else m / 5) * alice p a P m w σ o ^ 2) ≤
      𝔼 x, p x ^ 2 := by
  rw [hp.second, alice, sum_features_sq (g := fun _ => rowA p P m) (k := fun _ => smallA a P m w σ)]
  simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
  exact charge hp.size (freeA_sq_small hp) (freeA_sq_large hp) (rowA_sq hp) (rowB_sq hp)
    (mul_le_mul_of_nonneg_left (smallA_sq hp hw hw1 hs) (by norm_num))

private theorem bob_sq (hq : Side q b Q m) (hw : ∀ o, 0 ≤ w o) (hw1 : (∑ o, w o) = 1)
    (ht : ∀ o, τ o = 1 ∨ τ o = -1) :
    (∑ o, (if tag o = none then (1 : ℝ) else m / 5) * bob q b Q m w τ o ^ 2) ≤
      𝔼 y, q y ^ 2 := by
  rw [hq.second, bob, sum_features_sq (h := fun _ => rowA q Q m)]
  simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
  rw [add_comm (∑ _ : Bool, ∑ _, rowB b Q m _ _ ^ 2)]
  refine charge hq.size (freeB_sq_small hq) (freeB_sq_large hq) (rowA_sq hq) (rowB_sq hq) ?_
  rw [Fintype.sum_bool, two_mul]
  exact add_le_add (smallB_sq hq hw hw1 ht true) (smallB_sq hq hw hw1 ht false)

omit [Nonempty X] in
private theorem rescale {D : Type} [Fintype D] (t : D → Option Bool)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (v : D → ℝ)
    (hv : (∑ o, (if t o = none then (1 : ℝ) else m / 5) * v o ^ 2) ≤
      𝔼 x, density f x ^ 2) :
    (∑ o, (if t o = none then (1 : ℝ) else m / 5) * ((𝔼 x, f x) * v o) ^ 2) ≤
      𝔼 x, f x ^ 2 := by
  refine le_trans (le_of_eq ?_)
    ((mul_le_mul_of_nonneg_left hv (sq_nonneg (𝔼 x, f x))).trans_eq (mean_sq_density hf))
  rw [mul_sum]
  exact sum_congr rfl fun o _ => by ring

/-- The local nonnegative factorization, simultaneously for both output values and any
two finite families of nonnegative functions. No nonzero-mean hypothesis is needed. -/
theorem Mixing.hasSplit (h : Mixing G m) (hm : 10 ≤ m) : HasSplit G (m / 5) := by
  intro I J _ _ f g hf hg
  let P (i : I) := dev (density (f i))
  let Q (j : J) := dev (density (g j))
  let a (i : I) := bias G (density (f i))
  let b (j : J) := bias (flip G) (density (g j))
  have hp := fun i => h.side hm (hf i)
  have hq := fun j => h.transpose.side hm (hg j)
  obtain ⟨Ω, inst, w, s, t, hw, hw1, hs, ht, hc⟩ := side_sign h hp hq
  let A (i : I) := alice (density (f i)) (a i) (P i) m w (fun o => s o i)
  let B (j : J) := bob (density (g j)) (b j) (Q j) m w (fun o => t o j)
  refine ⟨Features X Y Ω, inferInstance, tag,
    fun o i => (𝔼 x, f i x) * A i o, fun o j => (𝔼 y, g j y) * B j o, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun o i => mul_nonneg (expect_nonneg fun x _ => hf i x)
      (alice_nonneg (hp i) (fun k => hs k i) o)
  · exact fun o j => mul_nonneg (expect_nonneg fun y _ => hg j y)
      (bob_nonneg (hq j) (fun k => ht k j) o)
  · intro i j e
    have hi := interaction (σ := fun k => s k i) (τ := fun k => t k j)
      (hp i) (hq j) hw hw1 (hc i j) e
    rw [weighted_interaction G (hf i) (hg j), ← hi, mul_sum]
    refine sum_congr rfl fun o _ => ?_
    change _ * (_ * A i o * B j o) = _
    ring
  · exact fun i => rescale tag _ (hf i) (A i)
      (alice_sq (hp i) hw hw1 (fun o => hs o i))
  · exact fun j => rescale tag _ (hg j) (B j)
      (bob_sq (hq j) hw hw1 (fun o => ht o j))

/-- Exact weighted conical lifting. Each coordinate fixed by a partial assignment is
charged a factor of m/5, with no dependence on the number of coordinates. -/
theorem Mixing.expansion (h : Mixing G m) (hm : 10 ≤ m) {n : ℕ}
    {u : (Fin n → X) → ℝ} {v : (Fin n → Y) → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    ∃ c : (Fin n → Option Bool) → ℝ, (∀ τ, 0 ≤ c τ) ∧
      (∀ z, profile G u v z = ∑ τ, c τ * subcube τ z) ∧
      (∑ τ, (m / 5) ^ width τ * c τ) ≤
        Real.sqrt (𝔼 x, u x ^ 2) * Real.sqrt (𝔼 y, v y ^ 2) :=
  (h.hasSplit hm).tensor (by linarith) hu hv

end Cslib.Communication.Conical
