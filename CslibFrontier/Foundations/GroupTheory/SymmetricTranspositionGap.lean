/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RepresentationTheory.GroupL2Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Tactic.SumRing

/-!
# Elementary Random-Transposition Spectral Gap on `S_n` (`n ≥ 3`)

This module proves the Diaconis–Shahshahani (1981) uniform random-transposition spectral gap on the
symmetric group `Equiv.Perm (Fin n)` for every `n ≥ 3` by an elementary, representation-theory-free
coset-projection induction `S_3 → S_4 → ⋯ → S_n`:

1. **Base case `S_3` (`n = 3`):** On `S_3`, every transposition flips permutation parity, so summing
   over the `3` transpositions pairs even and odd permutations; for `∑ x, h x = 0`, the sum of
   inner products equals `-2 (∑_{even} h)² ≤ 0`.
2. **Coset-projection energy cap (`n ≥ 2`):** Letting `P_k h (x)` be the average of `h` over the
   point-stabilizer coset `{y : y (x⁻¹ k) = k}`, an exact Gram-matrix cancellation over pairs
   `(k, l)` yields `∑_k ‖P_k h‖₂² ≤ (n / (n - 1)) ‖h‖₂²` on `1⊥`.
3. **Inductive step (`S_{n-1} → S_n`):** Restricting to the `n` point-stabilizer cosets fixing
   each `k : Fin n`, applying the induction hypothesis to centered fiber restrictions, and
   double-counting each transposition `(u v)` across the `n - 2` omitted indices `k ∉ {u, v}` proves
   `∑_{i < j} ∑_x h((i j) * x) * h x ≤ (n (n - 3) / 2) ∑_x h(x)²` and hence the exact spectral
   gap `(2 / (n - 1)) * ‖h‖₂²` for the uniform random-transposition Dirichlet form.

## Main definitions

* `Cslib.SymmetricTranspositionGap.swapDirichlet`: normalized Dirichlet form
  `(1 / (2 * n!)) ∑_x (h (τ * x) - h x)²` for `τ : Equiv.Perm (Fin n)`.

## Main results

* `Cslib.SymmetricTranspositionGap.swapDirichlet_nonneg`: nonnegativity of `swapDirichlet`.
* `Cslib.SymmetricTranspositionGap.swapDirichlet_eq_l2Inner_sub`: identity
  `swapDirichlet τ h = l2Inner h h - (∑ x, h (τ * x) * h x) / n!`.
* `Cslib.SymmetricTranspositionGap.sum_swap_inner_le`: sharp transposition quadratic-form bound
  `∑_{i < j} ∑_x h ((i j) * x) * h x ≤ (n (n - 3) / 2) ∑_x h(x)²` for `n ≥ 3` and `∑ x, h x = 0`.
* `Cslib.SymmetricTranspositionGap.sum_swapDirichlet_ge`: summed Dirichlet gap
  `n * l2Inner h h ≤ ∑_{i < j} swapDirichlet (swap i j) h` for `n ≥ 3` and `∑ x, h x = 0`.
* `Cslib.SymmetricTranspositionGap.avg_swapDirichlet_ge`: uniform random-transposition spectral gap
  `(2 / (n - 1)) * l2Inner h h ≤ avg_{i < j} swapDirichlet (swap i j) h` for `n ≥ 3` on `1⊥`.
-/

public section

namespace Cslib.SymmetricTranspositionGap

open Equiv Finset Cslib

/-! ### Section 1: Fiber bijections and coset-projection energy cap -/

/-- Normalized transposition Dirichlet form `(1 / (2 * n!)) ∑_x (h (τ * x) - h x)²`. -/
@[expose] noncomputable def swapDirichlet {n : ℕ} (τ : Perm (Fin n)) (h : Perm (Fin n) → ℝ) : ℝ :=
  (∑ x : Perm (Fin n), (h (τ * x) - h x) ^ 2) / (2 * (Fintype.card (Perm (Fin n)) : ℝ))

private def fiberEquiv {n : ℕ} (k : Fin (n + 1)) :
    Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) where
  toFun ap := ((finSuccEquiv' ap.1).trans ap.2.optionCongr).trans (finSuccEquiv' k).symm
  invFun x :=
    (x⁻¹ k, Equiv.removeNone (((finSuccEquiv' (x⁻¹ k)).symm.trans x).trans (finSuccEquiv' k)))
  left_inv := fun ⟨a, p⟩ => by
    have ha : (((finSuccEquiv' a).trans p.optionCongr).trans (finSuccEquiv' k).symm)⁻¹ k = a := by
      simp [← Equiv.optionCongr_symm]
    refine Prod.ext ha ?_
    dsimp only
    rw [ha]
    have hq : ((finSuccEquiv' a).symm.trans
        (((finSuccEquiv' a).trans p.optionCongr).trans (finSuccEquiv' k).symm)).trans
        (finSuccEquiv' k) = p.optionCongr := by
      ext o
      simp
    rw [hq, Equiv.removeNone_optionCongr]
  right_inv x := by
    refine Equiv.ext fun r => Fin.succAboveCases (x⁻¹ k) (by simp) (fun i => ?_) r
    have hne : x ((x.symm k).succAbove i) ≠ k := fun h =>
      Fin.succAbove_ne (x.symm k) i (x.injective (h.trans (x.apply_symm_apply k).symm))
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
    have hrem : some (Equiv.removeNone
        (((finSuccEquiv' (x.symm k)).symm.trans x).trans (finSuccEquiv' k)) i) = some j := by
      rw [Equiv.removeNone_some _ ⟨j, by simp [← hj]⟩]
      simp [← hj]
    simp only [Equiv.trans_apply, finSuccEquiv'_succAbove, Equiv.optionCongr_apply,
      Option.map_some, finSuccEquiv'_symm_some, Perm.inv_def]
    rw [Option.some_injective _ hrem, hj]

private theorem sum_fiberEquiv {n : ℕ} (k : Fin (n + 1)) (F : Perm (Fin (n + 1)) → ℝ) :
    ∑ x : Perm (Fin (n + 1)), F x =
      ∑ a : Fin (n + 1), ∑ p : Perm (Fin n), F (fiberEquiv k (a, p)) := by
  rw [← (fiberEquiv k).sum_comp, Fintype.sum_prod_type]

private theorem sum_lt_const (r : ℕ) (c : ℝ) :
    (∑ i : Fin (r + 1), ∑ _j ∈ univ.filter (fun j : Fin (r + 1) => i < j), c) =
      ((r + 1 : ℝ) * (r : ℝ) / 2) * c := by
  have h1 : (∑ i : Fin (r + 1), ∑ j : Fin (r + 1), if i < j then (1 : ℝ) else 0) =
      ∑ i : Fin (r + 1), ∑ j : Fin (r + 1), if j < i then (1 : ℝ) else 0 := Finset.sum_comm
  have hpair (i j : Fin (r + 1)) :
      (if i < j then (1 : ℝ) else 0) + (if j < i then (1 : ℝ) else 0) =
        1 - if i = j then 1 else 0 := by
    simp only [Fin.lt_def, Fin.ext_iff]
    split_ifs <;> first | omega | norm_num
  have h2 : (∑ i : Fin (r + 1), ∑ j : Fin (r + 1), if i < j then (1 : ℝ) else 0) +
      (∑ i : Fin (r + 1), ∑ j : Fin (r + 1), if j < i then (1 : ℝ) else 0) =
      (r + 1 : ℝ) * (r : ℝ) := by
    simp only [← Finset.sum_add_distrib, hpair, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sum_ite_eq, mem_univ, ↓reduceIte,
      Nat.cast_add, Nat.cast_one]
    ring
  simp only [sum_const, nsmul_eq_mul, ← sum_mul]
  have hcard : (∑ i : Fin (r + 1), ((univ.filter fun j : Fin (r + 1) => i < j).card : ℝ)) =
      ∑ i : Fin (r + 1), ∑ j : Fin (r + 1), if i < j then (1 : ℝ) else 0 := by
    simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hcard, show (∑ i : Fin (r + 1), ∑ j : Fin (r + 1), if i < j then (1 : ℝ) else 0) =
      (r + 1 : ℝ) * (r : ℝ) / 2 by linarith]

private noncomputable def fiberAvg {n : ℕ} (h : Perm (Fin (n + 2)) → ℝ) (k a : Fin (n + 2)) : ℝ :=
  (∑ p : Perm (Fin (n + 1)), h (fiberEquiv k (a, p))) / (Nat.factorial (n + 1) : ℝ)

private noncomputable def fiberProj {n : ℕ} (h : Perm (Fin (n + 2)) → ℝ)
    (k : Fin (n + 2)) (x : Perm (Fin (n + 2))) : ℝ :=
  fiberAvg h k (x⁻¹ k)

private theorem fiberProj_fiberEquiv {n : ℕ} (h : Perm (Fin (n + 2)) → ℝ)
    (k a : Fin (n + 2)) (p : Perm (Fin (n + 1))) :
    fiberProj h k (fiberEquiv k (a, p)) = fiberAvg h k a := by
  simp [fiberProj, fiberEquiv, ← Equiv.optionCongr_symm]

private theorem fiberAvg_row_sum {n : ℕ} {h : Perm (Fin (n + 2)) → ℝ}
    (hh : ∑ x : Perm (Fin (n + 2)), h x = 0) (k : Fin (n + 2)) :
    ∑ a : Fin (n + 2), fiberAvg h k a = 0 := by
  simp only [fiberAvg, ← sum_div, ← sum_fiberEquiv k, hh, zero_div]

private theorem fiberAvg_col_sum {n : ℕ} {h : Perm (Fin (n + 2)) → ℝ}
    (hh : ∑ x : Perm (Fin (n + 2)), h x = 0) (a : Fin (n + 2)) :
    ∑ k : Fin (n + 2), fiberAvg h k a = 0 := by
  have hinv : ∑ k : Fin (n + 2), ∑ p : Perm (Fin (n + 1)), h (fiberEquiv k (a, p)) =
      ∑ x : Perm (Fin (n + 2)), h x := by
    calc ∑ k : Fin (n + 2), ∑ p : Perm (Fin (n + 1)), h (fiberEquiv k (a, p))
        = ∑ k : Fin (n + 2), ∑ p : Perm (Fin (n + 1)), h (fiberEquiv a (k, p))⁻¹ :=
            Finset.sum_congr rfl fun k _ =>
              Fintype.sum_equiv (Equiv.inv _) _ _ fun p => congrArg h (by
                ext r
                simp [fiberEquiv, Perm.inv_def])
      _ = ∑ x : Perm (Fin (n + 2)), h x⁻¹ := (sum_fiberEquiv a (fun x => h x⁻¹)).symm
      _ = ∑ x : Perm (Fin (n + 2)), h x := Fintype.sum_equiv (Equiv.inv _) _ _ fun _ => rfl
  simp only [fiberAvg, ← sum_div, hinv, hh, zero_div]

private theorem sum_fiberProj_sq {n : ℕ} (h : Perm (Fin (n + 2)) → ℝ) (k : Fin (n + 2)) :
    ∑ x : Perm (Fin (n + 2)), (fiberProj h k x) ^ 2 =
      (Nat.factorial (n + 1) : ℝ) * ∑ a : Fin (n + 2), (fiberAvg h k a) ^ 2 := by
  simp only [sum_fiberEquiv k, fiberProj_fiberEquiv, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]

private theorem sum_fiberProj_mul_ne {n : ℕ} {h : Perm (Fin (n + 2)) → ℝ}
    (hh : ∑ x : Perm (Fin (n + 2)), h x = 0) {k l : Fin (n + 2)} (hkl : k ≠ l) :
    ∑ x : Perm (Fin (n + 2)), fiberProj h k x * fiberProj h l x =
      -(Nat.factorial n : ℝ) * ∑ a : Fin (n + 2), fiberAvg h k a * fiberAvg h l a := by
  obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hkl.symm
  rw [sum_fiberEquiv k]
  have hinner (a : Fin (n + 2)) :
      ∑ p : Perm (Fin (n + 1)),
          fiberProj h k (fiberEquiv k (a, p)) *
            fiberProj h (k.succAbove l') (fiberEquiv k (a, p)) =
        -(Nat.factorial n : ℝ) * (fiberAvg h k a * fiberAvg h (k.succAbove l') a) := by
    rw [sum_fiberEquiv l']
    have heval (b' : Fin (n + 1)) (q : Perm (Fin n)) :
        fiberProj h (k.succAbove l') (fiberEquiv k (a, fiberEquiv l' (b', q))) =
          fiberAvg h (k.succAbove l') (a.succAbove b') := by
      simp [fiberProj, fiberEquiv, ← Equiv.optionCongr_symm]
    simp only [fiberProj_fiberEquiv, heval, sum_const, card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hrow := (Fin.sum_univ_succAbove (fiberAvg h (k.succAbove l')) a).symm.trans
      (fiberAvg_row_sum hh _)
    rw [eq_neg_of_add_eq_zero_right hrow]
    ring
  simp only [hinner, ← Finset.mul_sum]

private theorem sum_fiberProj_sq_le {n : ℕ} (h : Perm (Fin (n + 2)) → ℝ)
    (hh : ∑ x : Perm (Fin (n + 2)), h x = 0) :
    (n + 1 : ℝ) * ∑ k : Fin (n + 2), ∑ x : Perm (Fin (n + 2)), (fiberProj h k x) ^ 2 ≤
      (n + 2 : ℝ) * ∑ x : Perm (Fin (n + 2)), (h x) ^ 2 := by
  have hmul (k : Fin (n + 2)) : ∑ x, h x * fiberProj h k x = ∑ x, (fiberProj h k x) ^ 2 := by
    rw [sum_fiberEquiv k, sum_fiberProj_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [fiberProj_fiberEquiv, ← Finset.sum_mul, fiberAvg]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))]
  have hsum_sq :
      (n + 1 : ℝ) * ∑ x, (∑ k, fiberProj h k x) ^ 2 =
        (n + 2 : ℝ) * ∑ k, ∑ x, (fiberProj h k x) ^ 2 := by
    rw [show ∑ x, (∑ k, fiberProj h k x) ^ 2 =
        ∑ k, ∑ l, ∑ x, fiberProj h k x * fiberProj h l x by sum_ring]
    have hstep (k : Fin (n + 2)) :
        ∑ l, ∑ x, fiberProj h k x * fiberProj h l x =
          (∑ x, (fiberProj h k x) ^ 2) + (Nat.factorial n : ℝ) * ∑ a, (fiberAvg h k a) ^ 2 := by
      rw [Fin.sum_univ_succAbove _ k]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => (sq _).symm
      · simp_rw [sum_fiberProj_mul_ne hh (Fin.succAbove_ne k _).symm, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hcol (a : Fin (n + 2)) :
            ∑ l', fiberAvg h k a * fiberAvg h (k.succAbove l') a = -(fiberAvg h k a) ^ 2 := by
          have h0 := (Fin.sum_univ_succAbove (fiberAvg h · a) k).symm.trans (fiberAvg_col_sum hh a)
          rw [← Finset.mul_sum, eq_neg_of_add_eq_zero_right h0, mul_neg, sq]
        simp only [hcol, Finset.sum_neg_distrib, neg_mul_neg]
    simp only [hstep, sum_add_distrib, sum_fiberProj_sq, ← Finset.mul_sum, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hnonneg : 0 ≤ ∑ x : Perm (Fin (n + 2)),
      ((n + 2 : ℝ) * h x - (n + 1 : ℝ) * ∑ k : Fin (n + 2), fiberProj h k x) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [show ∑ x : Perm (Fin (n + 2)),
        ((n + 2 : ℝ) * h x - (n + 1 : ℝ) * ∑ k : Fin (n + 2), fiberProj h k x) ^ 2 =
      (n + 2 : ℝ) ^ 2 * (∑ x, (h x) ^ 2) -
        2 * (n + 2 : ℝ) * (n + 1 : ℝ) * (∑ k, ∑ x, h x * fiberProj h k x) +
        (n + 1 : ℝ) ^ 2 * ∑ x, (∑ k, fiberProj h k x) ^ 2 by sum_ring] at hnonneg
  simp_rw [hmul] at hnonneg
  rw [sq (n + 1 : ℝ), mul_assoc (n + 1 : ℝ), hsum_sq] at hnonneg
  have hpos : (0 : ℝ) < n + 2 := by positivity
  nlinarith

/-! ### Section 2: Base case `S_3` and inductive transposition quadratic-form bound -/

private theorem sum_swap_inner_fin3 (h : Perm (Fin 3) → ℝ)
    (hh : ∑ x : Perm (Fin 3), h x = 0) :
    (∑ i : Fin 3, ∑ j ∈ univ.filter (fun j : Fin 3 => i < j),
      ∑ x : Perm (Fin 3), h (swap i j * x) * h x) ≤ 0 := by
  let S : Finset (Perm (Fin 3)) := {swap 0 1, swap 0 2, swap 1 2}
  have hS : ∀ f : Perm (Fin 3) → ℝ,
      (∑ i : Fin 3, ∑ j ∈ univ.filter (fun j : Fin 3 => i < j), f (swap i j)) = ∑ τ ∈ S, f τ := by
    intro f
    rw [Fin.sum_univ_three]
    have h0 : (univ.filter fun j : Fin 3 => (0 : Fin 3) < j) = {1, 2} := by decide
    have h1 : (univ.filter fun j : Fin 3 => (1 : Fin 3) < j) = {2} := by decide
    have h2 : (univ.filter fun j : Fin 3 => (2 : Fin 3) < j) = ∅ := by decide
    rw [h0, h1, h2, sum_insert (by decide), sum_singleton, sum_singleton, sum_empty, add_zero]
    rw [sum_insert (by decide : swap (0 : Fin 3) 1 ∉ ({swap 0 2, swap 1 2} : Finset _)),
      sum_insert (by decide : swap (0 : Fin 3) 2 ∉ ({swap 1 2} : Finset _)), sum_singleton,
      add_assoc]
  have himg : ∀ x : Perm (Fin 3), S.image (· * x) =
      if Perm.sign x = 1 then univ.filter (fun y => Perm.sign y ≠ 1)
      else univ.filter (fun y => Perm.sign y = 1) := by decide
  rw [hS (fun τ => ∑ x : Perm (Fin 3), h (τ * x) * h x), Finset.sum_comm]
  set Se : ℝ := ∑ x ∈ univ.filter (fun x : Perm (Fin 3) => Perm.sign x = 1), h x
  set So : ℝ := ∑ x ∈ univ.filter (fun x : Perm (Fin 3) => Perm.sign x ≠ 1), h x
  have hSeSo : Se + So = 0 := (Finset.sum_filter_add_sum_filter_not _ _ _).trans hh
  have hinner (x : Perm (Fin 3)) :
      ∑ τ ∈ S, h (τ * x) * h x = (if Perm.sign x = 1 then So else Se) * h x := by
    rw [← Finset.sum_mul, ← Finset.sum_image (fun _ _ _ _ he => mul_right_cancel he), himg x]
    split_ifs <;> rfl
  simp only [hinner, ite_mul, Finset.sum_ite, ← Finset.mul_sum]
  change So * Se + Se * So ≤ 0
  rw [eq_neg_of_add_eq_zero_right hSeSo]
  nlinarith [sq_nonneg Se]

private theorem sum_swap_inner_avoid_k {r : ℕ}
    (ih : ∀ g : Perm (Fin (r + 1)) → ℝ, (∑ p : Perm (Fin (r + 1)), g p = 0) →
      (∑ i : Fin (r + 1), ∑ j ∈ univ.filter (fun j : Fin (r + 1) => i < j),
        ∑ p : Perm (Fin (r + 1)), g (swap i j * p) * g p) ≤
      (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 3) / 2) * ∑ p : Perm (Fin (r + 1)), (g p) ^ 2)
    (h : Perm (Fin (r + 2)) → ℝ) (k : Fin (r + 2)) :
    (∑ i : Fin (r + 1), ∑ j ∈ univ.filter (fun j : Fin (r + 1) => i < j),
      ∑ x : Perm (Fin (r + 2)), h (swap (k.succAbove i) (k.succAbove j) * x) * h x) ≤
    (((r + 1 : ℝ) * ((r + 1 : ℝ) - 3) / 2) * ∑ x, (h x) ^ 2) +
      (r + 1 : ℝ) * ∑ x, (fiberProj h k x) ^ 2 := by
  simp_rw [sum_fiberEquiv k (fun x => h (swap (k.succAbove _) (k.succAbove _) * x) * h x)]
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm,
    sum_fiberEquiv k (fun x => (h x) ^ 2), sum_fiberProj_sq, ← mul_assoc, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hswap (p : Perm (Fin (r + 1))) (i j : Fin (r + 1)) :
      swap (k.succAbove i) (k.succAbove j) * fiberEquiv k (a, p) =
        fiberEquiv k (a, swap i j * p) := by
    refine Equiv.ext fun m => Fin.succAboveCases a ?_ (fun t => ?_) m
    · simp only [fiberEquiv, Equiv.coe_fn_mk, Perm.mul_apply, Equiv.trans_apply, finSuccEquiv'_at,
        Equiv.optionCongr_apply, Option.map_none, finSuccEquiv'_symm_none,
        swap_apply_of_ne_of_ne (Fin.succAbove_ne k i).symm (Fin.succAbove_ne k j).symm]
    · simp only [fiberEquiv, Equiv.coe_fn_mk, Perm.mul_apply, Equiv.trans_apply,
        finSuccEquiv'_succAbove, Equiv.optionCongr_apply, Option.map_some, finSuccEquiv'_symm_some,
        swap_apply_def, Fin.succAbove_right_injective.eq_iff]
      split_ifs <;> rfl
  let g : Perm (Fin (r + 1)) → ℝ := fun p => h (fiberEquiv k (a, p)) - fiberAvg h k a
  have hsum_h : ∑ p, h (fiberEquiv k (a, p)) = (Nat.factorial (r + 1) : ℝ) * fiberAvg h k a := by
    rw [fiberAvg, mul_div_cancel₀ _ (by positivity)]
  have hih := ih g (by
    simp only [g, sum_sub_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, hsum_h, sub_self])
  have hg_sq : ∑ p, (g p) ^ 2 =
      (∑ p, (h (fiberEquiv k (a, p))) ^ 2) -
        (Nat.factorial (r + 1) : ℝ) * (fiberAvg h k a) ^ 2 := by
    sum_ring [g, sub_sq, ← sum_mul, ← mul_sum, hsum_h, card_univ, Fintype.card_perm,
      Fintype.card_fin]
  have hpair (i j : Fin (r + 1)) :
      ∑ p, h (swap (k.succAbove i) (k.succAbove j) * fiberEquiv k (a, p)) *
          h (fiberEquiv k (a, p)) =
        (∑ p, g (swap i j * p) * g p) + (Nat.factorial (r + 1) : ℝ) * (fiberAvg h k a) ^ 2 := by
    simp_rw [hswap]
    have hsum_h' : ∑ p, h (fiberEquiv k (a, swap i j * p)) =
        (Nat.factorial (r + 1) : ℝ) * fiberAvg h k a :=
      (Fintype.sum_equiv (Equiv.mulLeft (swap i j)) _ _ fun _ => rfl).trans hsum_h
    sum_ring [g, sub_mul, mul_sub, ← mul_sum, ← sum_mul, hsum_h, hsum_h', card_univ,
      Fintype.card_perm, Fintype.card_fin]
  simp_rw [hpair, Finset.sum_add_distrib, sum_lt_const]
  rw [hg_sq] at hih
  push_cast at hih
  nlinarith

private theorem sum_avoid_k_double_count {r : ℕ} (F : Fin (r + 2) → Fin (r + 2) → ℝ) :
    (∑ k : Fin (r + 2), ∑ i : Fin (r + 1),
      ∑ j ∈ univ.filter (fun j : Fin (r + 1) => i < j), F (k.succAbove i) (k.succAbove j)) =
    (r : ℝ) * ∑ u : Fin (r + 2), ∑ v ∈ univ.filter (fun v : Fin (r + 2) => u < v), F u v := by
  have hinner (k : Fin (r + 2)) :
      (∑ i : Fin (r + 1), ∑ j ∈ univ.filter (fun j : Fin (r + 1) => i < j),
        F (k.succAbove i) (k.succAbove j)) =
      ∑ u : Fin (r + 2), ∑ v ∈ univ.filter (fun v : Fin (r + 2) => u < v),
        if k ≠ u ∧ k ≠ v then F u v else 0 := by
    symm
    simp only [Finset.sum_filter]
    rw [Fin.sum_univ_succAbove _ k]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, ite_self, sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succAbove _ k]
    simp only [(Fin.succAbove_ne k _).symm, not_false_eq_true, not_true_eq_false,
      and_false, ↓reduceIte, ite_self, zero_add, true_and, Fin.succAbove_lt_succAbove_iff]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  have huv : u ≠ v := (mem_filter.mp hv).2.ne
  have hcnt : (univ.filter fun k : Fin (r + 2) => k ≠ u ∧ k ≠ v).card = r := by
    have hsub : univ.filter (fun k : Fin (r + 2) => k ≠ u ∧ k ≠ v) =
        (univ.erase u).erase v := by
      ext k
      simp [and_comm]
    rw [hsub, card_erase_of_mem (mem_erase.mpr ⟨huv.symm, mem_univ v⟩),
      card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
    omega
  rw [← Finset.sum_filter, Finset.sum_const, hcnt, nsmul_eq_mul]

/-- Elementary `S_n` random-transposition quadratic-form bound for every `n ≥ 3`:
`∑_{i < j} ∑_x h((i j) * x) * h x ≤ (n (n - 3) / 2) ∑_x h(x)²` whenever `∑ x, h x = 0`. -/
theorem sum_swap_inner_le : ∀ (n : ℕ), 3 ≤ n →
    ∀ (h : Perm (Fin n) → ℝ), (∑ x : Perm (Fin n), h x = 0) →
      (∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
        ∑ x : Perm (Fin n), h (swap i j * x) * h x) ≤
      ((n : ℝ) * ((n : ℝ) - 3) / 2) * ∑ x : Perm (Fin n), (h x) ^ 2 := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm3 : m = 2
    · subst hm3
      intro h hh
      have h0 := sum_swap_inner_fin3 h hh
      have hrhs : (((2 + 1 : ℕ) : ℝ) * (((2 + 1 : ℕ) : ℝ) - 3) / 2) *
          ∑ x : Perm (Fin 3), (h x) ^ 2 = 0 := by
        push_cast
        ring
      linarith
    · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      intro h hh
      have htot := Finset.sum_le_sum fun k (_ : k ∈ univ) =>
        sum_swap_inner_avoid_k (ih (by omega)) h k
      rw [sum_avoid_k_double_count
        (fun u v : Fin (r + 2) => ∑ x : Perm (Fin (r + 2)), h (swap u v * x) * h x),
        sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at htot
      have hproj := sum_fiberProj_sq_le h hh
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
      push_cast at htot ⊢
      have halg : (r + 2 : ℝ) * (((r + 1 : ℝ) * ((r + 1 : ℝ) - 3) / 2) * ∑ x, (h x) ^ 2) +
          (r + 2 : ℝ) * ∑ x, (h x) ^ 2 =
          (r : ℝ) * (((r + 2 : ℝ) * ((r + 2 : ℝ) - 3) / 2) * ∑ x, (h x) ^ 2) := by
        ring
      exact le_of_mul_le_mul_left (by linarith) hr_pos

/-! ### Section 3: Dirichlet-form identities and spectral gap on `L²(S_n)` -/

/-- Nonnegativity of the transposition Dirichlet form. -/
theorem swapDirichlet_nonneg {n : ℕ} (τ : Perm (Fin n)) (h : Perm (Fin n) → ℝ) :
    0 ≤ swapDirichlet τ h :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- Dirichlet-form expansion `swapDirichlet τ h = l2Inner h h - (∑ x, h (τ * x) * h x) / n!`. -/
theorem swapDirichlet_eq_l2Inner_sub {n : ℕ} (τ : Perm (Fin n)) (h : Perm (Fin n) → ℝ) :
    swapDirichlet τ h =
      l2Inner h h - (∑ x : Perm (Fin n), h (τ * x) * h x) / (Fintype.card (Perm (Fin n)) : ℝ) := by
  have hsq : ∑ x : Perm (Fin n), (h (τ * x)) ^ 2 = ∑ x : Perm (Fin n), (h x) ^ 2 :=
    Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl
  have hexp : ∑ x : Perm (Fin n), (h (τ * x) - h x) ^ 2 =
      2 * (∑ x : Perm (Fin n), (h x) ^ 2) - 2 * ∑ x : Perm (Fin n), h (τ * x) * h x := by
    sum_ring [sub_sq, hsq]
  have hl2 : l2Inner h h =
      (∑ x : Perm (Fin n), (h x) ^ 2) / (Fintype.card (Perm (Fin n)) : ℝ) := by
    simp only [l2Inner, convInner, star_trivial, div_eq_inv_mul, sq]
  have hcard : (Fintype.card (Perm (Fin n)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [swapDirichlet, hexp, hl2]
  field_simp [hcard]

/-- Summed random-transposition Dirichlet gap on `S_n` (`n ≥ 3`):
`n * l2Inner h h ≤ ∑_{i < j} swapDirichlet (swap i j) h` for every `h ∈ 1⊥`. -/
theorem sum_swapDirichlet_ge {n : ℕ} (hn : 3 ≤ n) {h : Perm (Fin n) → ℝ}
    (hh : ∑ x : Perm (Fin n), h x = 0) :
    (n : ℝ) * l2Inner h h ≤
      ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
        swapDirichlet (swap i j) h := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  simp_rw [swapDirichlet_eq_l2Inner_sub, Finset.sum_sub_distrib, sum_lt_const, ← Finset.sum_div]
  have hl2 : l2Inner h h =
      (∑ x : Perm (Fin (r + 1)), (h x) ^ 2) / (Fintype.card (Perm (Fin (r + 1))) : ℝ) := by
    simp only [l2Inner, convInner, star_trivial, div_eq_inv_mul, sq]
  have hdiv : (∑ i : Fin (r + 1), ∑ j ∈ univ.filter (fun j : Fin (r + 1) => i < j),
        ∑ x : Perm (Fin (r + 1)), h (swap i j * x) * h x) /
          (Fintype.card (Perm (Fin (r + 1))) : ℝ) ≤
      (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 3) / 2) * l2Inner h h := by
    rw [hl2, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (sum_swap_inner_le (r + 1) hn h hh) (by positivity)
  push_cast at hdiv ⊢
  linarith

/-- Uniform random-transposition spectral gap `2 / (n - 1)` on `S_n` (`n ≥ 3`):
`(2 / (n - 1)) * l2Inner h h ≤ (1 / C(n, 2)) ∑_{i < j} swapDirichlet (swap i j) h` on `1⊥`. -/
theorem avg_swapDirichlet_ge {n : ℕ} (hn : 3 ≤ n) {h : Perm (Fin n) → ℝ}
    (hh : ∑ x : Perm (Fin n), h x = 0) :
    (2 / ((n : ℝ) - 1)) * l2Inner h h ≤
      (2 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
          swapDirichlet (swap i j) h := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left (sum_swapDirichlet_ge hn hh)
    (show (0 : ℝ) ≤ 2 / ((n : ℝ) * ((n : ℝ) - 1)) by positivity)
  have hlhs : (2 / ((n : ℝ) * ((n : ℝ) - 1))) * ((n : ℝ) * l2Inner h h) =
      (2 / ((n : ℝ) - 1)) * l2Inner h h := by
    field_simp [show (n : ℝ) ≠ 0 by linarith, hn1.ne']
  linarith

end Cslib.SymmetricTranspositionGap
