/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import CslibFrontier.Foundations.Combinatorics.SymmetricFunctions.JacobiTrudiAndMacMahon.DiagonalGridAndSecondJT
import CslibFrontier.Foundations.Combinatorics.SymmetricFunctions.JacobiTrudiAndMacMahon.FirstJTAndBialternant
import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Basic
import CslibFrontier.Foundations.Data.Fin.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Catalan Hankel Determinants and MacMahon's Plane-Partition Box Formula

Proves the unit-exact unshifted and shifted Catalan Hankel determinants (`det_catalan_hankel`,
`det_catalan_shifted_hankel`) via the Cholesky / Dyck-path factorization `L * Lᵀ = H`, defines the
computable `Finset` of plane partitions inside an `a × b × c` box (`planePartitions`), and proves
MacMahon's plane-partition box formula (`card_planePartitions_macmahon`: LGV binomial determinant,
cleared-denominator product identity, divisibility, and exact `ℕ` quotient).

## Main definitions

* `Cslib.Combinatorics.LGV.planePartitions`: computable `Finset` of plane partitions in an
  `a × b × c` box.

## Main results

* `Cslib.Combinatorics.LGV.det_catalan_hankel`,
  `Cslib.Combinatorics.LGV.det_catalan_shifted_hankel`: `det [C_{i + j}] = 1` and
  `det [C_{i + j + 1}] = 1` over every `[CommRing R]`.
* `Cslib.Combinatorics.LGV.card_planePartitions_macmahon`: MacMahon's box formula in determinant,
  cleared-denominator product, divisibility, and exact quotient forms.

## References

* P. A. MacMahon, *Combinatory Analysis* (1915–1916); see [R. P. Stanley, *Enumerative
  Combinatorics*, Vol. 2, Ch. 7][Stanley1999].
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.LGV

open scoped BigOperators
open YoungTableaux

universe u

/-! ### 1. Dyck walks and Catalan Hankel determinants -/

private theorem ballot_eq_catalan (n : ℕ) :
    (2 * n).choose n - (2 * n).choose (n + 1) = catalan n := by
  have hrec := Nat.choose_succ_right_eq (2 * n) n
  have h2n : 2 * n - n = n := by omega
  rw [h2n] at hrec
  have hmul_eq : ((2 * n).choose n - (2 * n).choose (n + 1)) * (n + 1) = (2 * n).choose n := by
    rw [Nat.sub_mul, hrec, Nat.mul_succ]
    omega
  have hcat : catalan n * (n + 1) = (2 * n).choose n := by
    rw [Nat.mul_comm, succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) (hmul_eq.trans hcat.symm)

private def dyckWalk : ℕ → ℕ → ℕ → ℕ
  | 0, h₁, h₂ => if h₁ = h₂ then 1 else 0
  | m + 1, 0, h₂ => dyckWalk m 1 h₂
  | m + 1, h₁ + 1, h₂ => dyckWalk m h₁ h₂ + dyckWalk m (h₁ + 2) h₂

private theorem dyckWalk_eq_zero_of_lt {m h₁ h₂ : ℕ} (h : h₁ + m < h₂ ∨ h₂ + m < h₁) :
    dyckWalk m h₁ h₂ = 0 := by
  induction m generalizing h₁ h₂ with
  | zero =>
    simp only [dyckWalk, add_zero] at h ⊢
    exact ite_eq_right (by omega)
  | succ m ih =>
    cases h₁ with
    | zero => exact ih (by omega)
    | succ h₁ =>
      simp only [dyckWalk]
      rw [ih (by omega), ih (by omega), add_zero]

private theorem dyckWalk_eq_zero_of_odd {m h₁ h₂ : ℕ} (h : (m + h₁ + h₂) % 2 = 1) :
    dyckWalk m h₁ h₂ = 0 := by
  induction m generalizing h₁ h₂ with
  | zero =>
    simp only [dyckWalk]
    exact ite_eq_right (by omega)
  | succ m ih =>
    cases h₁ with
    | zero => exact ih (by omega)
    | succ h₁ =>
      simp only [dyckWalk]
      rw [ih (by omega), ih (by omega), add_zero]

private theorem dyckWalk_diag (m : ℕ) : dyckWalk m m 0 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [dyckWalk, ih]
    rw [dyckWalk_eq_zero_of_lt (Or.inr (by omega)), add_zero]

private theorem dyckWalk_add (m₁ m₂ h₁ h₃ : ℕ) :
    dyckWalk (m₁ + m₂) h₁ h₃ =
      ∑ h₂ ∈ Finset.range (h₁ + m₁ + 1), dyckWalk m₁ h₁ h₂ * dyckWalk m₂ h₂ h₃ := by
  induction m₁ generalizing h₁ with
  | zero =>
    simp only [zero_add, dyckWalk, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  | succ m₁ ih =>
    have hsum_ext : ∀ (a b : ℕ) (f : ℕ → ℕ), a ≤ b → (∀ t, a ≤ t → f t = 0) →
        ∑ t ∈ Finset.range a, f t = ∑ t ∈ Finset.range b, f t := fun a b f hab hf0 =>
      Finset.sum_subset (Finset.range_mono hab) fun t _ ht =>
        hf0 t (not_lt.mp (Finset.mem_range.not.mp ht))
    rw [Nat.succ_add]
    cases h₁ with
    | zero =>
      simp only [dyckWalk]
      rw [ih 1]
      refine Finset.sum_congr (congrArg Finset.range (by omega)) fun _ _ => rfl
    | succ h₁ =>
      simp only [dyckWalk, add_mul, Finset.sum_add_distrib]
      rw [ih h₁, ih (h₁ + 2)]
      rw [hsum_ext (h₁ + m₁ + 1) (h₁ + 1 + (m₁ + 1) + 1) _ (by omega)
          (fun t ht => by rw [dyckWalk_eq_zero_of_lt (Or.inl (by omega)), zero_mul]),
        hsum_ext (h₁ + 2 + m₁ + 1) (h₁ + 1 + (m₁ + 1) + 1) _ (by omega)
          (fun t ht => by rw [dyckWalk_eq_zero_of_lt (Or.inl (by omega)), zero_mul])]

private theorem dyckWalk_symm (m h₁ h₂ : ℕ) : dyckWalk m h₁ h₂ = dyckWalk m h₂ h₁ := by
  induction m generalizing h₁ h₂ with
  | zero => simp only [dyckWalk, eq_comm]
  | succ m ih =>
    have h1_symm : ∀ a b : ℕ, dyckWalk 1 a b = dyckWalk 1 b a := fun a b => by
      cases a with
      | zero =>
        cases b with
        | zero => rfl
        | succ b => cases b with | zero => rfl | succ b => simp [dyckWalk]
      | succ a =>
        cases b with
        | zero => cases a with | zero => rfl | succ a => simp [dyckWalk]
        | succ b =>
          simp only [dyckWalk]
          split_ifs <;> omega
    rw [dyckWalk_add m 1 h₁ h₂, show m + 1 = 1 + m by omega, dyckWalk_add 1 m h₂ h₁]
    let N := max (h₁ + m + 1) (h₂ + 2)
    have hl : ∑ t ∈ Finset.range (h₁ + m + 1), dyckWalk m h₁ t * dyckWalk 1 t h₂ =
        ∑ t ∈ Finset.range N, dyckWalk m h₁ t * dyckWalk 1 t h₂ :=
      Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun t _ ht => by
        have := not_lt.mp (Finset.mem_range.not.mp ht)
        rw [dyckWalk_eq_zero_of_lt (Or.inl (by omega)), zero_mul]
    have hr : ∑ t ∈ Finset.range (h₂ + 1 + 1), dyckWalk 1 h₂ t * dyckWalk m t h₁ =
        ∑ t ∈ Finset.range N, dyckWalk 1 h₂ t * dyckWalk m t h₁ :=
      Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun t _ ht => by
        have := not_lt.mp (Finset.mem_range.not.mp ht)
        rw [dyckWalk_eq_zero_of_lt (Or.inl (by omega)), zero_mul]
    rw [hl, hr]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ih h₁ t, h1_symm t h₂, mul_comm]

private theorem dyckWalk_ballot_add :
    ∀ (m h k : ℕ), m = h + 2 * k →
      dyckWalk m h 0 + (match k with | 0 => 0 | r + 1 => m.choose r) = m.choose k := by
  intro m
  induction m with
  | zero =>
    intro h k hm
    obtain rfl : h = 0 := by omega
    obtain rfl : k = 0 := by omega
    rfl
  | succ m ih =>
    intro h k hm
    have hprev : ∀ r : ℕ, (m + 1).choose r =
        m.choose r + (match r with | 0 => 0 | r' + 1 => m.choose r') := fun r => by
      cases r with
      | zero => simp
      | succ r' =>
        change (m + 1).choose (r' + 1) = m.choose (r' + 1) + m.choose r'
        rw [Nat.choose_succ_succ, Nat.add_comm]
    cases k with
    | zero =>
      obtain rfl : h = m + 1 := by omega
      simp [dyckWalk_diag]
    | succ r =>
      have hch : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) :=
        Nat.choose_succ_succ m r
      have hp := hprev r
      cases h with
      | zero =>
        have h1 := ih 1 r (by omega)
        have hsymm : m.choose (r + 1) = m.choose r := by
          have := Nat.choose_symm (n := m) (k := r) (by omega)
          rwa [show m - r = r + 1 by omega] at this
        simp only [dyckWalk] at h1 ⊢
        omega
      | succ h' =>
        have h1 := ih h' (r + 1) (by omega)
        have h2 := ih (h' + 2) r (by omega)
        simp only [dyckWalk] at h1 h2 ⊢
        omega

private theorem dyckWalk_two_mul_zero (n : ℕ) : dyckWalk (2 * n) 0 0 = catalan n := by
  have h := dyckWalk_ballot_add (2 * n) 0 n (by omega)
  rw [← ballot_eq_catalan]
  cases n with
  | zero => rfl
  | succ n' =>
    have hsymm := Nat.choose_symm (n := 2 * (n' + 1)) (k := n') (by omega)
    rw [show 2 * (n' + 1) - n' = n' + 1 + 1 by omega] at hsymm
    dsimp only at h
    omega

private theorem det_catalan_hankel_shift (R : Type u) [CommRing R] (k p : ℕ) (hp : p ≤ 1) :
    Matrix.det (Matrix.of fun i j : Fin k => (catalan (i.val + j.val + p) : R)) = 1 := by
  let L : Matrix (Fin k) (Fin k) R := Matrix.of fun i r =>
    (dyckWalk (2 * i.val + p) (2 * r.val + p) 0 : R)
  have hmul : L * L.transpose =
      Matrix.of fun i j : Fin k => (catalan (i.val + j.val + p) : R) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.of_apply]
    simp only [L, Matrix.of_apply, Matrix.transpose_apply]
    have hnat : ∑ r : Fin k, dyckWalk (2 * i.val + p) (2 * r.val + p) 0 *
        dyckWalk (2 * j.val + p) (2 * r.val + p) 0 = catalan (i.val + j.val + p) := by
      rw [← dyckWalk_two_mul_zero,
        show 2 * (i.val + j.val + p) = (2 * i.val + p) + (2 * j.val + p) by omega,
        dyckWalk_add, zero_add]
      simp_rw [dyckWalk_symm (2 * i.val + p) 0]
      symm
      rw [← Finset.sum_subset (Finset.filter_subset (fun h => h % 2 = p)
          (Finset.range (2 * i.val + p + 1))) fun h hh hnot => by
        simp only [Finset.mem_filter, hh, true_and] at hnot
        rw [dyckWalk_eq_zero_of_odd (by omega), zero_mul]]
      have hbij : ∑ h ∈ (Finset.range (2 * i.val + p + 1)).filter (fun h => h % 2 = p),
            dyckWalk (2 * i.val + p) h 0 * dyckWalk (2 * j.val + p) h 0 =
          ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val ≤ i.val),
            dyckWalk (2 * i.val + p) (2 * r.val + p) 0 *
              dyckWalk (2 * j.val + p) (2 * r.val + p) 0 :=
        (Finset.sum_bij (fun r _ => 2 * r.val + p)
          (fun r hr => Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega), by omega⟩)
          (fun _ _ _ _ h => Fin.ext (by omega))
          (fun h hh => by
            have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hh).1
            have hpar := (Finset.mem_filter.mp hh).2
            exact ⟨⟨h / 2, by have := i.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
          (fun _ _ => rfl)).symm
      rw [hbij]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      rw [dyckWalk_eq_zero_of_lt (Or.inr (by omega)), zero_mul]
    rw [← hnat, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ => (Nat.cast_mul _ _).symm
  have htri : L.transpose.BlockTriangular id := fun r i hri => by
    change i.val < r.val at hri
    simp only [L, Matrix.transpose_apply, Matrix.of_apply]
    rw [dyckWalk_eq_zero_of_lt (Or.inr (by omega)), Nat.cast_zero]
  have hdetL : Matrix.det L = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [L, Matrix.transpose_apply, Matrix.of_apply, dyckWalk_diag, Nat.cast_one]
  rw [← hmul, Matrix.det_mul, Matrix.det_transpose, hdetL, mul_one]

/-- Unit-exact unshifted Catalan Hankel determinant `det[C_{i + j}] = 1` over every `CommRing`. -/
theorem det_catalan_hankel (R : Type u) [CommRing R] (k : ℕ) :
    Matrix.det (Matrix.of fun i j : Fin k => (catalan (i.val + j.val) : R)) = 1 := by
  simpa using det_catalan_hankel_shift R k 0 (Nat.zero_le 1)

/-- Unit-exact shifted Catalan Hankel determinant `det[C_{i + j + 1}] = 1` over every `CommRing`. -/
theorem det_catalan_shifted_hankel (R : Type u) [CommRing R] (k : ℕ) :
    Matrix.det (Matrix.of fun i j : Fin k => (catalan (i.val + j.val + 1) : R)) = 1 :=
  det_catalan_hankel_shift R k 1 le_rfl

/-! ### 2. Plane partitions and MacMahon's box formula -/

/-- Computable `Finset` of plane partitions inside an `a × b × c` box. -/
@[expose] def planePartitions (a b c : ℕ) : Finset (Fin a → Fin b → Fin (c + 1)) :=
  Finset.univ.filter fun π =>
    (∀ (i₁ i₂ : Fin a) (j : Fin b), i₁ ≤ i₂ → π i₂ j ≤ π i₁ j) ∧
    (∀ (i : Fin a) (j₁ j₂ : Fin b), j₁ ≤ j₂ → π i j₂ ≤ π i j₁)

private def rectDiagram (a b : ℕ) : YoungDiagram :=
  ofAntitone (antitone_const : Antitone fun _ : Fin a => b)

private theorem mem_rectDiagram_iff {a b : ℕ} {c : ℕ × ℕ} :
    c ∈ rectDiagram a b ↔ c.1 < a ∧ c.2 < b := by
  unfold rectDiagram
  rw [mem_ofAntitone_iff]
  exact exists_prop

private theorem rowLen_rectDiagram (a b i : ℕ) :
    (rectDiagram a b).rowLen i = if i < a then b else 0 := by
  unfold rectDiagram
  by_cases hi : i < a
  · rw [ite_eq_left hi]
    exact rowLen_ofAntitone (antitone_const : Antitone fun _ : Fin a => b) ⟨i, hi⟩
  · rw [ite_eq_right hi]
    exact rowLen_ofAntitone_of_ge (antitone_const : Antitone fun _ : Fin a => b) (not_lt.mp hi)

private theorem colLen_rectDiagram (a b j : ℕ) :
    (rectDiagram a b).colLen j = if j < b then a else 0 := by
  unfold rectDiagram
  rw [colLen_ofAntitone_eq]
  by_cases hj : j < b <;> simp [hj]

private theorem card_planePartitions_eq_card_ssyt (a b c : ℕ) :
    (planePartitions a b c).card = (boundedSSYTFinset (rectDiagram a b) (a + c)).card := by
  rw [card_boundedSSYTFinset_eq_card_finSSYT]
  let cellOf (i : Fin a) (j : Fin b) : YoungBox (rectDiagram a b) :=
    ⟨(i.rev.val, j.rev.val), mem_rectDiagram_iff.mpr ⟨i.rev.isLt, j.rev.isLt⟩⟩
  let toSSYT (π : Fin a → Fin b → Fin (c + 1)) : YoungBox (rectDiagram a b) → Fin (a + c) :=
    fun cell =>
      have ⟨hi, hj⟩ := mem_rectDiagram_iff.mp cell.prop
      ⟨(π (⟨cell.val.1, hi⟩ : Fin a).rev (⟨cell.val.2, hj⟩ : Fin b).rev).val + cell.val.1, by
        have := (π (⟨cell.val.1, hi⟩ : Fin a).rev (⟨cell.val.2, hj⟩ : Fin b).rev).isLt
        omega⟩
  refine Finset.card_bij (fun π _ => toSSYT π) ?_ ?_ ?_
  · intro π hπ
    obtain ⟨hdec1, hdec2⟩ := (Finset.mem_filter.mp hπ).2
    have hπ_mono : ∀ (x y : YoungBox (rectDiagram a b)),
        x.val.1 ≤ y.val.1 → x.val.2 ≤ y.val.2 →
        have ⟨hxr, hxc⟩ := mem_rectDiagram_iff.mp x.prop
        have ⟨hyr, hyc⟩ := mem_rectDiagram_iff.mp y.prop
        (π (⟨x.val.1, hxr⟩ : Fin a).rev (⟨x.val.2, hxc⟩ : Fin b).rev).val ≤
          (π (⟨y.val.1, hyr⟩ : Fin a).rev (⟨y.val.2, hyc⟩ : Fin b).rev).val := fun x y hr hc =>
      le_trans (hdec1 _ _ _ (Fin.rev_le_rev.mpr hr)) (hdec2 _ _ _ (Fin.rev_le_rev.mpr hc))
    rw [mem_finSSYTFinset_iff]
    refine ⟨fun x y hr hc => ?_, fun x y hr hc => ?_⟩
    · have hle := hπ_mono x y hr.le hc
      change (π _ _).val + x.val.1 ≤ (π _ _).val + y.val.1
      omega
    · have hle := hπ_mono x y hr.le hc.le
      change (π _ _).val + x.val.1 < (π _ _).val + y.val.1
      omega
  · intro π₁ _ π₂ _ heq
    funext i j
    have hval := congrArg Fin.val (congrFun heq (cellOf i j))
    dsimp only [toSSYT, cellOf] at hval
    simp only [Fin.eta, Fin.rev_rev] at hval
    exact Fin.ext (by omega)
  · intro T hT
    have hTssyt := (mem_finSSYTFinset_iff T).mp hT
    have hcol_sm : ∀ (col : Fin b),
        StrictMono fun r : Fin a =>
          (T ⟨(r.val, col.val), mem_rectDiagram_iff.mpr ⟨r.isLt, col.isLt⟩⟩).val :=
      fun col _ _ hlt => hTssyt.2 _ _ hlt rfl
    let π : Fin a → Fin b → Fin (c + 1) := fun i j =>
      ⟨(T (cellOf i j)).val - i.rev.val, by
        have hstep := Cslib.ForMathlib.Fin.strictMono_add_le (hcol_sm j.rev)
          (show i.rev ≤ ⟨a - 1, by have := i.isLt; omega⟩ from Nat.le_sub_one_of_lt i.rev.isLt)
        have hlt := (T ⟨(a - 1, j.rev.val),
          mem_rectDiagram_iff.mpr ⟨by have := i.isLt; omega, j.rev.isLt⟩⟩).isLt
        dsimp only [cellOf] at hstep ⊢
        have := i.rev.isLt
        omega⟩
    refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · intro i₁ i₂ j hi
      have hstep := Cslib.ForMathlib.Fin.strictMono_add_le (hcol_sm j.rev) (Fin.rev_le_rev.mpr hi)
      have hge := finSSYT_row_le_val hTssyt (cellOf i₂ j)
      change (T (cellOf i₂ j)).val - i₂.rev.val ≤ (T (cellOf i₁ j)).val - i₁.rev.val
      dsimp only [cellOf] at hstep hge ⊢
      have : i₂.rev.val ≤ i₁.rev.val := Fin.rev_le_rev.mpr hi
      omega
    · intro i j₁ j₂ hj
      have h1 : (T (cellOf i j₂)).val ≤ (T (cellOf i j₁)).val :=
        hTssyt.1 _ _ rfl (Fin.rev_le_rev.mpr hj)
      change (T (cellOf i j₂)).val - i.rev.val ≤ (T (cellOf i j₁)).val - i.rev.val
      omega
    · funext ⟨⟨r, col⟩, hrc⟩
      have ⟨hr, hcol_lt⟩ := mem_rectDiagram_iff.mp hrc
      apply Fin.ext
      dsimp only [toSSYT, π]
      have hcell : cellOf (⟨r, hr⟩ : Fin a).rev (⟨col, hcol_lt⟩ : Fin b).rev = ⟨(r, col), hrc⟩ :=
        Subtype.ext (by simp [cellOf])
      rw [hcell]
      simp only [Fin.rev_rev]
      have hge := finSSYT_row_le_val hTssyt ⟨(r, col), hrc⟩
      dsimp only at hge
      omega

private theorem card_planePartitions_eq_det (a b c : ℕ) :
    ((planePartitions a b c).card : ℤ) =
      Matrix.det (Matrix.of fun i j : Fin a =>
        if j.val ≤ b + i.val then ((b + c).choose (b + i.val - j.val) : ℤ) else 0) := by
  have htrans : (planePartitions a b c).card = (planePartitions b a c).card :=
    Finset.card_bij (fun π _ j i => π i j)
      (fun π hπ => by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hπ).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ hj => h2 _ _ _ hj,
          fun _ _ _ hi => h1 _ _ _ hi⟩)
      (fun _ _ _ _ h => funext fun i => funext fun j => congrFun (congrFun h j) i)
      (fun σ hσ => by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hσ).2
        exact ⟨fun i j => σ j i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun _ _ _ hi => h2 _ _ _ hi, fun _ _ _ hj => h1 _ _ _ hj⟩, rfl⟩)
  rw [htrans, card_planePartitions_eq_card_ssyt b a c]
  have hhm : (rectDiagram b a).rowLen 0 ≤ a := by
    rw [rowLen_rectDiagram]
    split_ifs <;> omega
  have hjt2 := schurPoly_eq_det_esymm ℤ (b + c) a (rectDiagram b a) hhm
  have hcol_rect : ∀ i : Fin a, (rectDiagram b a).colLen i.val = b := fun i => by
    simp only [colLen_rectDiagram, i.isLt, ↓reduceIte]
  simp_rw [hcol_rect] at hjt2
  let ev1 : MvPolynomial (Fin (b + c)) ℤ →+* ℤ := MvPolynomial.eval fun _ => (1 : ℤ)
  have hev := congrArg ev1 hjt2
  have hlhs : ev1 (schurPoly ℤ (b + c) (rectDiagram b a)) =
      ((boundedSSYTFinset (rectDiagram b a) (b + c)).card : ℤ) := by
    rw [schurPoly_eq_sum_monomial, map_sum]
    simp [ev1, MvPolynomial.eval_monomial, card_boundedSSYTFinset_eq_card_finSSYT]
  rw [RingHom.map_det, hlhs] at hev
  have helem1 : ∀ d : ℕ, ev1 (MvPolynomial.esymm (Fin (b + c)) ℤ d) = ((b + c).choose d : ℤ) :=
      fun d => by
    have hterm : ∀ S ∈ Finset.powersetCard d (Finset.univ : Finset (Fin (b + c))),
        ev1 (∏ x ∈ S, MvPolynomial.X x) = 1 := fun S _ => by
      rw [map_prod]
      exact Finset.prod_eq_one fun _ _ => MvPolynomial.eval_X _
    rw [MvPolynomial.esymm, map_sum, Finset.sum_congr rfl hterm,
      Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul, mul_one]
  rw [hev, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs with h
  · exact helem1 _
  · exact map_zero _

private theorem prod_Ioi_cross_reindex (a c : ℕ) (f : Fin (a + c) → Fin (a + c) → ℕ) :
    (∏ s : Fin (a + c),
      ∏ t ∈ (Finset.Ioi s).filter (fun t => s.val < a ∧ a ≤ t.val), f s t) =
    ∏ i : Fin a, ∏ m : Fin c, f (Fin.castAdd c i.rev) (Fin.natAdd a m) := by
  have h1 : (∏ s : Fin (a + c),
        ∏ t ∈ (Finset.Ioi s).filter (fun t => s.val < a ∧ a ≤ t.val), f s t) =
      ∏ s ∈ Finset.univ.filter (fun s : Fin (a + c) => s.val < a),
        ∏ t ∈ (Finset.Ioi s).filter (fun t => s.val < a ∧ a ≤ t.val), f s t :=
    (Finset.prod_subset (Finset.filter_subset _ _) fun s _ hs => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hemp : (Finset.Ioi s).filter (fun t => s.val < a ∧ a ≤ t.val) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ h => hs h.1
      rw [hemp, Finset.prod_empty]).symm
  rw [h1]
  refine (Finset.prod_bij (fun i _ => Fin.castAdd c i.rev)
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.rev.isLt⟩)
    (fun _ _ _ _ h => Fin.rev_inj.mp (Fin.castAdd_injective a c h))
    (fun s hs => ⟨(⟨s.val, (Finset.mem_filter.mp hs).2⟩ : Fin a).rev, Finset.mem_univ _, by simp⟩)
    (fun i _ => Finset.prod_bij (fun m _ => Fin.natAdd a m)
      (fun m _ => Finset.mem_filter.mpr ⟨Finset.mem_Ioi.mpr (by
        change i.rev.val < a + m.val
        have := i.rev.isLt
        omega), i.rev.isLt, Nat.le_add_right a m.val⟩)
      (fun _ _ _ _ h => Fin.natAdd_injective c a h)
      (fun t ht => by
        have hta := (Finset.mem_filter.mp ht).2.2
        exact ⟨⟨t.val - a, by have := t.isLt; omega⟩, Finset.mem_univ _,
          Fin.ext (Nat.add_sub_of_le hta)⟩)
      (fun _ _ => rfl))).symm

private theorem card_boundedSSYTFinset_rect_cross (a b c : ℕ) :
    (boundedSSYTFinset (rectDiagram a b) (a + c)).card *
      (∏ i : Fin a, ∏ m : Fin c, (i.val + m.val + 1)) =
      ∏ i : Fin a, ∏ m : Fin c, (i.val + b + m.val + 1) := by
  have hcol_le : (rectDiagram a b).colLen 0 ≤ a + c := by
    rw [colLen_rectDiagram]
    split_ifs <;> omega
  have hweyl := card_boundedSSYTFinset_mul_prod_diff (rectDiagram a b) hcol_le
  let fL (s t : Fin (a + c)) : ℕ := t.val - s.val
  let fR (s t : Fin (a + c)) : ℕ :=
    ((rectDiagram a b).rowLen s.val + (a + c - 1 - s.val)) -
      ((rectDiagram a b).rowLen t.val + (a + c - 1 - t.val))
  have hsplit : ∀ f : Fin (a + c) → Fin (a + c) → ℕ,
      (∏ s : Fin (a + c), ∏ t ∈ Finset.Ioi s, f s t) =
        (∏ s : Fin (a + c), ∏ t ∈ (Finset.Ioi s).filter (fun t => s.val < a ∧ a ≤ t.val), f s t) *
        (∏ s : Fin (a + c), ∏ t ∈ (Finset.Ioi s).filter (fun t => ¬ (s.val < a ∧ a ≤ t.val)),
          f s t) := fun f => by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s _ => (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hsame_prod :
      (∏ s : Fin (a + c), ∏ t ∈ (Finset.Ioi s).filter (fun t => ¬ (s.val < a ∧ a ≤ t.val)),
        fR s t) =
      (∏ s : Fin (a + c), ∏ t ∈ (Finset.Ioi s).filter (fun t => ¬ (s.val < a ∧ a ≤ t.val)),
        fL s t) := by
    refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun t ht => ?_
    obtain ⟨hIoi, hnot⟩ := Finset.mem_filter.mp ht
    have hlt : s < t := Finset.mem_Ioi.mp hIoi
    have hstv : s.val < t.val := hlt
    have hs := s.isLt
    have ht' := t.isLt
    by_cases h1 : s.val < a
    · have h2 : t.val < a := by omega
      simp only [fR, fL, rowLen_rectDiagram, h1, h2, ↓reduceIte]
      omega
    · have h2 : ¬ t.val < a := by omega
      simp only [fR, fL, rowLen_rectDiagram, h1, h2, ↓reduceIte]
      omega
  have hsame_pos : 0 < ∏ s : Fin (a + c),
      ∏ t ∈ (Finset.Ioi s).filter (fun t => ¬ (s.val < a ∧ a ≤ t.val)), fL s t :=
    Finset.prod_pos fun s _ => Finset.prod_pos fun t ht => by
      have hlt : s < t := Finset.mem_Ioi.mp (Finset.mem_filter.mp ht).1
      have hstv : s.val < t.val := hlt
      dsimp only [fL]
      omega
  rw [hsplit fL, hsplit fR, hsame_prod, ← mul_assoc] at hweyl
  have hcr := Nat.mul_right_cancel hsame_pos hweyl
  rw [prod_Ioi_cross_reindex a c fL, prod_Ioi_cross_reindex a c fR] at hcr
  have hL : (∏ i : Fin a, ∏ m : Fin c, fL (Fin.castAdd c i.rev) (Fin.natAdd a m)) =
      ∏ i : Fin a, ∏ m : Fin c, (i.val + m.val + 1) :=
    Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun m _ => by
      dsimp only [fL]
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev]
      have := i.isLt
      omega
  have hR : (∏ i : Fin a, ∏ m : Fin c, fR (Fin.castAdd c i.rev) (Fin.natAdd a m)) =
      ∏ i : Fin a, ∏ m : Fin c, (i.val + b + m.val + 1) :=
    Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun m _ => by
      have hi_r : (Fin.castAdd c i.rev).val < a := i.rev.isLt
      have hnot_a : ¬ (Fin.natAdd a m).val < a := by
        simp only [Fin.val_natAdd]
        omega
      dsimp only [fR]
      rw [rowLen_rectDiagram, rowLen_rectDiagram, ite_eq_left hi_r, ite_eq_right hnot_a]
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev]
      have := i.isLt
      have := m.isLt
      omega
  rwa [hL, hR] at hcr

private theorem card_planePartitions_mul_den (a b c : ℕ) :
    (planePartitions a b c).card *
        (∏ i : Fin a, ∏ j : Fin b, ∏ m : Fin c, (i.val + j.val + m.val + 1)) =
      ∏ i : Fin a, ∏ j : Fin b, ∏ m : Fin c, (i.val + j.val + m.val + 2) := by
  rw [card_planePartitions_eq_card_ssyt a b c]
  have hcross_eq := card_boundedSSYTFinset_rect_cross a b c
  have htele : ∀ (k x : ℕ), (x + 1) * (∏ j : Fin k, (x + j.val + 2)) =
      (x + k + 1) * (∏ j : Fin k, (x + j.val + 1)) := fun k => by
    induction k with
    | zero => intro x; simp
    | succ k' ihk =>
      intro x
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      calc (x + 1) * ((∏ j : Fin k', (x + j.val + 2)) * (x + k' + 2))
          = ((x + 1) * ∏ j : Fin k', (x + j.val + 2)) * (x + k' + 2) := by ring
        _ = ((x + k' + 1) * ∏ j : Fin k', (x + j.val + 1)) * (x + k' + 2) := by rw [ihk x]
        _ = (x + (k' + 1) + 1) * ((∏ j : Fin k', (x + j.val + 1)) * (x + k' + 1)) := by ring
  have hswap : ∀ k : ℕ,
      (∏ i : Fin a, ∏ j : Fin b, ∏ m : Fin c, (i.val + j.val + m.val + k)) =
      ∏ i : Fin a, ∏ m : Fin c, ∏ j : Fin b, (i.val + m.val + j.val + k) := fun k =>
    Finset.prod_congr rfl fun i _ => by
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun m _ => Finset.prod_congr rfl fun j _ => by omega
  have htele_prod :
      (∏ i : Fin a, ∏ m : Fin c, (i.val + m.val + 1)) *
        (∏ i : Fin a, ∏ j : Fin b, ∏ m : Fin c, (i.val + j.val + m.val + 2)) =
      (∏ i : Fin a, ∏ m : Fin c, (i.val + b + m.val + 1)) *
        (∏ i : Fin a, ∏ j : Fin b, ∏ m : Fin c, (i.val + j.val + m.val + 1)) := by
    rw [hswap 2, hswap 1, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    have h := htele b (i.val + m.val)
    rwa [show i.val + m.val + b + 1 = i.val + b + m.val + 1 by omega] at h
  have hL_pos : 0 < ∏ i : Fin a, ∏ m : Fin c, (i.val + m.val + 1) :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Nat.succ_pos _
  apply Nat.mul_left_cancel hL_pos
  calc (∏ i : Fin a, ∏ m : Fin c, (i.val + m.val + 1)) *
          ((boundedSSYTFinset (rectDiagram a b) (a + c)).card *
            ∏ i : Fin a, ∏ j : Fin b, ∏ m : Fin c, (i.val + j.val + m.val + 1))
      = ((boundedSSYTFinset (rectDiagram a b) (a + c)).card *
          (∏ i : Fin a, ∏ m : Fin c, (i.val + m.val + 1))) *
          ∏ i : Fin a, ∏ j : Fin b, ∏ m : Fin c, (i.val + j.val + m.val + 1) := by ring
    _ = (∏ i : Fin a, ∏ m : Fin c, (i.val + b + m.val + 1)) *
          ∏ i : Fin a, ∏ j : Fin b, ∏ m : Fin c, (i.val + j.val + m.val + 1) := by rw [hcross_eq]
    _ = (∏ i : Fin a, ∏ m : Fin c, (i.val + m.val + 1)) *
          ∏ i : Fin a, ∏ j : Fin b, ∏ m : Fin c, (i.val + j.val + m.val + 2) := htele_prod.symm

/-- **MacMahon's Plane-Partition Box Formula** (exact LGV determinant, cleared-denominator product,
divisibility, and `ℕ` quotient). -/
theorem card_planePartitions_macmahon (a b c : ℕ) :
    let num := ∏ i : Fin a, ∏ j : Fin b, ∏ m : Fin c, (i.val + j.val + m.val + 2)
    let den := ∏ i : Fin a, ∏ j : Fin b, ∏ m : Fin c, (i.val + j.val + m.val + 1)
    ((planePartitions a b c).card : ℤ) =
        Matrix.det (Matrix.of fun i j : Fin a =>
          if j.val ≤ b + i.val then ((b + c).choose (b + i.val - j.val) : ℤ) else 0) ∧
      (planePartitions a b c).card * den = num ∧
      den ∣ num ∧
      (planePartitions a b c).card = num / den := by
  intro num den
  have hmul_eq : (planePartitions a b c).card * den = num := card_planePartitions_mul_den a b c
  have hden_pos : 0 < den :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Nat.succ_pos _
  refine ⟨card_planePartitions_eq_det a b c, hmul_eq,
    ⟨(planePartitions a b c).card, by rw [← hmul_eq, mul_comm]⟩, ?_⟩
  rw [← hmul_eq, Nat.mul_div_cancel _ hden_pos]

end Cslib.Combinatorics.LGV
