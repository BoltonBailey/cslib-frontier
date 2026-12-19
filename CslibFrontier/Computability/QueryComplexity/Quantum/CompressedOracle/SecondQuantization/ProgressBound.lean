/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.SecondQuantization.CondensateSandwich
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.SecondQuantization.QuasiEvenBound
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-Evenness Progress Bounds for Bosonic Kraus Operators

This module develops intermediate quasi-evenness preservation bounds for the second-quantization
compressed-oracle engine (`#18368`, Slice 1), formalizing steps after Section 11 (Lemmas 11.1–11.5
and Corollary 11.1) of
[Bostanci, Haferkamp, Nirkhe, and Zhandry][BostanciHaferkampNirkheZhandry2026].

## Main definitions

* `Cslib.Quantum.CompressedOracle.SecondQuantization.qecStepRate`: single-step quasi-evenness
  decay rate `(κ (R + 1)^4 / √ℓ)^{1/4}` expressed via iterated `Real.sqrt`.

## Main results

* `Cslib.Quantum.CompressedOracle.SecondQuantization.normBound_starsAndBars_progress`:
  stars-and-bars recursive progress bound for filtered operator products
  (step after [HamoudiMagniez2023] and [BostanciHaferkampNirkheZhandry2026], Lemma 11.3).
* `Cslib.Quantum.CompressedOracle.SecondQuantization.normBound_qeGe_sandwichedKrausOp_qe`:
  single-Kraus quasi-evenness preservation
  (step after [BostanciHaferkampNirkheZhandry2026], Lemma 11.5).

## References

* [J. Bostanci, J. Haferkamp, C. Nirkhe, and M. Zhandry, *Separating QMA from QCMA with a
  Classical Oracle*][BostanciHaferkampNirkheZhandry2026], Section 11
* [Y. Hamoudi and F. Magniez, *Quantum Time-Space Tradeoff for Finding Multiple Collision
  Pairs*][HamoudiMagniez2023]
-/

public section

namespace Cslib.Quantum.CompressedOracle.SecondQuantization

open Matrix Finset Polynomial Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Probability
open Cslib.ForMathlib.Matrix (continuousOn_spectrum_matrix)
open scoped BigOperators ComplexOrder Kronecker

/-! ### Parity-preserving vs. parity-changing decomposition (Lemma 11.1 & Corollary 11.1) -/

section ParityDecomposition

private def parityDiagPart (n ℓ : ℕ)
    (M : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ) :
    Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
  Matrix.of fun u w => if oddNonZeroCount n ℓ u = oddNonZeroCount n ℓ w then M u w else 0

private def parityOffPart (n ℓ : ℕ)
    (M : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ) :
    Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
  Matrix.of fun u w => if oddNonZeroCount n ℓ u ≠ oddNonZeroCount n ℓ w then M u w else 0

private theorem parityDiagPart_add_parityOffPart (n ℓ : ℕ)
    (M : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ) :
    parityDiagPart n ℓ M + parityOffPart n ℓ M = M := by
  ext u w
  simp only [Matrix.add_apply, parityDiagPart, parityOffPart, Matrix.of_apply]
  by_cases h : oddNonZeroCount n ℓ u = oddNonZeroCount n ℓ w <;> simp [h]

private theorem parityOffPart_isHermitian {n ℓ : ℕ}
    {M : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ} (hM : M.IsHermitian) :
    (parityOffPart n ℓ M).IsHermitian := by
  ext u w
  simp only [Matrix.conjTranspose_apply, parityOffPart, Matrix.of_apply]
  by_cases h : oddNonZeroCount n ℓ u = oddNonZeroCount n ℓ w
  · rw [ite_eq_right (not_not.mpr h.symm), ite_eq_right (not_not.mpr h), star_zero]
  · have h' : oddNonZeroCount n ℓ w ≠ oddNonZeroCount n ℓ u := Ne.symm h
    rw [ite_eq_left h', ite_eq_left h]
    exact congrFun (congrFun hM.eq u) w

private theorem parityDiagPart_eq_sum_qeEqProj (n ℓ : ℕ)
    (M : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ) :
    parityDiagPart n ℓ M =
      ∑ o ∈ Finset.range (ℓ + 1), qeEqProj n ℓ o * M * qeEqProj n ℓ o := by
  ext u w
  simp only [parityDiagPart, Matrix.of_apply, Matrix.sum_apply, qeEqProj, diagonal_mul,
    mul_diagonal]
  have hle : oddNonZeroCount n ℓ u ≤ ℓ :=
    (oddNonZeroCount_le_nonZeroOcc n ℓ u).trans (by rw [nonZeroOcc_eq]; exact Nat.sub_le _ _)
  rw [Finset.sum_eq_single (oddNonZeroCount n ℓ u)]
  · by_cases h : oddNonZeroCount n ℓ u = oddNonZeroCount n ℓ w
    · simp [h]
    · simp [h, Ne.symm h]
  · intro o _ ho; simp [ho.symm]
  · intro h; exact (h (mem_range.mpr (Nat.lt_succ_of_le hle))).elim

private theorem parityDiagPart_posSemidef {n ℓ : ℕ}
    {M : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ} (hM : M.PosSemidef) :
    (parityDiagPart n ℓ M).PosSemidef := by
  rw [parityDiagPart_eq_sum_qeEqProj]
  refine posSemidef_sum _ fun o _ => ?_
  have hqh : (qeEqProj n ℓ o)ᴴ = qeEqProj n ℓ o := by
    ext u w
    simp only [Matrix.conjTranspose_apply, qeEqProj, diagonal_apply]
    by_cases h : u = w
    · subst h; simp only [↓reduceIte]; split_ifs <;> simp
    · simp [h, Ne.symm h]
  have h := hM.mul_mul_conjTranspose_same (qeEqProj n ℓ o)
  rwa [hqh] at h

private theorem parityDiagPart_comm_qeProj (n ℓ o : ℕ)
    (M : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ) :
    Commute (parityDiagPart n ℓ M) (qeProj n ℓ o) := by
  rw [Commute, SemiconjBy]
  ext u w
  simp only [qeProj, mul_diagonal, diagonal_mul, parityDiagPart, Matrix.of_apply, IsQuasiEven]
  by_cases h : oddNonZeroCount n ℓ u = oddNonZeroCount n ℓ w
  · rw [ite_eq_left h]
    by_cases ho : oddNonZeroCount n ℓ w ≤ o <;> simp [h, ho]
  · simp [h]

private theorem commute_cfc_of_commute {α : Type*} [Fintype α] [DecidableEq α]
    {A P : Matrix α α ℂ} (hA : A.IsHermitian) (hcomm : Commute A P) (f : ℝ → ℝ) :
    Commute (cfc f A) P := by
  obtain ⟨Q, _, hcfcQ⟩ := exists_realPoly_cfc_eq hA f ∅
  rw [hcfcQ, realPolyEval]
  change (∑ k ∈ Finset.range (Q.natDegree + 1), (Q.coeff k : ℂ) • A ^ k) * P =
    P * ∑ k ∈ Finset.range (Q.natDegree + 1), (Q.coeff k : ℂ) • A ^ k
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, hcomm.pow_left k]

private theorem oddNonZeroCount_le_of_hopOp_ne_zero {n ℓ : ℕ} {a b : BitString n}
    {u w : Sym (BitString n) ℓ} (h : hopOp ℓ a b u w ≠ 0) :
    oddNonZeroCount n ℓ u ≤ oddNonZeroCount n ℓ w + 2 := by
  rw [hopOp_apply] at h
  have hcond :
      b ∈ w ∧ (u : Multiset (BitString n)) = a ::ₘ ((w : Multiset (BitString n)).erase b) := by
    by_contra hc
    rw [ite_eq_right hc] at h
    exact h rfl
  have hsub : (univ.filter fun x : BitString n => x ≠ 0 ∧ Odd (fockOcc u x)) ⊆
      (univ.filter fun x : BitString n => x ≠ 0 ∧ Odd (fockOcc w x)) ∪ ({a, b} : Finset _) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_insert, mem_singleton] at hx ⊢
    by_cases hxa : x = a
    · exact Or.inr (Or.inl hxa)
    · by_cases hxb : x = b
      · exact Or.inr (Or.inr hxb)
      · left
        refine ⟨hx.1, ?_⟩
        have hcnt : fockOcc u x = fockOcc w x := by
          simp only [fockOcc, hcond.2, Multiset.count_cons, Multiset.count_erase_of_ne hxb,
            ite_eq_right hxa, add_zero]
        exact hcnt ▸ hx.2
  calc oddNonZeroCount n ℓ u
      ≤ ((univ.filter fun x : BitString n => x ≠ 0 ∧ Odd (fockOcc w x)) ∪ {a, b}).card :=
        Finset.card_le_card hsub
    _ ≤ oddNonZeroCount n ℓ w + ({a, b} : Finset (BitString n)).card := Finset.card_union_le _ _
    _ ≤ oddNonZeroCount n ℓ w + 2 := Nat.add_le_add_left (Finset.card_le_two) _

private theorem parityOffPart_singleHop_sq_mul_qeProj (n ℓ R o : ℕ) (y : BitString n) :
    parityOffPart n ℓ (conProj n ℓ R * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ R) *
      qeProj n ℓ o =
      qeProj n ℓ (o + 4) *
        parityOffPart n ℓ (conProj n ℓ R * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ R) *
        qeProj n ℓ o := by
  ext u w
  simp only [qeProj, mul_diagonal, diagonal_mul, IsQuasiEven]
  by_cases hw : oddNonZeroCount n ℓ w ≤ o
  · by_cases hu : oddNonZeroCount n ℓ u ≤ o + 4
    · simp [hw, hu]
    · simp only [hw, hu, ↓reduceIte, mul_one, zero_mul, parityOffPart, Matrix.of_apply,
        conProj, diagonal_mul, mul_diagonal, singleHop_eq_sum]
      split_ifs
      · rw [Matrix.smul_mul, Matrix.mul_smul]
        simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.sum_apply, smul_eq_mul, one_mul,
          mul_one]
        have h0 : ∑ v : Sym (BitString n) ℓ,
            (∑ x : BitString n, hopOp ℓ (x + y) x u v) *
              (∑ x : BitString n, hopOp ℓ (x + y) x v w) = 0 := by
          refine Finset.sum_eq_zero fun v _ => ?_
          by_cases hv : oddNonZeroCount n ℓ v ≤ o + 2
          · have h1 : ∑ x : BitString n, hopOp ℓ (x + y) x u v = 0 :=
              Finset.sum_eq_zero fun x _ => by
                by_contra hne
                exact hu ((oddNonZeroCount_le_of_hopOp_ne_zero hne).trans (by omega))
            rw [h1, zero_mul]
          · have h2 : ∑ x : BitString n, hopOp ℓ (x + y) x v w = 0 :=
              Finset.sum_eq_zero fun x _ => by
                by_contra hne
                exact hv ((oddNonZeroCount_le_of_hopOp_ne_zero hne).trans (by omega))
            rw [h2, mul_zero]
        rw [h0, mul_zero, mul_zero]
      · simp
      · simp
      · simp
      · rfl
  · simp [hw]

private theorem oddNonZeroCount_eq_of_paired_double_hop {n ℓ : ℕ} {y x₁ x₂ : BitString n}
    (hpair : x₁ = x₂ ∨ x₁ = x₂ + y) {u v w : Sym (BitString n) ℓ}
    (h1 : hopOp ℓ (x₁ + y) x₁ u v ≠ 0) (h2 : hopOp ℓ (x₂ + y) x₂ v w ≠ 0) :
    oddNonZeroCount n ℓ u = oddNonZeroCount n ℓ w := by
  rw [hopOp_apply] at h1 h2
  have hc1 : x₁ ∈ v ∧ (u : Multiset (BitString n)) = (x₁ + y) ::ₘ ((v : Multiset _).erase x₁) := by
    by_contra hc
    rw [ite_eq_right hc] at h1
    exact h1 rfl
  have hc2 : x₂ ∈ w ∧ (v : Multiset (BitString n)) = (x₂ + y) ::ₘ ((w : Multiset _).erase x₂) := by
    by_contra hc
    rw [ite_eq_right hc] at h2
    exact h2 rfl
  have hparity (z : BitString n) : Odd (fockOcc u z) ↔ Odd (fockOcc w z) := by
    have hcu : fockOcc u z =
        (if z = x₁ then fockOcc v z - 1 else fockOcc v z) + if z = x₁ + y then 1 else 0 := by
      by_cases hz : z = x₁
      · subst hz
        simp [fockOcc, hc1.2, Multiset.count_cons, Multiset.count_erase_self]
      · simp [fockOcc, hc1.2, Multiset.count_cons, Multiset.count_erase_of_ne hz, hz]
    have hcv : fockOcc v z =
        (if z = x₂ then fockOcc w z - 1 else fockOcc w z) + if z = x₂ + y then 1 else 0 := by
      by_cases hz : z = x₂
      · subst hz
        simp [fockOcc, hc2.2, Multiset.count_cons, Multiset.count_erase_self]
      · simp [fockOcc, hc2.2, Multiset.count_cons, Multiset.count_erase_of_ne hz, hz]
    have hx1v : 1 ≤ fockOcc v x₁ := fockOcc_pos_iff_mem.mpr hc1.1
    have hx2w : 1 ≤ fockOcc w x₂ := fockOcc_pos_iff_mem.mpr hc2.1
    rcases hpair with rfl | rfl
    · simp only [Nat.odd_iff]
      by_cases h1 : z = x₁ <;> by_cases h2 : z = x₁ + y
      · subst h1
        simp only [↓reduceIte] at hcu hcv
        omega
      · subst h1
        simp only [↓reduceIte, h2] at hcu hcv
        omega
      · subst h2
        simp only [↓reduceIte, h1] at hcu hcv
        omega
      · simp only [h1, h2, ↓reduceIte] at hcu hcv
        omega
    · rw [Cslib.BitString.add_cancel_right] at hcu
      simp only [Nat.odd_iff]
      by_cases h1 : z = x₂ <;> by_cases h2 : z = x₂ + y
      · subst h1
        rw [← h2] at hcu hcv hx1v
        simp only [↓reduceIte] at hcu hcv
        omega
      · subst h1
        simp only [↓reduceIte, h2] at hcu hcv
        omega
      · subst h2
        simp only [↓reduceIte, h1] at hcu hcv
        omega
      · simp only [h1, h2, ↓reduceIte] at hcu hcv
        omega
  unfold oddNonZeroCount
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and, hparity]

private theorem fockOcc_unpaired_quad_le {n ℓ R : ℕ} {y x₁ x₂ : BitString n}
    (hy : y ≠ 0) (hne1 : x₁ ≠ x₂) (hne2 : x₁ ≠ x₂ + y)
    {u : Sym (BitString n) ℓ} (hu : IsCondensate n ℓ R u)
    (h1 : x₁ + y ∈ u) (h2 : x₂ + y ∈ u) :
    ((fockOcc u x₁ + 1) * fockOcc u (x₁ + y)) * ((fockOcc u x₂ + 1) * fockOcc u (x₂ + y)) ≤
      ℓ * (R + 1) ^ 4 := by
  have h12y : x₁ + y ≠ x₂ := fun h => hne2 (by simpa using congrArg (· + y) h)
  have h1y2y : x₁ + y ≠ x₂ + y := fun h => hne1 (by simpa using congrArg (· + y) h)
  have hocc_nz (z : BitString n) (hz : z ≠ 0) : fockOcc u z ≤ R :=
    (Finset.single_le_sum (f := fockOcc u) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hz, mem_univ z⟩)).trans ((sum_nonZero_fockOcc n ℓ u).le.trans hu)
  have h0_plus_one (z : BitString n) (hz : z ≠ 0) (hzu : z ∈ u) : fockOcc u 0 + 1 ≤ ℓ := by
    have hz1 : 1 ≤ fockOcc u z := fockOcc_pos_iff_mem.mpr hzu
    have hle : fockOcc u 0 + fockOcc u z ≤ ∑ x : BitString n, fockOcc u x := by
      rw [← Finset.sum_pair hz.symm]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [sum_fockOcc] at hle; omega
  have hbound_a (a b c d : ℕ) (ha : a ≤ ℓ) (hb : b ≤ R + 1) (hc : c ≤ R + 1) (hd : d ≤ R + 1) :
      a * b * (c * d) ≤ ℓ * (R + 1) ^ 4 := by
    have h1' : b * (c * d) ≤ (R + 1) ^ 3 :=
      (Nat.mul_le_mul hb (Nat.mul_le_mul hc hd)).trans_eq (by ring)
    have h2' : (R + 1) ^ 3 ≤ (R + 1) ^ 4 :=
      Nat.pow_le_pow_right (Nat.succ_pos R) (by norm_num)
    calc a * b * (c * d) = a * (b * (c * d)) := by ring
      _ ≤ ℓ * (R + 1) ^ 4 := Nat.mul_le_mul ha (h1'.trans h2')
  by_cases h01 : x₁ = 0
  · have h1y0 : x₁ + y ≠ 0 := by rw [h01, zero_add]; exact hy
    have h20 : x₂ ≠ 0 := by rw [h01] at hne1; exact hne1.symm
    have h2y0 : x₂ + y ≠ 0 := by rw [h01] at hne2; exact hne2.symm
    exact hbound_a _ _ _ _ (h01 ▸ h0_plus_one (x₁ + y) h1y0 h1)
      ((hocc_nz _ h1y0).trans (Nat.le_succ R))
      (Nat.add_le_add_right (hocc_nz _ h20) 1) ((hocc_nz _ h2y0).trans (Nat.le_succ R))
  · by_cases h02 : x₁ + y = 0
    · have h20 : x₂ ≠ 0 := by rw [h02] at h12y; exact h12y.symm
      have h2y0 : x₂ + y ≠ 0 := by rw [h02] at h1y2y; exact h1y2y.symm
      rw [mul_comm (fockOcc u x₁ + 1)]
      exact hbound_a _ _ _ _ (fockOcc_le u _) (Nat.add_le_add_right (hocc_nz _ h01) 1)
        (Nat.add_le_add_right (hocc_nz _ h20) 1) ((hocc_nz _ h2y0).trans (Nat.le_succ R))
    · by_cases h03 : x₂ = 0
      · have h2y0 : x₂ + y ≠ 0 := by rw [h03, zero_add]; exact hy
        rw [mul_comm ((fockOcc u x₁ + 1) * fockOcc u (x₁ + y))]
        exact hbound_a _ _ _ _ (h03 ▸ h0_plus_one (x₂ + y) h2y0 h2)
          ((hocc_nz _ h2y0).trans (Nat.le_succ R))
          (Nat.add_le_add_right (hocc_nz _ h01) 1) ((hocc_nz _ h02).trans (Nat.le_succ R))
      · rw [mul_comm ((fockOcc u x₁ + 1) * fockOcc u (x₁ + y)),
          mul_comm (fockOcc u x₂ + 1)]
        exact hbound_a _ _ _ _ (fockOcc_le u _) (Nat.add_le_add_right (hocc_nz _ h03) 1)
          (Nat.add_le_add_right (hocc_nz _ h01) 1) ((hocc_nz _ h02).trans (Nat.le_succ R))

private theorem sum_norm_mul_row_le {α : Type*} [Fintype α] (A B : Matrix α α ℂ) (u : α) :
    ∑ w : α, ‖(A * B) u w‖ ≤ ∑ v : α, ‖A u v‖ * ∑ w : α, ‖B v w‖ := by
  calc ∑ w : α, ‖∑ v, A u v * B v w‖
      ≤ ∑ w : α, ∑ v, ‖A u v‖ * ‖B v w‖ := by
        refine Finset.sum_le_sum fun w _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
        rw [norm_mul]
    _ = ∑ v : α, ‖A u v‖ * ∑ w : α, ‖B v w‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum ..).symm

private theorem sum_norm_unpaired_doubleHop_row_le {n ℓ R : ℕ} {y x₁ x₂ : BitString n}
    (hy : y ≠ 0) (hne1 : x₁ ≠ x₂) (hne2 : x₁ ≠ x₂ + y)
    {u : Sym (BitString n) ℓ} (hu : IsCondensate n ℓ R u) :
    ∑ w : Sym (BitString n) ℓ, ‖(hopOp ℓ (x₁ + y) x₁ * hopOp ℓ (x₂ + y) x₂) u w‖ ≤
      if x₁ + y ∈ u ∧ x₂ + y ∈ u then Real.sqrt (ℓ : ℝ) * ((R + 1 : ℕ) : ℝ) ^ 2 else 0 := by
  have h1ne : x₁ + y ≠ x₁ := fun h => hy (by
    have h' := congrArg (x₁ + ·) h
    simpa [add_left_comm] using h')
  have h2ne : x₂ + y ≠ x₂ := fun h => hy (by
    have h' := congrArg (x₂ + ·) h
    simpa [add_left_comm] using h')
  have h12y : x₁ + y ≠ x₂ := fun h => hne2 (by simpa using congrArg (· + y) h)
  have h1y2y : x₁ + y ≠ x₂ + y := fun h => hne1 (by simpa using congrArg (· + y) h)
  refine (sum_norm_mul_row_le (hopOp ℓ (x₁ + y) x₁) (hopOp ℓ (x₂ + y) x₂) u).trans ?_
  have hrow_v (v : Sym (BitString n) ℓ)
      (hv : x₁ + y ∈ u ∧ (v : Multiset (BitString n)) = x₁ ::ₘ ((u : Multiset _).erase (x₁ + y))) :
      ∑ w : Sym (BitString n) ℓ, ‖hopOp ℓ (x₂ + y) x₂ v w‖ ≤
        if x₂ + y ∈ u then
          Real.sqrt (((fockOcc u x₂ + 1) * fockOcc u (x₂ + y) : ℕ) : ℝ)
        else 0 := by
    have hv_occ (z : BitString n) (hz1 : z ≠ x₁) (hz2 : z ≠ x₁ + y) :
        fockOcc v z = fockOcc u z := by
      simp [fockOcc, hv.2, Multiset.count_erase_of_ne hz2, hz1]
    have hv_x2 : fockOcc v x₂ = fockOcc u x₂ := hv_occ x₂ hne1.symm h12y.symm
    have hv_x2y : fockOcc v (x₂ + y) = fockOcc u (x₂ + y) := hv_occ (x₂ + y) hne2.symm h1y2y.symm
    by_cases h2u : x₂ + y ∈ u
    · rw [ite_eq_left h2u]
      simpa using sum_norm_hopOp_row_le h2ne v (fun _ => True)
        (B := Real.sqrt (((fockOcc u x₂ + 1) * fockOcc u (x₂ + y) : ℕ) : ℝ)) (by positivity)
        fun _ _ _ _ => by rw [hv_x2, hv_x2y]
    · rw [ite_eq_right h2u]
      have h2v : x₂ + y ∉ v := by
        rw [← fockOcc_eq_zero_iff_notMem, hv_x2y, fockOcc_eq_zero_iff_notMem]
        exact h2u
      simpa using sum_norm_hopOp_row_le h2ne v (fun _ => True) (B := 0) le_rfl
        fun _ _ hmem _ => (h2v hmem).elim
  have hcond_of_nz (v : Sym (BitString n) ℓ) (hnz : hopOp ℓ (x₁ + y) x₁ u v ≠ 0) :
      x₁ + y ∈ u ∧ (v : Multiset (BitString n)) = x₁ ::ₘ ((u : Multiset _).erase (x₁ + y)) := by
    have hnz' : hopOp ℓ x₁ (x₁ + y) v u ≠ 0 := fun h0 =>
      hnz (by rw [← norm_eq_zero, norm_hopOp_symm, h0, norm_zero])
    rw [hopOp_apply] at hnz'
    by_contra hc
    rw [ite_eq_right hc] at hnz'
    exact hnz' rfl
  by_cases hboth : x₁ + y ∈ u ∧ x₂ + y ∈ u
  · rw [ite_eq_left hboth]
    have hv_bound (v : Sym (BitString n) ℓ) :
        ‖hopOp ℓ (x₁ + y) x₁ u v‖ * ∑ w, ‖hopOp ℓ (x₂ + y) x₂ v w‖ ≤
          ‖hopOp ℓ (x₁ + y) x₁ u v‖ *
            Real.sqrt (((fockOcc u x₂ + 1) * fockOcc u (x₂ + y) : ℕ) : ℝ) := by
      by_cases hnz : hopOp ℓ (x₁ + y) x₁ u v = 0
      · simp [hnz]
      · have hv' := hrow_v v (hcond_of_nz v hnz)
        rw [ite_eq_left hboth.2] at hv'
        exact mul_le_mul_of_nonneg_left hv' (norm_nonneg _)
    calc ∑ v : Sym (BitString n) ℓ, ‖hopOp ℓ (x₁ + y) x₁ u v‖ * ∑ w, ‖hopOp ℓ (x₂ + y) x₂ v w‖
        ≤ (∑ v : Sym (BitString n) ℓ, ‖hopOp ℓ (x₁ + y) x₁ u v‖) *
            Real.sqrt (((fockOcc u x₂ + 1) * fockOcc u (x₂ + y) : ℕ) : ℝ) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun v _ => hv_bound v
      _ ≤ Real.sqrt (((fockOcc u x₁ + 1) * fockOcc u (x₁ + y) : ℕ) : ℝ) *
            Real.sqrt (((fockOcc u x₂ + 1) * fockOcc u (x₂ + y) : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          simpa using sum_norm_hopOp_row_le h1ne u (fun _ => True)
            (B := Real.sqrt (((fockOcc u x₁ + 1) * fockOcc u (x₁ + y) : ℕ) : ℝ)) (by positivity)
            fun _ _ _ _ => le_rfl
      _ ≤ Real.sqrt (ℓ : ℝ) * ((R + 1 : ℕ) : ℝ) ^ 2 := by
          have hprod_le := fockOcc_unpaired_quad_le hy hne1 hne2 hu hboth.1 hboth.2
          rw [← Real.sqrt_mul (Nat.cast_nonneg _),
            show Real.sqrt (ℓ : ℝ) * ((R + 1 : ℕ) : ℝ) ^ 2 =
              Real.sqrt ((ℓ : ℝ) * ((R + 1 : ℕ) : ℝ) ^ 4) by
                rw [Real.sqrt_mul (Nat.cast_nonneg _),
                  show ((R + 1 : ℕ) : ℝ) ^ 4 = (((R + 1 : ℕ) : ℝ) ^ 2) ^ 2 by ring,
                  Real.sqrt_sq (by positivity)]]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hprod_le)
  · rw [ite_eq_right hboth]
    refine (Finset.sum_eq_zero fun v _ => ?_).le
    by_cases h1u : x₁ + y ∈ u
    · have h2u : x₂ + y ∉ u := fun h2 => hboth ⟨h1u, h2⟩
      by_cases hnz : hopOp ℓ (x₁ + y) x₁ u v = 0
      · simp [hnz]
      · have hv0 := hrow_v v (hcond_of_nz v hnz)
        rw [ite_eq_right h2u] at hv0
        rw [le_antisymm hv0 (Finset.sum_nonneg fun _ _ => norm_nonneg _), mul_zero]
    · have h0 : hopOp ℓ (x₁ + y) x₁ u v = 0 := by
        rw [← norm_eq_zero, norm_hopOp_symm, hopOp_apply,
          ite_eq_right (fun hc => h1u hc.1), norm_zero]
      simp [h0]

private theorem normBound_parityOffPart_singleHop_sq {n ℓ R : ℕ} (hℓ : 0 < ℓ) {y : BitString n}
    (hy : y ≠ 0) :
    NormBound
      (parityOffPart n ℓ (conProj n ℓ R * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ R))
      (((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ)) := by
  set W := conProj n ℓ R * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ R
  set V := parityOffPart n ℓ W
  have hWh : W.IsHermitian := by
    have h := (posSemidef_singleHop_sq n ℓ y).mul_mul_conjTranspose_same (conProj n ℓ R)
    rw [(conProj_isHermitian n ℓ R).eq] at h
    exact h.isHermitian
  refine normBound_of_hermitian_rowSum_le (parityOffPart_isHermitian hWh)
    (by positivity) fun u => ?_
  by_cases hu : IsCondensate n ℓ R u
  · have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
    let pairs := (univ : Finset (BitString n × BitString n)).filter
      fun p => p.1 ≠ p.2 ∧ p.1 ≠ p.2 + y
    have hentry (w : Sym (BitString n) ℓ) :
        ‖V u w‖ ≤
          (ℓ : ℝ)⁻¹ * ∑ p ∈ pairs, ‖(hopOp ℓ (p.1 + y) p.1 * hopOp ℓ (p.2 + y) p.2) u w‖ := by
      simp only [V, W, parityOffPart, Matrix.of_apply, conProj, diagonal_mul, mul_diagonal,
        hu, ↓reduceIte, one_mul]
      by_cases hne : oddNonZeroCount n ℓ u ≠ oddNonZeroCount n ℓ w
      · rw [ite_eq_left hne]
        by_cases hw : IsCondensate n ℓ R w
        · rw [ite_eq_left hw, mul_one, singleHop_eq_sum, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hℓpos.le,
            Matrix.sum_mul, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsum_eq :
              (∑ x₁ : BitString n, hopOp ℓ (x₁ + y) x₁ *
                ∑ x₂ : BitString n, hopOp ℓ (x₂ + y) x₂) u w =
              ∑ p ∈ pairs, (hopOp ℓ (p.1 + y) p.1 * hopOp ℓ (p.2 + y) p.2) u w := by
            simp_rw [Matrix.mul_sum, Matrix.sum_apply, ← Finset.sum_product']
            refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_).symm
            have hpair : p.1 = p.2 ∨ p.1 = p.2 + y := by
              by_contra hnot
              push Not at hnot
              exact hp (mem_filter.mpr ⟨mem_univ p, hnot⟩)
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero fun v _ => ?_
            by_cases h1 : hopOp ℓ (p.1 + y) p.1 u v = 0
            · simp [h1]
            · by_cases h2 : hopOp ℓ (p.2 + y) p.2 v w = 0
              · simp [h2]
              · exact (hne (oddNonZeroCount_eq_of_paired_double_hop hpair h1 h2)).elim
          rw [hsum_eq]
          exact norm_sum_le _ _
        · rw [ite_eq_right hw, mul_zero, norm_zero]; positivity
      · rw [ite_eq_right hne, norm_zero]; positivity
    let suppU := (univ : Finset (BitString n)).filter fun x => x ∈ u
    have hcard_supp : suppU.card ≤ R + 1 := card_support_condensate_le hu
    let activePairs := (univ : Finset (BitString n × BitString n)).filter
      fun p => p.1 + y ∈ u ∧ p.2 + y ∈ u
    have hcard_active : activePairs.card ≤ (R + 1) ^ 2 := by
      have hbij : activePairs.card = (suppU ×ˢ suppU).card :=
        Finset.card_bij (fun p _ => (p.1 + y, p.2 + y))
          (fun p hp => by
            simp only [activePairs, suppU, mem_filter, mem_univ, true_and, mem_product] at hp ⊢
            exact hp)
          (fun p₁ _ p₂ _ h => Prod.ext
            (by simpa using congrArg (fun q => q.1 + y) h)
            (by simpa using congrArg (fun q => q.2 + y) h))
          (fun q hq => ⟨(q.1 + y, q.2 + y), by
            simp only [activePairs, suppU, mem_filter, mem_univ, true_and, mem_product] at hq ⊢
            simpa using hq, by simp⟩)
      rw [hbij, Finset.card_product, ← sq]
      exact Nat.pow_le_pow_left hcard_supp 2
    calc ∑ w : Sym (BitString n) ℓ, ‖V u w‖
        ≤ (ℓ : ℝ)⁻¹ * ∑ p ∈ pairs,
            ∑ w : Sym (BitString n) ℓ, ‖(hopOp ℓ (p.1 + y) p.1 * hopOp ℓ (p.2 + y) p.2) u w‖ := by
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_le_sum fun w _ => hentry w
      _ ≤ (ℓ : ℝ)⁻¹ * ∑ p ∈ pairs,
            (if p.1 + y ∈ u ∧ p.2 + y ∈ u then
              Real.sqrt (ℓ : ℝ) * ((R + 1 : ℕ) : ℝ) ^ 2
            else 0) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by positivity)
          have ⟨h1, h2⟩ := (mem_filter.mp hp).2
          exact sum_norm_unpaired_doubleHop_row_le hy h1 h2 hu
      _ ≤ (ℓ : ℝ)⁻¹ * ∑ p ∈ activePairs, (Real.sqrt (ℓ : ℝ) * ((R + 1 : ℕ) : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp => mem_filter.mpr ⟨mem_univ p, (mem_filter.mp hp).2⟩)
            (fun _ _ _ => by positivity)
      _ ≤ (ℓ : ℝ)⁻¹ * (((R + 1 : ℕ) : ℝ) ^ 2 * (Real.sqrt (ℓ : ℝ) * ((R + 1 : ℕ) : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (by exact_mod_cast hcard_active) (by positivity)) (by positivity)
      _ = ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ) := by
          have hs : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr hℓpos
          rw [eq_div_iff hs.ne']
          have h1 : (ℓ : ℝ)⁻¹ * (((R + 1 : ℕ) : ℝ) ^ 2 *
              (Real.sqrt (ℓ : ℝ) * ((R + 1 : ℕ) : ℝ) ^ 2)) * Real.sqrt (ℓ : ℝ) =
              ((R + 1 : ℕ) : ℝ) ^ 4 * ((Real.sqrt (ℓ : ℝ) ^ 2) * (ℓ : ℝ)⁻¹) := by ring
          rw [h1, Real.sq_sqrt hℓpos.le, mul_inv_cancel₀ hℓpos.ne', mul_one]
  · have h0 : ∑ w : Sym (BitString n) ℓ, ‖V u w‖ = 0 :=
      Finset.sum_eq_zero fun w _ => by
        simp [V, W, parityOffPart, conProj, diagonal_mul, mul_diagonal, hu]
    rw [h0]; positivity

end ParityDecomposition

/-! ### Discrete Lie–Trotter Dyson bound (Lemma 11.2) and stars-and-bars (Lemma 11.3) -/

section TrotterDysonAndStars

private theorem abs_exp_neg_sub_one_sub_le {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - (1 - u)| ≤ u ^ 2 / 2 := by
  have hlo : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hhi : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
    let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
    have hderiv (t : ℝ) : HasDerivAt f (-1 + t + Real.exp (-t)) t := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + t) t := by
        have ha : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
        have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t :=
          ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
        exact ha.add hb
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t :=
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t _ => by rw [(hderiv t).deriv]; linarith [Real.add_one_le_exp (-t)])
    have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
    simp only [f, sub_zero, zero_pow two_ne_zero, zero_div, add_zero, neg_zero, Real.exp_zero,
      sub_self] at h0
    linarith
  rw [abs_of_nonneg (by linarith)]
  linarith

private theorem abs_eigenvalues_le_of_normBound {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.IsHermitian) {L : ℝ} (hL : NormBound M L) (i : α) :
    |hM.eigenvalues i| ≤ L := by
  let v : EuclideanSpace ℂ α := hM.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
  have hmul : M.toEuclideanLin v = (hM.eigenvalues i : ℂ) • v := by
    ext j
    have h := congrFun (hM.mulVec_eigenvectorBasis i) j
    simpa [v, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Complex.real_smul] using h
  have hb := hL v
  rw [hmul, norm_smul, hv_norm, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb

private theorem normBound_matExp_neg_one {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) {h : ℝ} (hh : 0 ≤ h) :
    NormBound (matExp ((-h) • M)) 1 := by
  rw [matExp_smul_eq_cfc hM.isHermitian (-h)]
  refine normBound_cfc_of_abs_le hM.isHermitian zero_le_one fun i => ?_
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  linarith [mul_nonneg hh (hM.eigenvalues_nonneg i)]

private theorem normBound_matExp_neg_sub_one_sub {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) {L h : ℝ} (hh : 0 ≤ h)
    (hML : NormBound M L) :
    NormBound (matExp ((-h) • M) - (1 - (h : ℂ) • M)) ((h * L) ^ 2 / 2) := by
  have hMh := hM.isHermitian
  have heq : matExp ((-h) • M) - (1 - (h : ℂ) • M) =
      cfc (fun x : ℝ => Real.exp (-h * x) - (1 - h * x)) M := by
    have hlin : (1 : Matrix α α ℂ) - (h : ℂ) • M = cfc (fun x : ℝ => 1 - h * x) M := by
      rw [cfc_sub (fun _ => (1 : ℝ)) (fun x => h * x) M
          (continuousOn_spectrum_matrix M _) (continuousOn_spectrum_matrix M _),
        cfc_const (1 : ℝ) M (ha := hMh.isSelfAdjoint), cfc_const_mul_id h M hMh.isSelfAdjoint]
      ext a b
      simp [Complex.real_smul]
    rw [matExp_smul_eq_cfc hMh (-h), hlin,
      ← cfc_sub (fun x => Real.exp (-h * x)) (fun x => 1 - h * x) M
        (continuousOn_spectrum_matrix M _) (continuousOn_spectrum_matrix M _)]
  rw [heq]
  refine normBound_cfc_of_abs_le hMh (by positivity) fun i => ?_
  have heig_nn : 0 ≤ hMh.eigenvalues i := hM.eigenvalues_nonneg i
  have heig_le : hMh.eigenvalues i ≤ L := by
    have := abs_eigenvalues_le_of_normBound hMh hML i
    rwa [abs_of_nonneg heig_nn] at this
  have h1 : |Real.exp (-h * hMh.eigenvalues i) - (1 - h * hMh.eigenvalues i)| ≤
      (h * hMh.eigenvalues i) ^ 2 / 2 := by
    simpa [neg_mul] using abs_exp_neg_sub_one_sub_le (mul_nonneg hh heig_nn)
  refine h1.trans ?_
  gcongr

private theorem pow_add_eq_sum_words {α : Type*} [Fintype α] [DecidableEq α]
    (P₀ P₁ : Matrix α α ℂ) :
    ∀ N : ℕ, (P₀ + P₁) ^ N =
      ∑ b : Fin N → Bool, (List.ofFn fun i : Fin N => if b i then P₁ else P₀).prod
  | 0 => by simp
  | N + 1 => by
    rw [pow_succ', pow_add_eq_sum_words P₀ P₁ N, Matrix.add_mul, Matrix.mul_sum, Matrix.mul_sum]
    have hsplit :
        ∑ b : Fin (N + 1) → Bool, (List.ofFn fun i : Fin (N + 1) => if b i then P₁ else P₀).prod =
        (∑ b : Fin N → Bool, P₀ * (List.ofFn fun i : Fin N => if b i then P₁ else P₀).prod) +
        (∑ b : Fin N → Bool, P₁ * (List.ofFn fun i : Fin N => if b i then P₁ else P₀).prod) := by
      have heq := (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (N + 1) => Bool)
        (fun pair => (List.ofFn fun i : Fin (N + 1) =>
          if Fin.cons (α := fun _ => Bool) pair.1 pair.2 i then P₁ else P₀).prod)
        (fun b => (List.ofFn fun i : Fin (N + 1) => if b i then P₁ else P₀).prod)
        fun _ => rfl).symm
      rw [heq, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      congr 1 <;>
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [List.ofFn_succ, List.prod_cons]
        simp
    exact hsplit.symm

private theorem card_boolFun_weight_eq_choose (N k : ℕ) :
    (univ.filter fun b : Fin N → Bool => (univ.filter fun i => b i = true).card = k).card =
      Nat.choose N k := by
  have hbij :
      (univ.filter fun b : Fin N → Bool => (univ.filter fun i => b i = true).card = k).card =
      ((univ : Finset (Fin N)).powersetCard k).card :=
    Finset.card_bij (fun b _ => univ.filter fun i => b i = true)
      (fun b hb => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_filter.mp hb).2⟩)
      (fun b₁ _ b₂ _ heq => funext fun i => by
        have hmem := Finset.ext_iff.mp heq i
        simp only [mem_filter, mem_univ, true_and] at hmem
        cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all)
      (fun s hs => ⟨fun i => decide (i ∈ s),
        mem_filter.mpr ⟨mem_univ _, by
          have : (univ.filter fun i => decide (i ∈ s) = true) = s := by ext i; simp
          rw [this]; exact (Finset.mem_powersetCard.mp hs).2⟩,
        by ext i; simp⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem normBound_trotter_step_diff {α : Type*} [Fintype α] [DecidableEq α]
    {A V : Matrix α α ℂ} (hA : A.PosSemidef) (hAV : (A + V).PosSemidef)
    {L_A B_V h κ : ℝ} (hBV : 0 ≤ B_V) (hh : 0 ≤ h) (hhκ : h ≤ κ)
    (hAL : NormBound A L_A) (hVB : NormBound V B_V) :
    NormBound (matExp ((-h) • (A + V)) - matExp ((-h) • A) * (1 - (h : ℂ) • V))
      (((L_A + B_V) ^ 2 / 2 + L_A * B_V + L_A ^ 2 / 2 * (1 + κ * B_V)) * h ^ 2) := by
  have hR1 := normBound_matExp_neg_sub_one_sub hAV hh (hAL.add hVB)
  have hR2 := normBound_matExp_neg_sub_one_sub hA hh hAL
  have h1hV : NormBound (1 - (h : ℂ) • V) (1 + κ * B_V) := by
    have hsm : NormBound (-((h : ℂ) • V)) (h * B_V) := by
      intro φ
      rw [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, norm_neg, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hh, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hVB φ) hh
    have h1_nb : NormBound (1 : Matrix α α ℂ) 1 := fun φ => by simp
    have hb : NormBound ((1 : Matrix α α ℂ) + (-((h : ℂ) • V))) (1 + h * B_V) := h1_nb.add hsm
    rw [← sub_eq_add_neg] at hb
    exact hb.mono (by nlinarith)
  have hAV_term : NormBound ((h : ℂ) • ((h : ℂ) • (A * V))) (L_A * B_V * h ^ 2) := by
    intro φ
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, norm_smul, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg hh]
    have hprod := (hAL.mul hVB) φ
    have hnn : 0 ≤ h * h := mul_nonneg hh hh
    calc h * (h * ‖(A * V).toEuclideanLin φ‖)
        = (h * h) * ‖(A * V).toEuclideanLin φ‖ := by ring
      _ ≤ (h * h) * (L_A * B_V * ‖φ‖) := mul_le_mul_of_nonneg_left hprod hnn
      _ = L_A * B_V * h ^ 2 * ‖φ‖ := by ring
  set R1 := matExp ((-h) • (A + V)) - (1 - (h : ℂ) • (A + V))
  set R2 := matExp ((-h) • A) - (1 - (h : ℂ) • A)
  have hsplit : matExp ((-h) • (A + V)) - matExp ((-h) • A) * (1 - (h : ℂ) • V) =
      R1 + (-((h : ℂ) • ((h : ℂ) • (A * V))) + -(R2 * (1 - (h : ℂ) • V))) := by
    have hE1 : matExp ((-h) • (A + V)) = (1 - (h : ℂ) • (A + V)) + R1 := by simp [R1]
    have hE2 : matExp ((-h) • A) = (1 - (h : ℂ) • A) + R2 := by simp [R2]
    rw [hE1, hE2]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      smul_add, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
    abel
  rw [hsplit]
  refine (hR1.add (hAV_term.neg.add (hR2.mul h1hV).neg)).mono ?_
  ring_nf; linarith

private theorem trotter_word_shift_qeProj {n ℓ : ℕ}
    {P₀ P₁ : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ}
    (hP0 : ∀ m : ℕ, P₀ * qeProj n ℓ m = qeProj n ℓ m * P₀ * qeProj n ℓ m)
    (hP1 : ∀ m : ℕ, P₁ * qeProj n ℓ m = qeProj n ℓ (m + 4) * P₁ * qeProj n ℓ m) :
    ∀ (L : List Bool) (m : ℕ),
      (L.map fun c => if c then P₁ else P₀).prod * qeProj n ℓ m =
        qeProj n ℓ (m + 4 * L.count true) *
          (L.map fun c => if c then P₁ else P₀).prod * qeProj n ℓ m
  | [], m => by simp [qeProj_mul_qeProj]
  | c :: tl, m => by
    have ih := trotter_word_shift_qeProj hP0 hP1 tl m
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih]
    cases c
    · have hcnt : (false :: tl).count true = tl.count true := by simp
      rw [hcnt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      calc P₀ * (qeProj n ℓ (m + 4 * tl.count true) *
            (tl.map fun c => if c then P₁ else P₀).prod * qeProj n ℓ m)
          = (P₀ * qeProj n ℓ (m + 4 * tl.count true)) *
              (tl.map fun c => if c then P₁ else P₀).prod * qeProj n ℓ m := by
            simp only [Matrix.mul_assoc]
        _ = qeProj n ℓ (m + 4 * tl.count true) * (P₀ * (qeProj n ℓ (m + 4 * tl.count true) *
              (tl.map fun c => if c then P₁ else P₀).prod * qeProj n ℓ m)) := by
            rw [hP0 (m + 4 * tl.count true)]; simp only [Matrix.mul_assoc]
        _ = qeProj n ℓ (m + 4 * tl.count true) *
              (P₀ * (tl.map fun c => if c then P₁ else P₀).prod) * qeProj n ℓ m := by
            rw [← ih]; simp only [Matrix.mul_assoc]
    · have hcnt : (true :: tl).count true = tl.count true + 1 := by simp
      rw [hcnt]
      simp only [↓reduceIte]
      calc P₁ * (qeProj n ℓ (m + 4 * tl.count true) *
            (tl.map fun c => if c then P₁ else P₀).prod * qeProj n ℓ m)
          = (P₁ * qeProj n ℓ (m + 4 * tl.count true)) *
              (tl.map fun c => if c then P₁ else P₀).prod * qeProj n ℓ m := by
            simp only [Matrix.mul_assoc]
        _ = qeProj n ℓ (m + 4 * (tl.count true + 1)) * (P₁ * (qeProj n ℓ (m + 4 * tl.count true) *
              (tl.map fun c => if c then P₁ else P₀).prod * qeProj n ℓ m)) := by
            rw [hP1 (m + 4 * tl.count true),
              show m + 4 * tl.count true + 4 = m + 4 * (tl.count true + 1) by omega]
            simp only [Matrix.mul_assoc]
        _ = qeProj n ℓ (m + 4 * (tl.count true + 1)) *
              (P₁ * (tl.map fun c => if c then P₁ else P₀).prod) * qeProj n ℓ m := by
            rw [← ih]; simp only [Matrix.mul_assoc]

/-- Tail sum bound over `Fin N → Bool` words of Hamming weight at least `k₀`. -/
private theorem sum_boolFun_weight_pow_le {N k₀ : ℕ} (hN : 1 ≤ N)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    ∑ b ∈ (univ : Finset (Fin N → Bool)).filter
        (fun b => k₀ ≤ (univ.filter fun i => b i = true).card),
      (α / (N : ℝ)) ^ (univ.filter fun i => b i = true).card ≤ 2 * α ^ k₀ := by
  let goodWords := (univ : Finset (Fin N → Bool)).filter
    fun b => k₀ ≤ (univ.filter fun i => b i = true).card
  have hfib := Finset.sum_fiberwise_of_maps_to (s := goodWords) (t := Finset.Icc k₀ N)
    (g := fun b : Fin N → Bool => (univ.filter fun i => b i = true).card)
    (f := fun b : Fin N → Bool => (α / (N : ℝ)) ^ (univ.filter fun i => b i = true).card)
    fun b hb => mem_Icc.mpr ⟨(mem_filter.mp hb).2, (Finset.card_filter_le _ _).trans_eq (by simp)⟩
  rw [← hfib]
  calc ∑ k ∈ Finset.Icc k₀ N,
          ∑ b ∈ goodWords.filter (fun b => (univ.filter fun i => b i = true).card = k),
            (α / (N : ℝ)) ^ (univ.filter fun i => b i = true).card
      ≤ ∑ k ∈ Finset.Icc k₀ N, α ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hconst : ∑ b ∈ goodWords.filter (fun b => (univ.filter fun i => b i = true).card = k),
            (α / (N : ℝ)) ^ (univ.filter fun i => b i = true).card =
            ((goodWords.filter (fun b => (univ.filter fun i => b i = true).card = k)).card : ℝ) *
              (α / (N : ℝ)) ^ k := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]
        rw [hconst]
        have hcard_le : (goodWords.filter (fun b =>
            (univ.filter fun i => b i = true).card = k)).card ≤ Nat.choose N k := by
          rw [← card_boolFun_weight_eq_choose N k]
          exact Finset.card_le_card fun b hb => mem_filter.mpr ⟨mem_univ b, (mem_filter.mp hb).2⟩
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hch : (Nat.choose N k : ℝ) ≤ (N : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow N k
        calc ((goodWords.filter _).card : ℝ) * (α / (N : ℝ)) ^ k
            ≤ (N : ℝ) ^ k * (α / (N : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard_le).trans hch) (by positivity)
          _ = ((N : ℝ) * (α / (N : ℝ))) ^ k := (mul_pow _ _ _).symm
          _ = α ^ k := by
              congr 1
              field_simp [hNpos.ne']
    _ ≤ 2 * α ^ k₀ := by
        rcases le_or_gt k₀ N with hle | hgt
        · have hshift : ∑ k ∈ Finset.Icc k₀ N, α ^ k =
              α ^ k₀ * ∑ j ∈ Finset.range (N - k₀ + 1), α ^ j := by
            rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Finset.mul_sum,
              show N + 1 - k₀ = N - k₀ + 1 by omega]
            exact Finset.sum_congr rfl fun j _ => pow_add α k₀ j
          rw [hshift]
          have hgeom : ∑ j ∈ Finset.range (N - k₀ + 1), α ^ j ≤ 2 := by
            calc ∑ j ∈ Finset.range (N - k₀ + 1), α ^ j
                ≤ ∑ j ∈ Finset.range (N - k₀ + 1), (1 / 2 : ℝ) ^ j :=
                  Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hα0 hα1 j
              _ ≤ 2 := by
                  have hg := geom_sum_mul (1 / 2 : ℝ) (N - k₀ + 1)
                  have hnn : 0 ≤ (1 / 2 : ℝ) ^ (N - k₀ + 1) := by positivity
                  linarith
          nlinarith [pow_nonneg hα0 k₀]
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
          positivity

private theorem normBound_trotter_word_sum {n ℓ o d N : ℕ} (hN : 1 ≤ N)
    {A V : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ}
    (hA : A.PosSemidef) (hA_comm : ∀ m : ℕ, Commute A (qeProj n ℓ m))
    (hV_shift : ∀ m : ℕ, V * qeProj n ℓ m = qeProj n ℓ (m + 4) * V * qeProj n ℓ m)
    {B_V κ : ℝ} (hBV : 0 ≤ B_V) (hκ : 0 ≤ κ) (hκB : κ * B_V ≤ 1 / 2)
    (hVB : NormBound V B_V) :
    NormBound
      (qeGeProj n ℓ (o + d) *
        (matExp ((-(κ / (N : ℝ))) • A) * (1 - ((κ / (N : ℝ) : ℝ) : ℂ) • V)) ^ N *
        qeProj n ℓ o)
      (2 * (κ * B_V) ^ ((d + 3) / 4)) := by
  set h : ℝ := κ / (N : ℝ)
  have hh : 0 ≤ h := by positivity
  set P₀ := matExp ((-h) • A)
  set P₁ := -((h : ℂ) • (matExp ((-h) • A) * V))
  have hP0_norm : NormBound P₀ 1 := normBound_matExp_neg_one hA hh
  have hP1_norm : NormBound P₁ (h * B_V) := by
    intro φ
    rw [show P₁ = -((h : ℂ) • (P₀ * V)) from rfl, map_neg, map_smul, LinearMap.neg_apply,
      LinearMap.smul_apply, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hh]
    have hb := (hP0_norm.mul hVB) φ
    rw [one_mul] at hb
    calc h * ‖(P₀ * V).toEuclideanLin φ‖ ≤ h * (B_V * ‖φ‖) := mul_le_mul_of_nonneg_left hb hh
      _ = h * B_V * ‖φ‖ := by ring
  have hP0_shift (m : ℕ) : P₀ * qeProj n ℓ m = qeProj n ℓ m * P₀ * qeProj n ℓ m := by
    have hc : Commute P₀ (qeProj n ℓ m) := by
      rw [show P₀ = cfc (fun x => Real.exp (-h * x)) A from matExp_smul_eq_cfc hA.isHermitian (-h)]
      exact commute_cfc_of_commute hA.isHermitian (hA_comm m) _
    calc P₀ * qeProj n ℓ m = P₀ * (qeProj n ℓ m * qeProj n ℓ m) := by
          rw [qeProj_mul_qeProj, min_self]
      _ = (P₀ * qeProj n ℓ m) * qeProj n ℓ m := (Matrix.mul_assoc ..).symm
      _ = qeProj n ℓ m * P₀ * qeProj n ℓ m := by rw [hc.eq]
  have hP1_shift (m : ℕ) : P₁ * qeProj n ℓ m = qeProj n ℓ (m + 4) * P₁ * qeProj n ℓ m := by
    simp only [P₁, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
    congr 2
    calc P₀ * (V * qeProj n ℓ m)
        = (P₀ * qeProj n ℓ (m + 4)) * V * qeProj n ℓ m := by
          rw [hV_shift m]; simp only [Matrix.mul_assoc]
      _ = qeProj n ℓ (m + 4) * (P₀ * (qeProj n ℓ (m + 4) * V * qeProj n ℓ m)) := by
          rw [hP0_shift (m + 4)]; simp only [Matrix.mul_assoc]
      _ = qeProj n ℓ (m + 4) * (P₀ * (V * qeProj n ℓ m)) := by rw [← hV_shift m]
  have hword_norm : ∀ (L : List Bool),
      NormBound (L.map fun c => if c then P₁ else P₀).prod ((h * B_V) ^ L.count true) := by
    intro L
    induction L with
    | nil => intro φ; simp
    | cons c tl ih =>
      rw [List.map_cons, List.prod_cons, List.count_cons]
      cases c
      · simpa using hP0_norm.mul ih
      · simp only [beq_self_eq_true, ↓reduceIte, pow_succ']; exact hP1_norm.mul ih
  have hSN : matExp ((-h) • A) * (1 - (h : ℂ) • V) = P₀ + P₁ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, sub_eq_add_neg]
  rw [hSN, pow_add_eq_sum_words P₀ P₁ N, Matrix.mul_sum, Matrix.sum_mul]
  let goodWords := (univ : Finset (Fin N → Bool)).filter
    fun b => (d + 3) / 4 ≤ (univ.filter fun i => b i = true).card
  have hdrop :
      ∑ b : Fin N → Bool,
        qeGeProj n ℓ (o + d) * (List.ofFn fun i : Fin N => if b i then P₁ else P₀).prod *
          qeProj n ℓ o =
      ∑ b ∈ goodWords,
        qeGeProj n ℓ (o + d) * (List.ofFn fun i : Fin N => if b i then P₁ else P₀).prod *
          qeProj n ℓ o := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb => ?_).symm
    have hlt : (univ.filter fun i => b i = true).card < (d + 3) / 4 := by
      simp only [mem_filter, mem_univ, true_and, not_le] at hb; exact hb
    have hcnt : (List.ofFn b).count true = (univ.filter fun i => b i = true).card :=
      List.count_ofFn b true
    have hmap : (List.ofFn fun i : Fin N => if b i then P₁ else P₀) =
        (List.ofFn b).map fun c => if c then P₁ else P₀ := List.ext_getElem (by simp) (by simp)
    rw [hmap, Matrix.mul_assoc, trotter_word_shift_qeProj hP0_shift hP1_shift (List.ofFn b) o,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      qeGeProj_mul_qeProj_eq_zero n ℓ (o₁ := o + d) (o₂ := o + 4 * (List.ofFn b).count true)
        (by omega),
      Matrix.zero_mul, Matrix.zero_mul]
  rw [hdrop]
  have hsum_nb := normBound_sum_smul goodWords (fun _ => (1 : ℂ))
    (fun b => qeGeProj n ℓ (o + d) *
      (List.ofFn fun i : Fin N => if b i then P₁ else P₀).prod * qeProj n ℓ o)
    (fun b => (h * B_V) ^ (univ.filter fun i => b i = true).card)
    fun b _ => by
      have hmap : (List.ofFn fun i : Fin N => if b i then P₁ else P₀) =
          (List.ofFn b).map fun c => if c then P₁ else P₀ := List.ext_getElem (by simp) (by simp)
      rw [hmap]
      have hb := ((normBound_qeGeProj n ℓ (o + d)).mul (hword_norm (List.ofFn b))).mul
        (normBound_qeProj n ℓ o)
      simpa only [one_mul, mul_one, List.count_ofFn] using hb
  simp only [one_smul, norm_one, one_mul] at hsum_nb
  refine hsum_nb.mono ?_
  have hdiv : h * B_V = (κ * B_V) / (N : ℝ) := by simp only [h]; ring
  simp_rw [hdiv]
  exact sum_boolFun_weight_pow_le hN (mul_nonneg hκ hBV) hκB

private theorem normBound_pow_sub_pow_of_step {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hA : NormBound A 1) (hB : NormBound B M) (hAB : NormBound (A - B) δ) :
    ∀ k : ℕ, NormBound (A ^ k - B ^ k) ((k : ℝ) * δ * M ^ k)
  | 0 => by simp [normBound_zero]
  | k + 1 => by
    have ih := normBound_pow_sub_pow_of_step hM hδ hA hB hAB k
    have hBk : NormBound (B ^ k) (M ^ k) := by
      clear ih
      induction k with
      | zero => intro ψ; simp
      | succ m ihm => rw [pow_succ', pow_succ']; exact hB.mul ihm
    have hsp : A ^ (k + 1) - B ^ (k + 1) = A * (A ^ k - B ^ k) + (A - B) * B ^ k := by
      rw [pow_succ', pow_succ', Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsp]
    refine ((hA.mul ih).add (hAB.mul hBk)).mono ?_
    have hle : M ^ k ≤ M ^ (k + 1) := pow_le_pow_right₀ hM (Nat.le_succ k)
    cast_nlinarith [mul_nonneg (Nat.cast_nonneg k) hδ]

private theorem normBound_qeGe_matExp_qe {n ℓ o d : ℕ}
    {A V : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ}
    (hA : A.PosSemidef) (hAV : (A + V).PosSemidef)
    (hA_comm : ∀ m : ℕ, Commute A (qeProj n ℓ m))
    (hV_shift : ∀ m : ℕ, V * qeProj n ℓ m = qeProj n ℓ (m + 4) * V * qeProj n ℓ m)
    {L_A B_V κ : ℝ} (hLA : 0 ≤ L_A) (hBV : 0 ≤ B_V) (hκ : 0 ≤ κ) (hκB : κ * B_V ≤ 1 / 2)
    (hAL : NormBound A L_A) (hVB : NormBound V B_V) :
    NormBound (qeGeProj n ℓ (o + d) * matExp ((-κ) • (A + V)) * qeProj n ℓ o)
      (2 * (κ * B_V) ^ ((d + 3) / 4)) := by
  intro φ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set C₀ : ℝ := (L_A + B_V) ^ 2 / 2 + L_A * B_V + L_A ^ 2 / 2 * (1 + κ * B_V)
  have hC₀ : 0 ≤ C₀ := by positivity
  let N : ℕ := max 1 (Nat.ceil (2 * C₀ * κ ^ 2 * (‖φ‖ + 1) / ε))
  have hN1 : 1 ≤ N := le_max_left _ _
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  set h : ℝ := κ / (N : ℝ)
  have hh : 0 ≤ h := by positivity
  have hhκ : h ≤ κ := div_le_self hκ (by exact_mod_cast hN1)
  set Eh := matExp ((-h) • (A + V))
  set SN := matExp ((-h) • A) * (1 - (h : ℂ) • V)
  have hEh_pow : Eh ^ N = matExp ((-κ) • (A + V)) := by
    rw [show Eh = cfc (fun x => Real.exp (-h * x)) (A + V) from
        matExp_smul_eq_cfc hAV.isHermitian (-h),
      ← cfc_pow (fun x => Real.exp (-h * x)) N (A + V)
        (continuousOn_spectrum_matrix (A + V) _) (ha := hAV.isHermitian.isSelfAdjoint),
      matExp_smul_eq_cfc hAV.isHermitian (-κ)]
    refine cfc_congr fun x _ => ?_
    rw [← Real.exp_natCast_mul]
    congr 1; simp only [h]; field_simp [hNpos.ne']
  have hEh_nb : NormBound Eh 1 := normBound_matExp_neg_one hAV hh
  have hSN_nb : NormBound SN (1 + h * B_V) := by
    have hA_nb : NormBound (matExp ((-h) • A)) 1 := normBound_matExp_neg_one hA hh
    have hV_nb : NormBound (1 - (h : ℂ) • V) (1 + h * B_V) := by
      have hsm : NormBound (-((h : ℂ) • V)) (h * B_V) := fun ψ => by
        rw [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, norm_neg, norm_smul,
          Complex.norm_real, Real.norm_of_nonneg hh, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hVB ψ) hh
      simpa only [sub_eq_add_neg] using
        (show NormBound (1 : Matrix _ _ ℂ) 1 from fun ψ => by simp).add hsm
    simpa only [one_mul] using hA_nb.mul hV_nb
  have hstep_diff := normBound_trotter_step_diff hA hAV hBV hh hhκ hAL hVB
  have hpow_diff : NormBound (Eh ^ N - SN ^ N) ((N : ℝ) * (C₀ * h ^ 2) * (1 + h * B_V) ^ N) :=
    normBound_pow_sub_pow_of_step (by linarith [mul_nonneg hh hBV]) (by positivity)
      hEh_nb hSN_nb hstep_diff N
  have h1hb_le : (1 + h * B_V) ^ N ≤ 2 := by
    calc (1 + h * B_V) ^ N
        ≤ (Real.exp (h * B_V)) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * B_V)]) N
      _ = Real.exp ((N : ℝ) * (h * B_V)) := (Real.exp_natCast_mul N (h * B_V)).symm
      _ = Real.exp (κ * B_V) := by congr 1; simp only [h]; field_simp [hNpos.ne']
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hκB
      _ ≤ 2 := by
          have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by
            rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
          rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
          linarith
  have hdiff_ε : NormBound (qeGeProj n ℓ (o + d) * (Eh ^ N - SN ^ N) * qeProj n ℓ o)
      (ε / (‖φ‖ + 1)) := by
    have hb := ((normBound_qeGeProj n ℓ (o + d)).mul hpow_diff).mul (normBound_qeProj n ℓ o)
    refine hb.mono ?_
    rw [one_mul, mul_one]
    have hN_ge : 2 * C₀ * κ ^ 2 * (‖φ‖ + 1) / ε ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    calc (N : ℝ) * (C₀ * h ^ 2) * (1 + h * B_V) ^ N
        ≤ (N : ℝ) * (C₀ * h ^ 2) * 2 := mul_le_mul_of_nonneg_left h1hb_le (by positivity)
      _ = 2 * C₀ * κ ^ 2 / (N : ℝ) := by simp only [h]; field_simp [hNpos.ne']
      _ ≤ ε / (‖φ‖ + 1) := by
          rw [div_le_div_iff₀ hNpos (by positivity)]
          have h1 := (div_le_iff₀ hε).mp hN_ge
          nlinarith
  have hword := normBound_trotter_word_sum hN1 hA hA_comm hV_shift hBV hκ hκB hVB (o := o) (d := d)
  have hsplit : qeGeProj n ℓ (o + d) * matExp ((-κ) • (A + V)) * qeProj n ℓ o =
      qeGeProj n ℓ (o + d) * (Eh ^ N - SN ^ N) * qeProj n ℓ o +
      qeGeProj n ℓ (o + d) * SN ^ N * qeProj n ℓ o := by
    rw [← hEh_pow, Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [hsplit]
  have htri := (hdiff_ε.add hword) φ
  have hε_le : ε / (‖φ‖ + 1) * ‖φ‖ ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg φ]
  linarith

/-- Intermediate step (after [HamoudiMagniez2023] and [BostanciHaferkampNirkheZhandry2026],
Lemma 11.3): recursive stars-and-bars progress bound for a product of `t ≥ 1` contractions across
an increasing projector chain `Π_0 ≤ Π_1 ≤ ⋯`. -/
theorem normBound_starsAndBars_progress {α : Type*} [Fintype α] [DecidableEq α]
    (P : ℕ → Matrix α α ℂ)
    (hP_mul : ∀ i j : ℕ, P i * P j = P (min i j))
    (hP_nb : ∀ i : ℕ, NormBound (P i) 1)
    (hPc_nb : ∀ i : ℕ, NormBound (1 - P i) 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (t : ℕ), 1 ≤ t →
      ∀ (A : Fin t → Matrix α α ℂ),
        (∀ i : Fin t, NormBound (A i) 1) →
        (∀ (i : Fin t) (a b : ℕ), NormBound ((1 - P (a + b)) * A i * P a) (ε ^ (b + 1))) →
        ∀ lam : ℕ,
          NormBound ((1 - P lam) * (List.ofFn A).prod * P 0)
            ((Nat.choose (t + lam) (t - 1) : ℝ) * ε ^ (lam + 1))
  | 0, ht, _, _, _, _ => (Nat.not_succ_le_zero 0 ht).elim
  | 1, _, A, _, hstep, lam => by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one,
      Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
    simpa only [zero_add] using hstep 0 0 lam
  | t + 2, _, A, hA, hstep, lam => by
    have ih := normBound_starsAndBars_progress P hP_mul hP_nb hPc_nb hε (t + 1) (Nat.succ_pos t)
      (fun i => A i.succ) (fun i => hA i.succ) (fun i a b => hstep i.succ a b)
    set P_tail := (List.ofFn fun i : Fin (t + 1) => A i.succ).prod
    have htele : (1 : Matrix α α ℂ) =
        P 0 + (∑ j ∈ Finset.range lam, P (j + 1) * (1 - P j)) + (1 - P lam) := by
      have hind : ∀ k : ℕ, P 0 + ∑ j ∈ Finset.range k, P (j + 1) * (1 - P j) = P k := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, ← add_assoc, ihk, Matrix.mul_sub, Matrix.mul_one,
            hP_mul (k + 1) k, min_eq_right (Nat.le_succ k)]
          abel
      rw [hind lam]; abel
    have hprod_eq : (List.ofFn A).prod = A 0 * P_tail := by
      rw [List.ofFn_succ, List.prod_cons]
    have hsplit : (1 - P lam) * (List.ofFn A).prod * P 0 =
        ((1 - P lam) * A 0 * P 0) * (P_tail * P 0) +
        (∑ j ∈ Finset.range lam,
          ((1 - P lam) * A 0 * P (j + 1)) * ((1 - P j) * P_tail * P 0)) +
        ((1 - P lam) * A 0) * ((1 - P lam) * P_tail * P 0) := by
      calc (1 - P lam) * (List.ofFn A).prod * P 0
          = (1 - P lam) * A 0 * 1 * P_tail * P 0 := by
            rw [hprod_eq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (1 - P lam) * A 0 *
              (P 0 + (∑ j ∈ Finset.range lam, P (j + 1) * (1 - P j)) + (1 - P lam)) *
              P_tail * P 0 := by rw [← htele]
        _ = _ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
              Matrix.mul_assoc]
    rw [hsplit]
    have hPtail_nb : NormBound P_tail 1 :=
      normBound_listProd_of_normBound_one _ fun M hM => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM; exact hA i.succ
    have hb0 : NormBound (((1 - P lam) * A 0 * P 0) * (P_tail * P 0)) (ε ^ (lam + 1)) := by
      have h1 : NormBound ((1 - P lam) * A 0 * P 0) (ε ^ (lam + 1)) := by
        simpa only [zero_add] using hstep 0 0 lam
      have h2 : NormBound (P_tail * P 0) 1 := by simpa only [one_mul] using hPtail_nb.mul (hP_nb 0)
      simpa only [mul_one] using h1.mul h2
    have hmid : NormBound
        (∑ j ∈ Finset.range lam,
          ((1 - P lam) * A 0 * P (j + 1)) * ((1 - P j) * P_tail * P 0))
        ((∑ j ∈ Finset.range lam, (Nat.choose (t + 1 + j) t : ℝ)) * ε ^ (lam + 1)) := by
      have hs := normBound_sum_smul (Finset.range lam) (fun _ => (1 : ℂ))
        (fun j => ((1 - P lam) * A 0 * P (j + 1)) * ((1 - P j) * P_tail * P 0))
        (fun j => (Nat.choose (t + 1 + j) t : ℝ) * ε ^ (lam + 1))
        fun j hj => by
          have hj_lt : j < lam := mem_range.mp hj
          have h1 : NormBound ((1 - P lam) * A 0 * P (j + 1)) (ε ^ (lam - (j + 1) + 1)) := by
            simpa only [show j + 1 + (lam - (j + 1)) = lam by omega] using
              hstep 0 (j + 1) (lam - (j + 1))
          have h2 := ih j
          rw [show t + 1 - 1 = t by omega] at h2
          refine (h1.mul h2).mono ?_
          rw [mul_left_comm, ← pow_add, show lam - (j + 1) + 1 + (j + 1) = lam + 1 by omega]
      simp only [one_smul, norm_one, one_mul, ← Finset.sum_mul] at hs
      exact hs
    have htop : NormBound (((1 - P lam) * A 0) * ((1 - P lam) * P_tail * P 0))
        ((Nat.choose (t + 1 + lam) t : ℝ) * ε ^ (lam + 1)) := by
      have h1 : NormBound ((1 - P lam) * A 0) 1 := by
        simpa only [one_mul] using (hPc_nb lam).mul (hA 0)
      have h2 := ih lam
      rw [show t + 1 - 1 = t by omega] at h2
      simpa only [one_mul] using h1.mul h2
    refine ((hb0.add hmid).add htop).mono ?_
    have hsum_ch : (1 : ℝ) + ∑ j ∈ Finset.range lam, (Nat.choose (t + 1 + j) t : ℝ) =
        (Nat.choose (t + lam + 1) (t + 1) : ℝ) := by
      have hnat := Nat.sum_range_add_choose lam t
      rw [Finset.sum_range_succ' (fun j => Nat.choose (j + t) t), zero_add, Nat.choose_self] at hnat
      have hcast : (∑ j ∈ Finset.range lam, (Nat.choose (j + 1 + t) t : ℝ)) + 1 =
          (Nat.choose (lam + t + 1) (t + 1) : ℝ) := by exact_mod_cast hnat
      have hidx : ∑ j ∈ Finset.range lam, (Nat.choose (t + 1 + j) t : ℝ) =
          ∑ j ∈ Finset.range lam, (Nat.choose (j + 1 + t) t : ℝ) :=
        Finset.sum_congr rfl fun j _ => by rw [show t + 1 + j = j + 1 + t by omega]
      rw [show t + lam + 1 = lam + t + 1 by omega]
      linarith
    have hpas : (Nat.choose (t + lam + 1) (t + 1) : ℝ) + (Nat.choose (t + 1 + lam) t : ℝ) =
        (Nat.choose (t + 2 + lam) (t + 1) : ℝ) := by
      have hnat := Nat.choose_succ_succ (t + lam + 1) t
      have heq1 : t + lam + 1 = t + 1 + lam := by omega
      have heq2 : t + lam + 1 + 1 = t + 2 + lam := by omega
      simp only [Nat.succ_eq_add_one] at hnat
      rw [heq2] at hnat
      have hcast : (Nat.choose (t + 2 + lam) (t + 1) : ℝ) =
          (Nat.choose (t + lam + 1) t : ℝ) + (Nat.choose (t + lam + 1) (t + 1) : ℝ) := by
        exact_mod_cast hnat
      rw [← heq1]; linarith
    have heq_sub : t + 2 - 1 = t + 1 := by omega
    rw [heq_sub]
    nlinarith [pow_nonneg hε (lam + 1)]

end TrotterDysonAndStars

/-! ### Single-query quasi-evenness, Theorem 11.1, and Flagship Theorem 7.1 -/

section QuasiEvenProgress

private theorem sum_inv_two_pow_choose_le :
    ∀ (d N : ℕ), ∑ j ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (j + 1) * (Nat.choose (j + d) j : ℝ) ≤
      (2 : ℝ) ^ d
  | 0, N => by
    simp only [add_zero, Nat.choose_self, Nat.cast_one, mul_one, pow_zero]
    have h1 : ∑ j ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (j + 1) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [one_div, pow_succ']
    have hg := geom_sum_mul (1 / 2 : ℝ) N
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
    rw [h1]; linarith
  | d + 1, 0 => by simp
  | d + 1, N + 1 => by
    have ih_d := sum_inv_two_pow_choose_le d (N + 1)
    have hstep :
        ∑ j ∈ Finset.range (N + 1), (2 : ℝ)⁻¹ ^ (j + 1) * (Nat.choose (j + (d + 1)) j : ℝ) =
        ∑ j ∈ Finset.range (N + 1), (2 : ℝ)⁻¹ ^ (j + 1) * (Nat.choose (j + d) j : ℝ) +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range N,
          (2 : ℝ)⁻¹ ^ (j + 1) * (Nat.choose (j + (d + 1)) j : ℝ) := by
      rw [Finset.sum_range_succ' (fun j => (2 : ℝ)⁻¹ ^ (j + 1) * (Nat.choose (j + (d + 1)) j : ℝ)),
        Finset.sum_range_succ' (fun j => (2 : ℝ)⁻¹ ^ (j + 1) * (Nat.choose (j + d) j : ℝ))]
      simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hbody :
          ∑ j ∈ Finset.range N,
            (2 : ℝ)⁻¹ ^ (j + 1 + 1) * (Nat.choose (j + 1 + (d + 1)) (j + 1) : ℝ) =
          ∑ j ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (j + 1 + 1) * (Nat.choose (j + 1 + d) (j + 1) : ℝ) +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range N,
            (2 : ℝ)⁻¹ ^ (j + 1) * (Nat.choose (j + (d + 1)) j : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hch : (Nat.choose (j + 1 + (d + 1)) (j + 1) : ℝ) =
            (Nat.choose (j + 1 + d) j : ℝ) + (Nat.choose (j + 1 + d) (j + 1) : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ (j + 1 + d) j
        rw [hch, show j + 1 + d = j + (d + 1) by omega, pow_succ', one_div]
        ring
      rw [hbody]; ring
    have hle_tail :
        ∑ j ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (j + 1) * (Nat.choose (j + (d + 1)) j : ℝ) ≤
        ∑ j ∈ Finset.range (N + 1), (2 : ℝ)⁻¹ ^ (j + 1) * (Nat.choose (j + (d + 1)) j : ℝ) := by
      rw [Finset.sum_range_succ]
      linarith [show 0 ≤ (2 : ℝ)⁻¹ ^ (N + 1) * (Nat.choose (N + (d + 1)) N : ℝ) by positivity]
    rw [pow_succ']
    linarith

/-- Single-step quasi-evenness decay rate `(κ (R + 1)^4 / √ℓ)^{1/4}` expressed with `Real.sqrt`. -/
@[expose] noncomputable def qecStepRate (κ : ℝ) (R ℓ : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (κ * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ)))

theorem qecStepRate_nonneg (κ : ℝ) (R ℓ : ℕ) : 0 ≤ qecStepRate κ R ℓ :=
  Real.sqrt_nonneg _

private theorem normBound_qeGe_matExp_conProj_singleHop_sq {n ℓ R o d : ℕ} (hℓ : 0 < ℓ) (hd : 1 ≤ d)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hsmall : κ * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ) ≤ 1 / 2)
    (y : BitString n) :
    NormBound
      (qeGeProj n ℓ (o + d) *
        matExp ((-κ) • (conProj n ℓ R * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ R)) *
        qeProj n ℓ o)
      ((2 * qecStepRate κ R ℓ) ^ d) := by
  set W := conProj n ℓ R * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ R
  by_cases hy0 : y = 0
  · subst hy0
    have hdiag : W = diagonal fun s : Sym (BitString n) ℓ =>
        ((if IsCondensate n ℓ R s then (ℓ : ℝ) else 0 : ℝ) : ℂ) := by
      simp only [W, singleHop_sq_zero_all, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        conProj_mul_self]
      ext s t
      simp only [conProj, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    have hmat : matExp ((-κ) • W) = diagonal fun s : Sym (BitString n) ℓ =>
        (Real.exp (-κ * if IsCondensate n ℓ R s then (ℓ : ℝ) else 0) : ℂ) := by
      have hWh : W.IsHermitian := by
        have h := (posSemidef_singleHop_sq n ℓ 0).mul_mul_conjTranspose_same (conProj n ℓ R)
        rw [(conProj_isHermitian n ℓ R).eq] at h
        exact h.isHermitian
      rw [matExp_smul_eq_cfc hWh (-κ), hdiag]
      simpa only [Matrix.one_mul, Matrix.mul_one] using
        cfc_conj_diagonal (Matrix.isHermitian_one (n := Sym (BitString n) ℓ) (α := ℂ))
          (Matrix.mul_one 1) (fun s => if IsCondensate n ℓ R s then (ℓ : ℝ) else 0)
          (fun x => Real.exp (-κ * x))
    have h0 : qeGeProj n ℓ (o + d) * matExp ((-κ) • W) * qeProj n ℓ o = 0 := by
      rw [hmat]
      ext s t
      simp only [qeGeProj, qeProj, IsQuasiEven, diagonal_mul_diagonal, diagonal_apply,
        Matrix.zero_apply]
      by_cases hst : s = t
      · subst hst
        by_cases h1 : o + d ≤ oddNonZeroCount n ℓ s
        · have h2 : ¬(oddNonZeroCount n ℓ s ≤ o) := by omega
          simp [h1, h2]
        · simp [h1]
      · simp [hst]
    rw [h0]
    exact normBound_zero (pow_nonneg (mul_nonneg (by norm_num) (qecStepRate_nonneg κ R ℓ)) d)
  · set A := parityDiagPart n ℓ W
    set V := parityOffPart n ℓ W
    have hWpsd : W.PosSemidef := by
      have h := (posSemidef_singleHop_sq n ℓ y).mul_mul_conjTranspose_same (conProj n ℓ R)
      rwa [(conProj_isHermitian n ℓ R).eq] at h
    have hAV : A + V = W := parityDiagPart_add_parityOffPart n ℓ W
    have hApsd : A.PosSemidef := parityDiagPart_posSemidef hWpsd
    have hVB : NormBound V (((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ)) :=
      normBound_parityOffPart_singleHop_sq hℓ hy0
    have hW_nb : NormBound W (32 * ((R + 1 : ℕ) : ℝ)) :=
      (condensateBounded_singleHop_sq hy0).2.1 R
    have hA_nb : NormBound A
        (32 * ((R + 1 : ℕ) : ℝ) + ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ)) := by
      have heq : A = W + (-V) := by rw [← hAV]; abel
      rw [heq]
      exact hW_nb.add hVB.neg
    have hκB : κ * (((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ)) ≤ 1 / 2 := by
      rwa [← mul_div_assoc]
    have hlem := normBound_qeGe_matExp_qe (o := o) (d := d) hApsd (hAV.symm ▸ hWpsd)
      (fun m => parityDiagPart_comm_qeProj n ℓ m W)
      (fun m => parityOffPart_singleHop_sq_mul_qeProj n ℓ R m y)
      (by positivity) (by positivity) hκ hκB hA_nb hVB
    rw [hAV] at hlem
    refine hlem.mono ?_
    set q := qecStepRate κ R ℓ
    have hq4 : q ^ 4 = κ * (((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ)) := by
      simp only [q, qecStepRate, show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
      rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), mul_div_assoc]
    have hq_le1 : q ≤ 1 :=
      Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr (hsmall.trans (by norm_num)))
    have hpow_le : (κ * (((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ))) ^ ((d + 3) / 4) ≤ q ^ d := by
      rw [← hq4, ← pow_mul]
      exact pow_le_pow_of_le_one (qecStepRate_nonneg κ R ℓ) hq_le1 (by omega)
    have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    rw [mul_pow 2 q]
    exact mul_le_mul h2d hpow_le (by positivity) (by positivity)

private theorem normBound_qeGe_matExp_pow_qe {n ℓ R o d k : ℕ}
    (hℓ : 0 < ℓ) (hd : 1 ≤ d) (hk : 1 ≤ k)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hsmall : κ * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ) ≤ 1 / 2)
    (y : BitString n) :
    NormBound
      (qeGeProj n ℓ (o + d) *
        (matExp ((-κ) •
          (conProj n ℓ R * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ R))) ^ k *
        qeProj n ℓ o)
      ((Nat.choose (k + (d - 1)) (k - 1) : ℝ) * (2 * qecStepRate κ R ℓ) ^ d) := by
  set W := conProj n ℓ R * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ R
  have hWpsd : W.PosSemidef := by
    have h := (posSemidef_singleHop_sq n ℓ y).mul_mul_conjTranspose_same (conProj n ℓ R)
    rwa [(conProj_isHermitian n ℓ R).eq] at h
  have hE_nb : NormBound (matExp ((-κ) • W)) 1 := normBound_matExp_neg_one hWpsd hκ
  have hrep : (matExp ((-κ) • W)) ^ k =
      (List.ofFn fun _ : Fin k => matExp ((-κ) • W)).prod := by
    rw [List.ofFn_const, List.prod_replicate]
  rw [hrep]
  have hsb := normBound_starsAndBars_progress (fun j => qeProj n ℓ (o + j))
    (fun i j => by rw [qeProj_mul_qeProj]; congr 1; omega)
    (fun i => normBound_qeProj n ℓ (o + i))
    (fun i => by rw [one_sub_qeProj]; exact normBound_qeGeProj n ℓ _)
    (ε := 2 * qecStepRate κ R ℓ) (mul_nonneg (by norm_num) (qecStepRate_nonneg κ R ℓ)) k hk
    (fun _ => matExp ((-κ) • W)) (fun _ => hE_nb)
    (fun _ a b => by
      rw [one_sub_qeProj, show o + (a + b) + 1 = (o + a) + (b + 1) by omega]
      exact normBound_qeGe_matExp_conProj_singleHop_sq hℓ (Nat.succ_pos b) hκ hsmall y)
    (d - 1)
  rw [one_sub_qeProj, show o + (d - 1) + 1 = o + d by omega, show d - 1 + 1 = d by omega,
    add_zero] at hsb
  exact hsb

private theorem cfc_tSqrtPoly_exp_eq {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} (hW : W.IsHermitian) (κ : ℝ) (N : ℕ) :
    cfc (fun γ : ℝ => (tSqrtPoly N).eval (Real.exp (-κ * γ))) W =
      1 - ∑ k ∈ Finset.Icc 1 N, (sqrtCoeff k * (2 : ℝ)⁻¹ ^ k : ℂ) • (matExp ((-κ) • W)) ^ k := by
  have hfun : (fun γ : ℝ => (tSqrtPoly N).eval (Real.exp (-κ * γ))) =
      fun γ : ℝ => (1 : ℝ) - ∑ k ∈ Finset.Icc 1 N,
        sqrtCoeff k * (2 : ℝ)⁻¹ ^ k * (Real.exp (-κ * γ)) ^ k := by
    funext γ
    rw [tSqrtPoly, ← Polynomial.coe_evalRingHom]
    simp only [map_sub, map_one, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
  rw [hfun, cfc_sub (fun _ => (1 : ℝ)) _ W (continuousOn_spectrum_matrix W _)
    (continuousOn_spectrum_matrix W _), cfc_const (1 : ℝ) W (ha := hW.isSelfAdjoint),
    map_one, cfc_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cfc_const_mul _ _ W (continuousOn_spectrum_matrix W _),
    cfc_pow (fun γ => Real.exp (-κ * γ)) k W (continuousOn_spectrum_matrix W _)
      (ha := hW.isSelfAdjoint),
    ← matExp_smul_eq_cfc hW (-κ)]
  ext a b; simp [Complex.real_smul]

private theorem normBound_qeGe_sqrt_one_sub_half_exp_qe {n ℓ R o d : ℕ} (hℓ : 0 < ℓ) (hd : 1 ≤ d)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hsmall : κ * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ) ≤ 1 / 2)
    (y : BitString n) :
    NormBound
      (qeGeProj n ℓ (o + d) *
        cfc (fun γ : ℝ => Real.sqrt (1 - Real.exp (-κ * γ) / 2))
          (conProj n ℓ R * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ R) *
        qeProj n ℓ o)
      ((4 * qecStepRate κ R ℓ) ^ d) := by
  set W := conProj n ℓ R * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ R
  have hWpsd : W.PosSemidef := by
    have h := (posSemidef_singleHop_sq n ℓ y).mul_mul_conjTranspose_same (conProj n ℓ R)
    rwa [(conProj_isHermitian n ℓ R).eq] at h
  intro φ
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let N : ℕ := Nat.ceil ((‖φ‖ + 1) / δ) + 1
  have h2N : (2 : ℝ)⁻¹ ^ (N + 1) ≤ δ / (‖φ‖ + 1) := by
    have h1 : (‖φ‖ + 1) / δ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 : (N : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
      have hnat : N < 2 ^ (N + 1) := (Nat.lt_succ_self N).trans (Nat.lt_two_pow_self)
      exact_mod_cast hnat.le
    rw [inv_pow, inv_le_comm₀ (by positivity) (by positivity), inv_div]
    exact h1.trans h2
  have happrox : NormBound
      (cfc (fun γ : ℝ => Real.sqrt (1 - Real.exp (-κ * γ) / 2)) W -
        cfc (fun γ : ℝ => (tSqrtPoly N).eval (Real.exp (-κ * γ))) W) (δ / (‖φ‖ + 1)) := by
    rw [← cfc_sub (fun γ => Real.sqrt (1 - Real.exp (-κ * γ) / 2))
      (fun γ => (tSqrtPoly N).eval (Real.exp (-κ * γ))) W
      (continuousOn_spectrum_matrix W _) (continuousOn_spectrum_matrix W _)]
    refine normBound_cfc_of_abs_le hWpsd.isHermitian (by positivity) fun i => ?_
    rw [abs_sub_comm]
    have hu1 : Real.exp (-κ * hWpsd.isHermitian.eigenvalues i) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hκ (hWpsd.eigenvalues_nonneg i)])
    exact (abs_tSqrtPoly_sub_sqrt_le N (Real.exp_pos _).le hu1).trans h2N
  have hpoly_bound : NormBound
      (qeGeProj n ℓ (o + d) * cfc (fun γ : ℝ => (tSqrtPoly N).eval (Real.exp (-κ * γ))) W *
        qeProj n ℓ o) ((4 * qecStepRate κ R ℓ) ^ d) := by
    rw [cfc_tSqrtPoly_exp_eq hWpsd.isHermitian κ N, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, qeGeProj_mul_qeProj_eq_zero n ℓ (o₁ := o + d) (o₂ := o) (by omega), zero_sub,
      Matrix.mul_sum, Matrix.sum_mul]
    have hneg_eq : -(∑ k ∈ Finset.Icc 1 N,
        qeGeProj n ℓ (o + d) * ((sqrtCoeff k * (2 : ℝ)⁻¹ ^ k : ℂ) • (matExp ((-κ) • W)) ^ k) *
          qeProj n ℓ o) =
        ∑ k ∈ Finset.Icc 1 N, (-(sqrtCoeff k * (2 : ℝ)⁻¹ ^ k : ℂ)) •
          (qeGeProj n ℓ (o + d) * (matExp ((-κ) • W)) ^ k * qeProj n ℓ o) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by simp [neg_smul]
    rw [hneg_eq]
    have hb := normBound_sum_smul (Finset.Icc 1 N)
      (fun k => -(sqrtCoeff k * (2 : ℝ)⁻¹ ^ k : ℂ))
      (fun k => qeGeProj n ℓ (o + d) * (matExp ((-κ) • W)) ^ k * qeProj n ℓ o)
      (fun k => (Nat.choose (k + (d - 1)) (k - 1) : ℝ) * (2 * qecStepRate κ R ℓ) ^ d)
      fun k hk => normBound_qeGe_matExp_pow_qe hℓ hd (mem_Icc.mp hk).1 hκ hsmall y
    refine hb.mono ?_
    calc ∑ k ∈ Finset.Icc 1 N, ‖-(sqrtCoeff k * (2 : ℝ)⁻¹ ^ k : ℂ)‖ *
            ((Nat.choose (k + (d - 1)) (k - 1) : ℝ) * (2 * qecStepRate κ R ℓ) ^ d)
        ≤ ∑ k ∈ Finset.Icc 1 N,
            (2 : ℝ)⁻¹ ^ k * (Nat.choose (k + (d - 1)) (k - 1) : ℝ) *
              (2 * qecStepRate κ R ℓ) ^ d := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (sqrtCoeff_nonneg k) (by positivity)), ← mul_assoc]
          have hsc : sqrtCoeff k * (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ k := by
            have := mul_le_mul_of_nonneg_right (sqrtCoeff_le_one k)
              (show 0 ≤ (2 : ℝ)⁻¹ ^ k by positivity)
            rwa [one_mul] at this
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsc (Nat.cast_nonneg _))
            (pow_nonneg (mul_nonneg (by norm_num) (qecStepRate_nonneg κ R ℓ)) d)
      _ = (∑ j ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (j + 1) * (Nat.choose (j + d) j : ℝ)) *
            (2 * qecStepRate κ R ℓ) ^ d := by
          rw [Finset.sum_mul]
          refine Finset.sum_bij (fun k _ => k - 1)
            (fun k hk => by rw [mem_Icc] at hk; rw [mem_range]; omega)
            (fun k₁ hk₁ k₂ hk₂ h => by rw [mem_Icc] at hk₁ hk₂; omega)
            (fun j hj => ⟨j + 1, mem_Icc.mpr ⟨by omega, by rw [mem_range] at hj; omega⟩, by omega⟩)
            (fun k hk => by
              rw [mem_Icc] at hk
              rw [show k - 1 + 1 = k by omega, show k - 1 + d = k + (d - 1) by omega])
      _ ≤ (2 : ℝ) ^ d * (2 * qecStepRate κ R ℓ) ^ d :=
          mul_le_mul_of_nonneg_right (sum_inv_two_pow_choose_le d N)
            (pow_nonneg (mul_nonneg (by norm_num) (qecStepRate_nonneg κ R ℓ)) d)
      _ = (4 * qecStepRate κ R ℓ) ^ d := by rw [← mul_pow]; congr 1; ring
  have hsplit : qeGeProj n ℓ (o + d) *
        cfc (fun γ : ℝ => Real.sqrt (1 - Real.exp (-κ * γ) / 2)) W * qeProj n ℓ o =
      qeGeProj n ℓ (o + d) *
        (cfc (fun γ : ℝ => Real.sqrt (1 - Real.exp (-κ * γ) / 2)) W -
          cfc (fun γ : ℝ => (tSqrtPoly N).eval (Real.exp (-κ * γ))) W) * qeProj n ℓ o +
      qeGeProj n ℓ (o + d) *
        cfc (fun γ : ℝ => (tSqrtPoly N).eval (Real.exp (-κ * γ))) W * qeProj n ℓ o := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [hsplit]
  have hrem := ((normBound_qeGeProj n ℓ (o + d)).mul happrox).mul (normBound_qeProj n ℓ o)
  rw [one_mul, mul_one] at hrem
  have htri := (hrem.add hpoly_bound) φ
  have hδ_le : δ / (‖φ‖ + 1) * ‖φ‖ ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg φ]
  linarith

private theorem cfc_krausEigFn_true_eq {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} (hWpsd : W.PosSemidef) {κ : ℝ} (hκ : 0 ≤ κ) :
    cfc (krausEigFn κ true) W =
      ((Real.sqrt 2 : ℝ) : ℂ) •
        (matExp ((-(κ / 2)) • W) *
          cfc (fun γ : ℝ => Real.sqrt (1 - Real.exp (-κ * γ) / 2)) W) := by
  rw [matExp_smul_eq_cfc hWpsd.isHermitian (-(κ / 2)),
    ← cfc_mul (fun γ : ℝ => Real.exp (-(κ / 2) * γ))
      (fun γ : ℝ => Real.sqrt (1 - Real.exp (-κ * γ) / 2)) W
      (continuousOn_spectrum_matrix W _) (continuousOn_spectrum_matrix W _),
    show ((Real.sqrt 2 : ℝ) : ℂ) •
        cfc (fun γ => Real.exp (-(κ / 2) * γ) * Real.sqrt (1 - Real.exp (-κ * γ) / 2)) W =
      (Real.sqrt 2 : ℝ) •
        cfc (fun γ => Real.exp (-(κ / 2) * γ) * Real.sqrt (1 - Real.exp (-κ * γ) / 2)) W by
      ext a b; simp [Complex.real_smul],
    ← cfc_const_mul (Real.sqrt 2) _ W (continuousOn_spectrum_matrix W _)]
  refine cfc_congr fun γ hγ => ?_
  have hγ_nn : 0 ≤ γ := by
    rw [hWpsd.isHermitian.spectrum_real_eq_range_eigenvalues] at hγ
    obtain ⟨i, rfl⟩ := hγ
    exact hWpsd.eigenvalues_nonneg i
  have hexp1 : Real.exp (-κ * γ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hκ hγ_nn])
  simp only [krausEigFn]
  have hsq_eq : (Real.sqrt 2 * (Real.exp (-(κ / 2) * γ) *
        Real.sqrt (1 - Real.exp (-κ * γ) / 2))) ^ 2 =
      Real.exp (-κ * γ) * (2 - Real.exp (-κ * γ)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith),
      ← Real.exp_natCast_mul 2]
    have harg : (2 : ℕ) * (-(κ / 2) * γ) = -κ * γ := by push_cast; ring
    rw [harg]; ring
  rw [← hsq_eq, Real.sqrt_sq (by positivity)]

/-- Elementary inequality `√2 * (d + 1) ≤ 4^d` for all `d ≥ 1`. -/
private theorem sqrt_two_mul_add_one_le_four_pow {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt 2 * ((d + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ d := by
  have hnat : ∀ m : ℕ, 1 ≤ m → 2 * (m + 1) ≤ 4 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · norm_num
      · have h1 := ih (Nat.pos_of_ne_zero hk)
        have h4 : 2 ≤ 4 ^ k := (by norm_num : 2 ≤ 4 ^ 1).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hk))
        rw [pow_succ]; omega
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  cast_nlinarith [hnat d hd, hsqrt2]

/-- Quasi-evenness preservation for the `x = true` Kraus eigenvalue function
`e_1(Con_R G̃_y^2 Con_R)` via `cfc_krausEigFn_true_eq` and the 2-factor stars-and-bars bound. -/
private theorem normBound_qeGe_cfc_krausEigFn_true_qe {n ℓ R o d : ℕ} (hℓ : 0 < ℓ) (hd : 1 ≤ d)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hsmall : κ * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ) ≤ 1 / 2)
    (y : BitString n) :
    NormBound
      (qeGeProj n ℓ (o + d) *
        cfc (krausEigFn κ true)
          (conProj n ℓ R * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ R) *
        qeProj n ℓ o)
      ((16 * qecStepRate κ R ℓ) ^ d) := by
  set W := conProj n ℓ R * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ R
  have hWpsd : W.PosSemidef := by
    have h := (posSemidef_singleHop_sq n ℓ y).mul_mul_conjTranspose_same (conProj n ℓ R)
    rwa [(conProj_isHermitian n ℓ R).eq] at h
  rw [cfc_krausEigFn_true_eq hWpsd hκ, Matrix.mul_smul, Matrix.smul_mul]
  have hE_nb : NormBound (matExp ((-(κ / 2)) • W)) 1 :=
    normBound_matExp_neg_one hWpsd (by positivity)
  have hS_nb : NormBound (cfc (fun γ : ℝ => Real.sqrt (1 - Real.exp (-κ * γ) / 2)) W) 1 := by
    refine normBound_cfc_of_abs_le hWpsd.isHermitian zero_le_one fun i => ?_
    have hexp1 : Real.exp (-κ * hWpsd.isHermitian.eigenvalues i) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hκ (hWpsd.eigenvalues_nonneg i)])
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    linarith [Real.exp_pos (-κ * hWpsd.isHermitian.eigenvalues i)]
  have hq_half : qecStepRate (κ / 2) R ℓ ≤ qecStepRate κ R ℓ := by
    unfold qecStepRate
    refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ?_)
    have hκh : κ / 2 ≤ κ := by linarith
    gcongr
  have hsmall_half : κ / 2 * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ) ≤ 1 / 2 := by
    have hκh : κ / 2 ≤ κ := by linarith
    exact (by gcongr : κ / 2 * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ) ≤
      κ * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ)).trans hsmall
  let A : Fin 2 → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
    ![matExp ((-(κ / 2)) • W), cfc (fun γ : ℝ => Real.sqrt (1 - Real.exp (-κ * γ) / 2)) W]
  have hsb := normBound_starsAndBars_progress (fun j => qeProj n ℓ (o + j))
    (fun i j => by
      rw [qeProj_mul_qeProj]
      congr 1
      omega)
    (fun i => normBound_qeProj n ℓ (o + i))
    (fun i => by
      rw [one_sub_qeProj]
      exact normBound_qeGeProj n ℓ _)
    (ε := 4 * qecStepRate κ R ℓ) (mul_nonneg (by norm_num) (qecStepRate_nonneg κ R ℓ)) 2
    (by norm_num) A
    (fun i => by fin_cases i <;> assumption)
    (fun i a b => by
      rw [one_sub_qeProj, show o + (a + b) + 1 = (o + a) + (b + 1) by omega]
      fin_cases i
      · refine (normBound_qeGe_matExp_conProj_singleHop_sq hℓ (Nat.succ_pos b)
          (by positivity) hsmall_half y).mono ?_
        exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (qecStepRate_nonneg (κ / 2) R ℓ))
          (by linarith [qecStepRate_nonneg (κ / 2) R ℓ]) _
      · exact normBound_qeGe_sqrt_one_sub_half_exp_qe hℓ (Nat.succ_pos b) hκ hsmall y)
    (d - 1)
  rw [one_sub_qeProj, show o + (d - 1) + 1 = o + d by omega, show d - 1 + 1 = d by omega,
    add_zero, show (List.ofFn A).prod = A 0 * A 1 by simp [List.ofFn_succ]] at hsb
  intro φ
  rw [map_smul, LinearMap.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have h1 := mul_le_mul_of_nonneg_left (hsb φ) (Real.sqrt_nonneg 2)
  have hch : Nat.choose (2 + (d - 1)) (2 - 1) = d + 1 := by
    rw [show 2 + (d - 1) = d + 1 by omega, show 2 - 1 = 1 by rfl, Nat.choose_one_right]
  rw [hch] at h1
  calc Real.sqrt 2 * ‖(qeGeProj n ℓ (o + d) * (A 0 * A 1) * qeProj n ℓ o).toEuclideanLin φ‖
      ≤ Real.sqrt 2 * (((d + 1 : ℕ) : ℝ) * (4 * qecStepRate κ R ℓ) ^ d * ‖φ‖) := h1
    _ = (Real.sqrt 2 * ((d + 1 : ℕ) : ℝ)) * (4 * qecStepRate κ R ℓ) ^ d * ‖φ‖ := by ring
    _ ≤ (4 : ℝ) ^ d * (4 * qecStepRate κ R ℓ) ^ d * ‖φ‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (sqrt_two_mul_add_one_le_four_pow hd)
            (pow_nonneg (mul_nonneg (by norm_num) (qecStepRate_nonneg κ R ℓ)) d))
          (norm_nonneg _)
    _ = (16 * qecStepRate κ R ℓ) ^ d * ‖φ‖ := by
        rw [← mul_pow]
        congr 2
        ring

/-- Intermediate step (after [BostanciHaferkampNirkheZhandry2026], Lemma 11.5):
quasi-evenness preservation for a single condensate-sandwiched Kraus operator
`sandwichedKrausOp n ℓ κ R r x y`. -/
theorem normBound_qeGe_sandwichedKrausOp_qe {n ℓ R r o d : ℕ} (hℓ : 0 < ℓ) (hd : 1 ≤ d)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hsmall : κ * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ) ≤ 1 / 2)
    (x : Bool) (y : BitString n) :
    NormBound (qeGeProj n ℓ (o + d) * sandwichedKrausOp n ℓ κ R r x y * qeProj n ℓ o)
      ((16 * qecStepRate κ R ℓ) ^ d) := by
  set W := conProj n ℓ R * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ R
  have hWpsd : W.PosSemidef := by
    have h := (posSemidef_singleHop_sq n ℓ y).mul_mul_conjTranspose_same (conProj n ℓ R)
    rwa [(conProj_isHermitian n ℓ R).eq] at h
  have hcomm_L : qeGeProj n ℓ (o + d) * conProj n ℓ r = conProj n ℓ r * qeGeProj n ℓ (o + d) := by
    simp only [qeGeProj, conProj, diagonal_mul_diagonal]
    congr 1
    funext s
    ring
  have hcomm_R : conProj n ℓ r * qeProj n ℓ o = qeProj n ℓ o * conProj n ℓ r := by
    simp only [conProj, qeProj, diagonal_mul_diagonal]
    congr 1
    funext s
    ring
  have hred : qeGeProj n ℓ (o + d) * sandwichedKrausOp n ℓ κ R r x y * qeProj n ℓ o =
      conProj n ℓ r * (qeGeProj n ℓ (o + d) * cfc (krausEigFn κ x) W * qeProj n ℓ o) *
        conProj n ℓ r := by
    simp only [sandwichedKrausOp, W, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (qeGeProj n ℓ (o + d)) (conProj n ℓ r), hcomm_L, Matrix.mul_assoc,
      hcomm_R]
  rw [hred]
  suffices hcore : NormBound (qeGeProj n ℓ (o + d) * cfc (krausEigFn κ x) W * qeProj n ℓ o)
      ((16 * qecStepRate κ R ℓ) ^ d) by
    simpa only [one_mul, mul_one] using
      ((normBound_conProj n ℓ r).mul hcore).mul (normBound_conProj n ℓ r)
  cases x with
  | false =>
    have hcfc : cfc (krausEigFn κ false) W = 1 - matExp ((-κ) • W) := by
      rw [matExp_smul_eq_cfc hWpsd.isHermitian (-κ),
        ← map_one (algebraMap ℝ (Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)),
        ← cfc_const (1 : ℝ) W (ha := hWpsd.isHermitian.isSelfAdjoint),
        ← cfc_sub (fun _ => (1 : ℝ)) (fun γ => Real.exp (-κ * γ)) W
          (continuousOn_spectrum_matrix W _) (continuousOn_spectrum_matrix W _)]
      rfl
    rw [hcfc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      qeGeProj_mul_qeProj_eq_zero n ℓ (o₁ := o + d) (o₂ := o) (by omega), zero_sub]
    refine (normBound_qeGe_matExp_conProj_singleHop_sq hℓ hd hκ hsmall y).neg.mono ?_
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (qecStepRate_nonneg κ R ℓ))
      (by linarith [qecStepRate_nonneg κ R ℓ]) d
  | true =>
    exact normBound_qeGe_cfc_krausEigFn_true_qe hℓ hd hκ hsmall y

end QuasiEvenProgress

end Cslib.Quantum.CompressedOracle.SecondQuantization
