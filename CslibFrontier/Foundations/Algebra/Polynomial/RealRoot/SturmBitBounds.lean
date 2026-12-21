/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.BitBounds

import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Polynomial.OfFn

/-!
# Polynomial Coefficient Bit Bounds and Frontier Size Bounds for Rational Sturm Sequences

Over `ℚ`, reducing every rational entry to lowest terms keeps the canonical Euclidean Sturm
sequence `Cslib.RealRoot.sturmSeqList cs` polynomially bounded in bit-length: clearing input
denominators to `(F₀, F₁) ∈ ℤ[X]²` and normalizing the `i`-th extended Euclidean relation
`U_i F₀ + V_i F₁ = E_i` by the leading coefficient `c_i = E_i.leadingCoeff` characterizes the
normalized Bézout pair `(Ũ_i, Ṽ_i)` as the unique solution of an integer Sylvester linear system of
width `N ≤ 2 * cs.length`. Extracting a nonsingular `N × N` minor
(`Matrix.exists_submatrix_det_ne_zero`), solving by Cramer's rule
(`Matrix.map_cramer_eq_det_smul`), and bounding integer determinants by the Leibniz-expansion
bound (`Matrix.det_le`) bounds every coefficient of `Ũ_i`, `Ṽ_i`, and `Ẽ_i`, while the recurrence
`c_i = c_{i-2} * (Ṽ_{i-1}.leadingCoeff / Ṽ_i.leadingCoeff)` telescopes the leading coefficients
across at most `cs.length` steps.

This module also bounds the number of pairwise-disjoint intervals `(u, v]` on which
`sturmVariationsList (sturmSeqList cs)` drops by at least `2` by `2 * cs.length` unconditionally
(including on non-squarefree inputs), via `Polynomial.sturmReducedVariations`.

## Main definitions

* `Cslib.RealRoot.sturmBitBound`: explicit polynomial bit-length upper bound
  `8 * (n + 1) ^ 3 * (B + 1)` on entries of `sturmSeqList cs`.

## Main results

* `Cslib.RealRoot.hasCoeffBitBound_of_mem_sturmSeqList`: every polynomial `f ∈ sturmSeqList cs`
  satisfies `HasCoeffBitBound (sturmBitBound cs.length B) f` whenever `HasCoeffBitBound B cs`.
* `Cslib.RealRoot.card_active_sturm_intervals_le`: any list of pairwise-disjoint rational intervals
  `(u, v]` each having Sturm variation drop at least `2` has length at most `2 * cs.length`.

## References

`sturmBitBound`, the integer Sylvester-matrix Cramer/Hadamard bit-bound proof across
`sturmSeqList cs`, and `card_active_sturm_intervals_le` are this library's own construction,
using the reduced Sturm root-counting ingredient from [BasuPollackRoy2006], Theorem 2.50, p. 52
(adapted in `Sturm.lean` to finite real endpoints on `(a, b]` over `ℝ`).
-/

public section

namespace Cslib.RealRoot

open Polynomial Matrix
open scoped BigOperators

/-! ### Part 1: Rational height, integer determinant, and Cramer bounds -/

/-- Coefficients of an integer polynomial with entries bounded by `H ≥ 1` have height `≤ H`
over `ℚ`. -/
private theorem height_coeff_map_le {F : ℤ[X]} {H : ℕ} (hF : ∀ m, Int.natAbs (F.coeff m) ≤ H)
    (hH : 1 ≤ H) (m : ℕ) : ((F.map (algebraMap ℤ ℚ)).coeff m).height ≤ H := by
  simpa only [coeff_map, eq_intCast, Rat.height, Rat.num_intCast, Rat.den_intCast, max_le_iff] using
    ⟨hF m, hH⟩

private theorem int_det_natAbs_le {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ℕ}
    (K : Matrix ι ι ℤ) (hK : ∀ i j, Int.natAbs (K i j) ≤ H) :
    Int.natAbs K.det ≤ (Fintype.card ι * H) ^ Fintype.card ι :=
  (Nat.cast_le (α := ℤ).mp <| by
    simpa only [AbsoluteValue.abs_apply, Int.abs_eq_natAbs, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_pow] using
      Matrix.det_le (abv := AbsoluteValue.abs) (x := (H : ℤ)) fun i j => by
        simpa only [AbsoluteValue.abs_apply, Int.abs_eq_natAbs, Nat.cast_le] using hK i j).trans
    ((Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)).trans_eq (mul_pow _ _ _).symm)

/-- An injective square integer system `M *ᵥ x = rhs` (over `ℚ`) with entries bounded by `H` and
dimension `|ι| ≤ N` has its solution and any `H`-bounded integer linear combination of it bounded
in height by Cramer's rule. -/
private theorem exists_cramer_rep_of_inj_mulVec {N H : ℕ} {ι : Type*} [Fintype ι]
    (hι : 0 < Fintype.card ι) (hN : Fintype.card ι ≤ N) (hH : 1 ≤ H)
    (M : Matrix ι ι ℤ) (rhs : ι → ℤ)
    (hM : ∀ r j, Int.natAbs (M r j) ≤ H) (hrhs : ∀ r, Int.natAbs (rhs r) ≤ H)
    (x : ι → ℚ) (hx : (M.map (algebraMap ℤ ℚ)) *ᵥ x = (algebraMap ℤ ℚ) ∘ rhs)
    (hinj : ∀ z : ι → ℚ, (M.map (algebraMap ℤ ℚ)) *ᵥ z = 0 → z = 0) :
    (∀ j, (x j).height ≤ (N * H) ^ N) ∧
    ∀ (v : ι → ℤ), (∀ j, Int.natAbs (v j) ≤ H) →
      (∑ j, (v j : ℚ) * x j).height ≤ N * (N * H) ^ N * H := by
  classical
  have hd0 : M.det ≠ 0 := fun h0 =>
    let ⟨z, hz0, hz⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M.map (algebraMap ℤ ℚ))).mpr <| by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    hz0 (hinj z hz)
  have hNM : (Fintype.card ι * H) ^ Fintype.card ι ≤ (N * H) ^ N :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right H hN) _).trans
      (Nat.pow_le_pow_right (Nat.mul_pos (by omega) hH) hN)
  have hdet_le := (int_det_natAbs_le M hM).trans hNM
  have hnum_le (j : ι) : (M.cramer rhs j).natAbs ≤ (N * H) ^ N := (cramer_apply M rhs j ▸
    int_det_natAbs_le _ fun r k => by
      rw [updateCol_apply]
      split_ifs
      exacts [hrhs r, hM r k]).trans hNM
  have hx_eq (j : ι) : x j = Rat.divInt (M.cramer rhs j) M.det := by
    rw [Rat.divInt_eq_div, eq_div_iff (Int.cast_ne_zero.mpr hd0), mul_comm]
    simpa only [Pi.smul_apply, smul_eq_mul, eq_intCast] using
      (congrFun (map_cramer_eq_det_smul (algebraMap ℤ ℚ) (A := M) (b := rhs) hx) j).symm
  refine ⟨fun j => (hx_eq j ▸ Rat.height_divInt_le _ _ hd0).trans (max_le (hnum_le j) hdet_le),
    fun v hv => ?_⟩
  rw [show ∑ j, (v j : ℚ) * x j = Rat.divInt (∑ j, v j * M.cramer rhs j) M.det by
    simp only [hx_eq, Rat.divInt_eq_div, Int.cast_sum, Int.cast_mul, Finset.sum_div, mul_div_assoc]]
  exact (Rat.height_divInt_le _ _ hd0).trans (max_le ((Int.natAbs_sum_le _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ (H * (N * H) ^ N) fun j _ =>
      (Int.natAbs_mul _ _).trans_le (Nat.mul_le_mul (hv j) (hnum_le j))).trans <| by
      simpa [mul_comm, mul_left_comm] using Nat.mul_le_mul_right ((N * H) ^ N * H) hN)
    (hdet_le.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_right _ hH))))

/-! ### Part 2: Extended signed Sturm sequence and degree/Bézout invariants -/

private noncomputable def bezoutSturm (FQ₀ FQ₁ : ℚ[X]) : ℕ → ℚ[X] × ℚ[X] × ℚ[X]
  | 0 => (FQ₀, 1, 0)
  | 1 => (FQ₁, 0, 1)
  | k + 2 =>
    let t0 := bezoutSturm FQ₀ FQ₁ k
    let t1 := bezoutSturm FQ₀ FQ₁ (k + 1)
    let q := -((-t0.1) / t1.1)
    (-t0.1 % t1.1, q * t1.2.1 - t0.2.1, q * t1.2.2 - t0.2.2)

private theorem bezoutSturm_rel (FQ₀ FQ₁ : ℚ[X]) :
    ∀ k : ℕ,
      let t := bezoutSturm FQ₀ FQ₁ k
      let t1 := bezoutSturm FQ₀ FQ₁ (k + 1)
      t.2.1 * FQ₀ + t.2.2 * FQ₁ = t.1 ∧
      t1.2.1 * FQ₀ + t1.2.2 * FQ₁ = t1.1 ∧
      t.2.1 * t1.2.2 - t1.2.1 * t.2.2 = 1
  | 0 => ⟨by simp [bezoutSturm], by simp [bezoutSturm], by simp [bezoutSturm]⟩
  | k + 1 => by
    obtain ⟨h0, h1, hdet⟩ := bezoutSturm_rel FQ₀ FQ₁ k
    refine ⟨h1, ?_, ?_⟩ <;> dsimp only [bezoutSturm] at h0 h1 hdet ⊢
    · linear_combination -((-(bezoutSturm FQ₀ FQ₁ k).1) / (bezoutSturm FQ₀ FQ₁ (k + 1)).1) * h1 -
        h0 - EuclideanDomain.div_add_mod (-(bezoutSturm FQ₀ FQ₁ k).1)
          (bezoutSturm FQ₀ FQ₁ (k + 1)).1
    · linear_combination hdet

private theorem mem_sturmSeq_exists_bezoutSturm {FQ₀ FQ₁ s : ℚ[X]} (h0 : FQ₀ ≠ 0)
    (hs : s ∈ (open Classical in Polynomial.sturmSeq FQ₀ FQ₁)) :
    ∃ i, s = (bezoutSturm FQ₀ FQ₁ i).1 ∧ ∀ r ≤ i, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0 := by
  classical
  suffices ∀ (p q : ℚ[X]) (k : ℕ), p = (bezoutSturm FQ₀ FQ₁ k).1 →
      q = (bezoutSturm FQ₀ FQ₁ (k + 1)).1 → (∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0) →
      s ∈ Polynomial.sturmSeq p q →
      ∃ i, s = (bezoutSturm FQ₀ FQ₁ i).1 ∧ ∀ r ≤ i, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0 from
    this FQ₀ FQ₁ 0 rfl rfl (fun r hr => Nat.eq_zero_of_le_zero hr ▸ h0) hs
  intro p q
  induction p, q using Polynomial.sturmSeq.induct with
  | case1 q =>
    exact fun _ _ _ _ hs => (List.not_mem_nil (Polynomial.sturmSeq_zero_left q ▸ hs)).elim
  | case2 p q hp ih =>
    intro k rfl rfl hall hs
    exact (List.mem_cons.mp (Polynomial.sturmSeq_cons hp ▸ hs)).elim
      (fun h => ⟨k, h, hall⟩) fun htail =>
      ih (k + 1) rfl rfl (fun r hr => (Nat.of_le_succ hr).elim (hall r) (· ▸ fun hq0 => by
        simp only [hq0, Polynomial.sturmSeq_zero_left, List.not_mem_nil] at htail)) htail

private theorem bezoutSturm_natDegree_lt {FQ₀ FQ₁ : ℚ[X]} (hd10 : FQ₁.natDegree < FQ₀.natDegree)
    {k : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0) :
    ∀ i, i + 1 ≤ k →
      (bezoutSturm FQ₀ FQ₁ (i + 1)).1.natDegree < (bezoutSturm FQ₀ FQ₁ i).1.natDegree
  | 0, _ => hd10
  | j + 1, hik => natDegree_lt_natDegree (hpos (j + 2) hik)
      (degree_mod_lt _ (hpos (j + 1) (by omega)))

private theorem bezoutSturm_natDegree_le {FQ₀ FQ₁ : ℚ[X]}
    (hd10 : FQ₁.natDegree < FQ₀.natDegree)
    {k : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0) :
    ∀ {b i : ℕ}, b ≤ i → i ≤ k →
      (bezoutSturm FQ₀ FQ₁ i).1.natDegree ≤ (bezoutSturm FQ₀ FQ₁ b).1.natDegree
  | _, 0, hbi, _ => (Nat.eq_zero_of_le_zero hbi) ▸ le_rfl
  | b, i + 1, hbi, hik =>
    (eq_or_lt_of_le hbi).elim (· ▸ le_rfl) fun _ =>
      (bezoutSturm_natDegree_lt hd10 hpos i hik).le.trans
        (bezoutSturm_natDegree_le hd10 hpos (by omega) (by omega))

private theorem bezoutSturm_index_le_natDegree {FQ₀ FQ₁ : ℚ[X]}
    (hd10 : FQ₁.natDegree < FQ₀.natDegree)
    {k : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0) :
    ∀ i ≤ k, (bezoutSturm FQ₀ FQ₁ i).1.natDegree + i ≤ FQ₀.natDegree
  | 0, _ => le_rfl
  | i + 1, hik =>
    (Nat.add_right_comm _ 1 i ▸
      Nat.add_le_add_right (bezoutSturm_natDegree_lt hd10 hpos i hik) i).trans
      (bezoutSturm_index_le_natDegree hd10 hpos i (Nat.le_of_succ_le hik))

private theorem bezoutSturm_quot_props {FQ₀ FQ₁ : ℚ[X]} (hd10 : FQ₁.natDegree < FQ₀.natDegree)
    {k j : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0) (hjk : j + 2 ≤ k) :
    let e0 := (bezoutSturm FQ₀ FQ₁ j).1
    let e1 := (bezoutSturm FQ₀ FQ₁ (j + 1)).1
    let q := -((-e0) / e1)
    q ≠ 0 ∧ q.natDegree = e0.natDegree - e1.natDegree ∧
      q.leadingCoeff * e1.leadingCoeff = e0.leadingCoeff := by
  extract_lets e0 e1 q
  have he1 : e1 ≠ 0 := hpos (j + 1) (by omega)
  have hdeg20 : (-e0 % e1).degree < e0.degree :=
    (degree_mod_lt (-e0) he1).trans
      (degree_lt_degree (bezoutSturm_natDegree_lt hd10 hpos j (by omega)))
  have heq : q * e1 = e0 + (-e0 % e1) := by linear_combination -EuclideanDomain.div_add_mod (-e0) e1
  have hq0 : q ≠ 0 := fun h0 => hpos j (by omega) <| degree_eq_bot.1 <| by
    rw [← degree_add_eq_left_of_degree_lt hdeg20, ← heq, h0, zero_mul, degree_zero]
  have hnat := (natDegree_mul hq0 he1).symm.trans <| heq ▸ natDegree_add_eq_left_of_degree_lt hdeg20
  exact ⟨hq0, by omega, (leadingCoeff_mul _ e1).symm.trans <|
    heq ▸ (add_comm e0 _ ▸ leadingCoeff_add_of_degree_lt hdeg20)⟩

private theorem bezoutSturm_rec_props {FQ₀ FQ₁ : ℚ[X]} (hd10 : FQ₁.natDegree < FQ₀.natDegree)
    {k b : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0)
    (a : ℕ → ℚ[X]) (hab : a b = 0) (hab1 : a (b + 1) ≠ 0) (hab1_deg : (a (b + 1)).natDegree = 0)
    (hrec : ∀ j, b ≤ j →
      a (j + 2) = -(-(bezoutSturm FQ₀ FQ₁ j).1 / (bezoutSturm FQ₀ FQ₁ (j + 1)).1) * a (j + 1) -
        a j) :
    ∀ i, b + 1 ≤ i → i ≤ k →
      a i ≠ 0 ∧
      (a i).natDegree =
        (bezoutSturm FQ₀ FQ₁ b).1.natDegree - (bezoutSturm FQ₀ FQ₁ (i - 1)).1.natDegree ∧
      (b + 2 ≤ i → (a i).leadingCoeff * (bezoutSturm FQ₀ FQ₁ (i - 1)).1.leadingCoeff =
        (bezoutSturm FQ₀ FQ₁ (i - 2)).1.leadingCoeff * (a (i - 1)).leadingCoeff) :=
  fun i => Nat.strongRecOn i fun i ih hbi hik => by
    rcases eq_or_lt_of_le hbi with rfl | hlt
    · exact ⟨hab1, by simp [hab1_deg], fun h => by omega⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      obtain ⟨hq0, hq_deg, hq_lc⟩ := bezoutSturm_quot_props (j := j) hd10 hpos hik
      obtain ⟨ha1_ne, ha1_deg, _⟩ := ih (j + 1) (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at ha1_deg ⊢
      set q := -(-(bezoutSturm FQ₀ FQ₁ j).1 / (bezoutSturm FQ₀ FQ₁ (j + 1)).1)
      have hqa_ne : q * a (j + 1) ≠ 0 := mul_ne_zero hq0 ha1_ne
      have hqa_deg : (q * a (j + 1)).natDegree =
          (bezoutSturm FQ₀ FQ₁ b).1.natDegree - (bezoutSturm FQ₀ FQ₁ (j + 1)).1.natDegree :=
        (natDegree_mul hq0 ha1_ne).trans <| hq_deg ▸ ha1_deg ▸ (add_comm _ _).trans
          (Nat.sub_add_sub_cancel (bezoutSturm_natDegree_le hd10 hpos (by omega) (by omega))
            (bezoutSturm_natDegree_lt hd10 hpos j (by omega)).le)
      have haj_lt : (a j).degree < (q * a (j + 1)).degree := by
        rcases eq_or_lt_of_le (show b ≤ j by omega) with rfl | _
        · exact hab.symm ▸ (degree_zero (R := ℚ)).symm ▸ Ne.bot_lt (mt degree_eq_bot.1 hqa_ne)
        · exact degree_lt_degree <| by
            have := (ih j (by omega) (by omega) (by omega)).2.1
            have := bezoutSturm_natDegree_lt hd10 hpos j (by omega)
            have := bezoutSturm_natDegree_le hd10 hpos (b := j - 1) (i := j) (by omega) (by omega)
            have := bezoutSturm_natDegree_le hd10 hpos (b := b) (i := j - 1) (by omega) (by omega)
            omega
      have hdeg := degree_sub_eq_left_of_degree_lt haj_lt
      rw [hrec j (by omega)]
      refine ⟨mt (fun h0 => degree_eq_bot.1 (hdeg.symm.trans (h0 ▸ degree_zero))) hqa_ne,
        (natDegree_eq_of_degree_eq hdeg).trans hqa_deg, fun _ => ?_⟩
      rw [show j + 2 - 1 = j + 1 by omega, leadingCoeff_sub_of_degree_lt haj_lt, leadingCoeff_mul]
      linear_combination (a (j + 1)).leadingCoeff * hq_lc

private theorem bezoutSturm_uv_props {FQ₀ FQ₁ : ℚ[X]} (hd10 : FQ₁.natDegree < FQ₀.natDegree)
    {k j : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0) (hjk : j + 2 ≤ k) :
    let t2 := bezoutSturm FQ₀ FQ₁ (j + 2)
    let t1 := bezoutSturm FQ₀ FQ₁ (j + 1)
    let t0 := bezoutSturm FQ₀ FQ₁ j
    t2.2.1 ≠ 0 ∧ t2.2.1.natDegree = FQ₁.natDegree - t1.1.natDegree ∧
    t2.2.2 ≠ 0 ∧ t2.2.2.natDegree = FQ₀.natDegree - t1.1.natDegree ∧
    t2.2.2.leadingCoeff * t1.1.leadingCoeff = t0.1.leadingCoeff * t1.2.2.leadingCoeff ∧
    t2.1.natDegree < t1.1.natDegree ∧ t1.1.natDegree ≤ FQ₁.natDegree ∧
    t2.2.1 * FQ₀ + t2.2.2 * FQ₁ = t2.1 ∧ t1.2.1 * t2.2.2 - t2.2.1 * t1.2.2 = 1 := by
  have hu := bezoutSturm_rec_props hd10 hpos (b := 1) (fun l => (bezoutSturm FQ₀ FQ₁ l).2.1)
    rfl (by simp [bezoutSturm]) (by simp [bezoutSturm]) (fun _ _ => rfl) (j + 2) (by omega) hjk
  have hv := bezoutSturm_rec_props hd10 hpos (b := 0) (fun l => (bezoutSturm FQ₀ FQ₁ l).2.2)
    rfl one_ne_zero natDegree_one (fun _ _ => rfl) (j + 2) (by omega) hjk
  exact ⟨hu.1, hu.2.1, hv.1, hv.2.1, hv.2.2 (by omega),
    bezoutSturm_natDegree_lt hd10 hpos (j + 1) hjk,
    bezoutSturm_natDegree_le hd10 hpos (b := 1) (i := j + 1) (by omega) (by omega),
    (bezoutSturm_rel FQ₀ FQ₁ (j + 1)).2.1, (bezoutSturm_rel FQ₀ FQ₁ (j + 1)).2.2⟩

/-! ### Part 3: Sylvester linear system and normalized Bézout/remainder bounds -/

private theorem normalized_bezoutSturm_cramer {F₀ F₁ : ℤ[X]} {H : ℕ} (hH : 1 ≤ H)
    (hF₀ : ∀ m, Int.natAbs (F₀.coeff m) ≤ H) (hF₁ : ∀ m, Int.natAbs (F₁.coeff m) ≤ H)
    (h0 : F₀.map (algebraMap ℤ ℚ) ≠ 0)
    (hd10 : (F₁.map (algebraMap ℤ ℚ)).natDegree < (F₀.map (algebraMap ℤ ℚ)).natDegree)
    {k j : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm (F₀.map (algebraMap ℤ ℚ))
      (F₁.map (algebraMap ℤ ℚ)) r).1 ≠ 0) (hjk : j + 2 ≤ k) :
    let FQ₀ := F₀.map (algebraMap ℤ ℚ)
    let FQ₁ := F₁.map (algebraMap ℤ ℚ)
    let ti := bezoutSturm FQ₀ FQ₁ (j + 2)
    let ci := ti.1.leadingCoeff
    let n := FQ₀.natDegree + 1
    let M := (2 * n * H) ^ (2 * n)
    (ti.2.2.leadingCoeff / ci).height ≤ M ∧
      ∀ r, ((C ci⁻¹ * ti.1).coeff r).height ≤ 2 * n * M * H := by
  set FQ₀ := F₀.map (algebraMap ℤ ℚ) with hFQ₀
  set FQ₁ := F₁.map (algebraMap ℤ ℚ) with hFQ₁
  obtain ⟨_, hu_deg, hv0, hv_deg, -, hd_lt_δ, hδ_le_d1, hbez, hdet_prev⟩ :=
    bezoutSturm_uv_props hd10 hpos hjk
  have hci0 : (bezoutSturm FQ₀ FQ₁ (j + 2)).1.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (hpos (j + 2) hjk)
  set ti := bezoutSturm FQ₀ FQ₁ (j + 2)
  set t1 := bezoutSturm FQ₀ FQ₁ (j + 1)
  set ci := ti.1.leadingCoeff
  set δ := t1.1.natDegree
  let nu := FQ₁.natDegree - δ + 1
  let nv := FQ₀.natDegree - δ + 1
  let B : Fin (nu + nv) → ℤ[X] :=
    Fin.addCases (fun a => X ^ (a : ℕ) * F₀) (fun b => X ^ (b : ℕ) * F₁)
  have hB (l : Fin (nu + nv)) (m : ℕ) : Int.natAbs ((B l).coeff m) ≤ H := by
    refine Fin.addCases (motive := fun l => Int.natAbs ((B l).coeff m) ≤ H)
      (fun _ => ?_) (fun _ => ?_) l <;>
      simp only [B, Fin.addCases_left, Fin.addCases_right, coeff_X_pow_mul'] <;>
      split_ifs <;> simp [hF₀, hF₁]
  have hcomb (z : Fin (nu + nv) → ℚ) (m : ℕ) : ∑ l, algebraMap ℤ ℚ ((B l).coeff m) * z l =
      (ofFn nu (z ∘ Fin.castAdd nv) * FQ₀ + ofFn nv (z ∘ Fin.natAdd nu) * FQ₁).coeff m := by
    simp only [Fin.sum_univ_add, ofFn_eq_sum_monomial, ← C_mul_X_pow_eq_monomial, Finset.sum_mul,
      coeff_add, finsetSum_coeff, mul_assoc, coeff_C_mul, ← coeff_map, B, Fin.addCases_left,
      Fin.addCases_right, Function.comp_apply, Polynomial.map_mul, Polynomial.map_pow, map_X,
      ← hFQ₀, ← hFQ₁, mul_comm (z _)]
  let row (r : Fin (nu + nv)) : ℕ := match r.val with | 0 => ti.1.natDegree | k + 1 => δ + k
  let M : Matrix (Fin (nu + nv)) (Fin (nu + nv)) ℤ := fun r l => (B l).coeff (row r)
  let xSol : Fin (nu + nv) → ℚ :=
    Fin.addCases (toFn nu (C ci⁻¹ * ti.2.1)) (toFn nv (C ci⁻¹ * ti.2.2))
  have hxSol : ofFn nu (xSol ∘ Fin.castAdd nv) * FQ₀ + ofFn nv (xSol ∘ Fin.natAdd nu) * FQ₁ =
      C ci⁻¹ * ti.1 := by
    simp only [xSol, Function.comp_def, Fin.addCases_left, Fin.addCases_right,
      ofFn_comp_toFn_eq_id_of_natDegree_lt
        ((natDegree_C_mul (inv_ne_zero hci0)).trans_lt (show ti.2.1.natDegree < nu by omega)),
      ofFn_comp_toFn_eq_id_of_natDegree_lt
        ((natDegree_C_mul (inv_ne_zero hci0)).trans_lt (show ti.2.2.natDegree < nv by omega))]
    linear_combination C ci⁻¹ * hbez
  have hxSol_sys : (M.map (algebraMap ℤ ℚ)) *ᵥ xSol =
      (algebraMap ℤ ℚ) ∘ (fun r => if r = ⟨0, by omega⟩ then (1 : ℤ) else 0) := funext fun
    | ⟨0, _⟩ => (hcomb xSol _).trans <| by simp [row, hxSol, ci, inv_mul_cancel₀ hci0]
    | ⟨k + 1, _⟩ => (hcomb xSol _).trans <| by
        simp [row, hxSol, coeff_eq_zero_of_natDegree_lt (show ti.1.natDegree < δ + k by omega)]
  have hinj (z : Fin (nu + nv) → ℚ) (hz : (M.map (algebraMap ℤ ℚ)) *ᵥ z = 0) : z = 0 := by
    set u := ofFn nu (z ∘ Fin.castAdd nv)
    set v := ofFn nv (z ∘ Fin.natAdd nu)
    set W := u * FQ₀ + v * FQ₁
    have hu_le : u.natDegree ≤ FQ₁.natDegree - δ :=
      Nat.lt_succ_iff.mp (ofFn_natDegree_lt (by omega) _)
    have hv_le : v.natDegree ≤ FQ₀.natDegree - δ :=
      Nat.lt_succ_iff.mp (ofFn_natDegree_lt (by omega) _)
    have hWd : W.natDegree ≤ δ - 1 := natDegree_le_iff_coeff_eq_zero.2 fun m hm =>
      if hmD : m ≤ FQ₀.natDegree + FQ₁.natDegree - δ then
        (hcomb z m).symm.trans <|
          (Nat.add_sub_of_le (by omega) : row ⟨m - δ + 1, by omega⟩ = m) ▸
            congrFun hz ⟨m - δ + 1, by omega⟩
      else coeff_eq_zero_of_natDegree_lt
        ((by nat_degree : W.natDegree ≤ FQ₀.natDegree + FQ₁.natDegree - δ).trans_lt (by omega))
    have huv : u * ti.2.2 = v * ti.2.1 := sub_eq_zero.1 <| by_contra fun hne =>
      Nat.not_lt.mpr (natDegree_mul hne h0 ▸ Nat.le_add_left _ _) <|
        (show (u * ti.2.2 - v * ti.2.1) * FQ₀ = ti.2.2 * W - v * ti.1 by
          linear_combination -v * hbez) ▸ by nat_degree
    set q := t1.2.1 * v - t1.2.2 * u
    have hv_fac : v = ti.2.2 * q := by linear_combination -v * hdet_prev + t1.2.2 * huv
    have hu_fac : u = ti.2.1 * q :=
      mul_right_cancel₀ hv0 (by linear_combination huv + ti.2.1 * hv_fac)
    have hq0 : q = 0 := by_contra fun hq =>
      leadingCoeff_ne_zero.mpr (mul_ne_zero hq (hpos _ hjk)) <| by
        rw [← coeff_natDegree, natDegree_mul hq (hpos _ hjk),
          show q.natDegree = 0 by linarith [hv_fac ▸ natDegree_mul hv0 hq], zero_add,
          show q * ti.1 = W by linear_combination -(FQ₀ * hu_fac) - FQ₁ * hv_fac - q * hbez]
        exact (hcomb z _).symm.trans (congrFun hz ⟨0, by omega⟩)
    exact funext <| Fin.addCases (motive := fun l => z l = 0)
      (congrFun (injective_ofFn nu
        ((hu_fac.trans (by rw [hq0, mul_zero])).trans (ofFn nu).map_zero.symm)))
      (congrFun (injective_ofFn nv
        ((hv_fac.trans (by rw [hq0, mul_zero])).trans (ofFn nv).map_zero.symm)))
  obtain ⟨hx_h, hsum_h⟩ := exists_cramer_rep_of_inj_mulVec (N := 2 * (FQ₀.natDegree + 1))
    (by simp [nu, nv]) ((Fintype.card_fin _).trans_le (by omega)) hH M _ (fun _ l => hB l _)
    (fun r => by split_ifs <;> omega) xSol hxSol_sys hinj
  exact ⟨(show ti.2.2.leadingCoeff / ci = xSol (Fin.natAdd nu ⟨FQ₀.natDegree - δ, by omega⟩) by
      simp only [xSol, Fin.addCases_right, toFn, LinearMap.pi_apply, lcoeff_apply, coeff_C_mul,
        ← hv_deg, coeff_natDegree, div_eq_inv_mul]) ▸ hx_h _,
    fun r => (hxSol ▸ hcomb xSol r) ▸ hsum_h (fun l => (B l).coeff r) fun l => hB l r⟩

/-! ### Part 4: Leading-coefficient telescoping and `hasCoeffBitBound_of_mem_sturmSeqList` -/

/-- Explicit polynomial bit-length upper bound `8 * (n + 1) ^ 3 * (B + 1)` on every entry of
`sturmSeqList cs` when `cs.length = n` and `HasCoeffBitBound B cs`. -/
@[expose] def sturmBitBound (n B : ℕ) : ℕ :=
  8 * (n + 1) ^ 3 * (B + 1)

private theorem bezoutSturm_leadingCoeff_bound {F₀ F₁ : ℤ[X]} {H : ℕ} (hH : 1 ≤ H)
    (hF₀ : ∀ m, Int.natAbs (F₀.coeff m) ≤ H) (hF₁ : ∀ m, Int.natAbs (F₁.coeff m) ≤ H)
    (h0 : F₀.map (algebraMap ℤ ℚ) ≠ 0)
    (hd10 : (F₁.map (algebraMap ℤ ℚ)).natDegree < (F₀.map (algebraMap ℤ ℚ)).natDegree)
    {k : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm (F₀.map (algebraMap ℤ ℚ))
      (F₁.map (algebraMap ℤ ℚ)) r).1 ≠ 0) :
    let FQ₀ := F₀.map (algebraMap ℤ ℚ)
    let FQ₁ := F₁.map (algebraMap ℤ ℚ)
    let n := FQ₀.natDegree + 1
    let M := (2 * n * H) ^ (2 * n)
    ∀ i ≤ k, (bezoutSturm FQ₀ FQ₁ i).1.leadingCoeff.height ≤ H * M ^ i := by
  dsimp only
  set FQ₀ := F₀.map (algebraMap ℤ ℚ)
  set FQ₁ := F₁.map (algebraMap ℤ ℚ)
  set M := (2 * (FQ₀.natDegree + 1) * H) ^ (2 * (FQ₀.natDegree + 1))
  have hHM : H ≤ M := (Nat.le_mul_of_pos_left H (by omega)).trans (Nat.le_self_pow (by omega) _)
  exact fun i => Nat.strongRecOn i fun
    | 0, _, _ => by
        rw [pow_zero, mul_one]
        exact height_coeff_map_le hF₀ hH _
    | 1, _, _ => (height_coeff_map_le hF₁ hH _).trans
        (Nat.le_mul_of_pos_right H (Nat.one_le_pow _ _ (hH.trans hHM)))
    | j + 2, ih, hik => by
      obtain ⟨_, _, hv_ne, _, hlc, -, -, -, -⟩ := bezoutSturm_uv_props hd10 hpos hik
      set e := bezoutSturm FQ₀ FQ₁
      have hcj1_ne := leadingCoeff_ne_zero.mpr (hpos (j + 1) (by omega))
      have hvT1 : ((e (j + 1)).2.2.leadingCoeff / (e (j + 1)).1.leadingCoeff).height ≤ M :=
        match j with
        | 0 => by
          rw [show (e 1).2.2 = 1 from rfl, leadingCoeff_one, one_div, Rat.height_inv hcj1_ne]
          exact (height_coeff_map_le hF₁ hH _).trans hHM
        | j' + 1 =>
          (normalized_bezoutSturm_cramer hH hF₀ hF₁ h0 hd10 hpos (j := j') (by omega)).1
      rw [show (e (j + 2)).1.leadingCoeff = (e j).1.leadingCoeff *
          ((e (j + 1)).2.2.leadingCoeff / (e (j + 1)).1.leadingCoeff /
            ((e (j + 2)).2.2.leadingCoeff / (e (j + 2)).1.leadingCoeff)) by
        field_simp [hcj1_ne, leadingCoeff_ne_zero.mpr (hpos (j + 2) hik),
          leadingCoeff_ne_zero.mpr hv_ne]
        linear_combination hlc]
      exact (Rat.height_mul_le _ _).trans <|
        (Nat.mul_le_mul (ih j (by omega) (by omega)) ((Rat.height_div_le _ _).trans
          (Nat.mul_le_mul hvT1
            (normalized_bezoutSturm_cramer hH hF₀ hF₁ h0 hd10 hpos hik).1))).trans_eq (by ring)

/-- Every coefficient of every remainder `E_k` of the extended Sturm sequence of `(F₀, F₁)` has
height at most `(2 n H) ^ (2 + 2 n²)`: `E_k = c_k Ẽ_k`, with `c_k` bounded by telescoping and `Ẽ_k`
by Cramer's rule. -/
private theorem bezoutSturm_coeff_height_le {F₀ F₁ : ℤ[X]} {H : ℕ} (hH : 1 ≤ H)
    (hF₀ : ∀ m, Int.natAbs (F₀.coeff m) ≤ H) (hF₁ : ∀ m, Int.natAbs (F₁.coeff m) ≤ H)
    (h0 : F₀.map (algebraMap ℤ ℚ) ≠ 0) {k : ℕ}
    (hd10 : 1 ≤ k →
      (F₁.map (algebraMap ℤ ℚ)).natDegree < (F₀.map (algebraMap ℤ ℚ)).natDegree)
    (hpos : ∀ r ≤ k, (bezoutSturm (F₀.map (algebraMap ℤ ℚ))
      (F₁.map (algebraMap ℤ ℚ)) r).1 ≠ 0) (r : ℕ) :
    let n := (F₀.map (algebraMap ℤ ℚ)).natDegree + 1
    ((bezoutSturm (F₀.map (algebraMap ℤ ℚ)) (F₁.map (algebraMap ℤ ℚ)) k).1.coeff r).height ≤
      (2 * n * H) ^ (2 + 2 * n * n) := by
  extract_lets n
  set M := (2 * n * H) ^ (2 * n)
  have hHK : H ≤ (2 * n * H) ^ (2 + 2 * n * n) :=
    (Nat.le_mul_of_pos_left H (by omega)).trans (Nat.le_self_pow (by omega) _)
  rcases k with _ | _ | j
  · exact (height_coeff_map_le hF₀ hH r).trans hHK
  · exact (height_coeff_map_le hF₁ hH r).trans hHK
  · have hd10 := hd10 (by omega)
    have hj := bezoutSturm_index_le_natDegree hd10 hpos (j + 2) le_rfl
    set E := (bezoutSturm (F₀.map (algebraMap ℤ ℚ)) (F₁.map (algebraMap ℤ ℚ)) (j + 2)).1
    rw [show E.coeff r = E.leadingCoeff * (C E.leadingCoeff⁻¹ * E).coeff r by
      rw [coeff_C_mul, mul_inv_cancel_left₀ (leadingCoeff_ne_zero.mpr (hpos (j + 2) le_rfl))]]
    refine (Rat.height_mul_le _ _).trans <|
      (Nat.mul_le_mul (bezoutSturm_leadingCoeff_bound hH hF₀ hF₁ h0 hd10 hpos (j + 2) le_rfl)
        ((normalized_bezoutSturm_cramer hH hF₀ hF₁ h0 hd10 hpos le_rfl).2 r)).trans ?_
    exact (show H * M ^ (j + 2) * (2 * n * M * H) = (2 * n) * (H ^ 2 * M ^ (j + 3)) by ring) ▸
      (Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) (2 * n))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
          (Nat.one_le_pow (2 * n) (2 * n * H) (by positivity))
          (show j + 3 ≤ n by omega)))).trans_eq <| by
        rw [pow_add _ 2, mul_pow (2 * n) H 2, pow_mul _ (2 * n) n, mul_assoc ((2 * n) ^ 2)]

/-- **Polynomial coefficient bit-length bound for rational Sturm sequences**: if `cs : List ℚ`
satisfies `HasCoeffBitBound B cs`, then every polynomial `f ∈ sturmSeqList cs` satisfies
`HasCoeffBitBound (sturmBitBound cs.length B) f`. -/
theorem hasCoeffBitBound_of_mem_sturmSeqList {B : ℕ} {cs : List ℚ} (hB : HasCoeffBitBound B cs)
    {f : List ℚ} (hf : f ∈ sturmSeqList cs) :
    HasCoeffBitBound (sturmBitBound cs.length B) f := by
  classical
  have hcs0 : ofCoeffList cs ≠ 0 := fun h => by
    simp [sturmSeqList, (CoeffList.trim_eq_nil_iff cs).mpr h] at hf
  let pList := CoeffList.trim cs
  let n := cs.length
  let D := (clearDenomsList pList).1
  let F₀ : ℤ[X] := ofCoeffList (clearDenomsList pList).2
  let FQ₀ : ℚ[X] := F₀.map (algebraMap ℤ ℚ)
  have hDQ_ne : (D : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (one_le_clearDenomsList_fst pList))
  have hFQ₀_eq : FQ₀ = C (D : ℚ) * ofCoeffList pList := ofCoeffList_clearDenomsList pList
  have hFQ₀_ne : FQ₀ ≠ 0 :=
    hFQ₀_eq ▸ mul_ne_zero (C_ne_zero.mpr hDQ_ne) ((CoeffList.ofCoeffList_trim cs).symm ▸ hcs0)
  have hn0 : FQ₀.natDegree + 1 ≤ n := by
    rw [hFQ₀_eq, natDegree_C_mul hDQ_ne, CoeffList.ofCoeffList_trim,
      ← CoeffList.length_trim_eq_natDegree_add_one hcs0]
    exact CoeffList.length_trim_le cs
  generalize hH_def : 2 ^ (n + (n + 1) * B) = H
  have hH : 1 ≤ H := hH_def ▸ Nat.one_le_two_pow
  have hF₀ (m : ℕ) : Int.natAbs (F₀.coeff m) ≤ 2 ^ ((n + 1) * B) := by
    rw [coeff_ofCoeffList, List.getD_eq_getElem?_getD]
    exact match hm : (clearDenomsList pList).2[m]? with
      | none => Nat.zero_le _
      | some z => (natAbs_le_of_mem_clearDenomsList hB.trim (List.mem_of_getElem? hm)).trans
          (Nat.pow_le_pow_right zero_lt_two
            (Nat.mul_le_mul_right B (Nat.succ_le_succ (CoeffList.length_trim_le cs))))
  have hF₁_H (m : ℕ) : Int.natAbs ((derivative F₀).coeff m) ≤ H := by
    rw [coeff_derivative, Int.natAbs_mul, ← hH_def, pow_add, mul_comm (2 ^ n)]
    exact (eq_or_ne (F₀.coeff (m + 1)) 0).elim (fun h => by simp [h]) fun h =>
      Nat.mul_le_mul (hF₀ _) <| (show ((m : ℤ) + 1).natAbs = m + 1 from rfl) ▸
        ((le_natDegree_of_ne_zero h).trans (Nat.le_of_lt <|
          natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) Int.cast_injective F₀ ▸ hn0)).trans
          Nat.lt_two_pow_self.le
  obtain ⟨i, hsi, hpos⟩ := mem_sturmSeq_exists_bezoutSturm
    (FQ₁ := (derivative F₀).map (algebraMap ℤ ℚ)) (s := C (D : ℚ) * ofCoeffList f) hFQ₀_ne (by
      rw [← derivative_map, show F₀.map (algebraMap ℤ ℚ) = FQ₀ from rfl, hFQ₀_eq,
        derivative_C_mul, Polynomial.sturmSeq_mul_left (C_ne_zero.mpr hDQ_ne),
        CoeffList.ofCoeffList_trim cs, ← sturmSeqList_map_ofCoeffList cs]
      exact List.mem_map_of_mem (List.mem_map_of_mem hf))
  have hE := bezoutSturm_coeff_height_le hH
    (fun m => hH_def ▸ (hF₀ m).trans (Nat.pow_le_pow_right zero_lt_two (by omega)))
    hF₁_H hFQ₀_ne (fun hi => (derivative_map F₀ (algebraMap ℤ ℚ)).symm ▸
      natDegree_derivative_lt fun h => hpos 1 hi
        ((derivative_map F₀ (algebraMap ℤ ℚ)).symm.trans (derivative_of_natDegree_zero h))) hpos
  set n0 := FQ₀.natDegree + 1
  have hK : (2 * n0 * H) ^ (2 + 2 * n0 * n0) * H ≤ 2 ^ sturmBitBound n B :=
    (pow_succ (2 * n0 * H) _ ▸ Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left H (by omega))).trans <|
      (Nat.pow_le_pow_left (hH_def ▸ (Nat.mul_le_mul_right (2 ^ (n + (n + 1) * B))
        (show 2 * n0 ≤ 2 ^ (n + 1) from Nat.pow_succ 2 n ▸
          (show 2 * n0 ≤ 2 ^ n * 2 by linarith [@Nat.lt_two_pow_self n]))).trans
        ((pow_add 2 (n + 1) (n + (n + 1) * B)).symm.trans_le (Nat.pow_le_pow_right zero_lt_two
          (show n + 1 + (n + (n + 1) * B) ≤ 2 * (n + 1) * (B + 1) by nlinarith)))) _).trans <|
        (Nat.pow_le_pow_right Nat.one_le_two_pow
          (show 2 + 2 * n0 * n0 + 1 ≤ 3 + 2 * n * n by nlinarith)).trans <|
          (pow_mul 2 (2 * (n + 1) * (B + 1)) (3 + 2 * n * n)).symm.trans_le <|
            Nat.pow_le_pow_right zero_lt_two (show _ ≤ 8 * (n + 1) ^ 3 * (B + 1) by
              nlinarith [Nat.zero_le ((n + 1) * (B + 1) * (2 * n * n + 8 * n + 1))])
  intro _ hq
  obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp hq
  have hD_H : D ≤ H := hH_def ▸ (lcmDens_le_of_bitBound hB.trim).trans
    (Nat.pow_le_pow_right zero_lt_two (by nlinarith [CoeffList.length_trim_le cs]))
  exact (show f[r] = (bezoutSturm FQ₀ ((derivative F₀).map (algebraMap ℤ ℚ)) i).1.coeff r / D by
    rw [← hsi, coeff_C_mul, mul_div_cancel_left₀ _ hDQ_ne, coeff_ofCoeffList,
      List.getD_eq_getElem _ _ hr_lt]) ▸
    max_le_iff.mp ((Rat.height_div_le _ _).trans <|
      (Nat.mul_le_mul (hE r) (by simp [Rat.height, hD_H, hH])).trans hK)

/-! ### Part 5: Unconditional active Sturm-interval count bound -/

/-- **Active Sturm-interval count bound**: for any coefficient list `cs : List ℚ` (including
non-squarefree polynomials) and any pairwise-disjoint ordered list `L : List (ℚ × ℚ)` of intervals
`(u, v]` on each of which `sturmVariationsList (sturmSeqList cs)` drops by at least `2`,
`L.length ≤ 2 * cs.length`. -/
theorem card_active_sturm_intervals_le (cs : List ℚ) (L : List (ℚ × ℚ))
    (hmem : ∀ p ∈ L, p.1 < p.2 ∧
      2 ≤ sturmVariationsList (sturmSeqList cs) p.1 - sturmVariationsList (sturmSeqList cs) p.2)
    (hpair : L.Pairwise (fun p q => p.2 ≤ q.1)) :
    L.length ≤ 2 * cs.length := by
  classical
  rcases eq_or_ne (ofCoeffList cs) 0 with hcs0 | hcs0
  · exact (List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
      simpa [sturmSeqList, (CoeffList.trim_eq_nil_iff cs).mpr hcs0, sturmVariationsList] using
        (hmem p hp).2) ▸ Nat.zero_le _
  · set P : ℝ[X] := (ofCoeffList cs).map (algebraMap ℚ ℝ)
    have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hcs0
    have hex (p : ℚ × ℚ) (hp : p ∈ L) : ∃ r ∈ P.roots.toFinset, (p.1 : ℝ) < r ∧ r ≤ (p.2 : ℝ) := by
      obtain ⟨huv, hdrop⟩ := hmem p hp
      by_cases hgv : (EuclideanDomain.gcd P (derivative P)).eval (p.2 : ℝ) = 0
      · exact ⟨p.2, Multiset.mem_toFinset.mpr ((mem_roots hP0).mpr
          (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hgv).trans (EuclideanDomain.gcd_dvd_left P _)))),
          Rat.cast_lt.mpr huv, le_rfl⟩
      · rw [sturmVariationsList_eq_sturmVariations, sturmVariationsList_eq_sturmVariations] at hdrop
        have hgu : (EuclideanDomain.gcd P (derivative P)).eval (p.1 : ℝ) ≠ 0 := fun h0 => by
          simp [P, sturmVariations_eq_zero_of_gcd_eval_eq_zero h0] at hdrop
        obtain ⟨r, hr⟩ := Finset.card_pos.mp <| Nat.lt_of_lt_of_le two_pos <| by
          rwa [← sturmVariations_sub_eq_card_roots_Ioc_of_gcd_eval_ne_zero hP0
            (Rat.cast_le.mpr huv.le) hgu hgv]
        exact ⟨r, (Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2⟩
    let pick (p : ℚ × ℚ) : ℝ := if h : p ∈ L then (hex p h).choose else 0
    have hpick {p : ℚ × ℚ} (hp : p ∈ L) :
        pick p ∈ P.roots.toFinset ∧ (p.1 : ℝ) < pick p ∧ pick p ≤ (p.2 : ℝ) := by
      simpa only [pick, dite_eq_left hp] using (hex p hp).choose_spec
    have hnodup : (L.map pick).Nodup := ((hpair.imp_of_mem fun hp hq hpq =>
      ((hpick hp).2.2.trans (Rat.cast_le.mpr hpq)).trans_lt (hpick hq).2.1).map pick
        fun _ _ h => h).imp ne_of_lt
    have hle : L.length ≤ (ofCoeffList cs).natDegree := by
      rw [← List.length_map pick, ← List.toFinset_card_of_nodup hnodup,
        ← natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
      exact (Finset.card_le_card fun _ hr =>
        let ⟨_, hp, h⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
        h ▸ (hpick hp).1).trans ((Multiset.toFinset_card_le _).trans (card_roots' P))
    linarith [CoeffList.length_trim_eq_natDegree_add_one hcs0, CoeffList.length_trim_le cs]

end Cslib.RealRoot
