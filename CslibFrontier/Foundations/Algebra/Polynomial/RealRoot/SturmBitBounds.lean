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
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Data.List.GetD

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
  rw [coeff_map, eq_intCast]
  exact max_le (by simpa only [Rat.num_intCast] using hF m)
    (by simpa only [Rat.den_intCast] using hH)

private theorem int_det_natAbs_le {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ℕ}
    (K : Matrix ι ι ℤ) (hK : ∀ i j, Int.natAbs (K i j) ≤ H) :
    Int.natAbs K.det ≤ (Fintype.card ι * H) ^ Fintype.card ι := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (x := (H : ℤ)) fun i j => by
    simpa only [AbsoluteValue.abs_apply, Int.abs_eq_natAbs, Nat.cast_le] using hK i j
  simp only [AbsoluteValue.abs_apply, Int.abs_eq_natAbs, nsmul_eq_mul] at h
  calc K.det.natAbs ≤ (Fintype.card ι).factorial * H ^ Fintype.card ι := by exact_mod_cast h
    _ ≤ _ := by rw [mul_pow]; gcongr; exact Nat.factorial_le_pow _

/-- An injective integer system `S *ᵥ x = rhs` (over `ℚ`) with entries bounded by `H` has its
solution written as `nums / d` with `d ≠ 0` and `|d|, |nums j| ≤ (N * H) ^ N`, `N` the number of
unknowns: Cramer's rule on a nonsingular square minor. -/
private theorem exists_cramer_rep_of_inj_mulVec {R H : ℕ} {ι : Type*} [Fintype ι]
    (S : Matrix (Fin R) ι ℤ) (rhs : Fin R → ℤ)
    (hS : ∀ r j, Int.natAbs (S r j) ≤ H) (hrhs : ∀ r, Int.natAbs (rhs r) ≤ H)
    (x : ι → ℚ) (hx : (S.map (algebraMap ℤ ℚ)) *ᵥ x = (algebraMap ℤ ℚ) ∘ rhs)
    (hinj : ∀ z : ι → ℚ, (S.map (algebraMap ℤ ℚ)) *ᵥ z = 0 → z = 0) :
    ∃ (d : ℤ) (nums : ι → ℤ),
      d ≠ 0 ∧ Int.natAbs d ≤ (Fintype.card ι * H) ^ Fintype.card ι ∧
      (∀ j, Int.natAbs (nums j) ≤ (Fintype.card ι * H) ^ Fintype.card ι) ∧
      (∀ j, x j = (nums j : ℚ) / (d : ℚ)) := by
  classical
  let SQ : Matrix (Fin R) ι ℚ := S.map (algebraMap ℤ ℚ)
  have hrank : SQ.rank = Fintype.card ι := by
    have hf := Matrix.rank_add_finrank_ker_mulVecLin SQ
    rwa [LinearMap.ker_eq_bot'.2 hinj, finrank_bot, add_zero] at hf
  obtain ⟨r0, c0, -, hc0, hdet0⟩ := Matrix.exists_submatrix_det_ne_zero SQ
  let e : Fin SQ.rank ≃ ι := Equiv.ofBijective c0
    ((Fintype.bijective_iff_injective_and_card c0).2 ⟨hc0, by rw [Fintype.card_fin, hrank]⟩)
  let M : Matrix ι ι ℤ := S.submatrix (r0 ∘ e.symm) id
  have hM : ∀ i j, Int.natAbs (M i j) ≤ H := fun i j => hS _ j
  have hd0 : M.det ≠ 0 := fun h0 => hdet0 <| by
    have hsub : SQ.submatrix r0 c0 = (M.map (algebraMap ℤ ℚ)).submatrix e e := by
      ext i j; simp [SQ, M, e]
    rw [hsub, det_submatrix_equiv_self, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0,
      map_zero]
  have hcr := map_cramer_eq_det_smul (algebraMap ℤ ℚ) (A := M) (b := rhs ∘ r0 ∘ e.symm)
    (y := x) (funext fun i => congrFun hx (r0 (e.symm i)))
  refine ⟨M.det, M.cramer (rhs ∘ r0 ∘ e.symm), hd0, int_det_natAbs_le M hM, fun j => ?_,
    fun j => ?_⟩
  · rw [cramer_apply]
    exact int_det_natAbs_le _ fun i k => by
      rw [updateCol_apply]; split_ifs; exacts [hrhs _, hM i k]
  · have hj := congrFun hcr j
    simp only [Pi.smul_apply, smul_eq_mul, eq_intCast] at hj
    rw [hj, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hd0)]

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
      t.2.1 * t1.2.2 - t1.2.1 * t.2.2 = 1 := by
  intro k
  induction k with
  | zero =>
    dsimp only [bezoutSturm]
    exact ⟨by ring, by ring, by ring⟩
  | succ k ih =>
    obtain ⟨hbez0, hbez1, hdet0⟩ := ih
    dsimp only [bezoutSturm] at hbez0 hbez1 hdet0 ⊢
    set t0 := bezoutSturm FQ₀ FQ₁ k
    set t1 := bezoutSturm FQ₀ FQ₁ (k + 1)
    have hdiv := EuclideanDomain.div_add_mod (-t0.1) t1.1
    refine ⟨hbez1, ?_, ?_⟩
    · linear_combination -((-t0.1) / t1.1) * hbez1 - hbez0 - hdiv
    · linear_combination hdet0

private theorem mem_sturmSeq_bezoutSturm_aux (FQ₀ FQ₁ : ℚ[X]) :
    ∀ (m k : ℕ),
      (bezoutSturm FQ₀ FQ₁ k).1 ≠ 0 →
      (if (bezoutSturm FQ₀ FQ₁ (k + 1)).1 = 0 then 0
        else (bezoutSturm FQ₀ FQ₁ (k + 1)).1.natDegree + 1) ≤ m →
      (∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0) →
      ∀ s ∈ (open Classical in
          Polynomial.sturmSeq (bezoutSturm FQ₀ FQ₁ k).1 (bezoutSturm FQ₀ FQ₁ (k + 1)).1),
        ∃ i, k ≤ i ∧ s = (bezoutSturm FQ₀ FQ₁ i).1 ∧ ∀ r ≤ i, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0 := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k hk0 hm hall s hs
    by_cases hk1 : (bezoutSturm FQ₀ FQ₁ (k + 1)).1 = 0
    · rw [hk1, Polynomial.sturmSeq_zero_right, ite_eq_right hk0, List.mem_singleton] at hs
      exact ⟨k, le_rfl, hs, hall⟩
    · rw [ite_eq_right hk1] at hm
      rw [Polynomial.sturmSeq_cons hk0, List.mem_cons] at hs
      rcases hs with rfl | hs_tail
      · exact ⟨k, le_rfl, rfl, hall⟩
      · have hall' : ∀ r ≤ k + 1, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0 := fun r hr =>
          (Nat.of_le_succ hr).elim (hall r) (· ▸ hk1)
        have hlt : (if (bezoutSturm FQ₀ FQ₁ (k + 2)).1 = 0 then 0
            else (bezoutSturm FQ₀ FQ₁ (k + 2)).1.natDegree + 1) < m := by
          split_ifs with hk2
          · omega
          · have hdeg := natDegree_lt_natDegree hk2
              (degree_mod_lt (-(bezoutSturm FQ₀ FQ₁ k).1) hk1)
            change (bezoutSturm FQ₀ FQ₁ (k + 2)).1.natDegree < _ at hdeg
            omega
        obtain ⟨i, hki, hsi, hall_i⟩ := ih _ hlt (k + 1) hk1 le_rfl hall' s hs_tail
        exact ⟨i, Nat.le_of_succ_le hki, hsi, hall_i⟩

private theorem mem_sturmSeq_exists_bezoutSturm {FQ₀ FQ₁ s : ℚ[X]} (h0 : FQ₀ ≠ 0)
    (hs : s ∈ (open Classical in Polynomial.sturmSeq FQ₀ FQ₁)) :
    ∃ i, s = (bezoutSturm FQ₀ FQ₁ i).1 ∧ ∀ r ≤ i, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0 := by
  obtain ⟨i, _, hsi, hall⟩ :=
    mem_sturmSeq_bezoutSturm_aux FQ₀ FQ₁
      (if FQ₁ = 0 then 0 else FQ₁.natDegree + 1) 0 h0 le_rfl
      (fun r hr => by obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr; exact h0) s hs
  exact ⟨i, hsi, hall⟩

private theorem bezoutSturm_natDegree_lt {FQ₀ FQ₁ : ℚ[X]} (hd10 : FQ₁.natDegree < FQ₀.natDegree)
    {k : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0) :
    ∀ i, 1 ≤ i → i ≤ k →
      (bezoutSturm FQ₀ FQ₁ i).1.natDegree < (bezoutSturm FQ₀ FQ₁ (i - 1)).1.natDegree := by
  intro i hi1 hik
  rcases i with _ | _ | j
  · omega
  · simpa only [Nat.add_sub_cancel, bezoutSturm] using hd10
  · change (-(bezoutSturm FQ₀ FQ₁ j).1 % (bezoutSturm FQ₀ FQ₁ (j + 1)).1).natDegree <
      (bezoutSturm FQ₀ FQ₁ (j + 1)).1.natDegree
    exact natDegree_lt_natDegree (hpos (j + 2) hik)
      (degree_mod_lt _ (hpos (j + 1) (by omega)))

private theorem bezoutSturm_natDegree_le_d1 {FQ₀ FQ₁ : ℚ[X]}
    (hd10 : FQ₁.natDegree < FQ₀.natDegree)
    {k : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0) :
    ∀ i, 1 ≤ i → i ≤ k → (bezoutSturm FQ₀ FQ₁ i).1.natDegree ≤ FQ₁.natDegree := by
  intro i hi1
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  induction m with
  | zero => intro _; exact le_rfl
  | succ m ih =>
    intro hmk
    exact (bezoutSturm_natDegree_lt hd10 hpos (m + 2) (by omega) hmk).le.trans
      (ih (by omega) (by omega))

private theorem bezoutSturm_index_le_natDegree {FQ₀ FQ₁ : ℚ[X]}
    (hd10 : FQ₁.natDegree < FQ₀.natDegree)
    {k : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0) :
    ∀ i ≤ k, (bezoutSturm FQ₀ FQ₁ i).1.natDegree + i ≤ FQ₀.natDegree := by
  intro i
  induction i with
  | zero => intro _; simp only [bezoutSturm, add_zero, le_refl]
  | succ i ih =>
    intro hik
    have hlt := bezoutSturm_natDegree_lt hd10 hpos (i + 1) (Nat.succ_pos i) hik
    have hprev := ih (Nat.le_of_succ_le hik)
    simp only [Nat.add_sub_cancel] at hlt
    omega

private theorem bezoutSturm_quot_props {FQ₀ FQ₁ : ℚ[X]} (hd10 : FQ₁.natDegree < FQ₀.natDegree)
    {k j : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0) (hjk : j + 2 ≤ k) :
    let e0 := (bezoutSturm FQ₀ FQ₁ j).1
    let e1 := (bezoutSturm FQ₀ FQ₁ (j + 1)).1
    let q := -((-e0) / e1)
    q ≠ 0 ∧ q.natDegree = e0.natDegree - e1.natDegree ∧
      q.leadingCoeff * e1.leadingCoeff = e0.leadingCoeff := by
  dsimp only
  set e0 := (bezoutSturm FQ₀ FQ₁ j).1
  set e1 := (bezoutSturm FQ₀ FQ₁ (j + 1)).1
  set e2 := (bezoutSturm FQ₀ FQ₁ (j + 2)).1
  set q := -((-e0) / e1)
  have he0 : e0 ≠ 0 := hpos j (by omega)
  have he1 : e1 ≠ 0 := hpos (j + 1) (by omega)
  have hdeg10 : e1.natDegree < e0.natDegree :=
    bezoutSturm_natDegree_lt hd10 hpos (j + 1) (Nat.succ_pos j) (by omega)
  have hdeg21 : e2.degree < e1.degree := degree_mod_lt (-e0) he1
  have hdeg10' : e1.degree < e0.degree := degree_lt_degree hdeg10
  have hdeg20 : e2.degree < e0.degree := lt_trans hdeg21 hdeg10'
  have heq : e0 + e2 = q * e1 := by
    have hdiv := EuclideanDomain.div_add_mod (-e0) e1
    change e1 * ((-e0) / e1) + e2 = -e0 at hdiv
    dsimp only [q]
    linear_combination hdiv
  have hsum_ne : e0 + e2 ≠ 0 := fun h0 => he0 <| degree_eq_bot.1 <| by
    rw [← degree_add_eq_left_of_degree_lt hdeg20, h0, degree_zero]
  have hq0 : q ≠ 0 := fun h0 => hsum_ne (by rw [heq, h0, zero_mul])
  have hnat_eq : (e0 + e2).natDegree = e0.natDegree := natDegree_add_eq_left_of_degree_lt hdeg20
  have hlc_eq : (e0 + e2).leadingCoeff = e0.leadingCoeff := by
    rw [add_comm]; exact leadingCoeff_add_of_degree_lt hdeg20
  rw [heq, natDegree_mul hq0 he1] at hnat_eq
  rw [heq, leadingCoeff_mul] at hlc_eq
  exact ⟨hq0, by omega, hlc_eq⟩

private theorem sub_ne_zero_and_natDegree_and_leadingCoeff {p r : ℚ[X]} (hp : p ≠ 0)
    (hlt : r.degree < p.degree) :
    p - r ≠ 0 ∧ (p - r).natDegree = p.natDegree ∧ (p - r).leadingCoeff = p.leadingCoeff := by
  have hdeg := degree_sub_eq_left_of_degree_lt hlt
  exact ⟨fun h0 => hp (degree_eq_bot.1 (by rw [← hdeg, h0, degree_zero])),
    natDegree_eq_of_degree_eq hdeg, leadingCoeff_sub_of_degree_lt hlt⟩

private theorem bezoutSturm_uv_props {FQ₀ FQ₁ : ℚ[X]} (hd10 : FQ₁.natDegree < FQ₀.natDegree)
    {k : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm FQ₀ FQ₁ r).1 ≠ 0) :
    ∀ i, 2 ≤ i → i ≤ k →
      let ti := bezoutSturm FQ₀ FQ₁ i
      let ti1 := bezoutSturm FQ₀ FQ₁ (i - 1)
      let ti2 := bezoutSturm FQ₀ FQ₁ (i - 2)
      ti.2.1 ≠ 0 ∧ ti.2.1.natDegree = FQ₁.natDegree - ti1.1.natDegree ∧
      ti.2.2 ≠ 0 ∧ ti.2.2.natDegree = FQ₀.natDegree - ti1.1.natDegree ∧
      ti.2.2.leadingCoeff * ti1.1.leadingCoeff = ti2.1.leadingCoeff * ti1.2.2.leadingCoeff := by
  intro i hi2
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m
    · intro hik
      obtain ⟨hq0, hq_deg, hq_lc⟩ := bezoutSturm_quot_props (j := 0) hd10 hpos hik
      rw [show (0 + 2 - 1 : ℕ) = 1 from rfl, show (0 + 2 - 2 : ℕ) = 0 from rfl]
      dsimp only [Nat.zero_add, bezoutSturm] at hq0 hq_deg hq_lc ⊢
      refine ⟨by simp, by simp, ?_, ?_, ?_⟩
      · simpa only [mul_one, sub_zero] using hq0
      · simpa only [mul_one, sub_zero] using hq_deg
      · simpa only [mul_one, sub_zero, leadingCoeff_one] using hq_lc
    · intro hik
      have hm2k : m + 2 ≤ k := by omega
      set t0 := bezoutSturm FQ₀ FQ₁ (m + 1) with ht0
      set t1 := bezoutSturm FQ₀ FQ₁ (m + 2) with ht1
      set q := -((-t0.1) / t1.1) with hq
      have hih1 := ih m (Nat.lt_succ_self m) (by omega) hm2k
      rw [show m + 2 - 1 = m + 1 by omega] at hih1
      obtain ⟨hu1_0, hu1_deg, hv1_0, hv1_deg, _⟩ := hih1
      obtain ⟨hq0, hq_deg, hq_lc⟩ := bezoutSturm_quot_props (j := m + 1) hd10 hpos hik
      rw [← ht1] at hu1_0 hu1_deg hv1_0 hv1_deg hq0 hq_deg hq_lc
      rw [← ht0] at hu1_deg hv1_deg hq0 hq_deg hq_lc
      rw [← hq] at hq0 hq_deg hq_lc
      have hdeg_t1_t0 : t1.1.natDegree < t0.1.natDegree :=
        bezoutSturm_natDegree_lt hd10 hpos (m + 2) (by omega) hm2k
      have hdeg_t0_le_d1 : t0.1.natDegree ≤ FQ₁.natDegree :=
        bezoutSturm_natDegree_le_d1 hd10 hpos (m + 1) (by omega) (by omega)
      have hstep (D : ℕ) (hD_ge : t0.1.natDegree ≤ D) (a₀ a₁ : ℚ[X])
          (ha₁ : a₁ ≠ 0) (ha₁_deg : a₁.natDegree = D - t0.1.natDegree)
          (hlt : a₀.degree < (q * a₁).degree) :
          q * a₁ - a₀ ≠ 0 ∧ (q * a₁ - a₀).natDegree = D - t1.1.natDegree ∧
            (q * a₁ - a₀).leadingCoeff = (q * a₁).leadingCoeff := by
        have hqa_ne : q * a₁ ≠ 0 := mul_ne_zero hq0 ha₁
        have hqa_deg : (q * a₁).natDegree = D - t1.1.natDegree := by
          rw [natDegree_mul hq0 ha₁, hq_deg, ha₁_deg]
          omega
        obtain ⟨h1, h2, h3⟩ := sub_ne_zero_and_natDegree_and_leadingCoeff hqa_ne hlt
        exact ⟨h1, h2.trans hqa_deg, h3⟩
      have hdeg_lt_prev (m' D : ℕ) (hm'_eq : m = m' + 1)
          (hD_bound : (bezoutSturm FQ₀ FQ₁ (m' + 1)).1.natDegree ≤ D)
          (a₀ a₁ : ℚ[X]) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0)
          (ha₀_deg : a₀.natDegree = D - (bezoutSturm FQ₀ FQ₁ (m' + 1)).1.natDegree)
          (ha₁_deg : a₁.natDegree = D - t0.1.natDegree) : a₀.degree < (q * a₁).degree := by
        have hprev : t0.1.natDegree < (bezoutSturm FQ₀ FQ₁ (m' + 1)).1.natDegree := by
          dsimp only [t0]
          rw [hm'_eq]
          exact bezoutSturm_natDegree_lt hd10 hpos (m' + 2) (by omega) (by omega)
        rw [degree_eq_natDegree ha₀, degree_eq_natDegree (mul_ne_zero hq0 ha₁),
          natDegree_mul hq0 ha₁, hq_deg, ha₁_deg]
        exact Nat.cast_lt.mpr (by omega)
      have hu0_deg_lt : t0.2.1.degree < (q * t1.2.1).degree := by
        rcases m with _ | m'
        · rw [show t0.2.1 = 0 from rfl, degree_zero, degree_eq_natDegree (mul_ne_zero hq0 hu1_0)]
          exact WithBot.bot_lt_coe _
        · obtain ⟨hu0_ne, hu0_deg, _, _, _⟩ := ih m' (by omega) (by omega) (by omega)
          exact hdeg_lt_prev m' FQ₁.natDegree rfl
            (bezoutSturm_natDegree_le_d1 hd10 hpos (m' + 1) (by omega) (by omega))
            t0.2.1 t1.2.1 hu0_ne hu1_0 hu0_deg hu1_deg
      have hv0_deg_lt : t0.2.2.degree < (q * t1.2.2).degree := by
        rcases m with _ | m'
        · rw [show t0.2.2 = 1 from rfl, degree_one, degree_eq_natDegree (mul_ne_zero hq0 hv1_0),
            natDegree_mul hq0 hv1_0, hq_deg, hv1_deg,
            show (0 : WithBot ℕ) = ((0 : ℕ) : WithBot ℕ) from rfl]
          exact Nat.cast_lt.mpr (by omega)
        · obtain ⟨_, _, hv0_ne, hv0_deg, _⟩ := ih m' (by omega) (by omega) (by omega)
          exact hdeg_lt_prev m' FQ₀.natDegree rfl
            ((bezoutSturm_natDegree_le_d1 hd10 hpos (m' + 1) (by omega) (by omega)).trans hd10.le)
            t0.2.2 t1.2.2 hv0_ne hv1_0 hv0_deg hv1_deg
      obtain ⟨hu2_ne, hu2_deg, _⟩ := hstep FQ₁.natDegree hdeg_t0_le_d1 t0.2.1 t1.2.1 hu1_0
        hu1_deg hu0_deg_lt
      obtain ⟨hv2_ne, hv2_deg, hv2_lc⟩ := hstep FQ₀.natDegree (hdeg_t0_le_d1.trans hd10.le)
        t0.2.2 t1.2.2 hv1_0 hv1_deg hv0_deg_lt
      have hlc_rel : (q * t1.2.2 - t0.2.2).leadingCoeff * t1.1.leadingCoeff =
          t0.1.leadingCoeff * t1.2.2.leadingCoeff := by
        rw [hv2_lc, leadingCoeff_mul]
        linear_combination t1.2.2.leadingCoeff * hq_lc
      dsimp only [Nat.add_sub_cancel]
      exact ⟨hu2_ne, hu2_deg, hv2_ne, hv2_deg, hlc_rel⟩

/-! ### Part 3: Sylvester linear system and normalized Bézout/remainder bounds -/

private noncomputable def polyFromFin {R : Type*} [CommSemiring R] {k : ℕ} (w : Fin k → R) :
    R[X] :=
  ∑ a : Fin k, C (w a) * X ^ a.val

private theorem coeff_polyFromFin {R : Type*} [CommSemiring R] {k : ℕ} (w : Fin k → R) (m : ℕ) :
    (polyFromFin w).coeff m = if hm : m < k then w ⟨m, hm⟩ else 0 := by
  rw [polyFromFin, Polynomial.finsetSum_coeff]
  split_ifs with hm
  · refine (Finset.sum_eq_single ⟨m, hm⟩ (fun a _ hne => ?_) (by simp)).trans ?_
    · rw [coeff_C_mul, coeff_X_pow, ite_eq_right fun h => hne (Fin.ext h.symm), mul_zero]
    · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right fun (h : m = a.val) => hm (h ▸ a.isLt), mul_zero]

private theorem natDegree_polyFromFin_le {R : Type*} [CommSemiring R] {k : ℕ} (w : Fin k → R) :
    (polyFromFin w).natDegree ≤ k - 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun m hm => by rw [coeff_polyFromFin, dite_eq_right (by omega)]

private theorem eq_zero_of_polyFromFin_eq_zero {R : Type*} [CommSemiring R] {k : ℕ}
    {w : Fin k → R} (h : polyFromFin w = 0) : w = 0 :=
  funext fun a => by simpa [coeff_polyFromFin] using congrArg (fun p => p.coeff a) h

private theorem polyFromFin_eq_of_natDegree_lt {R : Type*} [CommSemiring R] {k : ℕ} (p : R[X])
    (hp : p.natDegree < k) :
    polyFromFin (fun a : Fin k => p.coeff a.val) = p := by
  ext m
  rw [coeff_polyFromFin]
  split_ifs with hm
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private theorem normalized_bezoutSturm_cramer {F₀ F₁ : ℤ[X]} {H : ℕ} (hH : 1 ≤ H)
    (hF₀ : ∀ m, Int.natAbs (F₀.coeff m) ≤ H) (hF₁ : ∀ m, Int.natAbs (F₁.coeff m) ≤ H)
    (h0 : F₀.map (algebraMap ℤ ℚ) ≠ 0)
    (hd10 : (F₁.map (algebraMap ℤ ℚ)).natDegree < (F₀.map (algebraMap ℤ ℚ)).natDegree)
    {k i : ℕ} (hpos : ∀ r ≤ k, (bezoutSturm (F₀.map (algebraMap ℤ ℚ))
      (F₁.map (algebraMap ℤ ℚ)) r).1 ≠ 0)
    (hi2 : 2 ≤ i) (hik : i ≤ k) :
    let FQ₀ := F₀.map (algebraMap ℤ ℚ)
    let FQ₁ := F₁.map (algebraMap ℤ ℚ)
    let ti := bezoutSturm FQ₀ FQ₁ i
    let ci := ti.1.leadingCoeff
    let n := FQ₀.natDegree + 1
    let M := (2 * n * H) ^ (2 * n)
    (ti.2.2.leadingCoeff / ci).height ≤ M ∧
      ∀ r, ((C ci⁻¹ * ti.1).coeff r).height ≤ 2 * n * M * H := by
  dsimp only
  obtain ⟨hu0, hu_deg, hv0, hv_deg, -⟩ := bezoutSturm_uv_props hd10 hpos i hi2 hik
  obtain ⟨-, hbez, hdet_prev⟩ :=
    bezoutSturm_rel (F₀.map (algebraMap ℤ ℚ)) (F₁.map (algebraMap ℤ ℚ)) (i - 1)
  rw [show i - 1 + 1 = i by omega] at hbez hdet_prev
  have hd_lt_δ := bezoutSturm_natDegree_lt hd10 hpos i (by omega) hik
  have hδ_le_d1 := bezoutSturm_natDegree_le_d1 hd10 hpos (i - 1) (by omega) (by omega)
  have hci0 := leadingCoeff_ne_zero.mpr (hpos i hik)
  set FQ₀ := F₀.map (algebraMap ℤ ℚ) with hFQ₀
  set FQ₁ := F₁.map (algebraMap ℤ ℚ) with hFQ₁
  set ti := bezoutSturm FQ₀ FQ₁ i
  set ti1 := bezoutSturm FQ₀ FQ₁ (i - 1)
  set d₀ := FQ₀.natDegree
  set d₁ := FQ₁.natDegree
  set d := ti.1.natDegree
  set δ := ti1.1.natDegree
  set M := (2 * (d₀ + 1) * H) ^ (2 * (d₀ + 1))
  -- Unknowns: the coefficients of `Ũ` (`deg < nu`) and `Ṽ` (`deg < nv`); column `inl a` holds
  -- the coefficients of `X ^ a * F₀`, column `inr b` those of `X ^ b * F₁`.
  obtain ⟨nu, hnu⟩ : ∃ nu, nu = d₁ - δ + 1 := ⟨_, rfl⟩
  obtain ⟨nv, hnv⟩ : ∃ nv, nv = d₀ - δ + 1 := ⟨_, rfl⟩
  let B : Fin nu ⊕ Fin nv → ℤ[X] :=
    Sum.elim (fun a => X ^ (a : ℕ) * F₀) (fun b => X ^ (b : ℕ) * F₁)
  have hB : ∀ j m, Int.natAbs ((B j).coeff m) ≤ H := by
    rintro (a | b) m <;> simp only [B, Sum.elim_inl, Sum.elim_inr, coeff_X_pow_mul'] <;>
      split_ifs <;> simp [hF₀, hF₁]
  have hcomb : ∀ (z : Fin nu ⊕ Fin nv → ℚ) m, ∑ j, algebraMap ℤ ℚ ((B j).coeff m) * z j =
      (polyFromFin (z ∘ Sum.inl) * FQ₀ + polyFromFin (z ∘ Sum.inr) * FQ₁).coeff m := by
    intro z m
    simp only [Fintype.sum_sum_type, polyFromFin, Finset.sum_mul, coeff_add, finsetSum_coeff,
      mul_assoc, coeff_C_mul, ← coeff_map, B, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      Polynomial.map_mul, Polynomial.map_pow, map_X, ← hFQ₀, ← hFQ₁, mul_comm (z _)]
  -- Rows: coefficients `d, …, d₀ + d₁ - δ` of `u F₀ + v F₁`, which must be `1, 0, …, 0`.
  let S : Matrix (Fin (d₀ + d₁ - δ - d + 1)) (Fin nu ⊕ Fin nv) ℤ := fun r j => (B j).coeff (d + r)
  let rhs : Fin (d₀ + d₁ - δ - d + 1) → ℤ := fun r => if r.val = 0 then 1 else 0
  have hrhs : ∀ r, Int.natAbs (rhs r) ≤ H := fun r => by dsimp only [rhs]; split_ifs <;> omega
  -- The normalized Bézout pair solves the system.
  let uTilde : ℚ[X] := C ti.1.leadingCoeff⁻¹ * ti.2.1
  let vTilde : ℚ[X] := C ti.1.leadingCoeff⁻¹ * ti.2.2
  let eTilde : ℚ[X] := C ti.1.leadingCoeff⁻¹ * ti.1
  let xSol : Fin nu ⊕ Fin nv → ℚ :=
    Sum.elim (fun a => uTilde.coeff a) (fun b => vTilde.coeff b)
  have hxSol : polyFromFin (xSol ∘ Sum.inl) * FQ₀ + polyFromFin (xSol ∘ Sum.inr) * FQ₁ =
      eTilde := by
    rw [show polyFromFin (xSol ∘ Sum.inl) = uTilde from polyFromFin_eq_of_natDegree_lt _ <| by
        rw [natDegree_C_mul (inv_ne_zero hci0), hu_deg]; omega,
      show polyFromFin (xSol ∘ Sum.inr) = vTilde from polyFromFin_eq_of_natDegree_lt _ <| by
        rw [natDegree_C_mul (inv_ne_zero hci0), hv_deg]; omega]
    linear_combination C ti.1.leadingCoeff⁻¹ * hbez
  have hxSol_sys : (S.map (algebraMap ℤ ℚ)) *ᵥ xSol = (algebraMap ℤ ℚ) ∘ rhs := by
    ext r
    refine (hcomb xSol (d + r)).trans ?_
    rw [hxSol, coeff_C_mul, Function.comp_apply]
    by_cases hr0 : r.val = 0
    · simp only [rhs, hr0, ↓reduceIte, map_one, add_zero, d, coeff_natDegree,
        inv_mul_cancel₀ hci0]
    · simp only [rhs, hr0, ↓reduceIte, map_zero, coeff_eq_zero_of_natDegree_lt
        (show d < d + r by omega), mul_zero]
  -- Uniqueness: `u F₀ + v F₁` of degree `< d` with `deg u < nu`, `deg v < nv` forces `u = v = 0`.
  have hinj : ∀ z, (S.map (algebraMap ℤ ℚ)) *ᵥ z = 0 → z = 0 := by
    intro z hz
    set u := polyFromFin (z ∘ Sum.inl)
    set v := polyFromFin (z ∘ Sum.inr)
    have hu_le : u.natDegree ≤ nu - 1 := natDegree_polyFromFin_le _
    have hv_le : v.natDegree ≤ nv - 1 := natDegree_polyFromFin_le _
    have hW_top : (u * FQ₀ + v * FQ₁).natDegree ≤ d₀ + d₁ - δ := by nat_degree
    have hW : ∀ m, d ≤ m → (u * FQ₀ + v * FQ₁).coeff m = 0 := fun m hm => by
      rcases le_or_gt m (d₀ + d₁ - δ) with hmD | hmD
      · obtain ⟨r, rfl⟩ : ∃ r, m = d + r := ⟨m - d, by omega⟩
        exact (hcomb z _).symm.trans (congrFun hz ⟨r, by omega⟩)
      · exact coeff_eq_zero_of_natDegree_lt (hW_top.trans_lt hmD)
    have hWd : (u * FQ₀ + v * FQ₁).natDegree ≤ d :=
      natDegree_le_iff_coeff_eq_zero.2 fun m hm => hW m hm.le
    -- `(u Ṽ - v Ũ) F₀ = Ṽ W - v E` has degree `< d₀`, so `u Ṽ = v Ũ`.
    have huv : u * ti.2.2 = v * ti.2.1 := by
      by_contra hne
      have hdeg := natDegree_mul (sub_ne_zero.2 hne) h0
      rw [show (u * ti.2.2 - v * ti.2.1) * FQ₀ = ti.2.2 * (u * FQ₀ + v * FQ₁) - v * ti.1 by
        linear_combination -v * hbez] at hdeg
      have : (ti.2.2 * (u * FQ₀ + v * FQ₁) - v * ti.1).natDegree < d₀ := by nat_degree
      omega
    -- Since `Ũ' Ṽ - Ũ Ṽ' = 1`, `v = Ṽ q` with `deg q ≤ 0`, so `(u, v) = c (Ũ, Ṽ)` and `W = c E`.
    have hv_fac : v = ti.2.2 * (ti1.2.1 * v - ti1.2.2 * u) := by
      linear_combination -v * hdet_prev + ti1.2.2 * huv
    obtain ⟨c, hc⟩ : ∃ c, ti1.2.1 * v - ti1.2.2 * u = C c := ⟨_, eq_C_of_natDegree_eq_zero <| by
      rcases eq_or_ne (ti1.2.1 * v - ti1.2.2 * u) 0 with h | h
      · rw [h, natDegree_zero]
      · have := natDegree_mul hv0 h
        rw [← hv_fac] at this
        omega⟩
    rw [hc] at hv_fac
    have hu_fac : u = ti.2.1 * C c :=
      mul_right_cancel₀ hv0 (by linear_combination huv + ti.2.1 * hv_fac)
    have hc0 : c = 0 := by
      simpa only [show u * FQ₀ + v * FQ₁ = C c * ti.1 by
          linear_combination FQ₀ * hu_fac + FQ₁ * hv_fac + C c * hbez,
        coeff_C_mul, d, coeff_natDegree, mul_eq_zero, hci0, or_false] using hW d le_rfl
    simp only [hc0, C_0, mul_zero] at hu_fac hv_fac
    ext (a | b)
    exacts [congrFun (eq_zero_of_polyFromFin_eq_zero hu_fac) a,
      congrFun (eq_zero_of_polyFromFin_eq_zero hv_fac) b]
  obtain ⟨dDet, nums, hdDet0, hdDet_le, hnums_le, hxSol_rep⟩ :=
    exists_cramer_rep_of_inj_mulVec S rhs (fun r j => hB j _) hrhs xSol hxSol_sys hinj
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hdDet_le hnums_le
  have hN : nu + nv ≤ 2 * (d₀ + 1) := by omega
  have hNM : ((nu + nv) * H) ^ (nu + nv) ≤ M :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right H hN) _).trans
      (Nat.pow_le_pow_right (Nat.mul_pos (by omega) hH) hN)
  have hvT : ti.2.2.leadingCoeff / ti.1.leadingCoeff =
      nums (Sum.inr ⟨d₀ - δ, by omega⟩) / dDet := by
    rw [div_eq_inv_mul, ← coeff_natDegree (p := ti.2.2), hv_deg, ← coeff_C_mul]
    exact hxSol_rep (Sum.inr ⟨d₀ - δ, by omega⟩)
  refine ⟨(hvT.trans (Rat.divInt_eq_div _ _).symm) ▸ (Rat.height_divInt_le _ _ hdDet0).trans
    (max_le ((hnums_le _).trans hNM) (hdDet_le.trans hNM)), fun r => ?_⟩
  have hrep : (C ti.1.leadingCoeff⁻¹ * ti.1).coeff r =
      ((∑ j, C (nums j) * B j).coeff r : ℚ) / dDet := by
    rw [← show _ = C ti.1.leadingCoeff⁻¹ * ti.1 from hxSol, ← hcomb]
    simp only [hxSol_rep, finsetSum_coeff, coeff_C_mul, Int.cast_sum, Int.cast_mul,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [eq_intCast]; ring
  rw [hrep, ← Rat.divInt_eq_div]
  refine (Rat.height_divInt_le _ _ hdDet0).trans (max_le ?_ ((hdDet_le.trans hNM).trans ?_))
  · simp only [finsetSum_coeff, coeff_C_mul]
    refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (M * H) fun j _ => ?_).trans
      ?_)
    · rw [Int.natAbs_mul]
      exact Nat.mul_le_mul ((hnums_le j).trans hNM) (hB j r)
    · simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
      exact Nat.mul_le_mul_right H (Nat.mul_le_mul_right M hN)
  · rw [mul_comm _ H, ← mul_assoc]
    exact Nat.le_mul_of_pos_left M (by positivity)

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
  have hHM : H ≤ M :=
    (Nat.le_mul_of_pos_left H (by omega)).trans (Nat.le_self_pow (by omega) _)
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hik
    rcases i with _ | _ | j
    · rw [pow_zero, mul_one]; exact height_coeff_map_le hF₀ hH _
    · exact (height_coeff_map_le hF₁ hH _).trans
        (Nat.le_mul_of_pos_right H (Nat.one_le_pow _ _ (hH.trans hHM)))
    · obtain ⟨_, _, hv_ne, _, hlc_rel⟩ := bezoutSturm_uv_props hd10 hpos (j + 2) (by omega) hik
      set tj := bezoutSturm FQ₀ FQ₁ j
      set tj1 := bezoutSturm FQ₀ FQ₁ (j + 1)
      set tj2 := bezoutSturm FQ₀ FQ₁ (j + 2)
      have hcj1_ne : tj1.1.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hpos (j + 1) (by omega))
      have hcj2_ne : tj2.1.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hpos (j + 2) hik)
      -- `c_{j+2} = c_j * (Ṽ_{j+1}.leadingCoeff / Ṽ_{j+2}.leadingCoeff)`.
      have hlc : tj2.2.2.leadingCoeff * tj1.1.leadingCoeff =
          tj.1.leadingCoeff * tj1.2.2.leadingCoeff := hlc_rel
      have hratio : tj2.1.leadingCoeff = tj.1.leadingCoeff *
          (tj1.2.2.leadingCoeff / tj1.1.leadingCoeff /
            (tj2.2.2.leadingCoeff / tj2.1.leadingCoeff)) := by
        field_simp [hcj1_ne, hcj2_ne, leadingCoeff_ne_zero.mpr hv_ne]
        linear_combination hlc
      have hvT1 : (tj1.2.2.leadingCoeff / tj1.1.leadingCoeff).height ≤ M := by
        rcases j with _ | j'
        · rw [show tj1.2.2 = 1 from rfl, leadingCoeff_one, one_div, Rat.height_inv hcj1_ne]
          exact (height_coeff_map_le hF₁ hH _).trans hHM
        · exact (normalized_bezoutSturm_cramer hH hF₀ hF₁ h0 hd10 hpos (by omega : 2 ≤ j' + 2)
            (by omega)).1
      rw [hratio]
      exact (Rat.height_mul_le _ _).trans <|
        (Nat.mul_le_mul (ih j (by omega) (by omega))
          ((Rat.height_div_le _ _).trans (Nat.mul_le_mul hvT1
            (normalized_bezoutSturm_cramer hH hF₀ hF₁ h0 hd10 hpos
              (by omega : 2 ≤ j + 2) hik).1))).trans_eq (by ring)

/-- Every coefficient of every remainder `E_k` of the extended Sturm sequence of `(F₀, F₁)` has
height at most `2 n H² M ^ n`: `E_k = c_k Ẽ_k`, with `c_k` bounded by telescoping and `Ẽ_k` by
Cramer's rule. -/
private theorem bezoutSturm_coeff_height_le {F₀ F₁ : ℤ[X]} {H : ℕ} (hH : 1 ≤ H)
    (hF₀ : ∀ m, Int.natAbs (F₀.coeff m) ≤ H) (hF₁ : ∀ m, Int.natAbs (F₁.coeff m) ≤ H)
    (h0 : F₀.map (algebraMap ℤ ℚ) ≠ 0) {k : ℕ}
    (hd10 : 1 ≤ k →
      (F₁.map (algebraMap ℤ ℚ)).natDegree < (F₀.map (algebraMap ℤ ℚ)).natDegree)
    (hpos : ∀ r ≤ k, (bezoutSturm (F₀.map (algebraMap ℤ ℚ))
      (F₁.map (algebraMap ℤ ℚ)) r).1 ≠ 0) (r : ℕ) :
    let FQ₀ := F₀.map (algebraMap ℤ ℚ)
    let n := FQ₀.natDegree + 1
    let M := (2 * n * H) ^ (2 * n)
    ((bezoutSturm FQ₀ (F₁.map (algebraMap ℤ ℚ)) k).1.coeff r).height ≤
      2 * n * H ^ 2 * M ^ n := by
  dsimp only
  set n := (F₀.map (algebraMap ℤ ℚ)).natDegree + 1 with hn
  set M := (2 * n * H) ^ (2 * n)
  have hM : 1 ≤ M := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) hH)
  have hHK : H ≤ 2 * n * H ^ 2 * M ^ n :=
    calc H = 1 * H * 1 := by ring
      _ ≤ 2 * n * H * (H * M ^ n) := Nat.mul_le_mul (Nat.mul_le_mul_right H (by omega))
          (Nat.mul_pos hH (Nat.one_le_pow _ _ hM))
      _ = _ := by ring
  rcases k with _ | _ | j
  · exact (height_coeff_map_le hF₀ hH r).trans hHK
  · exact (height_coeff_map_le hF₁ hH r).trans hHK
  · have hd10 := hd10 (by omega)
    have hj := bezoutSturm_index_le_natDegree hd10 hpos (j + 2) le_rfl
    set E := (bezoutSturm (F₀.map (algebraMap ℤ ℚ)) (F₁.map (algebraMap ℤ ℚ)) (j + 2)).1
    have hc0 : E.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hpos (j + 2) le_rfl)
    rw [show E.coeff r = E.leadingCoeff * (C E.leadingCoeff⁻¹ * E).coeff r by
      rw [coeff_C_mul, mul_inv_cancel_left₀ hc0]]
    refine (Rat.height_mul_le _ _).trans <|
      (Nat.mul_le_mul (bezoutSturm_leadingCoeff_bound hH hF₀ hF₁ h0 hd10 hpos (j + 2) le_rfl)
        ((normalized_bezoutSturm_cramer hH hF₀ hF₁ h0 hd10 hpos (by omega) le_rfl).2 r)).trans ?_
    calc H * M ^ (j + 2) * (2 * n * M * H) = 2 * n * H ^ 2 * M ^ (j + 3) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (by omega))

/-- **Polynomial coefficient bit-length bound for rational Sturm sequences**: if `cs : List ℚ`
satisfies `HasCoeffBitBound B cs`, then every polynomial `f ∈ sturmSeqList cs` satisfies
`HasCoeffBitBound (sturmBitBound cs.length B) f`. -/
theorem hasCoeffBitBound_of_mem_sturmSeqList {B : ℕ} {cs : List ℚ} (hB : HasCoeffBitBound B cs)
    {f : List ℚ} (hf : f ∈ sturmSeqList cs) :
    HasCoeffBitBound (sturmBitBound cs.length B) f := by
  classical
  let pList := CoeffList.trim cs
  have hp_ne_nil : pList ≠ [] := fun hnil => by
    simp only [sturmSeqList, show CoeffList.trim cs = [] from hnil, List.isEmpty_nil, ↓reduceIte,
      List.not_mem_nil] at hf
  let n := cs.length
  have hp_len : pList.length ≤ n := CoeffList.length_trim_le cs
  -- Clear denominators: `FQ₀ = D · P` and `FQ₁ = FQ₀' = D · P'` with integer `F₀, F₁`.
  let D := (clearDenomsList pList).1
  let ns := (clearDenomsList pList).2
  have hDQ_ne : (D : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (one_le_clearDenomsList_fst pList))
  let F₀ : ℤ[X] := ofCoeffList ns
  let F₁ : ℤ[X] := derivative F₀
  let FQ₀ : ℚ[X] := F₀.map (algebraMap ℤ ℚ)
  let FQ₁ : ℚ[X] := F₁.map (algebraMap ℤ ℚ)
  have hFQ₁_der : FQ₁ = derivative FQ₀ := (derivative_map F₀ _).symm
  have hFQ₀_eq : FQ₀ = C (D : ℚ) * ofCoeffList pList := by
    simpa only [FQ₀, F₀, D, ns] using ofCoeffList_clearDenomsList pList
  have hFQ₀_ne : FQ₀ ≠ 0 := by
    rw [hFQ₀_eq]
    exact mul_ne_zero (C_ne_zero.mpr hDQ_ne)
      ((CoeffList.isTrimmed_trim cs).ofCoeffList_ne_zero hp_ne_nil)
  have hn0 : FQ₀.natDegree + 1 ≤ n := by
    have := natDegree_ofCoeffList_le pList
    have := List.length_pos_of_ne_nil hp_ne_nil
    rw [hFQ₀_eq, natDegree_C_mul hDQ_ne]
    omega
  -- Integer coefficient bounds, all by `H := 2 ^ (n + (n + 1) * B)`.
  generalize hH_def : 2 ^ (n + (n + 1) * B) = H
  have hH : 1 ≤ H := hH_def ▸ Nat.one_le_two_pow
  have hF₀ : ∀ m, Int.natAbs (F₀.coeff m) ≤ 2 ^ ((n + 1) * B) := fun m => by
    rw [coeff_ofCoeffList]
    by_cases hm : m < ns.length
    · rw [List.getD_eq_getElem _ _ hm]
      exact (natAbs_le_of_mem_clearDenomsList hB.trim (List.getElem_mem hm)).trans
        (Nat.pow_le_pow_right zero_lt_two (Nat.mul_le_mul_right B (Nat.succ_le_succ hp_len)))
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  have hF₀_H : ∀ m, Int.natAbs (F₀.coeff m) ≤ H := fun m =>
    hH_def ▸ (hF₀ m).trans (Nat.pow_le_pow_right zero_lt_two (by omega))
  have hF₁_H : ∀ m, Int.natAbs (F₁.coeff m) ≤ H := fun m => by
    rw [coeff_derivative, Int.natAbs_mul, ← hH_def, pow_add, mul_comm (2 ^ n)]
    by_cases h : F₀.coeff (m + 1) = 0
    · simp only [h, Int.natAbs_zero, zero_mul, Nat.zero_le]
    · have hm : m + 1 ≤ FQ₀.natDegree := by
        rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) F₀]
        exact le_natDegree_of_ne_zero h
      exact Nat.mul_le_mul (hF₀ _) ((show ((m : ℤ) + 1).natAbs = m + 1 from rfl) ▸
        (show m + 1 ≤ n by omega).trans Nat.lt_two_pow_self.le)
  have hD_H : D ≤ H := hH_def ▸ (lcmDens_le_of_bitBound hB.trim).trans
    (Nat.pow_le_pow_right zero_lt_two (by nlinarith))
  -- `D · f` is the `i`-th remainder of the extended Sturm sequence of `(FQ₀, FQ₁)`.
  have hf_poly_mem : ofCoeffList f ∈
      Polynomial.sturmSeq (ofCoeffList pList) (derivative (ofCoeffList pList)) := by
    rw [CoeffList.ofCoeffList_trim cs, ← sturmSeqList_map_ofCoeffList cs]
    exact List.mem_map_of_mem hf
  have hscaled_mem : C (D : ℚ) * ofCoeffList f ∈ Polynomial.sturmSeq FQ₀ FQ₁ := by
    rw [hFQ₁_der, hFQ₀_eq, derivative_C_mul, Polynomial.sturmSeq_mul_left (C_ne_zero.mpr hDQ_ne)]
    exact List.mem_map_of_mem hf_poly_mem
  obtain ⟨i, hsi, hpos⟩ := mem_sturmSeq_exists_bezoutSturm hFQ₀_ne hscaled_mem
  let n0 := FQ₀.natDegree + 1
  have hd10 : 1 ≤ i → FQ₁.natDegree < FQ₀.natDegree := fun hi => by
    rw [hFQ₁_der]
    exact natDegree_derivative_lt fun h =>
      hpos 1 hi (hFQ₁_der.trans (derivative_of_natDegree_zero h))
  have hE : ∀ r, ((bezoutSturm FQ₀ FQ₁ i).1.coeff r).height ≤
      2 * n0 * H ^ 2 * ((2 * n0 * H) ^ (2 * n0)) ^ n0 :=
    bezoutSturm_coeff_height_le hH hF₀_H hF₁_H hFQ₀_ne hd10 hpos
  -- Bit-length arithmetic: everything is a power of `2 n₀ H ≤ 2 ^ (2 (n + 1) (B + 1))`.
  have hT : 2 * n0 * H ≤ 2 ^ (2 * (n + 1) * (B + 1)) := by
    rw [← hH_def]
    calc 2 * n0 * 2 ^ (n + (n + 1) * B) ≤ 2 ^ (n + 1) * 2 ^ (n + (n + 1) * B) := by
          gcongr; rw [pow_succ]; have := @Nat.lt_two_pow_self n; omega
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right zero_lt_two (by nlinarith)
  have hK : 2 * n0 * H ^ 2 * ((2 * n0 * H) ^ (2 * n0)) ^ n0 * H ≤ 2 ^ sturmBitBound n B :=
    calc 2 * n0 * H ^ 2 * ((2 * n0 * H) ^ (2 * n0)) ^ n0 * H
        ≤ (2 * n0) ^ 3 * H ^ 3 * ((2 * n0 * H) ^ (2 * n0)) ^ n0 := by
          rw [show 2 * n0 * H ^ 2 * ((2 * n0 * H) ^ (2 * n0)) ^ n0 * H =
            2 * n0 * H ^ 3 * ((2 * n0 * H) ^ (2 * n0)) ^ n0 by ring]
          gcongr
          exact Nat.le_self_pow (by norm_num) _
      _ = (2 * n0 * H) ^ (3 + 2 * n0 * n0) := by
          rw [pow_add _ 3, pow_mul _ (2 * n0) n0, mul_pow (2 * n0) H 3]
      _ ≤ (2 ^ (2 * (n + 1) * (B + 1))) ^ (3 + 2 * n * n) :=
          (Nat.pow_le_pow_left hT _).trans (Nat.pow_le_pow_right Nat.one_le_two_pow (by gcongr))
      _ ≤ 2 ^ sturmBitBound n B := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right zero_lt_two (by
            unfold sturmBitBound
            nlinarith [Nat.zero_le ((n + 1) * (B + 1) * (2 * n * n + 8 * n + 1))])
  intro q hq
  obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp hq
  have hfr : f[r] = (bezoutSturm FQ₀ FQ₁ i).1.coeff r / D := by
    rw [← hsi, coeff_C_mul, mul_div_cancel_left₀ _ hDQ_ne, coeff_ofCoeffList,
      List.getD_eq_getElem _ _ hr_lt]
  have hD_height : (D : ℚ).height ≤ H :=
    max_le (by simpa only [Rat.num_natCast, Int.natAbs_natCast] using hD_H)
      (by simpa only [Rat.den_natCast] using hH)
  exact max_le_iff.mp <| hfr ▸
    (Rat.height_div_le _ _).trans ((Nat.mul_le_mul (hE r) hD_height).trans hK)

/-! ### Part 5: Unconditional active Sturm-interval count bound -/

private noncomputable def rootsInIntervals (P : ℝ[X]) : List (ℚ × ℚ) → Finset ℝ
  | [] => ∅
  | p :: ps =>
    P.roots.toFinset.filter (fun r => (p.1 : ℝ) < r ∧ r ≤ (p.2 : ℝ)) ∪ rootsInIntervals P ps

private theorem mem_rootsInIntervals {P : ℝ[X]} {r : ℝ} :
    ∀ {L : List (ℚ × ℚ)}, r ∈ rootsInIntervals P L →
      r ∈ P.roots.toFinset ∧ ∃ p ∈ L, (p.1 : ℝ) < r ∧ r ≤ (p.2 : ℝ)
  | [], h => by simp only [rootsInIntervals, Finset.notMem_empty] at h
  | p :: ps, h => by
    simp only [rootsInIntervals, Finset.mem_union, Finset.mem_filter] at h
    rcases h with ⟨hr, hp⟩ | htail
    · exact ⟨hr, p, List.mem_cons_self, hp⟩
    · obtain ⟨hr, q, hq, hqr⟩ := mem_rootsInIntervals htail
      exact ⟨hr, q, List.mem_cons_of_mem p hq, hqr⟩

private theorem card_rootsInIntervals_ge (P : ℝ[X]) :
    ∀ (L : List (ℚ × ℚ)),
      (∀ p ∈ L, 2 ≤ (P.roots.toFinset.filter (fun r => (p.1 : ℝ) < r ∧ r ≤ (p.2 : ℝ))).card) →
      L.Pairwise (fun p q => p.2 ≤ q.1) →
      2 * L.length ≤ (rootsInIntervals P L).card
  | [], _, _ => Nat.zero_le _
  | p :: ps, hcard, hpair => by
    rw [List.pairwise_cons] at hpair
    obtain ⟨hhead, htail_pair⟩ := hpair
    have ih := card_rootsInIntervals_ge P ps
      (fun q hq => hcard q (List.mem_cons_of_mem p hq)) htail_pair
    let Sp := P.roots.toFinset.filter (fun r => (p.1 : ℝ) < r ∧ r ≤ (p.2 : ℝ))
    have hdisj : Disjoint Sp (rootsInIntervals P ps) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Sp, Finset.mem_filter] at hr1
      obtain ⟨_, q, hq, hqr⟩ := mem_rootsInIntervals hr2
      cast_linarith [hhead q hq, hr1.2.2, hqr.1]
    simp only [rootsInIntervals, List.length_cons]
    change 2 * (ps.length + 1) ≤ (Sp ∪ rootsInIntervals P ps).card
    rw [Finset.card_union_of_disjoint hdisj]
    have hp2 : 2 ≤ Sp.card := hcard p List.mem_cons_self
    omega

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
  by_cases hcs0 : ofCoeffList cs = 0
  · cases L with
    | nil => simp only [List.length_nil, Nat.zero_le]
    | cons p ps =>
      have hseq : sturmSeqList cs = [] := by
        have ht : CoeffList.trim cs = [] := (CoeffList.trim_eq_nil_iff cs).mpr hcs0
        simp only [sturmSeqList, ht, List.isEmpty_nil, ↓reduceIte]
      have hp := (hmem p List.mem_cons_self).2
      simp only [hseq, sturmVariationsList, List.map_nil, List.signVariations_nil,
        Nat.sub_self] at hp
      omega
  · let P : ℝ[X] := (ofCoeffList cs).map (algebraMap ℚ ℝ)
    have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hcs0
    have hP_deg_lt : P.natDegree < cs.length := by
      rw [natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
      have h1 := CoeffList.length_trim_eq_natDegree_add_one hcs0
      have h2 := CoeffList.length_trim_le cs
      omega
    set g := EuclideanDomain.gcd P (derivative P)
    have hg0 : g ≠ 0 := fun h0 => hP0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hg_deg : g.natDegree ≤ P.natDegree :=
      Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left P (derivative P)) hP0
    let isGcdRoot : ℚ × ℚ → Bool := fun p => decide (g.eval (p.2 : ℝ) = 0)
    let L₁ := L.filter isGcdRoot
    let L₂ := L.filter (fun p => !isGcdRoot p)
    have hlen_sum : L₁.length + L₂.length = L.length := by
      have h := (List.length_eq_countP_add_countP isGcdRoot (l := L)).symm
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at h
      have hnot : (fun a => decide ¬isGcdRoot a = true) = fun p => !isGcdRoot p :=
        funext fun a => by cases isGcdRoot a <;> rfl
      rwa [hnot] at h
    have hL_snd_lt : L.Pairwise (fun p q => (p.2 : ℝ) < (q.2 : ℝ)) := by
      refine List.Pairwise.imp_of_mem ?_ hpair
      intro p q hp hq hpq
      cast_linarith [(hmem q hq).1, hpq]
    have hL1_nodup : (L₁.map (fun p : ℚ × ℚ => (p.2 : ℝ))).Nodup :=
      ((List.Pairwise.sublist List.filter_sublist hL_snd_lt).map
        (fun p : ℚ × ℚ => (p.2 : ℝ)) (fun _ _ h => h)).imp ne_of_lt
    have hcard_roots {Q : ℝ[X]} (hQ : Q.natDegree ≤ P.natDegree) {s : Finset ℝ}
        (hs : s ⊆ Q.roots.toFinset) : s.card ≤ cs.length :=
      (Finset.card_le_card hs).trans
        ((Multiset.toFinset_card_le Q.roots).trans ((card_roots' Q).trans (hQ.trans hP_deg_lt.le)))
    have hL1_le : L₁.length ≤ cs.length := by
      have hsub : (L₁.map (fun p : ℚ × ℚ => (p.2 : ℝ))).toFinset ⊆ g.roots.toFinset := by
        intro r hr
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
        simp only [L₁, List.mem_filter, isGcdRoot, decide_eq_true_eq] at hp
        exact Multiset.mem_toFinset.mpr ((mem_roots hg0).mpr hp.2)
      rw [← List.length_map (fun p : ℚ × ℚ => (p.2 : ℝ)), ← List.toFinset_card_of_nodup hL1_nodup]
      exact hcard_roots hg_deg hsub
    have hL2_le : L₂.length ≤ cs.length := by
      have hL2_card : ∀ p ∈ L₂,
          2 ≤ (P.roots.toFinset.filter (fun r => (p.1 : ℝ) < r ∧ r ≤ (p.2 : ℝ))).card := by
        intro p hp
        simp only [L₂, List.mem_filter, isGcdRoot, Bool.not_eq_true', decide_eq_false_iff_not] at hp
        obtain ⟨huv, hdrop⟩ := hmem p hp.1
        rw [sturmVariationsList_eq_sturmVariations, sturmVariationsList_eq_sturmVariations] at hdrop
        change 2 ≤ sturmVariations P (p.1 : ℝ) - sturmVariations P (p.2 : ℝ) at hdrop
        have hgu : g.eval (p.1 : ℝ) ≠ 0 := fun hgu0 => by
          rw [sturmVariations_eq_zero_of_gcd_eval_eq_zero hgu0, Nat.zero_sub] at hdrop
          omega
        rwa [sturmVariations_sub_eq_card_roots_Ioc_of_gcd_eval_ne_zero hP0
          (Rat.cast_le.mpr huv.le) hgu hp.2] at hdrop
      have hge := card_rootsInIntervals_ge P L₂ hL2_card
        (List.Pairwise.sublist List.filter_sublist hpair)
      have hU_le := hcard_roots le_rfl (s := rootsInIntervals P L₂)
        fun _ hr => (mem_rootsInIntervals hr).1
      omega
    omega

end Cslib.RealRoot
