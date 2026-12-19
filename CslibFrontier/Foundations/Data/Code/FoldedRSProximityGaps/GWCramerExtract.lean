/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.SymbolicGW
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.GWLinearSystem

import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.GridInjection
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-System Cramer Extraction and Evaluation-Row Extension

Given the `k - d` symbolic lower-triangular rows from `gw_setup_subcase_B` and `d` additional
evaluation rows that extend them to a basis of `Fin P.k → F` at some specialization `z0`, this
module solves the combined `k × k` symbolic linear system by Cramer's rule, extracts a zero-loss
agreement set `S` of size `≥ t` via double-counting and Schwartz–Zippel, and invokes
`gw_lagrange_extract` to produce a correlated-agreement witness `g ∈ canonicalList P u t`.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.gw_setup_subcase_B`: Subcase A elimination and Subcase B
  lower-triangular linear system setup on `H1 ⊆ H`.
* `Cslib.Code.FoldedRSProximityGaps.gw_cramer_extract_correlated_agreement`: single `k × k`
  Cramer solve, zero-loss agreement extraction, and Lagrange witness matching.
* `Cslib.Code.FoldedRSProximityGaps.gw_extend_eval_rows_and_extract`: shared extension-and-extract
  wrapper turning any finite family of evaluation points whose joint kernel in `gwRowKer` is
  trivial on `H2 ⊆ H1 ⊆ H` into a witness `g ∈ canonicalList P u t` matching `f z` for some
  `z ∈ H`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Polynomial MvPolynomial Finset Matrix

/-- A finset `S` whose scaled cardinality strictly exceeds a nonnegative real number is nonempty. -/
private theorem nonempty_of_nonneg_lt_mul_card {α : Type*} (S : Finset α) {a : ℝ} {q : ℕ}
    (ha : 0 ≤ a) (hlt : a < (q * S.card : ℝ)) : S.Nonempty := by
  apply Finset.card_pos.mp
  by_contra h0
  push Not at h0
  have h0' : S.card = 0 := by omega
  rw [h0', Nat.cast_zero, mul_zero] at hlt
  linarith

/-- Single `k × k` Cramer system, zero-loss agreement extraction, and Lagrange witness matching
into `canonicalList P u t`. -/
theorem gw_cramer_extract_correlated_agreement {F : Type*} [Field F] [DecidableEq F]
    {ℓ p Δ r t qA d : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (A : Fin ℓ → Finset F) (hq : ∀ i, qA ≤ (A i).card)
    (u : Fin (p + 1) → P.D → Fin P.s → F)
    (H2 : Finset (Fin ℓ → F)) (hH2 : H2 ⊆ Fintype.piFinset A)
    (f : (Fin ℓ → F) → F[X]) (hf : ∀ z ∈ H2, f z ∈ frsList P (evalWordFamily P Φ u z) t)
    (Igood : Finset (Fin P.k)) (hIgood_card : Igood.card + d = P.k)
    (Lmat : Matrix (Fin P.k) (Fin P.k) (MvPolynomial (Fin ℓ) F))
    (rhs : Fin P.k → MvPolynomial (Fin ℓ) F)
    (hLdeg : ∀ i j, (Lmat i j).totalDegree ≤ gwDZ P.D.card P.k P.s r Δ)
    (hrhs_deg : ∀ i, (rhs i).totalDegree ≤ gwDZ P.D.card P.k P.s r Δ)
    (hsys : ∀ z ∈ H2, ∀ i ∈ Igood,
      ∑ u_idx : Fin P.k, MvPolynomial.eval z (Lmat i u_idx) * (f z).coeff (u_idx : ℕ) =
        MvPolynomial.eval z (rhs i))
    (ω : Fin d → P.D × Fin P.s)
    (hω_agr : ∀ z ∈ H2, ∀ b : Fin d, (ω b).fst ∈ frsAgreeSet P (evalWordFamily P Φ u z) (f z))
    (z0 : Fin ℓ → F)
    (hli_z0 : LinearIndependent F (Sum.elim
      (fun i : Igood => fun u_idx : Fin P.k => MvPolynomial.eval z0 (Lmat i.val u_idx))
      (fun b : Fin d => fun u_idx : Fin P.k =>
        (P.γ ^ ((ω b).snd : ℕ) * ((ω b).fst : F)) ^ (u_idx : ℕ))))
    (hH2_size : ((P.k * gwDZ P.D.card P.k P.s r Δ +
      (P.D.card - t + 1) * gwBZ P.D.card P.k P.s r Δ : ℕ) : ℝ) * (Fintype.piFinset A).card <
      (qA * H2.card : ℝ)) :
    ∃ g ∈ canonicalList P u t, ∃ z ∈ H2, evalPolyTuple Φ g z = f z := by
  let R := MvPolynomial (Fin ℓ) F
  let dZ := gwDZ P.D.card P.k P.s r Δ
  let BZ := gwBZ P.D.card P.k P.s r Δ
  obtain ⟨_hD1_pos, _hD0_ge_k, _, _⟩ := gw_params_arith P.hk hr1 hrs hkn
  have hcard_sum : Fintype.card (Igood ⊕ Fin d) = P.k := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    exact hIgood_card
  obtain ⟨eRow⟩ : Nonempty ((Igood ⊕ Fin d) ≃ Fin P.k) := ⟨Fintype.equivFinOfCardEq hcard_sum⟩
  let Asys : Matrix (Fin P.k) (Fin P.k) R := fun row col =>
    match eRow.symm row with
    | Sum.inl i => Lmat i.val col
    | Sum.inr b => MvPolynomial.C ((P.γ ^ ((ω b).snd : ℕ) * ((ω b).fst : F)) ^ (col : ℕ))
  let bsys : Fin P.k → R := fun row =>
    match eRow.symm row with
    | Sum.inl i => rhs i.val
    | Sum.inr b => symWord P Φ u (ω b).fst (ω b).snd
  let Q : R := Asys.det
  let Nvec : Fin P.k → R := Asys.cramer bsys
  let Npoly : R[X] := ∑ u_idx : Fin P.k, Polynomial.C (Nvec u_idx) * Polynomial.X ^ (u_idx : ℕ)
  have hQz0_ne : MvPolynomial.eval z0 Q ≠ 0 := by
    have hevalQ : MvPolynomial.eval z0 Q = (Asys.map (MvPolynomial.eval z0)).det := by
      simpa [Q] using RingHom.map_det (MvPolynomial.eval z0) Asys
    rw [hevalQ]
    intro hdet0
    rw [← Matrix.det_transpose] at hdet0
    obtain ⟨w, hw_ne, hw_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hsum0 :
        ∑ row : Fin P.k,
          w row • (fun col : Fin P.k => (Asys.map (MvPolynomial.eval z0)) row col) = 0 := by
      funext col
      rw [Finset.sum_apply, Pi.zero_apply]
      have hc := congr_fun hw_mul col
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, smul_eq_mul, mul_comm] using hc
    have hli_Asys :
        LinearIndependent F
          (fun row col : Fin P.k => (Asys.map (MvPolynomial.eval z0)) row col) := by
      have hcomp :
          (fun row : Fin P.k => fun col : Fin P.k => (Asys.map (MvPolynomial.eval z0)) row col) =
          Sum.elim
            (fun i : Igood => fun col : Fin P.k => MvPolynomial.eval z0 (Lmat i.val col))
            (fun b : Fin d => fun col : Fin P.k =>
              (P.γ ^ ((ω b).snd : ℕ) * ((ω b).fst : F)) ^ (col : ℕ)) ∘ eRow.symm := by
        funext row col
        change MvPolynomial.eval z0 (Asys row col) = _
        dsimp only [Asys, Function.comp_apply]
        cases eRow.symm row with
        | inl i => rfl
        | inr b => simp
      rw [hcomp]
      exact hli_z0.comp eRow.symm eRow.symm.injective
    have hw0 := (Fintype.linearIndependent_iff.mp hli_Asys) w hsum0
    exact hw_ne (funext hw0)
  have hQ_ne : Q ≠ 0 := fun h0 => hQz0_ne (by rw [h0, map_zero])
  let rowDeg : Fin P.k → ℕ := fun row =>
    match eRow.symm row with | Sum.inl _ => dZ | Sum.inr _ => 0
  have hsum_rowDeg : ∑ row : Fin P.k, rowDeg row ≤ P.k * dZ := by
    calc ∑ row : Fin P.k, rowDeg row
        ≤ ∑ _row : Fin P.k, dZ := by
          apply Finset.sum_le_sum
          intro row _
          dsimp only [rowDeg]
          cases eRow.symm row
          · exact le_rfl
          · exact Nat.zero_le _
      _ = P.k * dZ := by simp
  have hQ_deg : Q.totalDegree ≤ P.k * dZ := by
    have h1 := mvPoly_totalDegree_det_le Asys rowDeg (fun _ => 0) (fun row col => by
      dsimp only [Asys, rowDeg]
      rw [add_zero]
      cases eRow.symm row with
      | inl i => exact hLdeg i.val col
      | inr b => rw [MvPolynomial.totalDegree_C])
    simp only [Finset.sum_const_zero, add_zero] at h1
    exact h1.trans hsum_rowDeg
  have hNvec_deg : ∀ u_idx : Fin P.k, (Nvec u_idx).totalDegree ≤ BZ := by
    intro u_idx
    have h1 := mvPoly_totalDegree_det_le (Asys.updateCol u_idx bsys) rowDeg
      (fun col => if col = u_idx then Δ else 0) (fun row col => by
        simp only [Matrix.updateCol_apply]
        by_cases hcu : col = u_idx
        · subst hcu
          simp only [↓reduceIte]
          dsimp only [bsys, rowDeg]
          cases eRow.symm row with
          | inl i => exact (hrhs_deg i.val).trans (Nat.le_add_right _ _)
          | inr b =>
            rw [zero_add]
            exact symWord_totalDegree_le P Φ u (ω b).fst (ω b).snd
        · simp only [hcu, ↓reduceIte, add_zero]
          dsimp only [Asys, rowDeg]
          cases eRow.symm row with
          | inl i => exact hLdeg i.val col
          | inr b => rw [MvPolynomial.totalDegree_C])
    have hsum_col : ∑ col : Fin P.k, (if col = u_idx then Δ else 0) = Δ := by simp
    rw [hsum_col] at h1
    exact h1.trans (Nat.add_le_add_right hsum_rowDeg Δ)
  let H3 := H2.filter (fun z => MvPolynomial.eval z Q ≠ 0)
  have hH3_size :
      (((P.D.card - t + 1) * BZ : ℕ) : ℝ) * (Fintype.piFinset A).card < (qA * H3.card : ℝ) := by
    have hfilt := card_filter_mvPolynomial_eval_ne_zero_ge Q hQ_ne hQ_deg A hq H2 hH2
    have hsplitR : (((P.k * dZ + (P.D.card - t + 1) * BZ : ℕ) : ℝ)) =
        ((P.k * dZ : ℕ) : ℝ) + (((P.D.card - t + 1) * BZ : ℕ) : ℝ) := by
      push_cast
      rfl
    change (((P.k * dZ + (P.D.card - t + 1) * BZ : ℕ) : ℝ)) * (Fintype.piFinset A).card <
      (qA * H2.card : ℝ) at hH2_size
    rw [hsplitR] at hH2_size
    have hfilt' :
        (qA * H2.card : ℝ) - ((P.k * dZ : ℕ) : ℝ) * (Fintype.piFinset A).card ≤
          (qA * H3.card : ℝ) := hfilt
    nlinarith
  have hH3_ne : H3.Nonempty :=
    nonempty_of_nonneg_lt_mul_card H3 (by positivity) hH3_size
  have hspec_H3 : ∀ z ∈ H3, Polynomial.C (MvPolynomial.eval z Q) * f z =
      Npoly.map (MvPolynomial.eval z) := by
    intro z hz
    have hzH2 : z ∈ H2 := (Finset.mem_filter.mp hz).left
    have hfz_deg : f z ∈ Polynomial.degreeLT F P.k := (hf z hzH2).left
    let cf : Fin P.k → F := fun col => (f z).coeff (col : ℕ)
    have hAz_eq :
        (Asys.map (MvPolynomial.eval z)) *ᵥ cf = fun row => MvPolynomial.eval z (bsys row) := by
      funext row
      change ∑ col : Fin P.k, MvPolynomial.eval z (Asys row col) * (f z).coeff (col : ℕ) =
        MvPolynomial.eval z (bsys row)
      dsimp only [Asys, bsys]
      cases eRow.symm row with
      | inl i =>
        exact hsys z hzH2 i.val i.property
      | inr b =>
        have hagr_b := hω_agr z hzH2 b
        have heq_w : frsEval P.s P.γ ((ω b).fst : F) (f z) = evalWordFamily P Φ u z (ω b).fst :=
          (Finset.mem_filter.mp hagr_b).right
        have hj := congr_fun heq_w (ω b).snd
        simp only [frsEval] at hj
        rw [symWord_eval, ← hj]
        by_cases h0 : f z = 0
        · simp [h0]
        · have hlt : (f z).natDegree < P.k := by
            rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree h0] at hfz_deg
            exact_mod_cast hfz_deg
          rw [Polynomial.eval_eq_sum_range' (n := P.k) hlt, ← Fin.sum_univ_eq_sum_range]
          apply Finset.sum_congr rfl
          intro col _
          rw [MvPolynomial.eval_C, mul_comm]
    have hcr_z : (Asys.map (MvPolynomial.eval z)).det • cf =
        (Asys.map (MvPolynomial.eval z)).cramer (fun row => MvPolynomial.eval z (bsys row)) := by
      have h1 := Matrix.adjugate_mul (Asys.map (MvPolynomial.eval z))
      have h2 := congr_arg (fun M => M *ᵥ cf) h1
      rw [← Matrix.mulVec_mulVec, hAz_eq, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
      rw [← h2]
      exact (Matrix.cramer_eq_adjugate_mulVec _ _).symm
    have hQ_ev : MvPolynomial.eval z Q = (Asys.map (MvPolynomial.eval z)).det :=
      RingHom.map_det (MvPolynomial.eval z) Asys
    have hN_ev : ∀ col : Fin P.k, MvPolynomial.eval z (Nvec col) =
        (Asys.map (MvPolynomial.eval z)).cramer
          (fun row => MvPolynomial.eval z (bsys row)) col := by
      intro col
      simp only [Nvec, Matrix.cramer_apply]
      rw [RingHom.map_det (MvPolynomial.eval z)]
      congr 1
      funext r c
      change MvPolynomial.eval z ((Asys.updateCol col bsys) r c) = _
      simp only [Matrix.updateCol_apply, Matrix.map_apply]
      split_ifs <;> rfl
    ext n
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, coeff_sum_fin_C_mul_X_pow]
    by_cases hnk : n < P.k
    · simp only [hnk, ↓reduceDIte]
      rw [hQ_ev, hN_ev ⟨n, hnk⟩]
      exact congr_fun hcr_z ⟨n, hnk⟩
    · simp only [hnk, ↓reduceDIte, map_zero]
      by_cases h0 : f z = 0
      · simp [h0]
      · rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree h0] at hfz_deg
        have hlt : (f z).natDegree < n := by
          have : (f z).natDegree < P.k := by exact_mod_cast hfz_deg
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  let S : Finset P.D := Finset.univ.filter (fun α : P.D =>
    ∀ j : Fin P.s,
      Npoly.eval (MvPolynomial.C (P.γ ^ (j : ℕ) * (α : F))) = Q * symWord P Φ u α j)
  have hS_ge_t : t ≤ S.card := by
    by_contra hlt
    push Not at hlt
    have hbad_α : ∀ α : P.D, α ∉ S →
        qA * (H3.filter (fun z => α ∈ frsAgreeSet P (evalWordFamily P Φ u z) (f z))).card ≤
          BZ * (Fintype.piFinset A).card := by
      intro α hαS
      have hex_j : ∃ j : Fin P.s,
          Npoly.eval (MvPolynomial.C (P.γ ^ (j : ℕ) * (α : F))) ≠ Q * symWord P Φ u α j := by
        by_contra hall
        push Not at hall
        exact hαS (Finset.mem_filter.mpr ⟨Finset.mem_univ α, hall⟩)
      obtain ⟨jα, hjα⟩ := hex_j
      let Rα : R :=
        Npoly.eval (MvPolynomial.C (P.γ ^ (jα : ℕ) * (α : F))) - Q * symWord P Φ u α jα
      have hRα_ne : Rα ≠ 0 := sub_ne_zero.mpr hjα
      have hRα_deg : Rα.totalDegree ≤ BZ := by
        apply (MvPolynomial.totalDegree_sub _ _).trans
        apply max_le
        · simp only [Npoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          apply mvPoly_totalDegree_sum_le
          intro u_idx _
          exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [← map_pow, MvPolynomial.totalDegree_C, add_zero]; exact hNvec_deg u_idx)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (Nat.add_le_add hQ_deg (symWord_totalDegree_le P Φ u α jα))
      have hsub : H3.filter (fun z => α ∈ frsAgreeSet P (evalWordFamily P Φ u z) (f z)) ⊆
          (Fintype.piFinset A).filter (fun z => MvPolynomial.eval z Rα = 0) := by
        intro z hz
        obtain ⟨hzH3, hz_agr⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_filter.mpr ⟨hH2 (Finset.mem_filter.mp hzH3).left, ?_⟩
        have hspec :=
          congr_arg (fun q : F[X] => q.eval (P.γ ^ (jα : ℕ) * (α : F))) (hspec_H3 z hzH3)
        rw [Polynomial.eval_mul, Polynomial.eval_C] at hspec
        have heq_w : (f z).eval (P.γ ^ (jα : ℕ) * (α : F)) = evalWordFamily P Φ u z α jα :=
          congr_fun (Finset.mem_filter.mp hz_agr).right jα
        rw [heq_w, ← symWord_eval] at hspec
        have hmap_ev :
            MvPolynomial.eval z (Npoly.eval (MvPolynomial.C (P.γ ^ (jα : ℕ) * (α : F)))) =
            (Npoly.map (MvPolynomial.eval z)).eval (P.γ ^ (jα : ℕ) * (α : F)) := by
          simp only [Npoly, Polynomial.eval_finsetSum, Polynomial.map_sum, Polynomial.map_mul,
            Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul, map_pow,
            MvPolynomial.eval_C]
        change MvPolynomial.eval z (Npoly.eval (MvPolynomial.C (P.γ ^ (jα : ℕ) * (α : F))) -
          Q * symWord P Φ u α jα) = 0
        rw [map_sub, hmap_ev, map_mul, ← hspec, sub_self]
      exact (Nat.mul_le_mul_left qA (Finset.card_le_card hsub)).trans
        (mvPolynomial_schwartz_zippel Rα hRα_ne hRα_deg A hq)
    have hdc_lo : t * H3.card ≤ ∑ z ∈ H3, (frsAgreeSet P (evalWordFamily P Φ u z) (f z)).card := by
      calc t * H3.card = ∑ _z ∈ H3, t := by simp [mul_comm]
        _ ≤ ∑ z ∈ H3, (frsAgreeSet P (evalWordFamily P Φ u z) (f z)).card :=
            Finset.sum_le_sum (fun z hz => (hf z (Finset.mem_filter.mp hz).left).right)
    have hdc_swap : ∑ z ∈ H3, (frsAgreeSet P (evalWordFamily P Φ u z) (f z)).card =
        ∑ α : P.D,
          (H3.filter (fun z => α ∈ frsAgreeSet P (evalWordFamily P Φ u z) (f z))).card := by
      calc ∑ z ∈ H3, (frsAgreeSet P (evalWordFamily P Φ u z) (f z)).card
          = ∑ z ∈ H3, ∑ α : P.D,
              if α ∈ frsAgreeSet P (evalWordFamily P Φ u z) (f z) then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro z _
            rw [← Finset.card_filter]
            congr 1
            ext α
            simp
        _ = ∑ α : P.D, ∑ z ∈ H3,
              if α ∈ frsAgreeSet P (evalWordFamily P Φ u z) (f z) then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ α : P.D,
              (H3.filter (fun z => α ∈ frsAgreeSet P (evalWordFamily P Φ u z) (f z))).card := by
            apply Finset.sum_congr rfl
            intro α _
            rw [Finset.card_filter]
    have hdc_hi : qA * (t * H3.card) ≤
        qA * (S.card * H3.card) + (P.D.card - S.card) * (BZ * (Fintype.piFinset A).card) := by
      have h1 :
          qA * ∑ α : P.D,
            (H3.filter (fun z => α ∈ frsAgreeSet P (evalWordFamily P Φ u z) (f z))).card ≤
          qA * (S.card * H3.card) + (P.D.card - S.card) * (BZ * (Fintype.piFinset A).card) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun α : P.D => α ∈ S), mul_add]
        apply Nat.add_le_add
        · apply Nat.mul_le_mul_left qA
          have hS_eq : Finset.univ.filter (fun α : P.D => α ∈ S) = S := by
            ext α
            simp
          rw [hS_eq]
          calc ∑ α ∈ S,
                (H3.filter (fun z => α ∈ frsAgreeSet P (evalWordFamily P Φ u z) (f z))).card
              ≤ ∑ _α ∈ S, H3.card :=
                Finset.sum_le_sum (fun _ _ => Finset.card_le_card (Finset.filter_subset _ _))
            _ = S.card * H3.card := by simp
        · rw [Finset.mul_sum]
          calc ∑ α ∈ Finset.univ.filter (fun α : P.D => α ∉ S),
                qA * (H3.filter (fun z => α ∈ frsAgreeSet P (evalWordFamily P Φ u z) (f z))).card
              ≤ ∑ _α ∈ Finset.univ.filter (fun α : P.D => α ∉ S),
                  (BZ * (Fintype.piFinset A).card) :=
                Finset.sum_le_sum (fun α hα => hbad_α α (Finset.mem_filter.mp hα).right)
            _ = (Finset.univ.filter (fun α : P.D => α ∉ S)).card *
                  (BZ * (Fintype.piFinset A).card) := by simp
            _ = (P.D.card - S.card) * (BZ * (Fintype.piFinset A).card) := by
                congr 1
                have hcompl : Finset.univ.filter (fun α : P.D => α ∉ S) = Finset.univ \ S := by
                  ext α
                  simp
                rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
                  Fintype.card_coe]
      exact (Nat.mul_le_mul_left qA (hdc_lo.trans (le_of_eq hdc_swap))).trans h1
    have hnat_contra :
        (t - S.card) * (qA * H3.card) ≤ (P.D.card - S.card) * (BZ * (Fintype.piFinset A).card) := by
      have hsub_mul :
          (t - S.card) * (qA * H3.card) + qA * (S.card * H3.card) = qA * (t * H3.card) := by
        have : (t - S.card) + S.card = t := Nat.sub_add_cancel (le_of_lt hlt)
        calc (t - S.card) * (qA * H3.card) + qA * (S.card * H3.card)
            = ((t - S.card) + S.card) * (qA * H3.card) := by ring
          _ = t * (qA * H3.card) := by rw [this]
          _ = qA * (t * H3.card) := by ring
      omega
    have hcomp_nat : P.D.card - S.card ≤ (t - S.card) * (P.D.card - t + 1) := by
      set a := t - S.card - 1
      set b := P.D.card - t
      have ha1 : t - S.card = a + 1 := by omega
      have hds : P.D.card - S.card = b + (a + 1) := by omega
      rw [ha1, hds]
      have : (a + 1) * (b + 1) = a * b + b + (a + 1) := by ring
      omega
    have hnat2 :
        (t - S.card) * (qA * H3.card) ≤
          (t - S.card) * ((P.D.card - t + 1) * BZ * (Fintype.piFinset A).card) := by
      calc (t - S.card) * (qA * H3.card)
          ≤ (P.D.card - S.card) * (BZ * (Fintype.piFinset A).card) := hnat_contra
        _ ≤ ((t - S.card) * (P.D.card - t + 1)) * (BZ * (Fintype.piFinset A).card) :=
            Nat.mul_le_mul_right _ hcomp_nat
        _ = (t - S.card) * ((P.D.card - t + 1) * BZ * (Fintype.piFinset A).card) := by ring
    have hnat3 : qA * H3.card ≤ (P.D.card - t + 1) * BZ * (Fintype.piFinset A).card :=
      Nat.le_of_mul_le_mul_left hnat2 (by omega)
    have hR3 :
        (qA * H3.card : ℝ) ≤ (((P.D.card - t + 1) * BZ : ℕ) : ℝ) * (Fintype.piFinset A).card := by
      exact_mod_cast hnat3
    linarith
  have hN_deg : Npoly.natDegree ≤ P.k - 1 := natDegree_sum_fin_C_mul_X_pow_le Nvec
  have hk_le_sS : P.k ≤ P.s * S.card := by
    have h1 : (P.s - r + 1) * t ≤ P.s * t := Nat.mul_le_mul_right t (by omega)
    have h2 : P.s * t ≤ P.s * S.card := Nat.mul_le_mul_left P.s hS_ge_t
    omega
  obtain ⟨zstar, hzstar⟩ := hH3_ne
  obtain ⟨g, hgL, hgz⟩ := gw_lagrange_extract P Φ u Q hQ_ne Npoly hN_deg S hS_ge_t hk_le_sS
    (fun α hα => (Finset.mem_filter.mp hα).right) zstar (Finset.mem_filter.mp hzstar).right
    (f zstar) (hspec_H3 zstar hzstar)
  exact ⟨g, hgL, zstar, (Finset.mem_filter.mp hzstar).left, hgz⟩

/-- Shared evaluation-row basis-extension and Cramer extraction wrapper for correlated agreement
(reused by both the iterated-kernel-shrinkage and point-sampling proximity-gap theorems). -/
theorem gw_extend_eval_rows_and_extract {F ι : Type*} [Field F] [DecidableEq F] [Finite ι]
    {ℓ p Δ r t qA d : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (A : Fin ℓ → Finset F) (hq : ∀ i, qA ≤ (A i).card)
    (u : Fin (p + 1) → P.D → Fin P.s → F)
    (H H1 H2 : Finset (Fin ℓ → F)) (hH : H ⊆ Fintype.piFinset A)
    (hH1_sub : H1 ⊆ H) (hH2_sub : H2 ⊆ H1)
    (f : (Fin ℓ → F) → F[X]) (hf : ∀ z ∈ H, f z ∈ frsList P (evalWordFamily P Φ u z) t)
    (Igood : Finset (Fin P.k)) (hIgood_card : Igood.card + d = P.k)
    (Lmat : Matrix (Fin P.k) (Fin P.k) (MvPolynomial (Fin ℓ) F))
    (rhs : Fin P.k → MvPolynomial (Fin ℓ) F)
    (hLdeg : ∀ i j, (Lmat i j).totalDegree ≤ gwDZ P.D.card P.k P.s r Δ)
    (hrhs_deg : ∀ i, (rhs i).totalDegree ≤ gwDZ P.D.card P.k P.s r Δ)
    (hsys1 : ∀ z ∈ H1, ∀ i ∈ Igood,
      ∑ u_idx : Fin P.k, MvPolynomial.eval z (Lmat i u_idx) * (f z).coeff (u_idx : ℕ) =
        MvPolynomial.eval z (rhs i))
    (hli1 : ∀ z ∈ H1,
      LinearIndependent F (fun i : Igood => fun u_idx : Fin P.k =>
        MvPolynomial.eval z (Lmat i.val u_idx)))
    (evalPts : ι → P.D × Fin P.s)
    (heval_agr : ∀ z ∈ H2, ∀ i : ι,
      (evalPts i).fst ∈ frsAgreeSet P (evalWordFamily P Φ u z) (f z))
    (hker_triv : ∀ z ∈ H2, ∀ v ∈ gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood,
      (∀ i : ι, v.eval (P.γ ^ ((evalPts i).snd : ℕ) * ((evalPts i).fst : F)) = 0) → v = 0)
    (hH2_size : ((P.k * gwDZ P.D.card P.k P.s r Δ +
      (P.D.card - t + 1) * gwBZ P.D.card P.k P.s r Δ : ℕ) : ℝ) * (Fintype.piFinset A).card <
      (qA * H2.card : ℝ)) :
    ∃ g ∈ canonicalList P u t, ∃ z ∈ H, evalPolyTuple Φ g z = f z := by
  have hH2_ne : H2.Nonempty :=
    nonempty_of_nonneg_lt_mul_card H2 (by positivity) hH2_size
  obtain ⟨z0, hz0⟩ := hH2_ne
  let gRows : Igood → (Fin P.k → F) := fun i u_idx => MvPolynomial.eval z0 (Lmat i.val u_idx)
  let hRows : ι → (Fin P.k → F) := fun idx u_idx =>
    (P.γ ^ ((evalPts idx).snd : ℕ) * ((evalPts idx).fst : F)) ^ (u_idx : ℕ)
  have hspan_top : Submodule.span F (Set.range gRows ∪ Set.range hRows) = ⊤ := by
    apply span_eq_top_of_dotProduct_eq_zero_imp
    intro v hv
    let pv : F[X] := ∑ u_idx : Fin P.k, Polynomial.C (v u_idx) * Polynomial.X ^ (u_idx : ℕ)
    have hpv_deg : pv ∈ Polynomial.degreeLT F P.k :=
      mem_degreeLT_sum_C_mul_X_pow Finset.univ id v
    have hpv_coeff : ∀ u_idx : Fin P.k, pv.coeff (u_idx : ℕ) = v u_idx := fun u_idx => by
      simp only [pv, coeff_sum_fin_C_mul_X_pow, u_idx.isLt, ↓reduceDIte, Fin.eta]
    have hpv_in_V : pv ∈ gwRowKer (Lmat.map (MvPolynomial.eval z0)) Igood := by
      refine ⟨?_, hpv_deg⟩
      change (fun i : Igood =>
        ∑ u_idx : Fin P.k, MvPolynomial.eval z0 (Lmat i.val u_idx) * pv.coeff (u_idx : ℕ)) = 0
      funext i
      have h0 := hv (gRows i) (Or.inl ⟨i, rfl⟩)
      simpa [gRows, dotProduct, hpv_coeff] using h0
    have hpv_ev :
        ∀ idx : ι, pv.eval (P.γ ^ ((evalPts idx).snd : ℕ) * ((evalPts idx).fst : F)) = 0 := by
      intro idx
      have h0 := hv (hRows idx) (Or.inr ⟨idx, rfl⟩)
      simp only [pv, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      simpa [hRows, dotProduct, mul_comm] using h0
    have hpv0 : pv = 0 := hker_triv z0 hz0 pv hpv_in_V hpv_ev
    funext u_idx
    rw [← hpv_coeff u_idx, hpv0, Polynomial.coeff_zero, Pi.zero_apply]
  obtain ⟨d', sel, hd'_eq, hli_ext⟩ :=
    exists_fin_extension_to_basis gRows (hli1 z0 (hH2_sub hz0)) hRows hspan_top
  rw [Module.finrank_fin_fun, Fintype.card_coe] at hd'_eq
  have hd_eq : d' = d := by omega
  subst hd_eq
  obtain ⟨g, hgL, z, hzH2, hgz⟩ :=
    gw_cramer_extract_correlated_agreement P Φ hr1 hrs hkn htlo hthi A hq u H2
      (hH2_sub.trans (hH1_sub.trans hH)) f (fun z hz => hf z (hH1_sub (hH2_sub hz)))
      Igood hIgood_card Lmat rhs hLdeg hrhs_deg (fun z hz => hsys1 z (hH2_sub hz))
      (evalPts ∘ sel) (fun z hz b => heval_agr z hz (sel b)) z0 hli_ext hH2_size
  exact ⟨g, hgL, z, hH1_sub (hH2_sub hzH2), hgz⟩

/-- Subcase A elimination and Subcase B lower-triangular linear-system setup on `H1 ⊆ H`. -/
theorem gw_setup_subcase_B {F : Type*} [Field F] [DecidableEq F]
    {ℓ p Δ r t qA : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t)
    (A : Fin ℓ → Finset F) (hq : ∀ i, qA ≤ (A i).card)
    (u : Fin (p + 1) → P.D → Fin P.s → F)
    (H : Finset (Fin ℓ → F)) (hH : H ⊆ Fintype.piFinset A)
    (f : (Fin ℓ → F) → F[X]) (hf : ∀ z ∈ H, f z ∈ frsList P (evalWordFamily P Φ u z) t)
    (hH_gt : ((P.k * gwDZ P.D.card P.k P.s r Δ : ℕ) : ℝ) * (Fintype.piFinset A).card <
      (qA * H.card : ℝ)) :
    ∃ (Igood : Finset (Fin P.k)) (d : ℕ)
      (Lmat : Matrix (Fin P.k) (Fin P.k) (MvPolynomial (Fin ℓ) F))
      (rhs : Fin P.k → MvPolynomial (Fin ℓ) F)
      (H1 : Finset (Fin ℓ → F)),
      Igood.card + d = P.k ∧ d ≤ gwDMax P.k r ∧ H1 ⊆ H ∧
      (∀ i j, (Lmat i j).totalDegree ≤ gwDZ P.D.card P.k P.s r Δ) ∧
      (∀ i, (rhs i).totalDegree ≤ gwDZ P.D.card P.k P.s r Δ) ∧
      (qA * H.card : ℝ) - ((P.k * gwDZ P.D.card P.k P.s r Δ : ℕ) : ℝ) *
        (Fintype.piFinset A).card ≤ (qA * H1.card : ℝ) ∧
      (∀ z ∈ H1, ∀ i ∈ Igood,
        ∑ u_idx : Fin P.k, MvPolynomial.eval z (Lmat i u_idx) * (f z).coeff (u_idx : ℕ) =
          MvPolynomial.eval z (rhs i)) ∧
      (∀ z ∈ H1,
        LinearIndependent F (fun i : Igood => fun u_idx : Fin P.k =>
          MvPolynomial.eval z (Lmat i.val u_idx)) ∧
        Module.finrank F (gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood) = d) := by
  let R := MvPolynomial (Fin ℓ) F
  let dZ := gwDZ P.D.card P.k P.s r Δ
  obtain ⟨a, e, he_lt, ha_deg, ha0_ge, hasucc_ge, _, he_nz, hid⟩ :=
    symbolic_gw_interpolation P Φ hr1 hrs hkn u
  have hlin_H : ∀ z ∈ H,
      (∀ i : Fin P.k,
        ∑ u_idx : Fin P.k,
          (if (u_idx : ℕ) ≤ (i : ℕ) then
            ∑ j : Fin r, MvPolynomial.eval z (a j.succ (e + (i : ℕ) - (u_idx : ℕ))) *
              (P.γ ^ (j : ℕ)) ^ (u_idx : ℕ)
          else 0) * (f z).coeff (u_idx : ℕ) = -MvPolynomial.eval z (a 0 (e + (i : ℕ)))) ∧
      ((∀ j : Fin r, a j.succ e = 0) → MvPolynomial.eval z (a 0 e) = 0) := by
    intro z hz
    have hφC : Function.Injective ((MvPolynomial.eval z).comp MvPolynomial.C) := by
      intro x y h
      simpa using h
    have hres := gw_linear_system_of_agree P Φ hr1 hrs hkn htlo u a e he_lt ha0_ge hasucc_ge hid
      (MvPolynomial.eval z) hφC (f z) (hf z hz).left (frsAgreeSet P (evalWordFamily P Φ u z) (f z))
      (hf z hz).right (fun α hα j => by
        rw [MvPolynomial.eval_C, symWord_eval]
        exact congr_fun (Finset.mem_filter.mp hα).right j)
    refine ⟨fun i => ?_, hres.right⟩
    simpa only [MvPolynomial.eval_C] using hres.left i
  have hsubB : ∃ j : Fin r, a j.succ e ≠ 0 := by
    by_contra hall
    push Not at hall
    have ha0_ne : a 0 e ≠ 0 := by
      obtain ⟨j, hj⟩ := he_nz
      induction j using Fin.cases with
      | zero => exact hj
      | succ j' => exact absurd (hall j') hj
    have hsub : H ⊆ (Fintype.piFinset A).filter (fun z => MvPolynomial.eval z (a 0 e) = 0) :=
      fun z hz => Finset.mem_filter.mpr ⟨hH hz, (hlin_H z hz).right hall⟩
    have hsz := (Nat.mul_le_mul_left qA (Finset.card_le_card hsub)).trans
      (mvPolynomial_schwartz_zippel (a 0 e) ha0_ne (ha_deg 0 e) A hq)
    have hdZ_le : dZ ≤ P.k * dZ := Nat.le_mul_of_pos_left dZ P.hk
    have hsz2 : qA * H.card ≤ P.k * dZ * (Fintype.piFinset A).card :=
      hsz.trans (Nat.mul_le_mul_right _ hdZ_le)
    have hszR : (qA * H.card : ℝ) ≤ ((P.k * dZ : ℕ) : ℝ) * (Fintype.piFinset A).card := by
      exact_mod_cast hsz2
    linarith
  obtain ⟨Igood, d, hIgood_card, hd_le_dmax, hdiag_ne⟩ := gw_symbolic_good_indices P a e hsubB
  let Lmat : Matrix (Fin P.k) (Fin P.k) R := gwSymbolicMatrix P a e
  let rhs : Fin P.k → R := fun i => -a 0 (e + (i : ℕ))
  have hLdeg : ∀ i j, (Lmat i j).totalDegree ≤ dZ :=
    gwSymbolicMatrix_totalDegree_le P a e ha_deg
  have hrhs_deg : ∀ i, (rhs i).totalDegree ≤ dZ := fun i => by
    simp only [rhs, MvPolynomial.totalDegree_neg]
    exact ha_deg _ _
  let gdiag : R := ∏ i ∈ Igood, Lmat i i
  have hgdiag_ne : gdiag ≠ 0 := Finset.prod_ne_zero_iff.mpr hdiag_ne
  have hgdiag_deg : gdiag.totalDegree ≤ P.k * dZ := by
    calc gdiag.totalDegree
        ≤ ∑ _i ∈ Igood, dZ := mvPoly_totalDegree_prod_le _ _ _ (fun i _ => hLdeg i i)
      _ = Igood.card * dZ := by simp
      _ ≤ P.k * dZ := Nat.mul_le_mul_right dZ (by omega)
  let H1 := H.filter (fun z => MvPolynomial.eval z gdiag ≠ 0)
  have hH1_size :
      (qA * H.card : ℝ) - ((P.k * dZ : ℕ) : ℝ) * (Fintype.piFinset A).card ≤ (qA * H1.card : ℝ) :=
    card_filter_mvPolynomial_eval_ne_zero_ge gdiag hgdiag_ne hgdiag_deg A hq H hH
  refine ⟨Igood, d, Lmat, rhs, H1, hIgood_card, hd_le_dmax, Finset.filter_subset _ _,
    hLdeg, hrhs_deg, hH1_size, ?_, ?_⟩
  · intro z hz i _
    have hzH : z ∈ H := (Finset.mem_filter.mp hz).left
    have h1 := (hlin_H z hzH).left i
    convert h1 using 1
    · apply Finset.sum_congr rfl
      intro u_idx _
      congr 1
      simp only [Lmat, gwSymbolicMatrix]
      split_ifs <;> simp [map_sum, map_mul]
    · simp [rhs]
  · intro z hz
    have hgz_ne : MvPolynomial.eval z gdiag ≠ 0 := (Finset.mem_filter.mp hz).right
    have hdiag_z : ∀ i ∈ Igood, (Lmat.map (MvPolynomial.eval z)) i i ≠ 0 := by
      have hprod : ∏ i ∈ Igood, MvPolynomial.eval z (Lmat i i) ≠ 0 := by
        simpa only [gdiag, map_prod] using hgz_ne
      exact Finset.prod_ne_zero_iff.mp hprod
    have htri_z :
        ∀ i j : Fin P.k, (i : ℕ) < (j : ℕ) → (Lmat.map (MvPolynomial.eval z)) i j = 0 := by
      intro i j hij
      simp only [Matrix.map_apply, Lmat, gwSymbolicMatrix_isLowerTriangular P a e hij, map_zero]
    exact gw_good_lower_tri_kernel_finrank (Lmat.map (MvPolynomial.eval z)) Igood hIgood_card
      htri_z hdiag_z

end Cslib.Code.FoldedRSProximityGaps
