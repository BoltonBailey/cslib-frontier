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
    (ha : 0 ≤ a) (hlt : a < (q * S.card : ℝ)) : S.Nonempty :=
  card_pos.1 <| Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, mul_zero] at hlt
    linarith

/-- Double-counting threshold: if every `z ∈ H` has `≥ t` hits in `D` and every `α ∉ S` has
at most `B / qA` hits, then `(D.card - t + 1) * B < qA * H.card` forces `t ≤ S.card`. -/
private theorem card_heavy_ge_of_double_count {α β : Type*} [Fintype α] [DecidableEq α]
    {t qA B : ℕ} (ht : t ≤ Fintype.card α) (H : Finset β) (agr : β → Finset α)
    (hagr : ∀ z ∈ H, t ≤ (agr z).card) (S : Finset α)
    (hbad : ∀ a ∉ S, qA * (H.filter (a ∈ agr ·)).card ≤ B)
    (hH : (Fintype.card α - t + 1) * B < qA * H.card) : t ≤ S.card := by
  by_contra hlt
  let f (a : α) := (H.filter (a ∈ agr ·)).card
  have hdc : qA * (t * H.card) ≤ qA * (S.card * H.card) + (Fintype.card α - S.card) * B := by
    trans qA * ∑ a ∈ S, f a + qA * ∑ a ∈ univ \ S, f a
    · rw [← mul_add, add_comm (∑ a ∈ S, f a), sum_sdiff (subset_univ S)]
      apply Nat.mul_le_mul_left
      simp_rw [f, card_filter, sum_comm (s := univ), sum_ite_mem, univ_inter]
      simpa [mul_comm] using sum_le_sum hagr
    · exact Nat.add_le_add (Nat.mul_le_mul_left qA <| (sum_le_sum fun _ _ => card_le_card
        (filter_subset _ _)).trans_eq (by simp)) ((mul_sum ..).trans_le <|
        (sum_le_sum fun a ha => hbad a (mem_sdiff.1 ha).2).trans_eq (by simp [card_sdiff]))
  zify [ht, (by omega : S.card ≤ t), (by omega : S.card ≤ Fintype.card α)] at hdc hH hlt
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ (t - S.card - 1) * (Fintype.card α - t) by nlinarith)
    (Nat.cast_nonneg B)]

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
  let dZ := gwDZ P.D.card P.k P.s r Δ
  let BZ := gwBZ P.D.card P.k P.s r Δ
  obtain ⟨eRow⟩ : Nonempty ((Igood ⊕ Fin d) ≃ Fin P.k) :=
    ⟨Fintype.equivFinOfCardEq (by simpa using hIgood_card)⟩
  let Asys : Matrix (Igood ⊕ Fin d) (Igood ⊕ Fin d) (MvPolynomial (Fin ℓ) F) :=
    Sum.elim (fun i c => Lmat i.val (eRow c))
      fun b c => MvPolynomial.C ((P.γ ^ ((ω b).snd : ℕ) * ((ω b).fst : F)) ^ (eRow c : ℕ))
  let bsys : Igood ⊕ Fin d → MvPolynomial (Fin ℓ) F :=
    Sum.elim (fun i => rhs i.val) fun b => symWord P Φ u (ω b).fst (ω b).snd
  let Npoly : (MvPolynomial (Fin ℓ) F)[X] := ∑ u_idx : Fin P.k,
    Polynomial.C (Asys.cramer bsys (eRow.symm u_idx)) * Polynomial.X ^ (u_idx : ℕ)
  have hQ_ne : Asys.det ≠ 0 := fun h0 => isUnit_iff_ne_zero.1
    ((Matrix.isUnit_iff_isUnit_det _).1 <| Matrix.linearIndependent_row_iff_isUnit.1 <| by
      convert hli_z0.map' (LinearEquiv.funCongrLeft F F eRow).toLinearMap (by simp) using 1
      ext r c
      change MvPolynomial.eval z0 (Asys r c) = _
      rcases r with i | b <;> simp [Asys])
    ((RingHom.map_det (MvPolynomial.eval z0) Asys).symm.trans (by rw [h0, map_zero]))
  let rowDeg : Igood ⊕ Fin d → ℕ := Sum.elim (fun _ => dZ) (fun _ => 0)
  have hAsys_deg row col : (Asys row col).totalDegree ≤ rowDeg row :=
    row.casesOn (fun i => hLdeg i.val (eRow col)) fun _ => (MvPolynomial.totalDegree_C _).le
  have hQ_deg : Asys.det.totalDegree ≤ P.k * dZ :=
    (mvPoly_totalDegree_det_le Asys rowDeg (fun _ => 0) (by simpa using hAsys_deg)).trans <| by
      simpa [rowDeg] using Nat.mul_le_mul_right dZ (by omega : Igood.card ≤ P.k)
  have hNvec_deg c0 : (Asys.cramer bsys c0).totalDegree ≤ BZ :=
    (mvPoly_totalDegree_det_le (Asys.updateCol c0 bsys) rowDeg (fun c => if c = c0 then Δ else 0)
      fun r c => by
        rw [Matrix.updateCol_apply]
        split_ifs
        · exact r.casesOn (fun i => (hrhs_deg i.val).trans (Nat.le_add_right _ _)) fun b => by
            simpa [bsys, rowDeg] using symWord_totalDegree_le P Φ u (ω b).fst (ω b).snd
        · simpa using hAsys_deg r c).trans <| by
      have : ∑ row, rowDeg row ≤ P.k * dZ := by
        simpa [rowDeg] using Nat.mul_le_mul_right dZ (by omega : Igood.card ≤ P.k)
      simpa only [sum_ite_eq', mem_univ, ↓reduceIte] using (by grind : ∑ r, rowDeg r + Δ ≤ BZ)
  let H3 := H2.filter (MvPolynomial.eval · Asys.det ≠ 0)
  have hH3 : (((P.D.card - t + 1) * BZ : ℕ) : ℝ) * (Fintype.piFinset A).card < qA * H3.card := by
    have := card_filter_mvPolynomial_eval_ne_zero_ge Asys.det hQ_ne hQ_deg A hq H2 hH2
    push_cast at hH2_size this ⊢
    linarith
  have hspec_H3 z (hz : z ∈ H3) :
      Polynomial.C (MvPolynomial.eval z Asys.det) * f z = Npoly.map (MvPolynomial.eval z) := by
    have hzH2 := (mem_filter.1 hz).1
    have hAz_eq : Asys.map (MvPolynomial.eval z) *ᵥ (fun c => (f z).coeff (eRow c : ℕ)) =
        MvPolynomial.eval z ∘ bsys := funext fun row => by
      change ∑ col, MvPolynomial.eval z (Asys row col) * (f z).coeff (eRow col : ℕ) = _
      rcases row with i | b
      · simpa only [Asys, bsys, Sum.elim_inl, Function.comp_apply] using (Equiv.sum_comp eRow
          fun u => MvPolynomial.eval z (Lmat i.val u) * (f z).coeff (u : ℕ)).trans
          (hsys z hzH2 i.val i.property)
      · simp only [Asys, bsys, Sum.elim_inr, Function.comp_apply, MvPolynomial.eval_C, symWord_eval,
          ← congrFun (mem_filter.1 (hω_agr z hzH2 b)).2 (ω b).snd, frsEval]
        rw [Polynomial.eval_eq_sum_range' ((eq_or_ne (f z) 0).elim (fun h0 => h0 ▸ P.hk) fun h0 =>
            (natDegree_lt_iff_degree_lt h0).2 (mem_degreeLT.1 (hf z hzH2).1)),
          ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp eRow]
        exact sum_congr rfl fun _ _ => mul_comm _ _
    ext n
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, coeff_sum_fin_C_mul_X_pow]
    split_ifs with hnk
    · rw [RingHom.map_det (MvPolynomial.eval z) Asys, Matrix.cramer_apply, RingHom.map_det,
        RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_updateCol,
        ← Matrix.cramer_apply, ← hAz_eq, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
        Equiv.apply_symm_apply]
    · rw [(degree_lt_iff_coeff_zero _ _).1 (mem_degreeLT.1 (hf z hzH2).1) n (not_lt.1 hnk),
        mul_zero, map_zero]
  let S : Finset P.D := univ.filter fun α : P.D => ∀ j : Fin P.s,
    Npoly.eval (MvPolynomial.C (P.γ ^ (j : ℕ) * (α : F))) = Asys.det * symWord P Φ u α j
  have hS_ge_t : t ≤ S.card := card_heavy_ge_of_double_count (by simpa using hthi) H3
    (fun z => frsAgreeSet P (evalWordFamily P Φ u z) (f z))
    (fun z hz => (hf z (mem_filter.1 hz).1).2) S (fun α hαS =>
      let ⟨jα, hjα⟩ := not_forall.1 fun h => hαS (mem_filter.2 ⟨mem_univ α, h⟩)
      let pt := P.γ ^ (jα : ℕ) * (α : F)
      (Nat.mul_le_mul_left qA <| card_le_card fun z hz =>
        let ⟨hzH3, hz_agr⟩ := mem_filter.1 hz
        mem_filter.2 ⟨hH2 (mem_filter.1 hzH3).1, by
          simpa only [map_sub, map_mul, ← Polynomial.eval_map_apply, MvPolynomial.eval_C,
            symWord_eval, sub_eq_zero, Polynomial.eval_mul, Polynomial.eval_C,
            show (f z).eval pt = _ from congrFun (mem_filter.1 hz_agr).2 jα] using
            (congrArg (·.eval pt) (hspec_H3 z hzH3)).symm⟩).trans <|
        mvPolynomial_schwartz_zippel (D := BZ) _ (sub_ne_zero.2 hjα) ((totalDegree_sub _ _).trans <|
          max_le (by
            simpa only [Npoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X] using
              mvPoly_totalDegree_sum_le _ _ _ fun _ _ => (totalDegree_mul _ _).trans
                (by simpa only [← map_pow, totalDegree_C, add_zero] using hNvec_deg _))
            ((totalDegree_mul _ _).trans
              (Nat.add_le_add hQ_deg (symWord_totalDegree_le P Φ u α jα)))) A hq)
    (by exact_mod_cast (by simpa only [Fintype.card_coe, mul_assoc, Nat.cast_mul] using hH3 :
      ((((Fintype.card P.D - t + 1) * (BZ * (Fintype.piFinset A).card) : ℕ) : ℝ) <
        ((qA * H3.card : ℕ) : ℝ))))
  obtain ⟨zstar, hzstar⟩ := nonempty_of_nonneg_lt_mul_card H3 (by positivity) hH3
  obtain ⟨g, hgL, hgz⟩ := gw_lagrange_extract P Φ u Asys.det hQ_ne Npoly
    (natDegree_sum_fin_C_mul_X_pow_le _) S hS_ge_t
    (((gw_params_arith P.hk hr1 hrs hkn).2.1.trans htlo).trans
      ((Nat.mul_le_mul_right t (by omega)).trans (Nat.mul_le_mul_left P.s hS_ge_t)))
    (fun _ hα => (mem_filter.1 hα).2) zstar (mem_filter.1 hzstar).2 (f zstar)
    (hspec_H3 zstar hzstar)
  exact ⟨g, hgL, zstar, (mem_filter.1 hzstar).1, hgz⟩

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
  obtain ⟨z0, hz0⟩ := nonempty_of_nonneg_lt_mul_card H2 (by positivity) hH2_size
  let gRows : Igood → (Fin P.k → F) := fun i u_idx => MvPolynomial.eval z0 (Lmat i.val u_idx)
  let hRows : ι → (Fin P.k → F) := fun idx u_idx =>
    (P.γ ^ ((evalPts idx).snd : ℕ) * ((evalPts idx).fst : F)) ^ (u_idx : ℕ)
  obtain ⟨d', sel, hd'_eq, hli_ext⟩ := exists_fin_extension_to_basis gRows (hli1 z0 (hH2_sub hz0))
    hRows <| span_eq_top_of_dotProduct_eq_zero_imp _ fun v hv => by
      let pv : F[X] := ∑ u_idx : Fin P.k, Polynomial.C (v u_idx) * Polynomial.X ^ (u_idx : ℕ)
      have hpv_c (u_idx : Fin P.k) : pv.coeff (u_idx : ℕ) = v u_idx := by
        simp only [pv, coeff_sum_fin_C_mul_X_pow, u_idx.isLt, ↓reduceDIte, Fin.eta]
      have hpv0 : pv = 0 := hker_triv z0 hz0 pv
        ⟨funext fun i => by
            simpa only [gRows, dotProduct, hpv_c, gwRowLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
              Matrix.map_apply, Pi.zero_apply] using hv (gRows i) (Or.inl ⟨i, rfl⟩),
          mem_degreeLT_sum_C_mul_X_pow univ id v⟩ fun idx => by
          simpa only [pv, hRows, dotProduct, Polynomial.eval_finsetSum, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm (v _)] using
            hv (hRows idx) (Or.inr ⟨idx, rfl⟩)
      exact funext fun u_idx => by rw [← hpv_c u_idx, hpv0, Polynomial.coeff_zero, Pi.zero_apply]
  rw [Module.finrank_fin_fun, Fintype.card_coe] at hd'_eq
  obtain rfl : d' = d := by omega
  obtain ⟨g, hgL, z, hzH2, hgz⟩ := gw_cramer_extract_correlated_agreement P Φ hr1 hrs hkn htlo hthi
    A hq u H2 (hH2_sub.trans (hH1_sub.trans hH)) f (fun z hz => hf z (hH1_sub (hH2_sub hz)))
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
  obtain ⟨a, e, he_lt, ha_deg, ha0_ge, hasucc_ge, _, he_nz, hid⟩ :=
    symbolic_gw_interpolation P Φ hr1 hrs hkn u
  have hlin_H (z : Fin ℓ → F) (hz : z ∈ H) :=
    gw_linear_system_of_agree P Φ hr1 hrs hkn htlo u a e he_lt ha0_ge hasucc_ge hid
      (MvPolynomial.eval z) (fun _ _ h => by simpa using h) (f z) (hf z hz).1
      (frsAgreeSet P (evalWordFamily P Φ u z) (f z)) (hf z hz).2 fun α hα j => by
        rw [MvPolynomial.eval_C, symWord_eval]
        exact congrFun (mem_filter.1 hα).2 j
  obtain ⟨Igood, d, hIgood_card, hd_le_dmax, hdiag_ne⟩ := gw_symbolic_good_indices P a e <|
    by_contra fun hall =>
      have hall' : ∀ j : Fin r, a j.succ e = 0 := fun j => not_ne_iff.1 (not_exists.1 hall j)
      hH_gt.not_ge <| by
        exact_mod_cast ((Nat.mul_le_mul_left qA <| card_le_card fun z hz =>
            mem_filter.2 ⟨hH hz, (hlin_H z hz).2 hall'⟩).trans
          (mvPolynomial_schwartz_zippel (a 0 e) (let ⟨j, hj⟩ := he_nz
              Fin.cases (motive := fun j => a j e ≠ 0 → a 0 e ≠ 0) id
                (fun j' h => absurd (hall' j') h) j hj)
            (ha_deg 0 e) A hq)).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ P.hk))
  let Lmat := gwSymbolicMatrix P a e
  have hLdeg := gwSymbolicMatrix_totalDegree_le P a e ha_deg
  refine ⟨Igood, d, Lmat, fun i => -a 0 (e + (i : ℕ)),
    H.filter (MvPolynomial.eval · (∏ i ∈ Igood, Lmat i i) ≠ 0),
    hIgood_card, hd_le_dmax, filter_subset _ _, hLdeg, fun _ => by simpa using ha_deg _ _,
    card_filter_mvPolynomial_eval_ne_zero_ge _ (prod_ne_zero_iff.2 hdiag_ne)
      ((mvPoly_totalDegree_prod_le _ _ _ fun i _ => hLdeg i i).trans <| by
        simpa using Nat.mul_le_mul_right _ (by omega : Igood.card ≤ P.k)) A hq H hH,
    fun z hz i _ => by
      convert (hlin_H z (mem_filter.1 hz).1).1 i using 1
      · exact sum_congr rfl fun _ _ => congrArg (· * _) (by
          simp only [Lmat, gwSymbolicMatrix]
          split_ifs <;> simp [map_sum, map_mul])
      · simp,
    fun z hz => gw_good_lower_tri_kernel_finrank (Lmat.map (MvPolynomial.eval z)) Igood hIgood_card
      (fun _ _ hij => by simp [Lmat, gwSymbolicMatrix_isLowerTriangular P a e hij]) fun i hi => by
        simpa only [Matrix.map_apply] using
          prod_ne_zero_iff.1 (by simpa only [map_prod] using (mem_filter.1 hz).2) i hi⟩

end Cslib.Code.FoldedRSProximityGaps
