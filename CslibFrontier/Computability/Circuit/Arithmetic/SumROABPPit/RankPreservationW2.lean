/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Concentration
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Generator
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Model
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finset.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.ConcentrationW2
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.HittingLemmas
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.MatrixRank
import CslibFrontier.Foundations.Data.MvPolynomial.SplitRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.SumRing
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Width-2 Interval Rank Preservation and Single-ROABP Hitting Set

This module establishes padded interval generic-rank preservation for unknown-order width-2 ROABPs
under the `2`-spike division-free Shpilka–Volkovich generator `svGen α 2` over **every** field
`F` and every field extension `E` equipped with an injective node map `α : Fin n → E`.

## Main results

- `intervalRankPreservation_svGen_two`: `svGenFrac α 2` preserves exact generic ranks of all
  padded intervals `[p, q] ⊆ [0, n + 1]` (including boundary endpoints `0` and `n + 1`).
- `aeval_svGen_two_ne_zero_single_w2`: sharp `K(1, 2) ≤ 2` formal hitting for single width-2
  unknown-order ROABPs over every field `F`.
- `isHittingSet_single_w2`, `exists_hittingSet_single_w2`: explicit finite hitting set of size
  `≤ 4 * n ^ 6 * d ^ 4` given any injection `Fin (minFieldSize n D) → E` (`1 ≤ n`, `1 ≤ d`,
  `D ≤ n * d`).
-/

public section

namespace Cslib.Circuits.Arithmetic.SumROABPPit

open MvPolynomial
open scoped Polynomial Matrix

private abbrev SVPoly (E : Type*) [CommSemiring E] (k : ℕ) := MvPolynomial (Fin k ⊕ Fin k) E
private abbrev SVFrac (E : Type*) [Field E] (k : ℕ) := FractionRing (SVPoly E k)

private theorem aeval_svGenFrac_eq {E : Type*} [Field E] {n : ℕ} (α : Fin n → E) (k : ℕ)
    (f : MvPolynomial (Fin n) E) :
    MvPolynomial.aeval (svGenFrac α k) f =
      algebraMap (SVPoly E k) (SVFrac E k) (MvPolynomial.aeval (svGen α k) f) :=
  MvPolynomial.aeval_algebraMap_apply (R := E) (A := SVPoly E k) (B := SVFrac E k)
    (svGen α k) f

/-! ### §1. Elementary `2 × 2` Specialization and Support Helpers -/

private theorem aeval_svGen_ne_zero_of_at_most_two_vars {E : Type*} [Field E] {n : ℕ}
    {α : Fin n → E} (hα : Function.Injective α) {S : Set (Fin n)} {H : MvPolynomial (Fin n) E}
    (hH : H ≠ 0) (hsupp : H ∈ MvPolynomial.supported E S)
    (hS : S = ∅ ∨ (∃ x, S = {x}) ∨ (∃ x y, x ≠ y ∧ S = {x, y})) :
    MvPolynomial.aeval (svGen α 1) H ≠ 0 := by
  classical
  rcases hS with rfl | ⟨x, rfl⟩ | ⟨x, y, hxy, rfl⟩
  · have hHc : H = C (H.coeff 0) := by
      rw [MvPolynomial.as_sum H, Finset.sum_eq_single 0]
      · simp
      · intro d hd hd0
        exfalso
        apply hd0
        ext v
        by_contra hv
        exact Set.notMem_empty v (MvPolynomial.mem_supported.mp hsupp (Finset.mem_coe.mpr
          ((MvPolynomial.mem_vars_iff_mem_support v).mpr
            ⟨d, hd, Finsupp.mem_support_iff.mpr hv⟩)))
      · intro hnot
        obtain ⟨m, hm⟩ := support_nonempty.mpr hH
        have hm0 : m = 0 := by
          ext v
          by_contra hv
          exact Set.notMem_empty v (MvPolynomial.mem_supported.mp hsupp (Finset.mem_coe.mpr
            ((MvPolynomial.mem_vars_iff_mem_support v).mpr
              ⟨m, hm, Finsupp.mem_support_iff.mpr hv⟩)))
        exact absurd (hm0 ▸ hm) hnot
    rw [hHc, aeval_C, algebraMap_eq, ne_eq, C_eq_zero]
    exact fun hc => hH (by rw [hHc, hc, map_zero])
  · let q : E[X] := MvPolynomial.aeval (fun v : Fin n => if v = x then Polynomial.X else 0) H
    have hq_eq : Polynomial.aeval (X x : MvPolynomial (Fin n) E) q = H := by
      have h1 : Polynomial.aeval (X x : MvPolynomial (Fin n) E) q =
          MvPolynomial.aeval (fun v : Fin n => if v = x then (X x : MvPolynomial (Fin n) E) else 0)
            H := by
        dsimp only [q]
        rw [← AlgHom.comp_apply]
        exact congrArg (fun g : MvPolynomial (Fin n) E →ₐ[E] _ => g H)
          (MvPolynomial.algHom_ext fun v => by
            simp only [AlgHom.comp_apply, aeval_X]
            split_ifs <;> simp)
      rw [h1]
      exact (MvPolynomial.aeval_congr_of_mem_supported hsupp fun v hv => by
        simp [Set.mem_singleton_iff.mp hv]).trans (MvPolynomial.aeval_X_left_apply H)
    have hq_ne : q ≠ 0 := fun hz => hH (by rw [← hq_eq, hz, map_zero])
    have hev : MvPolynomial.aeval (svGen α 1) H = Polynomial.aeval (svGen α 1 x) q := by
      rw [← hq_eq, ← Polynomial.aeval_algHom_apply]
      simp
    rw [hev]
    exact svGen_coord_transcendental le_rfl hα x hq_ne
  · let Q : MvPolynomial (Fin 2) E := MvPolynomial.aeval
      (fun v : Fin n => if v = x then (X 0 : MvPolynomial (Fin 2) E) else if v = y then X 1 else 0)
      H
    have hQ_eq : MvPolynomial.aeval ![X x, X y] Q = H := by
      have h1 : MvPolynomial.aeval ![(X x : MvPolynomial (Fin n) E), X y] Q =
          MvPolynomial.aeval (fun v : Fin n =>
            if v = x then (X x : MvPolynomial (Fin n) E) else if v = y then X y else 0) H := by
        dsimp only [Q]
        rw [← AlgHom.comp_apply]
        exact congrArg (fun g : MvPolynomial (Fin n) E →ₐ[E] _ => g H)
          (MvPolynomial.algHom_ext fun v => by
            simp only [AlgHom.comp_apply, aeval_X]
            split_ifs <;> simp)
      rw [h1]
      exact (MvPolynomial.aeval_congr_of_mem_supported hsupp fun v hv => by
        rcases hv with rfl | rfl
        · simp
        · simp [hxy.symm]).trans (MvPolynomial.aeval_X_left_apply H)
    have hQ_ne : Q ≠ 0 := fun hz => hH (by rw [← hQ_eq, hz, map_zero])
    have hev : MvPolynomial.aeval (svGen α 1) H =
        MvPolynomial.aeval ![svGen α 1 x, svGen α 1 y] Q := by
      rw [← hQ_eq, ← AlgHom.comp_apply]
      exact congrArg (fun f : MvPolynomial (Fin 2) E →ₐ[E] _ => f Q)
        (MvPolynomial.algHom_ext fun k => by fin_cases k <;> simp)
    rw [hev]
    exact fun hz => hQ_ne ((algebraicIndependent_iff.mp
      (svGen_pair_algebraicIndependent le_rfl hα hxy)) Q hz)

private theorem aeval_X_mem_supported_singleton {E : Type*} [Field E] {n : ℕ} (v : Fin n)
    (p : E[X]) : Polynomial.aeval (X v : MvPolynomial (Fin n) E) p ∈
      MvPolynomial.supported E {v} := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial k r =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem ((MvPolynomial.supported E _).algebraMap_mem _)
      (pow_mem (MvPolynomial.mem_supported.mpr fun u hu => Set.mem_singleton_iff.mpr (by
        simpa only [Finset.mem_coe, MvPolynomial.vars_X, Finset.mem_singleton] using hu)) k)

/-- Variable support of a padded layer: empty for boundary layers `0` and `n + 1`, and the
singleton `{P.order ⟨t - 1, _⟩}` for internal layers `1 ≤ t ≤ n`. -/
private def paddedLayerVarSet {E : Type*} [Field E] {n d w : ℕ}
    (P : UnknownOrderROABP E n d w) (t : Fin (n + 2)) : Set (Fin n) :=
  if h : 1 ≤ t.val ∧ t.val ≤ n then {P.order ⟨t.val - 1, by omega⟩} else ∅

private theorem paddedLayer_mem_supported {E : Type*} [Field E] {n d w : ℕ}
    (P : UnknownOrderROABP E n d w) (t : Fin (n + 2)) (i j : Fin w) :
    P.paddedLayer t i j ∈ MvPolynomial.supported E (paddedLayerVarSet P t) := by
  unfold UnknownOrderROABP.paddedLayer
  split_ifs with h0 hn
  · unfold paddedLayerVarSet
    rw [dite_eq_right (by omega)]
    simp only [UnknownOrderROABP.leftBoundaryMat, Matrix.of_apply]
    split_ifs
    · exact (MvPolynomial.supported E ∅).algebraMap_mem _
    · exact zero_mem _
  · unfold paddedLayerVarSet
    rw [dite_eq_left ⟨by omega, hn⟩]
    simp only [Matrix.map_apply]
    exact aeval_X_mem_supported_singleton _ _
  · unfold paddedLayerVarSet
    rw [dite_eq_right (by omega)]
    simp only [UnknownOrderROABP.rightBoundaryMat, Matrix.of_apply]
    split_ifs
    · exact (MvPolynomial.supported E ∅).algebraMap_mem _
    · exact zero_mem _

private theorem aeval_svGenFrac_one_ne_zero {E : Type*} [Field E] {n : ℕ}
    {α : Fin n → E} (hα : Function.Injective α) {f : MvPolynomial (Fin n) E} (hf : f ≠ 0)
    {S : Set (Fin n)} (hsupp : f ∈ MvPolynomial.supported E S)
    (hSc : S = ∅ ∨ (∃ x, S = {x}) ∨ (∃ x y, x ≠ y ∧ S = {x, y})) :
    MvPolynomial.aeval (svGenFrac α 1) f ≠ 0 := fun hz => by
  rw [aeval_svGenFrac_eq] at hz
  exact aeval_svGen_ne_zero_of_at_most_two_vars hα hf hsupp hSc
    (IsFractionRing.injective (SVPoly E 1) (SVFrac E 1) (by rwa [map_zero]))

private theorem paddedLayer_varSet_card {E : Type*} [Field E] {n d w : ℕ}
    (P : UnknownOrderROABP E n d w) (t : Fin (n + 2)) :
    paddedLayerVarSet P t = ∅ ∨ ∃ x, paddedLayerVarSet P t = {x} := by
  unfold paddedLayerVarSet
  split_ifs with h
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

private theorem paddedLayer_det_mem_supported {E : Type*} [Field E] {n d : ℕ}
    (P : UnknownOrderROABP E n d 2) (t : Fin (n + 2)) :
    (P.paddedLayer t).det ∈ MvPolynomial.supported E (paddedLayerVarSet P t) := by
  rw [Matrix.det_fin_two]
  exact sub_mem (mul_mem (paddedLayer_mem_supported P t 0 0) (paddedLayer_mem_supported P t 1 1))
    (mul_mem (paddedLayer_mem_supported P t 0 1) (paddedLayer_mem_supported P t 1 0))

private theorem paddedLayer_eval_sv1_rank {E : Type*} [Field E] {n d : ℕ}
    (P : UnknownOrderROABP E n d 2) {α : Fin n → E} (hα : Function.Injective α)
    (t : Fin (n + 2)) :
    ((P.paddedLayer t).map (MvPolynomial.aeval (svGenFrac α 1))).rank =
      genericRank (P.paddedLayer t) :=
  rank_map_eq_genericRank_two_by_two (MvPolynomial.aeval (svGenFrac α 1)).toRingHom
    (P.paddedLayer t)
    (fun hdet => aeval_svGenFrac_one_ne_zero hα hdet (paddedLayer_det_mem_supported P t)
      ((paddedLayer_varSet_card P t).imp id Or.inl))
    (fun i j hij => aeval_svGenFrac_one_ne_zero hα hij (paddedLayer_mem_supported P t i j)
      ((paddedLayer_varSet_card P t).imp id Or.inl))

private theorem aeval_svGenFrac_two_ne_zero_of_one {E : Type*} [Field E] {n : ℕ}
    {α : Fin n → E} {f : MvPolynomial (Fin n) E}
    (h1 : MvPolynomial.aeval (svGenFrac α 1) f ≠ 0) :
    MvPolynomial.aeval (svGenFrac α 2) f ≠ 0 := fun h2 => by
  rw [aeval_svGenFrac_eq] at h1 h2
  have h2' : MvPolynomial.aeval (svGen α (1 + 1)) f = 0 :=
    IsFractionRing.injective (SVPoly E 2) (SVFrac E 2) (by rwa [map_zero])
  let drop : MvPolynomial (Fin (1 + 1) ⊕ Fin (1 + 1)) E →ₐ[E] MvPolynomial (Fin 1 ⊕ Fin 1) E :=
    MvPolynomial.aeval fun v =>
      match v with
      | Sum.inl j =>
          if hj : j.val < 1 then (X (Sum.inl ⟨j.val, hj⟩) : MvPolynomial (Fin 1 ⊕ Fin 1) E) else 0
      | Sum.inr j =>
          if hj : j.val < 1 then (X (Sum.inr ⟨j.val, hj⟩) : MvPolynomial (Fin 1 ⊕ Fin 1) E) else 0
  have hd := congrArg drop h2'
  rw [map_zero, ← AlgHom.comp_apply, show drop.comp (MvPolynomial.aeval (svGen α (1 + 1))) =
      MvPolynomial.aeval (svGen α 1) from MvPolynomial.algHom_ext fun i => by
        rw [AlgHom.comp_apply, aeval_X, aeval_X, ← aeval_dropRight_svGen α 1 1 i]
        congr 1
        exact MvPolynomial.algHom_ext fun v => by cases v <;> simp [drop]] at hd
  exact h1 (by rw [hd, map_zero])

private theorem paddedLayer_eval_sv2_rank {E : Type*} [Field E] {n d : ℕ}
    (P : UnknownOrderROABP E n d 2) {α : Fin n → E} (hα : Function.Injective α)
    (t : Fin (n + 2)) :
    ((P.paddedLayer t).map (MvPolynomial.aeval (svGenFrac α 2))).rank =
      genericRank (P.paddedLayer t) :=
  rank_map_eq_genericRank_two_by_two (MvPolynomial.aeval (svGenFrac α 2)).toRingHom
    (P.paddedLayer t)
    (fun hdet => aeval_svGenFrac_two_ne_zero_of_one
      (aeval_svGenFrac_one_ne_zero hα hdet (paddedLayer_det_mem_supported P t)
        ((paddedLayer_varSet_card P t).imp id Or.inl)))
    (fun i j hij => aeval_svGenFrac_two_ne_zero_of_one
      (aeval_svGenFrac_one_ne_zero hα hij (paddedLayer_mem_supported P t i j)
        ((paddedLayer_varSet_card P t).imp id Or.inl)))

private theorem paddedLayer_coeff_zero_outside {E : Type*} [Field E] {n d w : ℕ}
    (P : UnknownOrderROABP E n d w) (t : Fin (n + 2)) {i j : Fin w} {m : Fin n →₀ ℕ}
    (hm : (P.paddedLayer t i j).coeff m ≠ 0) {v : Fin n} (hv : m v ≠ 0) :
    1 ≤ t.val ∧ t.val ≤ n ∧ (P.order.symm v).val + 1 = t.val := by
  have hmem := MvPolynomial.mem_supported.mp (paddedLayer_mem_supported P t i j)
    (Finset.mem_coe.mpr ((MvPolynomial.mem_vars_iff_mem_support v).mpr
      ⟨m, mem_support_iff.mpr hm, Finsupp.mem_support_iff.mpr hv⟩))
  unfold paddedLayerVarSet at hmem
  split_ifs at hmem with ht
  · rw [Set.mem_singleton_iff] at hmem
    refine ⟨ht.1, ht.2, ?_⟩
    rw [hmem, Equiv.symm_apply_apply]
    dsimp only
    omega
  · exact absurd hmem (Set.notMem_empty v)

private theorem paddedIntervalProd_split_ends {E : Type*} [Field E] {n d w : ℕ}
    (P : UnknownOrderROABP E n d w) {t₁ t₂ : Fin (n + 2)} (hlt : t₁.val < t₂.val) :
    P.paddedIntervalProd t₁.val t₂.val =
      P.paddedLayer t₁ * P.intervalProd t₁.val (t₂.val - 1) * P.paddedLayer t₂ := by
  by_cases hadj : t₁.val + 1 = t₂.val
  · rw [show t₂.val - 1 = t₁.val by omega, P.intervalProd_empty le_rfl, Matrix.mul_one,
      ← P.paddedIntervalProd_mul (m := t₁.val) le_rfl (by omega),
      show t₁.val + 1 = t₂.val from hadj,
      P.paddedIntervalProd_singleton t₁, P.paddedIntervalProd_singleton t₂]
  · rw [← P.paddedIntervalProd_mul (m := t₂.val - 1) (by omega) (by omega),
      ← P.paddedIntervalProd_mul (m := t₁.val) le_rfl (by omega),
      show t₂.val - 1 + 1 = t₂.val by omega,
      P.paddedIntervalProd_singleton t₁, P.paddedIntervalProd_singleton t₂,
      P.paddedIntervalProd_eq_intervalProd (by omega)]

private theorem paddedIntervalProd_isUnit_of_all_rank_two {E : Type*} [Field E] {n d : ℕ}
    (P : UnknownOrderROABP E n d 2) {α : Fin n → E} (hα : Function.Injective α)
    {p q : ℕ} (hq : q ≤ n + 1)
    (hall : ∀ t : Fin (n + 2), p ≤ t.val → t.val ≤ q → genericRank (P.paddedLayer t) = 2) :
    IsUnit ((P.paddedIntervalProd p q).map (MvPolynomial.aeval (svGenFrac α 2))) := by
  have hdet_one : ∀ a b : ℕ, b < a →
      ((P.paddedIntervalProd a b).map (MvPolynomial.aeval (svGenFrac α 2))).det = 1 :=
    fun a b hlt => by
    have hnil : (List.finRange (n + 2)).filter (fun t => decide (a ≤ t.val ∧ t.val < b + 1)) = [] :=
      List.filter_eq_nil_iff.mpr fun t _ => by simp only [decide_eq_true_eq]; omega
    rw [UnknownOrderROABP.paddedIntervalProd, hnil, List.map_nil, List.prod_nil,
      show (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) E)).map
        (MvPolynomial.aeval (svGenFrac α 2)) = 1 from
          map_one (RingHom.mapMatrix (MvPolynomial.aeval (svGenFrac α 2)).toRingHom),
      Matrix.det_one]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  induction q with
  | zero =>
    by_cases hp : p = 0
    · subst hp
      rw [P.paddedIntervalProd_singleton ⟨0, by omega⟩]
      exact (rank_eq_full_iff_det_ne_zero _).mp
        ((paddedLayer_eval_sv2_rank P hα ⟨0, by omega⟩).trans (hall ⟨0, by omega⟩ le_rfl le_rfl))
    · rw [hdet_one p 0 (by omega)]
      exact one_ne_zero
  | succ q ih =>
    by_cases hp : q + 1 < p
    · rw [hdet_one p (q + 1) hp]
      exact one_ne_zero
    by_cases hpe : p = q + 1
    · subst hpe
      rw [P.paddedIntervalProd_singleton ⟨q + 1, by omega⟩]
      exact (rank_eq_full_iff_det_ne_zero _).mp
        ((paddedLayer_eval_sv2_rank P hα ⟨q + 1, by omega⟩).trans
          (hall ⟨q + 1, by omega⟩ le_rfl le_rfl))
    · rw [← P.paddedIntervalProd_mul (m := q) (by omega) le_rfl,
        P.paddedIntervalProd_singleton ⟨q + 1, by omega⟩, Matrix.map_mul, Matrix.det_mul]
      have h1 := ih (by omega) fun t h1 h2 => hall t h1 (by omega)
      have h2 := (rank_eq_full_iff_det_ne_zero _).mp
        ((paddedLayer_eval_sv2_rank P hα ⟨q + 1, by omega⟩).trans
          (hall ⟨q + 1, by omega⟩ (by dsimp only; omega) le_rfl))
      exact mul_ne_zero h1 h2

/-! ### §2. Adjacent Rank-1 Pair Nonvanishing on `svGen α 2` -/

private theorem adj_pair_eval_sv2_ne_zero {E : Type*} [Field E] {n d : ℕ}
    (P : UnknownOrderROABP E n d 2) {α : Fin n → E} (hα : Function.Injective α)
    {t₁ t₂ : Fin (n + 2)} (hlt : t₁.val < t₂.val)
    (hr1 : genericRank (P.paddedLayer t₁) = 1) (hr2 : genericRank (P.paddedLayer t₂) = 1)
    (hmid : ∀ s : Fin n, t₁.val ≤ s.val → s.val < t₂.val - 1 →
      genericRank (P.paddedLayer ⟨s.val + 1, by omega⟩) = 2)
    (hne : P.paddedIntervalProd t₁.val t₂.val ≠ 0) :
    (P.paddedIntervalProd t₁.val t₂.val).map (MvPolynomial.aeval (svGenFrac α 2)) ≠ 0 := by
  classical
  let φ₁ : Fin n → SVFrac E 1 := svGenFrac α 1
  set M₁ := P.paddedLayer t₁
  set U := P.intervalProd t₁.val (t₂.val - 1)
  set M₂ := P.paddedLayer t₂
  rw [paddedIntervalProd_split_ends P hlt] at hne ⊢
  obtain ⟨i₀, j₀, m, hm⟩ : ∃ (i₀ j₀ : Fin 2) (m : Fin n →₀ ℕ), ((M₁ * U * M₂) i₀ j₀).coeff m ≠ 0 :=
    by_contra fun hall => by
      push Not at hall
      exact hne (Matrix.ext fun i j => MvPolynomial.ext _ _ fun m => hall i j m)
  let inMid : Fin n → Prop :=
    fun v => t₁.val ≤ (P.order.symm v).val ∧ (P.order.symm v).val < t₂.val - 1
  let mMid : Fin n →₀ ℕ := m.filter inMid
  let mEnd : Fin n →₀ ℕ := m.filter fun v => ¬ inMid v
  let H : MvPolynomial (Fin n) E :=
    ∑ a : Fin 2, ∑ b : Fin 2, C ((U a b).coeff mMid) * (M₁ i₀ a * M₂ b j₀)
  have hH_coeff : H.coeff mEnd = ((M₁ * U * M₂) i₀ j₀).coeff m := by
    have hmul_eq : (M₁ * U * M₂) i₀ j₀ = ∑ a : Fin 2, ∑ b : Fin 2, U a b * (M₁ i₀ a * M₂ b j₀) := by
      sum_ring [Matrix.mul_apply]
    rw [hmul_eq]
    simp only [H, coeff_sum, coeff_C_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    refine (coeff_mul_of_disjoint_pred inMid
      (fun d hd v hv =>
        intervalProd_coeff_support P t₁.val (t₂.val - 1) hd (Finsupp.mem_support_iff.mpr hv))
      (fun d hd v hv hvm => by
        rw [coeff_mul] at hd
        obtain ⟨⟨c₁, c₂⟩, hc, hc_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
        have hcs := congrArg (fun f : Fin n →₀ ℕ => f v) (Finset.mem_antidiagonal.mp hc)
        simp only [add_apply] at hcs
        rcases (by omega : c₁ v ≠ 0 ∨ c₂ v ≠ 0) with hcv1 | hcv2
        · have := paddedLayer_coeff_zero_outside P t₁ (left_ne_zero_of_mul hc_ne) hcv1
          omega
        · have := paddedLayer_coeff_zero_outside P t₂ (right_ne_zero_of_mul hc_ne) hcv2
          omega) m).symm
  have hH_ev1 : MvPolynomial.aeval φ₁ H ≠ 0 := by
    refine aeval_svGenFrac_one_ne_zero hα (fun hz => hm (by rw [← hH_coeff, hz]; rfl))
      (sum_mem fun a _ => sum_mem fun b _ => mul_mem ((MvPolynomial.supported E _).algebraMap_mem _)
        (mul_mem (MvPolynomial.supported_mono Set.subset_union_left
            (paddedLayer_mem_supported P t₁ i₀ a))
          (MvPolynomial.supported_mono Set.subset_union_right
            (paddedLayer_mem_supported P t₂ b j₀)))) ?_
    unfold paddedLayerVarSet
    split_ifs with ht1 ht2 ht2
    · exact Or.inr (Or.inr ⟨P.order ⟨t₁.val - 1, by omega⟩, P.order ⟨t₂.val - 1, by omega⟩,
        fun he => by have := congrArg Fin.val (P.order.injective he); dsimp only at this; omega,
        Set.singleton_union⟩)
    · exact Or.inr (Or.inl ⟨_, Set.union_empty _⟩)
    · exact Or.inr (Or.inl ⟨_, Set.empty_union _⟩)
    · exact Or.inl (Set.empty_union _)
  set A₁ : Matrix (Fin 2) (Fin 2) (SVFrac E 1) := M₁.map (MvPolynomial.aeval φ₁)
  set A₂ : Matrix (Fin 2) (Fin 2) (SVFrac E 1) := M₂.map (MvPolynomial.aeval φ₁)
  have hA1_r1 : A₁.rank = 1 := (paddedLayer_eval_sv1_rank P hα t₁).trans hr1
  have hA2_r1 : A₂.rank = 1 := (paddedLayer_eval_sv1_rank P hα t₂).trans hr2
  obtain ⟨iL, hiL⟩ :=
    Function.ne_iff.mp (Matrix.rank_eq_zero_iff.not.mp (by omega : A₁.rank ≠ 0))
  obtain ⟨jL, hA1_piv⟩ := Function.ne_iff.mp hiL
  obtain ⟨iR, hiR⟩ :=
    Function.ne_iff.mp (Matrix.rank_eq_zero_iff.not.mp (by omega : A₂.rank ≠ 0))
  obtain ⟨jR, hA2_piv⟩ := Function.ne_iff.mp hiR
  have hA1_out := smul_eq_outer_of_det_zero A₁ ((rank_one_iff_two_by_two A₁).mp hA1_r1).right iL jL
  have hA2_out := smul_eq_outer_of_det_zero A₂ ((rank_one_iff_two_by_two A₂).mp hA2_r1).right iR jR
  set PF₁ := P.baseChange (E := SVFrac E 1)
  set q₁ : Fin 2 → SVFrac E 1 := fun a => A₁ iL a
  set p₂ : Fin 2 → SVFrac E 1 := fun b => A₂ b jR
  set Ush := shiftedFrozenInterval PF₁ φ₁ ∅ t₁.val (t₂.val - 1)
  let rowU : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin n) (SVFrac E 1)) :=
    (Matrix.of fun (_ : Fin 1) a => (C : SVFrac E 1 →+* MvPolynomial (Fin n) (SVFrac E 1)) (q₁ a)) *
      Ush
  let Λ : Matrix (Fin 1) (Fin 2) (SVFrac E 1) →ₗ[SVFrac E 1] SVFrac E 1 :=
    { toFun := fun M => ∑ b : Fin 2, M 0 b * p₂ b
      map_add' := fun X Y => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r X => by
        simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hg_ne : applyDualMat Λ rowU ≠ 0 := by
    let unsh : MvPolynomial (Fin n) (SVFrac E 1) := ∑ a : Fin 2, ∑ b : Fin 2,
      C (q₁ a) * MvPolynomial.map (algebraMap E (SVFrac E 1)) (U a b) * C (p₂ b)
    have hunsh_ne : unsh ≠ 0 := fun hz => by
      have hc : (A₁ iL jL * A₂ iR jR) * MvPolynomial.aeval φ₁ H =
          A₁ i₀ jL * A₂ iR j₀ * unsh.coeff mMid := by
        simp only [H, unsh, map_sum, map_mul, aeval_C, coeff_sum, coeff_C_mul, mul_comm _ (C _),
          MvPolynomial.coeff_map, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have h1 := congrFun (congrFun hA1_out i₀) a
        have h2 := congrFun (congrFun hA2_out b) j₀
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at h1 h2
        change A₁ iL jL * A₂ iR jR *
            (algebraMap E (SVFrac E 1) ((U a b).coeff mMid) * (A₁ i₀ a * A₂ b j₀)) =
          A₁ i₀ jL * A₂ iR j₀ *
            (p₂ b * (q₁ a * algebraMap E (SVFrac E 1) ((U a b).coeff mMid)))
        rw [show A₁ iL jL * A₂ iR jR *
              (algebraMap E (SVFrac E 1) ((U a b).coeff mMid) * (A₁ i₀ a * A₂ b j₀)) =
            (A₁ iL jL * A₁ i₀ a) * (A₂ iR jR * A₂ b j₀) *
              algebraMap E (SVFrac E 1) ((U a b).coeff mMid) by ring, h1, h2]
        ring
      rw [hz, show (0 : MvPolynomial (Fin n) (SVFrac E 1)).coeff mMid = 0 from rfl, mul_zero] at hc
      exact mul_ne_zero (mul_ne_zero hA1_piv hA2_piv) hH_ev1 hc
    have hshift_eq : shiftFreeze φ₁ ∅ unsh = applyDualMat Λ rowU := MvPolynomial.ext _ _ fun d => by
      rw [coeff_applyDualMat]
      simp only [unsh, Λ, LinearMap.coe_mk, AddHom.coe_mk, rowU, matCoeff, Matrix.map_apply,
        Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul, shiftFreeze, aeval_C, algebraMap_eq,
        Ush, shiftedFrozenInterval, PF₁, P.intervalProd_baseChange, coeff_sum,
        mul_comm _ (C (p₂ _)), coeff_C_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    intro hz
    have hinv_s := congrArg (MvPolynomial.aeval fun v : Fin n =>
      (X v : MvPolynomial (Fin n) (SVFrac E 1)) - C (φ₁ v)) (hshift_eq.trans hz)
    rw [map_zero, ← AlgHom.comp_apply, shiftFreeze_inv_id φ₁, AlgHom.id_apply] at hinv_s
    exact hunsh_ne hinv_s
  have hinv_mid : ∀ s : Fin n, t₁.val ≤ s.val → s.val < t₂.val - 1 →
      IsUnit ((PF₁.layer s).map (Polynomial.eval (φ₁ (PF₁.order s)))) := fun s hs1 hs2 => by
    have hd := (rank_eq_full_iff_det_ne_zero _).mp
      ((paddedLayer_eval_sv1_rank P hα ⟨s.val + 1, by omega⟩).trans (hmid s hs1 hs2))
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    convert hd using 2
    refine Matrix.ext fun i j => ?_
    simp only [PF₁, UnknownOrderROABP.baseChange, UnknownOrderROABP.paddedLayer,
      dite_eq_right (Nat.succ_ne_zero s.val), dite_eq_left (show s.val + 1 ≤ n by omega),
      Nat.add_sub_cancel, Matrix.map_apply]
    rw [← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_def, ← Polynomial.eval_map]
  obtain ⟨τ, hτ_card, hτ_ne⟩ :=
    exists_coeff_applyDualMat_ne_zero (invertible_w2_row_conc PF₁ φ₁ ∅ hinv_mid q₁) hg_ne
  have hτ_inMid : ∀ v ∈ τ.support, inMid v := fun v hv => by
    rw [coeff_applyDualMat] at hτ_ne
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, (rowU 0 b).coeff τ ≠ 0 := by_contra fun hall => by
      push Not at hall
      have hrow0 : matCoeff rowU τ = 0 := Matrix.ext fun r b => by fin_cases r; exact hall b
      exact hτ_ne (by rw [hrow0, map_zero])
    simp only [rowU, Matrix.mul_apply, Matrix.of_apply, coeff_sum, coeff_C_mul] at hb
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    exact (shiftedFrozenInterval_coeff_support PF₁ φ₁ ∅ t₁.val (t₂.val - 1)
      (right_ne_zero_of_mul ha) hv).right
  obtain ⟨ψ, hψ_sv⟩ := exists_algHom_svGen_two_spike hα hτ_card
  intro hzero
  have hψ0 : ψ (((M₁ * U * M₂).map (MvPolynomial.aeval (svGen α 2))) iL jR) = 0 := by
    have hc := congrFun (congrFun hzero iL) jR
    simp only [Matrix.map_apply, Matrix.zero_apply, aeval_svGenFrac_eq] at hc
    have hpoly : MvPolynomial.aeval (svGen α 2) ((M₁ * U * M₂) iL jR) = 0 :=
      IsFractionRing.injective (SVPoly E 2) (SVFrac E 2) (by rwa [map_zero])
    simp only [Matrix.map_apply, hpoly, map_zero]
  let φψ : Fin n → MvPolynomial (Fin n) (SVFrac E 1) := fun u =>
    C (φ₁ u) + if u ∈ τ.support then X u else 0
  have hψ_comp : ∀ f : MvPolynomial (Fin n) E,
      ψ (MvPolynomial.aeval (svGen α 2) f) = MvPolynomial.aeval φψ f := fun f =>
    (AlgHom.comp_apply ψ _ f).symm.trans (congrArg (fun g : MvPolynomial (Fin n) E →ₐ[E] _ => g f)
      (MvPolynomial.algHom_ext fun u => by simp only [AlgHom.comp_apply, aeval_X]; exact hψ_sv u))
  simp only [Matrix.map_apply, hψ_comp] at hψ0
  have hlayer_c : ∀ (t : Fin (n + 2)) (ht : ∀ v ∈ τ.support, (P.order.symm v).val + 1 ≠ t.val)
      (r s : Fin 2), MvPolynomial.aeval φψ (P.paddedLayer t r s) =
        C (MvPolynomial.aeval φ₁ (P.paddedLayer t r s)) := fun t ht r s => by
    rw [MvPolynomial.aeval_congr_of_mem_supported (g₂ := fun v => C (φ₁ v))
      (paddedLayer_mem_supported P t r s) (fun v hv => by
        unfold paddedLayerVarSet at hv
        split_ifs at hv with htr
        · have hnot : v ∉ τ.support := fun hm => ht v hm (by
            rw [Set.mem_singleton_iff.mp hv, Equiv.symm_apply_apply]
            dsimp only
            omega)
          simp only [φψ, ite_eq_right hnot, add_zero]
        · exact absurd hv (Set.notMem_empty v))]
    exact MvPolynomial.aeval_algebraMap_apply (R := E) (A := SVFrac E 1)
      (B := MvPolynomial (Fin n) (SVFrac E 1)) φ₁ (P.paddedLayer t r s)
  let kill := MvPolynomial.aeval (R := SVFrac E 1) fun u : Fin n =>
    if u ∈ τ.support then (X u : MvPolynomial (Fin n) (SVFrac E 1)) else 0
  have hU_k : ∀ a b : Fin 2, MvPolynomial.aeval φψ (U a b) = kill (Ush a b) := fun a b => by
    simp only [U, Ush, shiftedFrozenInterval, PF₁, P.intervalProd_baseChange, Matrix.map_apply]
    rw [← MvPolynomial.aeval_map_algebraMap (A := SVFrac E 1),
      ← AlgHom.comp_apply kill (shiftFreeze φ₁ ∅)]
    exact congrArg (fun g : MvPolynomial (Fin n) (SVFrac E 1) →ₐ[SVFrac E 1] _ => g _)
      (MvPolynomial.algHom_ext fun v => by
        simp only [AlgHom.comp_apply, aeval_X, shiftFreeze, ite_eq_right (Finset.notMem_empty v),
          map_add, aeval_C, algebraMap_eq, kill, φψ, add_comm])
  have hkill_eq : MvPolynomial.aeval φψ ((M₁ * U * M₂) iL jR) = kill (applyDualMat Λ rowU) := by
    have hrhs : applyDualMat Λ rowU =
        ∑ b : Fin 2, (∑ a : Fin 2, C (q₁ a) * Ush a b) * C (p₂ b) :=
      MvPolynomial.ext _ _ fun d => by
        rw [coeff_applyDualMat]
        simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, rowU, matCoeff, Matrix.map_apply,
          Matrix.mul_apply, Matrix.of_apply, coeff_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_comm _ (C (p₂ b)), coeff_C_mul, mul_comm]
        rfl
    have h1 := hlayer_c t₁ (fun v hm => by have := hτ_inMid v hm; omega)
    have h2 := hlayer_c t₂ (fun v hm => by have := hτ_inMid v hm; omega)
    rw [hrhs, map_sum]
    simp only [Matrix.mul_apply, map_sum, map_mul, M₁, M₂, h1, h2,
      hU_k, kill, aeval_C, algebraMap_eq, q₁, p₂, A₁, A₂, Matrix.map_apply]
  rw [hkill_eq] at hψ0
  have hc := coeff_kill_outside τ.support (applyDualMat Λ rowU) Finset.Subset.rfl
  rw [show MvPolynomial.aeval (fun i => if i ∈ τ.support then X i else 0) _ = 0 from hψ0] at hc
  exact hτ_ne hc.symm

/-! ### §3. Padded Interval Rank Preservation & Sharp Single-ROABP PIT (`K(1, 2) ≤ 2`) -/

private theorem prod_rank_one_of_list {E : Type*} [Field E] {n d : ℕ}
    (P : UnknownOrderROABP E n d 2) {α : Fin n → E} (hα : Function.Injective α)
    (t₀ : Fin (n + 2)) (rest : List (Fin (n + 2)))
    (hsort : (t₀ :: rest).Pairwise (fun a b => a.val < b.val))
    (hr1 : ∀ t ∈ t₀ :: rest, genericRank (P.paddedLayer t) = 1)
    (hmid : ∀ s : Fin (n + 2), t₀.val ≤ s.val →
      s.val ≤ ((t₀ :: rest).getLast (List.cons_ne_nil _ _)).val →
      s ∉ t₀ :: rest → genericRank (P.paddedLayer s) = 2)
    (hne : P.paddedIntervalProd t₀.val ((t₀ :: rest).getLast (List.cons_ne_nil _ _)).val ≠ 0) :
    ((P.paddedIntervalProd t₀.val ((t₀ :: rest).getLast (List.cons_ne_nil _ _)).val).map
      (MvPolynomial.aeval (svGenFrac α 2))).rank = 1 := by
  let ev : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) E) → Matrix (Fin 2) (Fin 2) (SVFrac E 2) :=
    fun M => M.map (MvPolynomial.aeval (svGenFrac α 2))
  have hev_mul : ∀ A B, ev (A * B) = ev A * ev B := fun A B =>
    map_mul (RingHom.mapMatrix (MvPolynomial.aeval (svGenFrac α 2)).toRingHom) A B
  have haux : ∀ (l : List (Fin (n + 2))) (a : Fin (n + 2)),
      (a :: l).Pairwise (fun x y => x.val < y.val) →
      (∀ t ∈ a :: l, genericRank (P.paddedLayer t) = 1) → (∀ s : Fin (n + 2), a.val ≤ s.val →
        s.val ≤ ((a :: l).getLast (List.cons_ne_nil _ _)).val →
        s ∉ a :: l → genericRank (P.paddedLayer s) = 2) →
      P.paddedIntervalProd a.val ((a :: l).getLast (List.cons_ne_nil _ _)).val ≠ 0 →
      ∃ M : List (Matrix (Fin 2) (Fin 2) (SVFrac E 2)), M ≠ [] ∧
        M.prod = ev (P.paddedIntervalProd a.val ((a :: l).getLast (List.cons_ne_nil _ _)).val) ∧
        (∀ B ∈ M, B.rank = 1) ∧ (M.IsChain fun B C => (B * C).rank = 1) ∧
        (M.head! = ev (P.paddedLayer a)) := by
    intro l
    induction l with
    | nil =>
      intro a _ hr _ _
      exact ⟨[ev (P.paddedLayer a)], List.cons_ne_nil _ _,
        by simp [P.paddedIntervalProd_singleton a],
        fun B hB => (List.mem_singleton.mp hB) ▸
          (paddedLayer_eval_sv2_rank P hα a).trans (hr a (List.mem_singleton_self a)),
        List.isChain_singleton _, rfl⟩
    | cons b bs ih =>
      intro a hs hr hm hne'
      have hab : a.val < b.val := (List.pairwise_cons.mp hs).left b (List.mem_cons_self ..)
      have hlast_eq : ((a :: b :: bs).getLast (List.cons_ne_nil _ _)) =
          (b :: bs).getLast (List.cons_ne_nil _ _) := rfl
      have hble : b.val ≤ ((b :: bs).getLast (List.cons_ne_nil _ _)).val :=
        ((List.pairwise_cons.mp hs).right.imp
          fun h => le_of_lt h).rel_getLast_of_rel_getLast_getLast (List.mem_cons_self ..) le_rfl
      have hmid_ab : ∀ s : Fin (n + 2), a.val + 1 ≤ s.val → s.val ≤ b.val - 1 →
          genericRank (P.paddedLayer s) = 2 := fun s h1 h2 => hm s (by omega)
        (by rw [hlast_eq]; omega)
        fun hmem => (List.mem_cons.mp hmem).elim (fun _ => by omega) fun hmem' =>
          (List.mem_cons.mp hmem').elim (fun _ => by omega) fun hmem'' => by
            have := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).right).left s hmem''
            omega
      obtain ⟨M, hMne, hMprod, hMr, hMch, hMhead⟩ := ih b (List.pairwise_cons.mp hs).right
        (fun t ht => hr t (List.mem_cons_of_mem a ht))
        (fun s h1 h2 hnot => hm s (by omega) h2 fun hmem =>
          (List.mem_cons.mp hmem).elim (fun _ => by omega) hnot)
        (fun hz => hne' (paddedIntervalProd_eq_zero_of_sub P hab.le hble le_rfl hz))
      cases M with
      | nil => exact absurd rfl hMne
      | cons C Cs =>
        dsimp only [List.head!_cons] at hMhead
        subst hMhead
        let Uab := P.paddedIntervalProd (a.val + 1) (b.val - 1)
        have hU_unit : IsUnit (ev Uab) :=
          paddedIntervalProd_isUnit_of_all_rank_two P hα (by omega) hmid_ab
        have ha_r1 : (ev (P.paddedLayer a)).rank = 1 :=
          (paddedLayer_eval_sv2_rank P hα a).trans (hr a (List.mem_cons_self ..))
        have hb_r1 : (ev (P.paddedLayer b)).rank = 1 :=
          (paddedLayer_eval_sv2_rank P hα b).trans (hr b (by simp))
        have hab_ev_ne : ev (P.paddedIntervalProd a.val b.val) ≠ 0 :=
          adj_pair_eval_sv2_ne_zero P hα hab (hr a (List.mem_cons_self ..)) (hr b (by simp))
            (fun s hs1 hs2 =>
              hmid_ab ⟨s.val + 1, by omega⟩ (Nat.succ_le_succ hs1) hs2)
            (fun hz => hne' (paddedIntervalProd_eq_zero_of_sub P le_rfl hab.le hble hz))
        have hpair_r1 : (ev (P.paddedLayer a) * (ev Uab * ev (P.paddedLayer b))).rank = 1 := by
          have hprod_ab : ev (P.paddedLayer a) * (ev Uab * ev (P.paddedLayer b)) =
              ev (P.paddedIntervalProd a.val b.val) := by
            rw [← hev_mul, ← hev_mul, ← Matrix.mul_assoc, paddedIntervalProd_split_ends P hab]
            dsimp only [Uab]
            rw [P.paddedIntervalProd_eq_intervalProd (by omega)]
          have hle := (Matrix.rank_mul_le_left (ev (P.paddedLayer a))
            (ev Uab * ev (P.paddedLayer b))).trans ha_r1.le
          have hne0 : (ev (P.paddedLayer a) * (ev Uab * ev (P.paddedLayer b))).rank ≠ 0 :=
            fun hz => hab_ev_ne (hprod_ab ▸ (Matrix.rank_eq_zero_iff (C := _)).mp hz)
          omega
        refine ⟨ev (P.paddedLayer a) :: (ev Uab * ev (P.paddedLayer b)) :: Cs,
          List.cons_ne_nil _ _, ?_, fun X hX => (List.mem_cons.mp hX).elim (· ▸ ha_r1) fun hX' =>
            (List.mem_cons.mp hX').elim
              (· ▸ (Matrix.rank_mul_eq_right_of_isUnit_det _ _
                ((Matrix.isUnit_iff_isUnit_det _).mp hU_unit)).trans hb_r1)
              (fun hX'' => hMr X (List.mem_cons_of_mem _ hX'')), ?_, rfl⟩
        · rw [List.prod_cons, List.prod_cons, Matrix.mul_assoc (ev Uab),
            show ev (P.paddedLayer b) * Cs.prod = (ev (P.paddedLayer b) :: Cs).prod from rfl,
            hMprod, ← hev_mul, ← hev_mul, ← Matrix.mul_assoc]
          congr 1
          have hleft : P.paddedLayer a * Uab = P.paddedIntervalProd a.val (b.val - 1) := by
            by_cases hadj : a.val + 1 = b.val
            · rw [show Uab = 1 from (P.paddedIntervalProd_eq_intervalProd (by omega)).trans
                  (P.intervalProd_empty (by omega)), Matrix.mul_one,
                show b.val - 1 = a.val by omega, P.paddedIntervalProd_singleton a]
            · rw [← P.paddedIntervalProd_singleton a, P.paddedIntervalProd_mul le_rfl (by omega)]
          have hsplit := P.paddedIntervalProd_mul (p := a.val) (m := b.val - 1)
            (q := ((b :: bs).getLast (List.cons_ne_nil _ _)).val) (by omega) (by omega)
          rw [show b.val - 1 + 1 = b.val by omega] at hsplit
          exact hleft ▸ hsplit
        · rw [List.isChain_cons_cons]
          refine ⟨hpair_r1, ?_⟩
          cases Cs with
          | nil => exact List.isChain_singleton _
          | cons D Ds =>
            rw [List.isChain_cons_cons] at hMch ⊢
            exact ⟨by
                rw [Matrix.mul_assoc]
                exact (Matrix.rank_mul_eq_right_of_isUnit_det _ _
                  ((Matrix.isUnit_iff_isUnit_det _).mp hU_unit)).trans hMch.left,
              hMch.right⟩
  obtain ⟨M, hMne, hMprod, hMr, hMch, _⟩ := haux rest t₀ hsort hr1 hmid hne
  change (ev _).rank = 1
  rw [← hMprod]
  exact (rank_list_prod_eq_iff_isChain M hMne hMr).mpr hMch

/-- **Width-2 padded interval rank preservation (all fields `F`):** Over **every** field `F` and
every field extension `E` equipped with an injective node map `α : Fin n → E`, the `2`-spike
division-free Shpilka–Volkovich generator `svGenFrac α 2` preserves the exact generic rank of
every padded interval `[p, q] ⊆ [0, n + 1]` (including boundary indices `0` and `n + 1`) of any
unknown-order width-2 ROABP `P`. -/
theorem intervalRankPreservation_svGen_two {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n d : ℕ} (P : UnknownOrderROABP F n d 2) {α : Fin n → E} (hα : Function.Injective α) :
    PreservesAllPaddedRanks (P.baseChange (E := E)) (svGenFrac α 2) := by
  classical
  set PE := P.baseChange (E := E)
  intro p q hpq hq
  refine le_antisymm (rank_map_le_genericRank (MvPolynomial.aeval (svGenFrac α 2)).toRingHom _) ?_
  by_cases h0 : genericRank (PE.paddedIntervalProd p q) = 0
  · rw [h0]
    exact Nat.zero_le _
  · have hno0 : ∀ t : Fin (n + 2), p ≤ t.val → t.val ≤ q → genericRank (PE.paddedLayer t) ≠ 0 :=
      fun t ht1 ht2 htz => h0 (Nat.eq_zero_of_le_zero
        ((genericRank_paddedIntervalProd_le_sub PE ht1 le_rfl ht2).trans_eq
          (by rw [PE.paddedIntervalProd_singleton t, htz])))
    set R1 : List (Fin (n + 2)) := (List.finRange (n + 2)).filter fun t =>
      decide (p ≤ t.val ∧ t.val ≤ q ∧ genericRank (PE.paddedLayer t) = 1)
    have hmem_R1 : ∀ t : Fin (n + 2), t ∈ R1 ↔
        p ≤ t.val ∧ t.val ≤ q ∧ genericRank (PE.paddedLayer t) = 1 := fun t => by simp [R1]
    have hr2_not_R1 : ∀ t : Fin (n + 2), p ≤ t.val → t.val ≤ q → t ∉ R1 →
        genericRank (PE.paddedLayer t) = 2 := fun t h1 h2 hnot => by
      have hne0 := hno0 t h1 h2
      have hne1 : genericRank (PE.paddedLayer t) ≠ 1 := fun h => hnot ((hmem_R1 t).mpr ⟨h1, h2, h⟩)
      have hle : genericRank (PE.paddedLayer t) ≤ 2 := Matrix.rank_le_height _
      omega
    cases hR1 : R1 with
    | nil =>
      have hu := paddedIntervalProd_isUnit_of_all_rank_two PE hα hq fun t h1 h2 =>
        hr2_not_R1 t h1 h2 (by rw [hR1]; simp)
      rw [(isUnit_iff_rank_eq _).mp hu]
      exact Matrix.rank_le_height _
    | cons t₀ rest =>
      have hsort : (t₀ :: rest).Pairwise (fun a b => a.val < b.val) := by
        rw [← hR1]
        exact List.Pairwise.filter _ (List.pairwise_lt_finRange (n + 2))
      have ht0_mem := (hmem_R1 t₀).mp (by rw [hR1]; exact List.mem_cons_self ..)
      set tL := (t₀ :: rest).getLast (List.cons_ne_nil _ _)
      have hlast_mem := (hmem_R1 tL).mp (by rw [hR1]; exact List.getLast_mem _)
      have ht0L : t₀.val ≤ tL.val :=
        (hsort.imp fun h => le_of_lt h).rel_getLast_of_rel_getLast_getLast
          (List.mem_cons_self ..) le_rfl
      have hgen_le1 : genericRank (PE.paddedIntervalProd p q) ≤ 1 := by
        have hle := genericRank_paddedIntervalProd_le_sub PE ht0_mem.1 le_rfl ht0_mem.2.1
        rwa [PE.paddedIntervalProd_singleton t₀, ht0_mem.2.2] at hle
      have hcore_ne : PE.paddedIntervalProd t₀.val tL.val ≠ 0 := fun hz =>
        h0 ((genericRank_eq_zero_iff _).mpr
          (paddedIntervalProd_eq_zero_of_sub PE ht0_mem.1 ht0L hlast_mem.2.1 hz))
      have hcore_r1 := prod_rank_one_of_list PE hα t₀ rest hsort
        (fun t ht => ((hmem_R1 t).mp (by rw [hR1]; exact ht)).right.right)
        (fun s h1 h2 hnot => hr2_not_R1 s (by omega) (by omega) (by rw [hR1]; exact hnot))
        hcore_ne
      have hev_mul : ∀ A B : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) E),
          (A * B).map (MvPolynomial.aeval (svGenFrac α 2)) =
            A.map (MvPolynomial.aeval (svGenFrac α 2)) *
              B.map (MvPolynomial.aeval (svGenFrac α 2)) := fun A B =>
        map_mul (RingHom.mapMatrix (MvPolynomial.aeval (svGenFrac α 2)).toRingHom) A B
      have hleft_r1 : ((PE.paddedIntervalProd p tL.val).map
          (MvPolynomial.aeval (svGenFrac α 2))).rank = 1 := by
        by_cases hp0 : p = t₀.val
        · rwa [hp0]
        · have huL := paddedIntervalProd_isUnit_of_all_rank_two PE hα
            (by omega : t₀.val - 1 ≤ n + 1)
            fun s h1 h2 => hr2_not_R1 s h1 (by omega) fun hmem => by
              rw [hR1] at hmem
              rcases List.mem_cons.mp hmem with rfl | hrest
              · omega
              · have := (List.pairwise_cons.mp hsort).left s hrest
                omega
          rw [← PE.paddedIntervalProd_mul (m := t₀.val - 1) (by omega) (by omega),
            show t₀.val - 1 + 1 = t₀.val by omega, hev_mul,
            Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp huL)]
          exact hcore_r1
      have hfull_r1 : ((PE.paddedIntervalProd p q).map
          (MvPolynomial.aeval (svGenFrac α 2))).rank = 1 := by
        by_cases hLq : tL.val = q
        · rwa [← hLq]
        · have huR := paddedIntervalProd_isUnit_of_all_rank_two PE hα (p := tL.val + 1) hq
            fun s h1 h2 => hr2_not_R1 s (by omega) h2 fun hmem => by
              rw [hR1] at hmem
              have := (hsort.imp fun h => le_of_lt h).rel_getLast_of_rel_getLast_getLast hmem le_rfl
              omega
          rw [← PE.paddedIntervalProd_mul (m := tL.val) (by omega) (by omega), hev_mul,
            Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp huR)]
          exact hleft_r1
      rw [hfull_r1]
      exact hgen_le1

/-- **Sharp `K(1, 2) ≤ 2` formal hitting theorem (all fields `F`):** Every nonzero polynomial
computed by an unknown-order width-2 ROABP `P` over any field `F` remains nonzero after evaluating
at the `2`-spike division-free Shpilka–Volkovich generator `svGen α 2` over any field extension
`E` with injective node map `α : Fin n → E`. -/
theorem aeval_svGen_two_ne_zero_single_w2 {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n d : ℕ} (P : UnknownOrderROABP F n d 2) {α : Fin n → E} (hα : Function.Injective α)
    (hne : P.evalPoly ≠ 0) :
    MvPolynomial.aeval (svGen α 2) (MvPolynomial.map (algebraMap F E) P.evalPoly) ≠ 0 := by
  have hpres := intervalRankPreservation_svGen_two P hα 0 (n + 1) (Nat.zero_le _) le_rfl
  set PE := P.baseChange (E := E)
  have hPE_ne : PE.evalPoly ≠ 0 := by
    rw [P.evalPoly_baseChange]
    exact fun h => hne (MvPolynomial.map_injective (algebraMap F E)
      (algebraMap F E).injective (by rwa [map_zero]))
  have hmat_ne : PE.paddedIntervalProd 0 (n + 1) ≠ 0 := fun h => hPE_ne (by
    have hc := congrFun (congrFun h 0) 0
    rwa [PE.paddedIntervalProd_full_apply 0 0, ite_eq_left ⟨rfl, rfl⟩] at hc)
  have hgr_ne : genericRank (PE.paddedIntervalProd 0 (n + 1)) ≠ 0 :=
    fun h => hmat_ne ((genericRank_eq_zero_iff _).mp h)
  have hev_ne : (PE.paddedIntervalProd 0 (n + 1)).map (MvPolynomial.aeval (svGenFrac α 2)) ≠ 0 :=
    fun h => hgr_ne (by rw [← hpres, h]; exact Matrix.rank_eq_zero_iff.mpr rfl)
  intro hzero
  apply hev_ne
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, PE.paddedIntervalProd_full_apply, Matrix.zero_apply]
  split_ifs
  · rw [P.evalPoly_baseChange, aeval_svGenFrac_eq, hzero, map_zero]
  · exact map_zero _

/-- **Explicit deterministic polynomial-size black-box hitting set for single unknown-order width-2
ROABPs (all fields `F`):** Over any extension field `E` with injective `α : Fin n → E`,
`A.card ≥ D * (n - 1) + 1`, and `b` injective on `Finset.range (D + 1)`, the finite simplex set
`svHittingSet α 2 D A b` hits `sumROABPClass F n 1 d 2 D` with cardinality at most
`A.card ^ 2 * Nat.choose (D + 2) 2`. When `1 ≤ n`, `1 ≤ d`, `D ≤ n * d`, and
`A.card ≤ D * (n - 1) + 1`, the cardinality is at most `4 * n ^ 6 * d ^ 4`. -/
theorem isHittingSet_single_w2 {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n d D : ℕ} {α : Fin n → E} (hα : Function.Injective α)
    {A : Finset E} {b : ℕ → E}
    (hA : D * (n - 1) + 1 ≤ A.card) (hb : Set.InjOn b (Finset.range (D + 1))) :
    IsHittingSet (svHittingSet α 2 D A b)
      (MvPolynomial.map (algebraMap F E) '' sumROABPClass F n 1 d 2 D) ∧
    (svHittingSet α 2 D A b).card ≤ A.card ^ 2 * Nat.choose (D + 2) 2 := by
  refine ⟨isHittingSet_svHittingSet_of_aeval_ne_zero hA hb (fun _ hf => hf.right) ?_,
    card_svHittingSet_le α 2 D A b⟩
  rintro f ⟨⟨Ps, _, rfl⟩, _⟩ hf0
  rw [Fin.sum_univ_one] at hf0 ⊢
  exact aeval_svGen_two_ne_zero_single_w2 (Ps 0) hα hf0

/-- Explicit `4 * n ^ 6 * d ^ 4` size-bounded hitting set existence given any injection
`enum : Fin (minFieldSize n D) → E` witnessing `|E| ≥ max(n, D + 1, D * (n - 1) + 1)`. -/
theorem exists_hittingSet_single_w2 {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n d D : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hD : D ≤ n * d)
    (enum : Fin (minFieldSize n D) → E) (henum : Function.Injective enum) :
    ∃ H : Finset (Fin n → E),
      IsHittingSet H (MvPolynomial.map (algebraMap F E) '' sumROABPClass F n 1 d 2 D) ∧
      H.card ≤ 4 * n ^ 6 * d ^ 4 := by
  obtain ⟨α, A, b, hα, hAc, hb⟩ := exists_grid_params_of_injective enum henum
  refine ⟨svHittingSet α 2 D A b, (isHittingSet_single_w2 hα hAc.ge hb).left, ?_⟩
  have hpoly := card_svHittingSet_poly_bound (K := 2) α A b hn hd hD hAc.le
  simpa only [show (2 : ℕ) ^ 2 = 4 from rfl, show 3 * 2 = 6 from rfl,
    show 2 * 2 = 4 from rfl] using hpoly

end Cslib.Circuits.Arithmetic.SumROABPPit
