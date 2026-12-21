/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ExtremalPSDSubspace

import CslibFrontier.Foundations.LinearAlgebra.Matrix.ExtremalPSDKkt
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ExtremalPSDLattice
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Integer PSD Subspace Existence and Weight-Ratio Balance Bound

Proves existence and single-exponential leverage balance for extremal compressed integer PSD data.

## Main results

* `Cslib.Matrix.exists_extremalPSDData`: assembles `ExtremalPSDData B` from subspace
  compression, sublevel compactness, and KKT stationarity (`d' = 1` and `d' ≥ 2`).
* `Cslib.Matrix.extremalPSDData_weight_ratio_le`: proves the single-exponential weight-ratio
  bound `E.p e₁ / E.p e₂ ≤ (d * K₁) ^ (2 * d * m + 3 * d + 3)`.
-/

public section

namespace Cslib.Matrix

open _root_.Matrix Finset
open scoped BigOperators Matrix

section Existence

private noncomputable def extremalPSDData_dim1 {d m : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} {S : Finset (Fin m)} (hSne : S.Nonempty)
    (hd1 : Module.finrank ℝ (psdRangeSub B S) = 1)
    (hstretch : (Module.finrank ℝ (psdRangeSub B S) : ℝ) / S.card ≤ (d : ℝ) / m)
    {Q : Matrix (Fin d) (Fin (Module.finrank ℝ (psdRangeSub B S))) ℝ}
    (hQo : Qᵀ * Q = 1) (hQmem : ∀ v, Q *ᵥ v ∈ psdRangeSub B S)
    (hQproj : ∀ w ∈ psdRangeSub B S, Q *ᵥ (Qᵀ *ᵥ w) = w)
    (hBe_conj : ∀ e ∈ S, (B e).map (Int.cast : ℤ → ℝ) = Q * (Qᵀ * (B e).map Int.cast * Q) * Qᵀ)
    (hB'_psd : ∀ e, (Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q).PosSemidef)
    (hB'_ne : ∀ e ∈ S, Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q ≠ 0) :
    ExtremalPSDData B := by
  classical
  let d' := Module.finrank ℝ (psdRangeSub B S)
  let B' : Fin m → Matrix (Fin d') (Fin d') ℝ := fun e => Qᵀ * (B e).map Int.cast * Q
  let p : Fin m → ℝ := fun e => if e ∈ S then ((S.card : ℝ) * (B' e).trace)⁻¹ else 0
  have hmat1 (M : Matrix (Fin d') (Fin d') ℝ) : M = M.trace • (1 : Matrix (Fin d') (Fin d') ℝ) := by
    ext i j
    have hij : i = j := Fin.ext (by omega)
    subst hij
    simp [Matrix.trace, Finset.sum_eq_single i (fun _ _ hk => absurd (Fin.ext (by omega)) hk)
      (fun h => absurd (mem_univ i) h)]
  have htr_pos (e : Fin m) (he : e ∈ S) : 0 < (B' e).trace := by
    simpa using trace_mul_pos_of_posDef (Matrix.PosDef.one (n := Fin d')) (hB'_psd e)
      (hB'_ne e he)
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hBstar_eq : (∑ e ∈ S, p e • B' e) = (1 : Matrix (Fin d') (Fin d') ℝ) := by
    calc ∑ e ∈ S, p e • B' e
        = ∑ _e ∈ S, (S.card : ℝ)⁻¹ • (1 : Matrix (Fin d') (Fin d') ℝ) :=
          Finset.sum_congr rfl fun e he => by
            dsimp only [p]
            rw [ite_eq_left he]
            conv_lhs => rhs; rw [hmat1 (B' e)]
            rw [smul_smul, _root_.mul_inv_rev, mul_comm ((B' e).trace)⁻¹, mul_assoc,
              inv_mul_cancel₀ (htr_pos e he).ne', mul_one]
      _ = (S.card : ℝ) • ((S.card : ℝ)⁻¹ • (1 : Matrix (Fin d') (Fin d') ℝ)) := by
            rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ S.card]
      _ = 1 := by rw [smul_smul, mul_inv_cancel₀ hSpos.ne', one_smul]
  refine ⟨S, hSne, d', by omega, rfl, hstretch, Q, hQo, hQmem, hQproj, B', fun _ => rfl,
    hBe_conj, hB'_psd, hB'_ne, p, fun e he => ?_, fun e he => ite_eq_right he,
    ∑ e ∈ S, p e • B' e, rfl, hBstar_eq ▸ Matrix.PosDef.one, 1, Matrix.PosDef.one, Matrix.det_one,
    inv_one.trans hBstar_eq.symm, le_of_eq (by simp), fun e he => ?_, fun _ _ _ _ => by omega⟩
  · dsimp only [p]
    rw [ite_eq_left he]
    exact inv_pos.mpr (mul_pos hSpos (htr_pos e he))
  · rw [hBstar_eq, inv_one, Matrix.one_mul]
    dsimp only [p]
    rw [ite_eq_left he, _root_.mul_inv_rev, mul_comm ((B' e).trace)⁻¹, mul_assoc,
      inv_mul_cancel₀ (htr_pos e he).ne', mul_one, show d' = 1 from hd1, Nat.cast_one, one_div]

private noncomputable def extremalPSDData_dimGe2 {d m : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} {S : Finset (Fin m)} (hSne : S.Nonempty)
    (hd2 : 2 ≤ Module.finrank ℝ (psdRangeSub B S))
    (hstretch : (Module.finrank ℝ (psdRangeSub B S) : ℝ) / S.card ≤ (d : ℝ) / m)
    {Q : Matrix (Fin d) (Fin (Module.finrank ℝ (psdRangeSub B S))) ℝ}
    (hQo : Qᵀ * Q = 1) (hQmem : ∀ v, Q *ᵥ v ∈ psdRangeSub B S)
    (hQproj : ∀ w ∈ psdRangeSub B S, Q *ᵥ (Qᵀ *ᵥ w) = w)
    (hBe_conj : ∀ e ∈ S, (B e).map (Int.cast : ℤ → ℝ) = Q * (Qᵀ * (B e).map Int.cast * Q) * Qᵀ)
    (hB'_psd : ∀ e, (Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q).PosSemidef)
    (hB'_ne : ∀ e ∈ S, Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q ≠ 0)
    (hgap : SubspaceGap B S) : ExtremalPSDData B := by
  classical
  let d' := Module.finrank ℝ (psdRangeSub B S)
  let B' : Fin m → Matrix (Fin d') (Fin d') ℝ := fun e => Qᵀ * (B e).map Int.cast * Q
  let K := {X : Matrix (Fin d') (Fin d') ℝ | X.PosDef ∧ X.det = 1 ∧ objF S B' X ≤ objF S B' 1}
  have hKc := isCompact_sublevel hd2 hSne rfl hQo hQmem hQproj hBe_conj B' (fun _ => rfl)
    hB'_psd hB'_ne hgap
  have h1K : (1 : Matrix (Fin d') (Fin d') ℝ) ∈ K := ⟨Matrix.PosDef.one, Matrix.det_one, le_rfl⟩
  have hFcont : ContinuousOn (objF S B') K :=
    (continuousOn_objF S B' hB'_psd hB'_ne).mono fun _ h => h.1
  let Xstar := Classical.choose (hKc.exists_isMinOn ⟨1, h1K⟩ hFcont)
  have hXspec := Classical.choose_spec (hKc.exists_isMinOn ⟨1, h1K⟩ hFcont)
  have hXK : Xstar ∈ K := hXspec.1
  have hXmin : ∀ X, X.PosDef → X.det = 1 → objF S B' Xstar ≤ objF S B' X := fun X hXpd hXdet => by
    by_cases hle : objF S B' X ≤ objF S B' 1
    · exact hXspec.2 ⟨hXpd, hXdet, hle⟩
    · exact hXK.2.2.trans (lt_of_not_ge hle).le
  have hkkt := kkt_stationarity S hSne B' hB'_psd hB'_ne Xstar hXK.1 hXK.2.1 hXmin
  let p : Fin m → ℝ := fun e => if e ∈ S then (d' : ℝ) / (S.card * (Xstar * B' e).trace) else 0
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hdpos : (0 : ℝ) < d' := by exact_mod_cast (by omega : 0 < d')
  have hBstar_eq : (∑ e ∈ S, p e • B' e) = Xstar⁻¹ := by
    calc ∑ e ∈ S, p e • B' e
        = (d' : ℝ) • ((S.card : ℝ)⁻¹ • ∑ e ∈ S, ((Xstar * B' e).trace)⁻¹ • B' e) := by
          rw [Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun e he => by
            dsimp only [p]
            rw [ite_eq_left he, smul_smul, smul_smul, div_eq_mul_inv, _root_.mul_inv_rev,
              mul_comm ((Xstar * B' e).trace)⁻¹, mul_assoc]
      _ = (d' : ℝ) • ((d' : ℝ)⁻¹ • Xstar⁻¹) := congrArg ((d' : ℝ) • ·) hkkt
      _ = Xstar⁻¹ := by rw [smul_smul, mul_inv_cancel₀ hdpos.ne', one_smul]
  have hinv_inv : (∑ e ∈ S, p e • B' e)⁻¹ = Xstar := by
    rw [hBstar_eq]
    let _ : Invertible Xstar := invertibleOfIsUnitDet Xstar (by simp [hXK.2.1])
    exact Matrix.inv_inv_of_invertible Xstar
  have hobj_le : (∑ e ∈ S, Real.log (Xstar * B' e).trace) ≤ ∑ e ∈ S, Real.log (B' e).trace := by
    have h := hXK.2.2
    simp only [objF, Matrix.one_mul] at h
    exact (div_le_div_iff_of_pos_right hSpos).mp h
  refine ⟨S, hSne, d', by omega, rfl, hstretch, Q, hQo, hQmem, hQproj, B', fun _ => rfl,
    hBe_conj, hB'_psd, hB'_ne, p, fun e he => ?_, fun e he => ite_eq_right he,
    ∑ e ∈ S, p e • B' e, rfl, hBstar_eq ▸ hXK.1.inv, Xstar, hXK.1, hXK.2.1,
    hBstar_eq.symm, hobj_le, fun e he => ?_, fun U hU h0 hlt => hgap U hU h0 hlt⟩
  · have htr := trace_mul_pos_of_posDef hXK.1 (hB'_psd e) (hB'_ne e he)
    dsimp only [p]
    rw [ite_eq_left he]
    exact div_pos hdpos (mul_pos hSpos htr)
  · rw [hinv_inv]
    dsimp only [p]
    have htr := (trace_mul_pos_of_posDef hXK.1 (hB'_psd e) (hB'_ne e he)).ne'
    rw [ite_eq_left he, div_eq_mul_inv, _root_.mul_inv_rev, mul_comm ((Xstar * B' e).trace)⁻¹,
      mul_assoc, mul_assoc, mul_comm (S.card : ℝ)⁻¹, ← mul_assoc, inv_mul_cancel₀ htr, mul_one,
      ← div_eq_mul_inv]

private theorem map_mulVec_single_one {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (k : Fin d) :
    M.map (Int.cast : ℤ → ℝ) *ᵥ Pi.single k 1 = fun i => (M i k : ℝ) :=
  funext fun i => by simp

/-- Existence of `ExtremalPSDData B` for any nonempty family of nonzero integer PSD matrices. -/
theorem exists_extremalPSDData {d m : ℕ} (hm : 1 ≤ m)
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (hPSD : ∀ e, ((B e).map (Int.cast : ℤ → ℝ)).PosSemidef) (hNe : ∀ e, B e ≠ 0) :
    Nonempty (ExtremalPSDData B) := by
  obtain ⟨S, hSne, hstretch, hgap⟩ := exists_extremal_subset_gap hm hNe
  obtain ⟨Q, hQo, hQmem, hQproj, hBe_conj, hB'_psd, hB'_ne, _⟩ :=
    exists_orthonormal_compression hPSD hNe (S := S)
  have hd'_pos : 1 ≤ Module.finrank ℝ (psdRangeSub B S) := Nat.pos_of_ne_zero fun h0 =>
    let ⟨e₀, he₀⟩ := hSne
    hB'_ne e₀ he₀ (Matrix.ext fun i => (h0 ▸ i).elim0)
  rcases eq_or_lt_of_le hd'_pos with hd1 | hd2
  · exact ⟨extremalPSDData_dim1 hSne hd1.symm hstretch hQo hQmem hQproj hBe_conj hB'_psd hB'_ne⟩
  · exact ⟨extremalPSDData_dimGe2 hSne hd2 hstretch hQo hQmem hQproj hBe_conj hB'_psd hB'_ne hgap⟩

end Existence

section RatioBound

private noncomputable def subPrefix {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) (g : Fin E.d' → (Fin d → ℤ)) (r : ℕ) : Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ {v | ∃ j : Fin E.d', j.val < r ∧ v = fun i => (g j i : ℝ)}

private theorem subPrefix_eq_span_range {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) (g : Fin E.d' → (Fin d → ℤ)) {r : ℕ} (hr : r ≤ E.d') :
    subPrefix E g r = Submodule.span ℝ (Set.range fun t : Fin r =>
      fun i => (g ⟨t.val, t.isLt.trans_le hr⟩ i : ℝ)) :=
  congrArg (Submodule.span ℝ) <| Set.ext fun _ =>
    ⟨fun ⟨j, hj, h⟩ => ⟨⟨j.val, hj⟩, h.symm⟩,
      fun ⟨t, h⟩ => ⟨⟨t.val, t.isLt.trans_le hr⟩, t.isLt, h.symm⟩⟩

private theorem subPrefix_finrank {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) (g : Fin E.d' → (Fin d → ℤ))
    (hgLI : LinearIndependent ℝ (fun j : Fin E.d' => (fun i => (g j i : ℝ))))
    {r : ℕ} (hr : r ≤ E.d') :
    Module.finrank ℝ (subPrefix E g r) = r := by
  have hli :
      LinearIndependent ℝ (fun t : Fin r => fun i => (g ⟨t.val, t.isLt.trans_le hr⟩ i : ℝ)) :=
    hgLI.comp (fun t : Fin r => ⟨t.val, t.isLt.trans_le hr⟩) fun _ _ h =>
      Fin.ext (by simpa using congrArg Fin.val h)
  rw [subPrefix_eq_span_range E g hr, finrank_span_eq_card hli, Fintype.card_fin]

private theorem trace_B'_le {d m K₁ : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) {e : Fin m} (he : e ∈ E.S) (hK : ∀ i j, |B e i j| ≤ K₁) :
    (E.B' e).trace ≤ (d * K₁ : ℝ) := by
  have htr : ((B e).map (Int.cast : ℤ → ℝ)).trace = (E.B' e).trace := by
    rw [E.B_eq_conj e he, Matrix.trace_mul_cycle, E.Q_ortho, Matrix.one_mul]
  rw [← htr]
  exact (Finset.sum_le_sum fun i _ => (abs_le.mp (by
    simpa using (Int.cast_le (R := ℝ)).mpr (hK i i))).2).trans_eq (by simp)

private theorem trace_Xstar_B'_pos {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) {e : Fin m} (he : e ∈ E.S) :
    0 < (E.Xstar * E.B' e).trace :=
  trace_mul_pos_of_posDef E.Xstar_posDef (E.B'_posSemidef e) (E.B'_ne_zero e he)

private theorem xNormSq_col_le_trace {d m K₁ : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} (E : ExtremalPSDData B) {e : Fin m} (he : e ∈ E.S)
    (hK : ∀ i j, |B e i j| ≤ K₁) (k : Fin d) :
    xNormSq E ((B e).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single k 1) ≤
      (d * K₁ : ℝ) * (E.Xstar * E.B' e).trace := by
  have hpsd_diff : ((d * K₁ : ℝ) • E.B' e - E.B' e * E.B' e).PosSemidef := by
    convert ((E.B'_posSemidef e).smul (sub_nonneg.mpr (trace_B'_le E he hK))).add
      (sq_le_trace_smul_of_posSemidef (E.B'_posSemidef e)) using 1
    rw [sub_smul]
    abel
  have htr_ge := E.Xstar_posDef.posSemidef.trace_mul_nonneg hpsd_diff
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at htr_ge
  linarith [(sum_xNormSq_col_eq E he) ▸ Finset.single_le_sum
    (fun j _ => xNormSq_nonneg E ((B e).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single j 1)) (mem_univ k)]

private theorem exists_min_greedy_idx {d m K₁ : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} (E : ExtremalPSDData B)
    (g : Fin E.d' → (Fin d → ℤ)) (hgG : ∀ j, g j ∈ gsetOf E)
    (hgLI : LinearIndependent ℝ (fun j : Fin E.d' => (fun i => (g j i : ℝ))))
    (hgMin : ∀ (j : Fin E.d') (w : Fin d → ℤ), w ∈ gsetOf E →
      (fun i => (w i : ℝ)) ∉ Submodule.span ℝ (Set.range fun t : Fin j.val =>
        (fun i => (g ⟨t.val, t.isLt.trans j.isLt⟩ i : ℝ))) →
      xNormSq E (fun i => (g j i : ℝ)) ≤ xNormSq E (fun i => (w i : ℝ)))
    (hK : ∀ e ∈ E.S, ∀ i j, |B e i j| ≤ K₁) :
    ∃ idx : Fin m → Fin E.d',
      (∀ e ∈ E.S, ∀ r : Fin (E.d' - 1), (idx e).val ≤ r.val ↔
        LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≤ subPrefix E g (r.val + 1)) ∧
      (∀ e ∈ E.S, xNormSq E (fun i => (g (idx e) i : ℝ)) ≤
        (d * K₁ : ℝ) * (E.Xstar * E.B' e).trace) := by
  classical
  have hfull : subPrefix E g E.d' = psdRangeSub B E.S :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr fun _ ⟨j, _, h⟩ => h ▸ (gset_span_eq E).1 (g j) (hgG j))
      (by rw [subPrefix_finrank E g hgLI le_rfl, E.d'_eq])
  let P_e (e : Fin m) := Finset.univ.filter fun j : Fin E.d' =>
    LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≤ subPrefix E g (j.val + 1)
  have hPe (e : Fin m) (he : e ∈ E.S) : (P_e e).Nonempty :=
    ⟨⟨E.d' - 1, Nat.sub_lt E.d'_pos Nat.one_pos⟩, mem_filter.mpr ⟨mem_univ _, by
      rw [Nat.sub_add_cancel E.d'_pos, hfull]
      exact le_biSup (fun x => LinearMap.range ((B x).map (Int.cast : ℤ → ℝ)).mulVecLin) he⟩⟩
  let idx (e : Fin m) : Fin E.d' := if he : e ∈ E.S then (P_e e).min' (hPe e he) else ⟨0, E.d'_pos⟩
  have hidx (e : Fin m) (he : e ∈ E.S) : idx e = (P_e e).min' (hPe e he) := dite_eq_left he
  refine ⟨idx, fun e he r => ?_, fun e he => ?_⟩
  · exact ⟨fun hle => (mem_filter.mp ((P_e e).min'_mem (hPe e he))).2.trans
        (Submodule.span_mono fun _ ⟨j, hj, h⟩ =>
          ⟨j, hj.trans_le (Nat.succ_le_succ (hidx e he ▸ hle)), h⟩),
      fun hle => hidx e he ▸ Finset.min'_le (P_e e) ⟨r.val, by omega⟩
        (mem_filter.mpr ⟨mem_univ _, hle⟩)⟩
  · obtain ⟨k, hk⟩ : ∃ k : Fin d, (B e).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single k 1 ∉
        subPrefix E g (idx e).val := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      rcases Nat.eq_zero_or_pos (idx e).val with h0 | hpos
      · exact E.B'_ne_zero e he (by
          simp [E.B'_def, show (B e).map (Int.cast : ℤ → ℝ) = 0 from Matrix.ext fun i k => by
            simpa [Matrix.col_apply] using
              congrFun (show ((B e).map (Int.cast : ℤ → ℝ)).col k = 0 by
              simpa [subPrefix, h0] using hall k) i])
      · have hle : LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≤
            subPrefix E g ((idx e).val - 1 + 1) := by
          rintro _ ⟨x, rfl⟩
          rw [Nat.sub_add_cancel hpos, show x = ∑ k, x k • Pi.single k (1 : ℝ) from
            funext fun i => by simp [Pi.single_apply]]
          simpa only [map_sum, map_smul, Matrix.mulVecLin_apply] using
            Submodule.sum_mem _ fun k _ =>
            Submodule.smul_mem _ _ (hall k)
        have hm : (idx e).val ≤ (idx e).val - 1 := by
          simpa only [← hidx e he] using Fin.le_def.mp
            (Finset.min'_le (P_e e) ⟨(idx e).val - 1, by omega⟩ (mem_filter.mpr ⟨mem_univ _, hle⟩))
        omega
    have hwG : (fun i => B e i k) ∈ gsetOf E := mem_filter.mpr
      ⟨mem_image.mpr ⟨(e, k), mem_product.mpr ⟨he, mem_univ k⟩, rfl⟩, fun hw0 => hk <|
        (map_mulVec_single_one (B e) k).symm ▸
          (funext fun i => by simp [congrFun hw0 i] : (fun i => (B e i k : ℝ)) = 0) ▸
            Submodule.zero_mem _⟩
    exact (hgMin (idx e) _ hwG (by
      rwa [← subPrefix_eq_span_range E g (idx e).isLt.le, ← map_mulVec_single_one])).trans
      (map_mulVec_single_one (B e) k ▸ xNormSq_col_le_trace E he (hK e he) k)

private theorem greedy_avg_log_le {d m K₁ : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} (E : ExtremalPSDData B)
    (b : Fin E.d' → ℝ) (idx : Fin m → Fin E.d')
    (hidx_le : ∀ e ∈ E.S, b (idx e) ≤ Real.log (E.Xstar * E.B' e).trace + Real.log (d * K₁ : ℝ))
    (hK : ∀ e ∈ E.S, ∀ i j, |B e i j| ≤ K₁) :
    (∑ e ∈ E.S, b (idx e)) / E.S.card ≤ 2 * Real.log (d * K₁ : ℝ) := by
  have h1 : ∑ e ∈ E.S, b (idx e) ≤
      (∑ e ∈ E.S, Real.log (E.Xstar * E.B' e).trace) + E.S.card * Real.log (d * K₁ : ℝ) := by
    simpa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hidx_le
  have h2 : ∑ e ∈ E.S, Real.log (E.B' e).trace ≤ E.S.card * Real.log (d * K₁ : ℝ) :=
    (Finset.sum_le_sum fun e he => Real.log_le_log
      (by
        simpa using trace_mul_pos_of_posDef (Matrix.PosDef.one (n := Fin E.d'))
          (E.B'_posSemidef e) (E.B'_ne_zero e he))
      (trace_B'_le E he (hK e he))).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  exact (div_le_iff₀ (by exact_mod_cast E.S_nonempty.card_pos)).mpr (by linarith [E.obj_le_id])

open Classical in
private theorem greedy_abel_step {d m : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} (E : ExtremalPSDData B)
    (g : Fin E.d' → (Fin d → ℤ)) (hgG : ∀ j, g j ∈ gsetOf E)
    (hgLI : LinearIndependent ℝ (fun j : Fin E.d' => (fun i => (g j i : ℝ))))
    (b : Fin E.d' → ℝ) (hb_mono : Monotone b) (idx : Fin m → Fin E.d')
    (hidx_iff : ∀ e ∈ E.S, ∀ r : Fin (E.d' - 1), (idx e).val ≤ r.val ↔
      LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≤ subPrefix E g (r.val + 1))
    (r : Fin (E.d' - 1)) :
    (b ⟨r.val + 1, Nat.add_lt_of_lt_sub r.isLt⟩ -
      b ⟨r.val, Nat.lt_of_lt_pred r.isLt⟩) / (E.d' * E.S.card) ≤
      (b ⟨r.val + 1, Nat.add_lt_of_lt_sub r.isLt⟩ -
        b ⟨r.val, Nat.lt_of_lt_pred r.isLt⟩) *
        (((r.val + 1 : ℝ) / E.d') -
          ((E.S.filter fun e => (idx e).val ≤ r.val).card : ℝ) / E.S.card) := by
  have hUdim := subPrefix_finrank E g hgLI (Nat.le_of_lt (Nat.add_lt_of_lt_sub r.isLt))
  have hgap := E.gap_ineq (subPrefix E g (r.val + 1))
    (Submodule.span_le.mpr fun _ ⟨j, _, h⟩ => h ▸ (gset_span_eq E).1 (g j) (hgG j))
    (by omega) (hUdim.symm ▸ Nat.add_lt_of_lt_sub r.isLt)
  rw [hUdim, Nat.cast_add, Nat.cast_one] at hgap
  rw [Finset.filter_congr fun e he => hidx_iff e he r, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr (hb_mono (Fin.mk_le_mk.mpr (Nat.le_succ _))))

private theorem greedy_balance_gap {d m K₁ : ℕ} (hd : 1 ≤ d) (hK₁ : 1 ≤ K₁)
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} (E : ExtremalPSDData B)
    (g : Fin E.d' → (Fin d → ℤ)) (hgG : ∀ j, g j ∈ gsetOf E)
    (hgLI : LinearIndependent ℝ (fun j : Fin E.d' => (fun i => (g j i : ℝ))))
    (hgMono : Monotone fun j => xNormSq E fun i => (g j i : ℝ))
    (hgMin : ∀ (j : Fin E.d') (w : Fin d → ℤ), w ∈ gsetOf E →
      (fun i => (w i : ℝ)) ∉ Submodule.span ℝ (Set.range fun t : Fin j.val =>
        (fun i => (g ⟨t.val, t.isLt.trans j.isLt⟩ i : ℝ))) →
      xNormSq E (fun i => (g j i : ℝ)) ≤ xNormSq E (fun i => (w i : ℝ)))
    (hK : ∀ e ∈ E.S, ∀ i j, |B e i j| ≤ K₁) :
    xNormSq E (fun i => (g ⟨E.d' - 1, Nat.sub_lt E.d'_pos Nat.one_pos⟩ i : ℝ)) /
      xNormSq E (fun i => (g ⟨0, E.d'_pos⟩ i : ℝ)) ≤ (d * K₁ : ℝ) ^ (2 * d * m) ∧
    ∀ e ∈ E.S, xNormSq E (fun i => (g ⟨0, E.d'_pos⟩ i : ℝ)) ≤
      (d * K₁ : ℝ) * (E.Xstar * E.B' e).trace := by
  classical
  have : NeZero E.d' := ⟨Nat.ne_of_gt E.d'_pos⟩
  obtain ⟨idx, hidx_iff, hidx_tr⟩ := exists_min_greedy_idx E g hgG hgLI hgMin hK
  have hxpos (j : Fin E.d') : 0 < xNormSq E (fun i => (g j i : ℝ)) :=
    xNormSq_pos E ((gset_span_eq E).1 (g j) (hgG j)) (fun h0 => hgLI.ne_zero j (by simpa using h0))
  refine ⟨?_, fun e he => (hgMono (Fin.zero_le (idx e))).trans (hidx_tr e he)⟩
  set last : Fin E.d' := ⟨E.d' - 1, Nat.sub_lt E.d'_pos Nat.one_pos⟩
  have hdK1 : (1 : ℝ) ≤ d * K₁ := by exact_mod_cast Nat.mul_le_mul hd hK₁
  let b : Fin E.d' → ℝ := fun j => Real.log (xNormSq E fun i => (g j i : ℝ))
  have hb_mono : Monotone b := fun i j hij => Real.log_le_log (hxpos i) (hgMono hij)
  have hstep1 : (b last - b ⟨0, E.d'_pos⟩) / (E.d' * E.S.card) ≤ 2 * Real.log (d * K₁ : ℝ) := by
    rw [(sum_range_sub_fin b last).trans (Finset.sum_congr rfl fun r _ => ite_eq_left r.isLt),
      Finset.sum_div]
    refine (Finset.sum_le_sum fun r _ =>
      greedy_abel_step E g hgG hgLI b hb_mono idx hidx_iff r).trans ?_
    rw [← abel_sum_identity E.d'_pos E.S E.S_nonempty b idx]
    linarith [greedy_avg_log_le E b idx (fun e he => by
        rw [add_comm, ← Real.log_mul (by positivity) (trace_Xstar_B'_pos E he).ne']
        exact Real.log_le_log (hxpos _) (hidx_tr e he)) hK,
      div_nonneg (sum_log_xNormSq_nonneg E g (fun j => (gset_span_eq E).1 _ (hgG j)) hgLI)
        (Nat.cast_nonneg E.d')]
  have hds_le : (E.d' : ℝ) * E.S.card ≤ d * m := by
    have : E.d' ≤ d := E.d'_eq ▸ (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
    have : E.S.card ≤ m := (Finset.card_le_univ E.S).trans_eq (Fintype.card_fin m)
    gcongr
  have hdiff_le : b last - b ⟨0, E.d'_pos⟩ ≤ (2 * d * m : ℕ) * Real.log (d * K₁ : ℝ) := by
    have hle := (div_le_iff₀ (mul_pos (by exact_mod_cast E.d'_pos)
      (by exact_mod_cast E.S_nonempty.card_pos))).mp hstep1
    push_cast
    nlinarith [Real.log_nonneg hdK1]
  simpa only [b, Real.exp_sub, Real.exp_log (hxpos _), Real.exp_natCast_mul,
    Real.exp_log (show (0 : ℝ) < d * K₁ by linarith)] using Real.exp_le_exp.mpr hdiff_le

private theorem tr_upper_bound {d m K₁ : ℕ} (hd : 1 ≤ d) (hK₁ : 1 ≤ K₁)
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} (E : ExtremalPSDData B)
    {g : Fin E.d' → (Fin d → ℤ)} (hgG : ∀ j, g j ∈ gsetOf E)
    (hgLI : LinearIndependent ℝ (fun j : Fin E.d' => (fun i => (g j i : ℝ))))
    (hgMono : Monotone fun j => xNormSq E fun i => (g j i : ℝ))
    (hK : ∀ e ∈ E.S, ∀ i j, |B e i j| ≤ K₁) {e₂ : Fin m} (he₂ : e₂ ∈ E.S) :
    (E.Xstar * E.B' e₂).trace ≤
      (d * K₁ : ℝ) ^ (3 * d + 2) *
        xNormSq E (fun i => (g ⟨E.d' - 1, Nat.sub_lt E.d'_pos Nat.one_pos⟩ i : ℝ)) := by
  let g₁ := xNormSq E (fun i => (g ⟨E.d' - 1, Nat.sub_lt E.d'_pos Nat.one_pos⟩ i : ℝ))
  have hsq_psd : ((d * K₁ : ℝ) ^ (d - 1) • (E.B' e₂ * E.B' e₂) - E.B' e₂).PosSemidef := by
    have hB2 : ((B e₂).map (Int.cast : ℤ → ℝ)).PosSemidef := E.B_eq_conj e₂ he₂ ▸ by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        (E.B'_posSemidef e₂).mul_mul_conjTranspose_same E.Q
    convert (posSemidef_le_pow_sq_of_int hB2 (hK e₂ he₂)).mul_mul_conjTranspose_same E.Qᵀ using 1
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, E.B_eq_conj e₂ he₂,
      Matrix.mul_assoc, ← Matrix.mul_assoc E.Qᵀ E.Q, E.Q_ortho, Matrix.one_mul, Matrix.mul_one]
  have h1 := E.Xstar_posDef.posSemidef.trace_mul_nonneg hsq_psd
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    ← sum_xNormSq_col_eq E he₂] at h1
  have hcol (k : Fin d) : xNormSq E ((B e₂).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single k 1) ≤
      (E.d' : ℝ) ^ 2 * ((E.d' : ℝ) * (K₁ : ℝ) ^ 2) ^ E.d' * g₁ := by
    rw [map_mulVec_single_one]
    by_cases hw0 : (fun i => B e₂ i k) = 0
    · simp only [show (fun i => (B e₂ i k : ℝ)) = 0 from funext fun i => by simp [congrFun hw0 i],
        xNormSq, Matrix.mulVec_zero, dotProduct_zero]
      exact mul_nonneg (by positivity) (xNormSq_nonneg E _)
    · exact cramer_xNormSq_le E hgG hgLI hgMono (mem_filter.mpr ⟨mem_image.mpr
        ⟨(e₂, k), mem_product.mpr ⟨he₂, mem_univ k⟩, rfl⟩, hw0⟩) fun u hu i => by
          obtain ⟨p, hp, hpeq⟩ := mem_image.mp (mem_filter.mp hu).1
          simpa [← hpeq] using hK p.1 (mem_product.mp hp).1 i p.2
  have hcoeff : (d * K₁ : ℝ) ^ (d - 1) * d * (E.d' ^ 2 * (E.d' * K₁ ^ 2) ^ E.d') ≤
      (d * K₁ : ℝ) ^ (3 * d + 2) := by
    have hd_le : E.d' ≤ d := E.d'_eq ▸ (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
    have hdk : d ≤ d * K₁ := Nat.le_mul_of_pos_right d hK₁
    have : E.d' ≤ d * K₁ := hd_le.trans hdk
    have : E.d' * K₁ ^ 2 ≤ (d * K₁) ^ 2 := by nlinarith [Nat.le_mul_self d]
    have hnat : (d * K₁) ^ (d - 1) * d * (E.d' ^ 2 * (E.d' * K₁ ^ 2) ^ E.d') ≤
        (d * K₁) ^ (d - 1) * (d * K₁) * ((d * K₁) ^ 2 * ((d * K₁) ^ 2) ^ d) := by
      gcongr
      exact Nat.one_le_pow _ _ (Nat.mul_pos hd hK₁)
    exact_mod_cast hnat.trans_eq <| by
      rw [← pow_succ, Nat.sub_add_cancel hd, ← pow_mul, ← pow_add, ← pow_add]
      exact congrArg ((d * K₁) ^ ·) (by omega)
  exact (((by linarith : _ ≤ (d * K₁ : ℝ) ^ (d - 1) * _).trans <| mul_le_mul_of_nonneg_left
    (show (∑ k : Fin d, xNormSq E ((B e₂).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single k 1)) ≤
        d * (E.d' ^ 2 * (E.d' * K₁ ^ 2) ^ E.d' * g₁) from
      (Finset.sum_le_sum fun k _ => hcol k).trans_eq (by simp)) (by positivity)).trans_eq
    (by ring)).trans (mul_le_mul_of_nonneg_right hcoeff (xNormSq_nonneg E _))

/-- Explicit single-exponential weight-ratio bound for `ExtremalPSDData B`. -/
theorem extremalPSDData_weight_ratio_le {d m K₁ : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} (E : ExtremalPSDData B)
    (hK : ∀ e ∈ E.S, ∀ i j, |B e i j| ≤ K₁) :
    ∀ e₁ ∈ E.S, ∀ e₂ ∈ E.S, E.p e₁ / E.p e₂ ≤ (d * K₁ : ℝ) ^ (2 * d * m + 3 * d + 3) := by
  have hd : 1 ≤ d := E.d'_pos.trans
    (E.d'_eq ▸ (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
  have hK₁ : 1 ≤ K₁ := by
    obtain ⟨e₀, he₀⟩ := E.S_nonempty
    obtain ⟨i₀, j₀, hij⟩ : ∃ i j, B e₀ i j ≠ 0 := by_contra fun h0 =>
      E.B'_ne_zero e₀ he₀ (by simp [E.B'_def, show B e₀ = 0 from Matrix.ext (by simpa using h0)])
    exact_mod_cast (Int.one_le_abs hij).trans (hK e₀ he₀ i₀ j₀)
  obtain ⟨g, hgG, hgLI, hgMono, hgMin⟩ := exists_greedy_prefix E E.d' le_rfl
  obtain ⟨hgap_ratio, h0le⟩ := greedy_balance_gap hd hK₁ E g hgG hgLI hgMono hgMin hK
  let g₀ := xNormSq E (fun i => (g ⟨0, E.d'_pos⟩ i : ℝ))
  let g₁ := xNormSq E (fun i => (g ⟨E.d' - 1, Nat.sub_lt E.d'_pos Nat.one_pos⟩ i : ℝ))
  have hg0_pos : 0 < g₀ := xNormSq_pos E
    ((gset_span_eq E).1 _ (hgG _)) (fun h0 => hgLI.ne_zero ⟨0, E.d'_pos⟩ (by simpa using h0))
  have hBstar_inv : E.Bstar'⁻¹ = E.Xstar := by
    let _ : Invertible E.Xstar := invertibleOfIsUnitDet E.Xstar (by simp [E.Xstar_det])
    exact E.Xstar_inv_eq ▸ Matrix.inv_inv_of_invertible E.Xstar
  intro e₁ he₁ e₂ he₂
  have htr1_pos := trace_Xstar_B'_pos E he₁
  calc E.p e₁ / E.p e₂
      = (E.Xstar * E.B' e₂).trace / (E.Xstar * E.B' e₁).trace :=
        (div_eq_div_iff (E.p_pos e₂ he₂).ne' htr1_pos.ne').mpr
          (by linarith [hBstar_inv ▸ E.leverage_eq e₁ he₁, hBstar_inv ▸ E.leverage_eq e₂ he₂])
    _ ≤ (d * K₁ : ℝ) ^ (3 * d + 3) * (g₁ / g₀) := by
        rw [← mul_div_assoc, div_le_div_iff₀ htr1_pos hg0_pos, pow_succ']
        exact (mul_le_mul (tr_upper_bound hd hK₁ E hgG hgLI hgMono hK he₂) (h0le e₁ he₁)
          hg0_pos.le (mul_nonneg (by positivity) (xNormSq_nonneg E _))).trans_eq (by ring)
    _ ≤ (d * K₁ : ℝ) ^ (2 * d * m + 3 * d + 3) :=
        (mul_le_mul_of_nonneg_left hgap_ratio (by positivity)).trans_eq
          (by rw [← pow_add, add_comm (3 * d + 3), ← add_assoc])
end RatioBound
end Cslib.Matrix
