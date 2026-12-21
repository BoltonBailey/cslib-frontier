/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ExtremalPSDSubspace
public import Mathlib.Analysis.Matrix.Spectrum

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosDefCalculus
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Log-Determinant Coercivity and KKT Optimality for Extremal Integer PSD Subspaces

Implements coercivity and first-order KKT optimality for log-determinant minimization on extremal
integer PSD subspaces: compactness of the `det = 1` log-trace sublevel via spectral Abel summation
against `SubspaceGap`, and KKT optimality `kkt_stationarity` on `PosDef`.

## Main results

* `Cslib.Matrix.hermitian_spectral_sq`, `Cslib.Matrix.trace_mul_pos_of_posDef`: spectral square
  and trace positivity helpers.
* `Cslib.Matrix.isCompact_sublevel`: coercivity and compactness of the `det = 1` log-trace sublevel.
* `Cslib.Matrix.kkt_stationarity`: first-order KKT optimality equation at `X*`.
-/
public section

namespace Cslib.Matrix

open _root_.Matrix Finset Filter Topology
open scoped BigOperators Matrix

section SpectralHelpers

/-- Spectral factorization of a real symmetric matrix and its square/trace. -/
theorem hermitian_spectral_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    A = U * diagonal hA.eigenvalues * Uᵀ ∧
    A * A = U * diagonal (fun i => hA.eigenvalues i ^ 2) * Uᵀ ∧
    A.trace = ∑ i : Fin n, hA.eigenvalues i :=
  ⟨Cslib.ForMathlib.Matrix.IsHermitian.eq_mul_diagonal_mul_transpose hA, by
    conv_lhs => rw [Cslib.ForMathlib.Matrix.IsHermitian.eq_mul_diagonal_mul_transpose hA]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ᵀ,
      Cslib.ForMathlib.Matrix.IsHermitian.eigenvectorUnitary_transpose_mul_self hA,
      Matrix.one_mul, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    simp only [← Matrix.mul_assoc, ← sq],
    by simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.trace_eq_sum_eigenvalues⟩

/-- `Tr(X B) > 0` whenever `X ≻ 0` and `B ⪰ 0`, `B ≠ 0`. -/
theorem trace_mul_pos_of_posDef {n : ℕ}
    {X B : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) (hB : B.PosSemidef) (hB0 : B ≠ 0) :
    0 < (X * B).trace :=
  lt_of_le_of_ne (hX.posSemidef.trace_mul_nonneg hB) <| Ne.symm fun h => hB0 <|
    hX.isUnit.mul_right_inj.mp <|
      ((hX.posSemidef.trace_mul_eq_zero_iff hB).mp h).trans (Matrix.mul_zero X).symm

end SpectralHelpers
section LogDetMinimizer

/-- Normalized log-trace objective `|S|⁻¹ ∑_{e ∈ S} log Tr(X B'_e)`. -/
@[expose] noncomputable def objF {d' m : ℕ} (S : Finset (Fin m))
    (B' : Fin m → Matrix (Fin d') (Fin d') ℝ) (X : Matrix (Fin d') (Fin d') ℝ) : ℝ :=
  (∑ e ∈ S, Real.log (X * B' e).trace) / S.card

/-- Continuity of `objF S B'` on positive definite matrices. -/
theorem continuousOn_objF {d' m : ℕ} (S : Finset (Fin m))
    (B' : Fin m → Matrix (Fin d') (Fin d') ℝ) (hB'_psd : ∀ e, (B' e).PosSemidef)
    (hB'_ne : ∀ e ∈ S, B' e ≠ 0) :
    ContinuousOn (objF S B') {X | X.PosDef} := by
  classical
  have hsum : ContinuousOn (fun X => ∑ e ∈ S, Real.log (X * B' e).trace) {X | X.PosDef} := by
    induction S using Finset.induction with
    | empty => simpa using continuousOn_const
    | insert e s he ih =>
      have hl : ContinuousOn (fun X : Matrix (Fin d') (Fin d') ℝ => Real.log (X * B' e).trace)
          {X | X.PosDef} := ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun X hX =>
        (trace_mul_pos_of_posDef hX (hB'_psd e) (hB'_ne e (mem_insert_self e s))).ne'
      exact (hl.add (ih fun e' he' => hB'_ne e' (mem_insert_of_mem he'))).congr fun X _ => by
        simp only [Pi.add_apply, Finset.sum_insert he]
  exact hsum.div_const _

private theorem isClosed_sublevel {d' m : ℕ} (S : Finset (Fin m))
    (B' : Fin m → Matrix (Fin d') (Fin d') ℝ) (hB'_psd : ∀ e, (B' e).PosSemidef)
    (hB'_ne : ∀ e ∈ S, B' e ≠ 0) : IsClosed {X : Matrix (Fin d') (Fin d') ℝ |
      X.PosDef ∧ X.det = 1 ∧ objF S B' X ≤ objF S B' 1} := by
  let C₁ : Set (Matrix (Fin d') (Fin d') ℝ) := {X | X.PosSemidef ∧ X.det = 1}
  have hC₁ : IsClosed C₁ :=
    isClosed_setOfPred_posSemidef.inter (isClosed_eq continuous_id'.matrix_det continuous_const)
  have hsub : {X : Matrix (Fin d') (Fin d') ℝ | X.PosDef ∧ X.det = 1 ∧ objF S B' X ≤ objF S B' 1} =
      C₁ ∩ objF S B' ⁻¹' Set.Iic (objF S B' 1) := by
    ext X; simp only [C₁, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1.posSemidef, h2⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ =>
        ⟨h1.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (h2 ▸ isUnit_one)), h2, h3⟩⟩
  exact hsub ▸ ((continuousOn_objF S B' hB'_psd hB'_ne).mono fun X (hX : X ∈ C₁) =>
    hX.1.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (hX.2 ▸ isUnit_one))).preimage_isClosed_of_isClosed hC₁ isClosed_Iic

private theorem single_eigen_props {d' : ℕ} (hd' : 2 ≤ d') {X : Matrix (Fin d') (Fin d') ℝ}
    (hX : X.PosDef) (hdet : X.det = 1) {k : ℕ}
    (hXtr : (d' : ℝ) * Real.exp ((k : ℝ) + d') < X.trace) :
    let eIdx : Fin (Fintype.card (Fin d')) ≃ Fin d' := Fintype.equivOfCardEq (Fintype.card_fin _)
    let finC := finCongr (Fintype.card_fin d').symm
    let a : Fin d' → ℝ := fun i => Real.log (hX.1.eigenvalues₀ (finC i))
    let v : Fin d' → (Fin d' → ℝ) := fun i => ⇑(hX.1.eigenvectorBasis (eIdx (finC i)))
    Antitone a ∧ ((k : ℝ) + d' ≤ a ⟨0, by omega⟩) ∧ (∑ i : Fin d', a i = 0) ∧
    (∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) ∧ (∀ i, X *ᵥ v i = (Real.exp (a i)) • v i) ∧
    (∀ i, v i ∈ Metric.closedBall (0 : Fin d' → ℝ) 1) ∧
    (∀ i, a i / a ⟨0, by omega⟩ ∈ Set.Icc (-(d' : ℝ)) 1) := by
  have : NeZero d' := ⟨by omega⟩; intro eIdx finC a v
  have hpos_ev (i : Fin d') : 0 < hX.1.eigenvalues₀ (finC i) := by
    simpa only [Matrix.IsHermitian.eigenvalues, eIdx, Equiv.symm_apply_apply] using
      hX.eigenvalues_pos (eIdx (finC i))
  have ha_anti : Antitone a := fun i j hij => Real.log_le_log (hpos_ev j)
    (hX.1.eigenvalues₀_antitone hij)
  have htr : X.trace = ∑ i : Fin d', Real.exp (a i) := (hermitian_spectral_sq hX.1).2.2.trans
    ((Equiv.sum_comp eIdx.symm _).trans ((Equiv.sum_comp finC _).symm.trans
      (Finset.sum_congr rfl fun i _ => (Real.exp_log (hpos_ev i)).symm)))
  have ha0_ge : (k : ℝ) + d' ≤ a ⟨0, by omega⟩ := by
    have hle : X.trace ≤ (d' : ℝ) * Real.exp (a ⟨0, by omega⟩) := htr ▸
      (Finset.sum_le_sum fun i _ =>
        Real.exp_le_exp.mpr (ha_anti (Fin.zero_le i))).trans_eq (by simp)
    have hdpos : (0 : ℝ) < d' := by exact_mod_cast (by omega : 0 < d')
    exact (Real.exp_lt_exp.mp (by nlinarith [hXtr, hle])).le
  have ha_sum : ∑ i : Fin d', a i = 0 := by
    have hdet' := hX.1.det_eq_prod_eigenvalues
    simp only [hdet, RCLike.ofReal_real_eq_id, Function.id_def] at hdet'
    have hprod : ∏ i : Fin d', hX.1.eigenvalues₀ (finC i) = 1 :=
      (Equiv.prod_comp finC _).trans ((Equiv.prod_comp eIdx.symm _).symm.trans hdet'.symm)
    rw [← Real.log_one, ← hprod, Real.log_prod]; exact fun i _ => (hpos_ev i).ne'
  have hv_ortho (i j : Fin d') : v i ⬝ᵥ v j = if i = j then 1 else 0 := by
    have ho := (orthonormal_iff_ite.mp hX.1.eigenvectorBasis.orthonormal)
      (eIdx (finC i)) (eIdx (finC j))
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at ho
    simpa [v, finC.apply_eq_iff_eq, eIdx.apply_eq_iff_eq] using ho
  refine ⟨ha_anti, ha0_ge, ha_sum, hv_ortho, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have heq : hX.1.eigenvalues (eIdx (finC i)) = Real.exp (a i) := by
      simp [a, Matrix.IsHermitian.eigenvalues, eIdx, Real.exp_log (hpos_ev i)]
    simpa [v, heq] using hX.1.mulVec_eigenvectorBasis (eIdx (finC i))
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]; intro r
    have h1 : (v i r) ^ 2 ≤ ∑ j, v i j * v i j := by
      simpa [sq] using Finset.single_le_sum (fun j _ => mul_self_nonneg (v i j)) (mem_univ r)
    have h2 := hv_ortho i i; simp only [ite_true] at h2; rw [dotProduct] at h2
    rw [Real.norm_eq_abs]; exact abs_le.mpr (abs_le_of_sq_le_sq' (by linarith) zero_le_one)
  · have ha0p : 0 < a ⟨0, by omega⟩ := by linarith [show (2 : ℝ) ≤ d' by exact_mod_cast hd']
    have hle_zero : ∑ j ∈ Finset.univ.erase i, a j ≤ (d' - 1 : ℝ) * a ⟨0, by omega⟩ :=
      (Finset.sum_le_sum fun j _ => ha_anti (Fin.zero_le j)).trans_eq (by
        rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d')]
        change ((d' : ℝ) - (1 : ℕ)) * a 0 = _; push_cast; rfl)
    have hai : -(d' - 1 : ℝ) * a ⟨0, by omega⟩ ≤ a i := by
      linarith [ha_sum, Finset.add_sum_erase Finset.univ a (mem_univ i)]
    exact ⟨(le_div_iff₀ ha0p).mpr (by nlinarith), (div_le_one ha0p).mpr (ha_anti (Fin.zero_le i))⟩

private theorem extract_unbounded_eigen_subseq {d' m : ℕ} (hd' : 2 ≤ d') (S : Finset (Fin m))
    (B' : Fin m → Matrix (Fin d') (Fin d') ℝ)
    (hunb : ¬ ∃ C : ℝ, ∀ X ∈ {X : Matrix (Fin d') (Fin d') ℝ |
      X.PosDef ∧ X.det = 1 ∧ objF S B' X ≤ objF S B' 1}, ∀ i j, |X i j| ≤ C) :
    let K := {X : Matrix (Fin d') (Fin d') ℝ |
      X.PosDef ∧ X.det = 1 ∧ objF S B' X ≤ objF S B' 1}
    ∃ (X : ℕ → Matrix (Fin d') (Fin d') ℝ) (a : ℕ → Fin d' → ℝ)
      (v : ℕ → Fin d' → (Fin d' → ℝ)) (v₀ : Fin d' → (Fin d' → ℝ)) (μ₀ : Fin d' → ℝ),
      (∀ k, X k ∈ K) ∧ (∀ k : ℕ, (k : ℝ) + d' ≤ a k ⟨0, by omega⟩) ∧
      (∀ k i j, v k i ⬝ᵥ v k j = if i = j then 1 else 0) ∧
      (∀ k i, X k *ᵥ v k i = (Real.exp (a k i)) • v k i) ∧
      (∀ i, Tendsto (fun k => v k i) atTop (𝓝 (v₀ i))) ∧
      (∀ i, Tendsto (fun k => a k i / a k ⟨0, by omega⟩) atTop (𝓝 (μ₀ i))) ∧
      (μ₀ ⟨0, by omega⟩ = 1) ∧ Antitone μ₀ ∧ (∑ i : Fin d', μ₀ i = 0) := by
  intro K
  have hXseq : ∀ k : ℕ, ∃ X ∈ K, (d' : ℝ) * Real.exp ((k : ℝ) + d') < X.trace := fun k => by
    by_contra hle; push Not at hle
    exact hunb ⟨(d' : ℝ) * Real.exp ((k : ℝ) + d'), fun X hXK i j =>
      (abs_entry_le_trace_of_posSemidef hXK.1.posSemidef i j).trans (hle X hXK)⟩
  choose X hXK hXtr using hXseq
  let eIdx : Fin (Fintype.card (Fin d')) ≃ Fin d' := Fintype.equivOfCardEq (Fintype.card_fin _)
  let finC : Fin d' ≃ Fin (Fintype.card (Fin d')) := finCongr (Fintype.card_fin d').symm
  let a : ℕ → Fin d' → ℝ := fun k i => Real.log ((hXK k).1.1.eigenvalues₀ (finC i))
  let v : ℕ → Fin d' → (Fin d' → ℝ) := fun k i => ⇑((hXK k).1.1.eigenvectorBasis (eIdx (finC i)))
  have hsp (k : ℕ) := single_eigen_props hd' (hXK k).1 (hXK k).2.1 (hXtr k)
  let seq : ℕ →
      (Fin d' → Metric.closedBall (0 : Fin d' → ℝ) 1) × (Fin d' → Set.Icc (-(d' : ℝ)) 1) :=
    fun k => (fun i => ⟨v k i, (hsp k).2.2.2.2.2.1 i⟩,
      fun i => ⟨a k i / a k ⟨0, by omega⟩, (hsp k).2.2.2.2.2.2 i⟩)
  obtain ⟨⟨v₀', μ₀'⟩, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq seq
  have hlim_v (i : Fin d') : Tendsto (fun k => v (φ k) i) atTop (𝓝 (v₀' i).val) :=
    (by fun_prop : Continuous fun p : (Fin d' → Metric.closedBall (0 : Fin d' → ℝ) 1) ×
      (Fin d' → Set.Icc (-(d' : ℝ)) 1) => (p.1 i).val).continuousAt.tendsto.comp hlim
  have hlim_μ (i : Fin d') : Tendsto (fun k => a (φ k) i / a (φ k) ⟨0, by omega⟩) atTop
      (𝓝 (μ₀' i).val) := (by fun_prop : Continuous fun p : (Fin d' → Metric.closedBall
        (0 : Fin d' → ℝ) 1) × (Fin d' → Set.Icc (-(d' : ℝ)) 1) =>
        (p.2 i).val).continuousAt.tendsto.comp hlim
  have ha_pos (k : ℕ) : 0 < a (φ k) ⟨0, by omega⟩ := by
    have := (hsp (φ k)).2.1; linarith [show (2 : ℝ) ≤ d' by exact_mod_cast hd']
  refine ⟨X ∘ φ, a ∘ φ, v ∘ φ, fun i => (v₀' i).val, fun i => (μ₀' i).val, fun k => hXK (φ k),
    fun k => by have hk : (k : ℝ) ≤ φ k := by exact_mod_cast hφ.id_le k
                have h0 := (hsp (φ k)).2.1
                change (φ k : ℝ) + d' ≤ (a ∘ φ) k ⟨0, by omega⟩ at h0; linarith,
    fun k => (hsp (φ k)).2.2.2.1, fun k => (hsp (φ k)).2.2.2.2.1, hlim_v, hlim_μ,
    tendsto_nhds_unique (hlim_μ ⟨0, by omega⟩) (tendsto_const_nhds.congr fun k =>
      (div_self (ha_pos k).ne').symm), fun i j hij => le_of_tendsto_of_tendsto' (hlim_μ j)
      (hlim_μ i) fun k => div_le_div_of_nonneg_right ((hsp (φ k)).1 hij) (ha_pos k).le,
    tendsto_nhds_unique ((by fun_prop : Continuous fun p : (Fin d' →
        Metric.closedBall (0 : Fin d' → ℝ) 1) × (Fin d' → Set.Icc (-(d' : ℝ)) 1) =>
        ∑ i : Fin d', (p.2 i).val).continuousAt.tendsto.comp hlim) (tendsto_const_nhds.congr
      fun k => by dsimp only [Function.comp_apply, seq]; rw [← Finset.sum_div,
        (hsp (φ k)).2.2.1, zero_div])⟩

private theorem orthonormal_vv {n : ℕ} {v : Fin n → (Fin n → ℝ)}
    (hv : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) :
    (Matrix.of fun i j => v j i) * (Matrix.of fun i j => v j i)ᵀ = 1 :=
  mul_eq_one_comm.mp
    (by ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; simpa [dotProduct] using hv i j)

private theorem trace_eq_sum_orthonormal {n : ℕ} (v : Fin n → (Fin n → ℝ))
    (hv : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) (B : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i : Fin n, v i ⬝ᵥ (B *ᵥ v i) = B.trace := by
  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => v j i
  have hVVt : V * Vᵀ = 1 := orthonormal_vv hv
  calc ∑ i : Fin n, v i ⬝ᵥ (B *ᵥ v i) = ∑ r : Fin n, ∑ s : Fin n, B r s * (V * Vᵀ) r s := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_; rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [V]; ring
    _ = B.trace := by rw [hVVt]; simp [Matrix.trace, Matrix.one_apply]

private theorem orthonormal_vec_eq_sum {n : ℕ} {v : Fin n → (Fin n → ℝ)}
    (hv : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) (z : Fin n → ℝ) :
    z = ∑ k : Fin n, (v k ⬝ᵥ z) • v k := by
  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => v j i
  calc z = (V * Vᵀ) *ᵥ z := by rw [orthonormal_vv hv, one_mulVec]
    _ = V *ᵥ (Vᵀ *ᵥ z) := by rw [← Matrix.mulVec_mulVec]
    _ = ∑ k : Fin n, (v k ⬝ᵥ z) • v k := by
        ext i; simp only [Matrix.mulVec, dotProduct, V, Matrix.transpose_apply, Matrix.of_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun k _ => by ring

private theorem trace_mul_ge_exp_eigen {n : ℕ} {X B : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hB : B.PosSemidef) {a : Fin n → ℝ} {v : Fin n → (Fin n → ℝ)}
    (hv : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0)
    (hXv : ∀ i, X *ᵥ v i = (Real.exp (a i)) • v i) (i₀ : Fin n) :
    Real.exp (a i₀) * (v i₀ ⬝ᵥ (B *ᵥ v i₀)) ≤ (X * B).trace := by
  have hXt : Xᵀ = X := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hX.1.eq
  have htr : (X * B).trace = ∑ j : Fin n, Real.exp (a j) * (v j ⬝ᵥ (B *ᵥ v j)) := by
    rw [← trace_eq_sum_orthonormal v hv (X * B)]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← hXt, vecMul_transpose, hXv j,
      smul_dotProduct, smul_eq_mul]
  exact htr ▸ Finset.single_le_sum (fun j _ => mul_nonneg (Real.exp_pos _).le
    (by simpa [star_trivial] using hB.dotProduct_mulVec_nonneg (v j))) (mem_univ i₀)

private theorem exists_min_pos_idx {d' m : ℕ} (hd0 : 1 ≤ d') (S : Finset (Fin m))
    (B' : Fin m → Matrix (Fin d') (Fin d') ℝ) (hB'_psd : ∀ e, (B' e).PosSemidef)
    (hB'_ne : ∀ e ∈ S, B' e ≠ 0) (v₀ : Fin d' → (Fin d' → ℝ))
    (hv₀_ortho : ∀ i j, v₀ i ⬝ᵥ v₀ j = if i = j then 1 else 0) :
    ∃ idx : Fin m → Fin d', (∀ e ∈ S, 0 < v₀ (idx e) ⬝ᵥ (B' e *ᵥ v₀ (idx e))) ∧
      (∀ e ∈ S, ∀ j : Fin d', j < idx e → v₀ j ⬝ᵥ (B' e *ᵥ v₀ j) = 0) := by
  classical
  let P_e (e : Fin m) := Finset.univ.filter fun i : Fin d' => 0 < v₀ i ⬝ᵥ (B' e *ᵥ v₀ i)
  have hPe (e : Fin m) (he : e ∈ S) : (P_e e).Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hi0 (i : Fin d') : v₀ i ⬝ᵥ (B' e *ᵥ v₀ i) = 0 := by
      have hm : i ∉ P_e e := h0 ▸ Finset.notMem_empty i
      simp only [P_e, mem_filter, mem_univ, true_and, not_lt] at hm
      exact le_antisymm hm (by simpa using (hB'_psd e).dotProduct_mulVec_nonneg (v₀ i))
    exact hB'_ne e he ((hB'_psd e).trace_eq_zero_iff.mp
      ((trace_eq_sum_orthonormal v₀ hv₀_ortho (B' e)).symm ▸ Finset.sum_eq_zero fun i _ => hi0 i))
  let idx : Fin m → Fin d' := fun e => if he : e ∈ S then (P_e e).min' (hPe e he) else ⟨0, hd0⟩
  refine ⟨idx, fun e he => ?_, fun e he j hj => ?_⟩
  · have hm := (P_e e).min'_mem (hPe e he)
    simp only [idx, dite_eq_left he, P_e, mem_filter] at hm ⊢; exact hm.2
  · have hj' : j < (P_e e).min' (hPe e he) := by simpa only [idx, dite_eq_left he] using hj
    have hm : j ∉ P_e e := fun h => absurd (Finset.min'_le _ _ h) (not_le_of_gt hj')
    simp only [P_e, mem_filter, mem_univ, true_and, not_lt] at hm
    exact le_antisymm hm (by simpa using (hB'_psd e).dotProduct_mulVec_nonneg (v₀ j))

private theorem seq_log_trace_liminf_le {d' m : ℕ} (hd' : 2 ≤ d') (S : Finset (Fin m))
    (hSne : S.Nonempty) (B' : Fin m → Matrix (Fin d') (Fin d') ℝ)
    (hB'_psd : ∀ e, (B' e).PosSemidef) (hB'_ne : ∀ e ∈ S, B' e ≠ 0)
    (X : ℕ → Matrix (Fin d') (Fin d') ℝ) (hXpd : ∀ k, (X k).PosDef) (a : ℕ → Fin d' → ℝ)
    (v : ℕ → Fin d' → (Fin d' → ℝ)) (v₀ : Fin d' → (Fin d' → ℝ)) (μ₀ : Fin d' → ℝ)
    (hobj : ∀ k, objF S B' (X k) ≤ objF S B' 1) (ha0 : ∀ k : ℕ, (k : ℝ) + d' ≤ a k ⟨0, by omega⟩)
    (hv_ortho : ∀ k i j, v k i ⬝ᵥ v k j = if i = j then 1 else 0)
    (hmulVec : ∀ k i, X k *ᵥ v k i = (Real.exp (a k i)) • v k i)
    (hlim_v : ∀ i, Tendsto (fun k => v k i) atTop (𝓝 (v₀ i)))
    (hlim_μ : ∀ i, Tendsto (fun k => a k i / a k ⟨0, by omega⟩) atTop (𝓝 (μ₀ i))) :
    (∀ i j, v₀ i ⬝ᵥ v₀ j = if i = j then 1 else 0) ∧ ∃ idx : Fin m → Fin d',
      (∀ e ∈ S, 0 < v₀ (idx e) ⬝ᵥ (B' e *ᵥ v₀ (idx e))) ∧
      (∀ e ∈ S, ∀ j : Fin d', j < idx e → v₀ j ⬝ᵥ (B' e *ᵥ v₀ j) = 0) ∧
      (∑ e ∈ S, μ₀ (idx e)) / S.card ≤ 0 := by
  have hv₀_ortho (i j : Fin d') : v₀ i ⬝ᵥ v₀ j = if i = j then 1 else 0 :=
    tendsto_nhds_unique ((continuous_fst.dotProduct continuous_snd).continuousAt.tendsto.comp
      ((hlim_v i).prodMk_nhds (hlim_v j))) (tendsto_const_nhds.congr fun k => (hv_ortho k i j).symm)
  obtain ⟨idx, hidx_pos, hidx_min⟩ := exists_min_pos_idx (by omega) S B' hB'_psd hB'_ne v₀ hv₀_ortho
  refine ⟨hv₀_ortho, idx, hidx_pos, hidx_min, ?_⟩
  let c (e : Fin m) : ℝ := v₀ (idx e) ⬝ᵥ (B' e *ᵥ v₀ (idx e))
  have ha0p (k : ℕ) : 0 < a k ⟨0, by omega⟩ := by
    have := ha0 k; linarith [show (2 : ℝ) ≤ d' by exact_mod_cast hd']
  have hev_all : ∀ᶠ k in atTop, ∀ e ∈ S, (a k (idx e) + Real.log (c e / 2)) / a k ⟨0, by omega⟩ ≤
      Real.log ((X k * B' e).trace) / a k ⟨0, by omega⟩ := Filter.eventually_all.mpr fun e => by
    by_cases he : e ∈ S
    · have hcv : Tendsto (fun k => v k (idx e) ⬝ᵥ (B' e *ᵥ v k (idx e))) atTop (𝓝 (c e)) :=
        ((by fun_prop : Continuous fun w : Fin d' → ℝ =>
          w ⬝ᵥ (B' e *ᵥ w)).continuousAt.tendsto).comp (hlim_v (idx e))
      filter_upwards [hcv.eventually (Ioi_mem_nhds (by linarith [hidx_pos e he] : c e / 2 < c e))]
        with k hk _
      have hge := (mul_le_mul_of_nonneg_left hk.le (Real.exp_pos _).le).trans
        (trace_mul_ge_exp_eigen (hXpd k) (hB'_psd e) (hv_ortho k) (hmulVec k) (idx e))
      have hlog_ge : a k (idx e) + Real.log (c e / 2) ≤ Real.log ((X k * B' e).trace) := by
        rw [← Real.log_exp (a k (idx e)),
          ← Real.log_mul (Real.exp_pos _).ne' (by linarith [hidx_pos e he])]
        exact Real.log_le_log (mul_pos (Real.exp_pos _) (half_pos (hidx_pos e he))) hge
      exact div_le_div_of_nonneg_right hlog_ge (ha0p k).le
    · exact Eventually.of_forall fun k h => absurd h he
  have hsum_ev : ∀ᶠ k in atTop, (∑ e ∈ S, (a k (idx e) + Real.log (c e / 2)) /
      a k ⟨0, by omega⟩) / S.card ≤ objF S B' 1 / a k ⟨0, by omega⟩ := by
    filter_upwards [hev_all] with k hk
    have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
    calc _ ≤ (∑ e ∈ S, Real.log ((X k * B' e).trace) / a k ⟨0, by omega⟩) / S.card :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hk) hSpos.le
      _ = objF S B' (X k) / a k ⟨0, by omega⟩ := by simp [objF, Finset.sum_div, div_right_comm]
      _ ≤ objF S B' 1 / a k ⟨0, by omega⟩ := div_le_div_of_nonneg_right (hobj k) (ha0p k).le
  have ha0_top : Tendsto (fun k : ℕ => a k ⟨0, by omega⟩) atTop atTop :=
    tendsto_atTop_mono ha0 (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hterm (e : Fin m) : Tendsto (fun k : ℕ => (a k (idx e) + Real.log (c e / 2)) /
      a k ⟨0, by omega⟩) atTop (𝓝 (μ₀ (idx e))) := by
    simpa only [add_div, add_zero] using
      (hlim_μ (idx e)).add ((tendsto_const_nhds (x := Real.log (c e / 2))).div_atTop ha0_top)
  have hsum_t (T : Finset (Fin m)) : Tendsto (fun k : ℕ => ∑ e ∈ T, (a k (idx e) +
      Real.log (c e / 2)) / a k ⟨0, by omega⟩) atTop (𝓝 (∑ e ∈ T, μ₀ (idx e))) :=
    T.induction (by simp) fun e s he ih => by simpa [Finset.sum_insert he] using (hterm e).add ih
  exact le_of_tendsto_of_tendsto ((hsum_t S).div_const _)
    (tendsto_const_nhds.div_atTop ha0_top) hsum_ev

open Classical in
private structure CompCtx {d d' m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℤ)
    (S : Finset (Fin m)) (Q : Matrix (Fin d) (Fin d') ℝ)
    (B' : Fin m → Matrix (Fin d') (Fin d') ℝ) : Prop where
  hd' : d' = Module.finrank ℝ (psdRangeSub B S)
  hQo : Qᵀ * Q = 1
  hQmem : ∀ v, Q *ᵥ v ∈ psdRangeSub B S
  hQproj : ∀ w ∈ psdRangeSub B S, Q *ᵥ (Qᵀ *ᵥ w) = w
  hBe : ∀ e ∈ S, (B e).map (Int.cast : ℤ → ℝ) = Q * (Qᵀ * (B e).map Int.cast * Q) * Qᵀ
  hB' : ∀ e, B' e = Qᵀ * (B e).map Int.cast * Q
  hB'_psd : ∀ e, (B' e).PosSemidef
  hgap : SubspaceGap B S

open Classical in
private theorem gt_r_subset_sW {d d' m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    {S : Finset (Fin m)} {Q : Matrix (Fin d) (Fin d') ℝ} {B' : Fin m → Matrix (Fin d') (Fin d') ℝ}
    (ctx : CompCtx B S Q B') {v₀ : Fin d' → (Fin d' → ℝ)}
    (hv₀_ortho : ∀ i j, v₀ i ⬝ᵥ v₀ j = if i = j then 1 else 0) (idx : Fin m → Fin d')
    (hidx_min : ∀ e ∈ S, ∀ j : Fin d', j < idx e → v₀ j ⬝ᵥ (B' e *ᵥ v₀ j) = 0)
    (r : Fin (d' - 1)) (idx_r : Fin (d' - (r.val + 1)) → Fin d')
    (hidx_r : ∀ j, idx_r j = ⟨r.val + 1 + j.val, by omega⟩) :
    S.filter (fun e => r.val < (idx e).val) ⊆
      S.filter fun e => LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≤
        Submodule.span ℝ (Set.range (fun j => Q *ᵥ v₀ (idx_r j))) := fun e he => by
  obtain ⟨heS, hgt⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨heS, fun y ⟨x, hx⟩ => ?_⟩
  have hyW : y ∈ psdRangeSub B S := hx ▸ Submodule.mem_iSup_of_mem e
    (Submodule.mem_iSup_of_mem heS ⟨x, rfl⟩)
  rw [(ctx.hQproj y hyW).symm, orthonormal_vec_eq_sum hv₀_ortho (Qᵀ *ᵥ y), Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : k.val ≤ r.val
  · have hBk0 : B' e *ᵥ v₀ k = 0 := (ctx.hB'_psd e).dotProduct_mulVec_zero_iff.mp
      (hidx_min e heS k (Fin.mk_lt_mk.mpr (by omega)))
    have hBt : (B' e)ᵀ = B' e := (ctx.hB'_psd e).1.eq
    have hBe_t : ((B e).map (Int.cast : ℤ → ℝ))ᵀ = (B e).map Int.cast := by
      rw [ctx.hBe e heS, ← ctx.hB' e, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hBt, ← Matrix.mul_assoc]
    have hvqk : (B e).map (Int.cast : ℤ → ℝ) *ᵥ (Q *ᵥ v₀ k) = 0 := by
      rw [ctx.hBe e heS, ← ctx.hB' e]; simp only [← Matrix.mulVec_mulVec]
      rw [Matrix.mulVec_mulVec (M := Qᵀ) (N := Q), ctx.hQo, one_mulVec, hBk0, Matrix.mulVec_zero]
    have hvk : v₀ k ⬝ᵥ (Qᵀ *ᵥ y) = 0 := calc
      v₀ k ⬝ᵥ (Qᵀ *ᵥ y) = v₀ k ⬝ᵥ (Qᵀ *ᵥ ((B e).map (Int.cast : ℤ → ℝ) *ᵥ x)) := by rw [← hx]; rfl
        _ = (Q *ᵥ v₀ k) ⬝ᵥ ((B e).map (Int.cast : ℤ → ℝ) *ᵥ x) := by
            rw [dotProduct_mulVec, ← Matrix.transpose_transpose Q, vecMul_transpose,
              Matrix.transpose_transpose]
        _ = ((B e).map (Int.cast : ℤ → ℝ) *ᵥ (Q *ᵥ v₀ k)) ⬝ᵥ x := by
            rw [dotProduct_mulVec, ← hBe_t, vecMul_transpose, hBe_t]
        _ = 0 := by rw [hvqk, zero_dotProduct]
    rw [hvk, zero_smul, Matrix.mulVec_zero]; exact Submodule.zero_mem _
  · let j : Fin (d' - (r.val + 1)) := ⟨k.val - (r.val + 1), by omega⟩
    have hj_eq : idx_r j = k := Fin.ext (by
      have := congrArg Fin.val (hidx_r j); dsimp only [j] at this ⊢; omega)
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, congrArg (fun t => Q *ᵥ v₀ t) hj_eq⟩)

open Classical in
private theorem sublevel_abel_step {d d' m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    {S : Finset (Fin m)} (hSne : S.Nonempty) {Q : Matrix (Fin d) (Fin d') ℝ}
    {B' : Fin m → Matrix (Fin d') (Fin d') ℝ} (ctx : CompCtx B S Q B') (hd' : 2 ≤ d')
    {v₀ : Fin d' → (Fin d' → ℝ)} (hv₀_ortho : ∀ i j, v₀ i ⬝ᵥ v₀ j = if i = j then 1 else 0)
    (hqv_li : LinearIndependent ℝ (fun j : Fin d' => Q *ᵥ v₀ j)) {μ₀ : Fin d' → ℝ}
    (hμ₀_anti : Antitone μ₀) (idx : Fin m → Fin d')
    (hidx_min : ∀ e ∈ S, ∀ j : Fin d', j < idx e → v₀ j ⬝ᵥ (B' e *ᵥ v₀ j) = 0)
    (r : Fin (d' - 1)) :
    (μ₀ ⟨r.val, by omega⟩ - μ₀ ⟨r.val + 1, by omega⟩) / (d' * S.card) ≤
      (μ₀ ⟨r.val + 1, by omega⟩ - μ₀ ⟨r.val, by omega⟩) *
        (((r.val + 1 : ℝ) / d') - ((S.filter fun e => (idx e).val ≤ r.val).card : ℝ) / S.card) := by
  let idx_r : Fin (d' - (r.val + 1)) → Fin d' := fun j => ⟨r.val + 1 + j.val, by omega⟩
  let W_r := Submodule.span ℝ (Set.range (fun j => Q *ᵥ v₀ (idx_r j)))
  have hWr_li : LinearIndependent ℝ (fun j => Q *ᵥ v₀ (idx_r j)) := hqv_li.comp idx_r fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; simp only [idx_r] at this; omega)
  have hWr_dim : Module.finrank ℝ W_r = d' - (r.val + 1) := by
    rw [finrank_span_eq_card hWr_li, Fintype.card_fin]
  have hg := ctx.hgap W_r (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j =>
    ctx.hQmem (v₀ (idx_r j)))) (by rw [hWr_dim]; omega) (by rw [hWr_dim, ← ctx.hd']; omega)
  dsimp only at hg; rw [hWr_dim, ← ctx.hd'] at hg
  let S_W := S.filter fun e => LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≤ W_r
  have hsub : (S.filter fun e => r.val < (idx e).val) ⊆ S_W := fun e he => by
    have h := Finset.mem_filter.mp (gt_r_subset_sW ctx hv₀_ortho idx hidx_min r idx_r
      (fun _ => rfl) he)
    exact Finset.mem_filter.mpr ⟨h.1, h.2⟩
  have hc_part : (S.filter fun e => r.val < (idx e).val).card +
      (S.filter fun e => (idx e).val ≤ r.val).card = S.card :=
    (Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ _ _ => by omega)).symm.trans
      (congrArg Finset.card (by ext e; simp only [mem_union, mem_filter]; exact ⟨fun h =>
        h.elim And.left And.left, fun h => if hlt : r.val < (idx e).val then Or.inl ⟨h, hlt⟩ else
        Or.inr ⟨h, by omega⟩⟩))
  have hSW_le : (S.card : ℝ) - (S.filter fun e => (idx e).val ≤ r.val).card ≤ S_W.card := by
    have h1 := Finset.card_le_card hsub
    have hc := Finset.card_filter_le S (fun e => (idx e).val ≤ r.val)
    rw [← Nat.cast_sub hc]; exact_mod_cast (by omega : S.card - _ ≤ S_W.card)
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hdp : (0 : ℝ) < d' := by exact_mod_cast (by omega : 1 ≤ d')
  have hd_sub : ((d' - (r.val + 1) : ℕ) : ℝ) / d' = 1 - (r.val + 1 : ℝ) / d' := by
    rw [Nat.cast_sub (by omega : r.val + 1 ≤ d'), sub_div, div_self hdp.ne']; push_cast; rfl
  have hS_div : 1 - ((S.filter fun e => (idx e).val ≤ r.val).card : ℝ) / S.card ≤
      (S_W.card : ℝ) / S.card := by
    have h := div_le_div_of_nonneg_right hSW_le hSpos.le; rwa [sub_div, div_self hSpos.ne'] at h
  have hS_eq : ((S.filter fun e => LinearMap.range
      ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≤ W_r).card : ℝ) = S_W.card :=
    congrArg Nat.cast (congrArg Finset.card (by ext e; simp [S_W]))
  have hcomb : (r.val + 1 : ℝ) / d' - ((S.filter fun e => (idx e).val ≤ r.val).card : ℝ) /
      S.card ≤ -(1 / (d' * S.card)) := by rw [hd_sub, hS_eq] at hg; linarith
  have hanti : 0 ≤ μ₀ ⟨r.val, by omega⟩ - μ₀ ⟨r.val + 1, by omega⟩ :=
    sub_nonneg.mpr (hμ₀_anti (Fin.mk_le_mk.mpr (by omega)))
  have hmul := mul_le_mul_of_nonneg_left hcomb hanti
  rw [mul_neg] at hmul; rw [show (μ₀ ⟨r.val + 1, by omega⟩ - μ₀ ⟨r.val, by omega⟩) =
    -(μ₀ ⟨r.val, by omega⟩ - μ₀ ⟨r.val + 1, by omega⟩) by ring, neg_mul, div_eq_mul_one_div]
  have := neg_le_neg hmul; rw [neg_neg] at this; exact this.trans_eq (by ring)

open Classical in
private theorem sublevel_bdd_contra {d d' m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    {S : Finset (Fin m)} (hSne : S.Nonempty) {Q : Matrix (Fin d) (Fin d') ℝ}
    {B' : Fin m → Matrix (Fin d') (Fin d') ℝ} (ctx : CompCtx B S Q B') (hd' : 2 ≤ d')
    {v₀ : Fin d' → (Fin d' → ℝ)} (hv₀_ortho : ∀ i j, v₀ i ⬝ᵥ v₀ j = if i = j then 1 else 0)
    {μ₀ : Fin d' → ℝ} (hμ₀_1 : μ₀ ⟨0, by omega⟩ = 1) (hμ₀_anti : Antitone μ₀)
    (hμ₀_sum : ∑ i, μ₀ i = 0) (idx : Fin m → Fin d')
    (hidx_min : ∀ e ∈ S, ∀ j : Fin d', j < idx e → v₀ j ⬝ᵥ (B' e *ᵥ v₀ j) = 0)
    (hsum_le : (∑ e ∈ S, μ₀ (idx e)) / S.card ≤ 0) : False := by
  have hqv_li : LinearIndependent ℝ (fun j : Fin d' => Q *ᵥ v₀ j) :=
    Fintype.linearIndependent_iff.mpr fun c hc i => by
      have hQ : Qᵀ *ᵥ (∑ j : Fin d', c j • (Q *ᵥ v₀ j)) = 0 := by rw [hc, Matrix.mulVec_zero]
      rw [Matrix.mulVec_sum] at hQ
      have hsum := (Finset.sum_congr rfl fun j _ => by
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ctx.hQo, one_mulVec]).symm.trans hQ
      simpa only [dotProduct_sum, dotProduct_smul, smul_eq_mul, hv₀_ortho, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, mem_univ, ite_true, dotProduct_zero] using
        congrArg (v₀ i ⬝ᵥ ·) hsum
  have habel := abel_sum_identity (by omega : 1 ≤ d') S hSne μ₀ idx
  rw [hμ₀_sum, zero_div, sub_zero] at habel
  have hsum_diff : (∑ r : Fin (d' - 1), (μ₀ ⟨r.val, by omega⟩ - μ₀ ⟨r.val + 1, by omega⟩)) =
      μ₀ ⟨0, by omega⟩ - μ₀ ⟨d' - 1, by omega⟩ := by
    have h1 : (∑ r : Fin (d' - 1), (μ₀ ⟨r.val, by omega⟩ - μ₀ ⟨r.val + 1, by omega⟩)) =
        -(∑ r : Fin (d' - 1), if r.val < d' - 1 then μ₀ ⟨r.val + 1, by have := r.isLt; omega⟩ -
          μ₀ ⟨r.val, by have := r.isLt; omega⟩ else 0) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ => by simp only [r.isLt, ↓reduceIte]; ring
    rw [h1, ← sum_range_sub_fin μ₀ ⟨d' - 1, by omega⟩]; ring
  have hlast_le : μ₀ ⟨d' - 1, by omega⟩ ≤ 0 := by
    by_contra hgt; push Not at hgt
    have hgt' : 0 < ∑ i : Fin d', μ₀ i := Finset.sum_pos (fun (i : Fin d') _ =>
      hgt.trans_le (hμ₀_anti (Fin.mk_le_mk.mpr (by omega)))) ⟨⟨0, by omega⟩, mem_univ _⟩
    linarith
  have hge_all : (1 : ℝ) / (d' * S.card) ≤ (∑ e ∈ S, μ₀ (idx e)) / S.card := by
    rw [habel]; calc (1 : ℝ) / (d' * S.card)
        ≤ (μ₀ ⟨0, by omega⟩ - μ₀ ⟨d' - 1, by omega⟩) / (d' * S.card) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = ∑ r : Fin (d' - 1), (μ₀ ⟨r.val, by omega⟩ - μ₀ ⟨r.val + 1, by omega⟩) /
            (d' * S.card) := by rw [← Finset.sum_div, hsum_diff]
      _ ≤ _ := Finset.sum_le_sum fun r _ =>
          sublevel_abel_step hSne ctx hd' hv₀_ortho hqv_li hμ₀_anti idx hidx_min r
  have hpos_rhs : (0 : ℝ) < 1 / (d' * S.card) := div_pos one_pos
    (mul_pos (by exact_mod_cast (by omega : 1 ≤ d')) (by exact_mod_cast hSne.card_pos))
  linarith

open Classical in
/-- Coercivity and compactness of the `det = 1` log-trace sublevel set on `psdRangeSub B S`. -/
theorem isCompact_sublevel {d d' m : ℕ} (hd' : 2 ≤ d')
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} {S : Finset (Fin m)} (hSne : S.Nonempty)
    (hd'_eq : d' = Module.finrank ℝ (psdRangeSub B S)) {Q : Matrix (Fin d) (Fin d') ℝ}
    (hQo : Qᵀ * Q = 1) (hQmem : ∀ v, Q *ᵥ v ∈ psdRangeSub B S)
    (hQproj : ∀ w ∈ psdRangeSub B S, Q *ᵥ (Qᵀ *ᵥ w) = w)
    (hBe_conj : ∀ e ∈ S, (B e).map (Int.cast : ℤ → ℝ) = Q * (Qᵀ * (B e).map Int.cast * Q) * Qᵀ)
    (B' : Fin m → Matrix (Fin d') (Fin d') ℝ) (hB'_def : ∀ e, B' e = Qᵀ * (B e).map Int.cast * Q)
    (hB'_psd : ∀ e, (B' e).PosSemidef) (hB'_ne : ∀ e ∈ S, B' e ≠ 0) (hgap : SubspaceGap B S) :
    IsCompact {X : Matrix (Fin d') (Fin d') ℝ |
      X.PosDef ∧ X.det = 1 ∧ objF S B' X ≤ objF S B' 1} := by
  let ctx : CompCtx B S Q B' := ⟨hd'_eq, hQo, hQmem, hQproj, hBe_conj, hB'_def, hB'_psd, hgap⟩
  have hbdd : ∃ C : ℝ, ∀ X ∈ {X : Matrix (Fin d') (Fin d') ℝ |
      X.PosDef ∧ X.det = 1 ∧ objF S B' X ≤ objF S B' 1}, ∀ i j, |X i j| ≤ C := by
    by_contra hunb
    obtain ⟨X, a, v, v₀, μ₀, hXK, ha0, hv_o, hXv, hlv, hlμ, hμ1, hμa, hμs⟩ :=
      extract_unbounded_eigen_subseq hd' S B' hunb
    obtain ⟨hv₀, idx, _, hidx_min, hsum_le⟩ := seq_log_trace_liminf_le hd' S hSne B' hB'_psd
      hB'_ne X (fun k => (hXK k).1) a v v₀ μ₀ (fun k => (hXK k).2.2) ha0 hv_o hXv hlv hlμ
    exact sublevel_bdd_contra hSne ctx hd' hv₀ hμ1 hμa hμs idx hidx_min hsum_le
  obtain ⟨C, hC⟩ := hbdd
  let eMat : Matrix (Fin d') (Fin d') ℝ ≃ₜ (Fin d' → Fin d' → ℝ) :=
    { toFun := fun M i j => M i j, invFun := Matrix.of, left_inv := fun _ => rfl
      right_inv := fun _ => rfl, continuous_toFun := by fun_prop
      continuous_invFun := continuous_pi fun _ => continuous_pi fun _ =>
        continuous_apply_apply _ _ }
  exact (eMat.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc)).of_isClosed_subset (isClosed_sublevel S B' hB'_psd hB'_ne)
      fun X hXK i _ j _ => abs_le.mp (hC X hXK i j)

private theorem objF_sub_log_det_min {d' m : ℕ} (S : Finset (Fin m))
    (hSne : S.Nonempty) (B' : Fin m → Matrix (Fin d') (Fin d') ℝ) (hB'_psd : ∀ e, (B' e).PosSemidef)
    (hB'_ne : ∀ e ∈ S, B' e ≠ 0) (Xstar : Matrix (Fin d') (Fin d') ℝ) (hXdet : Xstar.det = 1)
    (hXmin : ∀ X, X.PosDef → X.det = 1 → objF S B' Xstar ≤ objF S B' X)
    (Y : Matrix (Fin d') (Fin d') ℝ) (hY : Y.PosDef) :
    objF S B' Xstar - (d' : ℝ)⁻¹ * Real.log Xstar.det ≤
      objF S B' Y - (d' : ℝ)⁻¹ * Real.log Y.det := by
  have hd0 : (d' : ℝ) ≠ 0 := by
    obtain ⟨e, he⟩ := hSne
    have hd'_ne : d' ≠ 0 := fun h0 => hB'_ne e he (by subst h0; exact Subsingleton.elim _ _)
    positivity
  let c : ℝ := Y.det ^ (-(d' : ℝ)⁻¹); have hcpos : 0 < c := Real.rpow_pos_of_pos hY.det_pos _
  have hcY_det : (c • Y).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, ← Real.rpow_natCast c d']
    change (Y.det ^ (-(d' : ℝ)⁻¹)) ^ (d' : ℝ) * Y.det = 1
    rw [← Real.rpow_mul hY.det_pos.le, neg_mul, inv_mul_cancel₀ hd0,
      Real.rpow_neg_one, inv_mul_cancel₀ hY.det_pos.ne']
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hobj_c : objF S B' (c • Y) = objF S B' Y + Real.log c := by
    simp only [objF, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hlog (e : Fin m) (he : e ∈ S) : Real.log (c * (Y * B' e).trace) = Real.log c + Real.log
      (Y * B' e).trace := Real.log_mul hcpos.ne' (trace_mul_pos_of_posDef hY (hB'_psd e)
        (hB'_ne e he)).ne'
    rw [Finset.sum_congr rfl hlog, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_div,
      mul_div_cancel_left₀ _ hSpos.ne', add_comm]
  have hdet_c : Real.log (c • Y).det = (d' : ℝ) * Real.log c + Real.log Y.det := by
    rw [Matrix.det_smul, Fintype.card_fin, Real.log_mul (pow_ne_zero _ hcpos.ne') hY.det_pos.ne',
      Real.log_pow]
  calc objF S B' Xstar - (d' : ℝ)⁻¹ * Real.log Xstar.det = objF S B' Xstar := by simp [hXdet]
    _ ≤ objF S B' (c • Y) := hXmin (c • Y) (hY.smul hcpos) hcY_det
    _ = objF S B' (c • Y) - (d' : ℝ)⁻¹ * Real.log (c • Y).det := by simp [hcY_det]
    _ = objF S B' Y - (d' : ℝ)⁻¹ * Real.log Y.det := by rw [hobj_c, hdet_c]; field_simp [hd0]; ring

/-- First-order KKT optimality identity at `X*` minimizing `objF S B'` over `det = 1`. -/
theorem kkt_stationarity {d' m : ℕ} (S : Finset (Fin m)) (hSne : S.Nonempty)
    (B' : Fin m → Matrix (Fin d') (Fin d') ℝ) (hB'_psd : ∀ e, (B' e).PosSemidef)
    (hB'_ne : ∀ e ∈ S, B' e ≠ 0) (Xstar : Matrix (Fin d') (Fin d') ℝ) (hXpd : Xstar.PosDef)
    (hXdet : Xstar.det = 1) (hXmin : ∀ X, X.PosDef → X.det = 1 → objF S B' Xstar ≤ objF S B' X) :
    ((S.card : ℝ)⁻¹ • ∑ e ∈ S, ((Xstar * B' e).trace)⁻¹ • B' e) = (d' : ℝ)⁻¹ • Xstar⁻¹ := by
  let M := (S.card : ℝ)⁻¹ • ∑ e ∈ S, ((Xstar * B' e).trace)⁻¹ • B' e
  have hMsymm : Mᵀ = M := by
    simp only [M, Matrix.transpose_smul, Matrix.transpose_sum]
    congr 1; exact Finset.sum_congr rfl fun e _ => by
      have h : (B' e)ᵀ = B' e := (hB'_psd e).1.eq; rw [h]
  have hXinv_t : (Xstar⁻¹)ᵀ = Xstar⁻¹ := (hXpd.inv).1.eq
  let H := M - (d' : ℝ)⁻¹ • Xstar⁻¹
  have hHsymm : Hᵀ = H := by simp only [H, Matrix.transpose_sub, Matrix.transpose_smul, hMsymm,
    hXinv_t]
  have hlocal : IsLocalMin (fun t : ℝ => objF S B' (Xstar + t • H) -
      (d' : ℝ)⁻¹ * Real.log (Xstar + t • H).det) 0 := by
    filter_upwards [hXpd.eventually_posDef_add_smul hHsymm] with t ht
    simpa only [zero_smul, add_zero] using objF_sub_log_det_min S hSne B' hB'_psd hB'_ne
      Xstar hXdet hXmin (Xstar + t • H) ht
  have hderiv_obj : HasDerivAt (fun t : ℝ => objF S B' (Xstar + t • H)) (M * H).trace 0 := by
    have he (e : Fin m) (heS : e ∈ S) : HasDerivAt (fun t : ℝ => Real.log ((Xstar + t • H) *
        B' e).trace) (((Xstar * B' e).trace)⁻¹ * (B' e * H).trace) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => ((Xstar + t • H) * B' e).trace)
          (B' e * H).trace 0 := by
        refine (((hasDerivAt_const (0 : ℝ) (Xstar * B' e).trace).fun_add ((hasDerivAt_id
          (0 : ℝ)).mul_const (B' e * H).trace)).congr_deriv (by ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => ?_)
        dsimp only [id]; rw [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
          smul_eq_mul, Matrix.trace_mul_comm H]
      exact (hlin.log (by simpa using (trace_mul_pos_of_posDef hXpd (hB'_psd e)
        (hB'_ne e heS)).ne')).congr_deriv (by simp only [zero_smul, add_zero, div_eq_inv_mul])
    have heq_sum : (∑ e ∈ S, ((Xstar * B' e).trace)⁻¹ * (B' e * H).trace) / S.card =
        (M * H).trace := by simp only [M, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul,
          Matrix.trace_sum, smul_eq_mul, div_eq_inv_mul]
    refine (((HasDerivAt.sum fun e heS => he e heS).div_const S.card).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp only [objF, Finset.sum_apply])).congr_deriv heq_sum
  have hderiv_det : HasDerivAt (fun t : ℝ => (d' : ℝ)⁻¹ * Real.log (Xstar + t • H).det)
      (((d' : ℝ)⁻¹ • Xstar⁻¹) * H).trace 0 := by simpa [Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul] using
        (Matrix.hasDerivAt_log_det_add_smul hXpd.det_pos.ne'.isUnit H).const_mul (d' : ℝ)⁻¹
  have htr0 : (H * H).trace = 0 := by
    have hd0 := hlocal.hasDerivAt_eq_zero (hderiv_obj.sub hderiv_det)
    rwa [← Matrix.trace_sub, ← Matrix.sub_mul] at hd0
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp <| by
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hHsymm])
end LogDetMinimizer
end Cslib.Matrix
