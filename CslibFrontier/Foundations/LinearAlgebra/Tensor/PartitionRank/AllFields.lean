/-
Copyright (c) 2026 Samuel Schlesinger, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.PartitionRank.Basic
public import CslibFrontier.Init
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.FieldTheory.Finite.Extension
import CslibFrontier.Foundations.LinearAlgebra.Tensor.PartitionRank.LargeField
import CslibFrontier.Foundations.LinearAlgebra.Tensor.PartitionRank.Subadditivity
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partition-rank vs. analytic-rank bounds over all finite fields

This module generalizes finite-field base change from `ZMod 2` to every finite field `F` via
`GaloisField` extensions, obtaining two results for arbitrary-order multilinear forms
`T : (∀ k : Fin d, V k) →ₘₗ[F] F` (`d ≥ 2`):

1. **Unconditional all-finite-fields polylogarithmic bound
   (`hasPartitionRank_moshkovitzZhuPolylogBound`)**:
   combining Lovett's all-fields analytic-rank subadditivity
   (`Cslib.Tensor.card_sliceZeroFinset_mul_le`) with base change from the large-field linear theorem
   (`Cslib.Tensor.hasPartitionRank_of_large_field`, [MoshkovitzZhu2022], arXiv:2211.05780v2,
   Theorem 1.6) gives `HasPartitionRank (moshkovitzZhuPolylogBound (Fintype.card F) d a) T`, of
   order `O_d(a · (log_{|F|}(a + 1) + 1) ^ (d - 1))` ([MoshkovitzZhu2022], Remark 1.1).
2. **Conditional first-power logarithmic step toward Theorem 2
   (`hasPartitionRank_linear_log_of_multTensorRank_le`)**:
   an intermediate step toward [MoshkovitzZhu2022], Theorem 2
   (`PR(T) ≤ O_d(AR(T) · L_F(AR(T)))`),
   showing unconditionally that a linear-rank (`R ≤ C · m`) pure-tensor decomposition of the
   `d`-fold multiplication form on a degree-`m` extension `E / F` implies
   `HasPartitionRank (m * ((2 ^ (d - 1) - 1) * (C * a))) T` with
   `m = O_d(log_{|F|}(C * a + 2) + 1)`.
   Removing the `R ≤ C · m` multiplication-rank hypothesis unconditionally requires the
   Chudnovsky–Chudnovsky / García–Stichtenoth function-field bound (`R_d(m, q) ≤ C_d · m`)
   via Riemann–Roch and Hasse–Weil, which remains open (see #15021).

## Main definitions

* `Cslib.Tensor.moshkovitzZhuPolylogBound`: explicit monotone bound of order
  `O_d(a · (log_q(a + 1) + 1) ^ (d - 1))` for `d`-linear forms over a field of cardinality `q`.

## Main results

* `Cslib.Tensor.monotone_moshkovitzZhuPolylogBound`: monotonicity of
  `moshkovitzZhuPolylogBound q d`.
* `Cslib.Tensor.hasPartitionRank_moshkovitzZhuPolylogBound`: unconditional all-finite-fields
  partition-rank bound of order `O_d(a · (log_{|F|}(a + 1) + 1) ^ (d - 1))` for all `d ≥ 2`
  (after [MoshkovitzZhu2022], arXiv:2211.05780v2, Remark 1.1).
* `Cslib.Tensor.analyticRank_extendTensor_le_of_multTensorRank_le`,
  `Cslib.Tensor.hasPartitionRank_linear_log_of_multTensorRank_le`: intermediate conditional steps
  toward [MoshkovitzZhu2022], Theorem 2, conditioned on a `d`-fold multiplication-tensor rank
  decomposition over a degree-`m` extension `E / F`.

## References

* [Lovett2019], Theorem 1.5 (subadditivity of analytic rank).
* [MoshkovitzZhu2022], arXiv:2211.05780v2, Theorem 1.6, Remark 1.1, and Theorem 2.
-/

public section

namespace Cslib.Tensor

open scoped BigOperators

/-- Explicit monotone polylogarithmic partition-rank bound of order
`O_d(a · (log_q(a + 1) + 1) ^ (d - 1))` for `d`-linear forms over a finite field of size `q`
(arising from base change on [MoshkovitzZhu2022], arXiv:2211.05780v2, Theorem 1.6 and
Remark 1.1). -/
@[expose] def moshkovitzZhuPolylogBound (q d a : ℕ) : ℕ :=
  if a = 0 then 0
  else if d ≤ 2 then a
  else
    let k := d - 2
    let L := Nat.log q a
    let s := Nat.log q (L + 1) + 3 * k + 3
    let m := k * L + k ^ 2 * s + 2 * d - 2
    (2 ^ (d - 1) - 1) * a * m ^ (d - 1)

/-! ### Finite-field base change via `GaloisField` extensions (private internal machinery) -/

section BaseChange

/-- Lovett subadditivity for sums of coordinate multilinear forms (`∑ i ∈ s, T i`). -/
private lemma card_sliceZeroFinset_sum_ge {F ι : Type*} [Field F] [Fintype F]
    {d N : ℕ} (j : Fin d) {a : ℕ} (s : Finset ι)
    (T : ι → (Fin d → Fin N → F) →ₘₗ[F] F)
    (hark : ∀ i ∈ s,
      ∏ _k : {k : Fin d // k ≠ j}, Fintype.card F ^ N ≤
        Fintype.card F ^ a * (sliceZeroFinset j (T i)).card) :
    ∏ _k : {k : Fin d // k ≠ j}, Fintype.card F ^ N ≤
      Fintype.card F ^ (s.card * a) * (sliceZeroFinset j (∑ i ∈ s, T i)).card := by
  classical
  set q := Fintype.card F
  set M := ∏ _k : {k : Fin d // k ≠ j}, q ^ N
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, zero_mul, pow_zero, one_mul, Finset.sum_empty]
    have huniv : sliceZeroFinset j (0 : (Fin d → Fin N → F) →ₘₗ[F] F) = Finset.univ := by
      ext y
      simp only [mem_sliceZeroFinset_iff, zero_apply, implies_true, Finset.mem_univ]
    rw [huniv, Finset.card_univ, Fintype.card_pi]
    simp only [M, q, Fintype.card_fun, Fintype.card_fin, le_rfl]
  | @insert i₀ s' hi₀ ih =>
    have h0 := hark i₀ (Finset.mem_insert_self i₀ s')
    have hs' := ih fun i hi => hark i (Finset.mem_insert_of_mem hi)
    have hsub := card_sliceZeroFinset_mul_le j (T i₀) (∑ i ∈ s', T i)
    simp only [Fintype.card_fun, Fintype.card_fin] at hsub
    have hMpos : 0 < M := Nat.pos_of_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun _ _ => (pow_pos (Fintype.card_pos (α := F)) N).ne')
    refine Nat.le_of_mul_le_mul_left ?_ hMpos
    rw [Finset.sum_insert hi₀, Finset.card_insert_of_notMem hi₀]
    calc M * M
        ≤ (q ^ a * (sliceZeroFinset j (T i₀)).card) *
            (q ^ (s'.card * a) * (sliceZeroFinset j (∑ i ∈ s', T i)).card) :=
          Nat.mul_le_mul h0 hs'
      _ = q ^ ((s'.card + 1) * a) *
            ((sliceZeroFinset j (T i₀)).card * (sliceZeroFinset j (∑ i ∈ s', T i)).card) := by
          rw [Nat.add_mul, one_mul, pow_add]
          ring
      _ ≤ q ^ ((s'.card + 1) * a) *
            (M * (sliceZeroFinset j (T i₀ + ∑ i ∈ s', T i)).card) :=
          Nat.mul_le_mul_left _ hsub
      _ = M * (q ^ ((s'.card + 1) * a) *
            (sliceZeroFinset j (T i₀ + ∑ i ∈ s', T i)).card) := by ring

/-- `F`-linear equivalence identifying `(Fin (m * N) → F)` with `(Fin N → E)` via basis `ω`. -/
private noncomputable def basisVecEquiv {F E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    (ω : Module.Basis (Fin m) F E) (N : ℕ) : (Fin (m * N) → F) ≃ₗ[F] (Fin N → E) where
  toFun v i := ∑ u : Fin m, v (finProdFinEquiv (u, i)) • ω u
  invFun v p := ω.repr (v (finProdFinEquiv.symm p).2) (finProdFinEquiv.symm p).1
  map_add' v₁ v₂ := funext fun i => by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := funext fun i => by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  left_inv v := funext fun p => by
    change ω.coord (finProdFinEquiv.symm p).1
      (∑ u : Fin m, v (finProdFinEquiv (u, (finProdFinEquiv.symm p).2)) • ω u) = v p
    rw [map_sum]
    simp only [LinearMap.map_smul, Module.Basis.coord_apply, ω.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv v := funext fun i => by
    simp only [Equiv.symm_apply_apply]
    exact ω.sum_repr (v i)

/-- Pullback of `π ∘ (extendTensor T)` along `basisVecEquiv ω N` as an `F`-multilinear form. -/
private noncomputable def liftedTraceForm {F E : Type*} [Field F] [Field E] [Algebra F E]
    {d N m : ℕ} (ω : Module.Basis (Fin m) F E) (π : E →ₗ[F] F)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) : (Fin d → Fin (m * N) → F) →ₘₗ[F] F :=
  π.compMultilinearMap (((extendTensor (R := E) T).restrictScalars F).compLinearMap
    fun _ => (basisVecEquiv ω N).toLinearMap)

/-- Slice-zero cardinality equality between `extendTensor T` and `liftedTraceForm ω π T` when
`π ≠ 0`. -/
private lemma analyticRank_lift_card_eq {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {d N m : ℕ} (ω : Module.Basis (Fin m) F E) (π : E →ₗ[F] F)
    (hπ : π ≠ 0) (T : (Fin d → Fin N → F) →ₘₗ[F] F) (j : Fin d) :
    (sliceZeroFinset j (extendTensor (R := E) T)).card =
      (sliceZeroFinset j (liftedTraceForm ω π T)).card := by
  classical
  let eSlice : (∀ _ : {k : Fin d // k ≠ j}, Fin N → E) ≃
      (∀ _ : {k : Fin d // k ≠ j}, Fin (m * N) → F) :=
    Equiv.piCongrRight fun _ => (basisVecEquiv ω N).symm.toEquiv
  have harg : ∀ v y, (fun k => basisVecEquiv ω N
        ((Equiv.piSplitAt j (fun _ => Fin (m * N) → F)).symm (v, y) k)) =
      (Equiv.piSplitAt j (fun _ => Fin N → E)).symm (basisVecEquiv ω N v, eSlice.symm y) :=
    fun v y => funext fun k => by
      by_cases hk : k = j
      · subst hk
        simp only [Equiv.piSplitAt_symm_apply, ↓reduceDIte]
      · simp only [Equiv.piSplitAt_symm_apply, hk, ↓reduceDIte]
        rfl
  refine Finset.card_bij (fun y _ => eSlice y) (fun y hy => ?_)
    (fun _ _ _ _ h => eSlice.injective h) (fun y' hy' => ?_)
  · rw [mem_sliceZeroFinset_iff] at hy ⊢
    intro v'
    simp only [liftedTraceForm, LinearMap.compMultilinearMap_apply,
      MultilinearMap.compLinearMap_apply, MultilinearMap.coe_restrictScalars,
      LinearEquiv.coe_toLinearMap, harg, eSlice.symm_apply_apply, hy (basisVecEquiv ω N v'),
      map_zero]
  · obtain ⟨c, hc⟩ : ∃ c : E, π c ≠ 0 := by
      by_contra! hall
      exact hπ (LinearMap.ext hall)
    refine ⟨eSlice.symm y', ?_, eSlice.apply_symm_apply y'⟩
    rw [mem_sliceZeroFinset_iff] at hy' ⊢
    intro v
    by_contra hne
    set γ : E := extendTensor (R := E) T
      ((Equiv.piSplitAt j (fun _ => Fin N → E)).symm (v, eSlice.symm y'))
    have hupd (w : Fin N → E) :
        Function.update
            ((Equiv.piSplitAt j (fun _ => Fin N → E)).symm (0, eSlice.symm y')) j w =
          (Equiv.piSplitAt j (fun _ => Fin N → E)).symm (w, eSlice.symm y') := by
      ext k
      by_cases hk : k = j <;> simp [Equiv.piSplitAt_symm_apply, hk]
    have hγ_inv : extendTensor (R := E) T
        ((Equiv.piSplitAt j (fun _ => Fin N → E)).symm
          ((c * γ⁻¹) • v, eSlice.symm y')) = c := by
      rw [← hupd ((c * γ⁻¹) • v), (extendTensor (R := E) T).map_update_smul, hupd v,
        RingHom.id_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    have h0 := hy' ((basisVecEquiv ω N).symm ((c * γ⁻¹) • v))
    simp only [liftedTraceForm, LinearMap.compMultilinearMap_apply,
      MultilinearMap.compLinearMap_apply, MultilinearMap.coe_restrictScalars,
      LinearEquiv.coe_toLinearMap, harg, LinearEquiv.apply_symm_apply, hγ_inv] at h0
    exact hc h0

private lemma linearMap_surjective_of_ne_zero {F E : Type*} [Field F]
    [AddCommGroup E] [Module F E] {φ : E →ₗ[F] F} (hφ : φ ≠ 0) :
    Function.Surjective φ := by
  obtain ⟨e, he⟩ : ∃ e : E, φ e ≠ 0 := by
    by_contra! hall
    exact hφ (LinearMap.ext hall)
  intro c
  refine ⟨(c * (φ e)⁻¹) • e, ?_⟩
  rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ he, mul_one]

private noncomputable def multProj {F E : Type*} [Field F] [Field E] [Algebra F E]
    {N m : ℕ} (ω : Module.Basis (Fin m) F E) (φ : E →ₗ[F] F) :
    (Fin (m * N) → F) →ₗ[F] (Fin N → F) where
  toFun v idx := φ (basisVecEquiv ω N v idx)
  map_add' v₁ v₂ := funext fun idx => by simp only [map_add, Pi.add_apply]
  map_smul' c v := funext fun idx => by simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

private lemma multProj_surjective {F E : Type*} [Field F] [Field E] [Algebra F E]
    {N m : ℕ} (ω : Module.Basis (Fin m) F E) {φ : E →ₗ[F] F} (hφ : φ ≠ 0) :
    Function.Surjective (multProj (N := N) ω φ) := fun w => by
  have hsurj := linearMap_surjective_of_ne_zero hφ
  let e : Fin N → E := fun idx => (hsurj (w idx)).choose
  refine ⟨(basisVecEquiv ω N).symm e, funext fun idx => ?_⟩
  simp only [multProj, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
  exact (hsurj (w idx)).choose_spec

private lemma liftedTraceForm_eq_sum_of_multDecomp {F E : Type*} [Field F] [Field E] [Algebra F E]
    {d N m R : ℕ} (ω : Module.Basis (Fin m) F E) (π : E →ₗ[F] F)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (φ : Fin R → Fin d → E →ₗ[F] F)
    (hmult : ∀ x : Fin d → E,
      π (∏ k : Fin d, x k) = ∑ i : Fin R, ∏ k : Fin d, φ i k (x k)) :
    liftedTraceForm ω π T =
      ∑ i : Fin R, T.compLinearMap (fun k => multProj ω (φ i k)) := by
  ext X
  simp only [liftedTraceForm, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.coe_restrictScalars,
    LinearEquiv.coe_toLinearMap, sum_apply, extendTensor_apply, map_sum]
  have hterm : ∀ idx : Fin d → Fin N,
      π (algebraMap F E (T fun k => Pi.single (idx k) 1) *
          ∏ k : Fin d, basisVecEquiv ω N (X k) (idx k)) =
        ∑ i : Fin R, (T fun k => Pi.single (idx k) 1) *
          ∏ k : Fin d, multProj ω (φ i k) (X k) (idx k) := fun idx => by
    rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, hmult, Finset.mul_sum]
    rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = T (fun k => multProj ω (φ i k) (X k))
  rw [← extendTensor_self T, extendTensor_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]

/-- **Intermediate step toward Moshkovitz–Zhu Theorem 2 (not the unconditional endpoint)**:
if `π : E →ₗ[F] F` (`π ≠ 0`) composes with `d`-fold multiplication on a finite extension
`E / F` to a sum of `R` pure `F`-linear products, then by Lovett's analytic-rank subadditivity
(`card_sliceZeroFinset_mul_le`), any `d`-linear form `T : (Fin d → Fin N → F) →ₘₗ[F] F`
with `Fintype.card F ^ a * (sliceZeroFinset j T).card ≥ ∏ k ≠ j, Fintype.card (Fin N → F)`
satisfies
`Fintype.card F ^ (R * a) * (sliceZeroFinset j (extendTensor (R := E) T)).card ≥
∏ k ≠ j, Fintype.card (Fin N → E)`. Leaves unconditional Theorem 2 open pending
`R_d(m, q) ≤ C_d · m` (tracked in #15021). -/
theorem analyticRank_extendTensor_le_of_multTensorRank_le {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {d N a R : ℕ} (T : (Fin d → Fin N → F) →ₘₗ[F] F)
    (j : Fin d)
    (hark : Fintype.card F ^ a * (sliceZeroFinset j T).card ≥
      ∏ _k : {k : Fin d // k ≠ j}, Fintype.card F ^ N)
    (π : E →ₗ[F] F) (hπ : π ≠ 0) (φ : Fin R → Fin d → E →ₗ[F] F)
    (hmult : ∀ x : Fin d → E,
      π (∏ k : Fin d, x k) = ∑ i : Fin R, ∏ k : Fin d, φ i k (x k)) :
    Fintype.card F ^ (R * a) * (sliceZeroFinset j (extendTensor (R := E) T)).card ≥
      ∏ _k : {k : Fin d // k ≠ j}, Fintype.card (Fin N → E) := by
  classical
  let m := Module.finrank F E
  have hcardE : Fintype.card E = Fintype.card F ^ m :=
    Module.card_eq_pow_finrank (K := F) (V := E)
  let ω : Module.Basis (Fin m) F E := Module.finBasis F E
  let s : Finset (Fin R) := Finset.univ.filter fun i : Fin R => ∀ k ≠ j, φ i k ≠ 0
  have hlifted : liftedTraceForm ω π T =
      ∑ i ∈ s, T.compLinearMap (fun k => multProj ω (φ i k)) := by
    rw [liftedTraceForm_eq_sum_of_multDecomp ω π T φ hmult,
      ← Finset.sum_subset (Finset.subset_univ s)]
    intro i _ his
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at his
    obtain ⟨k, _, hφk⟩ := his
    ext X
    simp only [MultilinearMap.compLinearMap_apply, zero_apply]
    have hzero : multProj ω (φ i k) (X k) = 0 := funext fun _ => by
      simp only [multProj, LinearMap.coe_mk, AddHom.coe_mk, hφk, LinearMap.zero_apply,
        Pi.zero_apply]
    exact T.map_coord_zero k hzero
  have hlov := card_sliceZeroFinset_sum_ge j s
    (fun i => T.compLinearMap (fun k => multProj ω (φ i k)))
    (fun i hi => by
      have hne : ∀ k ≠ j, φ i k ≠ 0 := (Finset.mem_filter.mp hi).2
      simpa only [Fintype.card_fun, Fintype.card_fin] using
        prod_card_le_mul_card_sliceZeroFinset_compLinearMap j T
          (fun k => multProj ω (φ i k))
          (fun k hk => multProj_surjective ω (hne k hk))
          (by simpa only [Fintype.card_fun, Fintype.card_fin] using hark))
  rw [← hlifted, ← analyticRank_lift_card_eq ω π hπ T j] at hlov
  have hprod_eq : (∏ _k : {k : Fin d // k ≠ j}, Fintype.card (Fin N → E)) =
      ∏ _k : {k : Fin d // k ≠ j}, Fintype.card F ^ (m * N) :=
    Finset.prod_congr rfl fun _ _ => by rw [Fintype.card_fun, Fintype.card_fin, hcardE, ← pow_mul]
  have hpow : Fintype.card F ^ (s.card * a) ≤ Fintype.card F ^ (R * a) := by
    have hsc : s.card ≤ R := (Finset.card_le_univ s).trans_eq (Fintype.card_fin R)
    exact Nat.pow_le_pow_right (Fintype.card_pos (α := F)) (Nat.mul_le_mul_right a hsc)
  rw [hprod_eq]
  exact hlov.trans (Nat.mul_le_mul_right _ hpow)

/-- Coordinate-basis multilinear decomposition of `π (∏ k, x k)` of rank `m ^ (d - 1)` obtained
by expanding every coordinate `k ≠ j₀` in `ω` and absorbing into mode `j₀`. -/
private lemma exists_multDecomp_of_basis {F E : Type*} [Field F] [Field E] [Algebra F E]
    {d m : ℕ} (ω : Module.Basis (Fin m) F E) (π : E →ₗ[F] F) (j₀ : Fin d) :
    ∃ φ : Fin (m ^ (d - 1)) → Fin d → E →ₗ[F] F,
      ∀ x : Fin d → E,
        π (∏ k : Fin d, x k) = ∑ i : Fin (m ^ (d - 1)), ∏ k : Fin d, φ i k (x k) := by
  classical
  have hcard : Fintype.card ({k : Fin d // k ≠ j₀} → Fin m) = m ^ (d - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
  let e : ({k : Fin d // k ≠ j₀} → Fin m) ≃ Fin (m ^ (d - 1)) :=
    Fintype.equivFinOfCardEq hcard
  let φ : Fin (m ^ (d - 1)) → Fin d → E →ₗ[F] F := fun i k =>
    if hk : k = j₀ then
      π.comp (LinearMap.mulLeft F (∏ k' : {k' : Fin d // k' ≠ j₀}, ω (e.symm i k')))
    else ω.coord (e.symm i ⟨k, hk⟩)
  refine ⟨φ, fun x => ?_⟩
  have hprod : (∏ k : Fin d, x k) =
      ∑ α : {k : Fin d // k ≠ j₀} → Fin m,
        (∏ k' : {k' : Fin d // k' ≠ j₀}, ω.repr (x k'.val) (α k')) •
          ((∏ k' : {k' : Fin d // k' ≠ j₀}, ω (α k')) * x j₀) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne x j₀, mul_comm (x j₀)]
    have hexp : (∏ k' : {k' : Fin d // k' ≠ j₀}, x k'.val) =
        ∏ k' : {k' : Fin d // k' ≠ j₀}, ∑ u : Fin m, ω.repr (x k'.val) u • ω u :=
      Finset.prod_congr rfl fun k' _ => (ω.sum_repr (x k'.val)).symm
    rw [hexp, Fintype.prod_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp_rw [Algebra.smul_def]
    rw [Finset.prod_mul_distrib, map_prod]
    ring
  rw [hprod, map_sum, ← Fintype.sum_equiv e
    (fun α => π ((∏ k' : {k' : Fin d // k' ≠ j₀}, ω (α k')) * x j₀) *
      ∏ k' : {k' : Fin d // k' ≠ j₀}, ω.repr (x k'.val) (α k'))
    _ (fun α => by
      rw [Fintype.prod_eq_mul_prod_subtype_ne (fun k => φ (e α) k (x k)) j₀]
      congr 1
      · simp only [φ, ↓reduceDIte, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          Equiv.symm_apply_apply]
      · exact Finset.prod_congr rfl fun k' _ => by
          simp only [φ, k'.property, ↓reduceDIte, Module.Basis.coord_apply,
            Equiv.symm_apply_apply])]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul, mul_comm]

/-- Descent of partition rank: a rank-`r` partition decomposition of `extendTensor T` over a
degree-`m` extension `E / F` induces a rank-`(m * r)` decomposition of `T` over `F`. -/
private lemma hasPartitionRank_descent_extension {F E : Type*} [Field F] [Field E] [Algebra F E]
    {d N m r : ℕ} (ω : Module.Basis (Fin m) F E) (i₀ : Fin m) (hω1 : ω i₀ = 1)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F)
    (hprk : HasPartitionRank r (extendTensor (R := E) T)) :
    HasPartitionRank (m * r) T := by
  classical
  let π : E →ₗ[F] F := ω.coord i₀
  have hπ1 : π 1 = 1 := by
    simp only [π, Module.Basis.coord_apply, ← hω1, ω.repr_self, Finsupp.single_eq_same]
  have hπ_alg : ∀ c : F, π (algebraMap F E c) = c := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul, hπ1, smul_eq_mul, mul_one]
  let emb : (Fin N → F) →ₗ[F] (Fin N → E) :=
    { toFun := fun v i => algebraMap F E (v i)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun c v => funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, Algebra.smul_def] }
  rcases hprk with ⟨k, hk, I, A, B, hI, heq⟩
  let e : Fin k × Fin m ≃ Fin (k * m) := finProdFinEquiv
  refine ⟨k * m, by rw [mul_comm k m]; exact Nat.mul_le_mul_left m hk,
    fun p => I (e.symm p).1,
    fun p => (ω.coord (e.symm p).2).compMultilinearMap
      (((A (e.symm p).1).restrictScalars F).compLinearMap fun _ => emb),
    fun p => (π.comp (LinearMap.mulLeft F (ω (e.symm p).2))).compMultilinearMap
      (((B (e.symm p).1).restrictScalars F).compLinearMap fun _ => emb),
    fun p => hI (e.symm p).1, fun x => ?_⟩
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.coe_restrictScalars, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Module.Basis.coord_apply]
  rw [← Fintype.sum_equiv e (fun q : Fin k × Fin m =>
      ω.repr (A q.1 (fun j => emb (x j.val))) q.2 *
        π (ω q.2 * B q.1 (fun j => emb (x j.val)))) _
      (fun q => by rw [Equiv.symm_apply_apply]),
    Fintype.sum_prod_type]
  have hinner : ∀ i : Fin k,
      ∑ u : Fin m, ω.repr (A i (fun j => emb (x j.val))) u *
          π (ω u * B i (fun j => emb (x j.val))) =
        π (A i (fun j => emb (x j.val)) * B i (fun j => emb (x j.val))) := fun i => by
    conv_rhs => rw [← ω.sum_repr (A i (fun j => emb (x j.val))), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_mul_assoc, LinearMap.map_smul, smul_eq_mul]
  simp_rw [hinner]
  rw [← map_sum, ← heq (fun k => emb (x k))]
  change T x = π (extendTensor (R := E) T (fun k i => Algebra.ofId F E (x k i)))
  rw [← extendTensor_map T (Algebra.ofId F E) x, extendTensor_self, Algebra.ofId_apply, hπ_alg]

private lemma exists_basis_with_one (F E : Type*) [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {m : ℕ} (hcardE : Fintype.card E = Fintype.card F ^ m) :
    ∃ (ω : Module.Basis (Fin m) F E) (i₀ : Fin m), ω i₀ = 1 := by
  classical
  have hfinFE : Module.finrank F E = m := by
    have hpow := Module.card_eq_pow_finrank (K := F) (V := E)
    rw [hcardE] at hpow
    exact (Nat.pow_right_injective (Fintype.one_lt_card (α := F)) hpow).symm
  have hli : LinearIndepOn F id ({(1 : E)} : Set E) := LinearIndepOn.singleton one_ne_zero
  let b0 := Module.Basis.extend hli
  let : Fintype ↥(hli.extend (Set.subset_univ _)) := Fintype.ofFinite _
  let eIdx : ↥(hli.extend (Set.subset_univ _)) ≃ Fin m :=
    Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis b0, hfinFE])
  let ω : Module.Basis (Fin m) F E := b0.reindex eIdx
  have h1mem : (1 : E) ∈ hli.extend (Set.subset_univ _) :=
    hli.subset_extend (Set.subset_univ _) (Set.mem_singleton 1)
  refine ⟨ω, eIdx ⟨1, h1mem⟩, ?_⟩
  simp only [ω, Module.Basis.reindex_apply, Equiv.symm_apply_apply, b0,
    Module.Basis.extend_apply_self]

/-- Reduction from arbitrary finite-dimensional `F`-vector spaces `V k` to uniform coordinate
spaces `Fin N → F` preserving mode-`j` slice-zero density and partition rank. -/
private lemma hasPartitionRank_of_finCoord {F : Type*} [Field F] [Fintype F] {d a r : ℕ}
    {V : Fin d → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)] [∀ k, Fintype (V k)]
    (T : (∀ k : Fin d, V k) →ₘₗ[F] F) (j : Fin d)
    (hark : Fintype.card F ^ a * (sliceZeroFinset j T).card ≥
      ∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val))
    (hcoord : ∀ {N : ℕ} (T' : (Fin d → Fin N → F) →ₘₗ[F] F),
      (Fintype.card F ^ a * (sliceZeroFinset j T').card ≥
        ∏ _k : {k : Fin d // k ≠ j}, Fintype.card F ^ N) → HasPartitionRank r T') :
    HasPartitionRank r T := by
  classical
  obtain ⟨N, proj, incl, hri⟩ := exists_fin_surjective_section (F := F) (V := V)
  let T' : (Fin d → Fin N → F) →ₘₗ[F] F := T.compLinearMap proj
  have hark' : Fintype.card F ^ a * (sliceZeroFinset j T').card ≥
      ∏ _k : {k : Fin d // k ≠ j}, Fintype.card F ^ N := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      prod_card_le_mul_card_sliceZeroFinset_compLinearMap j T proj
        (fun k _ => (hri k).surjective) hark
  have hcomp : T'.compLinearMap incl = T := by
    ext x
    simp only [T', MultilinearMap.compLinearMap_apply]
    exact congrArg T (funext fun k => hri k (x k))
  simpa only [hcomp] using (hcoord T' hark').compLinearMap incl

/-- Base-change partition-rank bound via a degree-`m` extension `E / F` exceeding
`prkFieldThreshold d (m ^ (d - 2) * a)`. -/
private lemma hasPartitionRank_of_ext {F : Type*} [Field F] [Fintype F] {d a m : ℕ}
    (hd : 3 ≤ d) (hm : 1 ≤ m)
    (hq : prkFieldThreshold d (m ^ (d - 2) * a) ≤ Fintype.card F ^ m)
    {V : Fin d → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)] [∀ k, Fintype (V k)]
    (T : (∀ k : Fin d, V k) →ₘₗ[F] F) (j : Fin d)
    (hark : Fintype.card F ^ a * (sliceZeroFinset j T).card ≥
      ∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val)) :
    HasPartitionRank ((2 ^ (d - 1) - 1) * a * m ^ (d - 1)) T := by
  refine hasPartitionRank_of_finCoord T j hark fun {N} T' hark' => ?_
  obtain ⟨E, _, _, _, hcardE⟩ := Cslib.exists_finField_extension F hm
  obtain ⟨ω, i₀, hω1⟩ := exists_basis_with_one F E hcardE
  let π : E →ₗ[F] F := ω.coord i₀
  have hπ1 : π 1 = 1 := by
    simp only [π, Module.Basis.coord_apply, ← hω1, ω.repr_self, Finsupp.single_eq_same]
  have hπ : π ≠ 0 := fun h => by
    rw [h, LinearMap.zero_apply] at hπ1
    exact zero_ne_one hπ1
  obtain ⟨φ, hmult⟩ := exists_multDecomp_of_basis ω π j
  have harkE := analyticRank_extendTensor_le_of_multTensorRank_le T' j hark' π hπ φ hmult
  have hpow : Fintype.card F ^ (m ^ (d - 1) * a) = Fintype.card E ^ (m ^ (d - 2) * a) := by
    rw [hcardE, ← pow_mul, ← mul_assoc, ← pow_succ', show (d - 2) + 1 = d - 1 by omega]
  rw [hpow] at harkE
  have hprkE := hasPartitionRank_of_large_field (by omega : 2 ≤ d)
    (by simpa only [hcardE] using hq) (extendTensor (R := E) T') j harkE
  have hdesc := hasPartitionRank_descent_extension ω i₀ hω1 T' hprkE
  have hr_eq : m * ((2 ^ (d - 1) - 1) * (m ^ (d - 2) * a)) =
      (2 ^ (d - 1) - 1) * a * m ^ (d - 1) := by
    rw [show m ^ (d - 1) = m * m ^ (d - 2) by
      rw [← pow_succ', show (d - 2) + 1 = d - 1 by omega]]
    ring
  rwa [hr_eq] at hdesc

end BaseChange

/-! ### Arithmetic thresholds, monotonicity, and all-fields bounds -/

section ArithmeticBoundsAndMain

private lemma poly_le_two_pow_three_mul (k : ℕ) :
    3 * k ^ 3 + 3 * k ^ 2 + 4 * k + 2 ≤ 2 ^ (3 * k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 3 * (k + 1) ^ 3 + 3 * (k + 1) ^ 2 + 4 * (k + 1) + 2 ≤
        8 * (3 * k ^ 3 + 3 * k ^ 2 + 4 * k + 2) := by nlinarith
    rw [show 3 * (k + 1) + 2 = 3 + (3 * k + 2) by omega, pow_add]
    nlinarith

private lemma sq_le_two_pow_three_mul (k : ℕ) : k ^ 2 ≤ 2 ^ (3 * k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : (k + 1) ^ 2 ≤ 4 * k ^ 2 + 4 := by nlinarith
    have h2 : 4 ≤ 4 * 2 ^ (3 * k) := Nat.le_mul_of_pos_right 4 Nat.one_le_two_pow
    rw [show 3 * (k + 1) = 3 + 3 * k by omega, pow_add, show 2 ^ 3 = 8 by norm_num]
    omega

private lemma geom_sum_le_two_mul_pow {A : ℕ} (hA : 1 ≤ A) :
    ∀ p : ℕ, ∑ j ∈ Finset.range (p + 1), (A + 1) ^ j ≤ 2 * (A + 1) ^ p
  | 0 => by
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
    omega
  | p + 1 => by
    rw [Finset.sum_range_succ, pow_succ']
    have ih := geom_sum_le_two_mul_pow hA p
    have hmul := Nat.mul_le_mul_right ((A + 1) ^ p) (by omega : 2 ≤ A + 1)
    omega

/-- Shared geometric-sum bound for the main summand inside `prkFieldThreshold d A` (`A ≥ 1`). -/
private lemma two_mul_prkThresholdTerm_le {d A : ℕ} (hd : 3 ≤ d) (hA : 1 ≤ A) :
    2 * ((A + 2) * (∑ j ∈ Finset.range (d - 2), (A + 1) ^ j) - (d - 2)) ≤
      4 * (A + 2) ^ (d - 2) := by
  have hmu : ∑ j ∈ Finset.range (d - 2), (A + 1) ^ j ≤ 2 * (A + 2) ^ (d - 2 - 1) := by
    rw [show d - 2 = (d - 2 - 1) + 1 by omega]
    exact (geom_sum_le_two_mul_pow hA (d - 2 - 1)).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) _))
  have h1 := Nat.mul_le_mul_left (A + 2) hmu
  have h2 : (A + 2) * (2 * (A + 2) ^ (d - 2 - 1)) = 2 * (A + 2) ^ (d - 2) := by
    rw [← mul_assoc, mul_comm (A + 2) 2, mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  omega

private lemma two_mul_sub_two_le_two_pow (d : ℕ) : 2 * d - 2 ≤ 2 ^ d := by
  cases d with
  | zero => norm_num
  | succ d =>
    have h : d ≤ 2 ^ d := (Nat.lt_two_pow_self (n := d)).le
    rw [pow_succ']
    omega

/-- Linear-in-`log_q A` extension degree bound on `prkFieldThreshold d A` (without `m ^ (d - 2)`
blowup). -/
private lemma prkFieldThreshold_le_pow_linear {q d A : ℕ} (hq2 : 2 ≤ q) (hd : 2 ≤ d) :
    prkFieldThreshold d A ≤ q ^ ((d - 2) * Nat.log q (A + 2) + d) := by
  by_cases hd2 : d ≤ 2
  · have hdeq : d = 2 := by omega
    subst hdeq
    simp only [prkFieldThreshold, le_rfl, ↓reduceIte, tsub_self, zero_mul, zero_add]
    have h4 : 4 ≤ q ^ 2 := by
      simpa only [show 2 ^ 2 = 4 by norm_num] using Nat.pow_le_pow_left hq2 2
    omega
  · have hd3 : 3 ≤ d := by omega
    set k := d - 2
    set L := Nat.log q (A + 2)
    set m := k * L + d
    simp only [prkFieldThreshold, hd2, ↓reduceIte]
    have hd_le_qm : 2 * d - 2 ≤ q ^ m :=
      (two_mul_sub_two_le_two_pow d).trans
        ((Nat.pow_le_pow_left hq2 d).trans (Nat.pow_le_pow_right (by omega) (by omega : d ≤ m)))
    refine max_le hd_le_qm ?_
    by_cases hA : A = 0
    · subst hA
      have hsum : ∑ _j ∈ Finset.range k, (0 + 1) ^ _j = k := by
        simp only [zero_add, one_pow, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      rw [hsum]
      refine (show 2 * ((0 + 2) * k - k) ≤ 2 * d - 2 from ?_).trans hd_le_qm
      dsimp only [k]
      omega
    · have hA1 : 1 ≤ A := by omega
      have h2delta := two_mul_prkThresholdTerm_le hd3 hA1
      have hA_lt : A + 2 < q ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) (A + 2)
      have h4 : 4 ≤ q ^ 2 := by
        simpa only [show 2 ^ 2 = 4 by norm_num] using Nat.pow_le_pow_left hq2 2
      calc 2 * ((A + 2) * (∑ j ∈ Finset.range (d - 2), (A + 1) ^ j) - (d - 2))
          ≤ 4 * (A + 2) ^ k := h2delta
        _ ≤ q ^ 2 * (q ^ (L + 1)) ^ k :=
            Nat.mul_le_mul h4 (Nat.pow_le_pow_left hA_lt.le k)
        _ = q ^ m := by
            rw [← pow_mul, ← pow_add]
            congr 1
            rw [mul_comm (L + 1), mul_add, mul_one]
            dsimp only [m, k]
            omega

/-- Degree bound `m ≤ q ^ s` balancing the `m ^ (d - 2)` analytic-rank lift against `q ^ m`. -/
private lemma extDeg_le_pow_s {q d a : ℕ} (hq2 : 2 ≤ q) (hd : 3 ≤ d) :
    let k := d - 2
    let L := Nat.log q a
    let s := Nat.log q (L + 1) + 3 * k + 3
    k * L + k ^ 2 * s + 2 * d - 2 ≤ q ^ s := by
  intro k L s
  set r := Nat.log q (L + 1)
  have hL_lt : L + 1 < q ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega) (L + 1)
  have hL_le : L ≤ q * q ^ r := by rw [pow_succ'] at hL_lt; omega
  have hr_le : r ≤ q ^ r :=
    (Nat.lt_two_pow_self (n := r)).le.trans (Nat.pow_le_pow_left hq2 r)
  have hk2 : k ^ 2 ≤ q ^ (3 * k) :=
    (sq_le_two_pow_three_mul k).trans (Nat.pow_le_pow_left hq2 (3 * k))
  have hk_le : k ≤ q ^ (3 * k) := (Nat.le_self_pow (by decide) k).trans hk2
  have hs_eq : q ^ s = q ^ (3 * k + 3) * q ^ r := by
    rw [← pow_add]; congr 1; dsimp only [s]; omega
  have h4 : 4 ≤ q ^ 2 := by
    simpa only [show 2 ^ 2 = 4 by norm_num] using Nat.pow_le_pow_left hq2 2
  have h8 : 8 ≤ q ^ 3 := by
    simpa only [show 2 ^ 3 = 8 by norm_num] using Nat.pow_le_pow_left hq2 3
  have h1 : 4 * (k * L) ≤ q ^ s := by
    have hmul : k * L ≤ q ^ (3 * k + 1) * q ^ r := by
      have h := Nat.mul_le_mul hk_le hL_le
      rwa [← mul_assoc, ← pow_succ] at h
    calc 4 * (k * L) ≤ q ^ 2 * (q ^ (3 * k + 1) * q ^ r) := Nat.mul_le_mul h4 hmul
      _ = q ^ s := by rw [hs_eq, ← mul_assoc, ← pow_add]; congr 2; omega
  have h2 : 8 * (k ^ 2 * r) ≤ q ^ s := by
    have hmul := Nat.mul_le_mul hk2 hr_le
    calc 8 * (k ^ 2 * r) ≤ q ^ 3 * (q ^ (3 * k) * q ^ r) := Nat.mul_le_mul h8 hmul
      _ = q ^ s := by rw [hs_eq, ← mul_assoc, ← pow_add]; congr 2; omega
  have h3 : 2 * (3 * k ^ 3 + 3 * k ^ 2 + 2 * k + 2) ≤ q ^ s := by
    have hpoly := (poly_le_two_pow_three_mul k).trans (Nat.pow_le_pow_left hq2 (3 * k + 2))
    have hqr : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
    calc 2 * (3 * k ^ 3 + 3 * k ^ 2 + 2 * k + 2) ≤ 2 * q ^ (3 * k + 2) := by omega
      _ ≤ q * q ^ (3 * k + 2) := Nat.mul_le_mul_right _ hq2
      _ = q ^ (3 * k + 3) := by rw [← pow_succ']
      _ ≤ q ^ (3 * k + 3) * q ^ r := Nat.le_mul_of_pos_right _ hqr
      _ = q ^ s := hs_eq.symm
  have hm_eq : k * L + k ^ 2 * s + 2 * d - 2 =
      k * L + k ^ 2 * r + (3 * k ^ 3 + 3 * k ^ 2 + 2 * k + 2) := by
    have hsub : k * L + k ^ 2 * (r + 3 * k + 3) + 2 * d - 2 =
        k * L + k ^ 2 * (r + 3 * k + 3) + (2 * k + 2) := by omega
    dsimp only [s]
    rw [hsub]
    ring
  rw [hm_eq]
  omega

/-- Polylogarithmic extension degree `m` suffices to reach
`prkFieldThreshold d (m ^ (d - 2) * a)`. -/
private lemma prkFieldThreshold_le_pow {q d a : ℕ} (hq2 : 2 ≤ q) (hd : 3 ≤ d) :
    let k := d - 2
    let L := Nat.log q a
    let s := Nat.log q (L + 1) + 3 * k + 3
    let m := k * L + k ^ 2 * s + 2 * d - 2
    1 ≤ m ∧ prkFieldThreshold d (m ^ k * a) ≤ q ^ m := by
  intro k L s m
  have hm2 : 2 ≤ m := by
    dsimp only [m, k]
    omega
  have hk0 : k ≠ 0 := by
    dsimp only [k]
    omega
  refine ⟨by omega, ?_⟩
  have hmk : 2 ≤ m ^ k := hm2.trans (Nat.le_self_pow hk0 m)
  have hA_le : m ^ k * a + 2 ≤ q ^ (k * s + L + 1) := by
    have ha_lt : a + 1 ≤ q ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) a
    calc m ^ k * a + 2
        ≤ m ^ k * (a + 1) := by
          rw [mul_add, mul_one]
          omega
      _ ≤ m ^ k * q ^ (L + 1) := Nat.mul_le_mul_left _ ha_lt
      _ ≤ (q ^ s) ^ k * q ^ (L + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (extDeg_le_pow_s hq2 hd) k)
      _ = q ^ (k * s + L + 1) := by
          rw [← pow_mul, mul_comm s k, ← pow_add, ← add_assoc]
  have hlog : Nat.log q (m ^ k * a + 2) ≤ Nat.log q (q ^ (k * s + L + 1)) :=
    Nat.log_mono_right hA_le
  rw [Nat.log_pow (by omega : 1 < q)] at hlog
  have hmul := Nat.mul_le_mul_left k hlog
  have hkd : k * (k * s + L + 1) + d = m := by
    have hsub : k * L + k ^ 2 * s + 2 * d - 2 = k * L + k ^ 2 * s + (k + d) := by
      dsimp only [k]
      omega
    dsimp only [m]
    rw [hsub]
    ring
  exact (prkFieldThreshold_le_pow_linear hq2 (by omega : 2 ≤ d)).trans
    (Nat.pow_le_pow_right (by omega) (by omega : k * Nat.log q (m ^ k * a + 2) + d ≤ m))

/-- Monotonicity of the all-finite-fields polylogarithmic partition-rank bound
`moshkovitzZhuPolylogBound q d`. -/
theorem monotone_moshkovitzZhuPolylogBound (q d : ℕ) :
    Monotone (moshkovitzZhuPolylogBound q d) := by
  intro a₁ a₂ hle
  by_cases ha1 : a₁ = 0
  · subst ha1
    simp only [moshkovitzZhuPolylogBound, ↓reduceIte, Nat.zero_le]
  · have ha2 : a₂ ≠ 0 := by omega
    simp only [moshkovitzZhuPolylogBound, ha1, ha2, ↓reduceIte]
    split_ifs with hd2
    · exact hle
    · have hL : Nat.log q a₁ ≤ Nat.log q a₂ := Nat.log_mono_right hle
      have hlogL : Nat.log q (Nat.log q a₁ + 1) ≤ Nat.log q (Nat.log q a₂ + 1) :=
        Nat.log_mono_right (Nat.add_le_add_right hL 1)
      have hm : (d - 2) * Nat.log q a₁ +
            (d - 2) ^ 2 * (Nat.log q (Nat.log q a₁ + 1) + 3 * (d - 2) + 3) + 2 * d - 2 ≤
          (d - 2) * Nat.log q a₂ +
            (d - 2) ^ 2 * (Nat.log q (Nat.log q a₂ + 1) + 3 * (d - 2) + 3) + 2 * d - 2 := by
        apply Nat.sub_le_sub_right
        apply Nat.add_le_add_right
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hL)
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right hlogL _) _))
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hle) (Nat.pow_le_pow_left hm _)

/-- Over every finite field `F`, any `d`-linear form `T : (∀ k : Fin d, V k) →ₘₗ[F] F`
(`d ≥ 2`) with analytic rank at most `a` (expressed via mode-`j` slice-zero density
`Fintype.card F ^ a * (sliceZeroFinset j T).card ≥ ∏ k ≠ j, Fintype.card (V k.val)`) has
partition rank at most `moshkovitzZhuPolylogBound (Fintype.card F) d a` (of order
`O_d(a · (log_{|F|}(a + 1) + 1) ^ (d - 1))`, proved after [MoshkovitzZhu2022], arXiv:2211.05780v2,
Remark 1.1 via base change from Theorem 1.6 and [Lovett2019], Theorem 1.5). -/
theorem hasPartitionRank_moshkovitzZhuPolylogBound {F : Type*} [Field F] [Fintype F]
    {d : ℕ} (hd : 2 ≤ d) {V : Fin d → Type*} [∀ k, AddCommGroup (V k)]
    [∀ k, Module F (V k)] [∀ k, Fintype (V k)] {a : ℕ}
    (T : (∀ k : Fin d, V k) →ₘₗ[F] F) (j : Fin d)
    (hark : Fintype.card F ^ a * (sliceZeroFinset j T).card ≥
      ∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val)) :
    HasPartitionRank (moshkovitzZhuPolylogBound (Fintype.card F) d a) T := by
  by_cases ha : a = 0
  · subst ha
    simpa only [moshkovitzZhuPolylogBound, ↓reduceIte] using
      hasPartitionRank_zero_of_sliceZero_ge j (by simpa only [pow_zero, one_mul] using hark)
  · by_cases hd2 : d ≤ 2
    · have hdeq : d = 2 := by omega
      subst hdeq
      simp only [moshkovitzZhuPolylogBound, ha, le_rfl, ↓reduceIte]
      exact hasPartitionRank_two_of_sliceZero T j hark
    · have hd3 : 3 ≤ d := by omega
      obtain ⟨hm1, hq⟩ :=
        prkFieldThreshold_le_pow (a := a) (Fintype.one_lt_card (α := F)) hd3
      simp only [moshkovitzZhuPolylogBound, ha, hd2, ↓reduceIte]
      exact hasPartitionRank_of_ext hd3 hm1 hq T j hark

end ArithmeticBoundsAndMain

/-! ### Intermediate conditional steps toward Moshkovitz–Zhu Theorem 2 -/

section ConditionalTheorem2

/-- **Intermediate step toward Moshkovitz–Zhu Theorem 2 (not the unconditional endpoint)**:
conditioned on a `d`-fold multiplication-tensor decomposition of rank `R ≤ C * m` over an
extension `E / F` of degree `m = (d - 2) * Nat.log (Fintype.card F) (C * a + 2) + d`, any
`d`-linear form `T : (∀ k : Fin d, V k) →ₘₗ[F] F` (`d ≥ 2`) with analytic rank at most `a`
satisfies the first-power logarithmic bound `HasPartitionRank (m * ((2 ^ (d - 1) - 1) * (C * a))) T`
(matching `O_d(a · L_F(a))` in [MoshkovitzZhu2022], arXiv:2211.05780v2, Theorem 2). Unconditional
Theorem 2 remains open pending the Chudnovsky–Chudnovsky / García–Stichtenoth bound
`R_d(m, q) ≤ C_d · m` via Riemann–Roch and Hasse–Weil (tracked in #15021). -/
theorem hasPartitionRank_linear_log_of_multTensorRank_le {F : Type*} [Field F] [Fintype F]
    {d : ℕ} (hd : 2 ≤ d) {V : Fin d → Type*} [∀ k, AddCommGroup (V k)]
    [∀ k, Module F (V k)] [∀ k, Fintype (V k)] {a C R : ℕ}
    (T : (∀ k : Fin d, V k) →ₘₗ[F] F) (j : Fin d)
    (hark : Fintype.card F ^ a * (sliceZeroFinset j T).card ≥
      ∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val))
    {E : Type*} [Field E] [Fintype E] [Algebra F E]
    (hcardE : Fintype.card E =
      Fintype.card F ^ ((d - 2) * Nat.log (Fintype.card F) (C * a + 2) + d))
    (π : E →ₗ[F] F) (hπ : π ≠ 0) (φ : Fin R → Fin d → E →ₗ[F] F)
    (hmult : ∀ x : Fin d → E,
      π (∏ k : Fin d, x k) = ∑ i : Fin R, ∏ k : Fin d, φ i k (x k))
    (hR : R ≤ C * ((d - 2) * Nat.log (Fintype.card F) (C * a + 2) + d)) :
    HasPartitionRank
      (((d - 2) * Nat.log (Fintype.card F) (C * a + 2) + d) * ((2 ^ (d - 1) - 1) * (C * a)))
      T := by
  classical
  set m := (d - 2) * Nat.log (Fintype.card F) (C * a + 2) + d
  refine hasPartitionRank_of_finCoord T j hark fun {N} T' hark' => ?_
  have harkE_R := analyticRank_extendTensor_le_of_multTensorRank_le T' j hark' π hπ φ hmult
  have hpowE : Fintype.card F ^ (R * a) ≤ Fintype.card E ^ (C * a) := by
    rw [hcardE, ← pow_mul]
    exact Nat.pow_le_pow_right (Fintype.card_pos (α := F))
      (calc R * a ≤ (C * m) * a := Nat.mul_le_mul_right a hR
        _ = m * (C * a) := by ring)
  have harkE : Fintype.card E ^ (C * a) * (sliceZeroFinset j (extendTensor (R := E) T')).card ≥
      ∏ _k : {k : Fin d // k ≠ j}, Fintype.card (Fin N → E) :=
    harkE_R.trans (Nat.mul_le_mul_right _ hpowE)
  have hq : prkFieldThreshold d (C * a) ≤ Fintype.card E := by
    rw [hcardE]
    exact prkFieldThreshold_le_pow_linear (Fintype.one_lt_card (α := F)) hd
  have hprkE := hasPartitionRank_of_large_field (by omega : 2 ≤ d) hq
    (extendTensor (R := E) T') j harkE
  obtain ⟨ω, i₀, hω1⟩ := exists_basis_with_one F E hcardE
  exact hasPartitionRank_descent_extension ω i₀ hω1 T' hprkE

end ConditionalTheorem2

/-! ### Non-vacuity witnesses over `ZMod 3` and `GaloisField` -/

/-- Shared rank-`1` slice-zero witness for `MultilinearMap.mkPiAlgebraFin F 3 F`. -/
private lemma mkPiAlgebraFin_three_ark (F : Type*) [Field F] [Fintype F] :
    Fintype.card F ^ 1 *
        (sliceZeroFinset 0 (MultilinearMap.mkPiAlgebraFin F 3 F)).card ≥
      ∏ _k : {k : Fin 3 // k ≠ 0}, Fintype.card F := by
  classical
  let T := MultilinearMap.mkPiAlgebraFin F 3 F
  let inj : F → {k : Fin 3 // k ≠ 0} → F := fun c k => if k.val = 1 then c else 0
  have hinj : Function.Injective inj := fun c₁ c₂ h => by
    have h1 := congr_fun h ⟨1, by decide⟩
    simpa only [inj, ↓reduceIte] using h1
  have hmem : ∀ c : F, inj c ∈ sliceZeroFinset 0 T := fun c => by
    rw [mem_sliceZeroFinset_iff]
    intro v
    change (List.ofFn (Equiv.piSplitAt 0 (fun _ : Fin 3 => F) |>.symm (v, inj c))).prod = 0
    have h2 : (Equiv.piSplitAt 0 (fun _ : Fin 3 => F)).symm (v, inj c) 2 = 0 := by
      simp only [Equiv.piSplitAt_symm_apply, show (2 : Fin 3) ≠ 0 by decide, ↓reduceDIte, inj]
      split_ifs with h
      · exact absurd h (by decide)
      · rfl
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, List.ofFn_succ,
      List.prod_cons, List.ofFn_zero, List.prod_nil]
    change _ * (_ * ((Equiv.piSplitAt 0 (fun _ : Fin 3 => F)).symm (v, inj c) 2 * 1)) = 0
    rw [h2, zero_mul, mul_zero, mul_zero]
  have hcard : Fintype.card F ≤ (sliceZeroFinset 0 T).card := by
    rw [← Finset.card_univ (α := F)]
    exact Finset.card_le_card_of_injOn inj (fun c _ => hmem c) fun c₁ _ c₂ _ h => hinj h
  have hprod : ∏ _k : {k : Fin 3 // k ≠ 0}, Fintype.card F = Fintype.card F ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique (α := {x : Fin 3 // x = 0})]
  rw [hprod, pow_one, sq]
  exact Nat.mul_le_mul_left _ hcard

private example :
    let T : (Fin 3 → ZMod 3) →ₘₗ[ZMod 3] ZMod 3 :=
      MultilinearMap.mkPiAlgebraFin (ZMod 3) 3 (ZMod 3)
    HasPartitionRank (moshkovitzZhuPolylogBound (Fintype.card (ZMod 3)) 3 1) T := by
  intro T
  exact hasPartitionRank_moshkovitzZhuPolylogBound (by decide : 2 ≤ 3) T 0
    (mkPiAlgebraFin_three_ark (ZMod 3))

private example :
    let T : (Fin 3 → ZMod 2) →ₘₗ[ZMod 2] ZMod 2 :=
      MultilinearMap.mkPiAlgebraFin (ZMod 2) 3 (ZMod 2)
    HasPartitionRank (5 * ((2 ^ (3 - 1) - 1) * (5 * 1))) T := by
  intro T
  have hlog : Nat.log (Fintype.card (ZMod 2)) (5 * 1 + 2) = 2 := by
    rw [ZMod.card]
    exact (Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)).mpr (by decide)
  have hm : (3 - 2) * Nat.log (Fintype.card (ZMod 2)) (5 * 1 + 2) + 3 = 5 := by
    rw [hlog]
  let E := GaloisField 2 5
  let : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = Fintype.card (ZMod 2) ^ 5 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 5 (by decide), ZMod.card]
  obtain ⟨ω, i₀, hω1⟩ := exists_basis_with_one (ZMod 2) E hcardE
  let π : E →ₗ[ZMod 2] ZMod 2 := ω.coord i₀
  have hπ1 : π 1 = 1 := by
    simp only [π, Module.Basis.coord_apply, ← hω1, ω.repr_self, Finsupp.single_eq_same]
  have hπ : π ≠ 0 := fun h => by
    rw [h, LinearMap.zero_apply] at hπ1
    exact zero_ne_one hπ1
  obtain ⟨φ, hmult⟩ := exists_multDecomp_of_basis ω π (0 : Fin 3)
  have hR : 5 ^ (3 - 1) ≤ 5 * ((3 - 2) * Nat.log (Fintype.card (ZMod 2)) (5 * 1 + 2) + 3) := by
    rw [hm]
    decide
  simpa only [hm] using
    hasPartitionRank_linear_log_of_multTensorRank_le (a := 1) (C := 5)
      (by decide : 2 ≤ 3) T 0 (mkPiAlgebraFin_three_ark (ZMod 2))
      (by simpa only [hm] using hcardE) π hπ φ hmult hR

end Cslib.Tensor

end
