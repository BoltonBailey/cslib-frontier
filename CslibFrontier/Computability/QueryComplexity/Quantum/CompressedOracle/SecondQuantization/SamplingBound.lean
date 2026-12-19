/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.SecondQuantization.ProgressBound
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.SecondQuantization.Purification
import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Post-Query Quasi-Evenness and Bosonic Sampling Upper Bound

This module completes the Layer-A second-quantization compressed-oracle engine (`#18368`, Slice 1),
formalizing intermediate steps after Sections 7 and 11 of
[Bostanci, Haferkamp, Nirkhe, and Zhandry][BostanciHaferkampNirkheZhandry2026]: lifting
single-Kraus quasi-evenness preservation (`ProgressBound.lean`) to the purified bosonic oracle,
bounding post-query overlap outside `QEC_{(r, o)}`, and combining `expected_succ_prob_eq_norm_sq`
and `normBound_qec_succProj` into `expected_sample_distinct_prob_le`.

This module is an intermediate Slice-1 deliverable of `#18368` (pending the Slice-2 classical-oracle
`QMA ≠ QCMA` separation and the follow-up `CslibFrontierResults` registry PR). Compared to
[BostanciHaferkampNirkheZhandry2026], Theorem 7.1, the bound uses a `2^((n + 2) * T)` path union
bound in the condensate-radius hypotheses `hr`/`hR`, allows arbitrary contraction step operators
`stepU` (`NormBound (stepU t) 1`), and folds any pre-query unitary `U₀` into the initial state `ψ₀`.

## Main results

* `Cslib.Quantum.CompressedOracle.SecondQuantization.expected_sample_distinct_prob_le`:
  intermediate step (after [BostanciHaferkampNirkheZhandry2026], Theorem 7.1) upper-bounding the
  expected probability over `(S, U) ~ Strong` that a `T`-query quantum algorithm outputs `v`
  distinct elements of `S`.

## References

* [J. Bostanci, J. Haferkamp, C. Nirkhe, and M. Zhandry, *Separating QMA from QCMA with a
  Classical Oracle*][BostanciHaferkampNirkheZhandry2026], Sections 7 and 11
-/

public section

namespace Cslib.Quantum.CompressedOracle.SecondQuantization

open Matrix Finset Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle
  Cslib.Quantum.CompressedOracle
open Cslib.ForMathlib.Matrix (continuousOn_spectrum_matrix)
open scoped BigOperators ComplexOrder Kronecker InnerProductSpace

/-! ### Pauli algebra on the table register and block-diagonal bosonic step bounds -/

section BosonStepBounds

private theorem one_sub_one_kronecker {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Matrix β β ℂ) :
    (1 : Matrix (α × β) (α × β) ℂ) - (1 : Matrix α α ℂ) ⊗ₖ A =
      (1 : Matrix α α ℂ) ⊗ₖ (1 - A) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases h : a₁ = a₂ <;> simp [Matrix.one_apply, kroneckerMap_apply, h]

private theorem tableOp_one {n : ℕ} (y : BitString n) :
    tableOp (W := fun _ : BitString n => Bool) y (1 : Matrix Bool Bool ℂ) = 1 := by
  rw [tableOp_eq_prodOp, Function.update_eq_self, prodOp_one]

private theorem tableOp_conjTranspose {n : ℕ} (y : BitString n) (M : Matrix Bool Bool ℂ) :
    (tableOp (W := fun _ : BitString n => Bool) y M)ᴴ =
      tableOp (W := fun _ : BitString n => Bool) y Mᴴ := by
  rw [tableOp_eq_prodOp, conjTranspose_prodOp, tableOp_eq_prodOp]
  congr 1
  funext z
  by_cases h : z = y
  · subst h; simp
  · simp [h]

private theorem bosonStepOp_sandwich_apply {n ℓ : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (op0 op1 : BitString n → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)
    (Q_L Q_R : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)
    (b₁ : Bool) (y₁ : BitString n) (w₁ : W) (a₂ : (Bool × BitString n) × W)
    (u₁ u₂ : BitString n → Bool) (s₁ s₂ : Sym (BitString n) ℓ) :
    (((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
          (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ Q_L) *
      bosonStepOp (W := W) op0 op1 *
      ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
          (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ Q_R))
        ((((b₁, y₁), w₁), u₁), s₁) ((a₂, u₂), s₂) =
      if ((b₁, y₁), w₁) = a₂ then
        if b₁ then
          (tableOp (W := fun _ : BitString n => Bool) y₁ pauliZ ⊗ₖ (Q_L * op0 y₁ * Q_R) +
            tableOp (W := fun _ : BitString n => Bool) y₁ pauliX ⊗ₖ (Q_L * op1 y₁ * Q_R))
            (u₁, s₁) (u₂, s₂)
        else
          ((1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ) ⊗ₖ (Q_L * Q_R))
            (u₁, s₁) (u₂, s₂)
      else 0 := by
  have hL (a : (Bool × BitString n) × W) (u : BitString n → Bool) (t₂ : Sym (BitString n) ℓ) :
      (((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
          (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ Q_L) *
        bosonStepOp (W := W) op0 op1) ((((b₁, y₁), w₁), u₁), s₁) ((a, u), t₂) =
      ∑ t₁ : Sym (BitString n) ℓ,
        Q_L s₁ t₁ * bosonStepOp (W := W) op0 op1 ((((b₁, y₁), w₁), u₁), t₁) ((a, u), t₂) := by
    rw [Matrix.mul_apply, sum_bosonPurified, Finset.sum_eq_single ((b₁, y₁), w₁)]
    · rw [Finset.sum_eq_single u₁]
      · refine Finset.sum_congr rfl fun t₁ _ => by simp [kroneckerMap_apply]
      · intro u' _ hu'
        exact Finset.sum_eq_zero fun _ _ => by simp [kroneckerMap_apply, hu'.symm]
      · simp
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [kroneckerMap_apply, ha'.symm]
    · simp
  rw [Matrix.mul_apply, sum_bosonPurified]
  simp_rw [hL]
  rw [Finset.sum_eq_single a₂]
  · rw [Finset.sum_eq_single u₂]
    · simp only [kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul, bosonStepOp,
        Matrix.of_apply, Matrix.add_apply]
      by_cases ha : ((b₁, y₁), w₁) = a₂
      · subst ha
        rw [ite_eq_left rfl]
        cases b₁
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hu : u₁ = u₂
          · subst hu
            simp only [true_and, ite_true, one_mul, mul_ite, mul_one, mul_zero, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun t₂ _ => ?_
            rw [Finset.sum_eq_single t₂]
            · simp
            · intro t₁ _ ht₁; simp [ht₁]
            · simp
          · simp [hu]
        · simp only [↓reduceIte, Matrix.mul_apply, Finset.sum_mul, mul_add, add_mul,
            Finset.sum_add_distrib]
          congr 1 <;>
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t₁ _ => by ring
      · rw [ite_eq_right ha]; exact Finset.sum_eq_zero fun _ _ => by simp [ha]
    · intro u' _ hu'; exact Finset.sum_eq_zero fun _ _ => by simp [kroneckerMap_apply, hu']
    · simp
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [kroneckerMap_apply, ha']
  · simp

private theorem normBound_bosonStepOp_block {n ℓ : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (op0 op1 : BitString n → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)
    (Q_L Q_R : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)
    {c : ℝ} (hc : 0 ≤ c)
    (hfalse : NormBound (Q_L * Q_R) c)
    (htrue : ∀ y : BitString n,
      NormBound (tableOp (W := fun _ : BitString n => Bool) y pauliZ ⊗ₖ (Q_L * op0 y * Q_R) +
        tableOp (W := fun _ : BitString n => Bool) y pauliX ⊗ₖ (Q_L * op1 y * Q_R)) c) :
    NormBound
      (((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ Q_L) *
        bosonStepOp (W := W) op0 op1 *
        ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ Q_R)) c := by
  set M := ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
        (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ Q_L) *
      bosonStepOp (W := W) op0 op1 *
      ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
        (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ Q_R)
  intro φ
  let slice (a : (Bool × BitString n) × W) :
      EuclideanSpace ℂ ((BitString n → Bool) × Sym (BitString n) ℓ) :=
    WithLp.toLp 2 fun us => φ.ofLp ((a, us.1), us.2)
  have hsq : ‖M.toEuclideanLin φ‖ ^ 2 ≤ (c * ‖φ‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_bosonPurified,
      sum_bosonPurified, Finset.mul_sum]
    refine Finset.sum_le_sum fun ⟨⟨b, y⟩, w⟩ _ => ?_
    let Ba : Matrix ((BitString n → Bool) × Sym (BitString n) ℓ)
        ((BitString n → Bool) × Sym (BitString n) ℓ) ℂ :=
      if b then
        tableOp (W := fun _ : BitString n => Bool) y pauliZ ⊗ₖ (Q_L * op0 y * Q_R) +
          tableOp (W := fun _ : BitString n => Bool) y pauliX ⊗ₖ (Q_L * op1 y * Q_R)
      else (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ) ⊗ₖ (Q_L * Q_R)
    have hBa : NormBound Ba c := by
      dsimp only [Ba]
      split_ifs
      · exact htrue y
      · exact hfalse.one_kronecker
    have hslice_eq (u : BitString n → Bool) (s : Sym (BitString n) ℓ) :
        (M.toEuclideanLin φ).ofLp ((((b, y), w), u), s) =
          (Ba.toEuclideanLin (slice ((b, y), w))).ofLp (u, s) := by
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
      rw [sum_bosonPurified, Finset.sum_eq_single ((b, y), w), Fintype.sum_prod_type]
      · refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun s' _ => ?_
        dsimp only [M]
        rw [bosonStepOp_sandwich_apply, ite_eq_left rfl]
        dsimp only [Ba, slice, WithLp.ofLp_toLp]
        cases b <;> rfl
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          dsimp only [M]
          rw [bosonStepOp_sandwich_apply, ite_eq_right ha'.symm, zero_mul]
      · simp
    have hnorm_a := hBa.norm_sq_le (slice ((b, y), w))
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type] at hnorm_a
    simpa only [hslice_eq, slice, WithLp.ofLp_toLp] using hnorm_a
  nlinarith [norm_nonneg (M.toEuclideanLin φ), mul_nonneg hc (norm_nonneg φ)]

private theorem normBound_sandwichedBosonOracle {n ℓ R r : ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] {κ : ℝ} (hκ : 0 ≤ κ) :
    NormBound (sandwichedBosonOracle n ℓ (W := W) κ R r) 1 := by
  have h1 := normBound_bosonStepOp_block (W := W)
    (sandwichedKrausOp n ℓ κ R r false) (sandwichedKrausOp n ℓ κ R r true) 1 1 zero_le_one
    (by rw [Matrix.mul_one]; intro φ; simp)
    (fun y => by
      set W_R := conProj n ℓ R * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ R
      have hWpsd : W_R.PosSemidef := by
        have h := (posSemidef_singleHop_sq n ℓ y).mul_mul_conjTranspose_same (conProj n ℓ R)
        rwa [(conProj_isHermitian n ℓ R).eq] at h
      set E0 := cfc (krausEigFn κ false) W_R
      set E1 := cfc (krausEigFn κ true) W_R
      have hE0_h : E0.IsHermitian := by
        rw [Matrix.IsHermitian, ← star_eq_conjTranspose,
          show E0 = cfc (krausEigFn κ false) W_R from rfl, ← cfc_star (krausEigFn κ false) W_R]
        rfl
      have hE1_h : E1.IsHermitian := by
        rw [Matrix.IsHermitian, ← star_eq_conjTranspose,
          show E1 = cfc (krausEigFn κ true) W_R from rfl, ← cfc_star (krausEigFn κ true) W_R]
        rfl
      have hcomm : E0 * E1 = E1 * E0 := by
        simp only [E0, E1, ← cfc_mul (krausEigFn κ false) (krausEigFn κ true) W_R
          (continuousOn_spectrum_matrix W_R _) (continuousOn_spectrum_matrix W_R _),
          ← cfc_mul (krausEigFn κ true) (krausEigFn κ false) W_R
          (continuousOn_spectrum_matrix W_R _) (continuousOn_spectrum_matrix W_R _)]
        exact cfc_congr fun x _ => mul_comm _ _
      have hsq_sum : E0 * E0 + E1 * E1 = 1 := by
        rw [← map_one (algebraMap ℝ (Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)),
          ← cfc_const (1 : ℝ) W_R (ha := hWpsd.isHermitian.isSelfAdjoint)]
        simp only [E0, E1, ← cfc_mul (krausEigFn κ false) (krausEigFn κ false) W_R
          (continuousOn_spectrum_matrix W_R _) (continuousOn_spectrum_matrix W_R _),
          ← cfc_mul (krausEigFn κ true) (krausEigFn κ true) W_R
          (continuousOn_spectrum_matrix W_R _) (continuousOn_spectrum_matrix W_R _)]
        rw [← cfc_add (f := fun x => krausEigFn κ false x * krausEigFn κ false x)
          (g := fun x => krausEigFn κ true x * krausEigFn κ true x) (a := W_R)
          (continuousOn_spectrum_matrix W_R _) (continuousOn_spectrum_matrix W_R _)]
        refine cfc_congr fun γ hγ => ?_
        have hγ_nn : 0 ≤ γ := by
          rw [hWpsd.isHermitian.spectrum_real_eq_range_eigenvalues] at hγ
          obtain ⟨i, rfl⟩ := hγ
          exact hWpsd.eigenvalues_nonneg i
        have hexp1 : Real.exp (-κ * γ) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hκ hγ_nn])
        simp only [krausEigFn]
        rw [Real.mul_self_sqrt (mul_nonneg (Real.exp_pos _).le (by linarith))]
        ring
      set Zy := tableOp (W := fun _ : BitString n => Bool) y pauliZ
      set Xy := tableOp (W := fun _ : BitString n => Bool) y pauliX
      have hZ_h : Zyᴴ = Zy := by
        simp only [Zy, tableOp_conjTranspose, pauliZ_isHermitian.eq]
      have hX_h : Xyᴴ = Xy := by
        simp only [Xy, tableOp_conjTranspose, pauliX_isHermitian.eq]
      have hZ2 : Zy * Zy = 1 := by
        simp only [Zy, tableOp_mul, pauliZ_mul_self, tableOp_one]
      have hX2 : Xy * Xy = 1 := by
        simp only [Xy, tableOp_mul, pauliX_mul_self, tableOp_one]
      have hZX : Zy * Xy + Xy * Zy = 0 := by
        simp only [Zy, Xy, tableOp_mul, pauliZ_mul_pauliX]
        ext u₁ u₂
        simp only [Matrix.add_apply, Matrix.zero_apply, tableOp_apply, Matrix.neg_apply]
        split_ifs <;> simp
      set U := Zy ⊗ₖ E0 + Xy ⊗ₖ E1
      have hU_mem : U ∈ unitaryGroup _ ℂ := by
        rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
        have hUh : Uᴴ = U := by
          simp only [U, conjTranspose_add, conjTranspose_kronecker, hZ_h, hX_h, hE0_h.eq, hE1_h.eq]
        rw [hUh]
        simp only [U, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hZ2, hX2, hcomm]
        have hmid : (Xy * Zy) ⊗ₖ (E1 * E0) + (Zy * Xy) ⊗ₖ (E1 * E0) = 0 := by
          rw [← Matrix.add_kronecker, add_comm, hZX, zero_kronecker]
        rw [add_assoc, ← add_assoc ((Xy * Zy) ⊗ₖ (E1 * E0)), hmid, zero_add,
          ← Matrix.kronecker_add, hsq_sum, one_kronecker_one]
      have hfac : Zy ⊗ₖ (1 * sandwichedKrausOp n ℓ κ R r false y * 1) +
            Xy ⊗ₖ (1 * sandwichedKrausOp n ℓ κ R r true y * 1) =
          ((1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ) ⊗ₖ conProj n ℓ r) * U *
            ((1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ) ⊗ₖ conProj n ℓ r) := by
        simp only [Matrix.one_mul, Matrix.mul_one, sandwichedKrausOp, U, Matrix.mul_add,
          Matrix.add_mul, ← Matrix.mul_kronecker_mul, E0, E1, W_R]
      rw [hfac]
      simpa only [one_mul, mul_one] using
        (((normBound_conProj n ℓ r).one_kronecker).mul (normBound_of_mem_unitaryGroup hU_mem)).mul
          ((normBound_conProj n ℓ r).one_kronecker))
  simpa only [one_kronecker_one, Matrix.one_mul, Matrix.mul_one,
    ← sandwichedBosonOracle_eq] using h1

private theorem normBound_qeGe_sandwichedBosonStep_qe {n ℓ R r o d : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W] (hℓ : 0 < ℓ) (hd : 1 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ)
    (hsmall : κ * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ) ≤ 1 / 2)
    (U : Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ) (hU : NormBound U 1) :
    NormBound
      (((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ qeGeProj n ℓ (o + d)) *
        (((U ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
            (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
          sandwichedBosonOracle n ℓ κ R r) *
        ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ qeProj n ℓ o))
      ((32 * qecStepRate κ R ℓ) ^ d) := by
  have hcomm : ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
          (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ qeGeProj n ℓ (o + d)) *
        ((U ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) =
      ((U ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
        (1 ⊗ₖ qeGeProj n ℓ (o + d)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, Matrix.one_mul]
  have hreassoc :
      ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ qeGeProj n ℓ (o + d)) *
        (((U ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
            (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
          sandwichedBosonOracle n ℓ κ R r) *
        (1 ⊗ₖ qeProj n ℓ o) =
      ((U ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
        ((1 ⊗ₖ qeGeProj n ℓ (o + d)) * sandwichedBosonOracle n ℓ κ R r * (1 ⊗ₖ qeProj n ℓ o)) := by
    rw [← Matrix.mul_assoc _ ((U ⊗ₖ 1) ⊗ₖ 1), hcomm]
    simp only [Matrix.mul_assoc]
  rw [hreassoc]
  have hU_lift : NormBound ((U ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
      (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) 1 :=
    (hU.kronecker_one).kronecker_one
  have hstep := normBound_bosonStepOp_block (W := W)
    (sandwichedKrausOp n ℓ κ R r false) (sandwichedKrausOp n ℓ κ R r true)
    (qeGeProj n ℓ (o + d)) (qeProj n ℓ o) (c := (32 * qecStepRate κ R ℓ) ^ d)
    (pow_nonneg (mul_nonneg (by norm_num) (qecStepRate_nonneg κ R ℓ)) d)
    (by
      rw [qeGeProj_mul_qeProj_eq_zero n ℓ (o₁ := o + d) (o₂ := o) (by omega)]
      exact normBound_zero (pow_nonneg (mul_nonneg (by norm_num) (qecStepRate_nonneg κ R ℓ)) d))
    (fun y => by
      have h0 := (normBound_tableOp_of_unitary y pauliZ_mem_unitaryGroup).kronecker
        (normBound_qeGe_sandwichedKrausOp_qe (r := r) (o := o) hℓ hd hκ hsmall false y)
      have h1 := (normBound_tableOp_of_unitary y pauliX_mem_unitaryGroup).kronecker
        (normBound_qeGe_sandwichedKrausOp_qe (r := r) (o := o) hℓ hd hκ hsmall true y)
      rw [one_mul] at h0 h1
      refine (h0.add h1).mono ?_
      have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
      have hmul : (2 : ℝ) * (16 * qecStepRate κ R ℓ) ^ d ≤ (32 * qecStepRate κ R ℓ) ^ d := by
        calc (2 : ℝ) * (16 * qecStepRate κ R ℓ) ^ d
            ≤ (2 : ℝ) ^ d * (16 * qecStepRate κ R ℓ) ^ d :=
              mul_le_mul_of_nonneg_right h2d
                (pow_nonneg (mul_nonneg (by norm_num) (qecStepRate_nonneg κ R ℓ)) d)
          _ = (32 * qecStepRate κ R ℓ) ^ d := by rw [← mul_pow]; congr 1; ring
      linarith)
  simpa only [one_mul, ← sandwichedBosonOracle_eq] using hU_lift.mul hstep

end BosonStepBounds

/-! ### Post-query QEC concentration (Theorem 11.1) and Bosonic Sampling Bound (Theorem 7.1) -/

section SamplingUpperBound

private theorem runQueryAlg_eq_listProd {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (T : ℕ) (stepU : Fin T → Matrix α α ℂ) (O : Matrix α α ℂ) (ψ : EuclideanSpace ℂ α),
      runQueryAlg T stepU O ψ =
        (List.ofFn fun i : Fin T => stepU i.rev * O).prod.toEuclideanLin ψ
  | 0, _, _, ψ => by simp [runQueryAlg, Matrix.toLpLin_one]
  | t + 1, stepU, O, ψ => by
    rw [runQueryAlg, runQueryAlg_eq_listProd t (fun i => stepU i.castSucc) O ψ,
      ← toEuclideanLin_mul_apply, List.ofFn_succ, List.prod_cons, Fin.rev_zero]
    have hfn : (fun i : Fin t => stepU i.rev.castSucc * O) =
        fun i : Fin t => stepU i.succ.rev * O := funext fun i => by rw [Fin.rev_succ]
    rw [hfn]

private theorem qeProj_zero_toEuclideanLin_bosonInitState {n ℓ : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W]
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
        (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ qeProj n ℓ 0).toEuclideanLin
      (bosonInitState n ℓ ψ₀) = bosonInitState n ℓ ψ₀ := by
  simp only [bosonInitState_eq, kronecker_toEuclideanLin_prodState, Matrix.toLpLin_one,
    LinearMap.id_apply]
  congr 1; ext s
  simp only [qeProj, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal, ket_apply]
  by_cases hs : s = zeroModeSym n ℓ
  · subst hs
    have h0 : IsQuasiEven n ℓ 0 (zeroModeSym n ℓ) := by
      simp [IsQuasiEven, oddNonZeroCount_zeroModeSym]
    simp [h0]
  · simp [hs]

private theorem conProj_toEuclideanLin_sandwichedPostQueryState {n ℓ R r : ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] (κ : ℝ) :
    ∀ (T : ℕ)
      (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
      (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)),
      ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
          (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ conProj n ℓ r).toEuclideanLin
        (sandwichedPostQueryState n ℓ κ R r T stepU ψ₀) =
        sandwichedPostQueryState n ℓ κ R r T stepU ψ₀
  | 0, _, ψ₀ => by
    simp only [sandwichedPostQueryState_eq, runQueryAlg, bosonInitState_eq,
      kronecker_toEuclideanLin_prodState, Matrix.toLpLin_one, LinearMap.id_apply]
    congr 1
    ext s
    simp only [conProj, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal, ket_apply]
    by_cases hs : s = zeroModeSym n ℓ
    · subst hs
      have h0 : IsCondensate n ℓ r (zeroModeSym n ℓ) := by
        simp [IsCondensate, nonZeroOcc_zeroModeSym]
      simp [h0]
    · simp [hs]
  | t + 1, stepU, ψ₀ => by
    have ih := conProj_toEuclideanLin_sandwichedPostQueryState (n := n) (ℓ := ℓ) (R := R) (r := r)
      κ t (fun i => stepU i.castSucc) ψ₀
    simp only [sandwichedPostQueryState_eq, runQueryAlg] at ih ⊢
    rw [← ih]
    simp only [← toEuclideanLin_mul_apply]
    refine congrArg (fun M => Matrix.toEuclideanLin M _) ?_
    have hcomm : ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ conProj n ℓ r) *
          ((stepU (Fin.last t) ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
            (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) =
        ((stepU (Fin.last t) ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
            (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
          (1 ⊗ₖ conProj n ℓ r) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_one, Matrix.one_mul]
    rw [← Matrix.mul_assoc _ (((stepU (Fin.last t) ⊗ₖ 1) ⊗ₖ 1) * sandwichedBosonOracle n ℓ κ R r),
      ← Matrix.mul_assoc _ ((stepU (Fin.last t) ⊗ₖ 1) ⊗ₖ 1), hcomm, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc ((stepU (Fin.last t) ⊗ₖ 1) ⊗ₖ 1)]
    refine congrArg (((stepU (Fin.last t) ⊗ₖ
      (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
      (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) * ·) ?_
    rw [← Matrix.mul_assoc (1 ⊗ₖ conProj n ℓ r)]
    ext ⟨⟨⟨⟨b₁, y₁⟩, w₁⟩, u₁⟩, s₁⟩ ⟨⟨a₂, u₂⟩, s₂⟩
    rw [sandwichedBosonOracle_eq, bosonStepOp_sandwich_apply, Matrix.mul_apply, sum_bosonPurified]
    have hmul_R :
        ∑ a : (Bool × BitString n) × W, ∑ u : BitString n → Bool, ∑ s : Sym (BitString n) ℓ,
          bosonStepOp (W := W) (sandwichedKrausOp n ℓ κ R r false)
            (sandwichedKrausOp n ℓ κ R r true) ((((b₁, y₁), w₁), u₁), s₁) ((a, u), s) *
            (((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
                (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ conProj n ℓ r)
              ((a, u), s) ((a₂, u₂), s₂)) =
        bosonStepOp (W := W) (sandwichedKrausOp n ℓ κ R r false)
          (sandwichedKrausOp n ℓ κ R r true) ((((b₁, y₁), w₁), u₁), s₁) ((a₂, u₂), s₂) *
          (if IsCondensate n ℓ r s₂ then 1 else 0) := by
      rw [Finset.sum_eq_single a₂]
      · rw [Finset.sum_eq_single u₂]
        · rw [Finset.sum_eq_single s₂]
          · simp [kroneckerMap_apply, conProj]
          · intro s _ hs; simp [kroneckerMap_apply, conProj, hs]
          · simp
        · intro u _ hu; exact Finset.sum_eq_zero fun _ _ => by simp [kroneckerMap_apply, hu]
        · simp
      · intro a _ ha
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [kroneckerMap_apply, ha]
      · simp
    rw [hmul_R]
    simp only [bosonStepOp, Matrix.of_apply, kroneckerMap_apply, Matrix.add_apply, Matrix.one_apply,
      sandwichedKrausOp, conProj, diagonal_mul, mul_diagonal]
    by_cases ha : ((b₁, y₁), w₁) = a₂
    · subst ha
      rw [ite_eq_left rfl, ite_eq_left rfl]
      cases b₁
      · simp only [Bool.false_eq_true, ↓reduceIte, diagonal_apply]
        by_cases hu : u₁ = u₂ <;> by_cases hs : s₁ = s₂ <;>
          by_cases hc : IsCondensate n ℓ r s₂ <;> simp [hu, hs, hc]
      · simp only [↓reduceIte]
        by_cases h1 : IsCondensate n ℓ r s₁ <;> by_cases h2 : IsCondensate n ℓ r s₂ <;>
          simp [h1, h2]
    · simp [ha]

private theorem norm_compl_qecProj_postQuery_le {n ℓ T r R o : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W]
    (hT : 1 ≤ T) (hℓ : 0 < ℓ) {κ ι : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (hsmall : κ * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ) ≤ 1 / 2)
    (hr : sandwichInnerRad T (ι / (2 : ℝ) ^ ((n + 2) * T)) ≤ r)
    (hR : sandwichOuterRad T r (ι / (2 : ℝ) ^ ((n + 2) * T)) ≤ R)
    (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (hstepU : ∀ t : Fin T, NormBound (stepU t) 1)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    ‖(((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
          (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ
        (1 - qecProj n ℓ r o)).toEuclideanLin (bosonPostQueryState n ℓ κ T stepU ψ₀))‖ ≤
      (ι + (Nat.choose (T + o) (T - 1) : ℝ) * (32 * qecStepRate κ R ℓ) ^ (o + 1)) * ‖ψ₀‖ := by
  set P := (1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
      (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ (1 - qecProj n ℓ r o)
  set ψPQ := bosonPostQueryState n ℓ κ T stepU ψ₀
  set ψRr := sandwichedPostQueryState n ℓ κ R r T stepU ψ₀
  have hP_nb : NormBound P 1 := by
    have h1 : NormBound (1 - qecProj n ℓ r o) 1 := by
      have heq : 1 - qecProj n ℓ r o =
          diagonal fun s : Sym (BitString n) ℓ => if ¬IsQEC n ℓ r o s then (1 : ℂ) else 0 := by
        ext s t; simp only [Matrix.sub_apply, Matrix.one_apply, qecProj, diagonal_apply]
        by_cases hst : s = t
        · subst hst; by_cases hq : IsQEC n ℓ r o s <;> simp [hq]
        · simp [hst]
      rw [heq]; exact normBound_diagonal_ite _
    exact h1.one_kronecker
  have hterm1 : ‖P.toEuclideanLin (ψPQ - ψRr)‖ ≤ ι * ‖ψ₀‖ := by
    have h1 := hP_nb (ψPQ - ψRr)
    rw [one_mul] at h1
    exact h1.trans
      (norm_bosonPostQueryState_sub_sandwiched_le hκ0 hκ1 hι0 hι1 hr hR stepU hstepU ψ₀)
  have hterm2 : ‖P.toEuclideanLin ψRr‖ ≤
      (Nat.choose (T + o) (T - 1) : ℝ) * (32 * qecStepRate κ R ℓ) ^ (o + 1) * ‖ψ₀‖ := by
    have hcon : ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
          (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ conProj n ℓ r).toEuclideanLin
        ψRr = ψRr :=
      conProj_toEuclideanLin_sandwichedPostQueryState (n := n) (ℓ := ℓ) (R := R) (r := r)
        κ T stepU ψ₀
    have hP_con : P * ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ conProj n ℓ r) =
        ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ (1 - qeProj n ℓ o)) *
          (1 ⊗ₖ conProj n ℓ r) := by
      simp only [P, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      congr 1; ext s t
      simp only [Matrix.sub_mul, Matrix.one_mul, qecProj, qeProj, conProj, diagonal_mul_diagonal,
        Matrix.sub_apply, diagonal_apply, IsQEC]
      by_cases hst : s = t
      · subst hst
        by_cases hc : IsCondensate n ℓ r s <;> by_cases hq : IsQuasiEven n ℓ o s <;> simp [hc, hq]
      · simp [hst]
    have hP_eq : P.toEuclideanLin ψRr =
        (((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ
          (1 - qeProj n ℓ o)).toEuclideanLin ψRr) := by
      rw [← hcon, ← toEuclideanLin_mul_apply, hP_con, toEuclideanLin_mul_apply, hcon]
    rw [hP_eq]
    have hψRr_prod : ψRr =
        (List.ofFn fun i : Fin T =>
          ((stepU i.rev ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
              (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
            sandwichedBosonOracle n ℓ κ R r).prod.toEuclideanLin (bosonInitState n ℓ ψ₀) := by
      rw [show ψRr = sandwichedPostQueryState n ℓ κ R r T stepU ψ₀ from rfl,
        sandwichedPostQueryState_eq]
      exact runQueryAlg_eq_listProd T _ _ _
    rw [hψRr_prod, ← qeProj_zero_toEuclideanLin_bosonInitState ψ₀, ← toEuclideanLin_mul_apply,
      ← toEuclideanLin_mul_apply]
    have hsb := normBound_starsAndBars_progress
      (fun j => (1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
          (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ qeProj n ℓ j)
      (fun i j => by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, qeProj_mul_qeProj])
      (fun i => (normBound_qeProj n ℓ i).one_kronecker)
      (fun i => by
        rw [one_sub_one_kronecker, one_sub_qeProj]
        exact (normBound_qeGeProj n ℓ _).one_kronecker)
      (ε := 32 * qecStepRate κ R ℓ)
      (mul_nonneg (by norm_num) (qecStepRate_nonneg κ R ℓ)) T hT
      (fun i => ((stepU i.rev ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
        sandwichedBosonOracle n ℓ κ R r)
      (fun i => by
        simpa only [one_mul] using
          (((hstepU i.rev).kronecker_one).kronecker_one).mul
            (normBound_sandwichedBosonOracle (W := W) hκ0))
      (fun i a b => by
        rw [one_sub_one_kronecker, one_sub_qeProj, show a + b + 1 = a + (b + 1) by omega]
        exact normBound_qeGe_sandwichedBosonStep_qe hℓ (Nat.succ_pos b) hκ0 hsmall
          (stepU i.rev) (hstepU i.rev))
      o (bosonInitState n ℓ ψ₀)
    rw [one_sub_one_kronecker, norm_bosonInitState] at hsb
    simpa only [Matrix.mul_assoc] using hsb
  have hsplit : P.toEuclideanLin ψPQ = P.toEuclideanLin (ψPQ - ψRr) + P.toEuclideanLin ψRr := by
    rw [map_sub, sub_add_cancel]
  rw [hsplit]
  calc ‖P.toEuclideanLin (ψPQ - ψRr) + P.toEuclideanLin ψRr‖
      ≤ ‖P.toEuclideanLin (ψPQ - ψRr)‖ + ‖P.toEuclideanLin ψRr‖ := norm_add_le _ _
    _ ≤ ι * ‖ψ₀‖ + (Nat.choose (T + o) (T - 1) : ℝ) * (32 * qecStepRate κ R ℓ) ^ (o + 1) * ‖ψ₀‖ :=
        add_le_add hterm1 hterm2
    _ = _ := by ring

private theorem norm_bosonPostQueryState_le {n ℓ T : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {κ : ℝ} (hκ : 0 ≤ κ)
    (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (hstepU : ∀ t : Fin T, NormBound (stepU t) 1)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    ‖bosonPostQueryState n ℓ κ T stepU ψ₀‖ ≤ ‖ψ₀‖ := by
  rw [bosonPostQueryState_eq, runQueryAlg_eq_listProd]
  have hb := normBound_listProd_of_normBound_one
    (List.ofFn fun i : Fin T =>
      ((stepU i.rev ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
        bosonOracle n ℓ κ)
    (fun M hM => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
      simpa only [one_mul] using
        (((hstepU i.rev).kronecker_one).kronecker_one).mul (normBound_bosonOracle (W := W) hκ))
    (bosonInitState n ℓ ψ₀)
  simpa only [one_mul, norm_bosonInitState] using hb

private theorem momentumSuccProj_props {Alg : Type*} [Fintype Alg] [DecidableEq Alg] {n ℓ v : ℕ}
    (guesses : Alg → Fin v → BitString n) :
    let P := ((1 : Matrix Alg Alg ℂ) ⊗ₖ fockHadamard n ℓ) * succProj n ℓ v guesses *
      ((1 : Matrix Alg Alg ℂ) ⊗ₖ fockHadamard n ℓ)
    P.IsHermitian ∧ P * P = P ∧ NormBound P 1 := by
  intro P
  have hH2 : ((1 : Matrix Alg Alg ℂ) ⊗ₖ fockHadamard n ℓ) * (1 ⊗ₖ fockHadamard n ℓ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, fockHadamard_mul_self, one_kronecker_one]
  have hH_mem : ((1 : Matrix Alg Alg ℂ) ⊗ₖ fockHadamard n ℓ) ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      (fockHadamard_isHermitian n ℓ).eq, hH2]
  have hS_h : (succProj n ℓ v guesses).IsHermitian := by
    ext ⟨au₁, s₁⟩ ⟨au₂, s₂⟩
    simp only [Matrix.conjTranspose_apply, succProj_eq, succProjAt, controlled_apply,
      diagonal_apply]
    by_cases h1 : au₁ = au₂
    · subst h1
      by_cases h2 : s₁ = s₂
      · subst h2; split_ifs <;> simp
      · simp [h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
  have hS_idem : succProj n ℓ v guesses * succProj n ℓ v guesses = succProj n ℓ v guesses := by
    rw [succProj_eq, controlled_mul_controlled]
    congr 1; funext au; simp only [diagonal_mul_diagonal, succProjAt, diagonal_apply_eq]
    congr 1; funext s; split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian]
    simp only [P, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      (fockHadamard_isHermitian n ℓ).eq, hS_h.eq, Matrix.mul_assoc]
  · simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 ⊗ₖ fockHadamard n ℓ) (1 ⊗ₖ fockHadamard n ℓ), hH2, Matrix.one_mul,
      ← Matrix.mul_assoc (succProj n ℓ v guesses) (succProj n ℓ v guesses)
        (1 ⊗ₖ fockHadamard n ℓ), hS_idem]
  · have hS_nb : NormBound (succProj n ℓ v guesses) 1 := by
      rw [succProj_eq]
      exact normBound_controlled fun a => by
        simpa only [succProjAt, diagonal_apply_eq] using
          normBound_diagonal_ite (fun s : Sym (BitString n) ℓ => IsDistinctSample s (guesses a))
    simpa only [one_mul] using
      ((normBound_of_mem_unitaryGroup hH_mem).mul hS_nb).mul (normBound_of_mem_unitaryGroup hH_mem)

private theorem norm_sq_proj_mul_hermitian {α : Type*} [Fintype α] [DecidableEq α]
    {P Q : Matrix α α ℂ} (hPh : P.IsHermitian) (hP2 : P * P = P) (hQh : Q.IsHermitian)
    (ψ : EuclideanSpace ℂ α) :
    ‖P.toEuclideanLin (Q.toEuclideanLin ψ)‖ ^ 2 = (⟪ψ, (Q * P * Q).toEuclideanLin ψ⟫_ℂ).re := by
  have h1 : (⟪P.toEuclideanLin (Q.toEuclideanLin ψ),
      P.toEuclideanLin (Q.toEuclideanLin ψ)⟫_ℂ).re =
      ‖P.toEuclideanLin (Q.toEuclideanLin ψ)‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    norm_cast
  rw [← h1]
  congr 1
  rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, hPh.eq, hP2,
    inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    hQh.eq, Matrix.mul_assoc]

/-- Intermediate Slice-1 milestone of `#18368` (after [BostanciHaferkampNirkheZhandry2026],
Theorem 7.1 / `thm:big-upper-bound-thm`, pending Slice 2 and the follow-up `CslibFrontierResults`
registry PR): for any `T`-query quantum algorithm (`T ≥ 1`) with contraction step operators
`stepU`, initial state `ψ₀` (with any pre-query unitary `U₀` folded into `ψ₀`), and output
extractor `guesses`, the expected probability over `(S, U) ~ Strong` of outputting `v` distinct
elements of `S` is bounded by the sum of the quasi-even condensate sampling term and the squared
post-query `QEC_{(r, o)}`-escape bound. Note: the condensate-radius hypotheses `hr`/`hR` use the
`2^((n + 2) * T)` path union bound from `norm_bosonPostQueryState_sub_sandwiched_le`. -/
theorem expected_sample_distinct_prob_le {n ℓ v T r R o : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (hT : 1 ≤ T) (hr1 : 1 ≤ r) (hrℓ : r ≤ ℓ) (hℓN : 4 * ℓ ≤ 2 ^ n) (hv : 1 ≤ v) (ho : 4 * o ≤ v)
    {κ ι : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (hsmall : κ * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ) ≤ 1 / 2)
    (hr : sandwichInnerRad T (ι / (2 : ℝ) ^ ((n + 2) * T)) ≤ r)
    (hR : sandwichOuterRad T r (ι / (2 : ℝ) ^ ((n + 2) * T)) ≤ R)
    (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (hstepU : ∀ t : Fin T, NormBound (stepU t) 1)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W))
    (guesses : (Bool × BitString n) × W → Fin v → BitString n) :
    ∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool,
        strongWeight κ n ℓ s u *
          ‖(succProjAt s guesses).toEuclideanLin
            (runQueryAlg T stepU (classicalPhaseOracle u) ψ₀)‖ ^ 2 ≤
      (4 * (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (ℓ : ℝ) /
            Real.sqrt (Real.sqrt ((2 : ℝ) ^ n))) ^ v +
        2 * (ι + (Nat.choose (T + o) (T - 1) : ℝ) * (32 * qecStepRate κ R ℓ) ^ (o + 1)) ^ 2) *
      ‖ψ₀‖ ^ 2 := by
  have hℓ : 0 < ℓ := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hrℓ
  rw [expected_succ_prob_eq_norm_sq hκ0 stepU ψ₀ guesses]
  set P := ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
        (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ fockHadamard n ℓ) *
      succProj n ℓ v (fun au : ((Bool × BitString n) × W) × (BitString n → Bool) => guesses au.1) *
      ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
        (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ fockHadamard n ℓ)
  set Q := (1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
      (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ qecProj n ℓ r o
  set ψ := bosonPostQueryState n ℓ κ T stepU ψ₀
  obtain ⟨hP_herm, hP_idem, hP_nb⟩ := momentumSuccProj_props (n := n) (ℓ := ℓ)
    (fun au : ((Bool × BitString n) × W) × (BitString n → Bool) => guesses au.1)
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_kronecker, conjTranspose_one,
      (qecProj_isHermitian n ℓ r o).eq]
  have hψ_le : ‖ψ‖ ≤ ‖ψ₀‖ := norm_bosonPostQueryState_le hκ0 stepU hstepU ψ₀
  set B : ℝ := 2 * (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (ℓ : ℝ) /
    Real.sqrt (Real.sqrt ((2 : ℝ) ^ n))) ^ v
  have hPQ_sq : ‖P.toEuclideanLin (Q.toEuclideanLin ψ)‖ ^ 2 ≤ B * ‖ψ₀‖ ^ 2 := by
    rw [norm_sq_proj_mul_hermitian hP_herm hP_idem hQ_herm ψ]
    have hqpq := normBound_qec_succProj
      (fun au : ((Bool × BitString n) × W) × (BitString n → Bool) => guesses au.1)
      hr1 hrℓ hℓN hv ho ψ
    calc (⟪ψ, (Q * P * Q).toEuclideanLin ψ⟫_ℂ).re
        ≤ ‖⟪ψ, (Q * P * Q).toEuclideanLin ψ⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖ψ‖ * ‖(Q * P * Q).toEuclideanLin ψ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ‖ * (B * ‖ψ‖) := mul_le_mul_of_nonneg_left hqpq (norm_nonneg _)
      _ = B * ‖ψ‖ ^ 2 := by ring
      _ ≤ B * ‖ψ₀‖ ^ 2 := by gcongr
  set Qcompl := (1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
      (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ (1 - qecProj n ℓ r o)
  have hQcompl_eq : (1 : Matrix _ _ ℂ) - Q = Qcompl := one_sub_one_kronecker (qecProj n ℓ r o)
  have hcompl_le : ‖P.toEuclideanLin (Qcompl.toEuclideanLin ψ)‖ ≤
      (ι + (Nat.choose (T + o) (T - 1) : ℝ) * (32 * qecStepRate κ R ℓ) ^ (o + 1)) * ‖ψ₀‖ := by
    have h1 := hP_nb (Qcompl.toEuclideanLin ψ)
    rw [one_mul] at h1
    exact h1.trans (norm_compl_qecProj_postQuery_le hT hℓ hκ0 hκ1 hι0 hι1 hsmall hr hR stepU
      hstepU ψ₀)
  have hsplit : P.toEuclideanLin ψ =
      P.toEuclideanLin (Q.toEuclideanLin ψ) + P.toEuclideanLin (Qcompl.toEuclideanLin ψ) := by
    rw [← hQcompl_eq, ← map_add, ← LinearMap.add_apply, ← map_add, add_sub_cancel,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have htri : ‖P.toEuclideanLin ψ‖ ≤
      ‖P.toEuclideanLin (Q.toEuclideanLin ψ)‖ + ‖P.toEuclideanLin (Qcompl.toEuclideanLin ψ)‖ := by
    rw [hsplit]; exact norm_add_le _ _
  have hsq_tri : ‖P.toEuclideanLin ψ‖ ^ 2 ≤
      2 * ‖P.toEuclideanLin (Q.toEuclideanLin ψ)‖ ^ 2 +
        2 * ‖P.toEuclideanLin (Qcompl.toEuclideanLin ψ)‖ ^ 2 := by
    have h1 : ‖P.toEuclideanLin ψ‖ ^ 2 ≤
        (‖P.toEuclideanLin (Q.toEuclideanLin ψ)‖ +
          ‖P.toEuclideanLin (Qcompl.toEuclideanLin ψ)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖P.toEuclideanLin (Q.toEuclideanLin ψ)‖ -
      ‖P.toEuclideanLin (Qcompl.toEuclideanLin ψ)‖)]
  have hcompl_sq : ‖P.toEuclideanLin (Qcompl.toEuclideanLin ψ)‖ ^ 2 ≤
      ((ι + (Nat.choose (T + o) (T - 1) : ℝ) * (32 * qecStepRate κ R ℓ) ^ (o + 1)) * ‖ψ₀‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcompl_le 2
  nlinarith [mul_pow (ι + (Nat.choose (T + o) (T - 1) : ℝ) * (32 * qecStepRate κ R ℓ) ^ (o + 1))
    ‖ψ₀‖ 2]

end SamplingUpperBound

/-- Fully discharged concrete non-vacuity and non-triviality check for
`expected_sample_distinct_prob_le`: at `n = 600, ℓ = 2^36, v = 4, T = 1, r = 2^32, R = 2^34,
o = 1, κ = (2^164)⁻¹, ι = 1/8`, all hypotheses hold (for a unit-norm initial state `ψ₀`) and the
resulting upper bound is strictly less than `1` (at most `1 / 2`). -/
private example :
    let n : ℕ := 600
    let ℓ : ℕ := 2 ^ 36
    let v : ℕ := 4
    let T : ℕ := 1
    let r : ℕ := 2 ^ 32
    let R : ℕ := 2 ^ 34
    let o : ℕ := 1
    let κ : ℝ := (2 : ℝ)⁻¹ ^ 164
    let ι : ℝ := 1 / 8
    let stepU : Fin T → Matrix ((Bool × BitString n) × Unit) ((Bool × BitString n) × Unit) ℂ :=
      fun _ => 1
    let ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × Unit) := ket ((false, 0), ())
    let guesses : (Bool × BitString n) × Unit → Fin v → BitString n :=
      fun _ i j => decide (j.val = i.val)
    let rhs : ℝ :=
      (4 * (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (ℓ : ℝ) /
            Real.sqrt (Real.sqrt ((2 : ℝ) ^ n))) ^ v +
        2 * (ι + (Nat.choose (T + o) (T - 1) : ℝ) * (32 * qecStepRate κ R ℓ) ^ (o + 1)) ^ 2) *
      ‖ψ₀‖ ^ 2
    (∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool,
        strongWeight κ n ℓ s u *
          ‖(succProjAt s guesses).toEuclideanLin
            (runQueryAlg T stepU (classicalPhaseOracle u) ψ₀)‖ ^ 2 ≤ rhs) ∧
      rhs < 1 := by
  intro n ℓ v T r R o κ ι stepU ψ₀ guesses rhs
  have hsqrt_ℓ : Real.sqrt (ℓ : ℝ) = (2 : ℝ) ^ 18 := by
    rw [show (ℓ : ℝ) = ((2 : ℝ) ^ 18) ^ 2 by norm_num [ℓ], Real.sqrt_sq (by positivity)]
  have hsqrt_N : Real.sqrt (Real.sqrt ((2 : ℝ) ^ n)) = (2 : ℝ) ^ 150 := by
    have h1 : Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ 300 := by
      rw [show (2 : ℝ) ^ n = ((2 : ℝ) ^ 300) ^ 2 by
          rw [show n = 300 * 2 from rfl, pow_mul],
        Real.sqrt_sq (by positivity)]
    rw [h1, show (2 : ℝ) ^ 300 = ((2 : ℝ) ^ 150) ^ 2 by
        rw [show (300 : ℕ) = 150 * 2 from rfl, pow_mul],
      Real.sqrt_sq (by positivity)]
  have hε_eq : ι / (2 : ℝ) ^ ((n + 2) * T) = (2 : ℝ)⁻¹ ^ 605 := by
    rw [show ι = (2 : ℝ)⁻¹ ^ 3 by norm_num [ι], show (n + 2) * T = 602 from rfl,
      div_eq_mul_inv, ← inv_pow, ← pow_add]
  have hsmall_tight : κ * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ) ≤ (2 : ℝ)⁻¹ ^ 40 := by
    rw [hsqrt_ℓ]
    have hR1 : ((R + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 35 := by norm_num [R]
    calc κ * ((R + 1 : ℕ) : ℝ) ^ 4 / (2 : ℝ) ^ 18
        ≤ (2 : ℝ)⁻¹ ^ 164 * ((2 : ℝ) ^ 35) ^ 4 / (2 : ℝ) ^ 18 := by dsimp only [κ]; gcongr
      _ = (2 : ℝ)⁻¹ ^ 42 := by
          rw [← pow_mul, div_eq_mul_inv, ← inv_pow, mul_right_comm, ← pow_add,
            show (2 : ℝ)⁻¹ ^ (164 + 18) = (2 : ℝ)⁻¹ ^ 140 * (2 : ℝ)⁻¹ ^ 42 by rw [← pow_add],
            mul_right_comm, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
      _ ≤ (2 : ℝ)⁻¹ ^ 40 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have hℓN : 4 * ℓ ≤ 2 ^ n :=
    (show 4 * ℓ = 2 ^ 38 by norm_num [ℓ]).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hr : sandwichInnerRad T (ι / (2 : ℝ) ^ ((n + 2) * T)) ≤ r := by
    rw [sandwichInnerRad_eq, hε_eq]
    have hdeg := aKrausDeg_le_of_le_two_pow (m := T) (r := 0) (M₁ := 612) (M₂ := 611)
      (ε := (2 : ℝ)⁻¹ ^ 605 / (2 * (T + 1 : ℝ))) (by positivity) (by omega) (by omega)
      (by dsimp only [T]; rw [div_div_eq_mul_div, div_eq_mul_inv, ← inv_pow, inv_inv,
        show 16 * ((1 : ℕ) + 1 : ℝ) * (2 * ((1 : ℕ) + 1 : ℝ)) = (2 : ℝ) ^ 7 by norm_num,
        ← pow_add])
      (by dsimp only [T]; rw [div_div_eq_mul_div, div_eq_mul_inv, ← inv_pow, inv_inv,
        show 8 * (2 : ℝ) ^ 1 * (2 * ((1 : ℕ) + 1 : ℝ)) = (2 : ℝ) ^ 6 by norm_num, ← pow_add])
    dsimp only [T, r] at hdeg ⊢; omega
  have hR : sandwichOuterRad T r (ι / (2 : ℝ) ^ ((n + 2) * T)) ≤ R := by
    rw [sandwichOuterRad_eq, hε_eq]
    have hdeg := aKrausDeg_le_of_le_two_pow (m := 1) (r := r) (M₁ := 613) (M₂ := 612)
      (ε := (2 : ℝ)⁻¹ ^ 605 / (4 * (T + 1 : ℝ))) (by positivity) (by omega) (by omega)
      (by dsimp only [T]; rw [div_div_eq_mul_div, div_eq_mul_inv, ← inv_pow, inv_inv,
        show 16 * ((1 : ℕ) + 1 : ℝ) * (4 * ((1 : ℕ) + 1 : ℝ)) = (2 : ℝ) ^ 8 by norm_num,
        ← pow_add])
      (by dsimp only [T]; rw [div_div_eq_mul_div, div_eq_mul_inv, ← inv_pow, inv_inv,
        show 8 * (2 : ℝ) ^ 1 * (4 * ((1 : ℕ) + 1 : ℝ)) = (2 : ℝ) ^ 7 by norm_num, ← pow_add])
    dsimp only [T, r, R] at hdeg ⊢; omega
  constructor
  · exact expected_sample_distinct_prob_le (by omega) (by norm_num [r]) (by norm_num [r, ℓ])
      hℓN (by omega) (by omega) (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
      (by norm_num [ι]) (by norm_num [ι]) (hsmall_tight.trans (by norm_num)) hr hR
      stepU (fun _ φ => by simp [stepU]) ψ₀ guesses
  · have hq_le : qecStepRate κ R ℓ ≤ (2 : ℝ)⁻¹ ^ 10 := by
      calc qecStepRate κ R ℓ
          ≤ Real.sqrt (Real.sqrt ((2 : ℝ)⁻¹ ^ 40)) :=
            Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hsmall_tight)
        _ = (2 : ℝ)⁻¹ ^ 10 := by
            rw [show (2 : ℝ)⁻¹ ^ 40 = ((2 : ℝ)⁻¹ ^ 20) ^ 2 by rw [← pow_mul],
              Real.sqrt_sq (by positivity),
              show (2 : ℝ)⁻¹ ^ 20 = ((2 : ℝ)⁻¹ ^ 10) ^ 2 by rw [← pow_mul],
              Real.sqrt_sq (by positivity)]
    have hterm1 : 4 * (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (ℓ : ℝ) /
        Real.sqrt (Real.sqrt ((2 : ℝ) ^ n))) ^ v ≤ 1 / 4 := by
      rw [hsqrt_ℓ, hsqrt_N]
      have hbase : 2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ 18 / (2 : ℝ) ^ 150 ≤ 1 / 2 := by
        norm_num [v, r]
      calc 4 * (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ 18 / (2 : ℝ) ^ 150) ^ v
          ≤ 4 * (1 / 2 : ℝ) ^ 4 := by dsimp only [v]; gcongr
        _ = 1 / 4 := by norm_num
    have hterm2 : 2 * (ι + (Nat.choose (T + o) (T - 1) : ℝ) *
        (32 * qecStepRate κ R ℓ) ^ (o + 1)) ^ 2 ≤ 1 / 4 := by
      rw [show Nat.choose (T + o) (T - 1) = 1 by decide, Nat.cast_one, one_mul]
      have h32 : 32 * qecStepRate κ R ℓ ≤ 1 / 32 :=
        (mul_le_mul_of_nonneg_left hq_le (by norm_num)).trans (by norm_num)
      have hsq : (32 * qecStepRate κ R ℓ) ^ (o + 1) ≤ (1 / 32 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by norm_num) (qecStepRate_nonneg κ R ℓ)) h32 2
      have hnn : 0 ≤ ι + (32 * qecStepRate κ R ℓ) ^ (o + 1) :=
        add_nonneg (by norm_num [ι])
          (pow_nonneg (mul_nonneg (by norm_num) (qecStepRate_nonneg κ R ℓ)) _)
      have hinner : ι + (32 * qecStepRate κ R ℓ) ^ (o + 1) ≤ 1 / 4 := by
        dsimp only [ι]; linarith [show (1 / 32 : ℝ) ^ 2 ≤ 1 / 8 by norm_num]
      calc 2 * (ι + (32 * qecStepRate κ R ℓ) ^ (o + 1)) ^ 2
          ≤ 2 * (1 / 4 : ℝ) ^ 2 := by gcongr
        _ ≤ 1 / 4 := by norm_num
    dsimp only [rhs]
    rw [show ‖ψ₀‖ = 1 from norm_ket _, one_pow, mul_one]
    linarith

end Cslib.Quantum.CompressedOracle.SecondQuantization
