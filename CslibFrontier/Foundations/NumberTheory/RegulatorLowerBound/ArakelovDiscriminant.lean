/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.MinkowskiSecond
public import Mathlib.Analysis.Normed.Group.Seminorm
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.NumberField.Units.Regulator

import CslibFrontier.Foundations.AlgebraicGeometry.WeilHeightAndMahlerMeasure
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Hadamard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.Tower
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Arakelov Heights, Discriminant Bounds, and Minkowski on the Unit Lattice

This file develops the Arakelov height machinery and Minkowski unit-lattice estimates needed for
the Akhtari–Vaaler and Silverman lower bounds on number-field regulators ([AkhtariVaaler2022],
§§3–6):

- `arakelovMulHeightPow`, `arakelovLogHeight`: Arakelov height `H(β)^[k:ℚ]` and `log H(β)`.
- `abs_discr_le_arakelovMulHeightPow_sq`, `log_abs_discr_le_arakelovLogHeight`:
  Proposition 4.1, eq. (4.12).
- `arakelovLogHeight_powers_le`: Lemma 5.1, eq. (5.1).
- `towerBasis`, `arakelovMulHeightPow_tower`, `arakelovLogHeight_tower_le`,
  `log_abs_discr_tower_le`, `absLogHeight₁_ge_discr_div`: Lemmas 5.2–5.3, eqs. (5.7),
  (5.12)–(5.13), and (5.17).
- `unitHeightSeminorm`, `volume_unitHeightBall`, `prod_successiveMinimum_unitLattice_le`, and
  `exists_units_prod_finrank_mul_absLogHeight₁_le`: Minkowski's Second Theorem on the unit lattice,
  eq. (6.1).
-/

open scoped BigOperators Matrix
open NumberField MeasureTheory Cslib.ForMathlib.AlgebraicGeometry.WeilHeightAndMahlerMeasure

namespace Cslib.ForMathlib.NumberTheory.RegulatorLowerBound

section ArakelovHeight

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Archimedean `ℓ²`-norm `‖β‖_v = (∑ i, v (β i)^2)^(1/2)` at an infinite place `v`. -/
@[expose] public noncomputable def arakelovInfNorm (v : InfinitePlace K) (β : ι → K) : ℝ :=
  Real.sqrt (∑ i : ι, v (β i) ^ 2)

/-- Nonarchimedean sup-norm `‖β‖_w = max_i w (β i)` at a finite place `w`. -/
@[expose] public noncomputable def arakelovFiniteNorm (w : FinitePlace K) (β : ι → K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => w (β i)

/-- The `[K : ℚ]`-th power of the Arakelov height `H(β)^[K:ℚ]` on a nonempty finite tuple `β`. -/
@[expose] public noncomputable def arakelovMulHeightPow (β : ι → K) : ℝ :=
  (∏ v : InfinitePlace K, arakelovInfNorm v β ^ v.mult) *
    ∏ᶠ w : FinitePlace K, arakelovFiniteNorm w β

/-- The logarithmic Arakelov height `log H(β) = [K : ℚ]⁻¹ * log (H(β)^[K:ℚ])`. -/
@[expose] public noncomputable def arakelovLogHeight (β : ι → K) : ℝ :=
  (Module.finrank ℚ K : ℝ)⁻¹ * Real.log (arakelovMulHeightPow β)

omit [NumberField K] [Nonempty ι] in
private lemma arakelovInfNorm_nonneg (v : InfinitePlace K) (β : ι → K) : 0 ≤ arakelovInfNorm v β :=
  Real.sqrt_nonneg _

omit [NumberField K] [Nonempty ι] in
private lemma arakelovInfNorm_pos (v : InfinitePlace K) {β : ι → K} (hβ : ∃ i, β i ≠ 0) :
    0 < arakelovInfNorm v β := by
  obtain ⟨i, hi⟩ := hβ
  have hpos : 0 < v (β i) := InfinitePlace.pos_iff.mpr hi
  refine Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hpos) ?_)
  exact Finset.single_le_sum (fun j _ => sq_nonneg (v (β j))) (Finset.mem_univ i)

private lemma arakelovFiniteNorm_pos (w : FinitePlace K) {β : ι → K} (hβ : ∃ i, β i ≠ 0) :
    0 < arakelovFiniteNorm w β := by
  obtain ⟨i, hi⟩ := hβ
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi)
    (Finset.le_sup' (fun j => w (β j)) (Finset.mem_univ i))

private lemma arakelovFiniteNorm_eq_iSup (w : FinitePlace K) (β : ι → K) :
    arakelovFiniteNorm w β = ⨆ i : ι, w (β i) :=
  Finset.sup'_univ_eq_ciSup fun i => w (β i)

private lemma arakelovFiniteNorm_hasFiniteMulSupport {β : ι → K} (hβ : ∃ i, β i ≠ 0) :
    (fun w : FinitePlace K => arakelovFiniteNorm w β).HasFiniteMulSupport := by
  classical
  have hfin : (⋃ i ∈ Finset.univ.filter (fun i => β i ≠ 0),
      Function.mulSupport (fun w : FinitePlace K => w (β i))).Finite := by
    refine (Finset.univ.filter fun i => β i ≠ 0).finite_toSet.biUnion fun i hi => ?_
    exact FinitePlace.hasFiniteMulSupport (Finset.mem_filter.mp hi).2
  refine hfin.subset fun w hw => ?_
  rw [Function.mem_mulSupport] at hw
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => w (β i))
  have hi₀_ne : β i₀ ≠ 0 := by
    intro h0
    obtain ⟨i₁, hi₁⟩ := hβ
    have hle := Finset.le_sup' (fun i => w (β i)) (Finset.mem_univ i₁)
    rw [hi₀, h0, map_zero] at hle
    exact (FinitePlace.pos_iff.mpr hi₁).not_ge hle
  refine Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_ne⟩, ?_⟩
  rw [Function.mem_mulSupport, ← hi₀]
  exact hw

private lemma arakelovMulHeightPow_pos {β : ι → K} (hβ : ∃ i, β i ≠ 0) :
    0 < arakelovMulHeightPow β := by
  have hinf : 0 < ∏ v : InfinitePlace K, arakelovInfNorm v β ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (arakelovInfNorm_pos v hβ) _
  have hfin : 0 < ∏ᶠ w : FinitePlace K, arakelovFiniteNorm w β := by
    have hs := arakelovFiniteNorm_hasFiniteMulSupport hβ
    rw [finprod_eq_prod _ hs]
    exact Finset.prod_pos fun w _ => arakelovFiniteNorm_pos w hβ
  exact mul_pos hinf hfin

omit [NumberField K] [Nonempty ι] in
private lemma arakelovInfNorm_smul (v : InfinitePlace K) (c : K) (β : ι → K) :
    arakelovInfNorm v (fun i => c * β i) = v c * arakelovInfNorm v β := by
  simp only [arakelovInfNorm, map_mul, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg (v c)), Real.sqrt_sq (apply_nonneg v c)]

private lemma arakelovFiniteNorm_smul (w : FinitePlace K) (c : K) (β : ι → K) :
    arakelovFiniteNorm w (fun i => c * β i) = w c * arakelovFiniteNorm w β := by
  simp only [arakelovFiniteNorm, map_mul]
  exact (Finset.mul₀_sup' (apply_nonneg w c) (fun i => w (β i)) Finset.univ
    Finset.univ_nonempty).symm

/-- Projective invariance of `arakelovMulHeightPow` under nonzero scalar multiplication. -/
public theorem arakelovMulHeightPow_smul {c : K} (hc : c ≠ 0) {β : ι → K} :
    arakelovMulHeightPow (fun i => c * β i) = arakelovMulHeightPow β := by
  by_cases hβ : ∃ i, β i ≠ 0
  · have hfin_c := FinitePlace.hasFiniteMulSupport hc
    have hfin_β := arakelovFiniteNorm_hasFiniteMulSupport hβ
    have hinf : (∏ v : InfinitePlace K, arakelovInfNorm v (fun i => c * β i) ^ v.mult) =
        (∏ v : InfinitePlace K, v c ^ v.mult) *
          (∏ v : InfinitePlace K, arakelovInfNorm v β ^ v.mult) := by
      simp_rw [arakelovInfNorm_smul, mul_pow, Finset.prod_mul_distrib]
    have hfin : (∏ᶠ w : FinitePlace K, arakelovFiniteNorm w (fun i => c * β i)) =
        (∏ᶠ w : FinitePlace K, w c) * (∏ᶠ w : FinitePlace K, arakelovFiniteNorm w β) := by
      simp_rw [arakelovFiniteNorm_smul]
      exact finprod_mul_distrib hfin_c hfin_β
    rw [arakelovMulHeightPow, hinf, hfin]
    calc ((∏ v : InfinitePlace K, v c ^ v.mult) *
          ∏ v : InfinitePlace K, arakelovInfNorm v β ^ v.mult) *
        ((∏ᶠ w : FinitePlace K, w c) * ∏ᶠ w : FinitePlace K, arakelovFiniteNorm w β)
        = ((∏ v : InfinitePlace K, v c ^ v.mult) * ∏ᶠ w : FinitePlace K, w c) *
          ((∏ v : InfinitePlace K, arakelovInfNorm v β ^ v.mult) *
            ∏ᶠ w : FinitePlace K, arakelovFiniteNorm w β) := by ring
      _ = arakelovMulHeightPow β := by rw [NumberField.prod_abs_eq_one hc, one_mul]; rfl
  · have h0 : (fun i => c * β i) = β := funext fun i => by
      have hi : β i = 0 := not_ne_iff.mp fun h => hβ ⟨i, h⟩
      simp [hi]
    rw [h0]

end ArakelovHeight

section DiscriminantBound

variable {K : Type*} [Field K] [NumberField K]

private lemma prod_embeddings_infNorm_sq {ι : Type*} [Fintype ι]
    (e : ι ≃ (K →ₐ[ℚ] ℂ)) (β : ι → K) :
    ∏ j : ι, arakelovInfNorm (InfinitePlace.mk (e j).toRingHom) β ^ 2 =
      (∏ v : InfinitePlace K, arakelovInfNorm v β ^ v.mult) ^ 2 := by
  classical
  have h1 : ∏ j : ι, arakelovInfNorm (InfinitePlace.mk (e j).toRingHom) β ^ 2 =
      ∏ φ : K →+* ℂ, arakelovInfNorm (InfinitePlace.mk φ) β ^ 2 := by
    rw [Fintype.prod_equiv e _ (fun σ : K →ₐ[ℚ] ℂ =>
      arakelovInfNorm (InfinitePlace.mk σ.toRingHom) β ^ 2) (fun _ => rfl)]
    exact (Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun _ => rfl).symm
  rw [h1, ← Finset.prod_fiberwise Finset.univ InfinitePlace.mk
    (fun φ => arakelovInfNorm (InfinitePlace.mk φ) β ^ 2)]
  have hfib : ∀ v : InfinitePlace K,
      (∏ φ ∈ Finset.univ.filter (fun φ : K →+* ℂ => InfinitePlace.mk φ = v),
        arakelovInfNorm (InfinitePlace.mk φ) β ^ 2) =
        (arakelovInfNorm v β ^ 2) ^ v.mult := fun v => by
    rw [Finset.prod_congr rfl (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]),
      Finset.prod_const, InfinitePlace.card_filter_mk_eq]
  rw [Finset.prod_congr rfl fun v _ => hfib v, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, mul_comm 2 v.mult, pow_mul]

private lemma abs_discr_le_prod_infNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ K) :
    letI := b.index_nonempty
    |(Algebra.discr ℚ b : ℝ)| ≤ (∏ v : InfinitePlace K, arakelovInfNorm v b ^ v.mult) ^ 2 := by
  let := b.index_nonempty
  let e : ι ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq <| by
    rw [← Module.finrank_eq_card_basis b, AlgHom.card]
  let M : Matrix ι ι ℂ := (Algebra.embeddingsMatrixReindex ℚ ℂ b e).transpose
  have hdet_sq : |(Algebra.discr ℚ b : ℝ)| = ‖M.det‖ ^ 2 := by
    have hdiscr := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
    have hcast : algebraMap ℚ ℂ (Algebra.discr ℚ b) = (((Algebra.discr ℚ b : ℝ) : ℂ)) :=
      (Complex.ofReal_ratCast _).symm
    rw [hcast] at hdiscr
    have hn := congrArg (‖·‖) hdiscr
    rw [Complex.norm_real, Real.norm_eq_abs, norm_pow] at hn
    simpa [M, Matrix.det_transpose] using hn
  have hM : ‖M.det‖ ^ 2 ≤ ∏ j : ι, ∑ i : ι, ‖M j i‖ ^ 2 := by
    let f := Fintype.equivFin ι
    let M' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := M.submatrix f.symm f.symm
    have hdet' : M'.det = M.det := Matrix.det_submatrix_equiv_self f.symm M
    have hhad := Matrix.hadamard_det_sq_le M'
    rw [hdet'] at hhad
    refine hhad.trans_eq ?_
    rw [← Fintype.prod_equiv f.symm _ (fun j => ∑ i : ι, ‖M j i‖ ^ 2) ?_]
    intro j
    exact Fintype.sum_equiv f.symm _ (fun i => ‖M (f.symm j) i‖ ^ 2) fun _ => rfl
  refine hdet_sq ▸ hM.trans_eq ?_
  have hrow : ∀ j : ι, ∑ i : ι, ‖M j i‖ ^ 2 =
      arakelovInfNorm (InfinitePlace.mk (e j).toRingHom) b ^ 2 := fun j => by
    have hnn : 0 ≤ ∑ i : ι, (InfinitePlace.mk (e j).toRingHom (b i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [arakelovInfNorm, Real.sq_sqrt hnn]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [M, Algebra.embeddingsMatrixReindex, InfinitePlace.apply]
  rw [Finset.prod_congr rfl fun j _ => hrow j]
  exact prod_embeddings_infNorm_sq e b

private lemma discr_integral_cardQuot_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ K) (β₀ : ι → 𝓞 K) (hβ : ∀ i, (β₀ i : K) = b i) :
    let N : Submodule ℤ (𝓞 K) := Submodule.span ℤ (Set.range β₀)
    (Algebra.discr ℚ b : ℚ) = ((Nat.card (𝓞 K ⧸ N) : ℤ) : ℚ) ^ 2 * (NumberField.discr K : ℚ) ∧
      1 ≤ Nat.card (𝓞 K ⧸ N) := by
  let := b.index_nonempty
  have hli : LinearIndependent ℤ β₀ := by
    refine LinearIndependent.of_comp ((Algebra.linearMap (𝓞 K) K).restrictScalars ℤ) ?_
    convert b.linearIndependent.restrict_scalars (smul_left_injective ℤ one_ne_zero) using 1
    ext i
    exact hβ i
  let N : Submodule ℤ (𝓞 K) := Submodule.span ℤ (Set.range β₀)
  let bN : Module.Basis ι ℤ N := Module.Basis.span hli
  have hbN_coe : ((↑) ∘ bN : ι → 𝓞 K) = β₀ :=
    funext fun i => congrArg Subtype.val (Module.Basis.span_apply hli i)
  let e₀ : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ ι := Fintype.equivOfCardEq <| by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank,
      ← Module.finrank_eq_card_basis b]
  let b₀ : Module.Basis ι ℤ (𝓞 K) := (RingOfIntegers.basis K).reindex e₀
  have hcard : (b₀.det β₀).natAbs = Nat.card (𝓞 K ⧸ N) := by
    simpa [hbN_coe] using Submodule.natAbs_det_basis_change b₀ N bN
  have hdiscr_int : Algebra.discr ℤ β₀ = (b₀.det β₀) ^ 2 * NumberField.discr K := by
    calc Algebra.discr ℤ β₀
        = Algebra.discr ℤ (Matrix.vecMul (b₀ : ι → 𝓞 K)
            ((b₀.toMatrix β₀).map (algebraMap ℤ (𝓞 K)))) := by
          rw [Module.Basis.toMatrix_map_vecMul]
      _ = (b₀.toMatrix β₀).det ^ 2 * Algebra.discr ℤ b₀ :=
          Algebra.discr_of_matrix_vecMul b₀ (b₀.toMatrix β₀)
      _ = (b₀.det β₀) ^ 2 * NumberField.discr K := by
          rw [← Module.Basis.det_apply, NumberField.discr_eq_discr K b₀]
  have hdiscr_rat : (Algebra.discr ℤ β₀ : ℚ) = Algebra.discr ℚ b := by
    rw [Algebra.discr_def, Algebra.discr_def, Int.cast_det]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Algebra.coe_trace_int, map_mul, hβ]
  have hdet_ne : b₀.det β₀ ≠ 0 := by
    intro h0
    have hdz : Algebra.discr ℚ b = 0 := by
      rw [← hdiscr_rat, hdiscr_int, h0, zero_pow two_ne_zero, zero_mul, Int.cast_zero]
    exact Algebra.discr_not_zero_of_basis ℚ b hdz
  have hsq_eq : (b₀.det β₀) ^ 2 = (Nat.card (𝓞 K ⧸ N) : ℤ) ^ 2 := by
    rw [← hcard, Int.natAbs_sq]
  refine ⟨?_, ?_⟩
  · rw [← hdiscr_rat, hdiscr_int, hsq_eq, Int.cast_mul, Int.cast_pow]
  · exact hcard ▸ Int.natAbs_pos.mpr hdet_ne

private lemma abs_discr_le_integral_rhs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ K) (β₀ : ι → 𝓞 K) (hβ : ∀ i, (β₀ i : K) = b i) :
    letI := b.index_nonempty
    (|NumberField.discr K| : ℝ) ≤ |(Algebra.discr ℚ b : ℝ)| *
      (∏ᶠ w : FinitePlace K, arakelovFiniteNorm w b) ^ 2 := by
  let := b.index_nonempty
  obtain ⟨hd_eq, hcard_pos⟩ := discr_integral_cardQuot_eq b β₀ hβ
  let N : Submodule ℤ (𝓞 K) := Submodule.span ℤ (Set.range β₀)
  let I : Ideal (𝓞 K) := Ideal.span (Set.range β₀)
  have hNI_sub : N ≤ I.restrictScalars ℤ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span (Set.mem_range_self i)
  have hNI : N.toAddSubgroup ≤ I.toAddSubgroup := hNI_sub
  have hidx_mul := AddSubgroup.relIndex_mul_index hNI
  have hI_idx : I.toAddSubgroup.index = I.absNorm := by
    rw [Ideal.absNorm_apply]
    exact (Submodule.cardQuot_apply (S := I.restrictScalars ℤ)).symm
  have hN_idx : N.toAddSubgroup.index = Nat.card (𝓞 K ⧸ N) := rfl
  have hrel_pos : 1 ≤ N.toAddSubgroup.relIndex I.toAddSubgroup := by
    by_contra h0
    have hrel0 : N.toAddSubgroup.relIndex I.toAddSubgroup = 0 := by omega
    rw [hrel0, zero_mul, hN_idx] at hidx_mul
    have hc0 : Nat.card (𝓞 K ⧸ N) = 0 := hidx_mul.symm
    dsimp only [N] at hc0
    rw [hc0] at hcard_pos
    exact Nat.not_succ_le_zero 0 hcard_pos
  have hβ_nz : ∃ i, β₀ i ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, fun h0 => b.ne_zero i (by have hi := hβ i; rw [h0] at hi; exact hi.symm)⟩
  have hprod_fin := NumberField.absNorm_mul_finprod_finitePlace_eq_one
    (show β₀ ≠ 0 from fun h0 => hβ_nz.choose_spec (congrFun h0 hβ_nz.choose))
  have hfin_eq : (∏ᶠ w : FinitePlace K, arakelovFiniteNorm w b) = (I.absNorm : ℝ)⁻¹ := by
    have h1 : (I.absNorm : ℝ) * ∏ᶠ w : FinitePlace K, arakelovFiniteNorm w b = 1 := by
      simpa only [arakelovFiniteNorm_eq_iSup, hβ] using hprod_fin
    exact eq_inv_of_mul_eq_one_right h1
  have hI_ne : (I.absNorm : ℝ) ≠ 0 := by
    intro h0
    have hbot : I = ⊥ := Ideal.absNorm_eq_zero_iff.mp (by exact_mod_cast h0)
    rw [Ideal.span_eq_bot] at hbot
    obtain ⟨i, hi⟩ := hβ_nz
    exact hi (hbot (β₀ i) (Set.mem_range_self i))
  have hd_real : |(Algebra.discr ℚ b : ℝ)| =
      (Nat.card (𝓞 K ⧸ N) : ℝ) ^ 2 * (|NumberField.discr K| : ℝ) := by
    have h := congrArg (fun q : ℚ => |(q : ℝ)|) hd_eq
    simpa [Rat.cast_mul, Rat.cast_pow, abs_mul, abs_pow] using h
  rw [hfin_eq, hd_real, ← hN_idx, ← hidx_mul, hI_idx]
  push_cast
  calc (|NumberField.discr K| : ℝ)
      ≤ ((N.toAddSubgroup.relIndex I.toAddSubgroup : ℝ) ^ 2) * (|NumberField.discr K| : ℝ) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by exact_mod_cast hrel_pos))
    _ = (((N.toAddSubgroup.relIndex I.toAddSubgroup : ℝ) * (I.absNorm : ℝ)) ^ 2 *
          (|NumberField.discr K| : ℝ)) * (I.absNorm : ℝ)⁻¹ ^ 2 := by
        field_simp [hI_ne]

private lemma exists_clear_denom_basis {ι : Type*} [Finite ι] (b : Module.Basis ι ℚ K) :
    ∃ (a : ℤ) (β₀ : ι → 𝓞 K), a ≠ 0 ∧ ∀ i, (β₀ i : K) = (a : K) * b i := by
  obtain ⟨⟨a, ha⟩, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : ι × Module.Free.ChooseBasisIndex ℤ (𝓞 K) => (integralBasis K).repr (b p.1) p.2)
  have hq : ∀ p : ι × Module.Free.ChooseBasisIndex ℤ (𝓞 K),
      ∃ z : ℤ, (z : ℚ) = (a : ℚ) * (integralBasis K).repr (b p.1) p.2 := fun p => by
    obtain ⟨z, hz⟩ := hc p
    exact ⟨z, by simpa [Algebra.smul_def] using hz⟩
  choose c hcq using hq
  refine ⟨a, fun i => ∑ j, c (i, j) • RingOfIntegers.basis K j, nonZeroDivisors.ne_zero ha,
    fun i => ?_⟩
  rw [RingOfIntegers.coe_eq_algebraMap, map_sum]
  conv_rhs => rw [← (integralBasis K).sum_repr (b i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hK : ((c (i, j) : ℤ) : K) = (a : K) * (((integralBasis K).repr (b i) j : ℚ) : K) := by
    exact_mod_cast hcq (i, j)
  rw [map_zsmul, zsmul_eq_mul, ← RingOfIntegers.coe_eq_algebraMap, hK]
  simp only [RingOfIntegers.basis, integralBasis_apply, Algebra.smul_def, mul_assoc]
  rfl

/-- **Akhtari–Vaaler Proposition 4.1 (eq. (4.12))**, discriminant-Arakelov bound:
for any `ℚ`-basis `b` of `K`, `|discr K| ≤ H(b)^{2d}`. -/
public theorem abs_discr_le_arakelovMulHeightPow_sq {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : Module.Basis ι ℚ K) :
    (|NumberField.discr K| : ℝ) ≤ arakelovMulHeightPow b ^ 2 := by
  classical
  obtain ⟨a, β₀, ha, hβ⟩ := exists_clear_denom_basis b
  have ha_q : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  let u : ℚˣ := Units.mk0 (a : ℚ) ha_q
  let b' : Module.Basis ι ℚ K := b.unitsSMul fun _ => u
  have hb' : ∀ i, b' i = (a : K) * b i := fun i => by
    simp [b', u, Module.Basis.unitsSMul_apply, Units.smul_def, Algebra.smul_def]
  have hβ' : ∀ i, (β₀ i : K) = b' i := fun i => (hβ i).trans (hb' i).symm
  have hlow := abs_discr_le_integral_rhs b' β₀ hβ'
  have hup := abs_discr_le_prod_infNorm_sq b'
  have hfin_nn : 0 ≤ (∏ᶠ w : FinitePlace K, arakelovFiniteNorm w b') ^ 2 := sq_nonneg _
  have hH_le : (|NumberField.discr K| : ℝ) ≤ arakelovMulHeightPow b' ^ 2 := by
    refine hlow.trans ((mul_le_mul_of_nonneg_right hup hfin_nn).trans_eq ?_)
    rw [← mul_pow, arakelovMulHeightPow]
  have haK : (a : K) ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [show (b' : ι → K) = fun i => (a : K) * b i from funext hb',
    arakelovMulHeightPow_smul haK] at hH_le
  exact hH_le

/-- Logarithmic form of **Akhtari–Vaaler Proposition 4.1 (eq. (4.12))**. -/
public theorem log_abs_discr_le_arakelovLogHeight {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : Module.Basis ι ℚ K) :
    Real.log (|NumberField.discr K| : ℝ) ≤
      2 * (Module.finrank ℚ K : ℝ) * arakelovLogHeight b := by
  have hbnz : ∃ i, b i ≠ 0 := ⟨Classical.arbitrary ι, b.ne_zero _⟩
  have hd_pos : (0 : ℝ) < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hH_pos : 0 < arakelovMulHeightPow b := arakelovMulHeightPow_pos hbnz
  have hle := Real.log_le_log hd_pos (abs_discr_le_arakelovMulHeightPow_sq b)
  rw [Real.log_pow, Nat.cast_ofNat] at hle
  have hd_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [arakelovLogHeight, mul_assoc, mul_inv_cancel_left₀ hd_ne]
  exact hle

end DiscriminantBound

section HeightTowers

variable {K : Type*} [Field K] [NumberField K]

private lemma arakelovFiniteNorm_powers (w : FinitePlace K) (α : K) {M : ℕ} (hM : 1 ≤ M) :
    letI : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    arakelovFiniteNorm w (fun i : Fin M => α ^ (i : ℕ)) = max (w α) 1 ^ (M - 1) := by
  let : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  simp only [arakelovFiniteNorm, map_pow]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ => ?_
    exact (pow_le_pow_left₀ (apply_nonneg w α) (le_max_left _ _) _).trans
      (pow_le_pow_right₀ (le_max_right _ _) (Nat.le_pred_of_lt i.isLt))
  · rcases le_total (w α) 1 with hw | hw
    · rw [max_eq_right hw, one_pow]
      have h0 : (⟨0, hM⟩ : Fin M) ∈ Finset.univ := Finset.mem_univ _
      exact Finset.le_sup'_of_le (fun i : Fin M => w α ^ (i : ℕ)) h0 (by simp)
    · rw [max_eq_left hw]
      have hlast : (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M) ∈ Finset.univ := Finset.mem_univ _
      exact Finset.le_sup' (fun i : Fin M => w α ^ (i : ℕ)) hlast

/-- **Akhtari–Vaaler Lemma 5.1 (eq. (5.1))**: for `α : K` and `1 ≤ M`,
`log H(1, α, ..., α^{M-1}) ≤ (1 / 2) * log M + (M - 1) * h(α)`. -/
public theorem arakelovLogHeight_powers_le (α : K) {M : ℕ} (hM : 1 ≤ M) :
    letI : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    arakelovLogHeight (fun i : Fin M => α ^ (i : ℕ)) ≤
      (1 / 2 : ℝ) * Real.log M + ((M : ℝ) - 1) * NumberField.absLogHeight₁ α := by
  let : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  let a : Fin M → K := fun i => α ^ (i : ℕ)
  have ha0 : ∃ i, a i ≠ 0 := ⟨⟨0, hM⟩, by simp [a]⟩
  have hinf : ∀ v : InfinitePlace K,
      arakelovInfNorm v a ≤ Real.sqrt M * max (v α) 1 ^ (M - 1) := fun v => by
    have hsum : ∑ i : Fin M, v (a i) ^ 2 ≤ (M : ℝ) * (max (v α) 1 ^ (M - 1)) ^ 2 := by
      calc ∑ i : Fin M, v (a i) ^ 2
          ≤ ∑ _i : Fin M, (max (v α) 1 ^ (M - 1)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [show a i = α ^ (i : ℕ) from rfl, map_pow]
            have hle : v α ^ (i : ℕ) ≤ max (v α) 1 ^ (M - 1) :=
              (pow_le_pow_left₀ (apply_nonneg v α) (le_max_left _ _) _).trans
                (pow_le_pow_right₀ (le_max_right _ _) (Nat.le_pred_of_lt i.isLt))
            exact pow_le_pow_left₀ (pow_nonneg (apply_nonneg v α) _) hle 2
        _ = (M : ℝ) * (max (v α) 1 ^ (M - 1)) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc arakelovInfNorm v a = Real.sqrt (∑ i : Fin M, v (a i) ^ 2) := rfl
      _ ≤ Real.sqrt ((M : ℝ) * (max (v α) 1 ^ (M - 1)) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt M * max (v α) 1 ^ (M - 1) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg M), Real.sqrt_sq (by positivity)]
  have hprod_inf : (∏ v : InfinitePlace K, arakelovInfNorm v a ^ v.mult) ≤
      Real.sqrt M ^ Module.finrank ℚ K *
        (∏ v : InfinitePlace K, max (v α) 1 ^ v.mult) ^ (M - 1) := by
    calc ∏ v : InfinitePlace K, arakelovInfNorm v a ^ v.mult
        ≤ ∏ v : InfinitePlace K, (Real.sqrt M * max (v α) 1 ^ (M - 1)) ^ v.mult :=
          Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (arakelovInfNorm_nonneg _ _) _)
            (fun v _ => pow_le_pow_left₀ (arakelovInfNorm_nonneg _ _) (hinf v) _)
      _ = (∏ v : InfinitePlace K, Real.sqrt M ^ v.mult) *
            ∏ v : InfinitePlace K, (max (v α) 1 ^ (M - 1)) ^ v.mult := by
          simp_rw [mul_pow, Finset.prod_mul_distrib]
      _ = Real.sqrt M ^ Module.finrank ℚ K *
            (∏ v : InfinitePlace K, max (v α) 1 ^ v.mult) ^ (M - 1) := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          rw [← Finset.prod_pow]
          exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, mul_comm, pow_mul]
  have hfin_1 : (fun w : FinitePlace K => max (w α) 1).HasFiniteMulSupport := by
    by_cases hα : α = 0
    · simpa [hα] using Function.hasFiniteMulSupport_one
    · exact (FinitePlace.hasFiniteMulSupport hα).subset fun w hw h1 => hw (by simp [h1])
  have hfin_pow : (∏ᶠ w : FinitePlace K, arakelovFiniteNorm w a) =
      (∏ᶠ w : FinitePlace K, max (w α) 1) ^ (M - 1) := by
    dsimp only [a]
    simp_rw [fun w => arakelovFiniteNorm_powers w α hM]
    exact (finprod_pow hfin_1 (M - 1)).symm
  have hfin_nn : 0 ≤ (∏ᶠ w : FinitePlace K, max (w α) 1) ^ (M - 1) :=
    pow_nonneg (finprod_nonneg fun _ => le_trans zero_le_one (le_max_right _ _)) _
  have hmul_bd : arakelovMulHeightPow a ≤
      Real.sqrt M ^ Module.finrank ℚ K * Height.mulHeight₁ α ^ (M - 1) := by
    rw [arakelovMulHeightPow, hfin_pow, NumberField.mulHeight₁_eq α, mul_pow]
    calc (∏ v : InfinitePlace K, arakelovInfNorm v a ^ v.mult) *
          (∏ᶠ w : FinitePlace K, max (w α) 1) ^ (M - 1)
        ≤ (Real.sqrt M ^ Module.finrank ℚ K *
            (∏ v : InfinitePlace K, max (v α) 1 ^ v.mult) ^ (M - 1)) *
            (∏ᶠ w : FinitePlace K, max (w α) 1) ^ (M - 1) :=
          mul_le_mul_of_nonneg_right hprod_inf hfin_nn
      _ = _ := by ring
  have hd_pos : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  have hlog := Real.log_le_log (arakelovMulHeightPow_pos ha0) hmul_bd
  rw [Real.log_mul (pow_ne_zero _ hsqrt_pos.ne')
      (pow_ne_zero _ (Height.mulHeight₁_pos α).ne'),
    Real.log_pow, Real.log_pow, Real.log_sqrt (Nat.cast_nonneg M)] at hlog
  rw [arakelovLogHeight, absLogHeight₁_eq_logHeight₁_div, Height.logHeight₁_eq_log_mulHeight₁]
  have hM_sub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM, Nat.cast_one]
  rw [hM_sub] at hlog
  calc (Module.finrank ℚ K : ℝ)⁻¹ * Real.log (arakelovMulHeightPow a)
      ≤ (Module.finrank ℚ K : ℝ)⁻¹ *
          (Module.finrank ℚ K * ((1 / 2 : ℝ) * Real.log M) +
            ((M : ℝ) - 1) * Real.log (Height.mulHeight₁ α)) := by
        refine mul_le_mul_of_nonneg_left (hlog.trans_eq ?_) (by positivity)
        ring
    _ = (1 / 2 : ℝ) * Real.log M +
          ((M : ℝ) - 1) * (Real.log (Height.mulHeight₁ α) / Module.finrank ℚ K) := by
        field_simp [hd_pos.ne']

/-- **Akhtari–Vaaler Lemma 5.2 (eq. (5.7))**: for any finite sequence `α : Fin M → K`, the
monomials `∏ m, α m ^ (f m : ℕ)` (`0 ≤ f m < N m`) form a `ℚ`-basis of `ℚ(α₀, ..., α_{M-1})`
with `∏ m, N m = [ℚ(α₀, ..., α_{M-1}) : ℚ]`. -/
public theorem towerBasis :
    ∀ (M : ℕ) (α : Fin M → K),
      ∃ (N : Fin M → ℕ), (∀ m, 1 ≤ N m) ∧ ∃
        (b : Module.Basis (∀ m : Fin M, Fin (N m)) ℚ
          ↥(IntermediateField.adjoin ℚ (Set.range α))),
        (∀ f, ((b f : ↥(IntermediateField.adjoin ℚ (Set.range α))) : K) =
          ∏ m : Fin M, α m ^ (f m : ℕ)) ∧
        ∏ m : Fin M, N m = Module.finrank ℚ ↥(IntermediateField.adjoin ℚ (Set.range α))
  | 0, α => by
    refine ⟨Fin.elim0, fun m => m.elim0, ?_, fun f => ?_, ?_⟩
    · have hadj : IntermediateField.adjoin ℚ (Set.range α) = ⊥ := by
        rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
      let e0 := (IntermediateField.botEquiv ℚ K).symm.trans (IntermediateField.equivOfEq hadj.symm)
      exact (Module.Basis.singleton (∀ m : Fin 0, Fin (Fin.elim0 m)) ℚ).map e0.toLinearEquiv
    · simp [Finset.prod_empty]
    · rw [Set.range_eq_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot]
      simp
  | M + 1, α => by
    let α' : Fin M → K := Fin.init α
    let a : K := α (Fin.last M)
    obtain ⟨N', hN', b', hb', hdeg'⟩ := towerBasis M α'
    let F' : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range α')
    let F : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range α)
    let E : IntermediateField F' K := IntermediateField.adjoin F' ({a} : Set K)
    have hEF : E.restrictScalars ℚ = F := by
      dsimp only [E, F', F]
      rw [IntermediateField.restrictScalars_adjoin, Set.union_singleton,
        IntermediateField.adjoin_insert_adjoin, ← Fin.range_snoc, Fin.snoc_init_self]
    let ha_int : IsIntegral F' a := IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic a)
    let pb : PowerBasis F' E := IntermediateField.adjoin.powerBasis ha_int
    have hpb_dim : 1 ≤ pb.dim := by
      have hdim : pb.dim = (minpoly F' a).natDegree :=
        IntermediateField.adjoin.powerBasis_dim ha_int
      rw [hdim]
      exact minpoly.natDegree_pos ha_int
    let N : Fin (M + 1) → ℕ := Fin.snoc N' pb.dim
    have hN_cast : ∀ j : Fin M, N j.castSucc = N' j := fun j => by simp [N, Fin.snoc_castSucc]
    have hN_last : N (Fin.last M) = pb.dim := by simp [N, Fin.snoc_last]
    have hN : ∀ m, 1 ≤ N m :=
      Fin.lastCases (hN_last.symm ▸ hpb_dim) fun j => (hN_cast j).symm ▸ hN' j
    let eqv : (∀ m : Fin (M + 1), Fin (N m)) ≃
        ((∀ j : Fin M, Fin (N' j)) × Fin pb.dim) :=
      (Fin.snocEquiv fun m => Fin (N m)).symm.trans <| (Equiv.prodComm _ _).trans <|
        Equiv.prodCongr (Equiv.piCongrRight fun j => finCongr (hN_cast j)) (finCongr hN_last)
    let eEF : E ≃ₐ[ℚ] F := IntermediateField.equivOfEq hEF
    let b : Module.Basis (∀ m : Fin (M + 1), Fin (N m)) ℚ F :=
      ((b'.smulTower pb.basis).reindex eqv.symm).map eEF.toLinearEquiv
    refine ⟨N, hN, b, fun f => ?_, ?_⟩
    · have hcoe : ((b f : F) : K) =
          ((b' (fun j => finCongr (hN_cast j) (f j.castSucc)) : F') : K) *
            (pb.basis (finCongr hN_last (f (Fin.last M))) : K) := by
        simp only [b, Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_symm, eqv,
          Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodCongr_apply,
          Fin.snocEquiv_symm_apply, Module.Basis.smulTower_apply, eEF, Algebra.smul_def]
        rfl
      have hpb_val : (pb.basis (finCongr hN_last (f (Fin.last M))) : K) =
          a ^ (f (Fin.last M) : ℕ) := by
        rw [pb.basis_eq_pow]
        simp [pb, IntermediateField.adjoin.powerBasis_gen]
      rw [hcoe, hb', hpb_val, Fin.prod_univ_castSucc]
      simp [α', a, Fin.init]
    · rw [Module.finrank_eq_card_basis b, Fintype.card_pi]
      simp [N]

private lemma arakelovFiniteNorm_tower_step (w : FinitePlace K) {M : ℕ} (α : Fin (M + 1) → K)
    {N : Fin (M + 1) → ℕ} (hN : ∀ m, 1 ≤ N m) :
    letI : ∀ m, Nonempty (Fin (N m)) := fun m => Fin.pos_iff_nonempty.mp (hN m)
    arakelovFiniteNorm w (fun f : ∀ m : Fin (M + 1), Fin (N m) => ∏ m, α m ^ (f m : ℕ)) =
      arakelovFiniteNorm w (fun f' : ∀ j : Fin M, Fin (N j.castSucc) =>
        ∏ j, α j.castSucc ^ (f' j : ℕ)) *
      arakelovFiniteNorm w (fun k : Fin (N (Fin.last M)) => α (Fin.last M) ^ (k : ℕ)) := by
  let : ∀ m, Nonempty (Fin (N m)) := fun m => Fin.pos_iff_nonempty.mp (hN m)
  simp only [arakelovFiniteNorm]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun f _ => ?_
    rw [Fin.prod_univ_castSucc, map_mul]
    exact mul_le_mul
      (Finset.le_sup' (fun (f' : ∀ j : Fin M, Fin (N (Fin.castSucc j))) =>
        w (∏ j : Fin M, α (Fin.castSucc j) ^ (f' j : ℕ)))
        (Finset.mem_univ (fun j : Fin M => f (Fin.castSucc j))))
      (Finset.le_sup' (fun k : Fin (N (Fin.last M)) =>
        w (α (Fin.last M) ^ (k : ℕ))) (Finset.mem_univ (f (Fin.last M))))
      (apply_nonneg w _)
      (Finset.le_sup'_of_le (fun (f' : ∀ j : Fin M, Fin (N (Fin.castSucc j))) =>
        w (∏ j : Fin M, α (Fin.castSucc j) ^ (f' j : ℕ)))
        (Finset.mem_univ fun j => ⟨0, hN (Fin.castSucc j)⟩) (apply_nonneg w _))
  · obtain ⟨f'₀, _, hf'₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun f' : ∀ j : Fin M, Fin (N j.castSucc) => w (∏ j, α j.castSucc ^ (f' j : ℕ)))
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k : Fin (N (Fin.last M)) => w (α (Fin.last M) ^ (k : ℕ)))
    let f₀ : ∀ m : Fin (M + 1), Fin (N m) :=
      Fin.lastCases (motive := fun m => Fin (N m)) k₀ f'₀
    rw [hf'₀, hk₀, ← map_mul]
    have hprod : (∏ j : Fin M, α j.castSucc ^ (f'₀ j : ℕ)) * α (Fin.last M) ^ (k₀ : ℕ) =
        ∏ m : Fin (M + 1), α m ^ (f₀ m : ℕ) := by
      rw [Fin.prod_univ_castSucc]
      simp [f₀]
    rw [hprod]
    exact Finset.le_sup' (fun x : ∀ m : Fin (M + 1), Fin (N m) => w (∏ m, α m ^ (x m : ℕ)))
      (Finset.mem_univ f₀)

omit [NumberField K] in
private lemma arakelovInfNorm_tower_step (v : InfinitePlace K) {M : ℕ} (α : Fin (M + 1) → K)
    {N : Fin (M + 1) → ℕ} (hN : ∀ m, 1 ≤ N m) :
    letI : ∀ m, Nonempty (Fin (N m)) := fun m => Fin.pos_iff_nonempty.mp (hN m)
    arakelovInfNorm v (fun f : ∀ m : Fin (M + 1), Fin (N m) => ∏ m, α m ^ (f m : ℕ)) =
      arakelovInfNorm v (fun f' : ∀ j : Fin M, Fin (N j.castSucc) =>
        ∏ j, α j.castSucc ^ (f' j : ℕ)) *
      arakelovInfNorm v (fun k : Fin (N (Fin.last M)) => α (Fin.last M) ^ (k : ℕ)) := by
  let : ∀ m, Nonempty (Fin (N m)) := fun m => Fin.pos_iff_nonempty.mp (hN m)
  simp only [arakelovInfNorm]
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  congr 1
  rw [← (Fin.snocEquiv fun m => Fin (N m)).sum_comp, Fintype.sum_prod_type]
  simp_rw [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    map_mul, mul_pow, ← Finset.sum_mul]
  rw [← Finset.mul_sum]

/-- **Akhtari–Vaaler Lemma 5.3 multiplicative product identity (eq. (5.12))**:
the Arakelov height of the tensor-product monomials factors as the product of the power heights. -/
public theorem arakelovMulHeightPow_tower :
    ∀ {M : ℕ} (α : Fin M → K) (N : Fin M → ℕ) (hN : ∀ m, 1 ≤ N m),
      letI : ∀ m, Nonempty (Fin (N m)) := fun m => Fin.pos_iff_nonempty.mp (hN m)
      arakelovMulHeightPow (fun f : ∀ m : Fin M, Fin (N m) => ∏ m, α m ^ (f m : ℕ)) =
        ∏ m : Fin M, arakelovMulHeightPow (fun k : Fin (N m) => α m ^ (k : ℕ))
  | 0, α, N, hN => by
    have hprod0 : (fun f : ∀ m : Fin 0, Fin (N m) => ∏ m, α m ^ (f m : ℕ)) = fun _ => 1 :=
      funext fun _ => Finset.prod_empty
    rw [hprod0, arakelovMulHeightPow]
    have hinf : (∏ v : InfinitePlace K,
        arakelovInfNorm v (fun _ : ∀ m : Fin 0, Fin (N m) => (1 : K)) ^ v.mult) = 1 := by
      refine Finset.prod_eq_one fun v _ => ?_
      simp [arakelovInfNorm]
    have hfin : (∏ᶠ w : FinitePlace K,
        arakelovFiniteNorm w (fun _ : ∀ m : Fin 0, Fin (N m) => (1 : K))) = 1 := by
      have : ∀ w : FinitePlace K,
          arakelovFiniteNorm w (fun _ : ∀ m : Fin 0, Fin (N m) => (1 : K)) = 1 :=
        fun w => by simp [arakelovFiniteNorm]
      simp [this]
    rw [hinf, hfin, one_mul, Fin.prod_univ_zero]
  | M + 1, α, N, hN => by
    let : ∀ m, Nonempty (Fin (N m)) := fun m => Fin.pos_iff_nonempty.mp (hN m)
    let α' : Fin M → K := fun j => α j.castSucc
    let N' : Fin M → ℕ := fun j => N j.castSucc
    have hN' : ∀ j, 1 ≤ N' j := fun j => hN j.castSucc
    let : ∀ j, Nonempty (Fin (N' j)) := fun j => Fin.pos_iff_nonempty.mp (hN' j)
    have ih := arakelovMulHeightPow_tower α' N' hN'
    have hfin_supp₁ : (fun w : FinitePlace K => arakelovFiniteNorm w
        (fun f' : ∀ j : Fin M, Fin (N' j) => ∏ j, α' j ^ (f' j : ℕ))).HasFiniteMulSupport :=
      arakelovFiniteNorm_hasFiniteMulSupport ⟨fun j => ⟨0, hN' j⟩, by simp⟩
    have hfin_supp₂ : (fun w : FinitePlace K => arakelovFiniteNorm w
        (fun k : Fin (N (Fin.last M)) => α (Fin.last M) ^ (k : ℕ))).HasFiniteMulSupport :=
      arakelovFiniteNorm_hasFiniteMulSupport ⟨⟨0, hN (Fin.last M)⟩, by simp⟩
    rw [Fin.prod_univ_castSucc, ← ih, arakelovMulHeightPow, arakelovMulHeightPow,
      arakelovMulHeightPow]
    simp_rw [arakelovInfNorm_tower_step _ α hN, mul_pow, Finset.prod_mul_distrib,
      arakelovFiniteNorm_tower_step _ α hN]
    rw [finprod_mul_distrib hfin_supp₁ hfin_supp₂]
    ring

/-- **Akhtari–Vaaler Lemma 5.3 logarithmic bound (eq. (5.13))**. -/
public theorem arakelovLogHeight_tower_le {M : ℕ} (α : Fin M → K) (N : Fin M → ℕ)
    (hN : ∀ m, 1 ≤ N m) :
    letI : ∀ m, Nonempty (Fin (N m)) := fun m => Fin.pos_iff_nonempty.mp (hN m)
    arakelovLogHeight (fun f : ∀ m : Fin M, Fin (N m) => ∏ m, α m ^ (f m : ℕ)) ≤
      (1 / 2 : ℝ) * Real.log (∏ m : Fin M, (N m : ℝ)) +
        ∑ m : Fin M, ((N m : ℝ) - 1) * NumberField.absLogHeight₁ (α m) := by
  let : ∀ m, Nonempty (Fin (N m)) := fun m => Fin.pos_iff_nonempty.mp (hN m)
  have hpos : ∀ m : Fin M, 0 < arakelovMulHeightPow (fun k : Fin (N m) => α m ^ (k : ℕ)) :=
    fun m => arakelovMulHeightPow_pos ⟨⟨0, hN m⟩, by simp⟩
  have hlog : arakelovLogHeight (fun f : ∀ m : Fin M, Fin (N m) => ∏ m, α m ^ (f m : ℕ)) =
      ∑ m : Fin M, arakelovLogHeight (fun k : Fin (N m) => α m ^ (k : ℕ)) := by
    rw [arakelovLogHeight, arakelovMulHeightPow_tower α N hN,
      Real.log_prod fun m _ => (hpos m).ne', Finset.mul_sum]
    rfl
  rw [hlog, Real.log_prod fun m _ => Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hN m)),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => arakelovLogHeight_powers_le (α m) (hN m)

/-- Combined Proposition 4.1 + Lemmas 5.2–5.3 bound: if `α : Fin M → K` generates `K` over `ℚ`,
then `log |discr K| ≤ [K : ℚ] * log [K : ℚ] + 2 * [K : ℚ] * ∑ m, (N m - 1) * h(α m)`. -/
public theorem log_abs_discr_tower_le {M : ℕ} (α : Fin M → K)
    (hgen : IntermediateField.adjoin ℚ (Set.range α) = ⊤) :
    ∃ (N : Fin M → ℕ), (∀ m, 1 ≤ N m) ∧ ∏ m : Fin M, N m = Module.finrank ℚ K ∧
      Real.log (|NumberField.discr K| : ℝ) ≤
        (Module.finrank ℚ K : ℝ) * Real.log (Module.finrank ℚ K) +
          2 * (Module.finrank ℚ K : ℝ) *
            ∑ m : Fin M, ((N m : ℝ) - 1) * NumberField.absLogHeight₁ (α m) := by
  obtain ⟨N, hN, b, hb, hprod⟩ := towerBasis M α
  let : ∀ m, Nonempty (Fin (N m)) := fun m => Fin.pos_iff_nonempty.mp (hN m)
  let bK : Module.Basis (∀ m : Fin M, Fin (N m)) ℚ K :=
    b.map ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv).toLinearEquiv
  have hbK : ∀ f, bK f = ∏ m, α m ^ (f m : ℕ) := fun f => hb f
  have hd_le := log_abs_discr_le_arakelovLogHeight bK
  have hlog_le := arakelovLogHeight_tower_le α N hN
  have hfin_top : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ (Set.range α)) =
      Module.finrank ℚ K := by
    rw [hgen, IntermediateField.finrank_top']
  have hprod_eq : (∏ m : Fin M, (N m : ℝ)) = Module.finrank ℚ K := by
    have := congrArg (Nat.cast (R := ℝ)) (hprod.trans hfin_top)
    simpa [Nat.cast_prod] using this
  rw [hprod_eq] at hlog_le
  have hbK_fun : (bK : (∀ m : Fin M, Fin (N m)) → K) = fun f => ∏ m, α m ^ (f m : ℕ) :=
    funext hbK
  rw [hbK_fun] at hd_le
  refine ⟨N, hN, hprod.trans hfin_top, ?_⟩
  calc Real.log (|NumberField.discr K| : ℝ)
      ≤ 2 * (Module.finrank ℚ K : ℝ) *
          arakelovLogHeight (fun f : ∀ m : Fin M, Fin (N m) => ∏ m, α m ^ (f m : ℕ)) := hd_le
    _ ≤ 2 * (Module.finrank ℚ K : ℝ) * ((1 / 2 : ℝ) * Real.log (Module.finrank ℚ K) +
          ∑ m : Fin M, ((N m : ℝ) - 1) * NumberField.absLogHeight₁ (α m)) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = (Module.finrank ℚ K : ℝ) * Real.log (Module.finrank ℚ K) +
          2 * (Module.finrank ℚ K : ℝ) *
            ∑ m : Fin M, ((N m : ℝ) - 1) * NumberField.absLogHeight₁ (α m) := by ring

/-- **Akhtari–Vaaler eq. (5.17)**: for `α : K` of degree `m = [ℚ(α) : ℚ] ≥ 2`,
`log (|discr ℚ(α)| / m^m) / (2 * m * (m - 1)) ≤ h(α)`. -/
public theorem absLogHeight₁_ge_discr_div (α : K)
    (hm : 2 ≤ (minpoly ℚ α).natDegree) :
    let F := IntermediateField.adjoin ℚ ({α} : Set K)
    letI : Module.Finite ℚ F := Module.Finite.left ℚ F K
    letI : NumberField F := ⟨⟩
    Real.log ((|NumberField.discr F| : ℝ) /
      ((minpoly ℚ α).natDegree : ℝ) ^ (minpoly ℚ α).natDegree) /
        (2 * ((minpoly ℚ α).natDegree : ℝ) * (((minpoly ℚ α).natDegree : ℝ) - 1)) ≤
      NumberField.absLogHeight₁ α := by
  extract_lets F
  set m : ℕ := (minpoly ℚ α).natDegree
  let aF : F := ⟨α, IntermediateField.subset_adjoin _ _ rfl⟩
  let β : Fin 1 → F := fun _ => aF
  have hgen : IntermediateField.adjoin ℚ (Set.range β) = (⊤ : IntermediateField ℚ F) := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have h1 : x ∈ (IntermediateField.adjoin ℚ (Set.range β)).map F.val := by
      have hsub : IntermediateField.adjoin ℚ ({α} : Set K) ≤
          (IntermediateField.adjoin ℚ (Set.range β)).map F.val := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro _ rfl
        exact ⟨aF, IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩, rfl⟩
      exact hsub hx
    obtain ⟨y, hy, hyx⟩ := h1
    have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact hy_eq ▸ hy
  obtain ⟨N, hN, hprod, hd⟩ := log_abs_discr_tower_le β hgen
  have hm_eq : Module.finrank ℚ F = m :=
    IntermediateField.adjoin.finrank (IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic α))
  have hN0 : N 0 = m := by simpa [Fin.prod_univ_one, hm_eq] using hprod
  have h_h : NumberField.absLogHeight₁ aF = NumberField.absLogHeight₁ α := by
    simpa [NumberField.absLogHeight₁, aF] using
      (congrArg Real.log (absMulHeight₁_map F.val.toRingHom aF)).symm
  rw [Fin.sum_univ_one, hN0, hm_eq, h_h] at hd
  have hd_pos : (0 : ℝ) < |(NumberField.discr F : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
  have hm_r : (2 : ℝ) ≤ m := by cast_linarith [hm]
  rw [Real.log_div hd_pos.ne' (pow_ne_zero m (by positivity)), Real.log_pow]
  rw [div_le_iff₀ (by nlinarith)]
  linarith

end HeightTowers

section UnitLatticeMinkowski

open NumberField.Units NumberField.Units.dirichletUnitTheorem Function

open Classical in
/-- The height seminorm on `Units.dirichletUnitTheorem.logSpace K` corresponding to
`[K : ℚ] * absLogHeight₁`: `p(y) = (1 / 2) * (|∑ w, y w| + ∑ w, |y w|)`. -/
@[expose] public noncomputable def unitHeightSeminorm (K : Type*) [Field K] [NumberField K] :
    Seminorm ℝ (logSpace K) :=
  { toFun := fun y => (1 / 2 : ℝ) * (|∑ w, y w| + ∑ w, |y w|)
    map_zero' := by simp
    add_le' := fun x y => by
      have h1 : |∑ w, (x w + y w)| ≤ |∑ w, x w| + |∑ w, y w| := by
        rw [Finset.sum_add_distrib]
        exact abs_add_le _ _
      have h2 : ∑ w, |x w + y w| ≤ ∑ w, |x w| + ∑ w, |y w| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun w _ => abs_add_le (x w) (y w)
      simp only [Pi.add_apply]
      linarith
    neg' := fun x => by simp [Finset.sum_neg_distrib]
    smul' := fun c x => by
      rw [Real.norm_eq_abs]
      have h1 : |∑ w, c * x w| = |c| * |∑ w, x w| := by
        rw [← Finset.mul_sum, abs_mul]
      have h2 : ∑ w, |c * x w| = |c| * ∑ w, |x w| := by
        simp_rw [abs_mul, ← Finset.mul_sum]
      simp only [Pi.smul_apply, smul_eq_mul, h1, h2]
      ring }

private lemma unitHeightSeminorm_eq_zero (K : Type*) [Field K] [NumberField K]
    {y : logSpace K} (hy : unitHeightSeminorm K y = 0) : y = 0 := by
  classical
  have hsum0 : ∑ w, |y w| = 0 := by
    have h1 := abs_nonneg (∑ w, y w)
    have h2 : 0 ≤ ∑ w, |y w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    change (1 / 2 : ℝ) * (|∑ w, y w| + ∑ w, |y w|) = 0 at hy
    linarith
  ext w
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _] at hsum0
  exact abs_eq_zero.mp (hsum0 w (Finset.mem_univ w))

/-- On the image of a unit `u : (𝓞 K)ˣ` under `logEmbedding`, the height seminorm equals
`[K : ℚ] * NumberField.absLogHeight₁ (u : K)`. -/
public theorem unitHeightSeminorm_logEmbedding (K : Type*) [Field K] [NumberField K]
    (u : (𝓞 K)ˣ) :
    unitHeightSeminorm K (logEmbedding K (Additive.ofMul u)) =
      (Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (u : K) := by
  classical
  have hmult_pos : ∀ v : InfinitePlace K, (0 : ℝ) < v.mult := fun v => by
    exact_mod_cast v.mult_pos
  have hw0 : |∑ w, logEmbedding K (Additive.ofMul u) w| =
      ((w₀ : InfinitePlace K).mult : ℝ) * |Real.log ((w₀ : InfinitePlace K) (u : K))| := by
    rw [sum_logEmbedding_component, abs_mul, abs_neg, abs_of_pos (hmult_pos w₀)]
  have hothers : ∑ w : {w : InfinitePlace K // w ≠ w₀},
      |logEmbedding K (Additive.ofMul u) w| =
      ∑ w : {w : InfinitePlace K // w ≠ w₀}, (w.val.mult : ℝ) * |Real.log (w.val (u : K))| := by
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [logEmbedding_component, abs_mul, abs_of_pos (hmult_pos w.val)]
  have hsplit : ∑ v : InfinitePlace K, (v.mult : ℝ) * |Real.log (v (u : K))| =
      ((w₀ : InfinitePlace K).mult : ℝ) * |Real.log ((w₀ : InfinitePlace K) (u : K))| +
        ∑ w : {w : InfinitePlace K // w ≠ w₀}, (w.val.mult : ℝ) * |Real.log (w.val (u : K))| := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun v : InfinitePlace K => (v.mult : ℝ) * |Real.log (v (u : K))|)
      (Finset.mem_univ (w₀ : InfinitePlace K))]
    congr 1
    rw [← Finset.sum_coe_sort (Finset.univ.erase (w₀ : InfinitePlace K))]
    let e_w : ↥(Finset.univ.erase (w₀ : InfinitePlace K)) ≃
        {w : InfinitePlace K // w ≠ w₀} :=
      Equiv.subtypeEquiv (Equiv.refl _) (fun _ => by simp)
    exact Fintype.sum_equiv e_w _ _ (fun _ => rfl)
  have hfin_one : ∀ w : FinitePlace K, w (u : K) = 1 := fun w => by
    have h1 : w (u : K) ≤ 1 := by
      simpa [FinitePlace.norm_embedding_eq] using FinitePlace.norm_le_one K w.maximalIdeal u
    have h2 : w ((u⁻¹ : (𝓞 K)ˣ) : K) ≤ 1 := by
      simpa [FinitePlace.norm_embedding_eq] using
        FinitePlace.norm_le_one K w.maximalIdeal ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
    have hmul : w (u : K) * w ((u⁻¹ : (𝓞 K)ˣ) : K) = 1 := by
      rw [← map_mul, show (u : K) * ((u⁻¹ : (𝓞 K)ˣ) : K) = 1 by norm_cast; simp, map_one]
    have hp : 0 ≤ w (u : K) := apply_nonneg w _
    have hp2 : 0 ≤ w ((u⁻¹ : (𝓞 K)ˣ) : K) := apply_nonneg w _
    nlinarith
  have hH_eq : Height.mulHeight₁ (u : K) = ∏ v : InfinitePlace K, max (v (u : K)) 1 ^ v.mult := by
    rw [NumberField.mulHeight₁_eq]
    have : (∏ᶠ w : FinitePlace K, max (w (u : K)) 1) = 1 := by simp [hfin_one]
    rw [this, mul_one]
  have hmax_pos : ∀ v : InfinitePlace K, 0 < max (v (u : K)) 1 ^ v.mult :=
    fun v => pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
  have hlog_eq : (Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (u : K) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * max (Real.log (v (u : K))) 0 := by
    rw [absLogHeight₁_eq_logHeight₁_div,
      mul_div_cancel₀ _ (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'),
      Height.logHeight₁_eq_log_mulHeight₁, hH_eq, Real.log_prod fun v _ => (hmax_pos v).ne']
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Real.log_pow]
    congr 1
    have hv_pos : 0 < v (u : K) := InfinitePlace.pos_iff.mpr (by simp)
    rcases le_total (v (u : K)) 1 with hv1 | hv1
    · rw [max_eq_right hv1, Real.log_one, max_eq_right (Real.log_nonpos hv_pos.le hv1)]
    · rw [max_eq_left hv1, max_eq_left (Real.log_nonneg hv1)]
  have hsum_zero := sum_mult_mul_log u
  have hmax_id : ∑ v : InfinitePlace K, (v.mult : ℝ) * max (Real.log (v (u : K))) 0 =
      (1 / 2 : ℝ) * ∑ v : InfinitePlace K, (v.mult : ℝ) * |Real.log (v (u : K))| := by
    have hpt : ∀ v : InfinitePlace K, (v.mult : ℝ) * max (Real.log (v (u : K))) 0 =
        (1 / 2 : ℝ) * ((v.mult : ℝ) * |Real.log (v (u : K))| +
          (v.mult : ℝ) * Real.log (v (u : K))) := fun v => by
      rcases le_total (Real.log (v (u : K))) 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, abs_of_nonneg h]; ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_zero, add_zero]
  change (1 / 2 : ℝ) * (|∑ w, logEmbedding K (Additive.ofMul u) w| +
      ∑ w, |logEmbedding K (Additive.ofMul u) w|) = _
  rw [hw0, hothers, ← hsplit, ← hmax_id, hlog_eq]

private lemma isClosed_nonneg_pi {ι : Type*} : IsClosed {x : ι → ℝ | ∀ i, 0 ≤ x i} := by
  rw [show {x : ι → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : ι, {x | 0 ≤ x i} by ext; simp]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

private def simplexSet (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ R}

private lemma simplexSet_isClosed (n : ℕ) (R : ℝ) : IsClosed (simplexSet n R) :=
  isClosed_nonneg_pi.inter
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

private lemma volume_simplexSet :
    ∀ (n : ℕ) {R : ℝ}, 0 ≤ R →
      (volume : Measure (Fin n → ℝ)) (simplexSet n R) = ENNReal.ofReal (R ^ n / (n.factorial : ℝ))
  | 0, R, hR => by
    have hset : simplexSet 0 R = Set.univ := by ext x; simp [simplexSet, hR]
    rw [hset, volume_pi, Measure.pi_univ]
    simp
  | n + 1, R, hR => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    let S : Set (ℝ × (Fin n → ℝ)) :=
      {p | p.1 ∈ Set.Icc 0 R ∧ p.2 ∈ simplexSet n (R - p.1)}
    have hS_closed : IsClosed S := by
      have h1 : IsClosed {p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Icc 0 R} :=
        isClosed_Icc.preimage continuous_fst
      have h2 : IsClosed {p : ℝ × (Fin n → ℝ) | ∀ i, 0 ≤ p.2 i} :=
        isClosed_nonneg_pi.preimage continuous_snd
      have h3 : IsClosed {p : ℝ × (Fin n → ℝ) | ∑ i : Fin n, p.2 i + p.1 ≤ R} :=
        isClosed_le ((continuous_finsetSum _ fun i _ =>
          (continuous_apply i).comp continuous_snd).add continuous_fst) continuous_const
      have hS_eq : S = {p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Icc 0 R} ∩
          {p : ℝ × (Fin n → ℝ) | ∀ i, 0 ≤ p.2 i} ∩
          {p : ℝ × (Fin n → ℝ) | ∑ i : Fin n, p.2 i + p.1 ≤ R} := by
        ext ⟨t, z⟩
        simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, simplexSet, le_sub_iff_add_le]
        tauto
      rw [hS_eq]
      exact (h1.inter h2).inter h3
    have hpre : e ⁻¹' simplexSet (n + 1) R = S := by
      ext ⟨t, z⟩
      change (∀ i : Fin (n + 1), 0 ≤ Fin.insertNth (α := fun _ => ℝ) 0 t z i) ∧
          ∑ i : Fin (n + 1), Fin.insertNth (α := fun _ => ℝ) 0 t z i ≤ R ↔
        (t ∈ Set.Icc 0 R) ∧ (∀ i : Fin n, 0 ≤ z i) ∧ ∑ i : Fin n, z i ≤ R - t
      rw [Fin.insertNth_zero', Fin.forall_fin_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Set.mem_Icc]
      constructor
      · rintro ⟨⟨ht0, hz0⟩, hsum⟩
        have hz_nn : 0 ≤ ∑ i : Fin n, z i := Finset.sum_nonneg fun i _ => hz0 i
        exact ⟨⟨ht0, by linarith⟩, hz0, by linarith⟩
      · rintro ⟨⟨ht0, _⟩, hz0, hsum⟩
        exact ⟨⟨ht0, hz0⟩, by linarith⟩
    rw [← hmp.measure_preimage (simplexSet_isClosed (n + 1) R).measurableSet.nullMeasurableSet,
      hpre, Measure.volume_eq_prod, Measure.prod_apply hS_closed.measurableSet]
    have hsec : ∀ t : ℝ, (volume : Measure (Fin n → ℝ)) (Prod.mk t ⁻¹' S) =
        Set.indicator (Set.Icc 0 R)
          (fun t => ENNReal.ofReal ((R - t) ^ n / (n.factorial : ℝ))) t := by
      intro t
      by_cases ht : t ∈ Set.Icc 0 R
      · have hsub : Prod.mk t ⁻¹' S = simplexSet n (R - t) := by
          ext z; simp [S, Set.mem_Icc.mp ht]
        rw [Set.indicator_of_mem ht, hsub, volume_simplexSet n (sub_nonneg.mpr ht.2)]
      · have hsub : Prod.mk t ⁻¹' S = ∅ := by
          ext z
          simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and]
          exact fun hmem _ => ht hmem
        rw [Set.indicator_of_notMem ht, hsub, measure_empty]
    simp_rw [hsec, lintegral_indicator measurableSet_Icc]
    let g : ℝ → ℝ := fun t => (R - t) ^ n / (n.factorial : ℝ)
    have hg_int : IntegrableOn g (Set.Icc 0 R) volume :=
      ((continuous_const.sub continuous_id).pow n |>.div_const _).continuousOn.integrableOn_Icc
    have hg_nn : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Icc 0 R), 0 ≤ g t :=
      (ae_restrict_iff' measurableSet_Icc).mpr <| ae_of_all _ fun t ht =>
        div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) n) (Nat.cast_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hR]
    have hint : ∫ t in (0 : ℝ)..R, g t = R ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      dsimp only [g]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun u => u ^ n) R,
        sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, div_div,
        mul_comm ((n : ℝ) + 1), ← Nat.cast_add_one, ← Nat.cast_mul, Nat.factorial_succ,
        mul_comm (n + 1)]
    rw [hint]

private def simplexFlip {r : ℕ} (s : Finset (Fin r)) (x : Fin r → ℝ) : Fin r → ℝ :=
  fun i => if i ∈ s then x i else -x i

private lemma measurePreserving_simplexFlip (r : ℕ) (s : Finset (Fin r)) :
    MeasurePreserving (simplexFlip s) volume volume := by
  have hfun : simplexFlip s = fun (x : Fin r → ℝ) i => (if i ∈ s then id else Neg.neg) (x i) := by
    ext x i
    by_cases hi : i ∈ s <;> simp [simplexFlip, hi]
  rw [hfun]
  refine volume_preserving_pi (α' := fun _ => ℝ) (β' := fun _ => ℝ) fun i => ?_
  by_cases hi : i ∈ s
  · simpa [hi] using MeasurePreserving.id (volume : Measure ℝ)
  · simpa [hi] using Measure.measurePreserving_neg (volume : Measure ℝ)

private def unitSeminormBall (r : ℕ) : Set (Fin r → ℝ) :=
  {x | (1 / 2 : ℝ) * (|∑ i, x i| + ∑ i, |x i|) ≤ 1}

private def unitOrthant (r : ℕ) (s : Finset (Fin r)) : Set (Fin r → ℝ) :=
  {x | (∀ i ∈ s, 0 ≤ x i) ∧ (∀ i ∈ sᶜ, x i ≤ 0) ∧ x ∈ unitSeminormBall r}

private lemma unitOrthant_isClosed (r : ℕ) (s : Finset (Fin r)) : IsClosed (unitOrthant r s) := by
  have h1 : IsClosed {x : Fin r → ℝ | ∀ i ∈ s, 0 ≤ x i} := by
    rw [show {x : Fin r → ℝ | ∀ i ∈ s, 0 ≤ x i} = ⋂ i ∈ s, {x | 0 ≤ x i} by ext; simp]
    exact isClosed_biInter fun i _ => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {x : Fin r → ℝ | ∀ i ∈ sᶜ, x i ≤ 0} := by
    rw [show {x : Fin r → ℝ | ∀ i ∈ sᶜ, x i ≤ 0} = ⋂ i ∈ sᶜ, {x | x i ≤ 0} by ext; simp]
    exact isClosed_biInter fun i _ => isClosed_le (continuous_apply i) continuous_const
  have h3 : IsClosed (unitSeminormBall r) :=
    isClosed_le (continuous_const.mul ((continuous_finsetSum _ fun i _ =>
      continuous_apply i).abs.add (continuous_finsetSum _ fun i _ => (continuous_apply i).abs)))
      continuous_const
  exact h1.inter (h2.inter h3)

private lemma unitSeminormBall_eq_iUnion (r : ℕ) :
    unitSeminormBall r = ⋃ s : Finset (Fin r), unitOrthant r s := by
  ext x
  simp only [Set.mem_iUnion, unitOrthant, Set.mem_ofPred_eq]
  refine ⟨fun hx => ?_, fun ⟨s, _, _, hx⟩ => hx⟩
  refine ⟨Finset.univ.filter fun i => 0 ≤ x i, ?_, ?_, hx⟩
  · intro i hi; exact (Finset.mem_filter.mp hi).2
  · intro i hi
    have hnot : ¬ 0 ≤ x i := fun h =>
      (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    exact le_of_not_ge hnot

private lemma unitOrthant_aedisjoint (r : ℕ) :
    Pairwise (Function.onFun (AEDisjoint volume) (unitOrthant r)) := by
  intro s t hst
  have hex : ∃ i : Fin r, (i ∈ s ∧ i ∉ t) ∨ (i ∈ t ∧ i ∉ s) := by
    by_contra h
    push Not at h
    apply hst
    ext i
    exact ⟨fun his => (h i).1 his, fun hit => (h i).2 hit⟩
  obtain ⟨i, hdiff⟩ := hex
  have hsub : unitOrthant r s ∩ unitOrthant r t ⊆
      (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i) : Set (Fin r → ℝ)) := by
    intro x ⟨hxs, hxt⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
    rcases hdiff with ⟨his, hit⟩ | ⟨hit, his⟩
    · exact le_antisymm (hxt.2.1 i (Finset.mem_compl.mpr hit)) (hxs.1 i his)
    · exact le_antisymm (hxs.2.1 i (Finset.mem_compl.mpr his)) (hxt.1 i hit)
  have hne : LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i) ≠ ⊤ := by
    intro htop
    have : (Pi.single i (1 : ℝ) : Fin r → ℝ) ∈
        LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i) :=
      htop.symm ▸ Submodule.mem_top
    simp at this
  exact measure_mono_null hsub (Measure.addHaar_submodule volume _ hne)

private lemma simplexFlip_preimage_unitOrthant (r : ℕ) (s : Finset (Fin r)) :
    simplexFlip s ⁻¹' {y | (∀ i, 0 ≤ y i) ∧ ∑ i ∈ s, y i ≤ 1 ∧ ∑ i ∈ sᶜ, y i ≤ 1} =
      unitOrthant r s := by
  ext x
  dsimp only [Set.mem_preimage, unitOrthant, unitSeminormBall, simplexFlip]
  simp only [Set.mem_ofPred_eq]
  have hnn_iff : (∀ i, 0 ≤ if i ∈ s then x i else -x i) ↔
      (∀ i ∈ s, 0 ≤ x i) ∧ (∀ i ∈ sᶜ, x i ≤ 0) := by
    refine ⟨fun h => ⟨fun i hi => by simpa [hi] using h i, fun i hi => ?_⟩, fun ⟨h1, h2⟩ i => ?_⟩
    · have hi' : i ∉ s := Finset.mem_compl.mp hi
      simpa [hi'] using h i
    · by_cases hi : i ∈ s
      · simp [hi, h1 i hi]
      · simp [hi, h2 i (Finset.mem_compl.mpr hi)]
  have hident (h1 : ∀ i ∈ s, 0 ≤ x i) (h2 : ∀ i ∈ sᶜ, x i ≤ 0) :
      (1 / 2 : ℝ) * (|∑ i, x i| + ∑ i, |x i|) = max (∑ i ∈ s, x i) (∑ i ∈ sᶜ, (-x i)) := by
    have habs : ∑ i, |x i| = ∑ i ∈ s, x i + ∑ i ∈ sᶜ, (-x i) := by
      rw [← Finset.sum_add_sum_compl s (fun i => |x i|)]
      congr 1
      · exact Finset.sum_congr rfl fun i hi => abs_of_nonneg (h1 i hi)
      · exact Finset.sum_congr rfl fun i hi => abs_of_nonpos (h2 i hi)
    have hsum : ∑ i, x i = ∑ i ∈ s, x i - ∑ i ∈ sᶜ, (-x i) := by
      rw [← Finset.sum_add_sum_compl s x]
      simp [sub_eq_add_neg]
    rw [habs, hsum]
    rcases le_total (∑ i ∈ s, x i) (∑ i ∈ sᶜ, (-x i)) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right hle]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left hle]; ring
  have hs1 : ∑ i ∈ s, (if i ∈ s then x i else -x i) = ∑ i ∈ s, x i :=
    Finset.sum_congr rfl fun i hi => by simp [hi]
  have hs2 : ∑ i ∈ sᶜ, (if i ∈ s then x i else -x i) = ∑ i ∈ sᶜ, (-x i) :=
    Finset.sum_congr rfl fun i hi => by have hi' := Finset.mem_compl.mp hi; simp [hi']
  constructor
  · rintro ⟨hy0, hsum1, hsum2⟩
    obtain ⟨h1, h2⟩ := hnn_iff.mp hy0
    refine ⟨h1, h2, ?_⟩
    rw [hident h1 h2]
    exact max_le (hs1 ▸ hsum1) (hs2 ▸ hsum2)
  · rintro ⟨h1, h2, hx⟩
    rw [hident h1 h2, max_le_iff] at hx
    exact ⟨hnn_iff.mpr ⟨h1, h2⟩, hs1 ▸ hx.1, hs2 ▸ hx.2⟩

private lemma measurableSet_nonneg_sum_le_one (γ : Type*) [Fintype γ] :
    MeasurableSet {u : γ → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1} :=
  (isClosed_nonneg_pi.inter (isClosed_le
    (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).measurableSet

private lemma volume_subtype_simplex (γ : Type*) [Fintype γ] :
    (volume : Measure (γ → ℝ)) {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1} =
      ENNReal.ofReal ((Fintype.card γ).factorial : ℝ)⁻¹ := by
  let A : Set (γ → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}
  have hA_meas : MeasurableSet A := measurableSet_nonneg_sum_le_one γ
  let e : Fin (Fintype.card γ) ≃ γ := (Fintype.equivFin γ).symm
  let m := MeasurableEquiv.piCongrLeft (fun _ : γ => ℝ) e
  have hm := volume_measurePreserving_piCongrLeft (fun _ : γ => ℝ) e
  have hm_pre : m ⁻¹' A = simplexSet (Fintype.card γ) 1 := by
    ext u
    dsimp only [Set.mem_preimage, A, simplexSet]
    simp only [Set.mem_ofPred_eq, m, MeasurableEquiv.coe_piCongrLeft]
    constructor
    · rintro ⟨h0, hs⟩
      refine ⟨fun j => by simpa [Equiv.piCongrLeft_apply_apply] using h0 (e j), ?_⟩
      rw [← e.sum_comp] at hs
      simpa [Equiv.piCongrLeft_apply_apply] using hs
    · rintro ⟨h0, hs⟩
      refine ⟨fun i => by
        have := h0 (e.symm i)
        simpa [Equiv.piCongrLeft_apply] using this, ?_⟩
      rw [← e.sum_comp]
      simpa [Equiv.piCongrLeft_apply_apply] using hs
  rw [← hm.measure_preimage hA_meas.nullMeasurableSet, hm_pre,
    volume_simplexSet _ zero_le_one, one_pow, one_div]

private lemma volume_unitOrthant (r : ℕ) (s : Finset (Fin r)) :
    (volume : Measure (Fin r → ℝ)) (unitOrthant r s) =
      ENNReal.ofReal ((s.card.factorial : ℝ) * ((r - s.card).factorial : ℝ))⁻¹ := by
  let P : Set (Fin r → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i ∈ s, y i ≤ 1 ∧ ∑ i ∈ sᶜ, y i ≤ 1}
  have hP_meas : MeasurableSet P := by
    have h2 : IsClosed {y : Fin r → ℝ | ∑ i ∈ s, y i ≤ 1} :=
      isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    have h3 : IsClosed {y : Fin r → ℝ | ∑ i ∈ sᶜ, y i ≤ 1} :=
      isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact (isClosed_nonneg_pi.inter (h2.inter h3)).measurableSet
  rw [← simplexFlip_preimage_unitOrthant r s,
    (measurePreserving_simplexFlip r s).measure_preimage hP_meas.nullMeasurableSet]
  let e_sub := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin r => ℝ) (· ∈ s)
  have hmp_sub := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin r => ℝ) (· ∈ s)
  let A : Set ({i : Fin r // i ∈ s} → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}
  let B : Set ({i : Fin r // ¬ i ∈ s} → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ 1}
  have hA_meas : MeasurableSet A := measurableSet_nonneg_sum_le_one _
  have hB_meas : MeasurableSet B := measurableSet_nonneg_sum_le_one _
  let e_c : {i : Fin r // i ∈ sᶜ} ≃ {i : Fin r // ¬ i ∈ s} :=
    Equiv.subtypeEquivRight fun _ => Finset.mem_compl
  have hsum_c : ∀ y : Fin r → ℝ,
      (∑ i : {i : Fin r // i ∈ sᶜ}, y (e_c i).val) = ∑ i ∈ sᶜ, y i := fun y =>
    Finset.sum_coe_sort sᶜ y
  have hP_pre : e_sub ⁻¹' (A ×ˢ B) = P := by
    ext y
    dsimp only [Set.mem_preimage, Set.mem_prod, A, B, P]
    simp only [Set.mem_ofPred_eq, e_sub, MeasurableEquiv.piEquivPiSubtypeProd_apply]
    constructor
    · rintro ⟨⟨hu0, husum⟩, ⟨hv0, hvsum⟩⟩
      refine ⟨fun i => if hi : i ∈ s then hu0 ⟨i, hi⟩ else hv0 ⟨i, hi⟩, ?_, ?_⟩
      · rwa [← Finset.sum_coe_sort s y]
      · rw [← e_c.sum_comp (fun i : {i // ¬ i ∈ s} => y i.val), hsum_c y] at hvsum
        exact hvsum
    · rintro ⟨hy0, hys1, hys2⟩
      refine ⟨⟨fun i => hy0 i.val, ?_⟩, ⟨fun i => hy0 i.val, ?_⟩⟩
      · rwa [Finset.sum_coe_sort s y]
      · rw [← e_c.sum_comp (fun i : {i // ¬ i ∈ s} => y i.val), hsum_c y]
        exact hys2
  have hcard1 : Fintype.card {i : Fin r // i ∈ s} = s.card := Fintype.card_coe s
  have hcard2 : Fintype.card {i : Fin r // ¬ i ∈ s} = r - s.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  rw [← hP_pre, hmp_sub.measure_preimage (hA_meas.prod hB_meas).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  trans ENNReal.ofReal (s.card.factorial : ℝ)⁻¹ * ENNReal.ofReal ((r - s.card).factorial : ℝ)⁻¹
  · congr 1
    · convert (volume_subtype_simplex {i : Fin r // i ∈ s}).trans
        (congrArg (fun n : ℕ => ENNReal.ofReal (n.factorial : ℝ)⁻¹) hcard1)
    · convert (volume_subtype_simplex {i : Fin r // ¬ i ∈ s}).trans
        (congrArg (fun n : ℕ => ENNReal.ofReal (n.factorial : ℝ)⁻¹) hcard2)
  · rw [← ENNReal.ofReal_mul (by positivity), ← mul_inv]

private lemma sum_finset_factorial_inv (r : ℕ) :
    ∑ s : Finset (Fin r),
        ((s.card.factorial : ℝ) * ((r - s.card).factorial : ℝ))⁻¹ =
      ((2 * r).factorial : ℝ) / (r.factorial : ℝ) ^ 3 := by
  have hfib : ∑ s : Finset (Fin r),
        ((s.card.factorial : ℝ) * ((r - s.card).factorial : ℝ))⁻¹ =
      ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) *
        ((k.factorial : ℝ) * ((r - k).factorial : ℝ))⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (r + 1))
      (g := Finset.card) (fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le
        (by simpa using s.card_le_univ)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]]
    simp only [Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [show (Finset.univ.filter fun s : Finset (Fin r) => s.card = k) =
        Finset.powersetCard k Finset.univ by ext s; simp [Finset.mem_powersetCard],
      Finset.card_powersetCard, Finset.card_fin]
  rw [hfib]
  have hterm : ∀ k ∈ Finset.range (r + 1), (r.choose k : ℝ) *
      ((k.factorial : ℝ) * ((r - k).factorial : ℝ))⁻¹ =
        (r.choose k : ℝ) ^ 2 / (r.factorial : ℝ) := by
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (r.choose k : ℝ) * (k.factorial : ℝ) * ((r - k).factorial : ℝ) =
        (r.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkr
    have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    have hrk_ne : ((r - k).factorial : ℝ) ≠ 0 := by positivity
    have hr_ne : (r.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    nlinarith [sq (r.choose k : ℝ), hch]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hsq : ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) ^ 2 = ((2 * r).choose r : ℝ) := by
    exact_mod_cast Nat.sum_range_choose_sq r
  rw [hsq]
  have hch2 : ((2 * r).choose r : ℝ) * (r.factorial : ℝ) * (r.factorial : ℝ) =
      ((2 * r).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ 2 * r)
    rw [show 2 * r - r = r by omega] at this
    exact_mod_cast this
  have hr_ne : (r.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith

/-- Volume of the unit ball `{y | unitHeightSeminorm K y ≤ 1}` in `Units.logSpace K` is
`(2 * rank K)! / (rank K)!^3`. -/
public theorem volume_unitHeightBall (K : Type*) [Field K] [NumberField K] :
    open Classical in
    (volume : Measure (logSpace K)).real {y | unitHeightSeminorm K y ≤ 1} =
      ((2 * Units.rank K).factorial : ℝ) / ((Units.rank K).factorial : ℝ) ^ 3 := by
  classical
  let e := MeasurableEquiv.piCongrLeft (fun _ : {w : InfinitePlace K // w ≠ w₀} => ℝ)
    (equivFinRank K)
  have hm := volume_measurePreserving_piCongrLeft
    (fun _ : {w : InfinitePlace K // w ≠ w₀} => ℝ) (equivFinRank K)
  have hball_pre : e ⁻¹' {y : logSpace K | unitHeightSeminorm K y ≤ 1} =
      unitSeminormBall (Units.rank K) := by
    ext x
    change (1 / 2 : ℝ) * (|∑ w, (Equiv.piCongrLeft (fun _ => ℝ) (equivFinRank K) x) w| +
        ∑ w, |(Equiv.piCongrLeft (fun _ => ℝ) (equivFinRank K) x) w|) ≤ 1 ↔
      (1 / 2 : ℝ) * (|∑ i, x i| + ∑ i, |x i|) ≤ 1
    have hsum1 : ∑ w : {w : InfinitePlace K // w ≠ w₀},
        (Equiv.piCongrLeft (fun _ => ℝ) (equivFinRank K) x) w = ∑ i : Fin (Units.rank K), x i := by
      rw [← (equivFinRank K).sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Equiv.piCongrLeft_apply_apply]
    have hsum2 : ∑ w : {w : InfinitePlace K // w ≠ w₀},
        |(Equiv.piCongrLeft (fun _ => ℝ) (equivFinRank K) x) w| =
        ∑ i : Fin (Units.rank K), |x i| := by
      rw [← (equivFinRank K).sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Equiv.piCongrLeft_apply_apply]
    rw [hsum1, hsum2]
  have hball_closed : IsClosed {y : logSpace K | unitHeightSeminorm K y ≤ 1} := by
    change IsClosed {y : logSpace K | (1 / 2 : ℝ) * (|∑ w, y w| + ∑ w, |y w|) ≤ 1}
    exact isClosed_le (continuous_const.mul ((continuous_finsetSum _ fun w _ =>
      continuous_apply w).abs.add (continuous_finsetSum _ fun w _ => (continuous_apply w).abs)))
      continuous_const
  rw [measureReal_def, ← hm.measure_preimage hball_closed.measurableSet.nullMeasurableSet,
    hball_pre, unitSeminormBall_eq_iUnion, measure_iUnion₀ (unitOrthant_aedisjoint _)
      fun s => (unitOrthant_isClosed _ s).measurableSet.nullMeasurableSet, tsum_fintype]
  simp_rw [volume_unitOrthant]
  rw [ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top]
  have hnn : ∀ s : Finset (Fin (Units.rank K)),
      0 ≤ ((s.card.factorial : ℝ) * ((Units.rank K - s.card).factorial : ℝ))⁻¹ :=
    fun _ => by positivity
  simp_rw [fun s => ENNReal.toReal_ofReal (hnn s)]
  exact sum_finset_factorial_inv (Units.rank K)

/-- Minkowski's Second Theorem applied to `unitHeightSeminorm K` on `unitLattice K`
([AkhtariVaaler2022], eq. (6.1)). -/
public theorem prod_successiveMinimum_unitLattice_le (K : Type*) [Field K] [NumberField K] :
    open Classical in
    (∏ i : Fin (Module.finrank ℝ (logSpace K)),
        Cslib.ForMathlib.Seminorm.successiveMinimum
          (unitHeightSeminorm K) (unitLattice K) (i.val + 1)) ≤
      ((2 : ℝ) ^ Units.rank K * ((Units.rank K).factorial : ℝ) ^ 3 /
        ((2 * Units.rank K).factorial : ℝ)) * Units.regulator K := by
  classical
  have hM := Cslib.ForMathlib.Seminorm.prod_successiveMinimum_mul_volume_le
    (unitHeightSeminorm K) (fun x hx => unitHeightSeminorm_eq_zero K hx) (unitLattice K) volume
  rw [volume_unitHeightBall K] at hM
  rw [Units.finrank_eq_rank K] at hM ⊢
  have hreg : ZLattice.covolume (unitLattice K) (volume : Measure (logSpace K)) =
      Units.regulator K := rfl
  rw [hreg] at hM
  have hpos : (0 : ℝ) < ((2 * Units.rank K).factorial : ℝ) /
      ((Units.rank K).factorial : ℝ) ^ 3 := by
    positivity
  calc
    (∏ i : Fin (Units.rank K),
        Cslib.ForMathlib.Seminorm.successiveMinimum
          (unitHeightSeminorm K) (unitLattice K) (i.val + 1))
      ≤ ((2 : ℝ) ^ Units.rank K * Units.regulator K) /
          (((2 * Units.rank K).factorial : ℝ) / ((Units.rank K).factorial : ℝ) ^ 3) :=
        (le_div_iff₀ hpos).mpr hM
    _ = _ := by
      have hf1 : ((Units.rank K).factorial : ℝ) ≠ 0 := by positivity
      have hf2 : ((2 * Units.rank K).factorial : ℝ) ≠ 0 := by positivity
      field_simp

/-- Existence of `rank K` multiplicatively independent units with non-decreasing heights whose
product `[K : ℚ] * h(u_i)` satisfies Minkowski's bound ([AkhtariVaaler2022], eq. (6.1)). -/
public theorem exists_units_prod_finrank_mul_absLogHeight₁_le
    (K : Type*) [Field K] [NumberField K] :
    ∃ u : Fin (Units.rank K) → (𝓞 K)ˣ,
      LinearIndependent ℝ (fun i => logEmbedding K (Additive.ofMul (u i))) ∧
      (∀ i, ∀ n : ℕ, 0 < n → (u i : K) ^ n ≠ 1) ∧
      Monotone (fun i => NumberField.absLogHeight₁ (u i : K)) ∧
      (∏ i : Fin (Units.rank K), (Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (u i : K)) ≤
        ((2 : ℝ) ^ Units.rank K * ((Units.rank K).factorial : ℝ) ^ 3 /
          ((2 * Units.rank K).factorial : ℝ)) * Units.regulator K := by
  classical
  obtain ⟨v, hv_ind, hv_L, hv_eq, hv_mono⟩ :=
    Cslib.ForMathlib.Seminorm.exists_linearIndependent_eq_successiveMinimum
      (unitHeightSeminorm K) (fun x hx => unitHeightSeminorm_eq_zero K hx) (unitLattice K)
  have hu_ex : ∀ j : Fin (Module.finrank ℝ (logSpace K)),
      ∃ x : (𝓞 K)ˣ, logEmbedding K (Additive.ofMul x) = v j := by
    intro j
    obtain ⟨y, _, hy⟩ := hv_L j
    exact ⟨Additive.toMul y, by simpa using hy⟩
  choose u0 hu0 using hu_ex
  let e : Fin (Units.rank K) ≃ Fin (Module.finrank ℝ (logSpace K)) :=
    (Fin.castOrderIso (Units.finrank_eq_rank K).symm).toEquiv
  let u : Fin (Units.rank K) → (𝓞 K)ˣ := fun i => u0 (e i)
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · have hfun : (fun i => logEmbedding K (Additive.ofMul (u i))) = v ∘ e :=
      funext fun i => hu0 (e i)
    rw [hfun]
    convert hv_ind.comp e e.injective
  · intro i n hn hpow
    have hpow_int : ((u i ^ n : (𝓞 K)ˣ) : 𝓞 K) = 1 :=
      FaithfulSMul.algebraMap_injective (𝓞 K) K
        (by simpa [RingOfIntegers.coe_eq_algebraMap] using hpow)
    have hpow_u : (u i) ^ n = 1 := Units.ext hpow_int
    have hlog0 : (n : ℝ) • v (e i) = 0 := by
      calc
        (n : ℝ) • v (e i) = n • logEmbedding K (Additive.ofMul (u i)) := by
          rw [Nat.cast_smul_eq_nsmul, hu0 (e i)]
        _ = logEmbedding K (Additive.ofMul ((u i) ^ n)) := by
          rw [← map_nsmul]; rfl
        _ = 0 := by rw [hpow_u, ofMul_one, map_zero]
    have hv0 : v (e i) = 0 := (smul_eq_zero_iff_right (Nat.cast_ne_zero.mpr hn.ne')).mp hlog0
    exact hv_ind.ne_zero (e i) hv0
  · intro i j hij
    have hd_pos : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
    have hle : unitHeightSeminorm K (v (e i)) ≤ unitHeightSeminorm K (v (e j)) :=
      hv_mono (by simpa [e] using hij)
    rw [← hu0 (e i), ← hu0 (e j), unitHeightSeminorm_logEmbedding,
      unitHeightSeminorm_logEmbedding] at hle
    exact le_of_mul_le_mul_left hle hd_pos
  · have hprod_eq :
        ∏ i : Fin (Units.rank K), (Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (u i : K) =
          ∏ j : Fin (Module.finrank ℝ (logSpace K)),
            Cslib.ForMathlib.Seminorm.successiveMinimum
              (unitHeightSeminorm K) (unitLattice K) (j.val + 1) := by
      rw [← e.prod_comp (fun j =>
        Cslib.ForMathlib.Seminorm.successiveMinimum
          (unitHeightSeminorm K) (unitLattice K) (j.val + 1))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← unitHeightSeminorm_logEmbedding, hu0 (e i), hv_eq (e i)]
    rw [hprod_eq]
    exact prod_successiveMinimum_unitLattice_le K

open Classical in
private example :
    (volume : Measure (logSpace ℚ)).real {y | unitHeightSeminorm ℚ y ≤ 1} = 1 := by
  have hr : Units.rank ℚ = 0 := by simp [Units.rank]
  rw [volume_unitHeightBall ℚ, hr]
  norm_num

end UnitLatticeMinkowski

end Cslib.ForMathlib.NumberTheory.RegulatorLowerBound
