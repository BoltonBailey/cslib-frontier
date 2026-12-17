/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
import CslibFrontier.Foundations.LinearAlgebra.FinrankMap
import CslibFrontier.Tactic.LinarithCast
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate-free Schur rank division and trilinear slice-vs-analytic rank over finite fields

This module defines the codimension-sum slice rank `trilinearSliceRank` and mode-1 analytic rank
`trilinearAnalyticRank` of a trilinear form `T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F` over a finite field `F`,
and proves two coordinate-free results:

1. **Schur-complement pencil rank division (`card_mul_finrank_quotient_le_of_pencil_rank_le`)**:
   for any finite field `F`, finite-dimensional `F`-vector space `V`, `F`-vector space `W`, and
   linear maps `A, B : V →ₗ[F] W` satisfying
   `∀ t : F, finrank F (range (t • A + B)) ≤ finrank F (range A)`,
   the induced quotient map `B̃ = (Submodule.mkQ (range A)).comp (B.domRestrict (ker A))` satisfies
   `Fintype.card F * finrank F (range B̃) ≤ finrank F (range A)`.
2. **All-finite-field trilinear slice-vs-analytic rank (`trilinearSliceRank_le_of_analyticRank`)**:
   combining kernel averaging over mode 2 with `L` rounds of dense-subset pencil rank division
   yields the discrete bound
   `trilinearSliceRank T ≤ ⌈a⌉₊ + 2 * ∑ j ∈ Finset.range L, ρ₀ / q ^ j`
   (`trilinearSliceRank_le_ceil_add_two_mul_sum_div`), and hence for every finite field `F` of
   cardinality `q = Fintype.card F` and `a = trilinearAnalyticRank T`,
   `(trilinearSliceRank T : ℝ) ≤ (3 + 2 / (q - 1)) * a + (2 + 2 / (q - 1)) * log_q(a + 1) + C_q`
   with `C₂ = 17` and `C_q = 9` for `q ≥ 3`. (This upper bound is an original clean-room
   formalization inspired by [Lampert2025]; exact external locators are not verified offline.)

## Main definitions

* `Cslib.Tensor.trilinearSliceRank`: minimum sum of subspace codimensions on whose product a
  trilinear form vanishes.
* `Cslib.Tensor.trilinearAnalyticRank`: mode-1 analytic rank
  `-Real.logb |F| (|U|⁻¹ * ∑ u : U, |F| ^ (-rank (T u)))`.

## Main results

* `Cslib.Tensor.card_mul_finrank_quotient_le_of_pencil_rank_le`: coordinate-free Schur-complement
  pencil rank division `|F| * rk(B̃) ≤ rk(A)` over every finite field `F`.
* `Cslib.Tensor.trilinearSliceRank_le_ceil_add_two_mul_sum_div`: parametric discrete slice-rank
  upper bound from analytic rank via `L` rounds of dense-subset pencil rank division.
* `Cslib.Tensor.trilinearSliceRank_le_of_analyticRank`: all-finite-field continuous bound
  `srk(T) ≤ (3 + 2 / (q - 1)) * a + (2 + 2 / (q - 1)) * log_q(a + 1) + (if q = 2 then 17 else 9)`.

## References

* [A. Lampert, *Slice rank and analytic rank for trilinear forms*][Lampert2025]
-/

public section

namespace Cslib.Tensor

open Finset

/-! ### Section 1: Trilinear slice rank and analytic rank -/

/-- Slice rank of a trilinear form `T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F` on finite-dimensional
vector spaces: minimum codimension sum
`(finrank F U - finrank F U') + (finrank F V - finrank F V') + (finrank F W - finrank F W')`
over subspaces `U' ≤ U`, `V' ≤ V`, `W' ≤ W` on whose product `T` vanishes identically. -/
-- Finite-dimensionality restricts the public domain so `Module.finrank` cannot return its
-- infinite-dimensional `0` junk value.
@[expose, nolint unusedArguments] noncomputable def trilinearSliceRank {F U V W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) : ℕ :=
  sInf {r : ℕ | ∃ (U' : Submodule F U) (V' : Submodule F V) (W' : Submodule F W),
    (Module.finrank F U - Module.finrank F U') +
      (Module.finrank F V - Module.finrank F V') +
      (Module.finrank F W - Module.finrank F W') ≤ r ∧
    ∀ u ∈ U', ∀ v ∈ V', ∀ w ∈ W', T u v w = 0}

/-- Mode-1 analytic rank `-Real.logb |F| ((∑ u : U, |F| ^ (-rank (T u))) / |U|)` of a trilinear
form `T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F` over a finite field `F` and finite-dimensional spaces
`V, W` (finiteness of `U` implies finite-dimensionality of `U`). -/
-- Finite-dimensionality restricts the public domain so `Module.finrank (range (T u))` cannot
-- collapse to its infinite-dimensional `0` junk value.
@[expose, nolint unusedArguments] noncomputable def trilinearAnalyticRank {F U V W : Type*}
    [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) : ℝ :=
  -Real.logb (Fintype.card F)
    ((∑ u : U, (Fintype.card F : ℝ) ^ (-(Module.finrank F (LinearMap.range (T u)) : ℤ))) /
      (Fintype.card U : ℝ))

/-- Upper-bound witness criterion for `trilinearSliceRank`. -/
theorem trilinearSliceRank_le {F U V W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F} {r : ℕ}
    (U' : Submodule F U) (V' : Submodule F V) (W' : Submodule F W)
    (hcod : (Module.finrank F U - Module.finrank F U') +
      (Module.finrank F V - Module.finrank F V') +
      (Module.finrank F W - Module.finrank F W') ≤ r)
    (hzero : ∀ u ∈ U', ∀ v ∈ V', ∀ w ∈ W', T u v w = 0) :
    trilinearSliceRank T ≤ r :=
  Nat.sInf_le ⟨U', V', W', hcod, hzero⟩

/-- Every trilinear form on finite-dimensional spaces admits vanishing subspaces witnessing
`trilinearSliceRank T`. -/
theorem exists_submodules_trilinearSliceRank {F U V W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) :
    ∃ (U' : Submodule F U) (V' : Submodule F V) (W' : Submodule F W),
      (Module.finrank F U - Module.finrank F U') +
        (Module.finrank F V - Module.finrank F V') +
        (Module.finrank F W - Module.finrank F W') ≤ trilinearSliceRank T ∧
      ∀ u ∈ U', ∀ v ∈ V', ∀ w ∈ W', T u v w = 0 := by
  refine Nat.sInf_mem (s := {r : ℕ | ∃ (U' : Submodule F U) (V' : Submodule F V)
    (W' : Submodule F W),
      (Module.finrank F U - Module.finrank F U') +
        (Module.finrank F V - Module.finrank F V') +
        (Module.finrank F W - Module.finrank F W') ≤ r ∧
      ∀ u ∈ U', ∀ v ∈ V', ∀ w ∈ W', T u v w = 0}) ?_
  refine ⟨Module.finrank F U + Module.finrank F V + Module.finrank F W, ⊥, ⊥, ⊥, ?_, ?_⟩
  · simp only [finrank_bot, Nat.sub_zero, le_refl]
  · intro u hu _ _ _ _
    rw [(Submodule.mem_bot F).mp hu, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]

/-- The zero trilinear form has slice rank `0`. -/
@[simp]
theorem trilinearSliceRank_zero {F U V W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] :
    trilinearSliceRank (0 : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) = 0 :=
  Nat.eq_zero_of_le_zero <|
    trilinearSliceRank_le ⊤ ⊤ ⊤ (by simp only [finrank_top, Nat.sub_self, add_zero, le_refl])
      fun _ _ _ _ _ _ => rfl

private theorem one_lt_card_field (F : Type*) [Field F] [Fintype F] :
    (1 : ℝ) < (Fintype.card F : ℝ) := by
  exact_mod_cast Fintype.one_lt_card

private theorem analyticAvg_pos {F U V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) :
    0 < (∑ u : U, (Fintype.card F : ℝ) ^ (-(Module.finrank F (LinearMap.range (T u)) : ℤ))) /
      (Fintype.card U : ℝ) := by
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith [one_lt_card_field F]
  have hUpos : (0 : ℝ) < (Fintype.card U : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : U)⟩
  exact div_pos (Finset.sum_pos (fun _ _ => zpow_pos hqpos _) Finset.univ_nonempty) hUpos

private theorem analyticAvg_le_one {F U V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) :
    (∑ u : U, (Fintype.card F : ℝ) ^ (-(Module.finrank F (LinearMap.range (T u)) : ℤ))) /
      (Fintype.card U : ℝ) ≤ 1 := by
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := (one_lt_card_field F).le
  have hUpos : (0 : ℝ) < (Fintype.card U : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : U)⟩
  rw [div_le_one hUpos]
  calc ∑ u : U, (Fintype.card F : ℝ) ^ (-(Module.finrank F (LinearMap.range (T u)) : ℤ))
      ≤ ∑ _u : U, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hq1)
    _ = (Fintype.card U : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Exponential identity `|F| ^ (-trilinearAnalyticRank T) = |U|⁻¹ * ∑ u, |F| ^ (-rank (T u))`. -/
theorem rpow_neg_trilinearAnalyticRank {F U V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) :
    (Fintype.card F : ℝ) ^ (-trilinearAnalyticRank T) =
      (∑ u : U, (Fintype.card F : ℝ) ^ (-(Module.finrank F (LinearMap.range (T u)) : ℤ))) /
        (Fintype.card U : ℝ) := by
  unfold trilinearAnalyticRank
  rw [neg_neg]
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := one_lt_card_field F
  exact Real.rpow_logb (by linarith) (by linarith) (analyticAvg_pos T)

/-- Mode-1 analytic rank is nonnegative. -/
theorem trilinearAnalyticRank_nonneg {F U V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) :
    0 ≤ trilinearAnalyticRank T := by
  unfold trilinearAnalyticRank
  rw [neg_nonneg]
  exact Real.logb_nonpos (one_lt_card_field F) (analyticAvg_pos T).le (analyticAvg_le_one T)

/-- The zero trilinear form has analytic rank `0`. -/
@[simp]
theorem trilinearAnalyticRank_zero {F U V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] :
    trilinearAnalyticRank (0 : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) = 0 := by
  unfold trilinearAnalyticRank
  have hU : (Fintype.card U : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : U)⟩).ne'
  have h0 : ∀ u : U,
      Module.finrank F (LinearMap.range ((0 : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) u)) = 0 := fun u => by
    rw [LinearMap.zero_apply, LinearMap.range_zero, finrank_bot]
  simp only [h0, Nat.cast_zero, neg_zero, zpow_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, div_self hU, Real.logb_one]

/-! ### Section 2: Coordinate-free Schur-complement pencil rank division -/

/-- Coordinate-free eigenvalue Schur-complement rank division over every finite field `F`:
if `∀ t : F, finrank F (range (t • A + B)) ≤ finrank F (range A)`, then the induced map
`B̃ = (Submodule.mkQ (range A)).comp (B.domRestrict (ker A))` satisfies
`Fintype.card F * finrank F (range B̃) ≤ finrank F (range A)`. -/
theorem card_mul_finrank_quotient_le_of_pencil_rank_le {F V W : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W]
    (A B : V →ₗ[F] W)
    (hpencil : ∀ t : F, Module.finrank F (LinearMap.range (t • A + B)) ≤
      Module.finrank F (LinearMap.range A)) :
    Fintype.card F * Module.finrank F
      (LinearMap.range
        ((Submodule.mkQ (LinearMap.range A)).comp (B.domRestrict (LinearMap.ker A)))) ≤
      Module.finrank F (LinearMap.range A) := by
  classical
  let qA : W →ₗ[F] W ⧸ LinearMap.range A := Submodule.mkQ (LinearMap.range A)
  let P : V →ₗ[F] W ⧸ LinearMap.range A := qA.comp B
  let U : Submodule F V := LinearMap.ker P
  let Btilde : LinearMap.ker A →ₗ[F] W ⧸ LinearMap.range A :=
    qA.comp (B.domRestrict (LinearMap.ker A))
  let s : ℕ := Module.finrank F (LinearMap.range Btilde)
  let r₀ : ℕ := Module.finrank F (LinearMap.range A)
  let Au : U →ₗ[F] W := A.domRestrict U
  let AU : Submodule F W := U.map A
  have hdimAU : Module.finrank F AU + Module.finrank F (LinearMap.range P) = r₀ + s := by
    have h1 := Cslib.ForMathlib.LinearMap.finrank_map_add_finrank_inf_ker A U
    have h2 := Cslib.ForMathlib.LinearMap.finrank_map_add_finrank_inf_ker P (LinearMap.ker A)
    have hmapP : (LinearMap.ker A).map P = LinearMap.range Btilde := by
      ext z
      simp [P, Btilde, Submodule.mem_map]
    have hrnP := LinearMap.finrank_range_add_finrank_ker P
    have hrnA := LinearMap.finrank_range_add_finrank_ker A
    rw [hmapP, inf_comm] at h2
    dsimp only [r₀, s, U, AU] at *
    omega
  have hslice_le : ∀ t : F,
      Module.finrank F (U.map (t • A + B)) + s ≤ Module.finrank F AU := by
    intro t
    let Lt : V →ₗ[F] W := t • A + B
    have hqLt : qA.comp Lt = P := by
      ext v
      simp only [qA, Lt, P, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        map_add, map_smul, Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self A v), smul_zero, zero_add]
    have hinf : LinearMap.range Lt ⊓ LinearMap.ker qA = U.map Lt := by
      ext w
      simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_map, U]
      exact ⟨fun ⟨⟨v, hv⟩, hqw⟩ => ⟨v, by simpa [← hqLt, hv] using hqw, hv⟩,
        fun ⟨v, hvU, hv⟩ => ⟨⟨v, hv⟩, by simpa [← hqLt, hv] using hvU⟩⟩
    have hrn := Cslib.ForMathlib.LinearMap.finrank_map_add_finrank_inf_ker qA (LinearMap.range Lt)
    rw [← LinearMap.range_comp, hqLt, hinf] at hrn
    have hpen : Module.finrank F (LinearMap.range Lt) ≤ r₀ := hpencil t
    change Module.finrank F (U.map Lt) + s ≤ Module.finrank F AU
    omega
  obtain ⟨V', hV'compl⟩ := Submodule.exists_isCompl (LinearMap.ker Au)
  have hAU_le_R : AU ≤ LinearMap.range A := fun _ ⟨u, _, h⟩ => ⟨u, h⟩
  let AUinR : Submodule F (LinearMap.range A) := AU.comap (LinearMap.range A).subtype
  obtain ⟨C, hCcompl⟩ := Submodule.exists_isCompl AUinR
  let proj : LinearMap.range A →ₗ[F] AUinR := Submodule.projectionOnto AUinR C hCcompl
  let eAU : AUinR ≃ₗ[F] AU := Submodule.comapSubtypeEquivOfLe hAU_le_R
  let eA : V' ≃ₗ[F] AUinR :=
    ((Submodule.quotientEquivOfIsCompl (LinearMap.ker Au) V' hV'compl).symm.trans
      (Au.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict U A)))).trans
        eAU.symm
  have hBU_mem : ∀ u : U, B u.val ∈ LinearMap.range A :=
    fun u => (Submodule.Quotient.mk_eq_zero _).mp u.property
  let BU : U →ₗ[F] LinearMap.range A := (B.domRestrict U).codRestrict (LinearMap.range A) hBU_mem
  let T : Module.End F V' := eA.symm.toLinearMap.comp (proj.comp (BU.comp V'.subtype))
  have heigen_ge : ∀ t : F, s ≤ Module.finrank F (T.eigenspace (-t)) := by
    intro t
    let M : V' →ₗ[F] V' := T - (-t) • (1 : Module.End F V')
    rw [Module.End.eigenspace_def]
    have hfactor : ∀ v : V',
        eA (M v) = proj ⟨(t • A + B) v.val.val,
          Submodule.add_mem _ (Submodule.smul_mem _ t (LinearMap.mem_range_self A v.val.val))
            (hBU_mem v.val)⟩ := fun v => by
      have hM : M v = T v + t • v := by
        simp only [M, LinearMap.sub_apply, LinearMap.smul_apply, neg_smul, sub_neg_eq_add]
        rfl
      have h1 : eA (T v) = proj (BU v.val) := eA.apply_symm_apply (proj (BU v.val))
      rw [hM, map_add, map_smul, h1, ← Submodule.projectionOnto_apply_left hCcompl (eA v),
        ← map_smul, ← map_add]
      refine congrArg proj (Subtype.ext ?_)
      change B v.val.val + t • A v.val.val = t • A v.val.val + B v.val.val
      exact add_comm _ _
    let incl : U.map (t • A + B) →ₗ[F] LinearMap.range A :=
      Submodule.inclusion fun w ⟨u, huU, hwu⟩ => hwu ▸ Submodule.add_mem _
        (Submodule.smul_mem _ t (LinearMap.mem_range_self A u)) (hBU_mem ⟨u, huU⟩)
    have hsub : (LinearMap.range M).map eA.toLinearMap ≤ LinearMap.range (proj.comp incl) := by
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨⟨(t • A + B) v.val.val, ⟨v.val.val, v.val.property, rfl⟩⟩, (hfactor v).symm⟩
    have hrkM : Module.finrank F (LinearMap.range M) ≤ Module.finrank F (U.map (t • A + B)) := by
      rw [← LinearEquiv.finrank_map_eq eA (LinearMap.range M)]
      exact (Submodule.finrank_mono hsub).trans (LinearMap.finrank_range_le (proj.comp incl))
    have := LinearMap.finrank_range_add_finrank_ker M
    have : Module.finrank F V' = Module.finrank F AU := eA.finrank_eq.trans eAU.finrank_eq
    have := hslice_le t
    change s ≤ Module.finrank F (LinearMap.ker M)
    omega
  have hsum : Fintype.card F * s ≤ Module.finrank F V' := by
    rw [show Fintype.card F * s = ∑ _t : F, s by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]]
    calc ∑ _t : F, s ≤ ∑ t : F, Module.finrank F (T.eigenspace (-t)) :=
          Finset.sum_le_sum fun t _ => heigen_ge t
      _ = Module.finrank F (DirectSum F fun t : F => T.eigenspace (-t)) :=
          (Module.finrank_directSum F (fun t : F => ↥(T.eigenspace (-t)))).symm
      _ ≤ Module.finrank F V' := LinearMap.finrank_le_finrank_of_injective
          (T.eigenspaces_iSupIndep.comp neg_injective).dfinsupp_lsum_injective
  exact hsum.trans
    ((eA.finrank_eq.trans eAU.finrank_eq).le.trans (Submodule.finrank_mono hAU_le_R))

private theorem finrank_range_dualMap_comp_domRestrict_le {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W]
    (A B : V →ₗ[F] W →ₗ[F] F) (W' : Submodule F W)
    (hle : LinearMap.range A ≤ LinearMap.ker W'.subtype.dualMap) :
    Module.finrank F (LinearMap.range
      (W'.subtype.dualMap.comp (B.domRestrict (LinearMap.ker A)))) ≤
      Module.finrank F (LinearMap.range
        ((Submodule.mkQ (LinearMap.range A)).comp (B.domRestrict (LinearMap.ker A)))) := by
  let liftRes : (W →ₗ[F] F) ⧸ LinearMap.range A →ₗ[F] (W' →ₗ[F] F) :=
    Submodule.liftQ (LinearMap.range A) W'.subtype.dualMap hle
  have hcomp : W'.subtype.dualMap.comp (B.domRestrict (LinearMap.ker A)) =
      liftRes.comp
        ((Submodule.mkQ (LinearMap.range A)).comp (B.domRestrict (LinearMap.ker A))) := by
    ext x y; rfl
  rw [hcomp, LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

/-! ### Section 3: Trilinear slice-vs-analytic rank over every finite field -/

private theorem card_submodule_eq_pow {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V]
    (S : Submodule F V) [Fintype S] :
    Fintype.card S = Fintype.card F ^ Module.finrank F S :=
  Module.card_eq_pow_finrank (K := F) (V := S)

private theorem card_ker_eq_mul_zpow_neg_finrank {F V W : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V]
    [AddCommGroup W] [Module F W]
    (f : V →ₗ[F] W) [Fintype (LinearMap.ker f)] :
    (Fintype.card (LinearMap.ker f) : ℝ) =
      (Fintype.card V : ℝ) *
        (Fintype.card F : ℝ) ^ (-(Module.finrank F (LinearMap.range f) : ℤ)) := by
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith [one_lt_card_field F]
  have hrn : Module.finrank F (LinearMap.range f) + Module.finrank F (LinearMap.ker f) =
      Module.finrank F V := LinearMap.finrank_range_add_finrank_ker f
  rw [Module.card_eq_pow_finrank (K := F) (V := V), card_submodule_eq_pow (LinearMap.ker f),
    Nat.cast_pow, Nat.cast_pow, zpow_neg, zpow_natCast, ← hrn, pow_add,
    mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hqpos.ne'), one_mul]

open scoped Classical in
private theorem sum_card_ker_filter {F U V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Fintype U] [DecidableEq U]
    [AddCommGroup V] [Module F V] [Fintype V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) (S : Finset U) :
    (∑ v : V, ((Finset.univ.filter fun u : U => T u v = 0 ∧ u ∈ S).card : ℝ)) =
      (Fintype.card V : ℝ) *
        ∑ u ∈ S, (Fintype.card F : ℝ) ^ (-(Module.finrank F (LinearMap.range (T u)) : ℤ)) := by
  have hswap : ∑ v : V, (Finset.univ.filter fun u : U => T u v = 0 ∧ u ∈ S).card =
      ∑ u ∈ S, Fintype.card (LinearMap.ker (T u)) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h1 : ∀ u : U, (∑ v : V, if T u v = 0 ∧ u ∈ S then (1 : ℕ) else 0) =
        if u ∈ S then Fintype.card (LinearMap.ker (T u)) else 0 := fun u => by
      by_cases hu : u ∈ S
      · simp only [hu, and_true, ↓reduceIte, ← Finset.card_filter, Fintype.card_subtype]
        rfl
      · simp only [hu, and_false, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  calc (∑ v : V, ((Finset.univ.filter fun u : U => T u v = 0 ∧ u ∈ S).card : ℝ))
      = ∑ u ∈ S, (Fintype.card (LinearMap.ker (T u)) : ℝ) := by exact_mod_cast hswap
    _ = (Fintype.card V : ℝ) *
          ∑ u ∈ S, (Fintype.card F : ℝ) ^ (-(Module.finrank F (LinearMap.range (T u)) : ℤ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => card_ker_eq_mul_zpow_neg_finrank (T u)

/-- One round of dense-subset pencil rank division: given `S ⊆ U₁` where every `u ∈ S` has
`rank (T u) ≤ m`, picking `u₀ ∈ S` of maximal rank restricts `V, W` by at most `m` each and
produces `S' ⊆ U₁` with `|U₁ \ S'| ≤ |F| * |U₁ \ S|` on which every slice has rank `≤ m / |F|`. -/
private theorem dense_rank_division_step {F U₁ V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U₁] [Module F U₁] [Fintype U₁] [DecidableEq U₁]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : U₁ →ₗ[F] V →ₗ[F] W →ₗ[F] F) (S : Finset U₁) (hS : S.Nonempty) (m : ℕ)
    (hm : ∀ u ∈ S, Module.finrank F (LinearMap.range (T u)) ≤ m) :
    ∃ (V' : Submodule F V) (W' : Submodule F W) (S' : Finset U₁),
      Module.finrank F V - Module.finrank F V' ≤ m ∧
      Module.finrank F W - Module.finrank F W' ≤ m ∧
      (Finset.univ \ S').card ≤ Fintype.card F * (Finset.univ \ S).card ∧
      ∀ u ∈ S',
        Module.finrank F (LinearMap.range (W'.subtype.dualMap.comp ((T u).domRestrict V'))) ≤
          m / Fintype.card F := by
  classical
  obtain ⟨u₀, hu₀S, hmax⟩ := Finset.exists_max_image S
    (fun u => Module.finrank F (LinearMap.range (T u))) hS
  let A : V →ₗ[F] W →ₗ[F] F := T u₀
  let V' : Submodule F V := LinearMap.ker A
  let W' : Submodule F W := (LinearMap.range A).dualCoannihilator
  let S' : Finset U₁ := Finset.univ.filter fun u => ∀ t : F, t • u₀ + u ∈ S
  have hr₀ : Module.finrank F (LinearMap.range A) ≤ m := hm u₀ hu₀S
  have hV'cod : Module.finrank F V - Module.finrank F V' ≤ m := by
    have : Module.finrank F (LinearMap.range A) + Module.finrank F V' = Module.finrank F V :=
      LinearMap.finrank_range_add_finrank_ker A
    omega
  have hW'cod : Module.finrank F W - Module.finrank F W' ≤ m := by
    have : Module.finrank F (LinearMap.range A) + Module.finrank F W' = Module.finrank F W :=
      Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range A)
    omega
  have hbad : (Finset.univ \ S').card ≤ Fintype.card F * (Finset.univ \ S).card := by
    let bad : Finset U₁ := Finset.univ \ S
    calc (Finset.univ \ S').card
        ≤ (Finset.univ.biUnion fun t : F => bad.image (· - t • u₀)).card :=
          Finset.card_le_card fun u hu => by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S', Finset.mem_filter,
              not_forall] at hu
            obtain ⟨t, ht⟩ := hu
            exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_image.mpr
              ⟨t • u₀ + u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩, add_sub_cancel_left _ _⟩⟩
      _ ≤ ∑ _t : F, bad.card :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
      _ = Fintype.card F * bad.card := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  refine ⟨V', W', S', hV'cod, hW'cod, hbad, fun u hu => ?_⟩
  have hpen : ∀ t : F, Module.finrank F (LinearMap.range (t • A + T u)) ≤
      Module.finrank F (LinearMap.range A) := fun t => by
    rw [show t • A + T u = T (t • u₀ + u) by rw [map_add, map_smul]]
    exact hmax _ ((Finset.mem_filter.mp hu).2 t)
  have hle : LinearMap.range A ≤ LinearMap.ker W'.subtype.dualMap := fun φ hφ =>
    LinearMap.mem_ker.mpr <| LinearMap.ext fun w => (Submodule.mem_dualCoannihilator w.val).mp
      w.property φ hφ
  exact (Nat.le_div_iff_mul_le Fintype.card_pos).mpr <| by
    rw [mul_comm]
    exact ((Nat.mul_le_mul_left _ (finrank_range_dualMap_comp_domRestrict_le A (T u) W' hle)).trans
      (card_mul_finrank_quotient_le_of_pencil_rank_le A (T u) hpen)).trans hr₀

private def restrictTrilinear {F U₁ V W : Type*} [Field F]
    [AddCommGroup U₁] [Module F U₁] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (T : U₁ →ₗ[F] V →ₗ[F] W →ₗ[F] F) (V' : Submodule F V) (W' : Submodule F W) :
    U₁ →ₗ[F] V' →ₗ[F] W' →ₗ[F] F where
  toFun u := W'.subtype.dualMap.comp ((T u).domRestrict V')
  map_add' u₁ u₂ := by
    ext v w
    exact LinearMap.congr_fun (LinearMap.congr_fun (map_add T u₁ u₂) v.val) w.val
  map_smul' c u := by
    ext v w
    exact LinearMap.congr_fun (LinearMap.congr_fun (map_smul T c u) v.val) w.val

/-- Iterated `L`-round dense-subset pencil rank division. -/
private theorem dense_rank_division_iter {F U₁ V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U₁] [Module F U₁] [Fintype U₁] [DecidableEq U₁]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : U₁ →ₗ[F] V →ₗ[F] W →ₗ[F] F) (S₀ : Finset U₁) (ρ₀ L : ℕ)
    (hρ₀ : ∀ u ∈ S₀, Module.finrank F (LinearMap.range (T u)) ≤ ρ₀)
    (hbad0 : Fintype.card F ^ L * (Finset.univ \ S₀).card < Fintype.card U₁) :
    ∃ (VL : Submodule F V) (WL : Submodule F W) (SL : Finset U₁),
      Module.finrank F V - Module.finrank F VL ≤ ∑ j ∈ Finset.range L, ρ₀ / Fintype.card F ^ j ∧
      Module.finrank F W - Module.finrank F WL ≤ ∑ j ∈ Finset.range L, ρ₀ / Fintype.card F ^ j ∧
      (Finset.univ \ SL).card ≤ Fintype.card F ^ L * (Finset.univ \ S₀).card ∧
      ∀ u ∈ SL,
        Module.finrank F (LinearMap.range (WL.subtype.dualMap.comp ((T u).domRestrict VL))) ≤
          ρ₀ / Fintype.card F ^ L := by
  classical
  induction L with
  | zero =>
    refine ⟨⊤, ⊤, S₀, by simp, by simp, by simp, fun u hu => ?_⟩
    simp only [pow_zero, Nat.div_one]
    rw [LinearMap.range_comp]
    exact ((Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono
      (s := LinearMap.range ((T u).domRestrict (⊤ : Submodule F V))) (t := LinearMap.range (T u))
      fun _ ⟨v, hv⟩ => ⟨v.val, hv⟩)).trans (hρ₀ u hu)
  | succ L ih =>
    have hbadL : Fintype.card F ^ L * (Finset.univ \ S₀).card < Fintype.card U₁ :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos (Nat.le_succ L))).trans_lt
        hbad0
    obtain ⟨VL, WL, SL, hVcod, hWcod, hSLbad, hSLrk⟩ := ih hbadL
    have hSL_nonempty : SL.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h => by
      rw [h, Finset.sdiff_empty, Finset.card_univ] at hSLbad
      omega
    obtain ⟨V', W', SL', hV'cod, hW'cod, hSL'bad, hSL'rk⟩ :=
      dense_rank_division_step (restrictTrilinear T VL WL) SL hSL_nonempty
        (ρ₀ / Fintype.card F ^ L) hSLrk
    let Vnext : Submodule F V := V'.map VL.subtype
    let Wnext : Submodule F W := W'.map WL.subtype
    refine ⟨Vnext, Wnext, SL', ?_, ?_, ?_, fun u hu => ?_⟩
    · rw [Finset.sum_range_succ, Submodule.finrank_map_subtype_eq]
      have := Submodule.finrank_le VL
      have := Submodule.finrank_le V'
      omega
    · rw [Finset.sum_range_succ, Submodule.finrank_map_subtype_eq]
      have := Submodule.finrank_le WL
      have := Submodule.finrank_le W'
      omega
    · exact hSL'bad.trans ((Nat.mul_le_mul_left _ hSLbad).trans_eq (by rw [pow_succ', mul_assoc]))
    · have h1 := hSL'rk u hu
      rw [Nat.div_div_eq_div_mul, ← pow_succ] at h1
      let eV : V' ≃ₗ[F] Vnext := Submodule.equivMapOfInjective VL.subtype VL.injective_subtype V'
      let eW : W' ≃ₗ[F] Wnext := Submodule.equivMapOfInjective WL.subtype WL.injective_subtype W'
      have heq : eW.toLinearMap.dualMap.comp
          ((Wnext.subtype.dualMap.comp ((T u).domRestrict Vnext)).comp eV.toLinearMap) =
          W'.subtype.dualMap.comp ((restrictTrilinear T VL WL u).domRestrict V') := rfl
      rw [← heq, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range,
        Submodule.map_top] at h1
      rwa [← (Submodule.equivMapOfInjective _
        (LinearMap.dualMap_injective_of_surjective eW.surjective) _).finrank_eq] at h1

/-- Parametric discrete slice-rank upper bound from analytic rank over any finite field `F` and
finite-dimensional `F`-vector spaces `V, W` (with `[Fintype U]`): for any `L, ρ₀ : ℕ` with
`ρ₀ < |F| ^ L` and
`|F| ^ (-(ρ₀ + 1 : ℤ)) < (1 - |F|⁻¹) ^ 2 * |F| ^ (-(trilinearAnalyticRank T + L))`,
`trilinearSliceRank T ≤ ⌈trilinearAnalyticRank T⌉₊ + 2 * ∑ j ∈ Finset.range L, ρ₀ / |F| ^ j`. -/
theorem trilinearSliceRank_le_ceil_add_two_mul_sum_div
    {F U V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) {L ρ₀ : ℕ}
    (hρL : ρ₀ < Fintype.card F ^ L)
    (htail : (Fintype.card F : ℝ) ^ (-(ρ₀ + 1 : ℤ)) <
      (1 - (Fintype.card F : ℝ)⁻¹) ^ 2 *
        (Fintype.card F : ℝ) ^ (-(trilinearAnalyticRank T + (L : ℝ)))) :
    trilinearSliceRank T ≤
      ⌈trilinearAnalyticRank T⌉₊ + 2 * ∑ j ∈ Finset.range L, ρ₀ / Fintype.card F ^ j := by
  classical
  have : FiniteDimensional F U := Module.Finite.of_finite
  have : Finite V := Finite.of_surjective _ (Module.finBasis F V).equivFun.symm.surjective
  have : Fintype V := Fintype.ofFinite V
  let q : ℕ := Fintype.card F
  let qR : ℝ := (q : ℝ)
  let a : ℝ := trilinearAnalyticRank T
  let k : ℕ := ⌈a⌉₊
  have hq1 : (1 : ℝ) < qR := one_lt_card_field F
  have hqpos : (0 : ℝ) < qR := zero_lt_one.trans hq1
  have hUpos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  let M : V →ₗ[F] U →ₗ[F] W →ₗ[F] F := T.flip
  let G : Finset V := Finset.univ.filter fun v =>
    Module.finrank F U - Module.finrank F (LinearMap.ker (M v)) ≤ k
  let B : Finset U := Finset.univ.filter fun u => ρ₀ < Module.finrank F (LinearMap.range (T u))
  let c (v : V) : ℝ := Fintype.card (LinearMap.ker (M v))
  let bad (v : V) : ℝ := (Finset.univ.filter fun u : U => T u v = 0 ∧ u ∈ B).card
  have hdouble : ∑ v : V, c v = (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * qR ^ (-a) := by
    have h1 := sum_card_ker_filter T Finset.univ
    simp only [Finset.mem_univ, and_true] at h1
    rw [show ∑ v : V, c v = ∑ v : V, ((Finset.univ.filter fun u : U => T u v = 0).card : ℝ) from
      Finset.sum_congr rfl fun v _ => by
        dsimp only [c]
        exact_mod_cast (by rw [Fintype.card_subtype]; rfl :
          Fintype.card (LinearMap.ker (M v)) = (Finset.univ.filter fun u : U => T u v = 0).card)]
    rw [h1, show ∑ u : U, qR ^ (-(Module.finrank F (LinearMap.range (T u)) : ℤ)) =
        (Fintype.card U : ℝ) * qR ^ (-a) by
      dsimp only [qR, q, a]
      rw [rpow_neg_trilinearAnalyticRank T]
      field_simp [hUpos.ne']]
    ring
  have hGsum : (1 - qR⁻¹) * (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * qR ^ (-a) ≤
      ∑ v ∈ G, c v := by
    have hnotG : ∑ v ∈ Finset.univ \ G, c v ≤
        qR⁻¹ * (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * qR ^ (-a) :=
      calc ∑ v ∈ Finset.univ \ G, c v
          ≤ ∑ _v ∈ Finset.univ \ G, (Fintype.card U : ℝ) * (qR⁻¹ * qR ^ (-a)) :=
            Finset.sum_le_sum fun v hv => by
              have hgt : k < Module.finrank F (LinearMap.range (M v)) := by
                have := LinearMap.finrank_range_add_finrank_ker (M v)
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, G, Finset.mem_filter,
                  not_le] at hv
                omega
              rw [show c v = _ from card_ker_eq_mul_zpow_neg_finrank (M v), ← Real.rpow_intCast]
              refine mul_le_mul_of_nonneg_left ?_ hUpos.le
              rw [← Real.rpow_neg_one, ← Real.rpow_add hqpos]
              exact Real.rpow_le_rpow_of_exponent_le hq1.le (by cast_linarith [Nat.le_ceil a, hgt])
        _ = ((Finset.univ \ G).card : ℝ) * ((Fintype.card U : ℝ) * (qR⁻¹ * qR ^ (-a))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card V : ℝ) * ((Fintype.card U : ℝ) * (qR⁻¹ * qR ^ (-a))) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)
        _ = qR⁻¹ * (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * qR ^ (-a) := by ring
    have hsplit : (∑ v ∈ G, c v) + (∑ v ∈ Finset.univ \ G, c v) = ∑ v : V, c v :=
      Finset.sum_add_sum_compl G c
    linarith
  have hBsum : ∑ v ∈ G, bad v ≤
      (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * qR ^ (-(ρ₀ + 1 : ℤ)) :=
    calc ∑ v ∈ G, bad v ≤ ∑ v : V, bad v :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      _ = (Fintype.card V : ℝ) *
            ∑ u ∈ B, qR ^ (-(Module.finrank F (LinearMap.range (T u)) : ℤ)) :=
          sum_card_ker_filter T B
      _ ≤ (Fintype.card V : ℝ) * ∑ _u ∈ B, qR ^ (-(ρ₀ + 1 : ℤ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu =>
            zpow_le_zpow_right₀ hq1.le (by have := (Finset.mem_filter.mp hu).2; omega)) hVpos.le
      _ ≤ (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * qR ^ (-(ρ₀ + 1 : ℤ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_univ B)) hVpos.le)
            (zpow_pos hqpos _).le
  let α : ℝ := (1 - qR⁻¹) * qR ^ (-(L : ℝ))
  have hstrict : ∑ v ∈ G, bad v < α * ∑ v ∈ G, c v := by
    have hαpos : 0 < α :=
      mul_pos (sub_pos.mpr (inv_lt_one_iff₀.mpr (Or.inr hq1))) (Real.rpow_pos_of_pos hqpos _)
    have hpow : qR ^ (-(L : ℝ)) * qR ^ (-a) = qR ^ (-(a + (L : ℝ))) := by
      rw [← Real.rpow_add hqpos]
      ring_nf
    have htail' : (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * qR ^ (-(ρ₀ + 1 : ℤ)) <
        α * ((1 - qR⁻¹) * (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * qR ^ (-a)) := by
      rw [show α * ((1 - qR⁻¹) * (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * qR ^ (-a)) =
          (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * ((1 - qR⁻¹) ^ 2 * qR ^ (-(a + (L : ℝ)))) by
        dsimp only [α]
        linear_combination (1 - qR⁻¹) ^ 2 * (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * hpow]
      exact mul_lt_mul_of_pos_left htail (mul_pos hVpos hUpos)
    exact (hBsum.trans_lt htail').trans_le (mul_le_mul_of_nonneg_left hGsum hαpos.le)
  obtain ⟨v₀, hv₀G, hv₀bad⟩ : ∃ v₀ ∈ G, bad v₀ < α * c v₀ := by
    by_contra hall
    push Not at hall
    linarith [Finset.mul_sum G c α, Finset.sum_le_sum hall]
  let U₁ : Submodule F U := LinearMap.ker (M v₀)
  let T₁ : U₁ →ₗ[F] V →ₗ[F] W →ₗ[F] F := T.domRestrict U₁
  let S₀ : Finset U₁ := Finset.univ.filter fun u => Module.finrank F (LinearMap.range (T₁ u)) ≤ ρ₀
  have hbad_eq : (Finset.univ \ S₀).card =
      (Finset.univ.filter fun u : U => T u v₀ = 0 ∧ u ∈ B).card := by
    rw [Finset.sdiff_eq_filter]
    refine Finset.card_bij (fun (u : U₁) _ => u.val) (fun u hu => ?_)
      (fun _ _ _ _ h => Subtype.ext h) (fun u hu => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₀, not_le] at hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    · obtain ⟨_, hu1, hu2⟩ := Finset.mem_filter.mp hu
      exact ⟨⟨u, hu1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact (Finset.mem_filter.mp hu2).2⟩, rfl⟩
  have hbad_lt_real : (q ^ L : ℝ) * ((Finset.univ \ S₀).card : ℝ) <
      (1 - qR⁻¹) * (Fintype.card U₁ : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left hv₀bad (Real.rpow_pos_of_pos hqpos (L : ℝ))
    rw [← mul_assoc, show qR ^ (L : ℝ) * α = 1 - qR⁻¹ by
      dsimp only [α]
      rw [mul_left_comm, ← Real.rpow_add hqpos, add_neg_cancel, Real.rpow_zero, mul_one]] at h1
    simpa only [bad, c, ← hbad_eq, Real.rpow_natCast, Nat.cast_pow] using h1
  have hbad0 : q ^ L * (Finset.univ \ S₀).card < Fintype.card U₁ := by
    have hU₁pos : (0 : ℝ) < (Fintype.card U₁ : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
    exact_mod_cast (by simpa only [Nat.cast_mul, Nat.cast_pow] using
      hbad_lt_real.trans (by nlinarith [inv_pos.mpr hqpos]) :
      ((q ^ L * (Finset.univ \ S₀).card : ℕ) : ℝ) < (Fintype.card U₁ : ℝ))
  obtain ⟨VL, WL, SL, hVLcod, hWLcod, hSLbad, hSLrk⟩ :=
    dense_rank_division_iter T₁ S₀ ρ₀ L (fun _ hu => (Finset.mem_filter.mp hu).2) hbad0
  let TL := restrictTrilinear T₁ VL WL
  have hker_top : LinearMap.ker TL = ⊤ := by
    by_contra hne
    have hker_card : q * Fintype.card (LinearMap.ker TL) ≤ Fintype.card U₁ := by
      rw [card_submodule_eq_pow (LinearMap.ker TL), card_submodule_eq_pow U₁, ← pow_succ']
      exact Nat.pow_le_pow_right Fintype.card_pos (Submodule.finrank_lt hne)
    have hSL_le_ker : SL.card ≤ Fintype.card (LinearMap.ker TL) := by
      rw [Fintype.card_subtype]
      refine Finset.card_le_card fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      have hbot := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (Nat.div_eq_of_lt hρL ▸ hSLrk u hu))
      exact LinearMap.mem_ker.mpr <| LinearMap.ext fun v => LinearMap.ext fun w =>
        LinearMap.congr_fun ((Submodule.mem_bot F).mp (hbot ▸ LinearMap.mem_range_self (TL u) v)) w
    have hSL_compl : (SL.card : ℝ) + ((Finset.univ \ SL).card : ℝ) = (Fintype.card U₁ : ℝ) := by
      exact_mod_cast (show SL.card + (Finset.univ \ SL).card = Fintype.card U₁ by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Nat.add_sub_of_le (Finset.card_le_univ SL)])
    have hSLbad_real : ((Finset.univ \ SL).card : ℝ) < (1 - qR⁻¹) * (Fintype.card U₁ : ℝ) :=
      (by exact_mod_cast hSLbad : ((Finset.univ \ SL).card : ℝ) ≤
        (q ^ L : ℝ) * ((Finset.univ \ S₀).card : ℝ)).trans_lt hbad_lt_real
    have hnatR : qR * (SL.card : ℝ) ≤ (Fintype.card U₁ : ℝ) := by
      dsimp only [qR]
      exact_mod_cast (Nat.mul_le_mul_left q hSL_le_ker).trans hker_card
    nlinarith [mul_inv_cancel₀ hqpos.ne']
  have hU₁cod : Module.finrank F U - Module.finrank F U₁ ≤ k := (Finset.mem_filter.mp hv₀G).2
  refine trilinearSliceRank_le U₁ VL WL ?_ fun u hu v hv w hw => ?_
  · change (Module.finrank F U - Module.finrank F U₁) +
        (Module.finrank F V - Module.finrank F VL) +
        (Module.finrank F W - Module.finrank F WL) ≤
        k + 2 * ∑ j ∈ Finset.range L, ρ₀ / Fintype.card F ^ j
    omega
  exact LinearMap.congr_fun (LinearMap.congr_fun
    (show (⟨u, hu⟩ : U₁) ∈ LinearMap.ker TL from hker_top.symm ▸ Submodule.mem_top) ⟨v, hv⟩) ⟨w, hw⟩

/-- Elementary digit-tail upper bound: for `q ≥ 2`, `1 ≤ r`, and `r < q ^ L`,
`(q - 1) * ∑ j ∈ Finset.range L, r / q ^ j ≤ q * r - 1`. -/
private theorem mul_sum_div_pow_le {q r L : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (hrL : r < q ^ L) :
    (q - 1) * ∑ j ∈ Finset.range L, r / q ^ j ≤ q * r - 1 := by
  induction L generalizing r with
  | zero => simp only [pow_zero] at hrL; omega
  | succ L ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one]
    simp_rw [show ∀ j : ℕ, r / q ^ (j + 1) = (r / q) / q ^ j from fun j => by
      rw [pow_succ', Nat.div_div_eq_div_mul]]
    have hsub : (q - 1) * r = q * r - r := by rw [Nat.sub_mul, one_mul]
    have hrle : r ≤ q * r := Nat.le_mul_of_pos_left r (by omega)
    by_cases h0 : r / q = 0
    · simp only [h0, Nat.zero_div, Finset.sum_const_zero, zero_add]; omega
    · have hih := ih (Nat.pos_of_ne_zero h0)
        ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [← pow_succ]))
      have hqr : q * (r / q) ≤ r := Nat.mul_div_le r q
      rw [mul_add]; omega

private theorem tail_bound_of_rpow_le {q ρ₀ L δ : ℕ} {a : ℝ} (hq : 2 ≤ q)
    (hsq : (q : ℝ) ^ (-(δ : ℝ)) ≤ (1 - (q : ℝ)⁻¹) ^ 2) (hexp : a + (L : ℝ) + (δ : ℝ) < ρ₀ + 1) :
    (q : ℝ) ^ (-(ρ₀ + 1 : ℤ)) < (1 - (q : ℝ)⁻¹) ^ 2 * (q : ℝ) ^ (-(a + (L : ℝ))) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlt : (q : ℝ) ^ (-(ρ₀ + 1 : ℤ)) < (q : ℝ) ^ (-(δ : ℝ)) * (q : ℝ) ^ (-(a + (L : ℝ))) := by
    rw [← Real.rpow_add hqpos, ← Real.rpow_intCast]
    exact Real.rpow_lt_rpow_of_exponent_lt hq1 (by cast_linarith [hexp])
  exact hlt.trans_le (mul_le_mul_of_nonneg_right hsq (Real.rpow_pos_of_pos hqpos _).le)

/-- All-finite-field trilinear slice-vs-analytic rank bound: over every finite field `F` of size
`q = Fintype.card F` and finite-dimensional `F`-vector spaces `V, W` (with `[Fintype U]`), every
trilinear form `T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F` of analytic rank `a = trilinearAnalyticRank T`
satisfies
`(trilinearSliceRank T : ℝ) ≤ (3 + 2 / (q - 1)) * a + (2 + 2 / (q - 1)) * Real.logb q (a + 1) + Cq`
with `Cq = 17` for `q = 2` and `Cq = 9` for `q ≥ 3`. -/
theorem trilinearSliceRank_le_of_analyticRank {F U V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) :
    let q := Fintype.card F
    let a := trilinearAnalyticRank T
    let Cq : ℝ := if q = 2 then 17 else 9
    (trilinearSliceRank T : ℝ) ≤
      (3 + 2 / ((q : ℝ) - 1)) * a + (2 + 2 / ((q : ℝ) - 1)) * Real.logb q (a + 1) + Cq := by
  have : FiniteDimensional F U := Module.Finite.of_finite
  intro q a Cq
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : (1 : ℝ) < (q : ℝ) := one_lt_card_field F
  have hqpos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := sub_pos.mpr hq1
  have ha : 0 ≤ a := trilinearAnalyticRank_nonneg T
  let δ : ℕ := if q = 2 then 2 else 1
  have hsq : (q : ℝ) ^ (-(δ : ℝ)) ≤ (1 - (q : ℝ)⁻¹) ^ 2 := by
    by_cases hqeq2 : q = 2
    · simp only [δ, hqeq2, ↓reduceIte, Nat.cast_ofNat]
      norm_num
    · have hqR3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by omega)
      simp only [δ, hqeq2, ↓reduceIte, Nat.cast_one, Real.rpow_neg_one]
      have hdiff : (1 - (q : ℝ)⁻¹) ^ 2 - (q : ℝ)⁻¹ =
          ((q : ℝ) ^ 2 - 3 * (q : ℝ) + 1) / (q : ℝ) ^ 2 := by
        field_simp [hqpos.ne']
        ring
      linarith [div_pos (by nlinarith : (0 : ℝ) < (q : ℝ) ^ 2 - 3 * (q : ℝ) + 1)
        (sq_pos_of_pos hqpos)]
  by_cases hsmall : a < 1 ∧ q = 2
  · obtain ⟨ha1, hqeq2⟩ := hsmall
    have hF2 : Fintype.card F = 2 := hqeq2
    have hceil : ⌈a⌉₊ ≤ 1 := Nat.ceil_le.mpr (by cast_linarith [ha1])
    have hδ2 : δ = 2 := by simp only [δ, hqeq2, ↓reduceIte]
    have hdisc : trilinearSliceRank T ≤ ⌈a⌉₊ + 2 * ∑ j ∈ Finset.range 3, 5 / Fintype.card F ^ j :=
      trilinearSliceRank_le_ceil_add_two_mul_sum_div T (L := 3) (ρ₀ := 5)
        (hF2.symm ▸ (by decide : 5 < 2 ^ 3))
        (tail_bound_of_rpow_le hq2 hsq (by cast_linarith [ha1, hδ2]))
    have hsum : ∑ j ∈ Finset.range 3, 5 / Fintype.card F ^ j = 8 :=
      hF2.symm ▸ (by decide : ∑ j ∈ Finset.range 3, 5 / 2 ^ j = 8)
    have hsrk : trilinearSliceRank T ≤ 17 := by omega
    rw [show Cq = 17 by simp only [Cq, hqeq2, ↓reduceIte]]
    have hca : 0 ≤ (3 + 2 / ((q : ℝ) - 1)) * a := mul_nonneg (by positivity) ha
    have hcl : 0 ≤ (2 + 2 / ((q : ℝ) - 1)) * Real.logb (q : ℝ) (a + 1) :=
      mul_nonneg (by positivity) (Real.logb_nonneg hq1 (by linarith))
    cast_linarith [hsrk, hca, hcl]
  · let n : ℕ := ⌊a⌋₊
    have hn_le : (n : ℝ) ≤ a := Nat.floor_le ha
    let m : ℕ := Nat.log q (n + 1)
    have hm_pow : q ^ m ≤ n + 1 := Nat.pow_log_le_self q (Nat.succ_ne_zero n)
    have hn_lt : n + 1 < q ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) (n + 1)
    let L : ℕ := m + 2
    let ρ₀ : ℕ := n + m + δ + 2
    have hρL : ρ₀ < q ^ L := by
      have hmlt : m < q ^ m := Nat.lt_pow_self (by omega)
      have hpow : q ^ (m + 1) + (q - 1) * q ^ (m + 1) = q ^ (m + 2) := by
        rw [Nat.sub_mul, one_mul,
          Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ (by omega)), ← pow_succ']
      by_cases hqeq2 : q = 2
      · have hn1 : 1 ≤ n := Nat.le_floor (by
          exact_mod_cast (by linarith [not_and.mp hsmall |>.mt (not_not.mpr hqeq2)] : 1 ≤ a))
        have hm1 : 1 ≤ m := Nat.le_log_of_pow_le (by omega) (by rw [hqeq2, pow_one]; omega)
        have h2m : 2 ≤ 2 ^ m := by
          simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 2) hm1
        have h2pow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
        simp only [ρ₀, L, δ, hqeq2, ↓reduceIte] at hn_lt hmlt hpow ⊢
        omega
      · have hqm1 : q ^ m ≤ q ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
        have h1m : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
        have h2le : 2 * q ^ (m + 1) ≤ (q - 1) * q ^ (m + 1) := Nat.mul_le_mul_right _ (by omega)
        simp only [ρ₀, L, δ, hqeq2, ↓reduceIte] at hn_lt hmlt hpow ⊢
        omega
    have hdisc := trilinearSliceRank_le_ceil_add_two_mul_sum_div T (L := L) (ρ₀ := ρ₀) hρL
      (tail_bound_of_rpow_le hq2 hsq
        (show a + (m + 2 : ℕ) + (δ : ℝ) < (n + m + δ + 2 : ℕ) + 1 by
          cast_linarith [Nat.lt_floor_add_one a]))
    have hsum_real : ((∑ j ∈ Finset.range L, ρ₀ / q ^ j : ℕ) : ℝ) ≤
        ((q : ℝ) * (ρ₀ : ℝ) - 1) / ((q : ℝ) - 1) := by
      rw [le_div_iff₀' hqm1]
      have hc : (((q - 1) * ∑ j ∈ Finset.range L, ρ₀ / q ^ j : ℕ) : ℝ) ≤
          ((q * ρ₀ - 1 : ℕ) : ℝ) := by
        exact_mod_cast mul_sum_div_pow_le (q := q) (r := ρ₀) (L := L) hq2 (by omega) hρL
      rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (Nat.mul_pos (by omega)
        (by omega)), Nat.cast_mul, Nat.cast_one] at hc
    have hm_le : (m : ℝ) ≤ Real.logb (q : ℝ) (a + 1) := by
      rw [Real.le_logb_iff_rpow_le hq1 (by linarith), Real.rpow_natCast]
      cast_linarith [hm_pow, hn_le]
    have hρR : (ρ₀ : ℝ) ≤ a + Real.logb (q : ℝ) (a + 1) + (δ : ℝ) + 2 := by
      dsimp only [ρ₀]
      cast_linarith [hn_le, hm_le]
    have hstep : 2 * (((q : ℝ) * (ρ₀ : ℝ) - 1) / ((q : ℝ) - 1)) ≤
        (2 + 2 / ((q : ℝ) - 1)) * (a + Real.logb (q : ℝ) (a + 1) + (δ : ℝ) + 2) -
          2 / ((q : ℝ) - 1) := by
      have hcoeff : 2 + 2 / ((q : ℝ) - 1) = (2 * (q : ℝ)) / ((q : ℝ) - 1) := by
        field_simp [hqm1.ne']
        ring
      rw [hcoeff, show 2 * (((q : ℝ) * (ρ₀ : ℝ) - 1) / ((q : ℝ) - 1)) =
        (2 * (q : ℝ)) / ((q : ℝ) - 1) * (ρ₀ : ℝ) - 2 / ((q : ℝ) - 1) by ring]
      linarith [mul_le_mul_of_nonneg_left hρR (by positivity : 0 ≤ (2 * (q : ℝ)) / ((q : ℝ) - 1))]
    have hmargin : 5 + 2 * (δ : ℝ) + (2 + 2 * (δ : ℝ)) / ((q : ℝ) - 1) ≤ Cq := by
      by_cases hqeq2 : q = 2
      · simp only [Cq, δ, hqeq2, ↓reduceIte, Nat.cast_ofNat]
        norm_num
      · simp only [Cq, δ, hqeq2, ↓reduceIte, Nat.cast_one]
        linarith [(div_le_iff₀ hqm1).mpr (by cast_linarith [show 3 ≤ q by omega] :
          2 + 2 * (1 : ℝ) ≤ 2 * ((q : ℝ) - 1))]
    have hid : (a + 1) + ((2 + 2 / ((q : ℝ) - 1)) *
        (a + Real.logb (q : ℝ) (a + 1) + (δ : ℝ) + 2) - 2 / ((q : ℝ) - 1)) =
      (3 + 2 / ((q : ℝ) - 1)) * a + (2 + 2 / ((q : ℝ) - 1)) * Real.logb (q : ℝ) (a + 1) +
        (5 + 2 * (δ : ℝ) + (2 + 2 * (δ : ℝ)) / ((q : ℝ) - 1)) := by ring
    cast_linarith [hdisc, hsum_real, hstep, hmargin, (Nat.ceil_lt_add_one ha).le, hid]

end Cslib.Tensor
