/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
public import CslibFrontier.Foundations.Data.Code.GuruswamiSudanHasseJet
public import CslibFrontier.Foundations.Data.Code.ListDecoding
public import Mathlib.Analysis.Real.Sqrt

import CslibFrontier.Foundations.Algebra.LargeChar
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Echelon
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.FoldedWronskian
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.HasseWronskian
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Polynomial.HermiteInterpolation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Capacity-Approaching Weighted List Decoding for Folded RS and Univariate Multiplicity Codes

Establishes unconditional constant-size weighted list decoding and canonical
`Cslib.Code.IsListDecodable` up to the capacity radius `1 - ρ - ε` (strictly past the Johnson
bound `1 - √ρ`) for both multiplicative Folded Reed–Solomon codes
(`Cslib.Code.FoldedRSProximityGaps.foldedRS`) in all characteristics and univariate multiplicity
codes (`Cslib.Code.Capacity.multiplicityCode`, reusing `Cslib.Code.hasseJet`) when
`ringChar F = 0 ∨ k ≤ ringChar F`.

## Main definitions

* `Cslib.Code.Capacity.weightedAgree`: normalized `μ`-weighted block agreement.
* `Cslib.Code.Capacity.multiplicityEncode`, `Cslib.Code.Capacity.multiplicityCode`: univariate
  multiplicity code via canonical `Cslib.Code.hasseJet`.
* `Cslib.Code.Capacity.gwRadius`: asymptotic Guruswami–Wang decoding radius
  `1 - 1 / (r + 1) - (r / (r + 1)) * (s / (s - r + 1)) * ρ`.

## Main results

* `Cslib.Code.Capacity.affine_weighted_listSize_le`: universal real-weight affine list-size bound.
* `Cslib.Code.Capacity.gw_affine_trap_foldedRS`,
  `Cslib.Code.Capacity.gw_affine_trap_multiplicityCode`: unconditional scalar Guruswami–Wang
  affine containment for FRS and univariate multiplicity codes.
* `Cslib.Code.Capacity.card_weightedList_foldedRS_le`,
  `Cslib.Code.Capacity.isListDecodable_foldedRS_capacity`: unconditional capacity-approaching
  weighted list-size bound and `Cslib.Code.IsListDecodable` for `foldedRS P`.
* `Cslib.Code.Capacity.card_weightedList_multiplicityCode_le`,
  `Cslib.Code.Capacity.isListDecodable_multiplicityCode_capacity`: unconditional
  capacity-approaching weighted list-size bound and `Cslib.Code.IsListDecodable` for
  `multiplicityCode D k s`.
* `Cslib.Code.Capacity.foldedRS_blockEval_injective_of_le`,
  `Cslib.Code.Capacity.multiplicityCode_blockEval_injective_of_le`: `k ≤ s` repetition-code
  collapse controls.
* `Cslib.Code.Capacity.gw_min_folding_threshold`: exact asymptotic `s ≥ 9` folding threshold past
  the Johnson bound `1 - √ρ`.

## References

* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2019]
* [V. Guruswami, M. Sudan, *Improved Decoding of Reed–Solomon and Algebraic-Geometry Codes*]
  [GuruswamiSudan1999]
* [S. Srivastava, *List Decoding of Folded Reed–Solomon Codes*][Srivastava2025]
-/

public section

namespace Cslib.Code.Capacity

open Finset Polynomial Module Cslib.Code Cslib.Code.FoldedRSProximityGaps

/-! ### Definitions -/

/-- Normalized `μ`-weighted block agreement `(1 / |ι|) ∑_{i : u i = v i} μ i`. -/
@[expose] noncomputable def weightedAgree {ι β : Type*} [Fintype ι] [DecidableEq β]
    (μ : ι → ℝ) (u v : ι → β) : ℝ :=
  (∑ i ∈ univ.filter fun i => u i = v i, μ i) / (Fintype.card ι : ℝ)

/-- Linear evaluation map encoding `degreeLT F k` into univariate multiplicity blocks
`D → Fin s → F` via canonical `Cslib.Code.hasseJet`. -/
@[expose] noncomputable def multiplicityEncode {F : Type*} [Field F] (D : Finset F)
    (k s : ℕ) : Polynomial.degreeLT F k →ₗ[F] (D → Fin s → F) where
  toFun f α := hasseJet s (α : F) f.val
  map_add' f g := funext fun α => funext fun j => by simp [hasseJet]
  map_smul' c f := funext fun α => funext fun j => by simp [hasseJet]

/-- The univariate multiplicity code `MULT[F, D, k, s]` of degree bound `k` and multiplicity `s`. -/
@[expose] noncomputable def multiplicityCode {F : Type*} [Field F] (D : Finset F)
    (k s : ℕ) : Submodule F (D → Fin s → F) :=
  LinearMap.range (multiplicityEncode D k s)

/-- Asymptotic Guruswami–Wang linear-algebraic decoding radius
`δ_GW(s, r, ρ) = 1 - 1 / (r + 1) - (r / (r + 1)) * (s / (s - r + 1)) * ρ`. -/
@[expose] noncomputable def gwRadius (s r : ℕ) (ρ : ℝ) : ℝ :=
  1 - 1 / ((r : ℝ) + 1) - ((r : ℝ) / ((r : ℝ) + 1)) * ((s : ℝ) / ((s : ℝ) - r + 1)) * ρ

/-! ### Private Algebraic & Arithmetic Helpers -/

section Helpers

variable {F : Type*} [Field F]

private theorem coeff_comp_C_mul_X (p : F[X]) (a : F) (n : ℕ) :
    (p.comp (C a * X)).coeff n = p.coeff n * a ^ n := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases hn : n ∈ p.support
  · simp [hn]
  · simp [hn, Polynomial.notMem_support_iff.1 hn]

private theorem natDegree_comp_C_mul_X_le (p : F[X]) (a : F) :
    (p.comp (C a * X)).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
    rw [coeff_comp_C_mul_X, Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_mul]

private theorem coeff_mul_add_of_natDegree_le (p q : F[X]) {M N : ℕ}
    (hp : p.natDegree ≤ M) (hq : q.natDegree ≤ N) :
    (p * q).coeff (M + N) = p.coeff M * q.coeff N := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (M, N)]
  · intro x hx hne
    have hsum : x.1 + x.2 = M + N := Finset.mem_antidiagonal.1 hx
    by_cases h1 : M < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt h1), zero_mul]
    · have h2 : N < x.2 := by
        by_contra hle; exact hne (Prod.ext (by omega) (by omega))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt h2), mul_zero]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (rfl : (M, N).1 + (M, N).2 = M + N)) h

private theorem exists_nonzero_ker_of_finrank_lt {U W : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (Φ : U →ₗ[F] W) (hlt : finrank F W < finrank F U) :
    ∃ x : U, x ≠ 0 ∧ Φ x = 0 := by
  have hker : LinearMap.ker Φ ≠ ⊥ := fun hbot => by
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    have h2 : finrank F (LinearMap.range Φ) ≤ finrank F W := Submodule.finrank_le _
    rw [hbot, finrank_bot, add_zero] at h1; omega
  obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨x, hxne, LinearMap.mem_ker.1 hxker⟩

private theorem finrank_degreeLT_prod_pi (D₀ D_X r : ℕ) :
    finrank F (degreeLT F D₀ × (Fin r → degreeLT F D_X)) = D₀ + r * D_X := by
  have : FiniteDimensional F (degreeLT F D₀) := Module.Finite.equiv (degreeLTEquiv F D₀).symm
  have : FiniteDimensional F (degreeLT F D_X) := Module.Finite.equiv (degreeLTEquiv F D_X).symm
  rw [Module.finrank_prod, Module.finrank_pi_fintype,
    (degreeLTEquiv F D₀).finrank_eq, (degreeLTEquiv F D_X).finrank_eq,
    Module.finrank_fin_fun, Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Helper: strict degree bound `< D₀` for `A₀ + ∑ j, A_j * g_j` when `deg g_j < k` and
`D_X = D₀ + 1 - k`. -/
private theorem degree_add_sum_mul_lt {r D₀ D_X k : ℕ} (hDX : D_X = D₀ + 1 - k) (hkD₀ : k ≤ D₀)
    (A₀ : degreeLT F D₀) (A : Fin r → degreeLT F D_X) (g : Fin r → F[X])
    (hg : ∀ j, g j ≠ 0 → (g j).natDegree < k) :
    (A₀.val + ∑ j : Fin r, (A j).val * g j).degree < D₀ := by
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt (mem_degreeLT.1 A₀.property) ?_)
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe D₀)).2 fun j _ => ?_)
  by_cases hAj : (A j).val = 0
  · simp [hAj]
  · by_cases hgj : g j = 0
    · rw [hgj, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe D₀
    · have h1 := (Polynomial.natDegree_lt_iff_degree_lt hAj).2 (mem_degreeLT.1 (A j).property)
      have h2 := hg j hgj
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hAj hgj)]
      exact WithBot.coe_lt_coe.2 (Polynomial.natDegree_mul_le.trans_lt (by omega))

/-- Helper: injectivity of the folded-RS orbit evaluation map restricted to the first `w ≤ P.s`
shifts. -/
private theorem frs_orbit_window_injective (P : FRSParams F) {w : ℕ} (hw : w ≤ P.s) :
    Function.Injective fun p : P.D × Fin w => P.γ ^ (p.2 : ℕ) * (p.1 : F) := fun p q h => by
  have hpair := P.horb (a₁ := (p.1, ⟨p.2, by have := p.2.isLt; omega⟩))
    (a₂ := (q.1, ⟨q.2, by have := q.2.isLt; omega⟩)) h
  exact Prod.ext (congrArg (Prod.fst : P.D × Fin P.s → P.D) hpair)
    (Fin.ext (congrArg (fun t : P.D × Fin P.s => (t.2 : ℕ)) hpair))

/-- Helper: nonzero kernel element for any Guruswami–Wang interpolation map into `D × Fin w → F`. -/
private theorem gw_interp_exists_ker {D : Finset F} {r w D₀ D_X : ℕ}
    (Φ : (degreeLT F D₀ × (Fin r → degreeLT F D_X)) →ₗ[F] (D × Fin w → F))
    (hdim_lt : D.card * w < D₀ + r * D_X) :
    ∃ (A₀ : degreeLT F D₀) (A : Fin r → degreeLT F D_X), (A₀, A) ≠ 0 ∧ Φ (A₀, A) = 0 := by
  have : FiniteDimensional F (degreeLT F D₀) := Module.Finite.equiv (degreeLTEquiv F D₀).symm
  have : FiniteDimensional F (degreeLT F D_X) := Module.Finite.equiv (degreeLTEquiv F D_X).symm
  have hcod : finrank F (D × Fin w → F) = D.card * w := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one]
  obtain ⟨⟨A₀, A⟩, hne, hker⟩ :=
    exists_nonzero_ker_of_finrank_lt Φ (by rw [hcod, finrank_degreeLT_prod_pi]; exact hdim_lt)
  exact ⟨A₀, A, hne, hker⟩

omit [Field F] in
/-- Helper: weighted agreement `≥ α` with weights `≤ 1` implies at least `⌈α * |D|⌉₊` exact
agreements. -/
private theorem card_agree_ge_ceil_of_weightedAgree {β : Type*} [DecidableEq β]
    {D : Finset F} (hD : 0 < D.card) {u v : D → β} {μ : D → ℝ} (hμ1 : ∀ α, μ α ≤ 1)
    {α : ℝ} (h : α ≤ weightedAgree μ u v) :
    ⌈α * D.card⌉₊ ≤ (univ.filter fun x : D => u x = v x).card :=
  Nat.ceil_le.2 <|
    ((le_div_iff₀ (Nat.cast_pos.2 hD)).1
      (by simpa only [weightedAgree, Fintype.card_coe] using h)).trans
      ((Finset.sum_le_sum fun x _ => hμ1 x).trans (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]))

/-- Helper: extracting an affine subspace `g₀ + ker op` from an inhomogeneous linear vanishing
equation `a₀ + op f = 0`. -/
private theorem affine_trap_of_vanish {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {P : V → Prop} {d : ℕ} (op : V →ₗ[F] W) (a₀ : W)
    (hker : finrank F (LinearMap.ker op) ≤ d) (hvan : ∀ f, P f → a₀ + op f = 0) :
    ∃ (g₀ : V) (V₀ : Submodule F V), finrank F V₀ ≤ d ∧ ∀ f, P f → f - g₀ ∈ V₀ := by
  by_cases hex : ∃ f₀ : V, P f₀
  · obtain ⟨f₀, hf₀⟩ := hex
    refine ⟨f₀, LinearMap.ker op, hker, fun f hf => ?_⟩
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact add_left_cancel ((hvan f hf).trans (hvan f₀ hf₀).symm)
  · push Not at hex
    exact ⟨0, ⊥, by simp, fun f hf => absurd hf (hex f)⟩

/-- Helper: distinct elements of `degreeLT F k` have nonzero difference of `natDegree < k`. -/
private theorem sub_ne_zero_and_natDegree_lt {k : ℕ} {f g : degreeLT F k} (hne : f ≠ g) :
    f.val - g.val ≠ 0 ∧ (f.val - g.val).natDegree < k := by
  have h0 : f.val - g.val ≠ 0 := sub_ne_zero.2 fun h => hne (Subtype.ext h)
  exact ⟨h0, (Polynomial.natDegree_lt_iff_degree_lt h0).2
    (mem_degreeLT.1 ((degreeLT F k).sub_mem f.property g.property))⟩

/-- Shared parameter arithmetic for scalar Guruswami–Wang capacity list decoding. -/
private theorem gw_capacity_params {n k s : ℕ} {ε : ℝ}
    (hk1 : 1 ≤ k) (hksn : k < s * n) (hε0 : 0 < ε)
    (hρε : (k : ℝ) / ((s : ℝ) * n) + ε < 1)
    (hs : ⌈2 * ((⌈2 / ε⌉₊ - 1 : ℕ) : ℝ) / ε⌉₊ + (⌈2 / ε⌉₊ - 1) ≤ s) :
    3 ≤ ⌈2 / ε⌉₊ ∧ 0 < s - (⌈2 / ε⌉₊ - 1) ∧ s - (⌈2 / ε⌉₊ - 1) + (⌈2 / ε⌉₊ - 1) = s ∧
      ⌈((k : ℝ) / ((s : ℝ) * n) + ε) * n⌉₊ * (s - (⌈2 / ε⌉₊ - 1)) ≤ n * (s - (⌈2 / ε⌉₊ - 1)) ∧
      k ≤ ⌈((k : ℝ) / ((s : ℝ) * n) + ε) * n⌉₊ * (s - (⌈2 / ε⌉₊ - 1)) ∧
      n * (s - (⌈2 / ε⌉₊ - 1)) <
        ⌈((k : ℝ) / ((s : ℝ) * n) + ε) * n⌉₊ * (s - (⌈2 / ε⌉₊ - 1)) +
        ⌈2 / ε⌉₊ * (⌈((k : ℝ) / ((s : ℝ) * n) + ε) * n⌉₊ * (s - (⌈2 / ε⌉₊ - 1)) + 1 - k) ∧
      (s : ℝ) / (s - (⌈2 / ε⌉₊ - 1) : ℕ) * ((k : ℝ) / ((s : ℝ) * n)) <
        (k : ℝ) / ((s : ℝ) * n) + ε / 2 := by
  set r := ⌈2 / ε⌉₊; set w := s - (r - 1); set ρ : ℝ := (k : ℝ) / ((s : ℝ) * n)
  set t₀ := ⌈(ρ + ε) * n⌉₊; set D₀ := t₀ * w; set D_X := D₀ + 1 - k
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hksn
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun h => by simp [h] at hksn
  have hρ0 : 0 < ρ := by positivity
  have hr2 : (2 : ℝ) / ε ≤ r := Nat.le_ceil _
  have hr3 : 3 ≤ r :=
    Nat.cast_lt.1 (lt_of_lt_of_le (by rw [lt_div_iff₀ hε0]; push_cast; linarith) hr2)
  have hw_lb : 2 * ((r - 1 : ℕ) : ℝ) / ε ≤ w :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * ((r - 1 : ℕ) : ℝ) / ε⌉₊ ≤ w))
  have hrpos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  have hw_pos : 0 < w := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hw_lb)
  have hw_add : w + (r - 1) = s := by omega
  have ht₀_le : t₀ ≤ n := Nat.ceil_le.2 (by nlinarith)
  have ht₀_lb : (ρ + ε) * n ≤ t₀ := Nat.le_ceil _
  have hD₀_le : D₀ ≤ n * w := Nat.mul_le_mul_right w ht₀_le
  have hwR : (0 : ℝ) < w := Nat.cast_pos.2 hw_pos
  have hsw_rho : (s : ℝ) / w * ρ < ρ + ε / 2 := by
    have hsw : (s : ℝ) / w ≤ 1 + ε / 2 := by
      rw [show (s : ℝ) = (w : ℝ) + ((r - 1 : ℕ) : ℝ) by rw [← Nat.cast_add, hw_add],
        add_div, div_self hwR.ne']
      have : ((r - 1 : ℕ) : ℝ) / w ≤ ε / 2 := by
        rw [div_le_iff₀ hwR]; rw [div_le_iff₀ hε0] at hw_lb; nlinarith
      linarith
    have := mul_le_mul_of_nonneg_right hsw hρ0.le; nlinarith
  have hnw_lt : (n * w : ℝ) < (r + 1 : ℕ) * D₀ - r * k := by
    have hinv : (1 : ℝ) / (r + 1 : ℕ) < ε / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have h2 : (2 : ℝ) ≤ (r : ℝ) * ε := (div_le_iff₀ hε0).1 hr2; push_cast; linarith
    have hD₀_lb : (ρ + ε) * n * w ≤ D₀ := by
      simpa [D₀] using mul_le_mul_of_nonneg_right ht₀_lb hwR.le
    have hk_eq : (k : ℝ) = ρ * s * n := by simp only [ρ]; field_simp
    have hrk : (r : ℝ) * k = (r : ℝ) * ((s : ℝ) / w * ρ) * (n * w) := by rw [hk_eq]; field_simp
    have h1 : (1 : ℝ) < (r + 1 : ℕ) * (ε / 2) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (r + 1 : ℕ))).1 hinv; linarith
    have h2 := mul_lt_mul_of_pos_left hsw_rho (by exact_mod_cast (by omega : 0 < r) : (0 : ℝ) < r)
    have hcoeff : (1 : ℝ) < (r + 1 : ℕ) * (ρ + ε) - (r : ℝ) * ((s : ℝ) / w * ρ) := by
      push_cast at h1 ⊢; nlinarith
    have := mul_lt_mul_of_pos_right hcoeff (by positivity : (0 : ℝ) < n * w)
    have : (0 : ℝ) < (r + 1 : ℕ) := by positivity
    nlinarith
  have hk_le_D₀ : k ≤ D₀ := by
    by_contra hlt; push Not at hlt
    have : (D₀ + 1 : ℝ) ≤ k := by exact_mod_cast hlt
    have : (D₀ : ℝ) ≤ n * w := by exact_mod_cast hD₀_le
    push_cast at hnw_lt; nlinarith
  have hdim_lt : n * w < D₀ + r * D_X := by
    have hDX_eq : (D_X : ℝ) = (D₀ : ℝ) + 1 - k := by
      rw [show D_X = D₀ + 1 - k from rfl, Nat.cast_sub (by omega : k ≤ D₀ + 1),
        Nat.cast_add, Nat.cast_one]
    exact_mod_cast (show (n * w : ℝ) < (D₀ : ℝ) + r * D_X by
      rw [hDX_eq]; push_cast at hnw_lt; linarith)
  exact ⟨hr3, hw_pos, hw_add, hD₀_le, hk_le_D₀, hdim_lt, hsw_rho⟩

/-- Root bound on `Fin m` for a nonzero polynomial of degree `≤ r - 1` at injective points. -/
private theorem fin_card_le_of_forall_eval_zero {m r : ℕ} {pt : Fin m → F}
    (hpt : Function.Injective pt) {R : F[X]} (hR0 : R ≠ 0) (hRdeg : R.natDegree ≤ r - 1)
    (hroot : ∀ v : Fin m, R.eval (pt v) = 0) : m ≤ r - 1 := by
  classical
  have hcard := card_filter_eval_eq_zero_le hpt hR0
  have hall : #{v : Fin m | R.eval (pt v) = 0} = m := by
    rw [Finset.filter_eq_self.2 (fun v _ => hroot v), card_univ, Fintype.card_fin]
  omega

/-- Shifted-evaluation linear operator `g ↦ ∑ j, A j * g(γ ^ j * X)` on `degreeLT F k`. -/
private noncomputable def frsShiftOp {k D_X r : ℕ} (γ : F) (A : Fin r → degreeLT F D_X) :
    degreeLT F k →ₗ[F] F[X] where
  toFun g := ∑ j : Fin r, (A j).val * g.val.comp (C (γ ^ (j : ℕ)) * X)
  map_add' x y := by
    simp only [Submodule.coe_add, Polynomial.add_comp, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Submodule.coe_smul_of_tower, Polynomial.smul_eq_C_mul, Polynomial.mul_comp,
      Polynomial.C_comp, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Hasse-derivative linear operator `g ↦ ∑ j, A j * g^{[j]}` on `degreeLT F k`. -/
private noncomputable def multHasseOp {k D_X r : ℕ} (A : Fin r → degreeLT F D_X) :
    degreeLT F k →ₗ[F] F[X] where
  toFun g := ∑ j : Fin r, (A j).val * Polynomial.hasseDeriv (j : ℕ) g.val
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, map_smul]
    simp only [Polynomial.smul_eq_C_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Kernel dimension bound `≤ r - 1` for the shifted-evaluation operator `frsShiftOp γ A`. -/
private theorem frs_shift_op_finrank_ker_le {k D_X r : ℕ} {γ : F}
    (hγ : Function.Injective fun a : Fin k => γ ^ (a : ℕ))
    (A : Fin r → degreeLT F D_X) (hA : A ≠ 0) :
    finrank F (LinearMap.ker (frsShiftOp (k := k) γ A)) ≤ r - 1 := by
  classical
  let Wp : Submodule F F[X] := (LinearMap.ker (frsShiftOp (k := k) γ A)).map (degreeLT F k).subtype
  have hWp : Wp ≤ degreeLT F k := by rintro _ ⟨x, _, rfl⟩; exact x.property
  rw [← Submodule.finrank_map_subtype_eq (degreeLT F k) (LinearMap.ker (frsShiftOp (k := k) γ A))]
  set m := finrank F Wp
  obtain ⟨v, d, hd_mono, hd_lt, hvW, hv_monic, hv_deg, -⟩ :=
    exists_echelon_basis_desc m k Wp hWp rfl
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin r, (A j).val ≠ 0 := by
    by_contra hall; push Not at hall; exact hA (funext fun j => Subtype.ext (hall j))
  set M := univ.sup fun j : Fin r => (A j).val.natDegree with hMdef
  let R : F[X] := ∑ j : Fin r, C ((A j).val.coeff M) * X ^ (j : ℕ)
  have hR_coeff : ∀ j : Fin r, R.coeff (j : ℕ) = (A j).val.coeff M := fun j => by
    simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Fin.val_ne_of_ne hb.symm]) (by simp)]
    simp
  have hR_deg : R.natDegree ≤ r - 1 :=
    (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := j.isLt; omega))
  have hR_ne : R ≠ 0 := fun hR0 => by
    obtain ⟨jm, -, hjm⟩ := Finset.exists_mem_eq_sup univ ⟨j₀, mem_univ j₀⟩
      (fun j : Fin r => (A j).val.natDegree)
    by_cases hAjm : (A jm).val = 0
    · have hM0 : M = 0 := hMdef.trans (hjm.trans (by rw [hAjm, Polynomial.natDegree_zero]))
      have hj₀deg : (A j₀).val.natDegree = 0 := Nat.eq_zero_of_le_zero
        (hM0 ▸ Finset.le_sup (f := fun j : Fin r => (A j).val.natDegree) (mem_univ j₀))
      have h1 : R.coeff (j₀ : ℕ) = (A j₀).val.leadingCoeff := by
        rw [hR_coeff, hM0, ← hj₀deg, Polynomial.coeff_natDegree]
      rw [hR0, Polynomial.coeff_zero] at h1; exact Polynomial.leadingCoeff_ne_zero.2 hj₀ h1.symm
    · have h1 : R.coeff (jm : ℕ) = (A jm).val.leadingCoeff := by
        rw [hR_coeff, hMdef, hjm, Polynomial.coeff_natDegree]
      rw [hR0, Polynomial.coeff_zero] at h1; exact Polynomial.leadingCoeff_ne_zero.2 hAjm h1.symm
  refine fin_card_le_of_forall_eval_zero (pt := fun i : Fin m => γ ^ d i)
    (fun i₁ i₂ heq => hd_mono.injective (congrArg Fin.val
      (hγ (a₁ := ⟨d i₁, hd_lt i₁⟩) (a₂ := ⟨d i₂, hd_lt i₂⟩) heq))) hR_ne hR_deg fun i => ?_
  obtain ⟨gi, hgi_ker, hgi_eq⟩ := Submodule.mem_map.1 (hvW i)
  have hkerv : ∑ j : Fin r, (A j).val * (v i).comp (C (γ ^ (j : ℕ)) * X) = 0 := by
    rw [← hgi_eq]; exact LinearMap.mem_ker.1 hgi_ker
  have hcoef := congrArg (fun p : F[X] => p.coeff (M + d i)) hkerv
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoef
  have hterm : ∀ j : Fin r,
      ((A j).val * (v i).comp (C (γ ^ (j : ℕ)) * X)).coeff (M + d i) =
        (A j).val.coeff M * (γ ^ d i) ^ (j : ℕ) := fun j => by
    rw [coeff_mul_add_of_natDegree_le _ _
        (Finset.le_sup (f := fun j : Fin r => (A j).val.natDegree) (mem_univ j))
        ((natDegree_comp_C_mul_X_le _ _).trans_eq (hv_deg i)),
      coeff_comp_C_mul_X, ← hv_deg i, Polynomial.coeff_natDegree, (hv_monic i).leadingCoeff,
      one_mul, ← pow_mul, mul_comm (j : ℕ), pow_mul]
  simp_rw [hterm] at hcoef
  simpa only [R, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using hcoef

/-- Falling-factorial polynomial `∏_{t < j} (X - C t)` evaluates at `n : ℕ` to
`n.descFactorial j`. -/
private theorem eval_descPoly_natCast (j n : ℕ) :
    (∏ t ∈ Finset.range j, (X - C (t : F))).eval (n : F) = (n.descFactorial j : F) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, eval_mul, eval_sub, eval_X, eval_C, ih, Nat.descFactorial_succ]
    by_cases hjn : j ≤ n
    · rw [Nat.cast_mul, Nat.cast_sub hjn]; ring
    · simp [Nat.descFactorial_eq_zero_iff_lt.2 (by omega : n < j)]

/-- Helper: extracting the top coefficient of `∑ j, A j * v^{[j]}` for monic `v` of degree `d`. -/
private theorem hasse_op_top_coeff {r D_X d : ℕ} (A : Fin r → degreeLT F D_X)
    {M : ℤ} (hM : ∀ j : Fin r, (A j).val ≠ 0 → ((A j).val.natDegree : ℤ) - (j : ℕ) ≤ M)
    {v : F[X]} (hv_monic : v.Monic) (hv_deg : v.natDegree = d)
    (hker : ∑ j : Fin r, (A j).val * Polynomial.hasseDeriv (j : ℕ) v = 0) :
    ∑ j : Fin r,
      (if 0 ≤ M + (j : ℕ) then (A j).val.coeff (M + (j : ℕ)).toNat else 0) *
        ((d.choose (j : ℕ) : ℕ) : F) = 0 := by
  by_cases hMd : 0 ≤ M + d
  · set N := (M + d).toNat
    have hcoef := congrArg (fun p : F[X] => p.coeff N) hker
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoef
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hcoef
    by_cases hAj : (A j).val = 0
    · by_cases hMj : 0 ≤ M + (j : ℕ) <;> simp [hAj, hMj]
    · by_cases hjd : d < (j : ℕ)
      · rw [Nat.choose_eq_zero_of_lt hjd, Nat.cast_zero, mul_zero,
          Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _ (hv_deg ▸ hjd), mul_zero,
          Polynomial.coeff_zero]
      · have hMj : 0 ≤ M + (j : ℕ) := by have := hM j hAj; omega
        have hN : N = (M + (j : ℕ)).toNat + (d - (j : ℕ)) := by omega
        have h1 : (A j).val.natDegree ≤ (M + (j : ℕ)).toNat := by have := hM j hAj; omega
        have h2 : (Polynomial.hasseDeriv (j : ℕ) v).natDegree ≤ d - (j : ℕ) :=
          (Polynomial.natDegree_hasseDeriv_le v _).trans (by rw [hv_deg])
        rw [ite_eq_left hMj, hN, coeff_mul_add_of_natDegree_le _ _ h1 h2,
          Polynomial.hasseDeriv_coeff, Nat.sub_add_cancel (by omega : (j : ℕ) ≤ d), ← hv_deg,
          Polynomial.coeff_natDegree, hv_monic.leadingCoeff, mul_one, hv_deg]
  · refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hjd : d < (j : ℕ)
    · rw [Nat.choose_eq_zero_of_lt hjd, Nat.cast_zero, mul_zero]
    · rw [ite_eq_right (by omega : ¬ 0 ≤ M + (j : ℕ)), zero_mul]

/-- Nonvanishing of `R(Z) = ∑ j, lam j / j! * ∏_{t < j} (Z - t)` when `lam` is nonzero. -/
private theorem descPoly_comb_ne_zero {r : ℕ} (lam : Fin r → F)
    (hfac : ∀ j : Fin r, (((j : ℕ).factorial : ℕ) : F) ≠ 0) (hlam : ∃ j, lam j ≠ 0) :
    (∑ j : Fin r, C (lam j * (((j : ℕ).factorial : ℕ) : F)⁻¹) *
      ∏ t ∈ Finset.range (j : ℕ), (X - C (t : F))) ≠ 0 := by
  classical
  let T : Finset (Fin r) := univ.filter fun j => lam j ≠ 0
  obtain ⟨j₀, hj₀⟩ := hlam
  have hTne : T.Nonempty := ⟨j₀, mem_filter.2 ⟨mem_univ _, hj₀⟩⟩
  set jmax := T.max' hTne
  intro hR0
  have hcoeff := congrArg (fun p : F[X] => p.coeff (jmax : ℕ)) hR0
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
  rw [Finset.sum_eq_single jmax] at hcoeff
  · have hmd := monic_and_natDegree_prod_X_sub_C (jmax : ℕ) (fun t => (t : F))
    rw [Polynomial.coeff_C_mul] at hcoeff
    have hlc : (∏ t ∈ Finset.range (jmax : ℕ), (X - C (t : F))).coeff (jmax : ℕ) = 1 := by
      have h1 := hmd.1.leadingCoeff; rwa [Polynomial.leadingCoeff, hmd.2] at h1
    rw [hlc, mul_one] at hcoeff
    exact mul_ne_zero (mem_filter.1 (T.max'_mem hTne)).2 (inv_ne_zero (hfac jmax)) hcoeff
  · intro j _ hne
    by_cases hjT : j ∈ T
    · have hlt : (j : ℕ) < (jmax : ℕ) :=
        lt_of_le_of_ne (Fin.le_iff_val_le_val.1 (T.le_max' j hjT)) (Fin.val_ne_of_ne hne)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
        ((monic_and_natDegree_prod_X_sub_C (j : ℕ) (fun t => (t : F))).2.symm ▸ hlt), mul_zero]
    · have hl0 : lam j = 0 := by by_contra h0; exact hjT (mem_filter.2 ⟨mem_univ _, h0⟩)
      simp [hl0]
  · intro h; exact absurd (mem_univ _) h

/-- Kernel dimension bound `≤ r - 1` for `multHasseOp A` when `char = 0 ∨ k ≤ char`. -/
private theorem mult_hasse_op_finrank_ker_le {k D_X r : ℕ}
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    (A : Fin r → degreeLT F D_X) (hA : A ≠ 0) :
    finrank F (LinearMap.ker (multHasseOp (k := k) A)) ≤ r - 1 := by
  classical
  have : FiniteDimensional F (degreeLT F k) := Module.Finite.equiv (degreeLTEquiv F k).symm
  by_cases hkr : k ≤ r - 1
  · exact (Submodule.finrank_le _).trans <| by
      rw [(degreeLTEquiv F k).finrank_eq, Module.finrank_fin_fun]; exact hkr
  have hchar' : CharZeroOrGt F (k - 1) := hchar.imp id fun h => by omega
  have hfac_ne : ∀ j : Fin r, (((j : ℕ).factorial : ℕ) : F) ≠ 0 :=
    fun j => hchar'.factorial_ne_zero (by have := j.isLt; omega)
  let Wp : Submodule F F[X] := (LinearMap.ker (multHasseOp (k := k) A)).map (degreeLT F k).subtype
  have hWp : Wp ≤ degreeLT F k := by rintro _ ⟨x, _, rfl⟩; exact x.property
  rw [← Submodule.finrank_map_subtype_eq (degreeLT F k) (LinearMap.ker (multHasseOp (k := k) A))]
  set m := finrank F Wp
  obtain ⟨v, d, hd_mono, hd_lt, hvW, hv_monic, hv_deg, -⟩ :=
    exists_echelon_basis_desc m k Wp hWp rfl
  let S : Finset (Fin r) := univ.filter fun j => (A j).val ≠ 0
  have hSne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hA (funext fun j => Subtype.ext (by_contra fun hj => by
      have hmem : j ∈ S := mem_filter.2 ⟨mem_univ j, hj⟩
      rw [h] at hmem; exact Finset.notMem_empty _ hmem))
  obtain ⟨jM, hjM_mem, hjM_max⟩ := Finset.exists_max_image S
    (fun j => ((A j).val.natDegree : ℤ) - (j : ℕ)) hSne
  set M : ℤ := ((A jM).val.natDegree : ℤ) - (jM : ℕ)
  let lam : Fin r → F := fun j =>
    if 0 ≤ M + (j : ℕ) then (A j).val.coeff (M + (j : ℕ)).toNat else 0
  let R : F[X] := ∑ j : Fin r, C (lam j * (((j : ℕ).factorial : ℕ) : F)⁻¹) *
    ∏ t ∈ Finset.range (j : ℕ), (X - C (t : F))
  have hR_deg : R.natDegree ≤ r - 1 :=
    (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ =>
      Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_C, zero_add, (monic_and_natDegree_prod_X_sub_C _ _).2]
        have := j.isLt; omega))
  have hR_ne : R ≠ 0 := descPoly_comb_ne_zero lam hfac_ne ⟨jM, by
    have hMj : 0 ≤ M + (jM : ℕ) := by simp [M]
    have hto : (M + (jM : ℕ)).toNat = (A jM).val.natDegree := by simp [M]
    simp only [lam, ite_eq_left hMj, hto, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.2 (mem_filter.1 hjM_mem).2⟩
  refine fin_card_le_of_forall_eval_zero (pt := fun i : Fin m => (d i : F))
    (fun i₁ i₂ heq => hd_mono.injective
      (hchar'.natCast_eq_imp_eq (Nat.le_pred_of_lt (hd_lt i₁))
        (Nat.le_pred_of_lt (hd_lt i₂)) heq))
    hR_ne hR_deg fun i => ?_
  obtain ⟨gi, hgi_ker, hgi_eq⟩ := Submodule.mem_map.1 (hvW i)
  have hkerv : ∑ j : Fin r, (A j).val * Polynomial.hasseDeriv (j : ℕ) (v i) = 0 := by
    rw [← hgi_eq]; exact LinearMap.mem_ker.1 hgi_ker
  have hsum0 := hasse_op_top_coeff A (fun j hj => hjM_max j (mem_filter.2 ⟨mem_univ _, hj⟩))
    (hv_monic i) (hv_deg i) hkerv
  rw [← hsum0]
  simp only [R, eval_finsetSum, eval_mul, eval_C, eval_descPoly_natCast]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc,
    inv_mul_cancel_left₀ (hfac_ne j)]

/-- Vanishing of `A₀ + ∑ A_j * f^{[j]}` on `|S_f| * w ≥ D₀` multiplicity points forces zero. -/
private theorem mult_interp_poly_eq_zero {D : Finset F} {k s r w t₀ D₀ D_X : ℕ}
    (hw_add : w + (r - 1) = s) (hD₀ : D₀ = t₀ * w) (hDX : D_X = D₀ + 1 - k)
    (hkD₀ : k ≤ D₀) (A₀ : degreeLT F D₀) (A : Fin r → degreeLT F D_X)
    (u : D → Fin s → F)
    (hA_ker : ∀ p : D × Fin w,
      (A₀.val.hasseDeriv p.2.val).eval p.1.val +
        ∑ j : Fin r, ∑ ab ∈ (Finset.antidiagonal p.2.val).attach,
          ((A j).val.hasseDeriv ab.val.1).eval p.1.val *
            (((ab.val.2 + j.val).choose ab.val.2 : ℕ) : F) *
            u p.1 ⟨ab.val.2 + j.val, by
              have := Finset.mem_antidiagonal.1 ab.property
              have := p.2.isLt; have := j.isLt; omega⟩ = 0)
    (f : degreeLT F k) (Sf : Finset D) (hSf : t₀ ≤ Sf.card)
    (hagree : ∀ α ∈ Sf, hasseJet s (α : F) f.val = u α) :
    A₀.val + ∑ j : Fin r, (A j).val * Polynomial.hasseDeriv (j : ℕ) f.val = 0 := by
  set Q : F[X] := A₀.val + ∑ j : Fin r, (A j).val * Polynomial.hasseDeriv (j : ℕ) f.val
  have hQ_deg : Q.degree < D₀ := degree_add_sum_mul_lt hDX hkD₀ A₀ A
    (fun j => Polynomial.hasseDeriv (j : ℕ) f.val) fun j hhf => by
      have hf0 : f.val ≠ 0 := fun h0 => hhf (by simp [h0])
      exact (Polynomial.natDegree_hasseDeriv_le _ _).trans_lt
        (lt_of_le_of_lt (Nat.sub_le _ _)
          ((Polynomial.natDegree_lt_iff_degree_lt hf0).2 (mem_degreeLT.1 f.property)))
  have hQ_jet : ∀ α ∈ Sf, hasseJet w (α : F) Q = 0 := fun α hα => funext fun a => by
    change (Q.hasseDeriv a.val).eval α.val = 0
    simp only [Q, map_add, map_sum, Polynomial.hasseDeriv_mul, Polynomial.eval_add,
      eval_finsetSum]
    rw [← hA_ker (α, a)]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_attach (Finset.antidiagonal a.val)]
    refine Finset.sum_congr rfl fun ab _ => ?_
    have hc := LinearMap.congr_fun (Polynomial.hasseDeriv_comp (R := F) ab.val.2 j.val) f.val
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hc
    have hidx := congrFun (hagree α hα)
      ⟨ab.val.2 + j.val, by
        have := Finset.mem_antidiagonal.1 ab.property; have := a.isLt; have := j.isLt; omega⟩
    simp only [hasseJet] at hidx
    rw [Polynomial.eval_mul, hc, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast,
      hidx, mul_assoc]
  by_contra hQ0
  have hdvd : (∏ α ∈ Sf, (X - C (α : F)) ^ w) ∣ Q :=
    Finset.prod_dvd_of_coprime
      (fun α _ β _ hne => (isCoprime_X_sub_C_of_ne fun h => hne (Subtype.ext h)).pow)
      fun α hα => by
        rw [Polynomial.X_sub_C_pow_dvd_iff_taylor_coeff]
        intro j hj; rw [Polynomial.taylor_coeff]; exact congrFun (hQ_jet α hα) ⟨j, hj⟩
  have hdeg_prod : (∏ α ∈ Sf, (X - C (α : F)) ^ w).natDegree = Sf.card * w := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun α _ => (Polynomial.monic_X_sub_C _).pow _]
    simp [Polynomial.natDegree_pow]
  have hle := hdeg_prod ▸ Polynomial.natDegree_le_of_dvd hdvd hQ0
  have hQ_nat := (Polynomial.natDegree_lt_iff_degree_lt hQ0).2 hQ_deg
  have : D₀ ≤ Sf.card * w := hD₀ ▸ Nat.mul_le_mul_right w hSf
  omega

/-- Double-counting lower bound for `weightedAgree` over a list `L`. -/
private theorem weightedAgree_double_count {ι β : Type*} [Fintype ι] [DecidableEq β]
    {V : Type*} (enc : V → ι → β) {μ : ι → ℝ} (y : ι → β) {αs : ℝ}
    (hn : 0 < Fintype.card ι) (L : Finset V) (hLa : ∀ f ∈ L, αs ≤ weightedAgree μ (enc f) y) :
    (L.card : ℝ) * (αs * Fintype.card ι) ≤
      ∑ i : ι, μ i * ((L.filter fun f => enc f i = y i).card : ℝ) := by
  have hnR : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hn
  calc (L.card : ℝ) * (αs * Fintype.card ι)
      = ∑ _f ∈ L, αs * Fintype.card ι := by simp
    _ ≤ ∑ f ∈ L, ∑ i ∈ univ.filter fun i => enc f i = y i, μ i :=
        sum_le_sum fun f hf => (le_div_iff₀ hnR).1 (hLa f hf)
    _ = ∑ i : ι, μ i * ((L.filter fun f => enc f i = y i).card : ℝ) := by
        simp_rw [sum_filter, mul_comm (μ _), ← nsmul_eq_mul, ← sum_const, sum_filter]
        exact sum_comm

/-- Interpolation linear map for Folded Reed–Solomon Guruswami–Wang decoding. -/
private noncomputable def frsInterpMap (P : FRSParams F) {r w D₀ D_X : ℕ}
    (hw_add : w + (r - 1) = P.s) (u : P.D → Fin P.s → F) :
    (degreeLT F D₀ × (Fin r → degreeLT F D_X)) →ₗ[F] (P.D × Fin w → F) where
  toFun pair p :=
    pair.1.val.eval (P.γ ^ (p.2 : ℕ) * (p.1 : F)) +
      ∑ j : Fin r, (pair.2 j).val.eval (P.γ ^ (p.2 : ℕ) * (p.1 : F)) *
        u p.1 ⟨(p.2 : ℕ) + (j : ℕ), by have := p.2.isLt; have := j.isLt; omega⟩
  map_add' x y := funext fun p => by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, eval_add,
      add_mul, Finset.sum_add_distrib]; ring
  map_smul' c x := funext fun p => by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, Pi.smul_apply,
      eval_smul, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum, mul_add]

/-- Interpolation linear map for univariate multiplicity Guruswami–Wang decoding. -/
private noncomputable def multInterpMap (D : Finset F) {s r w D₀ D_X : ℕ}
    (hw_add : w + (r - 1) = s) (u : D → Fin s → F) :
    (degreeLT F D₀ × (Fin r → degreeLT F D_X)) →ₗ[F] (D × Fin w → F) where
  toFun pair p :=
    (pair.1.val.hasseDeriv p.2.val).eval p.1.val +
      ∑ j : Fin r, ∑ ab ∈ (Finset.antidiagonal p.2.val).attach,
        ((pair.2 j).val.hasseDeriv ab.val.1).eval p.1.val *
          (((ab.val.2 + j.val).choose ab.val.2 : ℕ) : F) *
          u p.1 ⟨ab.val.2 + j.val, by
            have := Finset.mem_antidiagonal.1 ab.property; have := p.2.isLt; have := j.isLt; omega⟩
  map_add' x y := funext fun p => by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, map_add,
      eval_add, add_mul, Finset.sum_add_distrib]; ring
  map_smul' c x := funext fun p => by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, Pi.smul_apply,
      LinearMap.map_smul, eval_smul, smul_eq_mul, RingHom.id_apply, mul_assoc,
      ← Finset.mul_sum, mul_add]

end Helpers

/-! ### Universal Real-Weight Affine List-Size Induction -/

/-- **Dimension-weighted affine list-size induction (`≤ ((1 - αs) / (αs - ρt)) * dim V₀ + 1`).** -/
theorem affine_weighted_listSize_le {F ι V β : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup β] [Module F β] [Fintype ι] [DecidableEq β] (enc : V →ₗ[F] (ι → β))
    {d : ℕ} {ρt αs : ℝ} (hn : 0 < Fintype.card ι) (hρα : ρt < αs) (hα1 : αs ≤ 1)
    (hker : ∀ W : Submodule F V, 1 ≤ finrank F W → finrank F W ≤ d →
      (∑ i : ι, (finrank F ↥(W ⊓ ((LinearMap.proj i).comp enc).ker) : ℝ)) ≤
        (finrank F W : ℝ) * ρt * Fintype.card ι)
    {μ : ι → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∀ i, μ i ≤ 1) (y : ι → β)
    {g₀ : V} {V₀ : Submodule F V} [FiniteDimensional F V₀] (hV₀ : finrank F V₀ ≤ d)
    {L : Finset V} (hLA : ∀ f ∈ L, f - g₀ ∈ V₀)
    (hLa : ∀ f ∈ L, αs ≤ weightedAgree μ (enc f) y) :
    (L.card : ℝ) ≤ ((1 - αs) / (αs - ρt)) * finrank F V₀ + 1 := by
  set c := (1 - αs) / (αs - ρt)
  have hc0 : 0 ≤ c := div_nonneg (by linarith) (by linarith)
  have hnR : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hn
  suffices ∀ m ≤ d, ∀ g (W : Submodule F V) [FiniteDimensional F W], finrank F W = m →
      ∀ L : Finset V, (∀ f ∈ L, f - g ∈ W) → (∀ f ∈ L, αs ≤ weightedAgree μ (enc f) y) →
        (L.card : ℝ) ≤ c * m + 1 from this _ hV₀ g₀ V₀ rfl L hLA hLa
  intro m; induction m using Nat.strongRecOn with | ind m ih =>
  intro hmd g W _ hmW L hLW hLa
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simpa using (Nat.cast_le (α := ℝ).2 <| (card_le_card (s := L) (t := {g}) fun f hf => by
      simpa [Submodule.finrank_eq_zero.1 hmW, sub_eq_zero] using hLW f hf).trans (by simp))
  · by_contra! hgt
    have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hmpos
    set θ := ((L.card : ℝ) - 1) / m
    have hcθ : c < θ := (lt_div_iff₀ hmR).2 (by linarith)
    have hθ0 : 0 ≤ θ := hc0.trans hcθ.le
    let Ki : ι → Submodule F V := fun i => W ⊓ ((LinearMap.proj i).comp enc).ker
    have hAi : ∀ i : ι,
        ((L.filter fun f => enc f i = y i).card : ℝ) ≤ 1 + (finrank F ↥(Ki i) : ℝ) * θ := by
      intro i; set Ai := L.filter fun f => enc f i = y i
      have hKi_le : finrank F ↥(Ki i) ≤ m := hmW ▸ Submodule.finrank_mono inf_le_left
      rcases Ai.eq_empty_or_nonempty with hemp | ⟨f₀, hf₀⟩
      · rw [hemp, card_empty, Nat.cast_zero]; positivity
      · rcases eq_or_lt_of_le hKi_le with hEq | hLt
        · have := Nat.cast_le (α := ℝ).2 (card_le_card (filter_subset (fun f => enc f i = y i) L))
          rw [hEq, mul_div_cancel₀ _ hmR.ne']; linarith
        · have : FiniteDimensional F ↥(Ki i) := Submodule.finiteDimensional_of_le inf_le_left
          have hsub := ih (finrank F ↥(Ki i)) hLt (hLt.le.trans hmd) f₀ (Ki i) rfl Ai
            (fun f hf => ⟨by
              simpa using W.sub_mem (hLW f (mem_filter.1 hf).1) (hLW f₀ (mem_filter.1 hf₀).1), by
              change ((LinearMap.proj i).comp enc) (f - f₀) = 0
              simp only [LinearMap.comp_apply, LinearMap.proj_apply, map_sub, sub_eq_zero]
              exact (mem_filter.1 hf).2.trans (mem_filter.1 hf₀).2.symm⟩)
            (fun f hf => hLa f (mem_filter.1 hf).1)
          nlinarith [Nat.cast_nonneg (α := ℝ) (finrank F ↥(Ki i))]
    have h1 := weightedAgree_double_count enc y hn L hLa
    have h2 : ∑ i : ι, μ i * ((L.filter fun f => enc f i = y i).card : ℝ) ≤
        (Fintype.card ι : ℝ) + θ * ∑ i : ι, (finrank F ↥(Ki i) : ℝ) := by
      have hs1 : ∑ i : ι, μ i * ((L.filter fun f => enc f i = y i).card : ℝ) ≤
          ∑ i : ι, μ i + θ * ∑ i : ι, μ i * (finrank F ↥(Ki i) : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact sum_le_sum fun i _ => by linarith [mul_le_mul_of_nonneg_left (hAi i) (hμ0 i)]
      have hs2 : ∑ i : ι, μ i * (finrank F ↥(Ki i) : ℝ) ≤ ∑ i : ι, (finrank F ↥(Ki i) : ℝ) :=
        sum_le_sum fun i _ => mul_le_of_le_one_left (Nat.cast_nonneg _) (hμ1 i)
      have hs3 : ∑ i : ι, μ i ≤ (Fintype.card ι : ℝ) :=
        (sum_le_sum fun i _ => hμ1 i).trans (by simp)
      linarith [mul_le_mul_of_nonneg_left hs2 hθ0]
    have h4 : (L.card : ℝ) * αs ≤ 1 + ((L.card : ℝ) - 1) * ρt := le_of_mul_le_mul_right (by
      have := mul_le_mul_of_nonneg_left (hmW ▸ hker W (hmW ▸ hmpos) (hmW ▸ hmd)) hθ0
      rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hmR.ne'] at this; linarith) hnR
    nlinarith [(div_mul_cancel₀ (1 - αs) (sub_ne_zero.2 hρα.ne') : c * (αs - ρt) = 1 - αs),
      (Nat.one_le_cast.2 hmpos : (1 : ℝ) ≤ m)]

/-! ### Unconditional Scalar Guruswami–Wang Affine Containment -/

/-- Helper: vanishing of `A₀ + ∑ A_j * f(γ^j X)` on `|Sf| * w ≥ D₀` FRS points forces zero. -/
private theorem frs_interp_poly_eq_zero {F : Type*} [Field F] (P : FRSParams F)
    {r w t₀ D₀ D_X : ℕ} (hw_add : w + (r - 1) = P.s) (hD₀ : D₀ = t₀ * w)
    (hDX : D_X = D₀ + 1 - P.k) (hkD₀ : P.k ≤ D₀)
    (A₀ : degreeLT F D₀) (A : Fin r → degreeLT F D_X) (u : P.D → Fin P.s → F)
    (hA_ker : ∀ p : P.D × Fin w,
      A₀.val.eval (P.γ ^ (p.2 : ℕ) * (p.1 : F)) +
        ∑ j : Fin r, (A j).val.eval (P.γ ^ (p.2 : ℕ) * (p.1 : F)) *
          u p.1 ⟨(p.2 : ℕ) + (j : ℕ), by have := p.2.isLt; have := j.isLt; omega⟩ = 0)
    (f : degreeLT F P.k) (Sf : Finset P.D) (hSf : t₀ ≤ Sf.card)
    (hagree : ∀ α ∈ Sf, frsEval P.s P.γ (α : F) f.val = u α) :
    A₀.val + ∑ j : Fin r, (A j).val * f.val.comp (C (P.γ ^ (j : ℕ)) * X) = 0 := by
  classical
  set Q := A₀.val + ∑ j : Fin r, (A j).val * f.val.comp (C (P.γ ^ (j : ℕ)) * X)
  have hQ_deg : Q.degree < D₀ := degree_add_sum_mul_lt hDX hkD₀ A₀ A
    (fun j => f.val.comp (C (P.γ ^ (j : ℕ)) * X)) fun j hc => by
      have hf0 : f.val ≠ 0 := fun h0 => hc (by simp [h0])
      exact (natDegree_comp_C_mul_X_le _ _).trans_lt
        ((Polynomial.natDegree_lt_iff_degree_lt hf0).2 (mem_degreeLT.1 f.property))
  have hinj_w := frs_orbit_window_injective P (w := w) (by omega)
  by_contra hQ0
  have hsub : Sf ×ˢ (univ : Finset (Fin w)) ⊆
      univ.filter fun p : P.D × Fin w => Q.eval (P.γ ^ (p.2 : ℕ) * (p.1 : F)) = 0 := fun p hp => by
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [← hA_ker p]
    simp only [Q, eval_add, eval_finsetSum, eval_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_; congr 1
    have hidx := congrFun (hagree p.1 (Finset.mem_product.1 hp).1)
      ⟨(p.2 : ℕ) + (j : ℕ), by have := p.2.isLt; have := j.isLt; omega⟩
    simpa [frsEval, eval_comp, pow_add, mul_assoc, mul_comm, mul_left_comm] using hidx
  have hle := (Finset.card_le_card hsub).trans (card_filter_eval_eq_zero_le hinj_w hQ0)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hle
  have hQ_nat := (Polynomial.natDegree_lt_iff_degree_lt hQ0).2 hQ_deg
  have : D₀ ≤ Sf.card * w := hD₀ ▸ Nat.mul_le_mul_right w hSf
  omega

/-- **Unconditional scalar Guruswami–Wang affine containment for Folded RS:** all degree-`< P.k`
polynomials achieving `μ`-weighted agreement `≥ ρ + ε` lie in a single affine subspace `g₀ + V₀`
of dimension `≤ ⌈2 / ε⌉₊ - 1`. -/
theorem gw_affine_trap_foldedRS {F : Type*} [Field F] [DecidableEq F] (P : FRSParams F)
    {ε : ℝ} (hksn : P.k < P.s * P.D.card) (hε0 : 0 < ε)
    (hρε : (P.k : ℝ) / ((P.s : ℝ) * P.D.card) + ε < 1)
    (hs : ⌈2 * ((⌈2 / ε⌉₊ - 1 : ℕ) : ℝ) / ε⌉₊ + (⌈2 / ε⌉₊ - 1) ≤ P.s)
    (u : P.D → Fin P.s → F) {μ : P.D → ℝ} (hμ1 : ∀ α, μ α ≤ 1) :
    ∃ (g₀ : degreeLT F P.k) (V₀ : Submodule F (degreeLT F P.k)),
      finrank F V₀ ≤ ⌈2 / ε⌉₊ - 1 ∧
        ∀ f : degreeLT F P.k,
          (P.k : ℝ) / ((P.s : ℝ) * P.D.card) + ε ≤
            weightedAgree μ (fun α => frsEval P.s P.γ (α : F) f.val) u →
          f - g₀ ∈ V₀ := by
  classical
  obtain ⟨_, _, hw_add, hD₀_le, hk_le_D₀, hdim_lt, _⟩ :=
    gw_capacity_params P.hk hksn hε0 hρε hs
  obtain ⟨A₀, A, hA_ne, hA_ker⟩ :=
    gw_interp_exists_ker (frsInterpMap P hw_add u) hdim_lt
  have hinj_w := frs_orbit_window_injective P (w := P.s - (⌈2 / ε⌉₊ - 1)) (by omega)
  have hA_nonzero : A ≠ 0 := fun hA0 => by
    have hA₀0 : A₀.val = 0 := by_contra fun h0 => by
      have hdeg := (Polynomial.natDegree_lt_iff_degree_lt h0).2 (mem_degreeLT.1 A₀.property)
      have hcard := card_filter_eval_eq_zero_le hinj_w h0
      have hall : #{p : P.D × Fin (P.s - (⌈2 / ε⌉₊ - 1)) |
          A₀.val.eval (P.γ ^ (p.2 : ℕ) * (p.1 : F)) = 0} =
          P.D.card * (P.s - (⌈2 / ε⌉₊ - 1)) := by
        rw [Finset.filter_eq_self.2 (fun p _ => by
          simpa [frsInterpMap, hA0] using congrFun hA_ker p),
          card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      omega
    exact hA_ne (Prod.ext (Subtype.ext hA₀0) hA0)
  exact affine_trap_of_vanish (frsShiftOp P.γ A) A₀.val
    (frs_shift_op_finrank_ker_le P.hpow A hA_nonzero) fun f hf =>
      frs_interp_poly_eq_zero P hw_add rfl rfl hk_le_D₀ A₀ A u (fun p => congrFun hA_ker p) f _
        (card_agree_ge_ceil_of_weightedAgree P.hD.card_pos hμ1 hf)
        (fun _ hα => (mem_filter.1 hα).2)

/-- **Unconditional scalar Guruswami–Wang affine containment for univariate multiplicity codes**
when `ringChar F = 0 ∨ k ≤ ringChar F`. -/
theorem gw_affine_trap_multiplicityCode {F : Type*} [Field F] [DecidableEq F]
    {D : Finset F} {k s : ℕ} {ε : ℝ}
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    (hk1 : 1 ≤ k) (hksn : k < s * D.card) (hε0 : 0 < ε)
    (hρε : (k : ℝ) / ((s : ℝ) * D.card) + ε < 1)
    (hs : ⌈2 * ((⌈2 / ε⌉₊ - 1 : ℕ) : ℝ) / ε⌉₊ + (⌈2 / ε⌉₊ - 1) ≤ s)
    (u : D → Fin s → F) {μ : D → ℝ} (hμ1 : ∀ α, μ α ≤ 1) :
    ∃ (g₀ : degreeLT F k) (V₀ : Submodule F (degreeLT F k)),
      finrank F V₀ ≤ ⌈2 / ε⌉₊ - 1 ∧
        ∀ f : degreeLT F k,
          (k : ℝ) / ((s : ℝ) * D.card) + ε ≤
            weightedAgree μ (fun α => hasseJet s (α : F) f.val) u →
          f - g₀ ∈ V₀ := by
  classical
  obtain ⟨_, _, hw_add, hD₀_le, hk_le_D₀, hdim_lt, _⟩ :=
    gw_capacity_params hk1 hksn hε0 hρε hs
  obtain ⟨A₀, A, hA_ne, hA_ker⟩ :=
    gw_interp_exists_ker (multInterpMap D hw_add u) hdim_lt
  have hA_nonzero : A ≠ 0 := fun hA0 => by
    have hA₀0 : A₀.val = 0 := by_contra fun h0 => by
      have hdeg := (Polynomial.natDegree_lt_iff_degree_lt h0).2 (mem_degreeLT.1 A₀.property)
      have hdvd : (∏ α : D, (X - C (α : F)) ^ (s - (⌈2 / ε⌉₊ - 1))) ∣ A₀.val :=
        Finset.prod_dvd_of_coprime
          (fun α _ β _ hne => (isCoprime_X_sub_C_of_ne fun h => hne (Subtype.ext h)).pow)
          fun α _ => by
            rw [Polynomial.X_sub_C_pow_dvd_iff_taylor_coeff]
            intro j hj; rw [Polynomial.taylor_coeff]
            simpa [multInterpMap, hA0] using congrFun hA_ker (α, ⟨j, hj⟩)
      have hdp : (∏ α : D, (X - C (α : F)) ^ (s - (⌈2 / ε⌉₊ - 1))).natDegree =
          D.card * (s - (⌈2 / ε⌉₊ - 1)) := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun α _ => (Polynomial.monic_X_sub_C _).pow _]
        simp [Polynomial.natDegree_pow]
      have := hdp ▸ Polynomial.natDegree_le_of_dvd hdvd h0
      omega
    exact hA_ne (Prod.ext (Subtype.ext hA₀0) hA0)
  have hDpos : 0 < D.card := Nat.pos_of_ne_zero fun h => by simp [h] at hksn
  exact affine_trap_of_vanish (multHasseOp A) A₀.val
    (mult_hasse_op_finrank_ker_le hchar A hA_nonzero) fun f hf =>
      mult_interp_poly_eq_zero hw_add rfl rfl hk_le_D₀ A₀ A u (fun p => congrFun hA_ker p) f _
        (card_agree_ge_ceil_of_weightedAgree hDpos hμ1 hf)
        (fun _ hα => (mem_filter.1 hα).2)

/-! ### Capacity-Approaching Weighted List Size & `IsListDecodable` -/

/-- Unified capacity list-size derivation from affine containment + local-kernel nullity bound. -/
private theorem card_weightedList_le_of_trap_and_ker {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] {k s : ℕ} {ε : ℝ} (enc : degreeLT F k →ₗ[F] (ι → Fin s → F))
    (hk1 : 1 ≤ k) (hksn : k < s * Fintype.card ι) (hε0 : 0 < ε)
    (hρε : (k : ℝ) / ((s : ℝ) * Fintype.card ι) + ε < 1)
    (hs : ⌈2 * ((⌈2 / ε⌉₊ - 1 : ℕ) : ℝ) / ε⌉₊ + (⌈2 / ε⌉₊ - 1) ≤ s)
    (hker : ∀ W : Submodule F (degreeLT F k), 1 ≤ finrank F W → finrank F W ≤ s →
      (s - finrank F W + 1) *
        ∑ i : ι, finrank F ↥(W ⊓ ((LinearMap.proj i).comp enc).ker) ≤ finrank F W * k)
    {u : ι → Fin s → F} {μ : ι → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∀ i, μ i ≤ 1)
    {g₀ : degreeLT F k} {V₀ : Submodule F (degreeLT F k)}
    (hV₀ : finrank F V₀ ≤ ⌈2 / ε⌉₊ - 1)
    {L : Finset (degreeLT F k)} (hLA : ∀ f ∈ L, f - g₀ ∈ V₀)
    (hLa : ∀ f ∈ L, (k : ℝ) / ((s : ℝ) * Fintype.card ι) + ε ≤ weightedAgree μ (enc f) u) :
    L.card ≤ 1 + ⌊4 / ε ^ 2⌋₊ := by
  have : FiniteDimensional F (degreeLT F k) := Module.Finite.equiv (degreeLTEquiv F k).symm
  set n := Fintype.card ι; set r := ⌈2 / ε⌉₊; set w := s - (r - 1)
  set ρ : ℝ := (k : ℝ) / ((s : ℝ) * n); set ρt : ℝ := (s : ℝ) / w * ρ
  obtain ⟨hr3, hw_pos, hw_add, _, _, _, hρt_lt⟩ := gw_capacity_params hk1 hksn hε0 hρε hs
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hksn
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun h => by simp [h] at hksn
  have hρ0 : 0 < ρ := by positivity
  have hwR : (0 : ℝ) < w := Nat.cast_pos.2 hw_pos
  have hr_sub : ((r - 1 : ℕ) : ℝ) < 2 / ε := by
    rw [Nat.cast_sub (by omega)]; linarith [Nat.ceil_lt_add_one (div_nonneg zero_le_two hε0.le)]
  have hbd := affine_weighted_listSize_le enc hn (by linarith : ρt < ρ + ε) hρε.le
    (fun W hm1 hmd => by
      have hmR : (w : ℝ) * ∑ i : ι, (finrank F ↥(W ⊓ ((LinearMap.proj i).comp enc).ker) : ℝ) ≤
          (finrank F W : ℝ) * k := by
        exact_mod_cast (Nat.mul_le_mul_right _ (by omega : w ≤ s - finrank F W + 1)).trans
          (hker W hm1 (by omega))
      rw [mul_assoc, show ρt * n = k / w by
        simp only [ρt, ρ]; rw [mul_assoc, div_mul_eq_div_div,
          div_mul_cancel₀ _ (Nat.cast_pos.2 hn).ne', mul_comm,
          div_mul_div_cancel₀ (Nat.cast_pos.2 hs0).ne'], mul_div_assoc']
      exact (le_div_iff₀ hwR).2 (by linarith))
    hμ0 hμ1 u hV₀ hLA hLa
  have hc_lt : (1 - (ρ + ε)) / (ρ + ε - ρt) < 2 / ε :=
    (div_lt_div_iff₀ (by linarith) hε0).2 (by nlinarith)
  exact Nat.lt_succ_iff.1 <| Nat.cast_lt (α := ℝ).1 <| by
    push_cast
    nlinarith [Nat.lt_floor_add_one (4 / ε ^ 2), Nat.cast_nonneg (α := ℝ) (finrank F V₀),
      lt_of_le_of_lt (Nat.cast_le.2 hV₀) hr_sub, show (2 / ε) * (2 / ε) = 4 / ε ^ 2 by ring]

/-- Unweighted Hamming-ball list-decodability from a finite weighted-list bound. -/
private theorem isListDecodable_range_of_weightedList {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] {k s : ℕ} {ρ ε : ℝ} (enc : degreeLT F k →ₗ[F] (ι → Fin s → F))
    (hn : 0 < Fintype.card ι)
    (hlist : ∀ (u : ι → Fin s → F) (L : Finset (degreeLT F k)),
      (∀ f ∈ L, ρ + ε ≤ weightedAgree (fun _ => 1) (enc f) u) → L.card ≤ 1 + ⌊4 / ε ^ 2⌋₊) :
    IsListDecodable (LinearMap.range enc : Set (ι → Fin s → F)) (1 - ρ - ε) (1 + ⌊4 / ε ^ 2⌋₊) := by
  classical
  rw [isListDecodable_iff_forall_finset]
  intro u B hB
  choose pre hpre using fun c (hc : c ∈ B) => LinearMap.mem_range.1 (hB hc).1
  let L : Finset (degreeLT F k) := B.attach.image fun c => pre c.val c.property
  rw [show B.card = L.card by
    rw [card_image_of_injective _ fun a b h => Subtype.ext <|
      (hpre _ _).symm.trans ((congrArg enc h).trans (hpre _ _)), card_attach]]
  refine hlist u L fun f hf => ?_
  obtain ⟨⟨c, hc⟩, _, rfl⟩ := mem_image.1 hf
  simp only [weightedAgree, hpre c hc, sum_const, nsmul_eq_mul, mul_one]
  have h := congrArg (Nat.cast (R := ℝ)) (card_filter_eq_add_hammingDist c u)
  rw [le_div_iff₀ (Nat.cast_pos.2 hn)]; rw [Nat.cast_add] at h; linarith [(hB hc).2]

/-- Unified capacity weighted list-size bound from an affine trap and a polynomial-space Wronskian
local-kernel nullity bound on `W.map (degreeLT F k).subtype`. -/
private theorem card_weightedList_of_wronskian_nullity {F : Type*} [Field F] [DecidableEq F]
    {D : Finset F} {k s : ℕ} {ε : ℝ} (enc : degreeLT F k →ₗ[F] (D → Fin s → F))
    (localKer : F → Submodule F F[X] → Submodule F F[X])
    (hlocal : ∀ (W : Submodule F (degreeLT F k)) (α : D),
      (W ⊓ ((LinearMap.proj α).comp enc).ker).map (degreeLT F k).subtype =
        localKer (α : F) (W.map (degreeLT F k).subtype))
    (hk1 : 1 ≤ k) (hksn : k < s * D.card) (hε0 : 0 < ε)
    (hρε : (k : ℝ) / ((s : ℝ) * D.card) + ε < 1)
    (hs : ⌈2 * ((⌈2 / ε⌉₊ - 1 : ℕ) : ℝ) / ε⌉₊ + (⌈2 / ε⌉₊ - 1) ≤ s)
    (hnull : ∀ Wp : Submodule F F[X], Wp ≤ degreeLT F k → 1 ≤ finrank F Wp →
      finrank F Wp ≤ k → finrank F Wp ≤ s →
      (s - finrank F Wp + 1) * ∑ α : D, finrank F (localKer (α : F) Wp) ≤
        finrank F Wp * (k - finrank F Wp))
    {u : D → Fin s → F} {μ : D → ℝ} (hμ0 : ∀ α, 0 ≤ μ α) (hμ1 : ∀ α, μ α ≤ 1)
    (htrap : ∃ (g₀ : degreeLT F k) (V₀ : Submodule F (degreeLT F k)),
      finrank F V₀ ≤ ⌈2 / ε⌉₊ - 1 ∧
        ∀ f : degreeLT F k, (k : ℝ) / ((s : ℝ) * D.card) + ε ≤ weightedAgree μ (enc f) u →
          f - g₀ ∈ V₀)
    {L : Finset (degreeLT F k)}
    (hLa : ∀ f ∈ L, (k : ℝ) / ((s : ℝ) * D.card) + ε ≤ weightedAgree μ (enc f) u) :
    L.card ≤ 1 + ⌊4 / ε ^ 2⌋₊ := by
  have : FiniteDimensional F (degreeLT F k) := Module.Finite.equiv (degreeLTEquiv F k).symm
  obtain ⟨g₀, V₀, hV₀, htr⟩ := htrap
  refine card_weightedList_le_of_trap_and_ker enc hk1
    (by simpa only [Fintype.card_coe] using hksn) hε0
    (by simpa only [Fintype.card_coe] using hρε) hs
    (fun W hm1 hms => ?_) hμ0 hμ1 hV₀ (fun f hf => htr f (hLa f hf))
    (by simpa only [Fintype.card_coe] using hLa)
  let Wp : Submodule F F[X] := W.map (degreeLT F k).subtype
  have hWp : Wp ≤ degreeLT F k := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hdim : finrank F Wp = finrank F W := Submodule.finrank_map_subtype_eq _ W
  have hdk : finrank F Wp ≤ k := (Submodule.finrank_mono hWp).trans_eq
    (by rw [(degreeLTEquiv F k).finrank_eq, Module.finrank_fin_fun])
  have hker_eq : ∀ α : D,
      finrank F ↥(W ⊓ ((LinearMap.proj α).comp enc).ker) = finrank F (localKer (α : F) Wp) :=
    fun α => by
      rw [← Submodule.finrank_map_subtype_eq (degreeLT F k) _, hlocal W α]
  simp_rw [hker_eq, ← hdim]
  exact (hnull Wp hWp (hdim ▸ hm1) hdk (hdim ▸ hms)).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- **Unconditional weighted list-size bound up to capacity `1 - ρ - ε` for Folded RS.** -/
theorem card_weightedList_foldedRS_le {F : Type*} [Field F] [DecidableEq F] (P : FRSParams F)
    {ε : ℝ} (hksn : P.k < P.s * P.D.card) (hε0 : 0 < ε)
    (hρε : (P.k : ℝ) / ((P.s : ℝ) * P.D.card) + ε < 1)
    (hs : ⌈2 * ((⌈2 / ε⌉₊ - 1 : ℕ) : ℝ) / ε⌉₊ + (⌈2 / ε⌉₊ - 1) ≤ P.s)
    (u : P.D → Fin P.s → F) {μ : P.D → ℝ} (hμ0 : ∀ α, 0 ≤ μ α) (hμ1 : ∀ α, μ α ≤ 1)
    (L : Finset (degreeLT F P.k))
    (hLa : ∀ f ∈ L, (P.k : ℝ) / ((P.s : ℝ) * P.D.card) + ε ≤
      weightedAgree μ (frsEncode P f) u) :
    L.card ≤ 1 + ⌊4 / ε ^ 2⌋₊ :=
  card_weightedList_of_wronskian_nullity (frsEncode P)
    (fun α Wp => (frsLocalKer P.s P.γ α Wp).map Wp.subtype)
    (fun W α => by
      ext x; constructor
      · rintro ⟨y, ⟨hyW, hy0⟩, rfl⟩
        exact ⟨⟨y.val, ⟨y, hyW, rfl⟩⟩, funext fun j => congrFun hy0 j, rfl⟩
      · rintro ⟨⟨_, ⟨y, hyW, rfl⟩⟩, hx0, rfl⟩
        exact ⟨y, ⟨hyW, funext fun j => congrFun hx0 j⟩, rfl⟩)
    P.hk hksn hε0 hρε hs
    (fun Wp hWp h1 h2 h3 => by
      simpa only [Submodule.finrank_map_subtype_eq] using
        folded_wronskian_nullity_bound P Wp hWp rfl h1 h2 h3)
    hμ0 hμ1 (gw_affine_trap_foldedRS P hksn hε0 hρε hs u hμ1) hLa

/-- **Unconditional capacity-approaching `IsListDecodable` for Folded Reed–Solomon codes**
(`Cslib.Code.FoldedRSProximityGaps.foldedRS`) up to radius `1 - ρ - ε` with constant list size
`1 + ⌊4 / ε ^ 2⌋₊` in every characteristic. -/
theorem isListDecodable_foldedRS_capacity {F : Type*} [Field F] [DecidableEq F] (P : FRSParams F)
    {ε : ℝ} (hksn : P.k < P.s * P.D.card) (hε0 : 0 < ε)
    (hρε : (P.k : ℝ) / ((P.s : ℝ) * P.D.card) + ε < 1)
    (hs : ⌈2 * ((⌈2 / ε⌉₊ - 1 : ℕ) : ℝ) / ε⌉₊ + (⌈2 / ε⌉₊ - 1) ≤ P.s) :
    IsListDecodable (foldedRS P : Set (P.D → Fin P.s → F))
      (1 - (P.k : ℝ) / ((P.s : ℝ) * P.D.card) - ε) (1 + ⌊4 / ε ^ 2⌋₊) :=
  isListDecodable_range_of_weightedList (frsEncode P) (by simpa using P.hD.card_pos)
    fun u L hL => card_weightedList_foldedRS_le P hksn hε0 hρε hs u
      (fun _ => zero_le_one) (fun _ => le_rfl) L hL

/-- **Unconditional weighted list-size bound up to capacity `1 - ρ - ε` for univariate multiplicity
codes** when `ringChar F = 0 ∨ k ≤ ringChar F`. -/
theorem card_weightedList_multiplicityCode_le {F : Type*} [Field F] [DecidableEq F]
    {D : Finset F} {k s : ℕ} {ε : ℝ} (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    (hk1 : 1 ≤ k) (hksn : k < s * D.card) (hε0 : 0 < ε)
    (hρε : (k : ℝ) / ((s : ℝ) * D.card) + ε < 1)
    (hs : ⌈2 * ((⌈2 / ε⌉₊ - 1 : ℕ) : ℝ) / ε⌉₊ + (⌈2 / ε⌉₊ - 1) ≤ s)
    (u : D → Fin s → F) {μ : D → ℝ} (hμ0 : ∀ α, 0 ≤ μ α) (hμ1 : ∀ α, μ α ≤ 1)
    (L : Finset (degreeLT F k))
    (hLa : ∀ f ∈ L, (k : ℝ) / ((s : ℝ) * D.card) + ε ≤
      weightedAgree μ (multiplicityEncode D k s f) u) :
    L.card ≤ 1 + ⌊4 / ε ^ 2⌋₊ :=
  card_weightedList_of_wronskian_nullity (multiplicityEncode D k s)
    (fun α Wp => (multLocalKer s α Wp).map Wp.subtype)
    (fun W α => by
      ext x; constructor
      · rintro ⟨y, ⟨hyW, hy0⟩, rfl⟩; exact ⟨⟨y.val, ⟨y, hyW, rfl⟩⟩, hy0, rfl⟩
      · rintro ⟨⟨_, ⟨y, hyW, rfl⟩⟩, hx0, rfl⟩; exact ⟨y, ⟨hyW, hx0⟩, rfl⟩)
    hk1 hksn hε0 hρε hs
    (fun Wp hWp h1 h2 h3 => by
      simpa only [Submodule.finrank_map_subtype_eq] using
        hasse_wronskian_nullity_bound hchar D Wp hWp rfl h1 h2 h3)
    hμ0 hμ1 (gw_affine_trap_multiplicityCode hchar hk1 hksn hε0 hρε hs u hμ1) hLa

/-- **Unconditional capacity-approaching `IsListDecodable` for univariate multiplicity codes**
(`multiplicityCode D k s`) up to radius `1 - ρ - ε` with constant list size `1 + ⌊4 / ε ^ 2⌋₊`
when `ringChar F = 0 ∨ k ≤ ringChar F`. -/
theorem isListDecodable_multiplicityCode_capacity {F : Type*} [Field F] [DecidableEq F]
    {D : Finset F} {k s : ℕ} {ε : ℝ} (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    (hk1 : 1 ≤ k) (hksn : k < s * D.card) (hε0 : 0 < ε)
    (hρε : (k : ℝ) / ((s : ℝ) * D.card) + ε < 1)
    (hs : ⌈2 * ((⌈2 / ε⌉₊ - 1 : ℕ) : ℝ) / ε⌉₊ + (⌈2 / ε⌉₊ - 1) ≤ s) :
    IsListDecodable (multiplicityCode D k s : Set (D → Fin s → F))
      (1 - (k : ℝ) / ((s : ℝ) * D.card) - ε) (1 + ⌊4 / ε ^ 2⌋₊) :=
  isListDecodable_range_of_weightedList (multiplicityEncode D k s)
    (by rw [Fintype.card_coe]; exact Nat.pos_of_ne_zero fun h => by simp [h] at hksn)
    fun u L hL => card_weightedList_multiplicityCode_le hchar hk1 hksn hε0 hρε hs u
      (fun _ => zero_le_one) (fun _ => le_rfl) L hL

/-! ### Sharpness Controls: `k ≤ s` Repetition Collapse & Exact `s ≥ 9` Folding Threshold -/

/-- **Repetition-collapse negative control (FRS):** whenever `P.k ≤ P.s`, every single block
evaluation `f ↦ frsEval P.s P.γ α f` is injective on `degreeLT F P.k` (`d_min = |P.D|`). -/
theorem foldedRS_blockEval_injective_of_le {F : Type*} [Field F] (P : FRSParams F)
    (hks : P.k ≤ P.s) (α : P.D) :
    Function.Injective fun f : degreeLT F P.k => frsEval P.s P.γ (α : F) f.val := by
  classical
  intro f g hfg; by_contra hne
  obtain ⟨h0, hdeg⟩ := sub_ne_zero_and_natDegree_lt hne
  have hi_inj : Function.Injective fun j : Fin P.s => P.γ ^ (j : ℕ) * (α : F) := fun j₁ j₂ h =>
    congrArg Prod.snd (P.horb (a₁ := (α, j₁)) (a₂ := (α, j₂)) h)
  have hcard := card_filter_eval_eq_zero_le hi_inj h0
  have hall : #{j : Fin P.s | (f.val - g.val).eval (P.γ ^ (j : ℕ) * (α : F)) = 0} = P.s := by
    rw [Finset.filter_eq_self.2 (fun j _ => by
      simpa [frsEval, sub_eq_zero] using congrFun hfg j), card_univ, Fintype.card_fin]
  omega

/-- **Repetition-collapse negative control (Multiplicity):** whenever `k ≤ s`, every single
block evaluation `f ↦ hasseJet s α f` is injective on `degreeLT F k` (`d_min = |D|`). -/
theorem multiplicityCode_blockEval_injective_of_le {F : Type*} [Field F] {k s : ℕ}
    (hks : k ≤ s) (α : F) :
    Function.Injective fun f : degreeLT F k => hasseJet s α f.val := by
  intro f g hfg; by_contra hne
  obtain ⟨h0, hdeg⟩ := sub_ne_zero_and_natDegree_lt hne
  have hdvd : (X - C α) ^ s ∣ f.val - g.val := by
    rw [Polynomial.X_sub_C_pow_dvd_iff_taylor_coeff]
    intro j hj
    have := congrFun hfg ⟨j, hj⟩
    simp only [hasseJet] at this
    rw [Polynomial.taylor_coeff, map_sub, eval_sub, this, sub_self]
  have hle := Polynomial.natDegree_le_of_dvd hdvd h0
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hle
  omega

/-- **Exact asymptotic minimum folding threshold (`s ≥ 9`):** for integers `1 ≤ r ≤ s`, there exists
a rate `ρ ∈ (0, 1)` where `gwRadius s r ρ > 1 - √ρ` if and only if `2 ≤ r` and
`(r + 1) ^ 2 < (r - 1) * s`, whose minimum integer solution is `s = 9` (`r ∈ {3, 4}`). -/
theorem gw_min_folding_threshold {s r : ℕ} (hr1 : 1 ≤ r) (hrs : r ≤ s) :
    (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 1 - Real.sqrt ρ < gwRadius s r ρ) ↔
      2 ≤ r ∧ (r + 1) ^ 2 < (r - 1) * s := by
  have hw_pos : (0 : ℝ) < (s : ℝ) - r + 1 := by
    have : (r : ℝ) ≤ s := Nat.cast_le.2 hrs; linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  set A : ℝ := ((r : ℝ) / ((r : ℝ) + 1)) * ((s : ℝ) / ((s : ℝ) - r + 1))
  set B : ℝ := 1 / ((r : ℝ) + 1)
  have hA_pos : 0 < A := by
    have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    positivity
  have hiff_quad : ∀ x : ℝ, 0 < x → x < 1 →
      (1 - Real.sqrt (x ^ 2) < gwRadius s r (x ^ 2) ↔ A * x ^ 2 - x + B < 0) := fun x hx0 _ => by
    rw [Real.sqrt_sq hx0.le, gwRadius]; constructor <;> intro h <;> linarith
  have hdisc : 4 * A * B < 1 ↔ 2 ≤ r ∧ (r + 1) ^ 2 < (r - 1) * s := by
    have hmul : 4 * A * B < 1 ↔
        4 * (r : ℝ) * s < ((r : ℝ) + 1) ^ 2 * ((s : ℝ) - r + 1) := by
      simp only [A, B]; field_simp
    rw [hmul]; constructor
    · intro h
      have hr2 : 2 ≤ r := by
        by_contra hlt; have : r = 1 := by omega
        subst this; simp at h; nlinarith
      refine ⟨hr2, ?_⟩
      have hfac : (((r - 1 : ℕ) : ℝ) * (s : ℝ) - ((r + 1 : ℕ) : ℝ) ^ 2) *
          ((r - 1 : ℕ) : ℝ) > 0 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; nlinarith
      have hpos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
      have : ((r + 1 : ℕ) : ℝ) ^ 2 < ((r - 1 : ℕ) : ℝ) * (s : ℝ) := by nlinarith
      exact_mod_cast this
    · rintro ⟨hr2, hlt⟩
      have hR : ((r + 1 : ℕ) : ℝ) ^ 2 < ((r - 1 : ℕ) : ℝ) * (s : ℝ) := by exact_mod_cast hlt
      rw [Nat.cast_sub (by omega : 1 ≤ r)] at hR; push_cast at hR
      have hgt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
      nlinarith
  constructor
  · rintro ⟨ρ, hρ0, hρ1, hgt⟩
    set x := Real.sqrt ρ
    have hx0 : 0 < x := Real.sqrt_pos.2 hρ0
    have hx1 : x < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ0.le hρ1
    have hq : A * x ^ 2 - x + B < 0 := (hiff_quad x hx0 hx1).1 (by rwa [Real.sq_sqrt hρ0.le])
    exact hdisc.1 (by nlinarith [sq_nonneg (2 * A * x - 1)])
  · intro h
    have h4 : 4 * A * B < 1 := hdisc.2 h
    set x := 1 / (2 * A)
    have hx0 : 0 < x := by positivity
    have hA_gt : (1 : ℝ) / 2 < A := by
      have : 2 ≤ r := h.1
      have hgt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
      have : (r : ℝ) ≤ s := Nat.cast_le.2 hrs
      simp only [A]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2)]
      field_simp; nlinarith
    have hx1 : x < 1 := by simp only [x]; rw [div_lt_one (by positivity)]; linarith
    refine ⟨x ^ 2, by positivity, by nlinarith, (hiff_quad x hx0 hx1).2 ?_⟩
    have : A * x ^ 2 - x + B = (4 * A * B - 1) / (4 * A) := by simp only [x]; field_simp; ring
    rw [this]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)

end Cslib.Code.Capacity
