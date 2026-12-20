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
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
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

private theorem coeff_mul_add_of_natDegree_le (p q : F[X]) {M N : ℕ}
    (hp : p.natDegree ≤ M) (hq : q.natDegree ≤ N) :
    (p * q).coeff (M + N) = p.coeff M * q.coeff N := by
  refine (Polynomial.coeff_mul p q (M + N)).trans <|
    Finset.sum_eq_single (M, N) (fun ⟨a, b⟩ hx hne => ?_) (by simp)
  have := Finset.mem_antidiagonal.1 hx
  rcases lt_or_gt_of_ne (fun h : a = M => hne (Prod.ext h (by omega))) with h | h
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by omega : N < b))]
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt h)]

private theorem exists_nonzero_ker_of_finrank_lt {U W : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (Φ : U →ₗ[F] W) (hlt : finrank F W < finrank F U) :
    ∃ x : U, x ≠ 0 ∧ Φ x = 0 := by
  have hne : LinearMap.ker Φ ≠ ⊥ := fun h => by
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    rw [h, finrank_bot, add_zero] at h1
    exact (Submodule.finrank_le (LinearMap.range Φ)).not_gt (h1.symm ▸ hlt)
  obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨x, hxne, LinearMap.mem_ker.1 hxker⟩

/-- Helper: strict degree bound `< D₀` for `A₀ + ∑ j, A_j * g_j` when `deg g_j < k` and
`D_X = D₀ + 1 - k`. -/
private theorem degree_add_sum_mul_lt {r D₀ D_X k : ℕ} (hDX : D_X = D₀ + 1 - k) (hkD₀ : k ≤ D₀)
    (A₀ : degreeLT F D₀) (A : Fin r → degreeLT F D_X) (g : Fin r → F[X])
    (hg : ∀ j, g j ≠ 0 → (g j).natDegree < k) :
    (A₀.val + ∑ j : Fin r, (A j).val * g j).degree < D₀ := by
  refine (Polynomial.degree_add_le _ _).trans_lt <| max_lt (mem_degreeLT.1 A₀.property) <|
    (Polynomial.degree_sum_le _ _).trans_lt <|
      (Finset.sup_lt_iff (WithBot.bot_lt_coe D₀)).2 fun j _ => ?_
  by_cases h : (A j).val = 0 ∨ g j = 0
  · rcases h with h | h <;> simp [h]
  · push Not at h
    rw [Polynomial.degree_eq_natDegree (mul_ne_zero h.1 h.2)]
    have := (Polynomial.natDegree_lt_iff_degree_lt h.1).2 (mem_degreeLT.1 (A j).property)
    have := hg j h.2
    exact WithBot.coe_lt_coe.2 (Polynomial.natDegree_mul_le.trans_lt (by omega))

/-- Helper: injectivity of the folded-RS orbit evaluation map restricted to the first `w ≤ P.s`
shifts. -/
private theorem frs_orbit_window_injective (P : FRSParams F) {w : ℕ} (hw : w ≤ P.s) :
    Function.Injective fun p : P.D × Fin w => P.γ ^ (p.2 : ℕ) * (p.1 : F) := fun p q h => by
  have hpair := P.horb (a₁ := (p.1, ⟨p.2, by omega⟩)) (a₂ := (q.1, ⟨q.2, by omega⟩)) h
  exact Prod.ext (congrArg (Prod.fst : P.D × Fin P.s → P.D) hpair)
    (Fin.ext (congrArg (fun t : P.D × Fin P.s => (t.2 : ℕ)) hpair))

/-- Helper: a polynomial of degree `< D₀` vanishing on `Sf × Fin w` with `D₀ ≤ |Sf| * w` is `0`. -/
private theorem eq_zero_of_frs_vanish (P : FRSParams F) {w D₀ : ℕ} (hw : w ≤ P.s)
    {Q : F[X]} (hQ : Q.degree < D₀) {Sf : Finset P.D} (hcard : D₀ ≤ Sf.card * w)
    (hvan : ∀ α ∈ Sf, ∀ j : Fin w, Q.eval (P.γ ^ (j : ℕ) * (α : F)) = 0) : Q = 0 := by
  classical
  by_contra hQ0
  have hle := (Finset.card_le_card (s := Sf ×ˢ (univ : Finset (Fin w))) fun p hp =>
    mem_filter.2 ⟨mem_univ _, hvan p.1 (mem_product.1 hp).1 p.2⟩).trans
    (card_filter_eval_eq_zero_le (frs_orbit_window_injective P hw) hQ0)
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hle
  have := (Polynomial.natDegree_lt_iff_degree_lt hQ0).2 hQ
  omega

/-- Helper: a polynomial of degree `< D₀` whose `w`-order Hasse jet vanishes on `Sf` with
`D₀ ≤ |Sf| * w` is `0`. -/
private theorem eq_zero_of_hasseJet_vanish {w D₀ : ℕ} {Q : F[X]} (hQ : Q.degree < D₀)
    {Sf : Finset F} (hcard : D₀ ≤ Sf.card * w)
    (hvan : ∀ α ∈ Sf, ∀ j : Fin w, (Q.hasseDeriv j.val).eval α = 0) : Q = 0 := by
  by_contra hQ0
  have hdvd : (∏ α ∈ Sf, (X - C α) ^ w) ∣ Q :=
    Finset.prod_dvd_of_coprime (fun _ _ _ _ hne => (isCoprime_X_sub_C_of_ne hne).pow)
      fun α hα => Polynomial.X_sub_C_pow_dvd_iff_taylor_coeff.2 fun j hj => by
        simpa [Polynomial.taylor_coeff] using hvan α hα ⟨j, hj⟩
  have hle := Polynomial.natDegree_le_of_dvd hdvd hQ0
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => (Polynomial.monic_X_sub_C _).pow _] at hle
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, sum_const,
    smul_eq_mul] at hle
  have := (Polynomial.natDegree_lt_iff_degree_lt hQ0).2 hQ
  omega

/-- Helper: nonzero kernel element for any Guruswami–Wang interpolation map into `D × Fin w → F`. -/
private theorem gw_interp_exists_ker {D : Finset F} {r w D₀ D_X : ℕ}
    (Φ : (degreeLT F D₀ × (Fin r → degreeLT F D_X)) →ₗ[F] (D × Fin w → F))
    (hdim_lt : D.card * w < D₀ + r * D_X) :
    ∃ (A₀ : degreeLT F D₀) (A : Fin r → degreeLT F D_X), (A₀, A) ≠ 0 ∧ Φ (A₀, A) = 0 := by
  have : FiniteDimensional F (degreeLT F D₀) := Module.Finite.equiv (degreeLTEquiv F D₀).symm
  have : FiniteDimensional F (degreeLT F D_X) := Module.Finite.equiv (degreeLTEquiv F D_X).symm
  obtain ⟨⟨A₀, A⟩, hne, hker⟩ := exists_nonzero_ker_of_finrank_lt Φ <| by
    simpa [Module.finrank_prod, Module.finrank_pi_fintype, (degreeLTEquiv F _).finrank_eq]
      using hdim_lt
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
  set r := ⌈2 / ε⌉₊
  set w := s - (r - 1)
  set ρ : ℝ := (k : ℝ) / ((s : ℝ) * n)
  set D₀ := ⌈(ρ + ε) * n⌉₊ * w
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hksn
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun h => by simp [h] at hksn
  have hρ0 : 0 < ρ := by positivity
  have hr2 : (2 : ℝ) ≤ (r : ℝ) * ε := (div_le_iff₀ hε0).1 (Nat.le_ceil _)
  have hr3 : 3 ≤ r := by
    by_contra
    cast_nlinarith
  have hw_lb : 2 * ((r - 1 : ℕ) : ℝ) ≤ (w : ℝ) * ε :=
    (div_le_iff₀ hε0).1 <| (Nat.le_ceil _).trans <| Nat.cast_le.2 (by omega)
  have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h => by
    simp only [h, Nat.cast_zero, zero_mul] at hw_lb
    cast_nlinarith [show 1 ≤ r - 1 by omega]
  have hw_add : w + (r - 1) = s := by omega
  have hD₀_le : D₀ ≤ n * w := Nat.mul_le_mul_right w (Nat.ceil_le.2 (by cast_nlinarith))
  have hD₀_lb : (ρ + ε) * n * w ≤ D₀ := by
    simpa [D₀] using mul_le_mul_of_nonneg_right (Nat.le_ceil ((ρ + ε) * n)) (Nat.cast_nonneg w)
  have hs_eq : (s : ℝ) = (w : ℝ) + ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hw_add.symm
  have hsρ : (s : ℝ) * ρ < (ρ + ε / 2) * w := by
    cast_nlinarith [show 1 ≤ r - 1 by omega]
  have hk_eq : ρ * ((s : ℝ) * n) = k := div_mul_cancel₀ _ (by positivity)
  have hk_lt : (k : ℝ) < (ρ + ε / 2) * (n * w) := by
    nlinarith [show (0 : ℝ) < n by positivity]
  have hk_le_D₀ : k ≤ D₀ := by
    by_contra
    cast_nlinarith
  have hdim_lt : n * w < D₀ + r * (D₀ + 1 - k) := by
    have : ((D₀ + 1 - k : ℕ) : ℝ) = (D₀ : ℝ) + 1 - k := by
      rw [Nat.cast_sub (by omega : k ≤ D₀ + 1), Nat.cast_add, Nat.cast_one]
    have h1 := mul_le_mul_of_nonneg_left hD₀_lb (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1)
    have h2 := mul_lt_mul_of_pos_left hk_lt (Nat.cast_pos.2 (by omega : 0 < r))
    cast_nlinarith [show (0 : ℝ) < (n : ℝ) * w by positivity]
  exact ⟨hr3, hw_pos, hw_add, hD₀_le, hk_le_D₀, hdim_lt,
    div_mul_eq_mul_div (s : ℝ) (w : ℝ) ρ ▸ (div_lt_iff₀ (Nat.cast_pos.2 hw_pos)).2 hsρ⟩

/-- Echelon-basis kernel dimension bound: if every monic polynomial in `ker op` maps its degree
under an `Iio k`-injective map `pt` to a root of a nonzero polynomial `R` of degree `≤ r - 1`, then
`finrank (ker op) ≤ r - 1`. -/
private theorem finrank_ker_le_of_echelon_root {k r : ℕ} (op : degreeLT F k →ₗ[F] F[X])
    {R : F[X]} (hR0 : R ≠ 0) (hRdeg : R.natDegree ≤ r - 1)
    {pt : ℕ → F} (hpt : Set.InjOn pt (Set.Iio k))
    (hroot : ∀ v : degreeLT F k, v.val.Monic → op v = 0 → R.eval (pt v.val.natDegree) = 0) :
    finrank F (LinearMap.ker op) ≤ r - 1 := by
  classical
  rw [← Submodule.finrank_map_subtype_eq (degreeLT F k) (LinearMap.ker op)]
  set Wp : Submodule F F[X] := (LinearMap.ker op).map (degreeLT F k).subtype
  obtain ⟨v, d, hd_mono, hd_lt, hvW, hv_monic, hv_deg, -⟩ :=
    exists_echelon_basis_desc (finrank F Wp) k Wp (fun _ ⟨x, _, hx⟩ => hx ▸ x.property) rfl
  have hcard := card_filter_eval_eq_zero_le
    (fun i₁ i₂ h => hd_mono.injective (hpt (hd_lt i₁) (hd_lt i₂) h)) hR0
  have hall : #{i : Fin (finrank F Wp) | R.eval (pt (d i)) = 0} = finrank F Wp := by
    rw [Finset.filter_eq_self.2 fun i _ => ?_, card_univ, Fintype.card_fin]
    obtain ⟨gi, hgi_ker, hgi_eq⟩ := Submodule.mem_map.1 (hvW i)
    change gi.val = v i at hgi_eq
    simpa [hgi_eq, hv_deg i] using
      hroot gi (hgi_eq.symm ▸ hv_monic i) (LinearMap.mem_ker.1 hgi_ker)
  omega

/-- Pick a nonzero entry of `A : Fin r → degreeLT F D_X` maximizing a key `f`. -/
private theorem exists_max_nonzero {r D_X : ℕ} {α : Type*} [LinearOrder α]
    (A : Fin r → degreeLT F D_X) (hA : A ≠ 0) (f : Fin r → α) :
    ∃ jm : Fin r, (A jm).val ≠ 0 ∧ ∀ j : Fin r, (A j).val ≠ 0 → f j ≤ f jm := by
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hA
  obtain ⟨jm, hjm, hmax⟩ := Finset.exists_max_image (univ.filter fun j => (A j).val ≠ 0) f
    ⟨j₀, mem_filter.2 ⟨mem_univ _, fun h => hj₀ (Subtype.ext h)⟩⟩
  exact ⟨jm, (mem_filter.1 hjm).2, fun j hj => hmax j (mem_filter.2 ⟨mem_univ _, hj⟩)⟩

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
  obtain ⟨jm, hjm_ne, hjm_max⟩ := exists_max_nonzero A hA fun j => (A j).val.natDegree
  set M := (A jm).val.natDegree
  let R : F[X] := ∑ j : Fin r, C ((A j).val.coeff M) * X ^ (j : ℕ)
  have hR_deg : R.natDegree ≤ r - 1 := by
    have _ (j : Fin r) : (j : ℕ) ≤ r - 1 := Nat.le_sub_one_of_lt j.isLt
    nat_degree
  have hR_ne : R ≠ 0 := fun hR0 => by
    have hcoeff := congrArg (fun p : F[X] => p.coeff (jm : ℕ)) hR0
    simp only [R, Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hcoeff
    exact Polynomial.leadingCoeff_ne_zero.2 hjm_ne (Polynomial.coeff_natDegree.symm.trans hcoeff)
  refine finrank_ker_le_of_echelon_root (frsShiftOp (k := k) γ A) hR_ne hR_deg
    (fun a ha b hb h => congrArg Fin.val (hγ (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h))
    fun v hv_monic hker => ?_
  have hcoef := congrArg (fun p : F[X] => p.coeff (M + v.val.natDegree)) hker
  rw [Polynomial.coeff_zero, frsShiftOp, LinearMap.coe_mk, AddHom.coe_mk,
    Polynomial.finsetSum_coeff] at hcoef
  simp only [R, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine (Finset.sum_congr rfl fun j _ => ?_).symm.trans hcoef
  have hM_le : (A j).val.natDegree ≤ M := by
    by_cases h0 : (A j).val = 0
    · simp [h0]
    · exact hjm_max j h0
  have hcoeff_comp : (v.val.comp (C (γ ^ (j : ℕ)) * X)).coeff v.val.natDegree =
      (γ ^ (j : ℕ)) ^ v.val.natDegree := by
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
    simp_rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, ite_eq_left (Polynomial.mem_support_iff.2 fun h0 =>
      hv_monic.ne_zero (Polynomial.leadingCoeff_eq_zero.1 h0)),
      Polynomial.coeff_natDegree, hv_monic.leadingCoeff, one_mul]
  have hnd_comp : (v.val.comp (C (γ ^ (j : ℕ)) * X)).natDegree ≤ v.val.natDegree :=
    Polynomial.natDegree_comp_le.trans (by
      simpa only [mul_one] using Nat.mul_le_mul_left v.val.natDegree
        (by nat_degree : (C (γ ^ (j : ℕ)) * X).natDegree ≤ 1))
  rw [coeff_mul_add_of_natDegree_le _ _ hM_le hnd_comp,
    hcoeff_comp, ← pow_mul, mul_comm (j : ℕ), pow_mul]

/-- Falling-factorial polynomial `∏_{t < j} (X - C t)` evaluates at `n : ℕ` to
`n.descFactorial j`. -/
private theorem eval_descPoly_natCast (j n : ℕ) :
    (∏ t ∈ Finset.range j, (X - C (t : F))).eval (n : F) = (n.descFactorial j : F) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, eval_mul, eval_sub, eval_X, eval_C, ih, Nat.descFactorial_succ]
    rcases le_or_gt j n with hjn | hjn
    · rw [Nat.cast_mul, Nat.cast_sub hjn, mul_comm]
    · simp [Nat.descFactorial_eq_zero_iff_lt.2 hjn]

/-- Helper: extracting the top coefficient of `∑ j, A j * v^{[j]}` for monic `v` of degree `d`. -/
private theorem hasse_op_top_coeff {r D_X d : ℕ} (A : Fin r → degreeLT F D_X)
    {M : ℤ} (hM : ∀ j : Fin r, (A j).val ≠ 0 → ((A j).val.natDegree : ℤ) - (j : ℕ) ≤ M)
    {v : F[X]} (hv_monic : v.Monic) (hv_deg : v.natDegree = d)
    (hker : ∑ j : Fin r, (A j).val * Polynomial.hasseDeriv (j : ℕ) v = 0) :
    ∑ j : Fin r,
      (if 0 ≤ M + (j : ℕ) then (A j).val.coeff (M + (j : ℕ)).toNat else 0) *
        ((d.choose (j : ℕ) : ℕ) : F) = 0 := by
  by_cases hMd : 0 ≤ M + d
  · have hcoef := congrArg (fun p : F[X] => p.coeff (M + d).toNat) hker
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoef
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hcoef
    by_cases hAj : (A j).val = 0
    · split_ifs <;> simp [hAj]
    · rcases lt_or_ge d (j : ℕ) with hjd | hjd
      · simp [Nat.choose_eq_zero_of_lt hjd,
          Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _ (hv_deg ▸ hjd)]
      · have := hM j hAj
        rw [ite_eq_left (by omega : 0 ≤ M + (j : ℕ)),
          show (M + d).toNat = (M + (j : ℕ)).toNat + (d - (j : ℕ)) by omega,
          coeff_mul_add_of_natDegree_le _ _ (by omega)
            (hv_deg ▸ Polynomial.natDegree_hasseDeriv_le v _),
          Polynomial.hasseDeriv_coeff, Nat.sub_add_cancel hjd, ← hv_deg,
          Polynomial.coeff_natDegree, hv_monic.leadingCoeff, mul_one, hv_deg]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rcases lt_or_ge d (j : ℕ) with hjd | hjd
    · simp [Nat.choose_eq_zero_of_lt hjd]
    · rw [ite_eq_right (by omega : ¬ 0 ≤ M + (j : ℕ)), zero_mul]

/-- Nonvanishing of `R(Z) = ∑ j, lam j / j! * ∏_{t < j} (Z - t)` when `lam` is nonzero. -/
private theorem descPoly_comb_ne_zero {r : ℕ} (lam : Fin r → F)
    (hfac : ∀ j : Fin r, (((j : ℕ).factorial : ℕ) : F) ≠ 0) (hlam : ∃ j, lam j ≠ 0) :
    (∑ j : Fin r, C (lam j * (((j : ℕ).factorial : ℕ) : F)⁻¹) *
      ∏ t ∈ Finset.range (j : ℕ), (X - C (t : F))) ≠ 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ := hlam
  let T : Finset (Fin r) := univ.filter fun j => lam j ≠ 0
  have hTne : T.Nonempty := ⟨j₀, mem_filter.2 ⟨mem_univ _, hj₀⟩⟩
  set jmax := T.max' hTne
  intro hR0
  have hcoeff := congrArg (fun p : F[X] => p.coeff (jmax : ℕ)) hR0
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single jmax _ (by simp)]
    at hcoeff
  · have hmd := monic_and_natDegree_prod_X_sub_C (jmax : ℕ) (fun t => (t : F))
    have hlc := hmd.1.leadingCoeff
    rw [Polynomial.leadingCoeff, hmd.2] at hlc
    rw [Polynomial.coeff_C_mul, hlc, mul_one] at hcoeff
    exact mul_ne_zero (mem_filter.1 (T.max'_mem hTne)).2 (inv_ne_zero (hfac jmax)) hcoeff
  · intro j _ hne
    by_cases hj : lam j = 0
    · simp [hj]
    · have hlt : (j : ℕ) < (jmax : ℕ) := lt_of_le_of_ne
        (Fin.le_iff_val_le_val.1 (T.le_max' j (mem_filter.2 ⟨mem_univ _, hj⟩)))
        (Fin.val_ne_of_ne hne)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
        ((monic_and_natDegree_prod_X_sub_C (j : ℕ) (fun t => (t : F))).2.symm ▸ hlt), mul_zero]

/-- Kernel dimension bound `≤ r - 1` for `multHasseOp A` when `char = 0 ∨ k ≤ char`. -/
private theorem mult_hasse_op_finrank_ker_le {k D_X r : ℕ}
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    (A : Fin r → degreeLT F D_X) (hA : A ≠ 0) :
    finrank F (LinearMap.ker (multHasseOp (k := k) A)) ≤ r - 1 := by
  have : FiniteDimensional F (degreeLT F k) := Module.Finite.equiv (degreeLTEquiv F k).symm
  by_cases hkr : k ≤ r - 1
  · exact (Submodule.finrank_le _).trans <| by simpa [(degreeLTEquiv F k).finrank_eq] using hkr
  have hchar' : CharZeroOrGt F (k - 1) := hchar.imp id fun h => by omega
  have hfac_ne (j : Fin r) : (((j : ℕ).factorial : ℕ) : F) ≠ 0 :=
    hchar'.factorial_ne_zero (by omega)
  obtain ⟨jM, hjM_ne, hjM_max⟩ :=
    exists_max_nonzero A hA fun j => ((A j).val.natDegree : ℤ) - (j : ℕ)
  set M : ℤ := ((A jM).val.natDegree : ℤ) - (jM : ℕ)
  let lam : Fin r → F := fun j =>
    if 0 ≤ M + (j : ℕ) then (A j).val.coeff (M + (j : ℕ)).toNat else 0
  let R : F[X] := ∑ j : Fin r, C (lam j * (((j : ℕ).factorial : ℕ) : F)⁻¹) *
    ∏ t ∈ Finset.range (j : ℕ), (X - C (t : F))
  have hR_deg : R.natDegree ≤ r - 1 :=
    (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun j _ =>
      Polynomial.natDegree_mul_le.trans <| by
        rw [Polynomial.natDegree_C, zero_add, (monic_and_natDegree_prod_X_sub_C _ _).2]
        omega
  have hR_ne : R ≠ 0 := descPoly_comb_ne_zero lam hfac_ne ⟨jM, by
    simpa [lam, M, Polynomial.coeff_natDegree] using Polynomial.leadingCoeff_ne_zero.2 hjM_ne⟩
  refine finrank_ker_le_of_echelon_root (multHasseOp (k := k) A) hR_ne hR_deg
    (fun _ ha _ hb => hchar'.natCast_eq_imp_eq (Nat.le_pred_of_lt ha) (Nat.le_pred_of_lt hb))
    fun v hv_monic hker => ?_
  rw [← hasse_op_top_coeff A hjM_max hv_monic rfl hker]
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
              omega⟩ = 0)
    (f : degreeLT F k) (Sf : Finset D) (hSf : t₀ ≤ Sf.card)
    (hagree : ∀ α ∈ Sf, hasseJet s (α : F) f.val = u α) :
    A₀.val + ∑ j : Fin r, (A j).val * Polynomial.hasseDeriv (j : ℕ) f.val = 0 := by
  refine eq_zero_of_hasseJet_vanish
    (degree_add_sum_mul_lt hDX hkD₀ A₀ A (fun j => Polynomial.hasseDeriv (j : ℕ) f.val) fun j hhf =>
      (Polynomial.natDegree_hasseDeriv_le _ _).trans_lt <| (Nat.sub_le _ _).trans_lt <|
        (Polynomial.natDegree_lt_iff_degree_lt fun h0 => hhf (by simp [h0])).2
          (mem_degreeLT.1 f.property))
    (Sf := Sf.map ⟨Subtype.val, Subtype.val_injective⟩)
    (by simpa [hD₀] using Nat.mul_le_mul_right w hSf) fun x hx a => ?_
  obtain ⟨α, hα, rfl⟩ := Finset.mem_map.1 hx
  rw [← hA_ker (α, a)]
  simp only [map_add, map_sum, Polynomial.hasseDeriv_mul, Polynomial.eval_add, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_attach (Finset.antidiagonal a.val)]
  refine Finset.sum_congr rfl fun ab _ => ?_
  have hc := LinearMap.congr_fun (Polynomial.hasseDeriv_comp (R := F) ab.val.2 j.val) f.val
  have hidx := congrFun (hagree α hα) ⟨ab.val.2 + j.val, by
    have := Finset.mem_antidiagonal.1 ab.property
    omega⟩
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, hasseJet,
    Function.Embedding.coeFn_mk] at hc hidx ⊢
  rw [Polynomial.eval_mul, hc, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast,
    hidx, mul_assoc]

/-- Double-counting lower bound for `weightedAgree` over a list `L`. -/
private theorem weightedAgree_double_count {ι β : Type*} [Fintype ι] [DecidableEq β]
    {V : Type*} (enc : V → ι → β) {μ : ι → ℝ} (y : ι → β) {αs : ℝ}
    (hn : 0 < Fintype.card ι) (L : Finset V) (hLa : ∀ f ∈ L, αs ≤ weightedAgree μ (enc f) y) :
    (L.card : ℝ) * (αs * Fintype.card ι) ≤
      ∑ i : ι, μ i * ((L.filter fun f => enc f i = y i).card : ℝ) := by
  calc (L.card : ℝ) * (αs * Fintype.card ι)
      = ∑ _f ∈ L, αs * Fintype.card ι := by simp
    _ ≤ ∑ f ∈ L, ∑ i ∈ univ.filter fun i => enc f i = y i, μ i :=
        sum_le_sum fun f hf => (le_div_iff₀ (Nat.cast_pos.2 hn)).1 (hLa f hf)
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
      add_mul, Finset.sum_add_distrib]
    ring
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
            have := Finset.mem_antidiagonal.1 ab.property
            have := p.2.isLt
            have := j.isLt
            omega⟩
  map_add' x y := funext fun p => by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, map_add,
      eval_add, add_mul, Finset.sum_add_distrib]
    ring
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
  suffices ∀ m ≤ d, ∀ g (W : Submodule F V) [FiniteDimensional F W], finrank F W = m →
      ∀ L : Finset V, (∀ f ∈ L, f - g ∈ W) → (∀ f ∈ L, αs ≤ weightedAgree μ (enc f) y) →
        (L.card : ℝ) ≤ c * m + 1 from this _ hV₀ g₀ V₀ rfl L hLA hLa
  intro m
  induction m using Nat.strongRecOn with | ind m ih =>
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
    have hAi (i : ι) :
        ((L.filter fun f => enc f i = y i).card : ℝ) ≤ 1 + (finrank F ↥(Ki i) : ℝ) * θ := by
      set Ai := L.filter fun f => enc f i = y i
      rcases Ai.eq_empty_or_nonempty with hemp | ⟨f₀, hf₀⟩
      · simp only [hemp, card_empty, Nat.cast_zero]
        positivity
      · rcases eq_or_lt_of_le (hmW ▸ Submodule.finrank_mono (inf_le_left : Ki i ≤ W)) with hEq | hLt
        · have := card_le_card (filter_subset (fun f => enc f i = y i) L)
          rw [hEq, mul_div_cancel₀ _ hmR.ne']
          cast_linarith
        · have : FiniteDimensional F ↥(Ki i) := Submodule.finiteDimensional_of_le inf_le_left
          have hsub := ih _ hLt (hLt.le.trans hmd) f₀ (Ki i) rfl Ai
            (fun f hf =>
              ⟨by simpa using W.sub_mem (hLW f (mem_filter.1 hf).1) (hLW f₀ (mem_filter.1 hf₀).1),
              by simpa [LinearMap.mem_ker, sub_eq_zero] using
                (mem_filter.1 hf).2.trans (mem_filter.1 hf₀).2.symm⟩)
            (fun f hf => hLa f (mem_filter.1 hf).1)
          nlinarith [Nat.cast_nonneg (α := ℝ) (finrank F ↥(Ki i))]
    have h2 : ∑ i : ι, μ i * ((L.filter fun f => enc f i = y i).card : ℝ) ≤
        (Fintype.card ι : ℝ) + θ * ∑ i : ι, (finrank F ↥(Ki i) : ℝ) := by
      simpa [Finset.sum_add_distrib, Finset.mul_sum] using sum_le_sum fun i (_ : i ∈ univ) =>
        (mul_le_mul_of_nonneg_left (hAi i) (hμ0 i)).trans <|
          (mul_le_of_le_one_left (by positivity) (hμ1 i)).trans_eq (congrArg (1 + ·) (mul_comm _ _))
    have h1 := weightedAgree_double_count enc y hn L hLa
    have h3 := mul_le_mul_of_nonneg_left (hmW ▸ hker W (hmW ▸ hmpos) (hmW ▸ hmd)) hθ0
    rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hmR.ne'] at h3
    have h4 : (L.card : ℝ) * αs ≤ 1 + ((L.card : ℝ) - 1) * ρt :=
      le_of_mul_le_mul_right (by linarith) (Nat.cast_pos.2 hn)
    cast_nlinarith [(div_mul_cancel₀ (1 - αs) (sub_ne_zero.2 hρα.ne') : c * (αs - ρt) = 1 - αs)]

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
  refine eq_zero_of_frs_vanish P (by omega)
    (degree_add_sum_mul_lt hDX hkD₀ A₀ A (fun j => f.val.comp (C (P.γ ^ (j : ℕ)) * X))
      fun j hc => (Polynomial.natDegree_comp_le.trans (by
        simpa only [mul_one] using Nat.mul_le_mul_left f.val.natDegree
          (by nat_degree : (C (P.γ ^ (j : ℕ)) * X).natDegree ≤ 1))).trans_lt
        ((Polynomial.natDegree_lt_iff_degree_lt fun h0 => hc (by simp [h0])).2
          (mem_degreeLT.1 f.property)))
    (hD₀ ▸ Nat.mul_le_mul_right w hSf) fun α hα a => ?_
  rw [← hA_ker (α, a)]
  simp only [eval_add, eval_finsetSum, eval_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have hidx := congrFun (hagree α hα) ⟨(a : ℕ) + (j : ℕ), by have := a.isLt; have := j.isLt; omega⟩
  simpa [frsEval, eval_comp, pow_add, mul_assoc, mul_comm, mul_left_comm] using hidx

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
  obtain ⟨A₀, A, hA_ne, hA_ker⟩ := gw_interp_exists_ker (frsInterpMap P hw_add u) hdim_lt
  have hA_nonzero : A ≠ 0 := fun hA0 => hA_ne <| Prod.ext (Subtype.ext <|
    eq_zero_of_frs_vanish P (w := P.s - (⌈2 / ε⌉₊ - 1)) (by omega) (mem_degreeLT.1 A₀.property)
      (Sf := univ) (by simpa using hD₀_le) fun α _ j => by
        simpa [frsInterpMap, hA0] using congrFun hA_ker (α, j)) hA0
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
  obtain ⟨A₀, A, hA_ne, hA_ker⟩ := gw_interp_exists_ker (multInterpMap D hw_add u) hdim_lt
  have hA_nonzero : A ≠ 0 := fun hA0 => hA_ne <| Prod.ext (Subtype.ext <|
    eq_zero_of_hasseJet_vanish (mem_degreeLT.1 A₀.property) hD₀_le fun α hα j => by
      simpa [multInterpMap, hA0] using congrFun hA_ker (⟨α, hα⟩, j)) hA0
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
  set n := Fintype.card ι
  set w := s - (⌈2 / ε⌉₊ - 1)
  set ρ : ℝ := (k : ℝ) / ((s : ℝ) * n)
  set ρt : ℝ := (s : ℝ) / w * ρ
  obtain ⟨hr3, hw_pos, _, _, _, _, hρt_lt⟩ := gw_capacity_params hk1 hksn hε0 hρε hs
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hksn
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun h => by simp [h] at hksn
  have hρtn : ρt * n = k / w := by
    simp only [ρt, ρ]
    field_simp
  have hbd := affine_weighted_listSize_le enc hn (by linarith : ρt < ρ + ε) hρε.le
    (fun W hm1 hmd => by
      have hmR : (w : ℝ) * ∑ i : ι, (finrank F ↥(W ⊓ ((LinearMap.proj i).comp enc).ker) : ℝ) ≤
          (finrank F W : ℝ) * k := by
        exact_mod_cast (Nat.mul_le_mul_right _ (by omega : w ≤ s - finrank F W + 1)).trans
          (hker W hm1 (by omega))
      rw [mul_assoc, hρtn, mul_div_assoc']
      exact (le_div_iff₀ (Nat.cast_pos.2 hw_pos)).2 (by linarith))
    hμ0 hμ1 u hV₀ hLA hLa
  have hr_sub : ((⌈2 / ε⌉₊ - 1 : ℕ) : ℝ) < 2 / ε := by
    rw [Nat.cast_sub (by omega)]
    linarith [Nat.ceil_lt_add_one (div_nonneg zero_le_two hε0.le)]
  have hc_lt : (1 - (ρ + ε)) / (ρ + ε - ρt) < 2 / ε :=
    (div_lt_div_iff₀ (by linarith) hε0).2 (by nlinarith [show (0 : ℝ) < ρ by positivity])
  exact Nat.lt_succ_iff.1 <| Nat.cast_lt (α := ℝ).1 <| by
    push_cast
    cast_nlinarith [Nat.lt_floor_add_one (4 / ε ^ 2), show (2 / ε) * (2 / ε) = 4 / ε ^ 2 by ring]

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
  simp only [weightedAgree, hpre c hc, sum_const, nsmul_eq_mul, mul_one,
    le_div_iff₀ (Nat.cast_pos (α := ℝ).2 hn)]
  cast_linarith [card_filter_eq_add_hammingDist c u, (hB hc).2]

/-- Unified capacity weighted list-size bound from an affine trap and a polynomial-space Wronskian
local-kernel nullity bound on `W.map (degreeLT F k).subtype`. -/
private theorem card_weightedList_of_wronskian_nullity {F : Type*} [Field F] [DecidableEq F]
    {D : Finset F} {k s : ℕ} {ε : ℝ} (enc : degreeLT F k →ₗ[F] (D → Fin s → F))
    (localKer : F → (Wp : Submodule F F[X]) → Submodule F Wp)
    (hlocal : ∀ (Wp : Submodule F F[X]) (α : D) (f : degreeLT F k) (hf : f.val ∈ Wp),
      (⟨f.val, hf⟩ : Wp) ∈ localKer (α : F) Wp ↔ enc f α = 0)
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
  simp only [← Fintype.card_coe] at hksn hρε hLa htr
  refine card_weightedList_le_of_trap_and_ker enc hk1 hksn hε0 hρε hs
    (fun W hm1 hms => ?_) hμ0 hμ1 hV₀ (fun f hf => htr f (hLa f hf)) hLa
  let Wp : Submodule F F[X] := W.map (degreeLT F k).subtype
  have hdim : finrank F Wp = finrank F W := Submodule.finrank_map_subtype_eq _ W
  have hker_eq (α : D) :
      finrank F ↥(W ⊓ ((LinearMap.proj α).comp enc).ker) = finrank F (localKer (α : F) Wp) := by
    rw [← Submodule.finrank_map_subtype_eq (degreeLT F k), ← Submodule.finrank_map_subtype_eq Wp]
    exact congrArg (fun S : Submodule F F[X] => finrank F S) <| Submodule.ext fun x =>
      ⟨fun ⟨y, hy, hx⟩ => ⟨⟨y.val, ⟨y, hy.1, rfl⟩⟩, (hlocal Wp α y ⟨y, hy.1, rfl⟩).2 hy.2, hx⟩,
       fun ⟨⟨_, ⟨y, hy, rfl⟩⟩, hx0, hx⟩ => ⟨y, ⟨hy, (hlocal Wp α y ⟨y, hy, rfl⟩).1 hx0⟩, hx⟩⟩
  simp_rw [hker_eq, ← hdim]
  have hWp : Wp ≤ degreeLT F k := fun _ ⟨x, _, hx⟩ => hx ▸ x.property
  exact (hnull Wp hWp (hdim ▸ hm1) ((Submodule.finrank_mono hWp).trans_eq
    (by simp [(degreeLTEquiv F k).finrank_eq])) (hdim ▸ hms)).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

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
  card_weightedList_of_wronskian_nullity (frsEncode P) (frsLocalKer P.s P.γ)
    (fun _ _ _ _ => Iff.rfl) P.hk hksn hε0 hρε hs
    (fun Wp hWp => folded_wronskian_nullity_bound P Wp hWp rfl)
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
  card_weightedList_of_wronskian_nullity (multiplicityEncode D k s) (multLocalKer s)
    (fun _ _ _ _ => Iff.rfl) hk1 hksn hε0 hρε hs
    (fun Wp hWp => hasse_wronskian_nullity_bound hchar D Wp hWp rfl)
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
    Function.Injective fun f : degreeLT F P.k => frsEval P.s P.γ (α : F) f.val := fun f g hfg =>
  Subtype.ext <| sub_eq_zero.1 <|
    eq_zero_of_frs_vanish P le_rfl
      (mem_degreeLT.1 ((degreeLT F P.k).sub_mem f.property g.property)) (Sf := {α})
      (by simpa using hks) fun β hβ j => by
        rw [mem_singleton.1 hβ, eval_sub, sub_eq_zero]
        exact congrFun hfg j

/-- **Repetition-collapse negative control (Multiplicity):** whenever `k ≤ s`, every single
block evaluation `f ↦ hasseJet s α f` is injective on `degreeLT F k` (`d_min = |D|`). -/
theorem multiplicityCode_blockEval_injective_of_le {F : Type*} [Field F] {k s : ℕ}
    (hks : k ≤ s) (α : F) :
    Function.Injective fun f : degreeLT F k => hasseJet s α f.val := fun f g hfg =>
  Subtype.ext <| sub_eq_zero.1 <|
    eq_zero_of_hasseJet_vanish
      (mem_degreeLT.1 ((degreeLT F k).sub_mem f.property g.property)) (Sf := {α})
      (by simpa using hks) fun β hβ j => by
        rw [mem_singleton.1 hβ, map_sub, eval_sub, sub_eq_zero]
        exact congrFun hfg j

/-- **Exact asymptotic minimum folding threshold (`s ≥ 9`):** for integers `1 ≤ r ≤ s`, there exists
a rate `ρ ∈ (0, 1)` where `gwRadius s r ρ > 1 - √ρ` if and only if `2 ≤ r` and
`(r + 1) ^ 2 < (r - 1) * s`, whose minimum integer solution is `s = 9` (`r ∈ {3, 4}`). -/
theorem gw_min_folding_threshold {s r : ℕ} (hr1 : 1 ≤ r) (hrs : r ≤ s) :
    (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 1 - Real.sqrt ρ < gwRadius s r ρ) ↔
      2 ≤ r ∧ (r + 1) ^ 2 < (r - 1) * s := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  have hw_pos : (0 : ℝ) < (s : ℝ) - r + 1 := by cast_linarith
  set A : ℝ := ((r : ℝ) / ((r : ℝ) + 1)) * ((s : ℝ) / ((s : ℝ) - r + 1))
  set B : ℝ := 1 / ((r : ℝ) + 1)
  have hA_pos : 0 < A := by positivity
  have hdisc : 4 * A * B < 1 ↔ 2 ≤ r ∧ (r + 1) ^ 2 < (r - 1) * s := by
    have hmul : 4 * A * B < 1 ↔ 0 < ((r : ℝ) - 1) * (((r : ℝ) - 1) * s - ((r : ℝ) + 1) ^ 2) := by
      rw [← sub_pos, show 1 - 4 * A * B =
          ((r : ℝ) - 1) * (((r : ℝ) - 1) * s - ((r : ℝ) + 1) ^ 2) /
            (((r : ℝ) + 1) ^ 2 * ((s : ℝ) - r + 1)) by
        simp only [A, B]
        field_simp
        ring]
      exact div_pos_iff_of_pos_right (by positivity)
    rw [hmul]
    by_cases hr2 : 2 ≤ r
    · rw [mul_pos_iff_of_pos_left (by cast_linarith : (0 : ℝ) < (r : ℝ) - 1), sub_pos,
        ← Nat.cast_one, ← Nat.cast_sub hr1, ← Nat.cast_add, ← Nat.cast_pow, ← Nat.cast_mul,
        Nat.cast_lt]
      simp [hr2]
    · have : r = 1 := by omega
      subst this
      simp
  constructor
  · rintro ⟨ρ, hρ0, _, hgt⟩
    rw [gwRadius] at hgt
    have hq : A * (Real.sqrt ρ) ^ 2 - Real.sqrt ρ + B < 0 := by
      rw [Real.sq_sqrt hρ0.le]
      linarith
    exact hdisc.1 (by nlinarith [sq_nonneg (2 * A * Real.sqrt ρ - 1)])
  · intro h
    have h4 := hdisc.2 h
    have hA_gt : (1 : ℝ) / 2 < A :=
      lt_of_lt_of_le ((div_lt_div_iff₀ (by norm_num) (by positivity)).2 (by cast_linarith [h.1]))
        (le_mul_of_one_le_right (by positivity) ((one_le_div hw_pos).2 (by cast_linarith)))
    set x := 1 / (2 * A)
    have hx1 : x < 1 := (div_lt_one (by positivity)).2 (by linarith)
    refine ⟨x ^ 2, by positivity, by nlinarith [show 0 < x by positivity], ?_⟩
    rw [Real.sqrt_sq (by positivity), gwRadius]
    have hquad : A * x ^ 2 - x + B = (4 * A * B - 1) / (4 * A) := by
      simp only [x]
      field_simp
      ring
    linarith [div_neg_of_neg_of_pos (sub_neg.2 h4) (by positivity : (0 : ℝ) < 4 * A)]

end Cslib.Code.Capacity
