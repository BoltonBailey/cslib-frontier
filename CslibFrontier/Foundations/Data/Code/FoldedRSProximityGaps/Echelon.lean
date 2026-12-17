/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Double-Echelon Polynomial Bases and Wronskian Determinant Helpers

Polynomial-degree echelon bases (descending by `natDegree` and ascending by `natTrailingDegree`),
basis-extension lemmas, and determinant divisibility and leading-coefficient machinery shared by
the folded-Wronskian and Hasse–Wronskian nullity bounds.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.exists_echelon_basis_desc`: descending monic echelon basis of a
  subspace `V ≤ degreeLT F k` with strictly increasing `natDegree`.
* `Cslib.Code.FoldedRSProximityGaps.exists_echelon_basis_asc`: ascending echelon basis of a
  subspace `V ≤ degreeLT F k` with strictly increasing `natTrailingDegree`.
* `Cslib.Code.FoldedRSProximityGaps.exists_change_of_basis_matrix`: invertible change-of-basis
  matrix between two linearly independent `d`-tuples in a `d`-dimensional subspace.
* `Cslib.Code.FoldedRSProximityGaps.exists_basis_extending_submodule`: basis of `V` whose first
  `finrank F K` elements lie in a submodule `K ≤ V`.
* `Cslib.Code.FoldedRSProximityGaps.pow_finrank_dvd_det_of_forall_mem_dvd`: local-kernel
  divisibility transfer for linear-operator Wronskian determinants.
* `Cslib.Code.FoldedRSProximityGaps.sum_mul_le_natDegree_of_coprime_pow_dvd`: degree bound from
  pairwise-coprime monic divisors of a nonzero polynomial.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Polynomial Finset

/-! ### Polynomial Coefficient, Coprimality, and Degree Helpers -/

/-- The `n`-th coefficient distributes over finite sums of polynomials. -/
theorem coeff_finset_sum {F ι : Type*} [CommRing F] (s : Finset ι) (f : ι → F[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff F n) f s

/-- Pairwise coprimality of `X - C a` and `X - C b` for `a ≠ b` over a field. -/
theorem isCoprime_X_sub_C_of_ne {F : Type*} [Field F] {a b : F} (h : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  refine ⟨Polynomial.C (b - a)⁻¹, Polynomial.C (-(b - a)⁻¹), ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr h.symm
  calc Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
        Polynomial.C (-(b - a)⁻¹) * (Polynomial.X - Polynomial.C b)
      = Polynomial.C (b - a)⁻¹ * Polynomial.C (b - a) := by
        simp only [map_neg, map_sub]; ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hba, map_one]

/-- Product degree and top-coefficient formula when each factor has `natDegree ≤ e i`. -/
theorem natDegree_prod_le_and_coeff_sum {F ι : Type*} [CommRing F]
    (s : Finset ι) (p : ι → F[X]) (e : ι → ℕ) (hdeg : ∀ i ∈ s, (p i).natDegree ≤ e i) :
    (∏ i ∈ s, p i).natDegree ≤ ∑ i ∈ s, e i ∧
      (∏ i ∈ s, p i).coeff (∑ i ∈ s, e i) = ∏ i ∈ s, (p i).coeff (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdeg_a : (p a).natDegree ≤ e a := hdeg a (mem_insert_self a s)
    obtain ⟨ih_deg, ih_coeff⟩ := ih fun i hi => hdeg i (mem_insert_of_mem hi)
    rw [prod_insert ha, sum_insert ha, prod_insert ha]
    refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdeg_a ih_deg), ?_⟩
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (e a, ∑ i ∈ s, e i)]
    · rw [ih_coeff]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases h1 : e a < x.fst
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_a h1), zero_mul]
      · have h2 : ∑ i ∈ s, e i < x.snd := by
          rcases x with ⟨x1, x2⟩
          simp only [ne_eq, Prod.mk.injEq] at hne hx h1 ⊢
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih_deg h2), mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl))

/-- A product of `n` linear factors `X - C (f t)` is monic of `natDegree = n`. -/
theorem monic_and_natDegree_prod_X_sub_C {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (f : ℕ → R) :
    (∏ t ∈ Finset.range n, (Polynomial.X - Polynomial.C (f t))).Monic ∧
      (∏ t ∈ Finset.range n, (Polynomial.X - Polynomial.C (f t))).natDegree = n :=
  ⟨Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _, by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]⟩

/-- Column-factor divisibility for determinants over any commutative ring. -/
theorem prod_dvd_det_of_col_dvd {R : Type*} [CommRing R] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) (p : Fin d → R) (h : ∀ i j, p j ∣ A i j) :
    (∏ j : Fin d, p j) ∣ A.det := by
  let B : Matrix (Fin d) (Fin d) R := Matrix.of fun i j => Classical.choose (h i j)
  have hAB : A = B * Matrix.diagonal p := by
    ext i j
    simp only [Matrix.mul_diagonal, B, Matrix.of_apply]
    exact (Classical.choose_spec (h i j)).trans (mul_comm _ _)
  rw [hAB, Matrix.det_mul, Matrix.det_diagonal]
  exact dvd_mul_left _ _

/-! ### Linear Independence and Double-Echelon Bases -/

/-- If every nonempty subset `S ⊆ Fin d` has an index `i₀ ∈ S` whose polynomial has a nonzero
coefficient at some degree `m` where all other `i ∈ S` vanish, then `v` is linearly independent. -/
private theorem linearIndependent_of_unique_coeff {F : Type*} [Field F] {d : ℕ}
    (v : Fin d → F[X])
    (huniq : ∀ S : Finset (Fin d), S.Nonempty →
      ∃ i₀ ∈ S, ∃ m : ℕ, (v i₀).coeff m ≠ 0 ∧ ∀ i ∈ S, i ≠ i₀ → (v i).coeff m = 0) :
    LinearIndependent F v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let S := Finset.univ.filter (fun i : Fin d => c i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀S, m, hvm, hzero⟩ := huniq S hS
  have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).right
  have hcoeff := congrArg (fun p : F[X] => p.coeff m) hc
  rw [coeff_finset_sum, Polynomial.coeff_zero, Finset.sum_eq_single i₀] at hcoeff
  · rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul] at hcoeff
    exact mul_ne_zero hci₀ hvm hcoeff
  · intro i _ hne_i
    rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]
    by_cases hci : c i = 0
    · rw [hci, zero_mul]
    · rw [hzero i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩) hne_i, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- Polynomials with strictly increasing `natDegree` are linearly independent. -/
theorem linearIndependent_of_strictMono_natDegree {F : Type*} [Field F] {d : ℕ}
    (v : Fin d → F[X]) (e : Fin d → ℕ) (he : StrictMono e)
    (h0 : ∀ i, v i ≠ 0) (hdeg : ∀ i, (v i).natDegree = e i) :
    LinearIndependent F v :=
  linearIndependent_of_unique_coeff v fun S hS =>
    ⟨S.max' hS, Finset.max'_mem S hS, e (S.max' hS),
      by rw [← hdeg, Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr (h0 _),
      fun i hi hne => Polynomial.coeff_eq_zero_of_natDegree_lt <|
        (hdeg i).symm ▸ he (lt_of_le_of_ne (Finset.le_max' S i hi) hne)⟩

/-- Polynomials with strictly increasing `natTrailingDegree` are linearly independent. -/
theorem linearIndependent_of_strictMono_natTrailingDegree {F : Type*} [Field F] {d : ℕ}
    (w : Fin d → F[X]) (b : Fin d → ℕ) (hb : StrictMono b)
    (h0 : ∀ i, w i ≠ 0) (htdeg : ∀ i, (w i).natTrailingDegree = b i) :
    LinearIndependent F w :=
  linearIndependent_of_unique_coeff w fun S hS =>
    ⟨S.min' hS, Finset.min'_mem S hS, b (S.min' hS),
      by rw [← htdeg]; exact Polynomial.trailingCoeff_ne_zero.mpr (h0 _),
      fun i hi hne => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree <|
        (htdeg i).symm ▸ hb (lt_of_le_of_ne (Finset.min'_le S i hi) hne.symm)⟩

private theorem natDegree_lt_of_mem_degreeLT {F : Type*} [Field F] {k : ℕ} {f : F[X]}
    (hf : f ∈ Polynomial.degreeLT F k) (hf0 : f ≠ 0) : f.natDegree < k := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hf0] at hf
  exact_mod_cast hf

private theorem nonempty_degFilter {F : Type*} [Field F] {d k : ℕ}
    {V : Submodule F F[X]} (hdim : Module.finrank F V = d + 1)
    (δ : F[X] → ℕ) [DecidablePred fun m => ∃ f ∈ V, f ≠ (0 : F[X]) ∧ δ f = m]
    (hδ : ∀ f ∈ V, f ≠ (0 : F[X]) → δ f < k) :
    ((Finset.range k).filter fun m => ∃ f ∈ V, f ≠ (0 : F[X]) ∧ δ f = m).Nonempty := by
  have : FiniteDimensional F V := FiniteDimensional.of_finrank_pos (by omega)
  have hVne : ∃ f ∈ V, f ≠ (0 : F[X]) := by
    by_contra h
    push Not at h
    have hbot : V = ⊥ := (Submodule.eq_bot_iff V).mpr h
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨f, hfV, hf0⟩ := hVne
  exact ⟨δ f, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hδ f hfV hf0), f, hfV, hf0, rfl⟩⟩

/-- Kernel of the `m`-th coefficient functional on `V`, viewed as a submodule `V' ≤ V` of
codimension `1` when some `f ∈ V` has `f.coeff m ≠ 0`. -/
private theorem exists_coeff_ker_submodule {F : Type*} [Field F] {d : ℕ}
    (V : Submodule F F[X]) (hdim : Module.finrank F V = d + 1)
    (m : ℕ) {f : F[X]} (hfV : f ∈ V) (hfc : f.coeff m ≠ 0) :
    ∃ V' : Submodule F F[X], V' ≤ V ∧ Module.finrank F V' = d ∧
      ∀ x ∈ V', x.coeff m = 0 := by
  have : FiniteDimensional F V := FiniteDimensional.of_finrank_pos (by omega)
  let φ : V →ₗ[F] F := (Polynomial.lcoeff F m).comp V.subtype
  have hφ_surj : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    refine ⟨(c * (f.coeff m)⁻¹) • ⟨f, hfV⟩, ?_⟩
    change ((c * (f.coeff m)⁻¹) • f).coeff m = c
    rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]
    field_simp [hfc]
  have hker_dim : Module.finrank F (LinearMap.ker φ) = d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hφ_surj, finrank_top, Module.finrank_self, hdim] at hrn
    omega
  refine ⟨(LinearMap.ker φ).map V.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact x.property
  · rw [Submodule.finrank_map_subtype_eq]; exact hker_dim
  · rintro _ ⟨x, hx, rfl⟩; exact hx

/-- Descending echelon basis of `V ≤ degreeLT F k` of dimension `d`. -/
theorem exists_echelon_basis_desc {F : Type*} [Field F] :
    ∀ (d k : ℕ) (V : Submodule F F[X]), V ≤ Polynomial.degreeLT F k → Module.finrank F V = d →
      ∃ (v : Fin d → F[X]) (e : Fin d → ℕ),
        StrictMono e ∧ (∀ i, e i < k) ∧ (∀ i, v i ∈ V) ∧
        (∀ i, (v i).Monic) ∧ (∀ i, (v i).natDegree = e i) ∧
        LinearIndependent F v := by
  intro d
  induction d with
  | zero =>
    intro k V _ _
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  | succ d ih =>
    intro k V hV hdim
    classical
    let degSet := (Finset.range k).filter fun m => ∃ f ∈ V, f ≠ (0 : F[X]) ∧ f.natDegree = m
    have hdegSet_ne : degSet.Nonempty :=
      nonempty_degFilter hdim Polynomial.natDegree fun _ hfV hf0 =>
        natDegree_lt_of_mem_degreeLT (hV hfV) hf0
    let emax := degSet.max' hdegSet_ne
    have hemax_mem : emax ∈ degSet := Finset.max'_mem degSet hdegSet_ne
    have hemax_lt : emax < k := Finset.mem_range.mp (Finset.mem_filter.mp hemax_mem).left
    obtain ⟨fstar, hfstarV, hfstar0, hfstar_deg⟩ := (Finset.mem_filter.mp hemax_mem).right
    let vd : F[X] := fstar.leadingCoeff⁻¹ • fstar
    have hvdV : vd ∈ V := V.smul_mem _ hfstarV
    have hinv_ne : fstar.leadingCoeff⁻¹ ≠ 0 :=
      inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hfstar0)
    have hvd_deg : vd.natDegree = emax := by
      dsimp only [vd]
      rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hinv_ne, hfstar_deg]
    have hvd_monic : vd.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hvd_deg]
      dsimp only [vd]
      rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, ← hfstar_deg,
        Polynomial.coeff_natDegree]
      exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hfstar0)
    have hvd_c : vd.coeff emax ≠ 0 := by
      rw [← hvd_deg, Polynomial.coeff_natDegree, hvd_monic.leadingCoeff]
      exact one_ne_zero
    obtain ⟨V', hV'_sub, hV'_dim, hV'_ker⟩ := exists_coeff_ker_submodule V hdim emax hvdV hvd_c
    have hV'_le : V' ≤ Polynomial.degreeLT F emax := by
      intro x hxV'
      by_cases hx0 : x = 0
      · rw [hx0]; exact Submodule.zero_mem _
      · have hxV : x ∈ V := hV'_sub hxV'
        have hx_le : x.natDegree ≤ emax := Finset.le_max' degSet x.natDegree <|
          Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (natDegree_lt_of_mem_degreeLT (hV hxV) hx0), x, hxV, hx0, rfl⟩
        have hx_ne : x.natDegree ≠ emax := fun heq =>
          Polynomial.leadingCoeff_ne_zero.mpr hx0 <| by
            rw [Polynomial.leadingCoeff, heq]; exact hV'_ker x hxV'
        rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hx0]
        exact_mod_cast lt_of_le_of_ne hx_le hx_ne
    obtain ⟨v', e', he'_mono, he'_lt, hv'V', hv'_monic, hv'_deg, _⟩ := ih emax V' hV'_le hV'_dim
    let v : Fin (d + 1) → F[X] := Fin.snoc v' vd
    let e : Fin (d + 1) → ℕ := Fin.snoc e' emax
    have he_mono : StrictMono e := by
      intro i j hij
      refine Fin.lastCases (fun hij => absurd hij (not_lt_of_ge (Fin.le_last j)))
        (fun i' hij => Fin.lastCases
          (fun _ => by simpa only [e, Fin.snoc_castSucc, Fin.snoc_last] using he'_lt i')
          (fun j' hij => by
            simpa only [e, Fin.snoc_castSucc] using
              he'_mono (Fin.castSucc_lt_castSucc_iff.mp hij)) j hij) i hij
    have hv_monic : ∀ i, (v i).Monic :=
      Fin.lastCases (by simpa only [v, Fin.snoc_last] using hvd_monic)
        (fun i' => by simpa only [v, Fin.snoc_castSucc] using hv'_monic i')
    have hv_deg : ∀ i, (v i).natDegree = e i :=
      Fin.lastCases (by simpa only [v, e, Fin.snoc_last] using hvd_deg)
        (fun i' => by simpa only [v, e, Fin.snoc_castSucc] using hv'_deg i')
    refine ⟨v, e, he_mono,
      Fin.lastCases (by simpa only [e, Fin.snoc_last] using hemax_lt)
        (fun i' => by simpa only [e, Fin.snoc_castSucc] using lt_trans (he'_lt i') hemax_lt),
      Fin.lastCases (by simpa only [v, Fin.snoc_last] using hvdV)
        (fun i' => by simpa only [v, Fin.snoc_castSucc] using hV'_sub (hv'V' i')),
      hv_monic, hv_deg,
      linearIndependent_of_strictMono_natDegree v e he_mono (fun i => (hv_monic i).ne_zero) hv_deg⟩

/-- Ascending echelon basis of `V ≤ degreeLT F k` of dimension `d` (strictly increasing trailing
degrees). -/
theorem exists_echelon_basis_asc {F : Type*} [Field F] :
    ∀ (d k : ℕ) (V : Submodule F F[X]), V ≤ Polynomial.degreeLT F k → Module.finrank F V = d →
      ∃ (w : Fin d → F[X]) (b : Fin d → ℕ),
        StrictMono b ∧ (∀ i, w i ∈ V) ∧ (∀ i, w i ≠ 0) ∧
        (∀ i, (w i).natTrailingDegree = b i) ∧ LinearIndependent F w := by
  intro d
  induction d with
  | zero =>
    intro k V _ _
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  | succ d ih =>
    intro k V hV hdim
    classical
    have htdeg_lt : ∀ f ∈ V, f ≠ (0 : F[X]) → f.natTrailingDegree < k := fun f hfV hf0 =>
      lt_of_le_of_lt (Polynomial.natTrailingDegree_le_natDegree f)
        (natDegree_lt_of_mem_degreeLT (hV hfV) hf0)
    let tdegSet := (Finset.range k).filter fun m =>
      ∃ f ∈ V, f ≠ (0 : F[X]) ∧ f.natTrailingDegree = m
    have htdegSet_ne : tdegSet.Nonempty :=
      nonempty_degFilter hdim Polynomial.natTrailingDegree htdeg_lt
    let bmin := tdegSet.min' htdegSet_ne
    have hbmin_mem : bmin ∈ tdegSet := Finset.min'_mem tdegSet htdegSet_ne
    obtain ⟨w0, hw0V, hw00, hw0_tdeg⟩ := (Finset.mem_filter.mp hbmin_mem).right
    have hw0_c : w0.coeff bmin ≠ 0 := by
      rw [← hw0_tdeg]
      exact Polynomial.trailingCoeff_ne_zero.mpr hw00
    obtain ⟨V', hV'_sub, hV'_dim, hV'_ker⟩ := exists_coeff_ker_submodule V hdim bmin hw0V hw0_c
    obtain ⟨w', b', hb'_mono, hw'V', hw'0, hw'_tdeg, _⟩ :=
      ih k V' (hV'_sub.trans hV) hV'_dim
    have hbmin_lt : ∀ i, bmin < b' i := fun i => by
      have hxV : w' i ∈ V := hV'_sub (hw'V' i)
      have hle : bmin ≤ (w' i).natTrailingDegree := Finset.min'_le tdegSet _ <|
        Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (htdeg_lt _ hxV (hw'0 i)), w' i, hxV, hw'0 i, rfl⟩
      have hne : bmin ≠ (w' i).natTrailingDegree := fun heq =>
        Polynomial.trailingCoeff_ne_zero.mpr (hw'0 i) <| by
          rw [Polynomial.trailingCoeff, ← heq]; exact hV'_ker _ (hw'V' i)
      rw [← hw'_tdeg i]
      exact lt_of_le_of_ne hle hne
    let w : Fin (d + 1) → F[X] := Fin.cons w0 w'
    let b : Fin (d + 1) → ℕ := Fin.cons bmin b'
    have hb_mono : StrictMono b := by
      intro i j hij
      refine Fin.cases
        (fun hij => Fin.cases (fun hij => absurd hij (lt_irrefl _))
          (fun j' _ => by simpa only [b, Fin.cons_zero, Fin.cons_succ] using hbmin_lt j') j hij)
        (fun i' hij => Fin.cases (fun hij => absurd hij (Fin.not_lt_zero _))
          (fun j' hij => by
            simpa only [b, Fin.cons_succ] using hb'_mono (Fin.succ_lt_succ_iff.mp hij)) j hij)
        i hij
    have hw0 : ∀ i, w i ≠ 0 :=
      Fin.cases (by simpa only [w, Fin.cons_zero] using hw00)
        (fun i' => by simpa only [w, Fin.cons_succ] using hw'0 i')
    have hw_tdeg : ∀ i, (w i).natTrailingDegree = b i :=
      Fin.cases (by simpa only [w, b, Fin.cons_zero] using hw0_tdeg)
        (fun i' => by simpa only [w, b, Fin.cons_succ] using hw'_tdeg i')
    refine ⟨w, b, hb_mono,
      Fin.cases (by simpa only [w, Fin.cons_zero] using hw0V)
        (fun i' => by simpa only [w, Fin.cons_succ] using hV'_sub (hw'V' i')),
      hw0, hw_tdeg,
      linearIndependent_of_strictMono_natTrailingDegree w b hb_mono hw0 hw_tdeg⟩

/-! ### Basis Change, Index Bounds, and Submodule Extension -/

/-- Invertible change-of-basis matrix between two linearly independent `d`-tuples in `V`. -/
theorem exists_change_of_basis_matrix {F : Type*} [Field F] {d : ℕ}
    (V : Submodule F F[X]) (hdim : Module.finrank F V = d)
    (v v' : Fin d → F[X]) (hvV : ∀ i, v i ∈ V) (hv'V : ∀ i, v' i ∈ V)
    (hv_li : LinearIndependent F v) (hv'_li : LinearIndependent F v') :
    ∃ Cmat : Matrix (Fin d) (Fin d) F, Cmat.det ≠ 0 ∧
      ∀ u, v' u = ∑ a : Fin d, Cmat a u • v a := by
  by_cases hd0 : d = 0
  · subst hd0
    exact ⟨1, by simp, fun u => u.elim0⟩
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have toSub_li (w : Fin d → F[X]) (hw : ∀ i, w i ∈ V) (hli : LinearIndependent F w) :
      LinearIndependent F (fun i => (⟨w i, hw i⟩ : V)) :=
    LinearIndependent.of_comp V.subtype hli
  let B : Module.Basis (Fin d) F V :=
    basisOfLinearIndependentOfCardEqFinrank (toSub_li v hvV hv_li)
      (by rw [Fintype.card_fin, hdim])
  let B' : Module.Basis (Fin d) F V :=
    basisOfLinearIndependentOfCardEqFinrank (toSub_li v' hv'V hv'_li)
      (by rw [Fintype.card_fin, hdim])
  let Cmat : Matrix (Fin d) (Fin d) F := B.toMatrix B'
  have hC_det : Cmat.det ≠ 0 := by
    intro h0
    have hmul := congrArg Matrix.det (B.toMatrix_mul_toMatrix_flip B')
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hmul
    exact zero_ne_one hmul
  refine ⟨Cmat, hC_det, fun u => ?_⟩
  have h1 : B' u = ∑ a : Fin d, Cmat a u • B a := (B.sum_repr (B' u)).symm
  have h2 := congrArg V.subtype h1
  rw [map_sum] at h2
  simpa only [B, B', coe_basisOfLinearIndependentOfCardEqFinrank, map_smul,
    Submodule.subtype_apply] using h2

/-- Downward bound on strictly monotone `e : Fin d → ℕ` with `e i < k`. -/
theorem strictMono_le_sub_add {d k : ℕ} (e : Fin d → ℕ) (he : StrictMono e)
    (hlt : ∀ i, e i < k) : ∀ i : Fin d, e i + d ≤ k + (i : ℕ) := by
  suffices ∀ m (i : Fin d), d - 1 - (i : ℕ) = m → e i + d ≤ k + (i : ℕ) from
    fun i => this _ i rfl
  intro m
  induction m with
  | zero =>
    intro i hi
    have hlt_i := hlt i
    omega
  | succ m ih =>
    intro i hi
    have hi1 : (i : ℕ) + 1 < d := by omega
    let i' : Fin d := ⟨(i : ℕ) + 1, hi1⟩
    have hi'_val : (i' : ℕ) = (i : ℕ) + 1 := rfl
    have h1 := ih i' (by omega)
    have hlt' : e i < e i' := he (by simp only [Fin.lt_def, hi'_val]; omega)
    omega

/-- Upward bound on strictly monotone `b : Fin d → ℕ`. -/
theorem strictMono_ge_val {d : ℕ} (b : Fin d → ℕ) (hb : StrictMono b) :
    ∀ i : Fin d, (i : ℕ) ≤ b i := by
  suffices ∀ (n : ℕ) (h : n < d), n ≤ b ⟨n, h⟩ from fun i => this i.val i.isLt
  intro n
  induction n with
  | zero => intro _; exact Nat.zero_le _
  | succ n ih =>
    intro h
    have hlt : b ⟨n, by omega⟩ < b ⟨n + 1, h⟩ := hb (by simp [Fin.lt_def])
    have h1 := ih (by omega)
    omega

/-- Sum of `i : Fin d` equals `d.choose 2`. -/
theorem sum_fin_val_eq_choose_two (d : ℕ) :
    (∑ i : Fin d, (i : ℕ)) = d.choose 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    ring

/-- Upper bound on the sum of a strictly monotone `e : Fin d → ℕ` bounded by `< k`. -/
theorem sum_strictMono_lt_le {d k : ℕ} (e : Fin d → ℕ) (he : StrictMono e)
    (hlt : ∀ i, e i < k) (hdk : d ≤ k) :
    (∑ u : Fin d, e u) ≤ d * (k - d) + d.choose 2 := by
  have h1 : (∑ u : Fin d, e u) + d * d ≤ d * k + d.choose 2 := by
    calc (∑ u : Fin d, e u) + d * d
        = ∑ u : Fin d, (e u + d) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
      _ ≤ ∑ u : Fin d, (k + (u : ℕ)) :=
          Finset.sum_le_sum fun u _ => strictMono_le_sub_add e he hlt u
      _ = d * k + d.choose 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, sum_fin_val_eq_choose_two]
  have h2 : d * (k - d) + d * d = d * k := by rw [← mul_add, Nat.sub_add_cancel hdk]
  omega

/-- A submodule `K ≤ V` of a finite-dimensional space containing a nonzero vector has positive
`finrank`. -/
theorem one_le_finrank_of_exists_ne_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {K : Submodule F V} {x : V} (hxK : x ∈ K) (hx0 : x ≠ 0) :
    1 ≤ Module.finrank F K := by
  have : FiniteDimensional F K := FiniteDimensional.of_injective K.subtype K.subtype_injective
  exact Nat.pos_of_ne_zero fun h0 =>
    hx0 ((Submodule.mem_bot F).mp ((Submodule.finrank_eq_zero.mp h0) ▸ hxK))

private theorem basis_coeff_eq_zero_of_sum_coe_eq_zero {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {m : ℕ} {K : Submodule F V}
    (B : Module.Basis (Fin m) F K) (g : Fin m → F)
    (h : ∑ j : Fin m, g j • (B j : V) = 0) : ∀ j : Fin m, g j = 0 := by
  have hK : ∑ j : Fin m, g j • B j = 0 := K.subtype_injective <| by
    rw [map_zero, map_sum]
    simpa only [map_smul, Submodule.subtype_apply] using h
  intro j
  have hrep := congrArg (fun x : K => B.repr x j) hK
  rw [map_zero, zero_apply, map_sum] at hrep
  rw [sum_apply] at hrep
  simpa only [map_smul, B.repr_self, smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] using hrep

/-- Extend a basis of a submodule `K ≤ V` to a basis of `V`. -/
theorem exists_basis_extending_submodule {F : Type*} [Field F]
    (V : Submodule F F[X]) [FiniteDimensional F V] {d : ℕ} (hdim : Module.finrank F V = d)
    (K : Submodule F V) :
    ∃ u : Fin d → V,
      LinearIndependent F (fun i => (u i : F[X])) ∧
      (∀ i : Fin d, (i : ℕ) < Module.finrank F K → u i ∈ K) := by
  obtain ⟨K', hcompl⟩ := Submodule.exists_isCompl K
  have hsum_dim : Module.finrank F K + Module.finrank F K' = d := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq K K'
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdim] at h1
    exact h1.symm
  have : FiniteDimensional F K := FiniteDimensional.of_injective K.subtype K.subtype_injective
  have : FiniteDimensional F K' := FiniteDimensional.of_injective K'.subtype K'.subtype_injective
  have : Module.Free F K := Module.Free.of_divisionRing F K
  have : Module.Free F K' := Module.Free.of_divisionRing F K'
  set k1 := Module.finrank F K
  set k2 := Module.finrank F K'
  obtain ⟨B1⟩ : Nonempty (Module.Basis (Fin k1) F K) := ⟨Module.finBasis F K⟩
  obtain ⟨B2⟩ : Nonempty (Module.Basis (Fin k2) F K') := ⟨Module.finBasis F K'⟩
  let e : Fin k1 ⊕ Fin k2 ≃ Fin d := finSumFinEquiv.trans (finCongr hsum_dim)
  let u : Fin d → V := fun i =>
    Sum.elim (fun j : Fin k1 => (B1 j : V)) (fun j : Fin k2 => (B2 j : V)) (e.symm i)
  refine ⟨u, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcV : ∑ i : Fin d, c i • u i = (0 : V) := V.subtype_injective <| by
      rw [map_zero, map_sum]
      simpa only [map_smul, Submodule.subtype_apply] using hc
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type] at hcV
    simp only [u, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] at hcV
    have hmem1 : ∑ j : Fin k1, c (e (Sum.inl j)) • (B1 j : V) ∈ K :=
      Submodule.sum_mem K fun j _ => Submodule.smul_mem K _ (B1 j).property
    have hmem2 : ∑ j : Fin k2, c (e (Sum.inr j)) • (B2 j : V) ∈ K' :=
      Submodule.sum_mem K' fun j _ => Submodule.smul_mem K' _ (B2 j).property
    have hsum1_zero : ∑ j : Fin k1, c (e (Sum.inl j)) • (B1 j : V) = 0 := by
      have hinf : ∑ j : Fin k1, c (e (Sum.inl j)) • (B1 j : V) ∈ K ⊓ K' :=
        ⟨hmem1, eq_neg_of_add_eq_zero_left hcV ▸ K'.neg_mem hmem2⟩
      rwa [hcompl.inf_eq_bot] at hinf
    have hsum2_zero : ∑ j : Fin k2, c (e (Sum.inr j)) • (B2 j : V) = 0 := by
      rwa [hsum1_zero, zero_add] at hcV
    have h1_zero := basis_coeff_eq_zero_of_sum_coe_eq_zero B1 _ hsum1_zero
    have h2_zero := basis_coeff_eq_zero_of_sum_coe_eq_zero B2 _ hsum2_zero
    intro i
    rw [← e.apply_symm_apply i]
    cases e.symm i with
    | inl j => exact h1_zero j
    | inr j => exact h2_zero j
  · intro i hi
    have he_eq : e (Sum.inl ⟨(i : ℕ), hi⟩) = i := Fin.ext (by simp [e])
    have hsymm : e.symm i = Sum.inl ⟨(i : ℕ), hi⟩ := e.symm_apply_eq.mpr he_eq.symm
    simp only [u, hsymm, Sum.elim_inl]
    exact (B1 ⟨(i : ℕ), hi⟩).property

/-! ### Linear-Operator Wronskian Determinant Helpers -/

/-- Transfer divisibility of a linear-operator Wronskian determinant across bases of `V`. -/
theorem dvd_det_linearMap_matrix_of_basis {F : Type*} [Field F] {d : ℕ}
    (L : Fin d → F[X] →ₗ[F] F[X])
    (V : Submodule F F[X]) (hdim : Module.finrank F V = d)
    (v v' : Fin d → F[X]) (hvV : ∀ i, v i ∈ V) (hv'V : ∀ i, v' i ∈ V)
    (hv_li : LinearIndependent F v) (hv'_li : LinearIndependent F v')
    {p : F[X]} (hdvd : p ∣ (Matrix.of fun j u => L j (v' u)).det) :
    p ∣ (Matrix.of fun j u => L j (v u)).det := by
  obtain ⟨Cmat, hC_det, hv'_eq⟩ :=
    exists_change_of_basis_matrix V hdim v v' hvV hv'V hv_li hv'_li
  have hmat : (Matrix.of fun j u => L j (v' u)) =
      (Matrix.of fun j u => L j (v u)) * Cmat.map Polynomial.C := by
    funext j u
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
    rw [hv'_eq u, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, Polynomial.smul_eq_C_mul, mul_comm]
  have hdet : (Cmat.map Polynomial.C).det = Polynomial.C Cmat.det :=
    (RingHom.map_det Polynomial.C Cmat).symm
  rw [hmat, Matrix.det_mul, hdet] at hdvd
  rcases hdvd with ⟨q, hq⟩
  refine ⟨q * Polynomial.C Cmat.det⁻¹, ?_⟩
  have h1 := congrArg (fun r => r * Polynomial.C Cmat.det⁻¹) hq
  simp only [mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hC_det, map_one, mul_one] at h1
  exact h1

/-- If `p` divides `L j x` for every `x ∈ K` and `j : Fin d`, then `p ^ finrank F K` divides
the Wronskian determinant of any basis `v` of `V`. -/
theorem pow_finrank_dvd_det_of_forall_mem_dvd {F : Type*} [Field F] {d : ℕ}
    (L : Fin d → F[X] →ₗ[F] F[X])
    (V : Submodule F F[X]) [FiniteDimensional F V] (hdim : Module.finrank F V = d)
    (v : Fin d → F[X]) (hvV : ∀ i, v i ∈ V) (hv_li : LinearIndependent F v)
    (K : Submodule F V) (p : F[X])
    (hdvd : ∀ x ∈ K, ∀ j : Fin d, p ∣ L j x.val) :
    p ^ Module.finrank F K ∣ (Matrix.of fun j u => L j (v u)).det := by
  set ν := Module.finrank F K
  obtain ⟨u, hu_li, hu_ker⟩ := exists_basis_extending_submodule V hdim K
  have hν_le : ν ≤ d := hdim ▸ Submodule.finrank_le K
  have hdvd_u : (∏ i : Fin d, if (i : ℕ) < ν then p else 1) ∣
      (Matrix.of fun j i => L j (u i : F[X])).det := by
    apply prod_dvd_det_of_col_dvd
    intro j i
    split_ifs with hi
    · exact hdvd (u i) (hu_ker i hi) j
    · exact one_dvd _
  have hprod_eq : (∏ i : Fin d, if (i : ℕ) < ν then p else 1) = p ^ ν := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    have hcard : (Finset.univ.filter fun i : Fin d => (i : ℕ) < ν).card = (Finset.range ν).card :=
      Finset.card_bij (fun i _ => (i : ℕ))
        (fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).right)
        (fun _ _ _ _ h => Fin.ext h)
        (fun n hn => ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hν_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
    rw [hcard, Finset.card_range]
  rw [hprod_eq] at hdvd_u
  exact dvd_det_linearMap_matrix_of_basis L V hdim v (fun i => (u i : F[X])) hvV
    (fun i => (u i).property) hv_li hu_li hdvd_u

/-- Degree bound and `E`-th coefficient formula for a polynomial matrix determinant from
per-permutation product bounds. -/
theorem natDegree_det_le_and_coeff_eq {F : Type*} [CommRing F] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) F[X]) (A : Matrix (Fin d) (Fin d) F) (E : ℕ)
    (h : ∀ π : Equiv.Perm (Fin d),
      (∏ u : Fin d, M (π u) u).natDegree ≤ E ∧
      (∏ u : Fin d, M (π u) u).coeff E = ∏ u : Fin d, A (π u) u) :
    M.det.natDegree ≤ E ∧ M.det.coeff E = A.det := by
  rw [Matrix.det_apply]
  have hterm : ∀ π : Equiv.Perm (Fin d),
      (Equiv.Perm.sign π • ∏ u : Fin d, M (π u) u).natDegree ≤ E ∧
      (Equiv.Perm.sign π • ∏ u : Fin d, M (π u) u).coeff E =
        Equiv.Perm.sign π • ∏ u : Fin d, A (π u) u := fun π => by
    obtain ⟨hd, hc⟩ := h π
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rw [hs, one_smul, one_smul]; exact ⟨hd, hc⟩
    · rw [hs, Units.smul_def, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
        neg_one_zsmul, Polynomial.natDegree_neg, Polynomial.coeff_neg]
      exact ⟨hd, congrArg Neg.neg hc⟩
  refine ⟨(Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun π _ => (hterm π).left), ?_⟩
  rw [coeff_finset_sum]
  simp_rw [(hterm _).right]
  rw [Matrix.det_apply]

/-- Degree bound from pairwise-coprime monic power divisors `(P α) ^ (ν α)` (all of degree `m`)
together with a coprime monic divisor `Q` of a nonzero polynomial `W`. -/
theorem sum_mul_le_natDegree_of_coprime_pow_dvd {F ι : Type*} [Field F] [Fintype ι]
    (W Q : F[X]) (hW : W ≠ 0) (hQ_monic : Q.Monic)
    (P : ι → F[X]) (ν : ι → ℕ) (m : ℕ)
    (hP_monic : ∀ α, (P α).Monic)
    (hP_deg : ∀ α, (P α).natDegree = m)
    (hP_coprime : ∀ α β, α ≠ β → IsCoprime (P α) (P β))
    (hQ_coprime : ∀ α, IsCoprime Q (P α))
    (hQ_dvd : Q ∣ W)
    (hP_dvd : ∀ α, (P α) ^ (ν α) ∣ W) :
    Q.natDegree + m * ∑ α : ι, ν α ≤ W.natDegree := by
  have hprod_dvd : (∏ α : ι, (P α) ^ (ν α)) ∣ W :=
    Finset.prod_dvd_of_coprime (fun α _ β _ hne => (hP_coprime α β hne).pow) fun α _ => hP_dvd α
  have hQ_cop : IsCoprime Q (∏ α : ι, (P α) ^ (ν α)) :=
    IsCoprime.prod_right fun α _ => (hQ_coprime α).pow_right
  have hdeg_le := Polynomial.natDegree_le_of_dvd (hQ_cop.mul_dvd hQ_dvd hprod_dvd) hW
  have hprod_monic : (∏ α : ι, (P α) ^ (ν α)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun α _ => (hP_monic α).pow _
  rw [Polynomial.natDegree_mul hQ_monic.ne_zero hprod_monic.ne_zero,
    Polynomial.natDegree_prod_of_monic _ _ fun α _ => (hP_monic α).pow _] at hdeg_le
  simp_rw [Polynomial.natDegree_pow, hP_deg, mul_comm _ m, ← Finset.mul_sum] at hdeg_le
  exact hdeg_le

end Cslib.Code.FoldedRSProximityGaps
