/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Matrix.Basis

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

/-- Pairwise coprimality of `X - C a` and `X - C b` for `a ≠ b` over a field. -/
theorem isCoprime_X_sub_C_of_ne {F : Type*} [Field F] {a b : F} (h : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, sub_sub_sub_cancel_left, ← map_sub, ← map_mul,
    inv_mul_cancel₀ (sub_ne_zero.mpr h.symm), map_one]

/-- A product of `n` linear factors `X - C (f t)` is monic of `natDegree = n`. -/
theorem monic_and_natDegree_prod_X_sub_C {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (f : ℕ → R) :
    (∏ t ∈ Finset.range n, (Polynomial.X - Polynomial.C (f t))).Monic ∧
      (∏ t ∈ Finset.range n, (Polynomial.X - Polynomial.C (f t))).natDegree = n :=
  ⟨monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _, by
    simp [natDegree_prod_of_monic (range n) (fun t => X - C (f t)) fun _ _ => monic_X_sub_C _]⟩

/-- Column-factor divisibility for determinants over any commutative ring. -/
theorem prod_dvd_det_of_col_dvd {R : Type*} [CommRing R] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) (p : Fin d → R) (h : ∀ i j, p j ∣ A i j) :
    (∏ j : Fin d, p j) ∣ A.det := by
  choose B hB using h
  rw [show A = Matrix.of B * Matrix.diagonal p from Matrix.ext fun i j => by
    simpa [Matrix.mul_diagonal, mul_comm] using hB i j, Matrix.det_mul, Matrix.det_diagonal]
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
  refine Fintype.linearIndependent_iff.2 fun c hc => by_contra fun hne => ?_
  obtain ⟨i, hi⟩ := not_forall.1 hne
  obtain ⟨i₀, hi₀, m, hvm, hzero⟩ :=
    huniq (univ.filter (c · ≠ 0)) ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩
  have hcoeff : ∑ j : Fin d, c j * (v j).coeff m = 0 := by
    simpa [finsetSum_coeff] using congrArg (·.coeff m) hc
  rw [sum_eq_single i₀ (fun j _ hne => if hcj : c j = 0 then by simp [hcj] else by
    simp [hzero j (mem_filter.2 ⟨mem_univ j, hcj⟩) hne]) (by simp)] at hcoeff
  exact mul_ne_zero (mem_filter.1 hi₀).2 hvm hcoeff

/-- Polynomials with strictly increasing `natDegree` are linearly independent. -/
theorem linearIndependent_of_strictMono_natDegree {F : Type*} [Field F] {d : ℕ}
    (v : Fin d → F[X]) (e : Fin d → ℕ) (he : StrictMono e)
    (h0 : ∀ i, v i ≠ 0) (hdeg : ∀ i, (v i).natDegree = e i) :
    LinearIndependent F v :=
  linearIndependent_of_unique_coeff v fun S hS =>
    ⟨S.max' hS, max'_mem S hS, e (S.max' hS),
      by rw [← hdeg, coeff_natDegree]; exact leadingCoeff_ne_zero.2 (h0 _),
      fun i hi hne => coeff_eq_zero_of_natDegree_lt <|
        (hdeg i).symm ▸ he (lt_of_le_of_ne (le_max' S i hi) hne)⟩

/-- Polynomials with strictly increasing `natTrailingDegree` are linearly independent. -/
theorem linearIndependent_of_strictMono_natTrailingDegree {F : Type*} [Field F] {d : ℕ}
    (w : Fin d → F[X]) (b : Fin d → ℕ) (hb : StrictMono b)
    (h0 : ∀ i, w i ≠ 0) (htdeg : ∀ i, (w i).natTrailingDegree = b i) :
    LinearIndependent F w :=
  linearIndependent_of_unique_coeff w fun S hS =>
    ⟨S.min' hS, min'_mem S hS, b (S.min' hS),
      by rw [← htdeg]; exact trailingCoeff_ne_zero.2 (h0 _),
      fun i hi hne => coeff_eq_zero_of_lt_natTrailingDegree <|
        (htdeg i).symm ▸ hb (lt_of_le_of_ne (min'_le S i hi) hne.symm)⟩

private theorem natDegree_lt_of_mem_degreeLT {F : Type*} [Field F] {k : ℕ} {f : F[X]}
    (hf : f ∈ Polynomial.degreeLT F k) (hf0 : f ≠ 0) : f.natDegree < k :=
  (natDegree_lt_iff_degree_lt hf0).2 (mem_degreeLT.1 hf)

private theorem nonempty_degFilter {F : Type*} [Field F] {d k : ℕ}
    {V : Submodule F F[X]} (hdim : Module.finrank F V = d + 1)
    (δ : F[X] → ℕ) [DecidablePred fun m => ∃ f ∈ V, f ≠ (0 : F[X]) ∧ δ f = m]
    (hδ : ∀ f ∈ V, f ≠ (0 : F[X]) → δ f < k) :
    ((Finset.range k).filter fun m => ∃ f ∈ V, f ≠ (0 : F[X]) ∧ δ f = m).Nonempty := by
  have : FiniteDimensional F V := FiniteDimensional.of_finrank_pos (by omega)
  have hVne : V ≠ ⊥ := fun h => Nat.add_one_ne_zero d (by rw [← hdim, h, finrank_bot])
  obtain ⟨f, hfV, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
  exact ⟨δ f, mem_filter.2 ⟨mem_range.2 (hδ f hfV hf0), f, hfV, hf0, rfl⟩⟩

/-- Kernel of the `m`-th coefficient functional on `V`, viewed as a submodule `V' ≤ V` of
codimension `1` when some `f ∈ V` has `f.coeff m ≠ 0`. -/
private theorem exists_coeff_ker_submodule {F : Type*} [Field F] {d : ℕ}
    (V : Submodule F F[X]) (hdim : Module.finrank F V = d + 1)
    (m : ℕ) {f : F[X]} (hfV : f ∈ V) (hfc : f.coeff m ≠ 0) :
    ∃ V' : Submodule F F[X], V' ≤ V ∧ Module.finrank F V' = d ∧
      ∀ x ∈ V', x.coeff m = 0 := by
  have : FiniteDimensional F V := FiniteDimensional.of_finrank_pos (by omega)
  let φ : V →ₗ[F] F := (lcoeff F m).comp V.subtype
  have hsurj : LinearMap.range φ = ⊤ := Submodule.eq_top_iff'.2 fun c =>
    ⟨(c * (f.coeff m)⁻¹) • ⟨f, hfV⟩, by simp [φ, mul_assoc, inv_mul_cancel₀ hfc]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, Module.finrank_self, hdim] at hrn
  exact ⟨(LinearMap.ker φ).map V.subtype, fun _ ⟨x, _, hx⟩ => hx ▸ x.property,
    by rw [Submodule.finrank_map_subtype_eq]
       omega,
    fun _ ⟨x, hx, hx'⟩ => hx' ▸ hx⟩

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
    exact fun k V _ _ => ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  | succ d ih =>
    intro k V hV hdim
    classical
    let degSet := (range k).filter fun m => ∃ f ∈ V, f ≠ (0 : F[X]) ∧ f.natDegree = m
    have hne : degSet.Nonempty :=
      nonempty_degFilter hdim natDegree fun _ hfV => natDegree_lt_of_mem_degreeLT (hV hfV)
    set emax := degSet.max' hne
    have hmem : emax ∈ range k ∧ ∃ f ∈ V, f ≠ (0 : F[X]) ∧ f.natDegree = emax :=
      mem_filter.1 (max'_mem degSet hne)
    have hemax_lt : emax < k := mem_range.1 hmem.1
    obtain ⟨fstar, hfstarV, hfstar0, hfstar_deg⟩ := hmem.2
    let vd : F[X] := fstar.leadingCoeff⁻¹ • fstar
    have hvdV : vd ∈ V := V.smul_mem _ hfstarV
    have hlc : fstar.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hfstar0
    have hvd_deg : vd.natDegree = emax := by
      simp [vd, smul_eq_C_mul, natDegree_C_mul (inv_ne_zero hlc), hfstar_deg]
    have hvd_monic : vd.Monic := by
      rw [Monic, leadingCoeff, hvd_deg]
      simp [vd, ← hfstar_deg, inv_mul_cancel₀ hlc]
    have hvd_c : vd.coeff emax ≠ 0 := by
      rw [← hvd_deg, coeff_natDegree, hvd_monic.leadingCoeff]
      exact one_ne_zero
    obtain ⟨V', hV'_sub, hV'_dim, hV'_ker⟩ := exists_coeff_ker_submodule V hdim emax hvdV hvd_c
    have hV'_le : V' ≤ degreeLT F emax := fun x hxV' => by
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hxle : x.natDegree ≤ emax := le_max' degSet _ <|
          mem_filter.2 ⟨mem_range.2 (natDegree_lt_of_mem_degreeLT (hV (hV'_sub hxV')) hx0),
            x, hV'_sub hxV', hx0, rfl⟩
        have hxne : x.natDegree ≠ emax := fun h =>
          leadingCoeff_ne_zero.2 hx0 (by simpa [leadingCoeff, h] using hV'_ker x hxV')
        exact mem_degreeLT.2 ((natDegree_lt_iff_degree_lt hx0).1 (lt_of_le_of_ne hxle hxne))
    obtain ⟨v', e', he'_mono, he'_lt, hv'V', hv'_monic, hv'_deg, _⟩ := ih emax V' hV'_le hV'_dim
    let v : Fin (d + 1) → F[X] := Fin.snoc v' vd
    let e : Fin (d + 1) → ℕ := Fin.snoc e' emax
    have he_mono : StrictMono e := fun i j hij => by
      cases i using Fin.lastCases with
      | last => exact absurd hij (not_lt_of_ge j.le_last)
      | cast i' => cases j using Fin.lastCases with
        | last => simpa [e] using he'_lt i'
        | cast j' => simpa [e] using he'_mono (Fin.castSucc_lt_castSucc_iff.1 hij)
    have hv_monic : ∀ i, (v i).Monic := by simp [v, Fin.forall_fin_succ', hvd_monic, hv'_monic]
    have hv_deg : ∀ i, (v i).natDegree = e i := by
      simp [v, e, Fin.forall_fin_succ', hvd_deg, hv'_deg]
    exact ⟨v, e, he_mono,
      by simp [e, Fin.forall_fin_succ', hemax_lt, fun i' => (he'_lt i').trans hemax_lt],
      by simp [v, Fin.forall_fin_succ', hvdV, fun i' => hV'_sub (hv'V' i')],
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
    exact fun k V _ _ => ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  | succ d ih =>
    intro k V hV hdim
    classical
    have htdeg_lt : ∀ f ∈ V, f ≠ (0 : F[X]) → f.natTrailingDegree < k := fun f hfV hf0 =>
      (natTrailingDegree_le_natDegree f).trans_lt (natDegree_lt_of_mem_degreeLT (hV hfV) hf0)
    let tdegSet := (range k).filter fun m =>
      ∃ f ∈ V, f ≠ (0 : F[X]) ∧ f.natTrailingDegree = m
    have hne : tdegSet.Nonempty := nonempty_degFilter hdim natTrailingDegree htdeg_lt
    set bmin := tdegSet.min' hne
    obtain ⟨_, w0, hw0V, hw00, hw0_tdeg⟩ :
        bmin ∈ range k ∧ ∃ f ∈ V, f ≠ (0 : F[X]) ∧ f.natTrailingDegree = bmin :=
      mem_filter.1 (min'_mem tdegSet hne)
    obtain ⟨V', hV'_sub, hV'_dim, hV'_ker⟩ := exists_coeff_ker_submodule V hdim bmin hw0V <| by
      rw [← hw0_tdeg]
      exact trailingCoeff_ne_zero.2 hw00
    obtain ⟨w', b', hb'_mono, hw'V', hw'0, hw'_tdeg, _⟩ := ih k V' (hV'_sub.trans hV) hV'_dim
    have hbmin_lt : ∀ i, bmin < b' i := fun i => by
      have hxV : w' i ∈ V := hV'_sub (hw'V' i)
      have hle : bmin ≤ (w' i).natTrailingDegree := min'_le tdegSet _ <|
        mem_filter.2 ⟨mem_range.2 (htdeg_lt _ hxV (hw'0 i)), w' i, hxV, hw'0 i, rfl⟩
      have hne : bmin ≠ (w' i).natTrailingDegree := fun h =>
        trailingCoeff_ne_zero.2 (hw'0 i) (by simpa [trailingCoeff, ← h] using hV'_ker _ (hw'V' i))
      exact hw'_tdeg i ▸ lt_of_le_of_ne hle hne
    let w : Fin (d + 1) → F[X] := Fin.cons w0 w'
    let b : Fin (d + 1) → ℕ := Fin.cons bmin b'
    have hb_mono : StrictMono b := fun i j hij => by
      cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j' => cases i using Fin.cases with
        | zero => simpa [b] using hbmin_lt j'
        | succ i' => simpa [b] using hb'_mono (Fin.succ_lt_succ_iff.1 hij)
    have hw0 : ∀ i, w i ≠ 0 := by simp [w, Fin.forall_fin_succ, hw00, hw'0]
    have hw_tdeg : ∀ i, (w i).natTrailingDegree = b i := by
      simp [w, b, Fin.forall_fin_succ, hw0_tdeg, hw'_tdeg]
    exact ⟨w, b, hb_mono, by simp [w, Fin.forall_fin_succ, hw0V, fun i' => hV'_sub (hw'V' i')],
      hw0, hw_tdeg, linearIndependent_of_strictMono_natTrailingDegree w b hb_mono hw0 hw_tdeg⟩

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
  let B := basisOfLinearIndependentOfCardEqFinrank
    (LinearIndependent.of_comp V.subtype (v := fun i => (⟨v i, hvV i⟩ : V)) hv_li)
    (by rw [Fintype.card_fin, hdim])
  let B' := basisOfLinearIndependentOfCardEqFinrank
    (LinearIndependent.of_comp V.subtype (v := fun i => (⟨v' i, hv'V i⟩ : V)) hv'_li)
    (by rw [Fintype.card_fin, hdim])
  refine ⟨B.toMatrix B', fun h0 => ?_, fun u => ?_⟩
  · have h1 := congrArg Matrix.det (B.toMatrix_mul_toMatrix_flip B')
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  · have hB (i : Fin d) : (B i : F[X]) = v i := by simp [B]
    have hB' (i : Fin d) : (B' i : F[X]) = v' i := by simp [B']
    simpa only [map_sum, map_smul, Submodule.subtype_apply, hB, hB', B.toMatrix_apply] using
      congrArg V.subtype (B.sum_repr (B' u)).symm

/-- Upward bound on strictly monotone `b : Fin d → ℕ`. -/
theorem strictMono_ge_val {d : ℕ} (b : Fin d → ℕ) (hb : StrictMono b) :
    ∀ i : Fin d, (i : ℕ) ≤ b i := by
  intro i
  induction hn : (i : ℕ) generalizing i with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h1 := ih ⟨n, by omega⟩ rfl
    have h2 : b ⟨n, by omega⟩ < b i := hb (by simp [Fin.lt_def, hn])
    omega

/-- Downward bound on strictly monotone `e : Fin d → ℕ` with `e i < k`. -/
theorem strictMono_le_sub_add {d k : ℕ} (e : Fin d → ℕ) (he : StrictMono e)
    (hlt : ∀ i, e i < k) : ∀ i : Fin d, e i + d ≤ k + (i : ℕ) := fun i => by
  have hf : StrictMono fun j : Fin d => k - 1 - e j.rev := fun j₁ j₂ hj => by
    have := he (Fin.rev_lt_rev.2 hj)
    have := hlt j₁.rev
    dsimp only
    omega
  have hrev := strictMono_ge_val _ hf i.rev
  have := hlt i
  simp only [Fin.val_rev, Fin.rev_rev] at hrev
  omega

/-- Sum of `i : Fin d` equals `d.choose 2`. -/
theorem sum_fin_val_eq_choose_two (d : ℕ) :
    (∑ i : Fin d, (i : ℕ)) = d.choose 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp [Fin.sum_univ_castSucc, ih, Nat.choose_succ_succ, add_comm]

/-- Upper bound on the sum of a strictly monotone `e : Fin d → ℕ` bounded by `< k`. -/
theorem sum_strictMono_lt_le {d k : ℕ} (e : Fin d → ℕ) (he : StrictMono e)
    (hlt : ∀ i, e i < k) (hdk : d ≤ k) :
    (∑ u : Fin d, e u) ≤ d * (k - d) + d.choose 2 := by
  have h1 : (∑ u : Fin d, e u) + d * d ≤ d * k + d.choose 2 := by
    simpa [sum_add_distrib, sum_fin_val_eq_choose_two] using
      sum_le_sum fun u (_ : u ∈ univ) => strictMono_le_sub_add e he hlt u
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
  let e : Fin (Module.finrank F K) ⊕ Fin (Module.finrank F K') ≃ Fin d :=
    finSumFinEquiv.trans (finCongr hsum_dim)
  let bK := Module.finBasis F K
  let bK' := Module.finBasis F K'
  let B : Module.Basis (Fin d) F V :=
    ((bK.prod bK').map (Submodule.prodEquivOfIsCompl K K' hcompl)).reindex e
  refine ⟨B, B.linearIndependent.map' V.subtype V.ker_subtype, fun i hi => ?_⟩
  have hsymm : e.symm i = Sum.inl ⟨(i : ℕ), hi⟩ := e.symm_apply_eq.2 (Fin.ext (by simp [e]))
  simp [B, hsymm]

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
  have hmat : Matrix.of (fun j u => L j (v' u)) =
      Matrix.of (fun j u => L j (v u)) * Cmat.map C := Matrix.ext fun j u => by
    simp only [Matrix.of_apply, hv'_eq u, map_sum, map_smul]
    simp [Matrix.mul_apply, smul_eq_C_mul, mul_comm]
  rw [hmat, Matrix.det_mul, show (Cmat.map C).det = C Cmat.det from (RingHom.map_det C Cmat).symm]
    at hdvd
  exact ((isUnit_iff_ne_zero.2 hC_det).map C).dvd_mul_right.1 hdvd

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
      (Matrix.of fun j i => L j (u i : F[X])).det :=
    prod_dvd_det_of_col_dvd _ _ fun j i => by
      split_ifs with hi
      · exact hdvd (u i) (hu_ker i hi) j
      · exact one_dvd _
  have hcard : (univ.filter fun i : Fin d => (i : ℕ) < ν).card = ν := by
    simpa using congrArg card (show univ.filter (fun i : Fin d => (i : ℕ) < ν) =
      univ.map (Fin.castLEEmb hν_le) from ext fun i => by
        simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply, Fin.ext_iff]
        exact ⟨fun h => ⟨⟨i, h⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.isLt⟩)
  rw [prod_ite, prod_const_one, mul_one, prod_const, hcard] at hdvd_u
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
  have hterm (π : Equiv.Perm (Fin d)) :
      (Equiv.Perm.sign π • ∏ u : Fin d, M (π u) u).natDegree ≤ E ∧
      (Equiv.Perm.sign π • ∏ u : Fin d, M (π u) u).coeff E =
        Equiv.Perm.sign π • ∏ u : Fin d, A (π u) u := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;>
      simpa [hs, Units.smul_def, neg_one_zsmul] using h π
  rw [Matrix.det_apply, Matrix.det_apply]
  exact ⟨(natDegree_sum_le _ _).trans (Finset.sup_le fun π _ => (hterm π).1), by
    simpa [finsetSum_coeff] using sum_congr rfl fun π _ => (hterm π).2⟩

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
  have hprod_monic : (∏ α : ι, P α ^ ν α).Monic :=
    monic_prod_of_monic _ _ fun α _ => (hP_monic α).pow _
  have hdvd : Q * ∏ α : ι, P α ^ ν α ∣ W :=
    (IsCoprime.prod_right fun α _ => (hQ_coprime α).pow_right).mul_dvd hQ_dvd <|
      prod_dvd_of_coprime (fun α _ β _ hne => (hP_coprime α β hne).pow) fun α _ => hP_dvd α
  have hdeg := natDegree_le_of_dvd hdvd hW
  rw [natDegree_mul hQ_monic.ne_zero hprod_monic.ne_zero,
    natDegree_prod_of_monic _ _ fun α _ => (hP_monic α).pow _] at hdeg
  simpa [natDegree_pow, hP_deg, mul_comm _ m, mul_sum] using hdeg

end Cslib.Code.FoldedRSProximityGaps
