/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import CslibFrontier.Foundations.Combinatorics.SymmetricFunctions.BenderKnuthPieriRulesAndKostkaSchurBasis.BenderKnuth
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Lex
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Order.Prod.Lex.Basic

/-!
# Kostka Dominance Unitriangularity and the Integral Schur Basis

Develops C. Kostka's (1882) dominance unitriangularity (`K_{λ, λ} = 1` and `K_{λ, μ} ≠ 0 → μ ⊴ λ`)
and constructs the free `R`-module Schur basis `{s_λ : ℓ(λ) ≤ m}` of
`MvPolynomial.symmetricSubalgebra (Fin m) R` over arbitrary commutative rings `R` (including `ℤ`,
`ZMod 1`, `ZMod 2`, `ZMod 4`, and `m = 0`), strictly zero-`Real` and zero-`Complex`.

## Main definitions

* `DominatedBy`: dominance partial order `μ ⊴ λ` on Young diagrams of equal cardinality.
* `kostkaNum`: computable Kostka number `K_{λ, μ}` counting SSYTs of shape `λ` and content `μ`.
* `BoundedYoungDiagram`: subtype of Young diagrams with at most `m` rows (`lam.colLen 0 ≤ m`).
* `schurBasisSymmetricSubalgebra`: free `R`-module basis `{s_λ : ℓ(λ) ≤ m}` of symmetric
  polynomials in `m` variables.

## Main results

* `kostkaNum_self`: diagonal Kostka unit `K_{λ, λ} = 1`.
* `dominatedBy_of_kostkaNum_ne_zero`: dominance triangularity `K_{λ, μ} ≠ 0 → μ ⊴ λ`.
* `schurBasisSymmetricSubalgebra_apply`: evaluation formula for `schurBasisSymmetricSubalgebra`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PieriAndKostkaSchurBasis

open scoped BigOperators
open YoungTableaux

universe u

public section

/-! ### 1. Dominance order and Kostka numbers -/

/-- Dominance partial order `mu ⊴ lam` (`mu` is dominated by `lam`) on Young diagrams of equal
cardinality. -/
@[expose] def DominatedBy (mu lam : YoungDiagram) : Prop :=
  mu.card = lam.card ∧
    ∀ k : ℕ, (∑ i ∈ Finset.range k, mu.rowLen i) ≤ ∑ i ∈ Finset.range k, lam.rowLen i

/-- C. Kostka's (1882) number `K_{λ, μ}` counting semistandard Young tableaux of shape `λ` and
content `μ`. -/
@[expose] def kostkaNum (lam mu : YoungDiagram) : ℕ :=
  ((boundedSSYTFinset lam (mu.colLen 0)).filter fun T =>
    ∀ a : Fin (mu.colLen 0),
      (lam.cells.filter fun c => T c.fst c.snd = a.val).card = mu.rowLen a.val).card

end

section KostkaPrivate

private theorem kostkaNum_eq_card_finSSYT (lam mu : YoungDiagram) :
    kostkaNum lam mu =
      ((finSSYTFinset lam (mu.colLen 0)).filter fun T =>
        ∀ a : Fin (mu.colLen 0), finSSYTCount T a = mu.rowLen a.val).card := by
  unfold kostkaNum
  symm
  refine Finset.card_bij
    (fun T hT => finSSYTToTableau ⟨T, (Finset.mem_filter.mp hT).1⟩)
    (fun T hT => ?_)
    (fun _ _ _ _ hEq => congrArg Subtype.val (finSSYTToTableau_injective hEq))
    (fun S hS => ?_)
  · obtain ⟨hmem, hwt⟩ := Finset.mem_filter.mp hT
    refine Finset.mem_filter.mpr
      ⟨(mem_boundedSSYTFinset_iff lam (mu.colLen 0) _).mpr fun c hc =>
          (finSSYTToTableau_apply_mem ⟨T, hmem⟩ hc).symm ▸ (T ⟨c, hc⟩).isLt,
        fun a => (card_cells_finSSYTToTableau_eq ⟨T, hmem⟩ a.val a.isLt).trans (hwt a)⟩
  · obtain ⟨hmem, hwt⟩ := Finset.mem_filter.mp hS
    have hlt := (mem_boundedSSYTFinset_iff lam (mu.colLen 0) S).mp hmem
    let U := tableauToFinSSYT S hlt
    refine ⟨U.val, Finset.mem_filter.mpr ⟨U.prop, fun a => ?_⟩,
      finSSYTToTableau_tableauToFinSSYT S hlt⟩
    rw [← card_cells_finSSYTToTableau_eq U a.val a.isLt, finSSYTToTableau_tableauToFinSSYT]
    exact hwt a

end KostkaPrivate

public section

/-- Diagonal Kostka number: `K_{λ, λ} = 1`. -/
theorem kostkaNum_self (lam : YoungDiagram) : kostkaNum lam lam = 1 := by
  rw [kostkaNum_eq_card_finSSYT]
  obtain ⟨T₀, hT₀_val, hT₀_wt⟩ := canonical_finSSYT_exists (lam := lam) (m := lam.colLen 0) le_rfl
  rw [Finset.card_eq_one]
  refine ⟨T₀.val, Finset.ext fun T => ?_⟩
  rw [Finset.mem_singleton, Finset.mem_filter, mem_finSSYTFinset_iff]
  exact ⟨fun ⟨hT, hwt⟩ => funext fun c =>
      Fin.ext ((finSSYT_eq_canonical_of_weight hT hwt c).trans (hT₀_val c).symm),
    fun h => h ▸ ⟨(mem_finSSYTFinset_iff _).mp T₀.prop, hT₀_wt⟩⟩

/-- Kostka dominance triangularity: `K_{λ, μ} ≠ 0 → μ ⊴ λ`. -/
theorem dominatedBy_of_kostkaNum_ne_zero {lam mu : YoungDiagram} (h : kostkaNum lam mu ≠ 0) :
    DominatedBy mu lam := by
  rw [kostkaNum_eq_card_finSSYT] at h
  obtain ⟨T, hT⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  rw [Finset.mem_filter, mem_finSSYTFinset_iff] at hT
  obtain ⟨hssyt, hwt⟩ := hT
  refine ⟨?_, fun k => ?_⟩
  · have hcard_tot : lam.card = ∑ a : Fin (mu.colLen 0), finSSYTCount T a := by
      rw [YoungDiagram.card, ← Fintype.card_coe, ← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
    rw [card_eq_sum_range_rowLen mu le_rfl, ← Fin.sum_univ_eq_sum_range, hcard_tot]
    exact Finset.sum_congr rfl fun a _ => (hwt a).symm
  · let S_lt := Finset.univ.filter fun c : YoungBox lam => (T c).val < k
    let S_row := Finset.univ.filter fun c : YoungBox lam => c.val.fst < k
    have hsub : S_lt ⊆ S_row := fun c hc => by
      simp only [S_lt, S_row, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact lt_of_le_of_lt (finSSYT_row_le_val hssyt c) hc
    have hcard_lt : S_lt.card = ∑ i ∈ Finset.range k, mu.rowLen i := by
      rw [Finset.card_eq_sum_card_fiberwise (f := T)
        (t := Finset.univ.filter fun a : Fin (mu.colLen 0) => a.val < k)
        (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)]
      have hfib : (∑ a ∈ Finset.univ.filter fun a : Fin (mu.colLen 0) => a.val < k,
          (S_lt.filter fun c => T c = a).card) =
          ∑ a : Fin (mu.colLen 0), if a.val < k then mu.rowLen a.val else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hfeq : (S_lt.filter fun c => T c = a) = Finset.univ.filter fun c => T c = a := by
          ext c
          simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.mp ha).2, h⟩⟩
        rw [hfeq]
        exact hwt a
      rw [hfib, Fin.sum_univ_eq_sum_range (fun i => if i < k then mu.rowLen i else 0),
        ← Finset.sum_filter, show (Finset.range (mu.colLen 0)).filter (· < k) =
          Finset.range (min k (mu.colLen 0)) by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
          tauto]
      refine Finset.sum_subset (Finset.range_mono (min_le_left k (mu.colLen 0))) fun i hi1 hi2 =>
        rowLen_eq_zero_of_colLen_le mu ?_
      rw [Finset.mem_range] at hi1 hi2
      omega
    have hcard_row : S_row.card = ∑ i ∈ Finset.range k, lam.rowLen i := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun c : YoungBox lam => c.val.fst)
        (t := Finset.range k) (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hfeq : (S_row.filter fun c : YoungBox lam => c.val.fst = i) =
          Finset.univ.filter fun c : YoungBox lam => c.val.fst = i := by
        ext c
        simp only [S_row, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.mem_range.mp hi, h⟩⟩
      rw [hfeq, card_youngBox_row_eq]
    rw [← hcard_lt, ← hcard_row]
    exact Finset.card_le_card hsub

/-- Young diagrams with at most `m` rows (`lam.colLen 0 ≤ m`). -/
abbrev BoundedYoungDiagram (m : ℕ) : Type :=
  { lam : YoungDiagram // lam.colLen 0 ≤ m }

end

section SchurBasisPrivate

private instance instDecidableEqYoungDiagram : DecidableEq YoungDiagram := fun a b =>
  decidable_of_iff (a.rowLens = b.rowLens)
    ⟨fun h => ext_rowLen fun i => by rw [rowLen_eq_getD_rowLens, rowLen_eq_getD_rowLens, h],
      congrArg YoungDiagram.rowLens⟩

private def finsuppToBoundedDiagram {m : ℕ} (d : Fin m →₀ ℕ) : BoundedYoungDiagram m :=
  ⟨ofAntitone (Tuple.antitone_sortDesc fun j : Fin m => d j), colLen_ofAntitone_le _⟩

private noncomputable def boundedDiagramToFinsupp {m : ℕ} (lam : BoundedYoungDiagram m) :
    Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin m => lam.val.rowLen i.val

private theorem finsuppToBoundedDiagram_rowLen {m : ℕ} (d : Fin m →₀ ℕ) (i : Fin m) :
    (finsuppToBoundedDiagram d).val.rowLen i.val =
      d (Tuple.sortDesc (fun j : Fin m => d j) i) :=
  rowLen_ofAntitone (Tuple.antitone_sortDesc fun j : Fin m => d j) i

private theorem finsuppToBoundedDiagram_boundedDiagramToFinsupp {m : ℕ}
    (lam : BoundedYoungDiagram m) :
    finsuppToBoundedDiagram (boundedDiagramToFinsupp lam) = lam := by
  apply Subtype.ext
  apply ext_rowLen
  intro i
  by_cases hi : i < m
  · rw [finsuppToBoundedDiagram_rowLen _ ⟨i, hi⟩]
    exact congrFun (Tuple.unique_antitone
      (f := fun j : Fin m => (boundedDiagramToFinsupp lam) j)
      (σ := Tuple.sortDesc (fun j : Fin m => (boundedDiagramToFinsupp lam) j)) (τ := 1)
      (Tuple.antitone_sortDesc _) (fun _ _ hab => lam.val.rowLen_anti _ _ hab)) ⟨i, hi⟩
  · rw [rowLen_eq_zero_of_colLen_le _ (le_trans (finsuppToBoundedDiagram _).prop (not_lt.mp hi)),
      rowLen_eq_zero_of_colLen_le _ (le_trans lam.prop (not_lt.mp hi))]

private theorem finsuppToBoundedDiagram_equivMapDomain {m : ℕ} (σ : Equiv.Perm (Fin m))
    (d : Fin m →₀ ℕ) :
    finsuppToBoundedDiagram (d.equivMapDomain σ) = finsuppToBoundedDiagram d := by
  apply Subtype.ext
  apply ext_rowLen
  intro i
  by_cases hi : i < m
  · rw [finsuppToBoundedDiagram_rowLen _ ⟨i, hi⟩, finsuppToBoundedDiagram_rowLen _ ⟨i, hi⟩]
    have hfun : (fun j : Fin m => (d.equivMapDomain σ) j) = (fun j => d j) ∘ σ.symm :=
      funext fun j => Finsupp.equivMapDomain_apply σ d j
    have h1 := congrFun (Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc
      (f := fun j => d j) (σ := σ.symm)) ⟨i, hi⟩
    dsimp only [Function.comp_apply] at h1
    rw [← h1, congrArg Tuple.sortDesc hfun]
    exact Finsupp.equivMapDomain_apply σ d _
  · rw [rowLen_eq_zero_of_colLen_le _ (le_trans (finsuppToBoundedDiagram _).prop (not_lt.mp hi)),
      rowLen_eq_zero_of_colLen_le _ (le_trans (finsuppToBoundedDiagram _).prop (not_lt.mp hi))]

private theorem exists_perm_equivMapDomain_of_diagram_eq {m : ℕ} (d : Fin m →₀ ℕ) :
    ∃ σ : Equiv.Perm (Fin m),
      (boundedDiagramToFinsupp (finsuppToBoundedDiagram d)).equivMapDomain σ = d := by
  let τ := Tuple.sortDesc (fun j : Fin m => d j)
  refine ⟨τ, Finsupp.ext fun j => ?_⟩
  rw [Finsupp.equivMapDomain_apply]
  change (finsuppToBoundedDiagram d).val.rowLen (τ.symm j).val = d j
  rw [finsuppToBoundedDiagram_rowLen]
  simp only [τ, Equiv.apply_symm_apply]

private theorem finsuppToBoundedDiagram_card {m : ℕ} (d : Fin m →₀ ℕ) :
    (finsuppToBoundedDiagram d).val.card = ∑ i : Fin m, d i := by
  rw [card_eq_sum_range_rowLen _ (finsuppToBoundedDiagram d).prop, ← Fin.sum_univ_eq_sum_range]
  calc
    (∑ i : Fin m, (finsuppToBoundedDiagram d).val.rowLen i.val)
        = ∑ i : Fin m, d (Tuple.sortDesc (fun j : Fin m => d j) i) :=
      Finset.sum_congr rfl fun i _ => finsuppToBoundedDiagram_rowLen d i
    _ = ∑ i : Fin m, d i := Equiv.sum_comp (Tuple.sortDesc fun j : Fin m => d j) fun j => d j

private noncomputable def monomOrbit {m : ℕ} (lam : BoundedYoungDiagram m) :
    Finset (Fin m →₀ ℕ) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin m) => (boundedDiagramToFinsupp lam).equivMapDomain σ

private theorem mem_monomOrbit_iff {m : ℕ} (lam : BoundedYoungDiagram m) (d : Fin m →₀ ℕ) :
    d ∈ monomOrbit lam ↔ finsuppToBoundedDiagram d = lam := by
  simp only [monomOrbit, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨σ, rfl⟩
    rw [finsuppToBoundedDiagram_equivMapDomain, finsuppToBoundedDiagram_boundedDiagramToFinsupp]
  · rintro rfl
    exact exists_perm_equivMapDomain_of_diagram_eq d

private noncomputable def monomSymmPoly (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungDiagram m) : MvPolynomial (Fin m) R :=
  ∑ d ∈ monomOrbit lam, MvPolynomial.monomial d (1 : R)

private theorem coeff_monomSymmPoly (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungDiagram m) (d : Fin m →₀ ℕ) :
    (monomSymmPoly R m lam).coeff d =
      if finsuppToBoundedDiagram d = lam then 1 else 0 := by
  rw [monomSymmPoly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq, mem_monomOrbit_iff]

private theorem isSymmetric_monomSymmPoly (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungDiagram m) :
    (monomSymmPoly R m lam).IsSymmetric := by
  intro σ
  unfold monomSymmPoly
  rw [map_sum]
  refine Finset.sum_equiv
    { toFun := fun d => d.equivMapDomain σ
      invFun := fun d => d.equivMapDomain σ.symm
      left_inv := fun d => by
        ext j
        simp only [Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
      right_inv := fun d => by
        ext j
        simp only [Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.apply_symm_apply] }
    (fun d => by
      simp only [Equiv.coe_fn_mk, mem_monomOrbit_iff, finsuppToBoundedDiagram_equivMapDomain])
    fun d _ => by
      rw [MvPolynomial.rename_monomial, ← Finsupp.equivMapDomain_eq_mapDomain]
      rfl

private theorem symm_eq_sum_monomSymmPoly {R : Type u} [CommRing R] {m : ℕ}
    {f : MvPolynomial (Fin m) R} (hf : f.IsSymmetric) :
    f = ∑ lam ∈ f.support.image finsuppToBoundedDiagram,
      f.coeff (boundedDiagramToFinsupp lam) • monomSymmPoly R m lam := by
  ext d
  rw [MvPolynomial.coeff_sum]
  let lam₀ := finsuppToBoundedDiagram d
  have hcoeff_eq : f.coeff (boundedDiagramToFinsupp lam₀) = f.coeff d := by
    obtain ⟨σ, hσ⟩ := exists_perm_equivMapDomain_of_diagram_eq d
    have h1 := MvPolynomial.coeff_rename_mapDomain σ σ.injective f (boundedDiagramToFinsupp lam₀)
    rw [← Finsupp.equivMapDomain_eq_mapDomain, hσ, hf σ] at h1
    exact h1.symm
  simp only [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_monomSymmPoly, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with hmem
  · exact hcoeff_eq.symm
  · by_contra hnz
    exact hmem (Finset.mem_image_of_mem finsuppToBoundedDiagram
      (MvPolynomial.mem_support_iff.mpr hnz))

private theorem coeff_schurPoly_eq_kostka (R : Type u) [CommRing R] (m : ℕ)
    (lam mu : BoundedYoungDiagram m) :
    (schurPoly R m lam.val).coeff (boundedDiagramToFinsupp mu) =
      (kostkaNum lam.val mu.val : R) := by
  rw [schurPoly_eq_sum_monomial, MvPolynomial.coeff_sum, kostkaNum_eq_card_finSSYT]
  have h1 : (∑ T : FinSSYT lam.val m,
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (finSSYTCount T.val)) (1 : R)).coeff
        (boundedDiagramToFinsupp mu)) =
      ((Finset.univ.filter fun T : FinSSYT lam.val m =>
        ∀ a : Fin m, finSSYTCount T.val a = mu.val.rowLen a.val).card : R) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [MvPolynomial.coeff_monomial, eq_comm]
    have hiff : boundedDiagramToFinsupp mu = Finsupp.equivFunOnFinite.symm (finSSYTCount T.val) ↔
        ∀ a : Fin m, finSSYTCount T.val a = mu.val.rowLen a.val :=
      ⟨fun h a => (congrArg (fun d : Fin m →₀ ℕ => d a) h).symm,
        fun h => Finsupp.ext fun a => (h a).symm⟩
    simp only [hiff, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [h1]
  congr 1
  have hlt_col : ∀ (T : FinSSYT lam.val m),
      (∀ a : Fin m, finSSYTCount T.val a = mu.val.rowLen a.val) →
      ∀ c : YoungBox lam.val, (T.val c).val < mu.val.colLen 0 := fun T hwt c => by
    by_contra hge
    have h0 := (hwt (T.val c)).trans (rowLen_eq_zero_of_colLen_le mu.val (not_lt.mp hge))
    have hpos : 0 < finSSYTCount T.val (T.val c) :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
  refine Finset.card_bij
    (fun T hT => fun c => ⟨(T.val c).val, hlt_col T (Finset.mem_filter.mp hT).2 c⟩)
    (fun T hT => ?_)
    (fun _ _ _ _ hEq => Subtype.ext (funext fun c =>
      Fin.ext (congrArg (fun x : Fin (mu.val.colLen 0) => x.val) (congrFun hEq c))))
    (fun U hU => ?_)
  · have hwt := (Finset.mem_filter.mp hT).2
    have hssyt := (mem_finSSYTFinset_iff _).mp T.prop
    refine Finset.mem_filter.mpr ⟨(mem_finSSYTFinset_iff _).mpr ⟨hssyt.1, hssyt.2⟩, fun a => ?_⟩
    exact (show finSSYTCount _ a = finSSYTCount T.val ⟨a.val, lt_of_lt_of_le a.isLt mu.prop⟩ by
      unfold finSSYTCount; congr 1).trans (hwt _)
  · rw [Finset.mem_filter, mem_finSSYTFinset_iff] at hU
    let T_fn : YoungBox lam.val → Fin m := fun c => ⟨(U c).val, lt_of_lt_of_le (U c).isLt mu.prop⟩
    refine ⟨⟨T_fn, (mem_finSSYTFinset_iff _).mpr ⟨hU.1.1, hU.1.2⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩, funext fun _ => Fin.ext rfl⟩
    by_cases ha : a.val < mu.val.colLen 0
    · exact (show finSSYTCount T_fn a = finSSYTCount U ⟨a.val, ha⟩ by
        unfold finSSYTCount; congr 1).trans (hU.2 ⟨a.val, ha⟩)
    · rw [rowLen_eq_zero_of_colLen_le mu.val (not_lt.mp ha), finSSYTCount, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro c _ hEq
      have := (U c).isLt
      have := congrArg Fin.val hEq
      dsimp only [T_fn] at this
      omega

private theorem rowLens_lt_of_dominatedBy_ne {mu lam : YoungDiagram}
    (hdom : DominatedBy mu lam) (hne : mu ≠ lam) :
    mu.rowLens < lam.rowLens := by
  change List.Lex (· < ·) mu.rowLens lam.rowLens
  have hex : ∃ i, mu.rowLen i ≠ lam.rowLen i := by
    by_contra hno
    push Not at hno
    exact hne (ext_rowLen hno)
  let k := Nat.find hex
  have hk_ne : mu.rowLen k ≠ lam.rowLen k := Nat.find_spec hex
  have hk_eq : ∀ i < k, mu.rowLen i = lam.rowLen i := fun i hi => not_not.mp (Nat.find_min hex hi)
  have hsum_eq : (∑ i ∈ Finset.range k, mu.rowLen i) = ∑ i ∈ Finset.range k, lam.rowLen i :=
    Finset.sum_congr rfl fun i hi => hk_eq i (Finset.mem_range.mp hi)
  have hsum_le := hdom.2 (k + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum_eq] at hsum_le
  have hk_lt : mu.rowLen k < lam.rowLen k := by omega
  have hk_lam : k < lam.rowLens.length := by
    rw [YoungDiagram.length_rowLens]
    exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  have hk_mu_le : k ≤ mu.rowLens.length := by
    by_contra hgt
    have hi : mu.rowLens.length < k := not_le.mp hgt
    have h0 := rowLen_eq_zero_of_colLen_le mu (i := mu.rowLens.length)
      (by rw [YoungDiagram.length_rowLens])
    have hpos : 0 < lam.rowLen mu.rowLens.length := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr
        (by rw [← YoungDiagram.length_rowLens]; exact lt_trans hi hk_lam))
    have := hk_eq mu.rowLens.length hi
    omega
  have htake : mu.rowLens.take k = lam.rowLens.take k := List.ext_getElem
    (by
      rw [List.length_take, List.length_take, Nat.min_eq_left hk_mu_le,
        Nat.min_eq_left hk_lam.le])
    fun i h1 _ => by
      simp only [List.getElem_take, YoungDiagram.get_rowLens]
      exact hk_eq i (by simp only [List.length_take, Nat.min_eq_left hk_mu_le] at h1; exact h1)
  rw [← List.take_append_drop k mu.rowLens, ← List.take_append_drop k lam.rowLens, htake]
  refine List.Lex.append_left (· < ·) ?_ _
  rw [List.drop_eq_getElem_cons hk_lam]
  by_cases hk_mu : k < mu.rowLens.length
  · rw [List.drop_eq_getElem_cons hk_mu]
    exact List.Lex.rel (by simpa only [YoungDiagram.get_rowLens] using hk_lt)
  · rw [List.drop_eq_nil_of_le (not_lt.mp hk_mu)]
    exact List.Lex.nil

private def boundedDiagramsOfCard (m d : ℕ) : Finset (BoundedYoungDiagram m) :=
  let F := (youngDiagramsOfCard d).filter fun x : YoungDiagram => x.colLen 0 ≤ m
  F.attach.map
    ({ toFun := fun x => ⟨x.val, (Finset.mem_filter.mp x.prop).2⟩
       inj' := fun _ _ h =>
         Subtype.ext (congrArg (fun z : BoundedYoungDiagram m => z.val) h) } :
      { y : YoungDiagram // y ∈ F } ↪ BoundedYoungDiagram m)

private theorem mem_boundedDiagramsOfCard_iff {m d : ℕ} (mu : BoundedYoungDiagram m) :
    mu ∈ boundedDiagramsOfCard m d ↔ mu.val.card = d := by
  unfold boundedDiagramsOfCard
  simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, _⟩, hEq⟩
    exact (congrArg Subtype.val hEq) ▸ mem_youngDiagramsOfCard_iff.mp hx
  · intro hcard
    exact ⟨mu.val, ⟨mem_youngDiagramsOfCard_iff.mpr hcard, mu.prop⟩, Subtype.ext rfl⟩

private theorem schurPoly_support_image_subset (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungDiagram m) :
    (schurPoly R m lam.val).support.image finsuppToBoundedDiagram ⊆
      boundedDiagramsOfCard m lam.val.card := by
  intro mu hmu
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hmu
  rw [mem_boundedDiagramsOfCard_iff, finsuppToBoundedDiagram_card]
  obtain ⟨T, hTnz⟩ : ∃ T : FinSSYT lam.val m,
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (finSSYTCount T.val)) (1 : R)).coeff d ≠
        0 := by
    by_contra hno
    push Not at hno
    exact MvPolynomial.mem_support_iff.mp hd (by
      rw [schurPoly_eq_sum_monomial, MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun T _ => hno T)
  rw [MvPolynomial.coeff_monomial] at hTnz
  split_ifs at hTnz with hEq
  · rw [hEq]
    change ∑ i : Fin m, finSSYTCount T.val i = lam.val.card
    rw [YoungDiagram.card, ← Fintype.card_coe, ← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (f := T.val) fun _ _ => Finset.mem_univ _).symm
  · exact absurd rfl hTnz

private theorem schurPoly_eq_monom_plus_lower (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungDiagram m) :
    schurPoly R m lam.val =
      monomSymmPoly R m lam +
        ∑ mu ∈ (boundedDiagramsOfCard m lam.val.card).filter
            (fun mu => mu.val.rowLens < lam.val.rowLens),
          (kostkaNum lam.val mu.val : R) • monomSymmPoly R m mu := by
  let S := boundedDiagramsOfCard m lam.val.card
  have hexpS : schurPoly R m lam.val =
      ∑ mu ∈ S, (kostkaNum lam.val mu.val : R) • monomSymmPoly R m mu := by
    rw [symm_eq_sum_monomSymmPoly (isSymmetric_schurPoly R m lam.val)]
    refine (Finset.sum_subset (schurPoly_support_image_subset R m lam) fun mu _ hnot => ?_).trans
      (Finset.sum_congr rfl fun mu _ => by rw [coeff_schurPoly_eq_kostka])
    have hzero : (schurPoly R m lam.val).coeff (boundedDiagramToFinsupp mu) = 0 := by
      by_contra hnz
      have himg := Finset.mem_image_of_mem finsuppToBoundedDiagram
        (MvPolynomial.mem_support_iff.mpr hnz)
      rw [finsuppToBoundedDiagram_boundedDiagramToFinsupp] at himg
      exact hnot himg
    rw [hzero, zero_smul]
  rw [hexpS, ← Finset.add_sum_erase S _ ((mem_boundedDiagramsOfCard_iff lam).mpr rfl),
    kostkaNum_self, Nat.cast_one, one_smul]
  congr 1
  have hsub_filt : S.filter (fun mu => mu.val.rowLens < lam.val.rowLens) ⊆ S.erase lam :=
    fun mu hmu => by
      simp only [Finset.mem_filter, Finset.mem_erase] at hmu ⊢
      exact ⟨fun hEq => lt_irrefl _ (hEq ▸ hmu.2), hmu.1⟩
  refine (Finset.sum_subset hsub_filt fun mu hmu hnot => ?_).symm
  rw [Finset.mem_erase] at hmu
  simp only [Finset.mem_filter] at hnot
  have hkn0 : kostkaNum lam.val mu.val = 0 := by
    by_contra hnz
    exact hnot ⟨hmu.2, rowLens_lt_of_dominatedBy_ne (dominatedBy_of_kostkaNum_ne_zero hnz)
      (fun h => hmu.1 (Subtype.ext h))⟩
  rw [hkn0, Nat.cast_zero, zero_smul]

private theorem schur_linearIndependent (R : Type u) [CommRing R] (m : ℕ) :
    LinearIndependent R
      (fun lam : BoundedYoungDiagram m =>
        (⟨schurPoly R m lam.val, isSymmetric_schurPoly R m lam.val⟩ :
          MvPolynomial.symmetricSubalgebra (Fin m) R)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum lam hlam
  by_contra hnz
  obtain ⟨u, hu_filt, hmax_u⟩ := Finset.exists_max_image (s.filter fun x => c x ≠ 0)
    (fun x : BoundedYoungDiagram m => toLex (x.val.card, x.val.rowLens))
    ⟨lam, Finset.mem_filter.mpr ⟨hlam, hnz⟩⟩
  obtain ⟨hu_mem, hu_nz⟩ := Finset.mem_filter.mp hu_filt
  have hval_zero : (∑ x ∈ s, c x • schurPoly R m x.val) = 0 := by
    simpa only [map_sum, map_smul, map_zero, Subalgebra.coe_val] using
      congrArg (MvPolynomial.symmetricSubalgebra (Fin m) R).val hsum
  have hcoeff := congrArg
    (fun p : MvPolynomial (Fin m) R => p.coeff (boundedDiagramToFinsupp u)) hval_zero
  rw [AddMonoidAlgebra.coeff_zero, zero_apply, MvPolynomial.coeff_sum] at hcoeff
  have hsingle :
      (∑ x ∈ s, (c x • schurPoly R m x.val).coeff (boundedDiagramToFinsupp u)) = c u := by
    rw [Finset.sum_eq_single u _ (fun hnot => absurd hu_mem hnot)]
    · rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_schurPoly_eq_kostka,
        kostkaNum_self, Nat.cast_one, smul_eq_mul, mul_one]
    · intro v hv hvu
      by_cases hcv : c v = 0
      · rw [hcv, zero_smul, AddMonoidAlgebra.coeff_zero, zero_apply]
      · rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_schurPoly_eq_kostka]
        have hkn0 : kostkaNum v.val u.val = 0 := by
          by_contra hkn
          have hdom := dominatedBy_of_kostkaNum_ne_zero hkn
          have hlex := rowLens_lt_of_dominatedBy_ne hdom fun h => hvu (Subtype.ext h.symm)
          have hlt : toLex (u.val.card, u.val.rowLens) < toLex (v.val.card, v.val.rowLens) :=
            hdom.1 ▸ Prod.Lex.right _ hlex
          exact not_lt_of_ge (hmax_u v (Finset.mem_filter.mpr ⟨hv, hcv⟩)) hlt
        rw [hkn0, Nat.cast_zero, smul_zero]
  exact hu_nz (hsingle ▸ hcoeff)

private theorem schur_span_top (R : Type u) [CommRing R] (m : ℕ) :
    ⊤ ≤ Submodule.span R (Set.range fun lam : BoundedYoungDiagram m =>
      (⟨schurPoly R m lam.val, isSymmetric_schurPoly R m lam.val⟩ :
        MvPolynomial.symmetricSubalgebra (Fin m) R)) := by
  classical
  let spanSchur := Submodule.span R (Set.range fun lam : BoundedYoungDiagram m =>
    (⟨schurPoly R m lam.val, isSymmetric_schurPoly R m lam.val⟩ :
      MvPolynomial.symmetricSubalgebra (Fin m) R))
  have hmonom_mem : ∀ (d r : ℕ) (lam : BoundedYoungDiagram m), lam.val.card = d →
      ((boundedDiagramsOfCard m d).filter fun mu => mu.val.rowLens < lam.val.rowLens).card = r →
      (⟨monomSymmPoly R m lam, isSymmetric_monomSymmPoly R m lam⟩ :
        MvPolynomial.symmetricSubalgebra (Fin m) R) ∈ spanSchur := by
    intro d r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro lam hsz hcard
      let S := boundedDiagramsOfCard m d
      have hexp := hsz ▸ schurPoly_eq_monom_plus_lower R m lam
      have hEq_sub : (⟨monomSymmPoly R m lam, isSymmetric_monomSymmPoly R m lam⟩ :
          MvPolynomial.symmetricSubalgebra (Fin m) R) =
          (⟨schurPoly R m lam.val, isSymmetric_schurPoly R m lam.val⟩ :
            MvPolynomial.symmetricSubalgebra (Fin m) R) -
          ∑ mu ∈ S.filter (fun mu => mu.val.rowLens < lam.val.rowLens),
            (kostkaNum lam.val mu.val : R) •
              (⟨monomSymmPoly R m mu, isSymmetric_monomSymmPoly R m mu⟩ :
                MvPolynomial.symmetricSubalgebra (Fin m) R) := by
        apply Subtype.ext
        change monomSymmPoly R m lam = (MvPolynomial.symmetricSubalgebra (Fin m) R).val
          ((⟨schurPoly R m lam.val, isSymmetric_schurPoly R m lam.val⟩ :
            MvPolynomial.symmetricSubalgebra (Fin m) R) -
          ∑ mu ∈ S.filter (fun mu => mu.val.rowLens < lam.val.rowLens),
            (kostkaNum lam.val mu.val : R) •
              (⟨monomSymmPoly R m mu, isSymmetric_monomSymmPoly R m mu⟩ :
                MvPolynomial.symmetricSubalgebra (Fin m) R))
        simp only [map_sub, map_sum, map_smul, Subalgebra.coe_val]
        rw [hexp, add_sub_cancel_right]
      rw [hEq_sub]
      refine Submodule.sub_mem _ (Submodule.subset_span ⟨lam, rfl⟩)
        (Submodule.sum_mem _ fun mu hmu => Submodule.smul_mem _ _ ?_)
      simp only [Finset.mem_filter] at hmu
      have hsub_lt : S.filter (fun nu => nu.val.rowLens < mu.val.rowLens) ⊂
          S.filter (fun nu => nu.val.rowLens < lam.val.rowLens) :=
        Finset.ssubset_iff_of_subset
          (fun nu hnu => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hnu).1, lt_trans (Finset.mem_filter.mp hnu).2 hmu.2⟩)
          |>.mpr ⟨mu, Finset.mem_filter.mpr hmu, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
      exact ih _ (hcard ▸ Finset.card_lt_card hsub_lt) mu
        ((mem_boundedDiagramsOfCard_iff mu).mp hmu.1) rfl
  intro f _
  have hexp : f = ∑ lam ∈ f.val.support.image finsuppToBoundedDiagram,
      f.val.coeff (boundedDiagramToFinsupp lam) •
        (⟨monomSymmPoly R m lam, isSymmetric_monomSymmPoly R m lam⟩ :
          MvPolynomial.symmetricSubalgebra (Fin m) R) := by
    apply Subtype.ext
    change f.val = (MvPolynomial.symmetricSubalgebra (Fin m) R).val _
    simp only [map_sum, map_smul, Subalgebra.coe_val]
    exact symm_eq_sum_monomSymmPoly f.prop
  rw [hexp]
  exact Submodule.sum_mem _ fun lam _ => Submodule.smul_mem _ _ (hmonom_mem _ _ lam rfl rfl)

end SchurBasisPrivate

public section

/-! ### 2. Integral Schur basis of `MvPolynomial.symmetricSubalgebra` -/

/-- Free `R`-module Schur basis `{s_λ : ℓ(λ) ≤ m}` of `MvPolynomial.symmetricSubalgebra (Fin m) R`
over every commutative ring `R` (including `ℤ`, `ZMod 1`, `ZMod 2`, `ZMod 4`, and `m = 0`). -/
noncomputable def schurBasisSymmetricSubalgebra (R : Type u) [CommRing R] (m : ℕ) :
    Module.Basis (BoundedYoungDiagram m) R (MvPolynomial.symmetricSubalgebra (Fin m) R) :=
  Module.Basis.mk (schur_linearIndependent R m) (schur_span_top R m)

/-- Evaluation formula for `schurBasisSymmetricSubalgebra`. -/
theorem schurBasisSymmetricSubalgebra_apply (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungDiagram m) :
    (schurBasisSymmetricSubalgebra R m lam).val = schurPoly R m lam.val := by
  unfold schurBasisSymmetricSubalgebra
  rw [Module.Basis.mk_apply]

end

end Cslib.Combinatorics.PieriAndKostkaSchurBasis
