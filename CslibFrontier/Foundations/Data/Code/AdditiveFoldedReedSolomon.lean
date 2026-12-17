/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Polynomial.Basic

import CslibFrontier.Foundations.Algebra.Polynomial.BinomialBasis
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-`Real` Additive Folded Reed–Solomon Capacity List Decoding and Forward-Difference Wronskians

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
linear-algebraic list decoding of primitive-root-free additive coset-folded Reed–Solomon codes
following the Guruswami–Wang linear-algebraic framework [GuruswamiWang2013]:

1. **Zero-`Real` Hamming Geometry & Singleton-Exact `additiveFoldedRS`:** computable integer
   Hamming distance, exact integer `(e, L)`-list-decodability, dimension `k`, and Singleton-optimal
   minimum distance `n - (k - 1) / m` on disjoint arithmetic windows `α i + j · β`.
2. **Falling-Factorial Subspace Pinning & Prime-Field `1 - R - 1 / a` Capacity:** linear window
   interpolation, affine solution-coset dimension `≤ s - 1`, `ZMod p` capacity decoding without
   primitive roots, and an explicit `k > m` witness over `𝔽_{79}` beating both the rate `1 - √R`
   and distance Johnson bounds with list size `L < |C|`.
3. **Forward-Difference Casorati Wronskians:** `-d(d - 1) / 2` degree drop bound and nonvanishing
   together with unit-sharp `k = p + 1` Artin–Schreier failure.

## Relation to existing modules

* Mathlib's `hammingDist` (`Mathlib.InformationTheory.Hamming`) publicly imports
  `Mathlib.Analysis.Normed.Group.Basic` (and hence `Real`), and `Cslib.Code.IsListDecodable`
  (`CslibFrontier.Foundations.Data.Code.ListDecoding`) takes a real relative radius `ρ : ℝ`. To
  preserve the strict `assert_not_exists Real` and `assert_not_exists Complex` guarantees here,
  this module defines computable integer `blockDist` and `IsListDecodableNat` directly on `Finset`
  cardinals.
* Real-valued affine-subspace list-size bounds via Tamo's certificate argument live in
  `CslibFrontier.Foundations.Data.Code.ListDecoding.CertificateBound`; here the finite-field
  `≤ |F|^{s - 1}` bound follows directly from `Module.card_eq_pow_finrank`.

## Main definitions

* `Cslib.Code.AlgebraicList.blockDist`: computable integer Hamming distance with zero `Real`
  dependency.
* `Cslib.Code.AlgebraicList.IsListDecodableNat`: exact integer `(e, L)`-list-decodability predicate.
* `Cslib.Code.AlgebraicList.additiveFoldedRSEval`: linear evaluation map on arithmetic windows
  `α i + j · β`.
* `Cslib.Code.AlgebraicList.additiveFoldedRS`: primitive-root-free additive `m`-folded
  Reed–Solomon code over `F`.
* `Cslib.Code.AlgebraicList.AdditiveLinearInterpolant`: linear-in-`Y` window interpolant vanishing
  on all length-`s` sub-windows.
* `Cslib.Code.AlgebraicList.diffWronskian`: forward-difference Casorati Wronskian determinant.

## Main results

* `Cslib.Code.AlgebraicList.isListDecodableNat_coe_iff`: finite-code characterization of
  `IsListDecodableNat`.
* `Cslib.Code.AlgebraicList.finrank_additiveFoldedRS`: exact dimension `k` of `additiveFoldedRS`.
* `Cslib.Code.AlgebraicList.le_blockDist_of_mem_additiveFoldedRS`: Singleton-optimal minimum
  distance lower bound `n - (k - 1) / m`.
* `Cslib.Code.AlgebraicList.exists_mem_additiveFoldedRS_blockDist_eq`: nonzero codeword attaining
  minimum distance `n - (k - 1) / m`.
* `Cslib.Code.AlgebraicList.exists_additiveLinearInterpolant`: dimension-counting existence of a
  nonzero `AdditiveLinearInterpolant`.
* `Cslib.Code.AlgebraicList.AdditiveLinearInterpolant.shift_eq_zero`: every sufficiently agreeing
  degree-`< k` polynomial satisfies the additive shift equation with some `A j ≠ 0`.
* `Cslib.Code.AlgebraicList.additiveShift_solutions_subspace_le`: falling-factorial
  upper-triangular affine-subspace pinning bounding the solution coset dimension by `s - 1`.
* `Cslib.Code.AlgebraicList.isListDecodableNat_additiveFoldedRS`: list-decoding theorem with list
  size `≤ |F|^{s - 1}`.
* `Cslib.Code.AlgebraicList.isListDecodableNat_additiveFoldedRS_zmod_capacity`: prime-field
  capacity-achieving list decoding without primitive roots.
* `Cslib.Code.AlgebraicList.additiveFoldedRS_f79_strictly_beats_johnson`: explicit `𝔽_{79}`
  (`k > m`) witness strictly beating both rate and distance Johnson bounds with `L < |C|`.
* `Cslib.Code.AlgebraicList.diffWronskian_natDegree_le`: `-d(d - 1) / 2` degree drop bound for
  `diffWronskian`.
* `Cslib.Code.AlgebraicList.diffWronskian_ne_zero`: nonvanishing of `diffWronskian` for linearly
  independent degree-`< k` polynomials when `1, …, k - 1 ≠ 0`.
* `Cslib.Code.AlgebraicList.diffWronskian_artinSchreier_eq_zero`: unit-sharp `k = p + 1`
  Artin–Schreier vanishing witness over `ZMod p`.

## References

* [V. Guruswami, C. Wang, *Linear-Algebraic List Decoding for Variants of Reed–Solomon Codes*]
  [GuruswamiWang2013]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Code.AlgebraicList

open Finset Polynomial
open scoped BigOperators

/-! ### 1. Zero-`Real` Hamming Distance and `(e, L)`-List-Decodability -/

/-- Computable Hamming distance `#{i : ι | x i ≠ y i}` with zero `Real` dependency. -/
@[expose] def blockDist {ι α : Type*} [Fintype ι] [DecidableEq α] (x y : ι → α) : ℕ :=
  #{i : ι | x i ≠ y i}

/-- Exact integer `(e, L)`-list-decodability: every Hamming ball of radius `e` holds `≤ L` words. -/
@[expose] def IsListDecodableNat {ι α : Type*} [Fintype ι] [DecidableEq α]
    (C : Set (ι → α)) (e L : ℕ) : Prop :=
  ∀ y : ι → α, ∃ S : Finset (ι → α),
    (∀ c ∈ C, blockDist c y ≤ e → c ∈ S) ∧ #S ≤ L

/-- Characterization of `IsListDecodableNat` for a finite code `C : Finset (ι → α)`. -/
theorem isListDecodableNat_coe_iff {ι α : Type*} [Fintype ι] [DecidableEq α]
    (C : Finset (ι → α)) (e L : ℕ) :
    IsListDecodableNat (C : Set (ι → α)) e L ↔ ∀ y : ι → α, #{c ∈ C | blockDist c y ≤ e} ≤ L := by
  constructor
  · intro h y
    obtain ⟨S, hsub, hcard⟩ := h y
    refine (Finset.card_le_card ?_).trans hcard
    intro c hc
    rw [mem_filter] at hc
    exact hsub c (Finset.mem_coe.mpr hc.1) hc.2
  · intro h y
    refine ⟨{c ∈ C | blockDist c y ≤ e}, ?_, h y⟩
    intro c hc hdist
    exact mem_filter.mpr ⟨Finset.mem_coe.mp hc, hdist⟩

private theorem blockDist_add_card_eq {ι α : Type*} [Fintype ι] [DecidableEq α] (x y : ι → α) :
    blockDist x y + #{i : ι | x i = y i} = Fintype.card ι := by
  unfold blockDist
  have hcard_eq := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (p := fun i : ι => x i ≠ y i)
  simpa only [ne_eq, Decidable.not_not, card_univ] using hcard_eq

/-! ### 2. Additive Coset-Folded Reed–Solomon Codes and Subspace-Pinning List Decoding -/

/-- Linear evaluation map encoding `p ∈ degreeLT F k` on arithmetic windows `α i + j · β`. -/
@[expose] noncomputable def additiveFoldedRSEval {F ι : Type*} [Field F] (α : ι → F) (β : F)
    (m k : ℕ) : Polynomial.degreeLT F k →ₗ[F] (ι → Fin m → F) :=
  (LinearMap.pi fun i => LinearMap.pi fun j : Fin m =>
    Polynomial.leval (α i + (j.val : F) * β)).comp (Polynomial.degreeLT F k).subtype

/-- Primitive-root-free additive `m`-folded Reed–Solomon code over `F`. -/
@[expose] noncomputable def additiveFoldedRS {F ι : Type*} [Field F] (α : ι → F) (β : F)
    (m k : ℕ) : Submodule F (ι → Fin m → F) :=
  LinearMap.range (additiveFoldedRSEval α β m k)

private theorem additiveFoldedRSEval_apply {F ι : Type*} [Field F] (α : ι → F) (β : F)
    (m k : ℕ) (p : Polynomial.degreeLT F k) (i : ι) (j : Fin m) :
    additiveFoldedRSEval α β m k p i j = p.val.eval (α i + (j.val : F) * β) :=
  rfl

private theorem additiveFoldedRSEval_injective {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} {β : F} {m k : ℕ} (hkn : k ≤ Fintype.card ι * m)
    (hwin : Function.Injective fun p : ι × Fin m => α p.1 + (p.2.val : F) * β) :
    Function.Injective (additiveFoldedRSEval α β m k) := by
  rw [injective_iff_map_eq_zero]
  intro p hp0
  apply Subtype.ext
  by_cases hp : p.val = 0
  · exact hp
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p.val hwin (fun q => ?_) ?_
  · simpa only [additiveFoldedRSEval_apply, Pi.zero_apply] using congrFun (congrFun hp0 q.1) q.2
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact lt_of_lt_of_le
      ((Polynomial.natDegree_lt_iff_degree_lt hp).mpr (Polynomial.mem_degreeLT.mp p.property)) hkn

private theorem finrank_degreeLT {F : Type*} [Field F] (k : ℕ) :
    Module.finrank F (Polynomial.degreeLT F k) = k := by
  rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis F k), Fintype.card_fin]

/-- Exact dimension `k` of `additiveFoldedRS α β m k` on disjoint arithmetic windows. -/
theorem finrank_additiveFoldedRS {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} {β : F} {m k : ℕ} (hkn : k ≤ Fintype.card ι * m)
    (hwin : Function.Injective fun p : ι × Fin m => α p.1 + (p.2.val : F) * β) :
    Module.finrank F (additiveFoldedRS α β m k) = k := by
  have hinj := additiveFoldedRSEval_injective (α := α) (β := β) (m := m) (k := k) hkn hwin
  unfold additiveFoldedRS
  rw [← (LinearEquiv.ofInjective (additiveFoldedRSEval α β m k) hinj).finrank_eq,
    finrank_degreeLT]

/-- Singleton-optimal minimum distance lower bound `n - (k - 1) / m` for `additiveFoldedRS`. -/
theorem le_blockDist_of_mem_additiveFoldedRS {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {α : ι → F} {β : F} {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hwin : Function.Injective fun p : ι × Fin m => α p.1 + (p.2.val : F) * β)
    {c₁ c₂ : ι → Fin m → F}
    (hc₁ : c₁ ∈ additiveFoldedRS α β m k) (hc₂ : c₂ ∈ additiveFoldedRS α β m k) (hne : c₁ ≠ c₂) :
    Fintype.card ι - (k - 1) / m ≤ blockDist c₁ c₂ := by
  classical
  obtain ⟨p₁, rfl⟩ := hc₁
  obtain ⟨p₂, rfl⟩ := hc₂
  set p : Polynomial.degreeLT F k := p₁ - p₂
  have hp_ne : p.val ≠ 0 := by
    intro h0
    apply hne
    have : p₁ = p₂ := sub_eq_zero.mp (Subtype.ext h0)
    rw [this]
  set Z : Finset ι := {i : ι | additiveFoldedRSEval α β m k p₁ i =
    additiveFoldedRSEval α β m k p₂ i}
  have hsplit : blockDist (additiveFoldedRSEval α β m k p₁)
      (additiveFoldedRSEval α β m k p₂) + #Z = Fintype.card ι :=
    blockDist_add_card_eq (additiveFoldedRSEval α β m k p₁) (additiveFoldedRSEval α β m k p₂)
  let S : Finset F :=
    (Z ×ˢ (Finset.univ : Finset (Fin m))).image fun q => α q.1 + (q.2.val : F) * β
  have hScard : #S = #Z * m := by
    rw [Finset.card_image_of_injective _ hwin, card_product, card_univ, Fintype.card_fin]
  have hSroots : ∀ x ∈ S, p.val.eval x = 0 := by
    intro x hx
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hx
    have hi : i ∈ Z := (mem_product.mp hij).1
    have heq := congrFun (mem_filter.mp hi).2 j
    simp only [additiveFoldedRSEval_apply] at heq
    change (p₁.val - p₂.val).eval (α i + (j.val : F) * β) = 0
    rw [Polynomial.eval_sub, heq, sub_self]
  have hZm_le : #Z * m ≤ k - 1 := by
    by_contra hgt
    have hlt : p.val.natDegree < #S := by
      have h3 : p.val.natDegree < k :=
        (Polynomial.natDegree_lt_iff_degree_lt hp_ne).mpr (Polynomial.mem_degreeLT.mp p.property)
      omega
    exact hp_ne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p.val S hSroots hlt)
  have hZ_le : #Z ≤ (k - 1) / m := (Nat.le_div_iff_mul_le hm).mpr hZm_le
  omega

private theorem support_additiveFoldedRSEval_prod {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] {α : ι → F} {β : F} {m k : ℕ} (hm : 1 ≤ m)
    (hwin : Function.Injective fun p : ι × Fin m => α p.1 + (p.2.val : F) * β)
    (Z : Finset ι) (p : Polynomial.degreeLT F k)
    (hp : p.val = ∏ i ∈ Z, ∏ j : Fin m, (X - C (α i + (j.val : F) * β))) :
    ({i : ι | additiveFoldedRSEval α β m k p i ≠ (0 : ι → Fin m → F) i} : Finset ι) =
      (Finset.univ : Finset ι) \ Z := by
  ext i
  rw [mem_filter, mem_sdiff]
  simp only [mem_univ, true_and, Pi.zero_apply]
  constructor
  · intro hne hiZ
    apply hne
    funext j
    simp only [additiveFoldedRSEval_apply, Pi.zero_apply, hp, Polynomial.eval_prod]
    refine Finset.prod_eq_zero hiZ ?_
    refine Finset.prod_eq_zero (mem_univ j) ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  · intro hiZ heq
    have h0 := congrFun heq ⟨0, hm⟩
    simp only [additiveFoldedRSEval_apply, Pi.zero_apply, hp, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at h0
    obtain ⟨i', hi'Z, j', -, hsub0⟩ := h0
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hsub0
    have hi_eq : i = i' := congrArg Prod.fst (hwin (a₁ := (i, ⟨0, hm⟩)) (a₂ := (i', j')) hsub0)
    exact hiZ (hi_eq ▸ hi'Z)

/-- Attainment of the Singleton-optimal minimum distance `n - (k - 1) / m` in
`additiveFoldedRS α β m k`. -/
theorem exists_mem_additiveFoldedRS_blockDist_eq {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {α : ι → F} {β : F} {m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι * m)
    (hwin : Function.Injective fun p : ι × Fin m => α p.1 + (p.2.val : F) * β) :
    ∃ c ∈ additiveFoldedRS α β m k, c ≠ 0 ∧
      blockDist c 0 = Fintype.card ι - (k - 1) / m := by
  classical
  have hm : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hkn
    omega
  have hinj := additiveFoldedRSEval_injective (α := α) (β := β) (m := m) (k := k) hkn hwin
  set q : ℕ := (k - 1) / m
  have hq_le : q ≤ Fintype.card ι := by
    have hqm : q * m ≤ k - 1 := Nat.div_mul_le_self (k - 1) m
    exact le_of_lt (Nat.lt_of_mul_lt_mul_right (by omega : q * m < Fintype.card ι * m))
  obtain ⟨Z, -, hZcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := q)
    (by rw [card_univ]; exact hq_le)
  let P : F[X] := ∏ i ∈ Z, ∏ j : Fin m, (X - C (α i + (j.val : F) * β))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ =>
      Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_natDeg : P.natDegree = q * m := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic Z
      (fun i => ∏ j : Fin m, (X - C (α i + (j.val : F) * β)))
      (fun _ _ => Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _)]
    have hinner : ∀ i ∈ Z,
        (∏ j : Fin m, (X - C (α i + (j.val : F) * β))).natDegree = m := fun i _ => by
      rw [Polynomial.natDegree_prod_of_monic Finset.univ
        (fun j : Fin m => X - C (α i + (j.val : F) * β))
        (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp only [Polynomial.natDegree_X_sub_C, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hinner, sum_const, hZcard, smul_eq_mul]
  have hP_deg : P.degree < (k : WithBot ℕ) := by
    have _ : q * m ≤ k - 1 := Nat.div_mul_le_self (k - 1) m
    nat_degree
  let p : Polynomial.degreeLT F k := ⟨P, Polynomial.mem_degreeLT.mpr hP_deg⟩
  refine ⟨additiveFoldedRSEval α β m k p, ⟨p, rfl⟩, fun h0 => ?_, ?_⟩
  · exact hP_ne (congrArg Subtype.val (hinj (h0.trans (map_zero _).symm)))
  · unfold blockDist
    rw [support_additiveFoldedRSEval_prod hm hwin Z p rfl, Finset.card_sdiff, Finset.inter_univ,
      card_univ, hZcard]

/-- Additive `(s + 1)`-variate linear-in-`Y` interpolant `A₀(X) + ∑_{j < s} A_j(X) Y_j` vanishing
on all `m - s + 1` length-`s` sub-windows at each block `i : ι`. -/
structure AdditiveLinearInterpolant {F ι : Type*} [Field F] (α : ι → F) (β : F) {m : ℕ}
    (y : ι → Fin m → F) (s k D : ℕ) (A₀ : F[X]) (A : Fin s → F[X]) : Prop where
  /-- Nontriviality: at least one coefficient polynomial is nonzero. -/
  not_all_zero : A₀ ≠ 0 ∨ ∃ j : Fin s, A j ≠ 0
  /-- Degree bound `deg A₀ < D + k - 1`. -/
  degree_A₀_lt : A₀.degree < ((D + k - 1 : ℕ) : WithBot ℕ)
  /-- Degree bound `deg A_j < D` for every `j : Fin s`. -/
  degree_A_lt : ∀ j : Fin s, (A j).degree < (D : WithBot ℕ)
  /-- Window vanishing at `x = α i + r · β` across all `r + s ≤ m`. -/
  eval_subwindow_eq_zero : ∀ (i : ι) (r : ℕ) (hr : r + s ≤ m),
    A₀.eval (α i + (r : F) * β) +
      ∑ j : Fin s, (A j).eval (α i + (r : F) * β) *
        y i ⟨r + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt r) hr⟩ = 0

private noncomputable def additiveInterpolantEvalMap {F ι : Type*} [Field F]
    (α : ι → F) (β : F) {m : ℕ} (y : ι → Fin m → F) {s k D : ℕ} (hsm : s ≤ m) :
    (Polynomial.degreeLT F (D + k - 1) × (Fin s → Polynomial.degreeLT F D)) →ₗ[F]
      (ι × Fin (m - s + 1) → F) where
  toFun v q :=
    v.1.val.eval (α q.1 + (q.2.val : F) * β) +
      ∑ j : Fin s, (v.2 j).val.eval (α q.1 + (q.2.val : F) * β) *
        y q.1 ⟨q.2.val + j.val, by omega⟩
  map_add' u v := by
    funext q
    change (u.1.val + v.1.val).eval (α q.1 + (q.2.val : F) * β) +
        ∑ j : Fin s, ((u.2 j).val + (v.2 j).val).eval (α q.1 + (q.2.val : F) * β) *
          y q.1 ⟨q.2.val + j.val, by omega⟩ =
      (u.1.val.eval (α q.1 + (q.2.val : F) * β) +
        ∑ j : Fin s, (u.2 j).val.eval (α q.1 + (q.2.val : F) * β) *
          y q.1 ⟨q.2.val + j.val, by omega⟩) +
      (v.1.val.eval (α q.1 + (q.2.val : F) * β) +
        ∑ j : Fin s, (v.2 j).val.eval (α q.1 + (q.2.val : F) * β) *
          y q.1 ⟨q.2.val + j.val, by omega⟩)
    sum_ring [Polynomial.eval_add]
  map_smul' c v := by
    funext q
    change (c • v.1.val).eval (α q.1 + (q.2.val : F) * β) +
        ∑ j : Fin s, (c • (v.2 j).val).eval (α q.1 + (q.2.val : F) * β) *
          y q.1 ⟨q.2.val + j.val, by omega⟩ =
      c * (v.1.val.eval (α q.1 + (q.2.val : F) * β) +
        ∑ j : Fin s, (v.2 j).val.eval (α q.1 + (q.2.val : F) * β) *
          y q.1 ⟨q.2.val + j.val, by omega⟩)
    sum_ring [Polynomial.eval_smul]

/-- Dimension-counting existence of a nonzero `AdditiveLinearInterpolant`. -/
theorem exists_additiveLinearInterpolant {F ι : Type*} [Field F] [Fintype ι]
    (α : ι → F) (β : F) {m : ℕ} (y : ι → Fin m → F) {s k D : ℕ}
    (hsm : s ≤ m) (hk : 1 ≤ k)
    (hdim : (m - s + 1) * Fintype.card ι < (s + 1) * D + k - 1) :
    ∃ (A₀ : F[X]) (A : Fin s → F[X]), AdditiveLinearInterpolant α β y s k D A₀ A := by
  let Φ := additiveInterpolantEvalMap α β y (s := s) (k := k) (D := D) hsm
  have hfinV : Module.finrank F
      (Polynomial.degreeLT F (D + k - 1) × (Fin s → Polynomial.degreeLT F D)) =
      (s + 1) * D + k - 1 := by
    rw [Module.finrank_prod, finrank_degreeLT, Module.finrank_pi_fintype]
    simp only [finrank_degreeLT, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hmul : s * D + D = (s + 1) * D := by ring
    omega
  have hfinW : Module.finrank F (ι × Fin (m - s + 1) → F) = (m - s + 1) * Fintype.card ι := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [hfinW, hfinV]
    exact hdim
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨v.1.val, fun j => (v.2 j).val, ?_, Polynomial.mem_degreeLT.mp v.1.property,
    fun j => Polynomial.mem_degreeLT.mp (v.2 j).property, ?_⟩
  · by_cases h0 : v.1.val = 0
    · right
      by_contra hall
      push Not at hall
      exact hv_ne (Prod.ext (Subtype.ext h0) (funext fun j => Subtype.ext (hall j)))
    · exact Or.inl h0
  · intro i r hr
    have hr_lt : r < m - s + 1 := by omega
    have hq := congrFun (LinearMap.mem_ker.mp hv_ker) (i, ⟨r, hr_lt⟩)
    simpa only [Φ, additiveInterpolantEvalMap, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.zero_apply] using hq

private theorem AdditiveLinearInterpolant.degree_shift_lt {F ι : Type*} [Field F]
    {α : ι → F} {β : F} {m s k D : ℕ} {y : ι → Fin m → F} {A₀ : F[X]} {A : Fin s → F[X]}
    (hQ : AdditiveLinearInterpolant α β y s k D A₀ A)
    {p : F[X]} (hp : p.degree < (k : WithBot ℕ)) :
    (A₀ + ∑ j : Fin s, A j * p.comp (X + C ((j.val : F) * β))).degree <
      ((D + k - 1 : ℕ) : WithBot ℕ) := by
  by_cases hDk : 0 < D ∧ 0 < k
  · have _ := hQ.degree_A₀_lt
    have _ := hQ.degree_A_lt
    nat_degree
  · rcases Nat.eq_zero_or_pos D with rfl | hD
    · have hA0 (j : Fin s) : A j = 0 := by
        by_contra h
        have := (Polynomial.natDegree_lt_iff_degree_lt h).mpr (hQ.degree_A_lt j)
        omega
      simpa [hA0] using hQ.degree_A₀_lt
    · have hp0 : p = 0 := by
        by_contra h
        have := (Polynomial.natDegree_lt_iff_degree_lt h).mpr hp
        omega
      simpa [hp0] using hQ.degree_A₀_lt

open scoped Classical in
/-- Every degree-`< k` polynomial `p` agreeing with `y` on `t` blocks (`D + k - 1 ≤ (m - s + 1) t`)
satisfies the exact additive shift equation `A₀(X) + ∑_{j < s} A_j(X) p(X + j β) = 0`. -/
theorem AdditiveLinearInterpolant.shift_eq_zero {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} {β : F} {m s k D t : ℕ} {y : ι → Fin m → F} {A₀ : F[X]} {A : Fin s → F[X]}
    (hQ : AdditiveLinearInterpolant α β y s k D A₀ A) (hs1 : 1 ≤ s) (hsm : s ≤ m)
    (hwin : Function.Injective fun q : ι × Fin m => α q.1 + (q.2.val : F) * β)
    {p : F[X]} (hp : p.degree < (k : WithBot ℕ))
    (hagree : t ≤ #{i : ι | ∀ j : Fin m, p.eval (α i + (j.val : F) * β) = y i j})
    (ht : D + k - 1 ≤ (m - s + 1) * t) :
    A₀ + ∑ j : Fin s, A j * p.comp (Polynomial.X + Polynomial.C ((j.val : F) * β)) = 0 ∧
      ∃ j : Fin s, A j ≠ 0 := by
  let R : F[X] := A₀ + ∑ j : Fin s, A j * p.comp (X + C ((j.val : F) * β))
  have hR_deg : R.degree < ((D + k - 1 : ℕ) : WithBot ℕ) := hQ.degree_shift_lt hp
  let I : Finset ι := {i : ι | ∀ j : Fin m, p.eval (α i + (j.val : F) * β) = y i j}
  let emb : ι × Fin (m - s + 1) → F := fun q => α q.1 + (q.2.val : F) * β
  have hemb_inj : Function.Injective emb := by
    intro q₁ q₂ hq
    have hpair := hwin (a₁ := (q₁.1, ⟨q₁.2.val, by omega⟩))
      (a₂ := (q₂.1, ⟨q₂.2.val, by omega⟩)) hq
    exact Prod.ext (congrArg (Prod.fst (α := ι) (β := Fin m)) hpair)
      (Fin.ext (congrArg (fun x : ι × Fin m => x.2.val) hpair))
  let S : Finset F := (I ×ˢ (Finset.univ : Finset (Fin (m - s + 1)))).image emb
  have hScard : D + k - 1 ≤ #S := by
    rw [Finset.card_image_of_injective _ hemb_inj, card_product, card_univ, Fintype.card_fin]
    exact ht.trans (by rw [mul_comm #I]; exact Nat.mul_le_mul_left (m - s + 1) hagree)
  have hR0 : R = 0 := by
    by_cases hR : R = 0
    · exact hR
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R S (fun x hx => ?_)
      (lt_of_lt_of_le ((Polynomial.natDegree_lt_iff_degree_lt hR).mpr hR_deg) hScard)
    obtain ⟨⟨i, r⟩, hir, rfl⟩ := Finset.mem_image.mp hx
    have hi_agree := (mem_filter.mp (mem_product.mp hir).1).2
    have hr : r.val + s ≤ m := by omega
    dsimp only [R, emb]
    rw [Polynomial.eval_add, Polynomial.eval_finsetSum]
    have hterm : ∀ j : Fin s,
        (A j * p.comp (X + C ((j.val : F) * β))).eval (α i + (r.val : F) * β) =
          (A j).eval (α i + (r.val : F) * β) *
            y i ⟨r.val + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt r.val) hr⟩ := by
      intro j
      rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      have harg : α i + (r.val : F) * β + (j.val : F) * β =
          α i + ((⟨r.val + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt r.val) hr⟩ :
            Fin m).val : F) * β := by
        simp only [Nat.cast_add]
        ring
      rw [harg, hi_agree]
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    exact hQ.eval_subwindow_eq_zero i r.val hr
  refine ⟨hR0, ?_⟩
  rcases hQ.not_all_zero with hA₀ | hAne
  · by_contra hall
    push Not at hall
    have hsum0 : ∑ j : Fin s, A j * p.comp (X + C ((j.val : F) * β)) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hall j, zero_mul]
    exact hA₀ (by simpa only [R, hsum0, add_zero] using hR0)
  · exact hAne

/-! #### Hasse-derivative and binomial-basis helpers for additive-shift subspace pinning -/

private theorem natCast_injective_fin {F : Type*} [Field F] {k : ℕ}
    (hchar : ∀ r : ℕ, 1 ≤ r → r < k → (r : F) ≠ 0) :
    Function.Injective (fun i : Fin k => (i.val : F)) := by
  intro i j hij
  dsimp only at hij
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exfalso
    have hdiff : ((j.val - i.val : ℕ) : F) = 0 := by
      rw [Nat.cast_sub (le_of_lt hlt), hij, sub_self]
    exact hchar (j.val - i.val) (by omega) (by omega) hdiff
  · exact heq
  · exfalso
    have hdiff : ((i.val - j.val : ℕ) : F) = 0 := by
      rw [Nat.cast_sub (le_of_lt hgt), hij, sub_self]
    exact hchar (i.val - j.val) (by omega) (by omega) hdiff

private theorem natCast_factorial_ne_zero {F : Type*} [Field F] {k : ℕ}
    (hchar : ∀ r : ℕ, 1 ≤ r → r < k → (r : F) ≠ 0) :
    ∀ {u : ℕ}, u < k → ((u.factorial : ℕ) : F) ≠ 0
  | 0, _ => by simp only [Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true]
  | u + 1, hu => by
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact mul_ne_zero (hchar (u + 1) (by omega) hu) (natCast_factorial_ne_zero hchar (by omega))

private theorem comp_X_add_C_eq_sum_hasseDeriv {F : Type*} [Field F] {k : ℕ} {p : F[X]}
    (hp : p.degree < (k : WithBot ℕ)) (c : F) :
    p.comp (X + C c) = ∑ u ∈ Finset.range k, C (c ^ u) * Polynomial.hasseDeriv u p := by
  by_cases hp0 : p = 0
  · simp only [hp0, Polynomial.zero_comp, map_zero, mul_zero, sum_const_zero]
  have hpk : p.natDegree < k := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
  ext n
  rw [← Polynomial.taylor_apply, Polynomial.taylor_coeff, Polynomial.finsetSum_coeff]
  have hdeg : (Polynomial.hasseDeriv n p).natDegree < k :=
    (Polynomial.natDegree_hasseDeriv_le p n).trans_lt (lt_of_le_of_lt (Nat.sub_le _ _) hpk)
  rw [Polynomial.eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff,
    add_comm u n, Nat.choose_symm_add]
  ring

private theorem additiveShift_eq_sum_hasseDeriv {F : Type*} [Field F] {β : F} {s k : ℕ}
    (A : Fin s → F[X]) (p : Polynomial.degreeLT F k) :
    ∑ j : Fin s, A j * p.val.comp (X + C ((j.val : F) * β)) =
      ∑ u ∈ Finset.range k,
        (∑ j : Fin s, C (((j.val : F) * β) ^ u) * A j) * Polynomial.hasseDeriv u p.val := by
  have hcomp : ∀ j : Fin s,
      A j * p.val.comp (X + C ((j.val : F) * β)) =
        ∑ u ∈ Finset.range k, (C (((j.val : F) * β) ^ u) * A j) *
          Polynomial.hasseDeriv u p.val := fun j => by
    rw [comp_X_add_C_eq_sum_hasseDeriv (Polynomial.mem_degreeLT.mp p.property)]
    sum_ring
  sum_ring [hcomp]

open scoped Classical in
private theorem exists_hasseCoeff_natDegree_eq_sup {F : Type*} [Field F] {β : F} {s k : ℕ}
    (hle_sk : s ≤ k) (hβ : β ≠ 0) (hchar : ∀ r : ℕ, 1 ≤ r → r < k → (r : F) ≠ 0)
    {A : Fin s → F[X]} (hAne : ∃ j : Fin s, A j ≠ 0) :
    let B : ℕ → F[X] := fun u => ∑ j : Fin s, C (((j.val : F) * β) ^ u) * A j
    let M : ℕ := ({j : Fin s | A j ≠ 0} : Finset (Fin s)).sup fun j => (A j).natDegree
    (∀ u : ℕ, (B u).natDegree ≤ M) ∧ ∃ u₁ : Fin s, B u₁.val ≠ 0 ∧ (B u₁.val).natDegree = M := by
  intro B M
  have hS_A_ne : ({j : Fin s | A j ≠ 0} : Finset (Fin s)).Nonempty := by
    obtain ⟨j, hj⟩ := hAne
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  have hA_deg_le : ∀ j : Fin s, (A j).natDegree ≤ M := fun j => by
    by_cases hj : A j = 0
    · simp only [hj, Polynomial.natDegree_zero, zero_le]
    · exact Finset.le_sup (f := fun j => (A j).natDegree) (mem_filter.mpr ⟨mem_univ j, hj⟩)
  have hB_deg_le : ∀ u : ℕ, (B u).natDegree ≤ M := fun u => by nat_degree
  refine ⟨hB_deg_le, ?_⟩
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_mem_eq_sup _ hS_A_ne (fun j => (A j).natDegree)
  let v : Fin s → F := fun j => (A j).coeff M
  have hv_ne : v ≠ 0 := fun hv0 => by
    have hcoeff_ne : (A j₀).coeff M ≠ 0 := by
      dsimp only [M]
      rw [hmax]
      exact Polynomial.leadingCoeff_ne_zero.mpr (mem_filter.mp hj₀).2
    exact hcoeff_ne (congrFun hv0 j₀)
  let V : Matrix (Fin s) (Fin s) F := Matrix.vandermonde fun j : Fin s => (j.val : F)
  have hV_det : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    have heq : (⟨i.val, by omega⟩ : Fin k) = ⟨j.val, by omega⟩ :=
      natCast_injective_fin (k := k) hchar hij
    exact Fin.ext (congrArg (Fin.val (n := k)) heq)
  have hVt_det : V.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hmul_ne : Matrix.mulVec V.transpose v ≠ 0 := fun h0 =>
    hVt_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, h0⟩)
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : Fin s, Matrix.mulVec V.transpose v u₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hmul_ne (funext hall)
  have hBu1_coeff : (B u₁.val).coeff M = β ^ u₁.val * Matrix.mulVec V.transpose v u₁ := by
    sum_ring [B, V, v, Matrix.mulVec, dotProduct, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, mul_pow, Matrix.transpose_apply, Matrix.vandermonde_apply]
  have hBu1_coeff_ne : (B u₁.val).coeff M ≠ 0 := by
    rw [hBu1_coeff]
    exact mul_ne_zero (pow_ne_zero _ hβ) hu₁
  have hBu1_ne : B u₁.val ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coeff_zero] at hBu1_coeff_ne
    exact hBu1_coeff_ne rfl
  exact ⟨u₁, hBu1_ne,
    le_antisymm (hB_deg_le u₁.val) (Polynomial.le_natDegree_of_ne_zero hBu1_coeff_ne)⟩

open scoped Classical in
private theorem card_topWeight_diagZeros_le {F : Type*} [Field F] {s k : ℕ}
    (hle_sk : s ≤ k) (hchar : ∀ r : ℕ, 1 ≤ r → r < k → (r : F) ≠ 0)
    (B : ℕ → F[X]) (S_top : Finset ℕ) (hS_top_ne : S_top.Nonempty)
    (hS_top_nz : ∀ u ∈ S_top, B u ≠ 0) (hS_top_lt_s : ∀ u ∈ S_top, u < s) :
    #{d : Fin k | ∑ u ∈ S_top, (B u).leadingCoeff * ((d.val.choose u : ℕ) : F) = 0} ≤ s - 1 := by
  let u₀ : ℕ := S_top.max' hS_top_ne
  have hu₀_mem : u₀ ∈ S_top := Finset.max'_mem S_top hS_top_ne
  have hu₀_lt_s : u₀ < s := hS_top_lt_s u₀ hu₀_mem
  have hu₀_le : ∀ u ∈ S_top, u ≤ u₀ := fun u hu => Finset.le_max' S_top u hu
  let term : ℕ → F[X] := fun u => C (B u).leadingCoeff * Polynomial.binomPoly F u
  let Q_diag : F[X] := ∑ u ∈ S_top, term u
  have hQ_eval : ∀ d : ℕ, Q_diag.eval (d : F) =
      ∑ u ∈ S_top, (B u).leadingCoeff * ((d.choose u : ℕ) : F) := fun d => by
    dsimp only [Q_diag, term]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu_lt : u < k := (hS_top_lt_s u hu).trans_le hle_sk
    rw [Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_binomPoly_natCast (fun r hr0 hru => hchar r hr0 (by omega))]
  have hterm0_coeff : (term u₀).coeff u₀ ≠ 0 := by
    dsimp only [term]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_binomPoly_self]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hS_top_nz u₀ hu₀_mem))
      (inv_ne_zero (natCast_factorial_ne_zero hchar (by omega)))
  have hterm0_ne : term u₀ ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coeff_zero] at hterm0_coeff
    exact hterm0_coeff rfl
  have hterm0_deg : (term u₀).natDegree = u₀ :=
    le_antisymm ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_binomPoly_le F u₀))
      (Polynomial.le_natDegree_of_ne_zero hterm0_coeff)
  have hrest_deg : (∑ u ∈ S_top.erase u₀, term u).degree < (term u₀).degree := by
    nat_degree [Polynomial.degree_eq_natDegree hterm0_ne, hterm0_deg]
    rename_i u hu
    have hu_lt : u < u₀ := lt_of_le_of_ne (hu₀_le u (mem_erase.mp hu).2) (mem_erase.mp hu).1
    have := Polynomial.natDegree_binomPoly_le F u
    nat_degree
  have hQ_deg : Q_diag.degree = (term u₀).degree := by
    have hsplit : Q_diag = term u₀ + ∑ u ∈ S_top.erase u₀, term u := by
      dsimp only [Q_diag]
      rw [← Finset.add_sum_erase _ _ hu₀_mem]
    rw [hsplit, Polynomial.degree_add_eq_left_of_degree_lt hrest_deg]
  have hQ_ne : Q_diag ≠ 0 := fun h0 => by
    rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hterm0_ne] at hQ_deg
    exact WithBot.bot_ne_coe hQ_deg
  have hQ_natDeg : Q_diag.natDegree = u₀ := by
    rw [Polynomial.degree_eq_natDegree hQ_ne, Polynomial.degree_eq_natDegree hterm0_ne,
      hterm0_deg] at hQ_deg
    exact WithBot.coe_injective hQ_deg
  set Z_diag : Finset (Fin k) :=
    {d : Fin k | ∑ u ∈ S_top, (B u).leadingCoeff * ((d.val.choose u : ℕ) : F) = 0}
  have himg_card : #(Z_diag.image fun d : Fin k => (d.val : F)) = #Z_diag :=
    Finset.card_image_of_injective _ (natCast_injective_fin hchar)
  have hsub : (Z_diag.image fun d : Fin k => (d.val : F)) ⊆ Q_diag.roots.toFinset := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def, hQ_eval,
      (mem_filter.mp hd).2]
  have h1 : #Z_diag ≤ Q_diag.roots.card := by
    rw [← himg_card]
    exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
  have h2 : Q_diag.roots.card ≤ Q_diag.natDegree := Polynomial.card_roots' Q_diag
  omega

private theorem coeff_mul_hasseDeriv_topWeight {F : Type*} [Field F]
    {B : F[X]} {p : F[X]} {u nd : ℕ} {W_max : ℤ}
    (hnd : (nd : ℤ) = W_max + (p.natDegree : ℤ)) (hu_eq : (B.natDegree : ℤ) - (u : ℤ) = W_max) :
    (B * Polynomial.hasseDeriv u p).coeff nd =
      B.leadingCoeff * ((p.natDegree.choose u : ℕ) : F) * p.coeff p.natDegree := by
  rw [Polynomial.coeff_mul]
  by_cases hud : u ≤ p.natDegree
  · let a₀ : ℕ := B.natDegree
    let b₀ : ℕ := p.natDegree - u
    have hab : a₀ + b₀ = nd := by omega
    rw [Finset.sum_eq_single (a₀, b₀)]
    · rw [Polynomial.hasseDeriv_coeff, Nat.sub_add_cancel hud]
      dsimp only [a₀]
      rw [Polynomial.coeff_natDegree]
      ring
    · intro ab hab_mem hab_ne
      have hab_sum : ab.1 + ab.2 = nd := Finset.mem_antidiagonal.mp hab_mem
      by_cases ha_gt : B.natDegree < ab.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ha_gt, zero_mul]
      · have hbu_gt : p.natDegree < ab.2 + u := by
          by_contra hle
          exact hab_ne (Prod.ext (by omega : ab.1 = a₀) (by omega : ab.2 = b₀))
        rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hbu_gt,
          mul_zero, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr hab) hnot
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun ab _ => ?_
    have hbu_gt : p.natDegree < ab.2 + u := by omega
    rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hbu_gt,
      mul_zero, mul_zero]

private theorem coeff_mul_hasseDeriv_lt_topWeight {F : Type*} [Field F]
    {B : F[X]} {p : F[X]} {u nd : ℕ} {W_max : ℤ}
    (hnd : (nd : ℤ) = W_max + (p.natDegree : ℤ))
    (hW_lt : B = 0 ∨ (B.natDegree : ℤ) - (u : ℤ) < W_max) :
    (B * Polynomial.hasseDeriv u p).coeff nd = 0 := by
  rcases hW_lt with rfl | hlt
  · simp only [zero_mul, Polynomial.coeff_zero]
  · rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab_mem => ?_
    have hab_sum : ab.1 + ab.2 = nd := Finset.mem_antidiagonal.mp hab_mem
    by_cases ha_gt : B.natDegree < ab.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ha_gt, zero_mul]
    · have hbu_gt : p.natDegree < ab.2 + u := by omega
      rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hbu_gt,
        mul_zero, mul_zero]

private theorem additiveShift_topWeight_ne_zero {F : Type*} [Field F] {k : ℕ}
    (B : ℕ → F[X]) (S_top : Finset ℕ) (W_max : ℤ)
    (hS_sub : S_top ⊆ Finset.range k)
    (hS_eq : ∀ u ∈ S_top, ((B u).natDegree : ℤ) - (u : ℤ) = W_max)
    (hS_lt : ∀ u ∈ Finset.range k, u ∉ S_top →
      B u = 0 ∨ ((B u).natDegree : ℤ) - (u : ℤ) < W_max)
    {p : F[X]} (hp_ne : p ≠ 0)
    (hcd_ne : (∑ u ∈ S_top, (B u).leadingCoeff * ((p.natDegree.choose u : ℕ) : F)) ≠ 0) :
    ∑ u ∈ Finset.range k, B u * Polynomial.hasseDeriv u p ≠ 0 := by
  classical
  have hW_nonneg : 0 ≤ W_max + (p.natDegree : ℤ) := by
    by_contra hneg
    refine hcd_ne (Finset.sum_eq_zero fun u hu => ?_)
    have hu_eq := hS_eq u hu
    rw [Nat.choose_eq_zero_of_lt (by omega : p.natDegree < u), Nat.cast_zero, mul_zero]
  let nd : ℕ := (W_max + (p.natDegree : ℤ)).toNat
  have hnd_int : (nd : ℤ) = W_max + (p.natDegree : ℤ) := Int.toNat_of_nonneg hW_nonneg
  intro hsum0
  have hcoeff := congrArg (fun f : F[X] => f.coeff nd) hsum0
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
  have hterm_u : ∀ u ∈ Finset.range k,
      (B u * Polynomial.hasseDeriv u p).coeff nd =
        if u ∈ S_top then
          (B u).leadingCoeff * ((p.natDegree.choose u : ℕ) : F) * p.coeff p.natDegree
        else 0 := fun u hu_range => by
    by_cases hu_top : u ∈ S_top
    · simp only [hu_top, ↓reduceIte]
      exact coeff_mul_hasseDeriv_topWeight hnd_int (hS_eq u hu_top)
    · simp only [hu_top, ↓reduceIte]
      exact coeff_mul_hasseDeriv_lt_topWeight hnd_int (hS_lt u hu_range hu_top)
  rw [Finset.sum_congr rfl hterm_u, ← Finset.sum_filter,
    show {u ∈ Finset.range k | u ∈ S_top} = S_top from Finset.ext fun u =>
      ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hS_sub h, h⟩⟩,
    ← Finset.sum_mul] at hcoeff
  exact mul_ne_zero hcd_ne (Polynomial.leadingCoeff_ne_zero.mpr hp_ne) hcoeff

private theorem additiveShift_ker_finrank_le {F : Type*} [Field F] {β : F} {s k : ℕ}
    (hs1 : 1 ≤ s) (hβ : β ≠ 0) (hchar : ∀ r : ℕ, 1 ≤ r → r < k → (r : F) ≠ 0)
    {A : Fin s → F[X]} (hAne : ∃ j : Fin s, A j ≠ 0)
    (L : Polynomial.degreeLT F k →ₗ[F] F[X])
    (hL : ∀ p, L p = ∑ j : Fin s, A j * p.val.comp (X + C ((j.val : F) * β))) :
    Module.finrank F (LinearMap.ker L) ≤ s - 1 := by
  classical
  by_cases hsk : k < s
  · calc Module.finrank F (LinearMap.ker L)
        ≤ Module.finrank F (Polynomial.degreeLT F k) := Submodule.finrank_le _
      _ = k := finrank_degreeLT k
      _ ≤ s - 1 := by omega
  have hle_sk : s ≤ k := by omega
  let B : ℕ → F[X] := fun u => ∑ j : Fin s, C (((j.val : F) * β) ^ u) * A j
  obtain ⟨hB_deg_le, u₁, hBu1_ne, hBu1_deg⟩ :=
    exists_hasseCoeff_natDegree_eq_sup hle_sk hβ hchar hAne
  let S_nz : Finset ℕ := {u ∈ Finset.range k | B u ≠ 0}
  have hu1_mem : u₁.val ∈ S_nz := mem_filter.mpr ⟨mem_range.mpr (by omega), hBu1_ne⟩
  let W_fn : ℕ → ℤ := fun u => ((B u).natDegree : ℤ) - (u : ℤ)
  obtain ⟨u_max, hu_max_mem, hW_le⟩ := Finset.exists_max_image S_nz W_fn ⟨u₁.val, hu1_mem⟩
  let W_max : ℤ := W_fn u_max
  let S_top : Finset ℕ := {u ∈ S_nz | W_fn u = W_max}
  have hS_top_ne : S_top.Nonempty := ⟨u_max, mem_filter.mpr ⟨hu_max_mem, rfl⟩⟩
  have hS_top_lt_s : ∀ u ∈ S_top, u < s := fun u hu => by
    have h1 : W_fn u₁.val ≤ W_fn u := (mem_filter.mp hu).2 ▸ hW_le u₁.val hu1_mem
    have h2 : (B u).natDegree ≤ _ := hB_deg_le u
    dsimp only [W_fn] at h1
    rw [hBu1_deg] at h1
    omega
  let c : ℕ → F := fun d => ∑ u ∈ S_top, (B u).leadingCoeff * ((d.choose u : ℕ) : F)
  let Z_diag : Finset (Fin k) := {d : Fin k | c d.val = 0}
  have hZ_card : #Z_diag ≤ s - 1 := card_topWeight_diagZeros_le hle_sk hchar B S_top hS_top_ne
    (fun u hu => (mem_filter.mp (mem_filter.mp hu).1).2) hS_top_lt_s
  let π : LinearMap.ker L →ₗ[F] (Z_diag → F) :=
    (LinearMap.pi fun d : Z_diag =>
      (Polynomial.lcoeff F d.val.val).comp (Polynomial.degreeLT F k).subtype).comp
      (LinearMap.ker L).subtype
  have hπ_inj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]
    intro p hp0
    apply Subtype.ext
    apply Subtype.ext
    by_contra hp_ne
    have hd_lt : p.val.val.natDegree < k :=
      (Polynomial.natDegree_lt_iff_degree_lt hp_ne).mpr (Polynomial.mem_degreeLT.mp p.val.property)
    have hcd_ne : c p.val.val.natDegree ≠ 0 := fun hcd0 =>
      Polynomial.leadingCoeff_ne_zero.mpr hp_ne
        (congrFun hp0 ⟨⟨p.val.val.natDegree, hd_lt⟩, mem_filter.mpr ⟨mem_univ _, hcd0⟩⟩)
    have hLp0 : ∑ u ∈ Finset.range k, B u * Polynomial.hasseDeriv u p.val.val = 0 := by
      rw [← additiveShift_eq_sum_hasseDeriv A p.val, ← hL p.val]
      exact LinearMap.mem_ker.mp p.property
    exact additiveShift_topWeight_ne_zero B S_top W_max
      (fun u hu => (mem_filter.mp (mem_filter.mp hu).1).1) (fun u hu => (mem_filter.mp hu).2)
      (fun u hu_range hu_top => by
        by_cases hBu0 : B u = 0
        · exact Or.inl hBu0
        · right
          have hu_nz : u ∈ S_nz := mem_filter.mpr ⟨hu_range, hBu0⟩
          exact lt_of_le_of_ne (hW_le u hu_nz) fun heq => hu_top (mem_filter.mpr ⟨hu_nz, heq⟩))
      hp_ne hcd_ne hLp0
  calc Module.finrank F (LinearMap.ker L)
      ≤ Module.finrank F (Z_diag → F) := LinearMap.finrank_le_finrank_of_injective hπ_inj
    _ = #Z_diag := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    _ ≤ s - 1 := hZ_card

/-- **Falling-Factorial Upper-Triangular Affine-Subspace Pinning:** when `β ≠ 0` and
`1, …, k - 1 ≠ 0` in `F`, the solution set in `degreeLT F k` of any nontrivial additive shift
equation `A₀(X) + ∑_{j < s} A_j(X) p(X + j β) = 0` is either empty or an affine coset `p₀ + U`
with `finrank F U ≤ s - 1` (hence cardinality `≤ |F|^{s - 1}`). -/
theorem additiveShift_solutions_subspace_le {F : Type*} [Field F] {β : F} {s k : ℕ}
    (hs1 : 1 ≤ s) (hβ : β ≠ 0) (hchar : ∀ r : ℕ, 1 ≤ r → r < k → (r : F) ≠ 0)
    (A₀ : F[X]) {A : Fin s → F[X]} (hAne : ∃ j : Fin s, A j ≠ 0) :
    (∀ p : Polynomial.degreeLT F k,
      A₀ + ∑ j : Fin s, A j * p.val.comp (Polynomial.X + Polynomial.C ((j.val : F) * β)) ≠ 0) ∨
    ∃ (p₀ : Polynomial.degreeLT F k) (U : Submodule F (Polynomial.degreeLT F k)),
      Module.finrank F U ≤ s - 1 ∧
      ∀ p : Polynomial.degreeLT F k, p - p₀ ∈ U ↔
        A₀ + ∑ j : Fin s, A j * p.val.comp (Polynomial.X + Polynomial.C ((j.val : F) * β)) = 0 := by
  let L : Polynomial.degreeLT F k →ₗ[F] F[X] :=
    { toFun := fun p => ∑ j : Fin s, A j * p.val.comp (X + C ((j.val : F) * β))
      map_add' := fun p q => by
        simp only [Submodule.coe_add, Polynomial.add_comp, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c p => by
        sum_ring [SetLike.val_smul, Polynomial.smul_eq_C_mul, Polynomial.mul_comp,
          Polynomial.C_comp, RingHom.id_apply] }
  by_cases hex : ∃ p₀ : Polynomial.degreeLT F k, A₀ + L p₀ = 0
  · right
    obtain ⟨p₀, hp₀⟩ := hex
    refine ⟨p₀, LinearMap.ker L,
      additiveShift_ker_finrank_le hs1 hβ hchar hAne L (fun _ => rfl), ?_⟩
    intro p
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    constructor
    · intro hEq
      have : A₀ + L p = A₀ + L p₀ := congrArg (A₀ + ·) hEq
      exact this.trans hp₀
    · intro hp
      exact add_left_cancel (hp.trans hp₀.symm)
  · left
    push Not at hex
    exact hex

/-- Additive folded RS list-decoding theorem [GuruswamiWang2013]: list-decodes with list size
`≤ |F|^{s - 1}` whenever `(m - s + 1) n + s (k - 1) < (s + 1)(m - s + 1)(n - e)` over any finite
field with `1, …, k - 1 ≠ 0`. -/
theorem isListDecodableNat_additiveFoldedRS {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {α : ι → F} {β : F} {m s k e : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m) (hk : 1 ≤ k)
    (hβ : β ≠ 0) (hchar : ∀ r : ℕ, 1 ≤ r → r < k → (r : F) ≠ 0)
    (hwin : Function.Injective fun q : ι × Fin m => α q.1 + (q.2.val : F) * β)
    (he : e ≤ Fintype.card ι)
    (ht : (m - s + 1) * Fintype.card ι + s * (k - 1) <
      (s + 1) * (m - s + 1) * (Fintype.card ι - e)) :
    IsListDecodableNat (additiveFoldedRS α β m k : Set (ι → Fin m → F))
      e (Fintype.card F ^ (s - 1)) := by
  classical
  intro y
  by_cases hex : ∃ c ∈ additiveFoldedRS α β m k, blockDist c y ≤ e
  · set n := Fintype.card ι
    set t := n - e
    set c_w := m - s + 1
    have hkt : k - 1 < c_w * t := by
      have hle : c_w * t ≤ c_w * n := Nat.mul_le_mul_left c_w (Nat.sub_le n e)
      have h1 : (s + 1) * c_w * t = c_w * t + s * (c_w * t) := by ring
      exact Nat.lt_of_mul_lt_mul_left (by omega : s * (k - 1) < s * (c_w * t))
    set D := c_w * t - (k - 1)
    have hDt : D + k - 1 ≤ c_w * t := by omega
    have hdim : c_w * n < (s + 1) * D + k - 1 := by
      have h1 : (s + 1) * (D + (k - 1)) = (s + 1) * c_w * t := by
        rw [show D + (k - 1) = c_w * t by omega, mul_assoc]
      have h3 : (s + 1) * D + (k - 1) + s * (k - 1) = (s + 1) * (D + (k - 1)) := by ring
      omega
    obtain ⟨A₀, A, hQ⟩ := exists_additiveLinearInterpolant α β y hsm hk hdim
    have hshift : ∀ p : Polynomial.degreeLT F k,
        blockDist (additiveFoldedRSEval α β m k p) y ≤ e →
        A₀ + ∑ j : Fin s, A j * p.val.comp (X + C ((j.val : F) * β)) = 0 ∧
          ∃ j : Fin s, A j ≠ 0 := fun p hdist => by
      have hsplit := blockDist_add_card_eq (additiveFoldedRSEval α β m k p) y
      refine hQ.shift_eq_zero hs1 hsm hwin (Polynomial.mem_degreeLT.mp p.property) ?_ hDt
      have hagree_t : t ≤ #{i : ι | additiveFoldedRSEval α β m k p i = y i} := by omega
      refine hagree_t.trans_eq (congrArg Finset.card (Finset.ext fun i => ?_))
      simp only [mem_filter, mem_univ, true_and, funext_iff, additiveFoldedRSEval_apply]
    obtain ⟨cwit, ⟨pwit, rfl⟩, hcwit_dist⟩ := hex
    obtain ⟨hpwit_eq, hAne⟩ := hshift pwit hcwit_dist
    rcases additiveShift_solutions_subspace_le hs1 hβ hchar A₀ hAne with hnone | ⟨p₀, U, hUdim, hU⟩
    · exact absurd hpwit_eq (hnone pwit)
    · have : Finite (Polynomial.degreeLT F k) :=
        Finite.of_equiv (Fin k → F) (Polynomial.degreeLTEquiv F k).symm.toEquiv
      have : Fintype U := Fintype.ofFinite U
      let S : Finset (ι → Fin m → F) :=
        (Finset.univ : Finset U).image fun u => additiveFoldedRSEval α β m k (p₀ + u.val)
      refine ⟨S, fun c ⟨p, hp⟩ hdist => ?_, ?_⟩
      · subst hp
        refine Finset.mem_image.mpr ⟨⟨p - p₀, (hU p).mpr (hshift p hdist).1⟩, mem_univ _, ?_⟩
        rw [add_sub_cancel]
      · calc #S ≤ Fintype.card U := Finset.card_image_le
          _ = Fintype.card F ^ Module.finrank F U := Module.card_eq_pow_finrank (K := F) (V := U)
          _ ≤ Fintype.card F ^ (s - 1) := Nat.pow_le_pow_right Fintype.card_pos hUdim
  · exact ⟨∅, fun c hc hdist => absurd ⟨c, hc, hdist⟩ hex, Nat.zero_le _⟩

private theorem zmod_natCast_ne_zero_of_lt {p k : ℕ} [Fact p.Prime] (hkp : k ≤ p) :
    ∀ r : ℕ, 1 ≤ r → r < k → (r : ZMod p) ≠ 0 := by
  intro r hr1 hrk h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact Nat.not_dvd_of_pos_of_lt hr1 (lt_of_lt_of_le hrk hkp) h0

private theorem zmod_consecutive_windows_injective {p n m : ℕ} (hnm : m * n ≤ p) :
    Function.Injective fun q : Fin n × Fin m =>
      ((m * q.1.val : ℕ) : ZMod p) + (q.2.val : ZMod p) * (1 : ZMod p) := by
  intro q₁ q₂ hq
  dsimp only at hq
  simp only [mul_one, ← Nat.cast_add] at hq
  have hlt1 : m * q₁.1.val + q₁.2.val < p := by
    have : m * (q₁.1.val + 1) ≤ m * n := Nat.mul_le_mul_left m q₁.1.isLt
    nlinarith [q₁.2.isLt]
  have hlt2 : m * q₂.1.val + q₂.2.val < p := by
    have : m * (q₂.1.val + 1) ≤ m * n := Nat.mul_le_mul_left m q₂.1.isLt
    nlinarith [q₂.2.isLt]
  have heq : m * q₁.1.val + q₁.2.val = m * q₂.1.val + q₂.2.val := by
    have hval := congrArg ZMod.val hq
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
  have hfst : q₁.1.val = q₂.1.val := by
    rcases lt_trichotomy q₁.1.val q₂.1.val with hlt | h | hgt
    · exfalso
      have : m * (q₁.1.val + 1) ≤ m * q₂.1.val := Nat.mul_le_mul_left m hlt
      nlinarith [q₁.2.isLt]
    · exact h
    · exfalso
      have : m * (q₂.1.val + 1) ≤ m * q₁.1.val := Nat.mul_le_mul_left m hgt
      nlinarith [q₂.2.isLt]
  have hsnd : q₁.2.val = q₂.2.val := by
    rw [hfst] at heq
    omega
  exact Prod.ext (Fin.ext hfst) (Fin.ext hsnd)

/-- **Prime-Field Capacity-Achieving List Decoding (`e / n ≤ 1 - R - 1 / a`, Zero Primitive Root):**
over `ZMod p` for every prime `p ≥ a² n` (`a ≥ 1`, `1 ≤ k ≤ a² n`), consecutive-window
`additiveFoldedRS` with folding `m = a²` and order `s = a` list-decodes every `e` satisfying
`a (a² e + k) ≤ (a - 1) a² n` with list size at most `p ^ (a - 1)` [GuruswamiWang2013]. -/
theorem isListDecodableNat_additiveFoldedRS_zmod_capacity {p n a k e : ℕ} [Fact p.Prime]
    (ha : 1 ≤ a) (hk : 1 ≤ k) (hkn : k ≤ a ^ 2 * n) (hp : a ^ 2 * n ≤ p)
    (he : a * (a ^ 2 * e + k) ≤ (a - 1) * a ^ 2 * n) :
    IsListDecodableNat
      (additiveFoldedRS (fun i : Fin n => ((a ^ 2 * i.val : ℕ) : ZMod p)) (1 : ZMod p) (a ^ 2) k :
        Set (Fin n → Fin (a ^ 2) → ZMod p))
      e (p ^ (a - 1)) := by
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have ha1 : a = 1 := by omega
    subst ha1
    simp only [one_pow, one_mul, tsub_self, zero_mul, Nat.le_zero] at he
    omega
  have hsm : a ≤ a ^ 2 := by nlinarith
  have hen : e ≤ n := by
    have h1 : a ^ 3 * e < a ^ 3 * n := by
      have h2 : a ^ 3 * e + a * k ≤ (a - 1) * a ^ 2 * n := by
        calc a ^ 3 * e + a * k = a * (a ^ 2 * e + k) := by ring
          _ ≤ (a - 1) * a ^ 2 * n := he
      have h3 : (a - 1) * a ^ 2 * n + a ^ 2 * n = a ^ 3 * n := by
        zify [ha]
        ring
      have h4 : 0 < a * k := Nat.mul_pos ha hk
      nlinarith
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left h1)
  have ht : (a ^ 2 - a + 1) * Fintype.card (Fin n) + a * (k - 1) <
      (a + 1) * (a ^ 2 - a + 1) * (Fintype.card (Fin n) - e) := by
    rw [Fintype.card_fin]
    have hhe : (a : ℤ) * ((a : ℤ) ^ 2 * (e : ℤ) + (k : ℤ)) ≤
        ((a : ℤ) - 1) * (a : ℤ) ^ 2 * (n : ℤ) := by
      zify [ha] at he
      exact he
    zify [ha, hk, hsm, hen]
    have hident :
        (a : ℤ) ^ 3 *
          (((a : ℤ) + 1) * ((a : ℤ) ^ 2 - (a : ℤ) + 1) * ((n : ℤ) - (e : ℤ)) -
            (((a : ℤ) ^ 2 - (a : ℤ) + 1) * (n : ℤ) + (a : ℤ) * ((k : ℤ) - 1))) =
        ((a : ℤ) + 1) * ((a : ℤ) ^ 2 - (a : ℤ) + 1) *
          (((a : ℤ) - 1) * (a : ℤ) ^ 2 * (n : ℤ) - (a : ℤ) * ((a : ℤ) ^ 2 * (e : ℤ) + (k : ℤ))) +
        (a : ℤ) ^ 2 * ((a : ℤ) ^ 2 - (a : ℤ) + 1) * (n : ℤ) +
        (a : ℤ) * (k : ℤ) + (a : ℤ) ^ 4 := by
      ring
    have hc_pos : (0 : ℤ) < (a : ℤ) ^ 2 - (a : ℤ) + 1 := by nlinarith
    have ha3_pos : (0 : ℤ) < (a : ℤ) ^ 3 := by positivity
    have hterm1 : 0 ≤ ((a : ℤ) + 1) * ((a : ℤ) ^ 2 - (a : ℤ) + 1) *
        (((a : ℤ) - 1) * (a : ℤ) ^ 2 * (n : ℤ) -
          (a : ℤ) * ((a : ℤ) ^ 2 * (e : ℤ) + (k : ℤ))) := by
      have : 0 ≤ ((a : ℤ) - 1) * (a : ℤ) ^ 2 * (n : ℤ) -
          (a : ℤ) * ((a : ℤ) ^ 2 * (e : ℤ) + (k : ℤ)) := sub_nonneg.mpr hhe
      nlinarith
    have hterm2 : 0 ≤ (a : ℤ) ^ 2 * ((a : ℤ) ^ 2 - (a : ℤ) + 1) * (n : ℤ) := by nlinarith
    have hterm3 : 0 < (a : ℤ) * (k : ℤ) + (a : ℤ) ^ 4 := by nlinarith
    nlinarith
  have hmain := isListDecodableNat_additiveFoldedRS
    (F := ZMod p) (ι := Fin n)
    (α := fun i : Fin n => ((a ^ 2 * i.val : ℕ) : ZMod p))
    (β := (1 : ZMod p)) (m := a ^ 2) (s := a) (k := k) (e := e)
    ha hsm hk one_ne_zero (zmod_natCast_ne_zero_of_lt (hkn.trans hp))
    (zmod_consecutive_windows_injective hp) (by rwa [Fintype.card_fin]) ht
  simpa only [ZMod.card] using hmain

section PrimeSeventyNine

local instance : Fact (Nat.Prime 79) := ⟨by decide⟩

/-- Explicit `𝔽_{79}` witness (`n = 5, m = 15, k = 31, s = 3, e = 2`) with `k > m`, exact minimum
distance `d = 5 - 30 / 15 = 3`, and list size `79 ^ 2 < 79 ^ 31 = |C|` strictly beating both the
rate Johnson bound (`15 (5 - 2)² = 135 < 155 = 31 · 5`) and the distance Johnson bound
(`(5 - 2)² = 9 < 10 = 5 (5 - 3)`). -/
theorem additiveFoldedRS_f79_strictly_beats_johnson :
    15 * (5 - 2) ^ 2 < 31 * 5 ∧
    (5 - 2) ^ 2 < 5 * (5 - (5 - (31 - 1) / 15)) ∧
    79 ^ 2 < 79 ^ 31 ∧
    IsListDecodableNat
      (additiveFoldedRS (fun i : Fin 5 => ((15 * i.val : ℕ) : ZMod 79)) (1 : ZMod 79) 15 31 :
        Set (Fin 5 → Fin 15 → ZMod 79))
      2 (79 ^ 2) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hmain := isListDecodableNat_additiveFoldedRS
    (F := ZMod 79) (ι := Fin 5)
    (α := fun i : Fin 5 => ((15 * i.val : ℕ) : ZMod 79))
    (β := (1 : ZMod 79)) (m := 15) (s := 3) (k := 31) (e := 2)
    (by decide) (by decide) (by decide) one_ne_zero
    (zmod_natCast_ne_zero_of_lt (by decide))
    (zmod_consecutive_windows_injective (by decide))
    (by decide) (by decide)
  simpa only [ZMod.card] using hmain

end PrimeSeventyNine

/-! ### 3. Forward-Difference Casorati Wronskians -/

/-- Forward-difference Casorati Wronskian `det_{a, b < d} g_b(X + a β)`. -/
@[expose] noncomputable def diffWronskian {F : Type*} [Field F] (β : F) {d : ℕ}
    (g : Fin d → F[X]) : F[X] :=
  (Matrix.of fun a b : Fin d =>
    (g b).comp (Polynomial.X + Polynomial.C ((a.val : F) * β))).det

private noncomputable def fwdDiff {F : Type*} [Field F] (β : F) (f : F[X]) : F[X] :=
  f.comp (X + C β) - f

private theorem fwdDiff_zero {F : Type*} [Field F] (β : F) : fwdDiff β (0 : F[X]) = 0 := by
  simp only [fwdDiff, Polynomial.zero_comp, sub_self]

private theorem fwdDiff_add {F : Type*} [Field F] (β : F) (f g : F[X]) :
    fwdDiff β (f + g) = fwdDiff β f + fwdDiff β g := by
  dsimp only [fwdDiff]
  rw [Polynomial.add_comp]
  ring

private theorem fwdDiff_C_mul {F : Type*} [Field F] (β : F) (c : F) (f : F[X]) :
    fwdDiff β (C c * f) = C c * fwdDiff β f := by
  dsimp only [fwdDiff]
  rw [Polynomial.mul_comp, Polynomial.C_comp]
  ring

private theorem fwdDiff_sum {F ι : Type*} [Field F] (β : F) (s : Finset ι) (f : ι → F[X]) :
    fwdDiff β (∑ i ∈ s, f i) = ∑ i ∈ s, fwdDiff β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, fwdDiff_zero]
  | insert a s ha ih => rw [sum_insert ha, fwdDiff_add, ih, sum_insert ha]

private theorem fwdDiff_degree_lt {F : Type*} [Field F] (β : F) {f : F[X]} {n : ℕ}
    (hf : f.degree < ((n + 1 : ℕ) : WithBot ℕ)) :
    (fwdDiff β f).degree < (n : WithBot ℕ) := by
  have hsum : f = ∑ d ∈ Finset.range (n + 1), C (f.coeff d) * X ^ d := by
    by_cases hf0 : f = 0
    · simp only [hf0, Polynomial.coeff_zero, map_zero, zero_mul, sum_const_zero]
    · exact Polynomial.as_sum_range_C_mul_X_pow' f
        ((Polynomial.natDegree_lt_iff_degree_lt hf0).mpr hf)
  rw [hsum, fwdDiff_sum]
  refine (Polynomial.degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun d hd => ?_)
  have hdn : d ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hd)
  rw [fwdDiff_C_mul, ← Polynomial.smul_eq_C_mul]
  refine (Polynomial.degree_smul_le _ _).trans_lt ?_
  dsimp only [fwdDiff]
  rw [Polynomial.pow_comp, Polynomial.X_comp, add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
  nat_degree

private theorem fwdDiff_iter_degree_lt {F : Type*} [Field F] (β : F) {f : F[X]} {k : ℕ}
    (hf : f.degree < (k : WithBot ℕ)) :
    ∀ a : ℕ, ((fwdDiff β)^[a] f).degree < ((k - a : ℕ) : WithBot ℕ)
  | 0 => by simpa only [Function.iterate_zero, id_eq, Nat.sub_zero] using hf
  | a + 1 => by
      have ih := fwdDiff_iter_degree_lt β hf a
      rw [Function.iterate_succ_apply']
      cases hka : k - a with
      | zero =>
          rw [hka] at ih
          have h0 : (fwdDiff β)^[a] f = 0 := by
            by_contra hne
            have h := (Polynomial.natDegree_lt_iff_degree_lt hne).mpr ih
            omega
          rw [h0, fwdDiff_zero, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
      | succ n =>
          rw [hka] at ih
          have hsub : k - (a + 1) = n := by omega
          rw [hsub]
          exact fwdDiff_degree_lt β ih

private theorem comp_X_add_C_natMul_eq_sum_fwdDiff {F : Type*} [Field F] (β : F) (f : F[X]) :
    ∀ a : ℕ, f.comp (X + C ((a : F) * β)) =
      ∑ r ∈ Finset.range (a + 1), ((a.choose r : ℕ) : F[X]) * (fwdDiff β)^[r] f
  | 0 => by
      simp only [Nat.cast_zero, zero_mul, map_zero, add_zero, Polynomial.comp_X, Nat.zero_add,
        range_one, sum_singleton, Nat.choose_self, Nat.cast_one, Function.iterate_zero, id_eq,
        one_mul]
  | a + 1 => by
      have hstep : f.comp (X + C (((a + 1 : ℕ) : F) * β)) =
          (f.comp (X + C ((a : F) * β))).comp (X + C β) := by
        rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
          add_assoc, ← map_add]
        have harg : (((a + 1 : ℕ) : F) * β) = β + (a : F) * β := by
          simp only [Nat.cast_add, Nat.cast_one]
          ring
        rw [harg]
      rw [hstep, comp_X_add_C_natMul_eq_sum_fwdDiff β f a, Polynomial.sum_comp]
      have hcomp_term : ∀ r ∈ Finset.range (a + 1),
          (((a.choose r : ℕ) : F[X]) * (fwdDiff β)^[r] f).comp (X + C β) =
            ((a.choose r : ℕ) : F[X]) * (fwdDiff β)^[r] f +
              ((a.choose r : ℕ) : F[X]) * (fwdDiff β)^[r + 1] f := by
        intro r _
        rw [Polynomial.mul_comp, Polynomial.natCast_comp, Function.iterate_succ_apply']
        dsimp only [fwdDiff]
        ring
      rw [Finset.sum_congr rfl hcomp_term, Finset.sum_add_distrib]
      have h1 : ∑ r ∈ Finset.range (a + 1), ((a.choose r : ℕ) : F[X]) * (fwdDiff β)^[r] f =
          (∑ r ∈ Finset.range a, ((a.choose (r + 1) : ℕ) : F[X]) * (fwdDiff β)^[r + 1] f) +
            ((a.choose 0 : ℕ) : F[X]) * (fwdDiff β)^[0] f :=
        Finset.sum_range_succ' _ a
      have h2 : ∑ r ∈ Finset.range (a + 1), ((a.choose r : ℕ) : F[X]) * (fwdDiff β)^[r + 1] f =
          (∑ r ∈ Finset.range a, ((a.choose r : ℕ) : F[X]) * (fwdDiff β)^[r + 1] f) +
            ((a.choose a : ℕ) : F[X]) * (fwdDiff β)^[a + 1] f :=
        Finset.sum_range_succ _ a
      rw [h1, h2]
      have hrhs :
          ∑ r ∈ Finset.range (a + 2), (((a + 1).choose r : ℕ) : F[X]) * (fwdDiff β)^[r] f =
          ((∑ r ∈ Finset.range a,
              (((a + 1).choose (r + 1) : ℕ) : F[X]) * (fwdDiff β)^[r + 1] f) +
            (((a + 1).choose (a + 1) : ℕ) : F[X]) * (fwdDiff β)^[a + 1] f) +
            (((a + 1).choose 0 : ℕ) : F[X]) * (fwdDiff β)^[0] f := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
      rw [hrhs, Nat.choose_zero_right, Nat.choose_zero_right, Nat.choose_self, Nat.choose_self]
      have hmid :
          (∑ r ∈ Finset.range a, ((a.choose (r + 1) : ℕ) : F[X]) * (fwdDiff β)^[r + 1] f) +
            ∑ r ∈ Finset.range a, ((a.choose r : ℕ) : F[X]) * (fwdDiff β)^[r + 1] f =
          ∑ r ∈ Finset.range a, (((a + 1).choose (r + 1) : ℕ) : F[X]) * (fwdDiff β)^[r + 1] f := by
        sum_ring [Nat.choose_succ_succ, Nat.cast_add]
      rw [← hmid]
      ring

private theorem diffWronskian_eq_fwdDiff_det {F : Type*} [Field F] (β : F) {d : ℕ}
    (g : Fin d → F[X]) :
    diffWronskian β g =
      (Matrix.of fun a b : Fin d => (fwdDiff β)^[a.val] (g b)).det := by
  let L : Matrix (Fin d) (Fin d) F[X] :=
    Matrix.of fun a r : Fin d => ((a.val.choose r.val : ℕ) : F[X])
  let D : Matrix (Fin d) (Fin d) F[X] :=
    Matrix.of fun a b : Fin d => (fwdDiff β)^[a.val] (g b)
  let M : Matrix (Fin d) (Fin d) F[X] :=
    Matrix.of fun a b : Fin d => (g b).comp (X + C ((a.val : F) * β))
  have hLD : L * D = M := by
    refine Matrix.ext fun a b => ?_
    dsimp only [L, D, M, Matrix.mul_apply, Matrix.of_apply]
    rw [comp_X_add_C_natMul_eq_sum_fwdDiff]
    rw [Fin.sum_univ_eq_sum_range
      (fun r : ℕ => ((a.val.choose r : ℕ) : F[X]) * (fwdDiff β)^[r] (g b)) d]
    symm
    refine Finset.sum_subset
      (s₁ := Finset.range (a.val + 1)) (s₂ := Finset.range d)
      (f := fun r : ℕ => ((a.val.choose r : ℕ) : F[X]) * (fwdDiff β)^[r] (g b))
      (Finset.range_mono (Nat.succ_le_of_lt a.isLt)) ?_
    intro r _ hr
    have hgt : a.val < r := by
      rw [mem_range] at hr
      omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro a r har
    have hlt : a.val < r.val := har
    dsimp only [L, Matrix.of_apply]
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun a _ => ?_
    dsimp only [L, Matrix.of_apply]
    rw [Nat.choose_self, Nat.cast_one]
  change M.det = D.det
  rw [← hLD, Matrix.det_mul, hL_det, one_mul]

/-- Degree drop bound `d (k - 1) - d (d - 1) / 2` for `diffWronskian β g`. -/
theorem diffWronskian_natDegree_le {F : Type*} [Field F] (β : F) {d k : ℕ}
    (hk : 1 ≤ k) {g : Fin d → F[X]} (hg : ∀ b : Fin d, (g b).degree < (k : WithBot ℕ)) :
    (diffWronskian β g).natDegree ≤ d * (k - 1) - d * (d - 1) / 2 := by
  classical
  rw [diffWronskian_eq_fwdDiff_det]
  let D : Matrix (Fin d) (Fin d) F[X] :=
    Matrix.of fun a b : Fin d => (fwdDiff β)^[a.val] (g b)
  by_cases hdk : d ≤ k
  · change D.det.natDegree ≤ d * (k - 1) - d * (d - 1) / 2
    rw [Matrix.det_apply]
    have _ (a b : Fin d) : (D a b).natDegree ≤ k - 1 - a.val := by
      have := fwdDiff_iter_degree_lt β (hg b) a.val
      nat_degree [D, Matrix.of_apply]
    nat_degree
    rw [Equiv.sum_comp _ (fun a : Fin d => k - 1 - a.val)]
    have hsum_add :
        (∑ a : Fin d, (k - 1 - a.val)) + ∑ a : Fin d, a.val = d * (k - 1) := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ a : Fin d, k - 1 - a.val + a.val = k - 1 := fun a =>
        Nat.sub_add_cancel (by omega)
      simp only [hterm, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hsum_id : ∑ a : Fin d, a.val = d * (d - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]
    omega
  · have hkd : k < d := by omega
    have hrow0 : D ⟨k, hkd⟩ = 0 := by
      funext b
      have hdeg := fwdDiff_iter_degree_lt β (hg b) k
      rw [Nat.sub_self] at hdeg
      by_contra hne
      have hlt := (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hdeg
      omega
    have hdet0 : D.det = 0 := Matrix.det_eq_zero_of_row_eq_zero ⟨k, hkd⟩ (congrFun hrow0)
    rw [hdet0, Polynomial.natDegree_zero]
    exact Nat.zero_le _

/-- Nonvanishing of `diffWronskian β g` for linearly independent degree-`< k` polynomials when
`β ≠ 0` and `1, …, k - 1 ≠ 0` in `F`. -/
theorem diffWronskian_ne_zero {F : Type*} [Field F] {β : F} {d k : ℕ}
    (hβ : β ≠ 0) (hchar : ∀ r : ℕ, 1 ≤ r → r < k → (r : F) ≠ 0)
    {g : Fin d → F[X]} (hg : ∀ b : Fin d, (g b).degree < (k : WithBot ℕ))
    (hlin : LinearIndependent F g) :
    diffWronskian β g ≠ 0 := by
  classical
  intro hdet0
  by_cases hd0 : d = 0
  · subst hd0
    unfold diffWronskian at hdet0
    rw [Matrix.det_fin_zero] at hdet0
    exact one_ne_zero hdet0
  · have hd1 : 1 ≤ d := by omega
    let M : Matrix (Fin d) (Fin d) F[X] :=
      Matrix.of fun a b : Fin d => (g b).comp (X + C ((a.val : F) * β))
    obtain ⟨A, hA_ne, hAM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
    have hAne : ∃ j : Fin d, A j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hA_ne (funext hall)
    rcases additiveShift_solutions_subspace_le hd1 hβ hchar 0 hAne with hnone | ⟨p₀, U, hUdim, hU⟩
    · refine hnone 0 ?_
      simp only [Submodule.coe_zero, Polynomial.zero_comp, mul_zero, sum_const_zero, add_zero]
    · have hp₀_mem : p₀ ∈ U := by
        have h0U : (0 : Polynomial.degreeLT F k) - p₀ ∈ U := by
          rw [hU]
          simp only [Submodule.coe_zero, Polynomial.zero_comp, mul_zero, sum_const_zero, add_zero]
        simpa only [zero_sub, Submodule.neg_mem_iff] using h0U
      let gU : Fin d → U := fun b =>
        ⟨⟨g b, Polynomial.mem_degreeLT.mpr (hg b)⟩, by
          have hsubU : (⟨g b, Polynomial.mem_degreeLT.mpr (hg b)⟩ : Polynomial.degreeLT F k) -
              p₀ ∈ U := by
            rw [hU, zero_add]
            have hb := congrFun hAM b
            simpa only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Pi.zero_apply] using hb
          simpa only [sub_add_cancel] using U.add_mem hsubU hp₀_mem⟩
      have hlinU : LinearIndependent F gU := by
        have hcomp : g = (Polynomial.degreeLT F k).subtype ∘ U.subtype ∘ gU := funext fun _ => rfl
        rw [hcomp] at hlin
        exact hlin.of_comp ((Polynomial.degreeLT F k).subtype.comp U.subtype)
      have hcard_le : Fintype.card (Fin d) ≤ Module.finrank F U := hlinU.fintype_card_le_finrank
      rw [Fintype.card_fin] at hcard_le
      omega

/-- Unit-exact `k = p + 1` Artin–Schreier sharpness witness: `1` and `X^p - X` are linearly
independent of degree `< p + 1` over `ZMod p`, yet their forward-difference Wronskian vanishes. -/
theorem diffWronskian_artinSchreier_eq_zero (p : ℕ) [Fact p.Prime] :
    LinearIndependent (ZMod p) (fun b : Fin 2 =>
      if b.val = 0 then (1 : (ZMod p)[X]) else Polynomial.X ^ p - Polynomial.X) ∧
    diffWronskian (1 : ZMod p) (fun b : Fin 2 =>
      if b.val = 0 then (1 : (ZMod p)[X]) else Polynomial.X ^ p - Polynomial.X) = 0 := by
  have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Polynomial.smul_eq_C_mul] at hc
    have hc0 : c 0 = 0 := by
      have h0 := congrArg (fun f : (ZMod p)[X] => f.coeff 0) hc
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_zero,
        Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_zero,
        Polynomial.coeff_zero, mul_one] at h0
      have hp0 : p ≠ 0 := by omega
      simp only [hp0.symm, ↓reduceIte, sub_self, mul_zero, add_zero] at h0
      exact h0
    have hc1 : c 1 = 0 := by
      have hp := congrArg (fun f : (ZMod p)[X] => f.coeff p) hc
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_one,
        Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_zero] at hp
      have hp0 : p ≠ 0 := by omega
      have hp1 : p ≠ 1 := by omega
      simp only [hp0, ↓reduceIte, mul_zero, zero_add, hp1, sub_zero, mul_one] at hp
      exact hp
    intro b
    fin_cases b
    · exact hc0
    · exact hc1
  · unfold diffWronskian
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, Nat.cast_zero,
      Nat.cast_one, zero_mul, one_mul, map_zero, add_zero, Polynomial.one_comp, Polynomial.comp_X]
    rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, map_one,
      add_pow_char (X : (ZMod p)[X]) 1 p, one_pow]
    ring

end Cslib.Code.AlgebraicList
