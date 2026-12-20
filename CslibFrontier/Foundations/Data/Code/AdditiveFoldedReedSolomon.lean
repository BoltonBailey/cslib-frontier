/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import CslibFrontier.Foundations.Algebra.Polynomial.BinomialBasis
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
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
  refine ⟨fun h y => ?_, fun h y => ⟨{c ∈ C | blockDist c y ≤ e},
    fun _ hc hd => mem_filter.mpr ⟨Finset.mem_coe.mp hc, hd⟩, h y⟩⟩
  obtain ⟨S, hsub, hcard⟩ := h y
  exact (Finset.card_le_card fun c hc =>
    hsub c (Finset.mem_coe.mpr (mem_filter.mp hc).1) (mem_filter.mp hc).2).trans hcard

private theorem blockDist_add_card_eq {ι α : Type*} [Fintype ι] [DecidableEq α] (x y : ι → α) :
    blockDist x y + #{i : ι | x i = y i} = Fintype.card ι := by
  simpa only [blockDist, ne_eq, Decidable.not_not, card_univ] using
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (p := fun i => x i ≠ y i)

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

@[local simp] private theorem additiveFoldedRSEval_apply {F ι : Type*} [Field F] (α : ι → F)
    (β : F) (m k : ℕ) (p : Polynomial.degreeLT F k) (i : ι) (j : Fin m) :
    additiveFoldedRSEval α β m k p i j = p.val.eval (α i + (j.val : F) * β) :=
  rfl

private theorem additiveFoldedRSEval_injective {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} {β : F} {m k : ℕ} (hkn : k ≤ Fintype.card ι * m)
    (hwin : Function.Injective fun p : ι × Fin m => α p.1 + (p.2.val : F) * β) :
    Function.Injective (additiveFoldedRSEval α β m k) := by
  rw [injective_iff_map_eq_zero]
  refine fun p hp0 => Subtype.ext <| by_contra fun hp => hp <|
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p.val hwin
      (fun q => congrFun (congrFun hp0 q.1) q.2)
      (((Polynomial.natDegree_lt_iff_degree_lt hp).mpr
        (Polynomial.mem_degreeLT.mp p.property)).trans_le
        (by simpa [Fintype.card_prod, Fintype.card_fin] using hkn))

private theorem finrank_degreeLT {F : Type*} [Field F] (k : ℕ) :
    Module.finrank F (Polynomial.degreeLT F k) = k := by
  rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis F k), Fintype.card_fin]

/-- Exact dimension `k` of `additiveFoldedRS α β m k` on disjoint arithmetic windows. -/
theorem finrank_additiveFoldedRS {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} {β : F} {m k : ℕ} (hkn : k ≤ Fintype.card ι * m)
    (hwin : Function.Injective fun p : ι × Fin m => α p.1 + (p.2.val : F) * β) :
    Module.finrank F (additiveFoldedRS α β m k) = k := by
  rw [additiveFoldedRS,
    ← (LinearEquiv.ofInjective _ (additiveFoldedRSEval_injective hkn hwin)).finrank_eq,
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
  have hp_ne : (p₁ - p₂).val ≠ 0 := fun h0 =>
    hne (congrArg _ (sub_eq_zero.mp (Subtype.ext h0)))
  set Z : Finset ι := {i : ι | additiveFoldedRSEval α β m k p₁ i =
    additiveFoldedRSEval α β m k p₂ i}
  have hsplit : blockDist (additiveFoldedRSEval α β m k p₁)
      (additiveFoldedRSEval α β m k p₂) + #Z = Fintype.card ι :=
    blockDist_add_card_eq _ _
  let S : Finset F :=
    (Z ×ˢ (Finset.univ : Finset (Fin m))).image fun q => α q.1 + (q.2.val : F) * β
  have hScard : #S = #Z * m := by
    rw [Finset.card_image_of_injective _ hwin, card_product, card_univ, Fintype.card_fin]
  have hZm_le : #Z * m ≤ k - 1 := by
    by_contra hgt
    refine hp_ne <| Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (p₁ - p₂).val S
      (fun x hx => ?_)
      (((Polynomial.natDegree_lt_iff_degree_lt hp_ne).mpr
        (Polynomial.mem_degreeLT.mp (p₁ - p₂).property)).trans_le (by omega))
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hx
    have heq := congrFun (mem_filter.mp (mem_product.mp hij).1).2 j
    simpa [sub_eq_zero] using heq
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
  simp only [mem_filter, mem_sdiff, mem_univ, true_and, Pi.zero_apply, ne_eq, funext_iff,
    additiveFoldedRSEval_apply, hp, Polynomial.eval_prod, Finset.prod_eq_zero_iff,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  refine ⟨fun hne hiZ => hne fun j => ⟨i, hiZ, j, rfl⟩, fun hiZ heq => ?_⟩
  obtain ⟨i', hi'Z, j', hsub0⟩ := heq ⟨0, hm⟩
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
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by
    rw [hm0, mul_zero] at hkn
    omega
  set q : ℕ := (k - 1) / m
  have hqm : q * m ≤ k - 1 := Nat.div_mul_le_self (k - 1) m
  have hq_le : q ≤ Fintype.card ι :=
    le_of_lt (Nat.lt_of_mul_lt_mul_right (by omega : q * m < Fintype.card ι * m))
  obtain ⟨Z, -, hZcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := q)
    (by simpa using hq_le)
  let P : F[X] := ∏ i ∈ Z, ∏ j : Fin m, (X - C (α i + (j.val : F) * β))
  have hP_ne : P ≠ 0 := (Polynomial.monic_prod_of_monic _ _ fun _ _ =>
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _).ne_zero
  have hP_natDeg : P.natDegree = q * m := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ =>
      Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    have hinner (i : ι) : (∏ j : Fin m, (X - C (α i + (j.val : F) * β))).natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]
    rw [Finset.sum_congr rfl fun i _ => hinner i, sum_const, hZcard, smul_eq_mul]
  let p : Polynomial.degreeLT F k := ⟨P, Polynomial.mem_degreeLT.mpr (by nat_degree)⟩
  refine ⟨additiveFoldedRSEval α β m k p, ⟨p, rfl⟩, fun h0 => hP_ne (congrArg Subtype.val
    (additiveFoldedRSEval_injective hkn hwin (h0.trans (map_zero _).symm))), ?_⟩
  rw [blockDist, support_additiveFoldedRSEval_prod hm hwin Z p rfl, Finset.card_sdiff,
    Finset.inter_univ, card_univ, hZcard]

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
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt <| by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, mul_comm,
      Module.finrank_prod, finrank_degreeLT, Module.finrank_pi_fintype]
    simp only [finrank_degreeLT, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have : s * D + D = (s + 1) * D := by ring
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨v.1.val, fun j => (v.2 j).val, ?_, Polynomial.mem_degreeLT.mp v.1.property,
    fun j => Polynomial.mem_degreeLT.mp (v.2 j).property, fun i r hr => ?_⟩
  · refine or_iff_not_imp_left.mpr fun h0 => by_contra fun hall => ?_
    push Not at hall
    exact hv_ne (Prod.ext (Subtype.ext (not_not.mp h0)) (funext fun j => Subtype.ext (hall j)))
  · simpa only [Φ, additiveInterpolantEvalMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      using congrFun (LinearMap.mem_ker.mp hv_ker) (i, ⟨r, by omega⟩)

private theorem AdditiveLinearInterpolant.degree_shift_lt {F ι : Type*} [Field F]
    {α : ι → F} {β : F} {m s k D : ℕ} {y : ι → Fin m → F} {A₀ : F[X]} {A : Fin s → F[X]}
    (hQ : AdditiveLinearInterpolant α β y s k D A₀ A)
    {p : F[X]} (hp : p.degree < (k : WithBot ℕ)) :
    (A₀ + ∑ j : Fin s, A j * p.comp (X + C ((j.val : F) * β))).degree <
      ((D + k - 1 : ℕ) : WithBot ℕ) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simpa [fun j => Polynomial.degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp (hQ.degree_A_lt j))]
      using hQ.degree_A₀_lt
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa [Polynomial.degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp hp)] using hQ.degree_A₀_lt
  have _ := hQ.degree_A₀_lt
  have _ := hQ.degree_A_lt
  nat_degree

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
  let I : Finset ι := {i : ι | ∀ j : Fin m, p.eval (α i + (j.val : F) * β) = y i j}
  let emb : ι × Fin (m - s + 1) → F := fun q => α q.1 + (q.2.val : F) * β
  have hemb_inj : Function.Injective emb := fun q₁ q₂ hq => by
    have hpair := hwin (a₁ := (q₁.1, ⟨q₁.2.val, by omega⟩))
      (a₂ := (q₂.1, ⟨q₂.2.val, by omega⟩)) hq
    exact Prod.ext (congrArg (Prod.fst (α := ι) (β := Fin m)) hpair)
      (Fin.ext (congrArg (fun x : ι × Fin m => x.2.val) hpair))
  have hScard : D + k - 1 ≤ #((I ×ˢ (Finset.univ : Finset (Fin (m - s + 1)))).image emb) := by
    rw [Finset.card_image_of_injective _ hemb_inj, card_product, card_univ, Fintype.card_fin,
      mul_comm]
    exact ht.trans (Nat.mul_le_mul_left _ hagree)
  have hR0 : R = 0 := by_contra fun hRne => hRne <|
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R _ (fun x hx => by
      obtain ⟨⟨i, r⟩, hir, rfl⟩ := Finset.mem_image.mp hx
      have hi_agree := (mem_filter.mp (mem_product.mp hir).1).2
      have hr : r.val + s ≤ m := by omega
      simp only [R, emb, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C]
      convert hQ.eval_subwindow_eq_zero i r.val hr using 3 with j
      rw [show α i + (r.val : F) * β + (j.val : F) * β =
          α i + ((⟨r.val + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt r.val) hr⟩ :
            Fin m).val : F) * β by simp only [Nat.cast_add, add_mul, add_assoc], hi_agree])
      (((Polynomial.natDegree_lt_iff_degree_lt hRne).mpr (hQ.degree_shift_lt hp)).trans_le hScard)
  refine ⟨hR0, hQ.not_all_zero.elim (fun hA₀ => by_contra fun hall => ?_) id⟩
  push Not at hall
  exact hA₀ (by simpa [R, hall] using hR0)

/-! #### Hasse-derivative and binomial-basis helpers for additive-shift subspace pinning -/

private theorem natCast_injective_fin {F : Type*} [Field F] {k : ℕ}
    (hchar : ∀ r : ℕ, 1 ≤ r → r < k → (r : F) ≠ 0) :
    Function.Injective (fun i : Fin k => (i.val : F)) := by
  intro i j hij
  by_contra hne
  have hsub {a b : Fin k} (hab : a.val < b.val) (heq : (a.val : F) = b.val) : False :=
    hchar (b.val - a.val) (by omega) (by omega) (by rw [Nat.cast_sub hab.le, heq, sub_self])
  exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
    (fun h => hsub h hij) (fun h => hsub h hij.symm)

private theorem natCast_factorial_ne_zero {F : Type*} [Field F] {k : ℕ}
    (hchar : ∀ r : ℕ, 1 ≤ r → r < k → (r : F) ≠ 0) :
    ∀ {u : ℕ}, u < k → ((u.factorial : ℕ) : F) ≠ 0
  | 0, _ => by simp
  | u + 1, hu => by
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact mul_ne_zero (hchar (u + 1) (by omega) hu) (natCast_factorial_ne_zero hchar (by omega))

private theorem comp_X_add_C_eq_sum_hasseDeriv {F : Type*} [Field F] {k : ℕ} {p : F[X]}
    (hp : p.degree < (k : WithBot ℕ)) (c : F) :
    p.comp (X + C c) = ∑ u ∈ Finset.range k, C (c ^ u) * Polynomial.hasseDeriv u p := by
  by_cases hp0 : p = 0
  · simp [hp0]
  have hpk : p.natDegree < k := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
  ext n
  rw [← Polynomial.taylor_apply, Polynomial.taylor_coeff, Polynomial.finsetSum_coeff,
    Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_hasseDeriv_le p n).trans_lt
      ((Nat.sub_le _ _).trans_lt hpk))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff,
    add_comm u n, Nat.choose_symm_add]
  ring

private theorem additiveShift_eq_sum_hasseDeriv {F : Type*} [Field F] {β : F} {s k : ℕ}
    (A : Fin s → F[X]) (p : Polynomial.degreeLT F k) :
    ∑ j : Fin s, A j * p.val.comp (X + C ((j.val : F) * β)) =
      ∑ u ∈ Finset.range k,
        (∑ j : Fin s, C (((j.val : F) * β) ^ u) * A j) * Polynomial.hasseDeriv u p.val := by
  sum_ring [comp_X_add_C_eq_sum_hasseDeriv (Polynomial.mem_degreeLT.mp p.property)]

open scoped Classical in
private theorem exists_hasseCoeff_natDegree_eq_sup {F : Type*} [Field F] {β : F} {s k : ℕ}
    (hle_sk : s ≤ k) (hβ : β ≠ 0) (hchar : ∀ r : ℕ, 1 ≤ r → r < k → (r : F) ≠ 0)
    {A : Fin s → F[X]} (hAne : ∃ j : Fin s, A j ≠ 0) :
    let B : ℕ → F[X] := fun u => ∑ j : Fin s, C (((j.val : F) * β) ^ u) * A j
    let M : ℕ := ({j : Fin s | A j ≠ 0} : Finset (Fin s)).sup fun j => (A j).natDegree
    (∀ u : ℕ, (B u).natDegree ≤ M) ∧ ∃ u₁ : Fin s, B u₁.val ≠ 0 ∧ (B u₁.val).natDegree = M := by
  intro B M
  have hA_deg_le (j : Fin s) : (A j).natDegree ≤ M := by
    by_cases hj : A j = 0
    · simp [hj]
    · exact Finset.le_sup (f := fun j => (A j).natDegree) (mem_filter.mpr ⟨mem_univ j, hj⟩)
  have hB_deg_le (u : ℕ) : (B u).natDegree ≤ M := by nat_degree
  refine ⟨hB_deg_le, ?_⟩
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_mem_eq_sup _
    (hAne.imp fun j hj => mem_filter.mpr ⟨mem_univ j, hj⟩) (fun j => (A j).natDegree)
  let v : Fin s → F := fun j => (A j).coeff M
  have hv_ne : v ≠ 0 := fun hv0 =>
    (Polynomial.leadingCoeff_ne_zero.mpr (mem_filter.mp hj₀).2)
      (by simpa only [v, M, hmax, Polynomial.leadingCoeff, Pi.zero_apply] using congrFun hv0 j₀)
  let V : Matrix (Fin s) (Fin s) F := Matrix.vandermonde fun j : Fin s => (j.val : F)
  have hV_det : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr fun i j hij =>
    Fin.ext (congrArg (Fin.val (n := k)) (natCast_injective_fin (k := k) hchar
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij))
  obtain ⟨u₁, hu₁⟩ := Function.ne_iff.mp fun h0 =>
    hV_det (Matrix.det_transpose V ▸ Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, h0⟩)
  have hBu1_coeff : (B u₁.val).coeff M = β ^ u₁.val * Matrix.mulVec V.transpose v u₁ := by
    sum_ring [B, V, v, Matrix.mulVec, dotProduct, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, mul_pow, Matrix.transpose_apply, Matrix.vandermonde_apply]
  have hBu1_coeff_ne : (B u₁.val).coeff M ≠ 0 :=
    hBu1_coeff ▸ mul_ne_zero (pow_ne_zero _ hβ) hu₁
  exact ⟨u₁, fun h0 => hBu1_coeff_ne (by simp [h0]),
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
  let Q_diag : F[X] := ∑ u ∈ S_top, C (B u).leadingCoeff * Polynomial.binomPoly F u
  have hQ_eval (d : ℕ) : Q_diag.eval (d : F) =
      ∑ u ∈ S_top, (B u).leadingCoeff * ((d.choose u : ℕ) : F) := by
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have := hS_top_lt_s u hu
    rw [Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_binomPoly_natCast fun r hr0 hru => hchar r hr0 (by omega)]
  have hQ_coeff : Q_diag.coeff u₀ ≠ 0 := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single u₀]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_binomPoly_self]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hS_top_nz u₀ hu₀_mem))
        (inv_ne_zero (natCast_factorial_ne_zero hchar (by omega)))
    · intro u hu hne
      have hlt : (C (B u).leadingCoeff * Polynomial.binomPoly F u).natDegree < u₀ :=
        ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_binomPoly_le F u)).trans_lt
          (lt_of_le_of_ne (Finset.le_max' S_top u hu) hne)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    · exact fun h => absurd hu₀_mem h
  have hQ_deg : Q_diag.degree < ((u₀ + 1 : ℕ) : WithBot ℕ) := by
    have _ (u : ℕ) (hu : u ∈ S_top) : (Polynomial.binomPoly F u).natDegree ≤ u₀ :=
      (Polynomial.natDegree_binomPoly_le F u).trans (Finset.le_max' S_top u hu)
    nat_degree [Q_diag]
  have hQ_ne : Q_diag ≠ 0 := fun h0 => hQ_coeff (by simp [h0])
  by_contra hgt
  refine hQ_ne <| Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q_diag
    (({d : Fin k | ∑ u ∈ S_top, (B u).leadingCoeff * ((d.val.choose u : ℕ) : F) = 0} :
      Finset (Fin k)).image fun d : Fin k => (d.val : F))
    (fun x hx => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      rw [hQ_eval, (mem_filter.mp hd).2])
    (((Polynomial.natDegree_lt_iff_degree_lt hQ_ne).mpr hQ_deg).trans_le
      ((Finset.card_image_of_injective _ (natCast_injective_fin hchar)).symm ▸ (by omega)))

private theorem coeff_mul_hasseDeriv_term_eq_zero {F : Type*} [Field F] {B p : F[X]}
    {u a b : ℕ} (h : B.natDegree < a ∨ p.natDegree < b + u) :
    B.coeff a * (Polynomial.hasseDeriv u p).coeff b = 0 := by
  rcases h with ha | hbu
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ha, zero_mul]
  · rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hbu,
      mul_zero, mul_zero]

private theorem coeff_mul_hasseDeriv_topWeight {F : Type*} [Field F]
    {B : F[X]} {p : F[X]} {u nd : ℕ} {W_max : ℤ}
    (hnd : (nd : ℤ) = W_max + (p.natDegree : ℤ)) (hu_eq : (B.natDegree : ℤ) - (u : ℤ) = W_max) :
    (B * Polynomial.hasseDeriv u p).coeff nd =
      B.leadingCoeff * ((p.natDegree.choose u : ℕ) : F) * p.coeff p.natDegree := by
  rw [Polynomial.coeff_mul]
  by_cases hud : u ≤ p.natDegree
  · rw [Finset.sum_eq_single (B.natDegree, p.natDegree - u)]
    · rw [Polynomial.hasseDeriv_coeff, Nat.sub_add_cancel hud, Polynomial.coeff_natDegree]
      ring
    · intro ab hab_mem hab_ne
      have hab_sum : ab.1 + ab.2 = nd := Finset.mem_antidiagonal.mp hab_mem
      refine coeff_mul_hasseDeriv_term_eq_zero (or_iff_not_imp_left.mpr fun ha => ?_)
      by_contra hbu
      exact hab_ne (Prod.ext (by omega) (by omega))
    · exact fun hnot => absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]
    exact Finset.sum_eq_zero fun ab _ => coeff_mul_hasseDeriv_term_eq_zero (Or.inr (by omega))

private theorem coeff_mul_hasseDeriv_lt_topWeight {F : Type*} [Field F]
    {B : F[X]} {p : F[X]} {u nd : ℕ} {W_max : ℤ}
    (hnd : (nd : ℤ) = W_max + (p.natDegree : ℤ))
    (hW_lt : B = 0 ∨ (B.natDegree : ℤ) - (u : ℤ) < W_max) :
    (B * Polynomial.hasseDeriv u p).coeff nd = 0 := by
  rcases hW_lt with rfl | hlt
  · simp
  · rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab_mem => coeff_mul_hasseDeriv_term_eq_zero ?_
    have := Finset.mem_antidiagonal.mp hab_mem
    omega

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
    have := hS_eq u hu
    rw [Nat.choose_eq_zero_of_lt (by omega : p.natDegree < u), Nat.cast_zero, mul_zero]
  let nd : ℕ := (W_max + (p.natDegree : ℤ)).toNat
  have hnd_int : (nd : ℤ) = W_max + (p.natDegree : ℤ) := Int.toNat_of_nonneg hW_nonneg
  intro hsum0
  have hcoeff := congrArg (fun f : F[X] => f.coeff nd) hsum0
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
  have hterm_u (u : ℕ) (hu : u ∈ Finset.range k) :
      (B u * Polynomial.hasseDeriv u p).coeff nd = if u ∈ S_top then
        (B u).leadingCoeff * ((p.natDegree.choose u : ℕ) : F) * p.coeff p.natDegree else 0 := by
    split_ifs with hu_top
    · exact coeff_mul_hasseDeriv_topWeight hnd_int (hS_eq u hu_top)
    · exact coeff_mul_hasseDeriv_lt_topWeight hnd_int (hS_lt u hu hu_top)
  rw [Finset.sum_congr rfl hterm_u, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub, ← Finset.sum_mul] at hcoeff
  exact mul_ne_zero hcd_ne (Polynomial.leadingCoeff_ne_zero.mpr hp_ne) hcoeff

private theorem additiveShift_ker_finrank_le {F : Type*} [Field F] {β : F} {s k : ℕ}
    (hs1 : 1 ≤ s) (hβ : β ≠ 0) (hchar : ∀ r : ℕ, 1 ≤ r → r < k → (r : F) ≠ 0)
    {A : Fin s → F[X]} (hAne : ∃ j : Fin s, A j ≠ 0)
    (L : Polynomial.degreeLT F k →ₗ[F] F[X])
    (hL : ∀ p, L p = ∑ j : Fin s, A j * p.val.comp (X + C ((j.val : F) * β))) :
    Module.finrank F (LinearMap.ker L) ≤ s - 1 := by
  classical
  by_cases hsk : k < s
  · exact ((Submodule.finrank_le _).trans_eq (finrank_degreeLT k)).trans (by omega)
  let B : ℕ → F[X] := fun u => ∑ j : Fin s, C (((j.val : F) * β) ^ u) * A j
  obtain ⟨hB_deg_le, u₁, hBu1_ne, hBu1_deg⟩ :=
    exists_hasseCoeff_natDegree_eq_sup (by omega) hβ hchar hAne
  let S_nz : Finset ℕ := {u ∈ Finset.range k | B u ≠ 0}
  have hu1_mem : u₁.val ∈ S_nz := mem_filter.mpr ⟨mem_range.mpr (by omega), hBu1_ne⟩
  let W_fn : ℕ → ℤ := fun u => ((B u).natDegree : ℤ) - (u : ℤ)
  obtain ⟨u_max, hu_max_mem, hW_le⟩ := Finset.exists_max_image S_nz W_fn ⟨u₁.val, hu1_mem⟩
  let S_top : Finset ℕ := {u ∈ S_nz | W_fn u = W_fn u_max}
  have hS_top_lt_s (u : ℕ) (hu : u ∈ S_top) : u < s := by
    have h1 : W_fn u₁.val ≤ W_fn u := (mem_filter.mp hu).2 ▸ hW_le u₁.val hu1_mem
    have h2 := hB_deg_le u
    dsimp only [W_fn, B] at h1 h2
    rw [hBu1_deg] at h1
    omega
  let c : ℕ → F := fun d => ∑ u ∈ S_top, (B u).leadingCoeff * ((d.choose u : ℕ) : F)
  let Z_diag : Finset (Fin k) := {d : Fin k | c d.val = 0}
  have hZ_card : #Z_diag ≤ s - 1 := card_topWeight_diagZeros_le (by omega) hchar B S_top
    ⟨u_max, mem_filter.mpr ⟨hu_max_mem, rfl⟩⟩ (fun u hu => (mem_filter.mp (mem_filter.mp hu).1).2)
    hS_top_lt_s
  let π : LinearMap.ker L →ₗ[F] (Z_diag → F) :=
    (LinearMap.pi fun d : Z_diag =>
      (Polynomial.lcoeff F d.val.val).comp (Polynomial.degreeLT F k).subtype).comp
      (LinearMap.ker L).subtype
  have hπ_inj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]
    refine fun p hp0 => Subtype.ext (Subtype.ext (by_contra fun hp_ne => ?_))
    have hd_lt : p.val.val.natDegree < k :=
      (Polynomial.natDegree_lt_iff_degree_lt hp_ne).mpr (Polynomial.mem_degreeLT.mp p.val.property)
    have hcd_ne : c p.val.val.natDegree ≠ 0 := fun hcd0 =>
      Polynomial.leadingCoeff_ne_zero.mpr hp_ne
        (congrFun hp0 ⟨⟨p.val.val.natDegree, hd_lt⟩, mem_filter.mpr ⟨mem_univ _, hcd0⟩⟩)
    have hLp0 : ∑ u ∈ Finset.range k, B u * Polynomial.hasseDeriv u p.val.val = 0 := by
      rw [← additiveShift_eq_sum_hasseDeriv A p.val, ← hL p.val]
      exact LinearMap.mem_ker.mp p.property
    exact additiveShift_topWeight_ne_zero B S_top (W_fn u_max)
      (fun u hu => (mem_filter.mp (mem_filter.mp hu).1).1) (fun u hu => (mem_filter.mp hu).2)
      (fun u hu_r hu_t => or_iff_not_imp_left.mpr fun hBu0 =>
        let hu_nz : u ∈ S_nz := mem_filter.mpr ⟨hu_r, hBu0⟩
        lt_of_le_of_ne (hW_le u hu_nz) fun heq => hu_t (mem_filter.mpr ⟨hu_nz, heq⟩))
      hp_ne hcd_ne hLp0
  exact (LinearMap.finrank_le_finrank_of_injective hπ_inj).trans
    (by simpa [Module.finrank_fintype_fun_eq_card] using hZ_card)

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
      map_add' := fun _ _ => by
        simp only [Submodule.coe_add, Polynomial.add_comp, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        sum_ring [SetLike.val_smul, Polynomial.smul_eq_C_mul, Polynomial.mul_comp,
          Polynomial.C_comp, RingHom.id_apply] }
  refine or_iff_not_imp_left.mpr fun hex => ?_
  push Not at hex
  obtain ⟨p₀, hp₀⟩ := hex
  refine ⟨p₀, LinearMap.ker L, additiveShift_ker_finrank_le hs1 hβ hchar hAne L fun _ => rfl,
    fun p => ?_⟩
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact ⟨fun hEq => (congrArg (A₀ + ·) hEq).trans hp₀,
    fun hp => add_left_cancel (hp.trans hp₀.symm)⟩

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
  swap
  · exact ⟨∅, fun c hc hdist => absurd ⟨c, hc, hdist⟩ hex, Nat.zero_le _⟩
  set n := Fintype.card ι
  set t := n - e
  set c_w := m - s + 1
  have hkt : k - 1 < c_w * t := by nlinarith [Nat.sub_le n e]
  set D := c_w * t - (k - 1)
  have hdim : c_w * n < (s + 1) * D + k - 1 := by
    have h1 : (s + 1) * (D + (k - 1)) = (s + 1) * c_w * t := by
      rw [Nat.sub_add_cancel hkt.le, mul_assoc]
    have h2 : (s + 1) * D + (k - 1) + s * (k - 1) = (s + 1) * (D + (k - 1)) := by ring
    omega
  obtain ⟨A₀, A, hQ⟩ := exists_additiveLinearInterpolant α β y hsm hk hdim
  have hDt : D + k - 1 ≤ c_w * t := by omega
  have hshift (p : Polynomial.degreeLT F k)
      (hdist : blockDist (additiveFoldedRSEval α β m k p) y ≤ e) :
      A₀ + ∑ j : Fin s, A j * p.val.comp (X + C ((j.val : F) * β)) = 0 ∧ ∃ j : Fin s, A j ≠ 0 := by
    have hsplit := blockDist_add_card_eq (additiveFoldedRSEval α β m k p) y
    refine hQ.shift_eq_zero hs1 hsm hwin (Polynomial.mem_degreeLT.mp p.property) (t := t) ?_ hDt
    refine (by omega : t ≤ #{i : ι | additiveFoldedRSEval α β m k p i = y i}).trans_eq
      (congrArg Finset.card (Finset.ext fun _ => by
        simp only [mem_filter, mem_univ, true_and, funext_iff, additiveFoldedRSEval_apply]))
  obtain ⟨_, ⟨pwit, rfl⟩, hcwit_dist⟩ := hex
  obtain ⟨hpwit_eq, hAne⟩ := hshift pwit hcwit_dist
  rcases additiveShift_solutions_subspace_le hs1 hβ hchar A₀ hAne with hnone | ⟨p₀, U, hUdim, hU⟩
  · exact absurd hpwit_eq (hnone pwit)
  have : Finite (Polynomial.degreeLT F k) :=
    Finite.of_equiv (Fin k → F) (Polynomial.degreeLTEquiv F k).symm.toEquiv
  have : Fintype U := Fintype.ofFinite U
  refine ⟨(Finset.univ : Finset U).image fun u => additiveFoldedRSEval α β m k (p₀ + u.val),
    fun c hc hdist => by
      obtain ⟨p, rfl⟩ := hc
      exact Finset.mem_image.mpr
        ⟨⟨p - p₀, (hU p).mpr (hshift p hdist).1⟩, mem_univ _, by rw [add_sub_cancel]⟩,
    Finset.card_image_le.trans ((Module.card_eq_pow_finrank (K := F) (V := U)).trans_le
      (Nat.pow_le_pow_right Fintype.card_pos hUdim))⟩

private theorem zmod_natCast_ne_zero_of_lt {p k : ℕ} [Fact p.Prime] (hkp : k ≤ p) :
    ∀ r : ℕ, 1 ≤ r → r < k → (r : ZMod p) ≠ 0 := fun r hr1 hrk h0 =>
  Nat.not_dvd_of_pos_of_lt hr1 (hrk.trans_le hkp) ((ZMod.natCast_eq_zero_iff r p).mp h0)

private theorem zmod_consecutive_windows_injective {p n m : ℕ} (hnm : m * n ≤ p) :
    Function.Injective fun q : Fin n × Fin m =>
      ((m * q.1.val : ℕ) : ZMod p) + (q.2.val : ZMod p) * (1 : ZMod p) := by
  intro q₁ q₂ hq
  have hlt (q : Fin n × Fin m) : m * q.1.val + q.2.val < p := by
    have : m * (q.1.val + 1) ≤ m * n := Nat.mul_le_mul_left m q.1.isLt
    nlinarith [q.2.isLt]
  have heq : m * q₁.1.val + q₁.2.val = m * q₂.1.val + q₂.2.val := by
    have hval := congrArg ZMod.val (by simpa only [mul_one, ← Nat.cast_add] using hq)
    rwa [ZMod.val_natCast_of_lt (hlt q₁), ZMod.val_natCast_of_lt (hlt q₂)] at hval
  have hm : 0 < m := Fin.pos q₁.2
  have hfst : q₁.1.val = q₂.1.val := by
    simpa [Nat.mul_add_div hm, Nat.div_eq_of_lt q₁.2.isLt, Nat.div_eq_of_lt q₂.2.isLt] using
      congrArg (· / m) heq
  exact Prod.ext (Fin.ext hfst) (Fin.ext (Nat.add_left_cancel (hfst ▸ heq)))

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
  have hsm : a ≤ a ^ 2 := Nat.le_self_pow two_ne_zero a
  have hen : e ≤ n := by
    by_contra hlt
    have hne : n ≤ e := by omega
    zify [ha] at he hne
    nlinarith [pow_pos (by omega : (0 : ℤ) < a) 2,
      mul_le_mul_of_nonneg_left hne (pow_nonneg (by omega : (0 : ℤ) ≤ a) 3)]
  have ht : (a ^ 2 - a + 1) * Fintype.card (Fin n) + a * (k - 1) <
      (a + 1) * (a ^ 2 - a + 1) * (Fintype.card (Fin n) - e) := by
    rw [Fintype.card_fin]
    zify [ha, hk, hsm, hen]
    zify [ha] at he
    set A : ℤ := (a : ℤ)
    set c : ℤ := A ^ 2 - A + 1
    have hident : A ^ 3 * ((A + 1) * c * (n - e) - (c * n + A * (k - 1))) =
        (A + 1) * c * ((A - 1) * A ^ 2 * n - A * (A ^ 2 * e + k)) +
        A ^ 2 * c * n + A * k + A ^ 4 := by ring
    have hc : (0 : ℤ) < c := by nlinarith
    have hA : (0 : ℤ) < A := by omega
    have hprod : 0 < A ^ 3 * ((A + 1) * c * (n - e) - (c * n + A * (k - 1))) := by
      rw [hident]
      have h1 := mul_nonneg (mul_nonneg (by omega : (0 : ℤ) ≤ A + 1) hc.le) (sub_nonneg.mpr he)
      have h2 := mul_nonneg (mul_nonneg (sq_nonneg A) hc.le) (Nat.cast_nonneg (α := ℤ) n)
      have h3 := add_pos (mul_pos hA (by omega : (0 : ℤ) < k)) (pow_pos hA 4)
      linarith only [h1, h2, h3]
    exact sub_pos.mp (pos_of_mul_pos_right hprod (pow_pos hA 3).le)
  simpa only [ZMod.card] using isListDecodableNat_additiveFoldedRS
    (F := ZMod p) (ι := Fin n) (α := fun i : Fin n => ((a ^ 2 * i.val : ℕ) : ZMod p))
    (β := (1 : ZMod p)) (m := a ^ 2) (s := a) (k := k) (e := e) ha hsm hk one_ne_zero
    (zmod_natCast_ne_zero_of_lt (hkn.trans hp)) (zmod_consecutive_windows_injective hp)
    (by rwa [Fintype.card_fin]) ht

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
      2 (79 ^ 2) :=
  ⟨by decide, by decide, by decide, by
    simpa only [ZMod.card] using isListDecodableNat_additiveFoldedRS
      (F := ZMod 79) (ι := Fin 5) (α := fun i : Fin 5 => ((15 * i.val : ℕ) : ZMod 79))
      (β := (1 : ZMod 79)) (m := 15) (s := 3) (k := 31) (e := 2)
      (by decide) (by decide) (by decide) one_ne_zero (zmod_natCast_ne_zero_of_lt (by decide))
      (zmod_consecutive_windows_injective (by decide)) (by decide) (by decide)⟩

end PrimeSeventyNine

/-! ### 3. Forward-Difference Casorati Wronskians -/

/-- Forward-difference Casorati Wronskian `det_{a, b < d} g_b(X + a β)`. -/
@[expose] noncomputable def diffWronskian {F : Type*} [Field F] (β : F) {d : ℕ}
    (g : Fin d → F[X]) : F[X] :=
  (Matrix.of fun a b : Fin d =>
    (g b).comp (Polynomial.X + Polynomial.C ((a.val : F) * β))).det

private noncomputable def fwdDiff {F : Type*} [Field F] (β : F) (f : F[X]) : F[X] :=
  f.comp (X + C β) - f

private theorem fwdDiff_degree_lt {F : Type*} [Field F] (β : F) {f : F[X]} {n : ℕ}
    (hf : f.degree < ((n + 1 : ℕ) : WithBot ℕ)) :
    (fwdDiff β f).degree < (n : WithBot ℕ) := by
  by_cases hf0 : f = 0
  · simp [hf0, fwdDiff]
  have hdeg : f.natDegree ≤ n :=
    Nat.lt_succ_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt hf0).mpr hf)
  rw [fwdDiff, comp_X_add_C_eq_sum_hasseDeriv hf, Finset.sum_range_succ']
  simp only [pow_zero, map_one, Polynomial.hasseDeriv_zero, LinearMap.id_apply, one_mul,
    add_sub_cancel_right]
  have _ (u : ℕ) (hu : u ∈ Finset.range n) : (Polynomial.hasseDeriv (u + 1) f).natDegree < n := by
    have := mem_range.mp hu
    exact (Polynomial.natDegree_hasseDeriv_le f (u + 1)).trans_lt (by omega)
  nat_degree

private theorem fwdDiff_iter_degree_lt {F : Type*} [Field F] (β : F) {f : F[X]} {k : ℕ}
    (hf : f.degree < (k : WithBot ℕ)) :
    ∀ a : ℕ, ((fwdDiff β)^[a] f).degree < ((k - a : ℕ) : WithBot ℕ)
  | 0 => by simpa using hf
  | a + 1 => by
      have ih := fwdDiff_iter_degree_lt β hf a
      rw [Function.iterate_succ_apply']
      cases hka : k - a with
      | zero =>
          rw [hka] at ih
          simp [Polynomial.degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp ih), fwdDiff]
      | succ n =>
          rw [hka] at ih
          simpa [show k - (a + 1) = n by omega] using fwdDiff_degree_lt β ih

private theorem comp_X_add_C_natMul_eq_sum_fwdDiff {F : Type*} [Field F] (β : F) (f : F[X]) :
    ∀ a : ℕ, f.comp (X + C ((a : F) * β)) =
      ∑ r ∈ Finset.range (a + 1), ((a.choose r : ℕ) : F[X]) * (fwdDiff β)^[r] f := by
  let T : AddMonoid.End F[X] :=
    AddMonoidHom.mk' (fun g => g.comp (X + C β)) fun _ _ => Polynomial.add_comp
  let Δ : AddMonoid.End F[X] := T - 1
  have hTpow : ∀ (a : ℕ) (g : F[X]), (T ^ a) g = g.comp (X + C ((a : F) * β)) := by
    intro a
    induction a with
    | zero =>
        intro g
        simp [pow_zero]
    | succ a ih =>
        intro g
        rw [pow_succ']
        change ((T ^ a) g).comp (X + C β) = _
        rw [ih, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
          add_assoc, ← map_add]
        congr 3
        push_cast
        ring
  have hΔpow : ∀ (r : ℕ) (g : F[X]), (Δ ^ r) g = (fwdDiff β)^[r] g := by
    intro r
    induction r with
    | zero => exact fun _ => rfl
    | succ r ih =>
        intro g
        rw [pow_succ', Function.iterate_succ_apply']
        exact congrArg Δ (ih g)
  intro a
  have hpow := congrArg (fun φ : AddMonoid.End F[X] => φ f)
    (sub_add_cancel T 1 ▸ (Commute.one_right Δ).add_pow a)
  rw [hTpow] at hpow
  refine hpow.trans ?_
  simp only [one_pow, mul_one]
  let evalf : AddMonoid.End F[X] →+ F[X] := AddMonoidHom.mk' (fun φ => φ f) fun _ _ => rfl
  refine (map_sum evalf _ _).trans (Finset.sum_congr rfl fun r _ => ?_)
  change (Δ ^ r) (evalf (a.choose r : AddMonoid.End F[X])) = _
  rw [← nsmul_one (a.choose r), map_nsmul, show evalf 1 = f from rfl, map_nsmul, hΔpow,
    nsmul_eq_mul]

private theorem diffWronskian_eq_fwdDiff_det {F : Type*} [Field F] (β : F) {d : ℕ}
    (g : Fin d → F[X]) :
    diffWronskian β g =
      (Matrix.of fun a b : Fin d => (fwdDiff β)^[a.val] (g b)).det := by
  let L : Matrix (Fin d) (Fin d) F[X] :=
    Matrix.of fun a r : Fin d => ((a.val.choose r.val : ℕ) : F[X])
  let D : Matrix (Fin d) (Fin d) F[X] :=
    Matrix.of fun a b : Fin d => (fwdDiff β)^[a.val] (g b)
  have hLD : L * D = Matrix.of fun a b : Fin d => (g b).comp (X + C ((a.val : F) * β)) := by
    refine Matrix.ext fun a b => ?_
    dsimp only [L, D, Matrix.mul_apply, Matrix.of_apply]
    rw [comp_X_add_C_natMul_eq_sum_fwdDiff, Fin.sum_univ_eq_sum_range
      (fun r : ℕ => ((a.val.choose r : ℕ) : F[X]) * (fwdDiff β)^[r] (g b)) d]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt a.isLt)) fun r _ hr => ?_
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (not_lt.mp (mem_range.not.mp hr))),
      Nat.cast_zero, zero_mul]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L fun a r har => by
      simp [L, Nat.choose_eq_zero_of_lt (show a.val < r.val from har)]]
    exact Finset.prod_eq_one fun a _ => by simp [L]
  rw [diffWronskian, ← hLD, Matrix.det_mul, hL_det, one_mul]

/-- Degree drop bound `d (k - 1) - d (d - 1) / 2` for `diffWronskian β g`. -/
theorem diffWronskian_natDegree_le {F : Type*} [Field F] (β : F) {d k : ℕ}
    (hk : 1 ≤ k) {g : Fin d → F[X]} (hg : ∀ b : Fin d, (g b).degree < (k : WithBot ℕ)) :
    (diffWronskian β g).natDegree ≤ d * (k - 1) - d * (d - 1) / 2 := by
  classical
  rw [diffWronskian_eq_fwdDiff_det]
  let D : Matrix (Fin d) (Fin d) F[X] :=
    Matrix.of fun a b : Fin d => (fwdDiff β)^[a.val] (g b)
  change D.det.natDegree ≤ d * (k - 1) - d * (d - 1) / 2
  by_cases hdk : d ≤ k
  · rw [Matrix.det_apply]
    have _ (a b : Fin d) : (D a b).natDegree ≤ k - 1 - a.val := by
      have := fwdDiff_iter_degree_lt β (hg b) a.val
      nat_degree [D, Matrix.of_apply]
    nat_degree
    rw [Equiv.sum_comp _ (fun a : Fin d => k - 1 - a.val)]
    have hsum_add : (∑ a : Fin d, (k - 1 - a.val)) + ∑ a : Fin d, a.val = d * (k - 1) := by
      rw [← Finset.sum_add_distrib]
      simp [fun a : Fin d => Nat.sub_add_cancel (by omega : a.val ≤ k - 1)]
    have hsum_id : ∑ a : Fin d, a.val = d * (d - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]
    omega
  · have hrow0 : ∀ b : Fin d, D ⟨k, by omega⟩ b = 0 := fun b =>
      Polynomial.degree_eq_bot.mp <| Nat.WithBot.lt_zero_iff.mp <| by
        simpa [D] using fwdDiff_iter_degree_lt β (hg b) k
    rw [Matrix.det_eq_zero_of_row_eq_zero ⟨k, by omega⟩ hrow0]
    simp

/-- Nonvanishing of `diffWronskian β g` for linearly independent degree-`< k` polynomials when
`β ≠ 0` and `1, …, k - 1 ≠ 0` in `F`. -/
theorem diffWronskian_ne_zero {F : Type*} [Field F] {β : F} {d k : ℕ}
    (hβ : β ≠ 0) (hchar : ∀ r : ℕ, 1 ≤ r → r < k → (r : F) ≠ 0)
    {g : Fin d → F[X]} (hg : ∀ b : Fin d, (g b).degree < (k : WithBot ℕ))
    (hlin : LinearIndependent F g) :
    diffWronskian β g ≠ 0 := by
  classical
  intro hdet0
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · simp [diffWronskian] at hdet0
  obtain ⟨A, hA_ne, hAM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
  rcases additiveShift_solutions_subspace_le hd1 hβ hchar 0 (Function.ne_iff.mp hA_ne) with
    hnone | ⟨p₀, U, hUdim, hU⟩
  · exact hnone 0 (by simp)
  have hp₀_mem : p₀ ∈ U := by
    have h0U : (0 : Polynomial.degreeLT F k) - p₀ ∈ U := (hU 0).mpr (by simp)
    simpa only [zero_sub, Submodule.neg_mem_iff] using h0U
  let gU : Fin d → U := fun b =>
    ⟨⟨g b, Polynomial.mem_degreeLT.mpr (hg b)⟩, by
      have hsubU : (⟨g b, Polynomial.mem_degreeLT.mpr (hg b)⟩ : Polynomial.degreeLT F k) -
          p₀ ∈ U := by
        simpa only [hU, zero_add, Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
          using congrFun hAM b
      simpa only [sub_add_cancel] using U.add_mem hsubU hp₀_mem⟩
  have hlinU : LinearIndependent F gU :=
    hlin.of_comp ((Polynomial.degreeLT F k).subtype.comp U.subtype)
  have := hlinU.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

/-- Unit-exact `k = p + 1` Artin–Schreier sharpness witness: `1` and `X^p - X` are linearly
independent of degree `< p + 1` over `ZMod p`, yet their forward-difference Wronskian vanishes. -/
theorem diffWronskian_artinSchreier_eq_zero (p : ℕ) [Fact p.Prime] :
    LinearIndependent (ZMod p) (fun b : Fin 2 =>
      if b.val = 0 then (1 : (ZMod p)[X]) else Polynomial.X ^ p - Polynomial.X) ∧
    diffWronskian (1 : ZMod p) (fun b : Fin 2 =>
      if b.val = 0 then (1 : (ZMod p)[X]) else Polynomial.X ^ p - Polynomial.X) = 0 := by
  have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨Fintype.linearIndependent_iff.mpr fun c hc b => ?_, ?_⟩
  · rw [Fin.sum_univ_two] at hc
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Polynomial.smul_eq_C_mul] at hc
    have h0 := congrArg (fun f : (ZMod p)[X] => f.coeff 0) hc
    have hp := congrArg (fun f : (ZMod p)[X] => f.coeff p) hc
    have hp0 : p ≠ 0 := by omega
    have hp1 : p ≠ 1 := by omega
    fin_cases b
    · simpa [Polynomial.coeff_X_pow, hp0.symm] using h0
    · simpa [Polynomial.coeff_C, Polynomial.coeff_X_pow, Polynomial.coeff_X, hp0, hp1] using hp
  · unfold diffWronskian
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, Nat.cast_zero,
      Nat.cast_one, zero_mul, one_mul, map_zero, add_zero, Polynomial.one_comp, Polynomial.comp_X]
    rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, map_one,
      add_pow_char (X : (ZMod p)[X]) 1 p, one_pow]
    ring

end Cslib.Code.AlgebraicList
