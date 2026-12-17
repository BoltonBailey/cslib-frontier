/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.BooleanAnalysis.StandardMonomials
public import CslibFrontier.Foundations.Data.BitString.Support.Equiv
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Ring

/-!
# Universal Gröbner-downset shattering on the Boolean cube

For any field `F`, any admissible order `ord : Cslib.BitString.AdmissibleOrder ι` on squarefree
monomials over a finite coordinate type `ι`, and any subset `S ⊆ {0, 1}^ι` (`Finset (ι → Bool)`),
the Gröbner normal-form downset `normalDownset ord F S` consists of all subsets `T ⊆ ι` that are not
the `ord`-leading monomial of any multilinear polynomial vanishing on `S`.

This module proves the Anstee–Rónyai–Sali shattering and interpolation theorem
[AnsteeRonyaiSali2002]:

1. Every `T ∈ normalDownset ord F S` is shattered by `S.image Cslib.BitString.supportEquiv` (in
   Mathlib's `Finset.Shatters` sense), whence `2 ^ T.card ≤ S.card` and
   `T.card ≤ Nat.log 2 S.card`.
2. `normalDownset ord F S` is downward closed (a simplicial complex).
3. `(normalDownset ord F S).card = S.card`, and every function `f : (ι → Bool) → F` agrees on `S`
   with a unique `normalDownset ord F S`-supported multilinear polynomial of total degree at most
   `Nat.log 2 S.card`.

## Main definitions

* `Cslib.BooleanAnalysis.GrobnerShattering.multilinFromCoeffs`: multilinear polynomial built from
  a subset-indexed coefficient table.
* `Cslib.BooleanAnalysis.GrobnerShattering.IsLeadingVanishing`,
  `Cslib.BooleanAnalysis.GrobnerShattering.normalDownset`: leading monomials of multilinear
  polynomials vanishing on `S` and the Gröbner normal-form downset.

## Main results

* `Cslib.BooleanAnalysis.GrobnerShattering.shatters_image_supportEquiv_iff`: characterization of
  `Finset.Shatters` on `S.image supportEquiv` via realizable Boolean restrictions.
* `Cslib.BooleanAnalysis.GrobnerShattering.normalDownset_shattered`: every normal-form monomial is
  shattered by `S`, with `2 ^ T.card ≤ S.card` and `T.card ≤ Nat.log 2 S.card`.
* `Cslib.BooleanAnalysis.GrobnerShattering.normalDownset_downward_closed`: `normalDownset` is
  downward closed.
* `Cslib.BooleanAnalysis.GrobnerShattering.normalDownset_card_and_interpolation`:
  `(normalDownset ord F S).card = S.card` and unique `normalDownset`-supported multilinear
  interpolation of total degree at most `Nat.log 2 S.card`.

## References

* [R. P. Anstee, L. Rónyai, A. Sali, *Shattering News*][AnsteeRonyaiSali2002]
-/

open scoped BigOperators
open Cslib Cslib.BitString

namespace Cslib.BooleanAnalysis.GrobnerShattering

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multilinear polynomial `∑ U, c U * ∏ i ∈ U, X i` built from a subset-indexed coefficient
table. -/
@[expose] public noncomputable def multilinFromCoeffs {R : Type*} [CommSemiring R]
    (c : Finset ι → R) : MvPolynomial ι R :=
  ∑ U : Finset ι, MvPolynomial.C (c U) * ∏ i ∈ U, MvPolynomial.X i

omit [DecidableEq ι] in
/-- Evaluating `multilinFromCoeffs c` at `bitPoint x` expands as the sum of `c U * monomial R U x`.
-/
@[simp] public theorem eval_bitPoint_multilinFromCoeffs {R : Type*} [CommRing R]
    (x : ι → Bool) (c : Finset ι → R) :
    MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c) =
      ∑ U : Finset ι, c U * monomial R U x := by
  simp only [multilinFromCoeffs, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
    MvPolynomial.eval_X, bitPoint, monomial]

/-- `T` is the `ord`-leading monomial of some multilinear polynomial vanishing on `S`. -/
@[expose] public def IsLeadingVanishing (ord : AdmissibleOrder ι) (F : Type*) [Field F]
    (S : Finset (ι → Bool)) (T : Finset ι) : Prop :=
  ∃ c : Finset ι → F, (∀ x ∈ S, MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c) = 0) ∧
    c T ≠ 0 ∧ (∀ U : Finset ι, c U ≠ 0 → ord.key U ≤ ord.key T)

open scoped Classical in
/-- The Gröbner normal-form downset `𝒩_≺(S)` of non-leading-vanishing monomials. -/
@[expose] public noncomputable def normalDownset (ord : AdmissibleOrder ι)
    (F : Type*) [Field F] (S : Finset (ι → Bool)) : Finset (Finset ι) :=
  Finset.univ.filter fun T => ¬ IsLeadingVanishing ord F S T

private def vanishingIdeal (F : Type*) [Field F] (S : Finset (ι → Bool)) :
    Ideal ((ι → Bool) → F) where
  carrier := {g | ∀ x ∈ S, g x = 0}
  add_mem' ha hb x hx := by simp [ha x hx, hb x hx]
  zero_mem' _ _ := rfl
  smul_mem' _ _ ha x hx := by simp [ha x hx]

omit [DecidableEq ι] in
private lemma eval_bitPoint_eq_sum_smul {R : Type*} [CommRing R] (c : Finset ι → R) :
    (fun x => MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c)) =
      ∑ U : Finset ι, c U • monomial R U := by
  funext x
  simp [eval_bitPoint_multilinFromCoeffs]

private lemma isLeadingVanishing_iff_not_isStandard (ord : AdmissibleOrder ι) (F : Type*)
    [Field F] (S : Finset (ι → Bool)) (T : Finset ι) :
    IsLeadingVanishing ord F S T ↔ ¬ IsStandard ord (vanishingIdeal F S) T := by
  constructor
  · rintro ⟨c, hvan, hcT, hmax⟩ hstd
    let g : (ι → Bool) → F := ∑ U : Finset ι, c U • monomial F U
    have hrepr : ∀ U : Finset ι, (monomialBasis F ι).repr g U = c U := fun U => by
      simp [g, ← monomialBasis_apply, map_sum, map_smul, Module.Basis.repr_self,
        Finsupp.single_apply]
    have hgI : g ∈ vanishingIdeal F S := fun x hx => by
      have := hvan x hx
      rwa [congrFun (eval_bitPoint_eq_sum_smul c) x] at this
    refine hstd g hgI ⟨by rwa [hrepr], fun U hU => ?_⟩
    by_contra hne
    rw [hrepr] at hne
    exact absurd (hmax U hne) (not_le.2 hU)
  · intro hnot
    simp only [IsStandard, not_forall, not_not, exists_prop] at hnot
    obtain ⟨g, hgI, hlead⟩ := hnot
    refine ⟨fun U => (monomialBasis F ι).repr g U, fun x hx => ?_, hlead.1, fun U hU => ?_⟩
    · rw [congrFun (eval_bitPoint_eq_sum_smul _) x, ← eq_sum_repr_smul_monomial g]
      exact hgI x hx
    · exact not_lt.1 fun hlt => hU (hlead.2 U hlt)

private lemma mem_normalDownset_iff (ord : AdmissibleOrder ι) (F : Type*) [Field F]
    (S : Finset (ι → Bool)) (T : Finset ι) :
    T ∈ normalDownset ord F S ↔ IsStandard ord (vanishingIdeal F S) T := by
  classical
  simp [normalDownset, isLeadingVanishing_iff_not_isStandard]

end Definitions

section Shattering

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Shattering of `T` by `S.image supportEquiv` in Mathlib's `Finset.Shatters` sense is equivalent
to realizing every restriction `σ : ↥T → Bool` by some `x ∈ S`. -/
public theorem shatters_image_supportEquiv_iff (S : Finset (ι → Bool)) (T : Finset ι) :
    (S.image supportEquiv).Shatters T ↔
      ∀ σ : ↥T → Bool, ∃ x ∈ S, ∀ i : ↥T, x i.val = σ i := by
  constructor
  · intro hsh σ
    let U : Finset ι := T.filter fun i => (if hi : i ∈ T then σ ⟨i, hi⟩ else false) = true
    have hUT : U ⊆ T := Finset.filter_subset _ T
    obtain ⟨A, hA, hAT⟩ := hsh hUT
    rcases Finset.mem_image.mp hA with ⟨x, hxS, rfl⟩
    refine ⟨x, hxS, fun ⟨i, hi⟩ => ?_⟩
    have hmem : i ∈ T ∩ supportEquiv x ↔ i ∈ U := by rw [hAT]
    simp only [U, Finset.mem_inter, mem_supportEquiv, Finset.mem_filter, hi, true_and,
      dite_eq_left] at hmem
    cases hxi : x i <;> cases hσi : σ ⟨i, hi⟩ <;> simp [hxi, hσi] at hmem ⊢
  · intro hreal U hUT
    obtain ⟨x, hxS, hxσ⟩ := hreal fun i => decide (i.val ∈ U)
    refine ⟨supportEquiv x, Finset.mem_image_of_mem supportEquiv hxS, ?_⟩
    ext i
    simp only [Finset.mem_inter, mem_supportEquiv]
    constructor
    · rintro ⟨hiT, hxi⟩
      have h := hxσ ⟨i, hiT⟩
      rw [hxi] at h
      exact decide_eq_true_eq.mp h.symm
    · intro hiU
      have hiT : i ∈ T := hUT hiU
      have h := hxσ ⟨i, hiT⟩
      rw [decide_eq_true_eq.mpr hiU] at h
      exact ⟨hiT, h⟩

omit [DecidableEq ι] in
private lemma exists_pattern_indicator_coeffs {F : Type*} [Field F]
    (T : Finset ι) (σ : ↥T → Bool) :
    ∃ c : Finset ι → F,
      (∀ U : Finset ι, c U ≠ 0 → U ⊆ T) ∧
      c T ≠ 0 ∧
      (∀ x : ι → Bool, MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c) =
        if ∀ i : ↥T, x i.val = σ i then 1 else 0) := by
  classical
  let g : (ι → Bool) → F := fun x => if ∀ i : ↥T, x i.val = σ i then 1 else 0
  let c : Finset ι → F := fun U =>
    if U ⊆ T then subsetMobius (fun W => g fun i => decide (i ∈ W)) U else 0
  refine ⟨c, ?_, ?_, ?_⟩
  · intro U hU
    by_contra hnot
    exact hU (ite_eq_right hnot)
  · simp only [c, Finset.Subset.refl, ↓reduceIte, subsetMobius]
    let W₀ : Finset ι := T.filter fun i => (if hi : i ∈ T then σ ⟨i, hi⟩ else false) = true
    have hW₀_mem : W₀ ∈ T.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ T)
    have hiff : ∀ W ∈ T.powerset,
        (∀ i : ↥T, decide (i.val ∈ W) = σ i) ↔ W = W₀ := by
      intro W hW
      have hWT : W ⊆ T := Finset.mem_powerset.mp hW
      constructor
      · intro h
        ext i
        simp only [W₀, Finset.mem_filter]
        by_cases hi : i ∈ T
        · simp only [hi, true_and, dite_eq_left, ← h ⟨i, hi⟩, decide_eq_true_eq]
        · exact ⟨fun hiW => absurd (hWT hiW) hi, fun h' => absurd h'.1 hi⟩
      · rintro rfl ⟨i, hi⟩
        simp [W₀, hi]
    rw [Finset.sum_eq_single W₀]
    · have hgW₀ : g (fun i => decide (i ∈ W₀)) = 1 := ite_eq_left ((hiff W₀ hW₀_mem).mpr rfl)
      rw [hgW₀, zsmul_eq_mul, mul_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    · intro W hW hne
      have hgW : g (fun i => decide (i ∈ W)) = 0 := ite_eq_right fun h => hne ((hiff W hW).mp h)
      rw [hgW, smul_zero]
    · intro hnot
      exact absurd hW₀_mem hnot
  · intro x
    change MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c) = g x
    rw [eval_bitPoint_multilinFromCoeffs]
    have hlocal : ∀ a b : ι → Bool, (∀ v ∈ T, a v = b v) → g a = g b := by
      intro a b hab
      simp only [g]
      refine if_congr (forall_congr' fun ⟨i, hi⟩ => ?_) rfl rfl
      rw [hab i hi]
    have hsum : (∑ U : Finset ι, c U * monomial F U x) =
        ∑ U ∈ T.powerset, subsetMobius (fun W => g fun i => decide (i ∈ W)) U *
          monomial F U x := by
      simp only [c, ite_mul, zero_mul, ← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun U => ?_) fun _ _ => rfl
      simp
    rw [hsum, eq_sum_subsetMobius_of_local hlocal x]
    exact Finset.sum_congr rfl fun U _ => by
      rw [monomial_apply]
      congr

/-- Every normal-form set `T ∈ normalDownset ord F S` is shattered by `S.image supportEquiv`
(in Mathlib's `Finset.Shatters` sense), giving `2 ^ T.card ≤ S.card` and
`T.card ≤ Nat.log 2 S.card`. -/
public theorem normalDownset_shattered (ord : AdmissibleOrder ι) (F : Type*) [Field F]
    (S : Finset (ι → Bool)) (T : Finset ι) (hT : T ∈ normalDownset ord F S) :
    (S.image supportEquiv).Shatters T ∧ 2 ^ T.card ≤ S.card ∧ T.card ≤ Nat.log 2 S.card := by
  classical
  have hnot_lead : ¬ IsLeadingVanishing ord F S T := (Finset.mem_filter.mp hT).2
  have hreal : ∀ σ : ↥T → Bool, ∃ x ∈ S, ∀ i : ↥T, x i.val = σ i := by
    intro σ
    by_contra hmiss
    obtain ⟨c, hsupp, htop, heval⟩ := exists_pattern_indicator_coeffs (F := F) T σ
    apply hnot_lead
    refine ⟨c, ?_, htop, ?_⟩
    · intro x hxS
      rw [heval x]
      exact ite_eq_right fun hall => hmiss ⟨x, hxS, hall⟩
    · intro U hcU
      have hUT : U ⊆ T := hsupp U hcU
      by_cases heq : U = T
      · rw [heq]
      · exact le_of_lt (ord.lt_of_card_lt (Finset.card_lt_card (lt_of_le_of_ne hUT heq)))
  have hshat : (S.image supportEquiv).Shatters T :=
    (shatters_image_supportEquiv_iff S T).mpr hreal
  have hpow_le : 2 ^ T.card ≤ S.card := by
    choose w hw_mem hw_eq using hreal
    have hinj : Function.Injective (fun σ : ↥T → Bool => (⟨w σ, hw_mem σ⟩ : ↥S)) := by
      intro σ₁ σ₂ heq
      have hw12 : w σ₁ = w σ₂ := Subtype.ext_iff.mp heq
      ext i
      rw [← hw_eq σ₁ i, ← hw_eq σ₂ i, hw12]
    simpa [Fintype.card_pi, Fintype.card_bool, Fintype.card_coe] using
      Fintype.card_le_of_injective _ hinj
  exact ⟨hshat, hpow_le, Nat.le_log_of_pow_le (by decide) hpow_le⟩

end Shattering

section DownwardClosed

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `normalDownset ord F S` is downward closed (a simplicial complex). -/
public theorem normalDownset_downward_closed (ord : AdmissibleOrder ι)
    (F : Type*) [Field F] (S : Finset (ι → Bool)) {T' T : Finset ι}
    (hsub : T' ⊆ T) (hT : T ∈ normalDownset ord F S) :
    T' ∈ normalDownset ord F S :=
  (mem_normalDownset_iff ord F S T').2 (((mem_normalDownset_iff ord F S T).1 hT).subset hsub)

end DownwardClosed

section CardinalityAndInterpolation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma totalDegree_multilinFromCoeffs_le {F : Type*} [Field F]
    (c : Finset ι → F) (d : ℕ) (hdeg : ∀ U : Finset ι, c U ≠ 0 → U.card ≤ d) :
    (multilinFromCoeffs c).totalDegree ≤ d := by
  unfold multilinFromCoeffs
  refine MvPolynomial.totalDegree_finsetSum_le fun U _ => ?_
  by_cases hcU : c U = 0
  · simp [hcU]
  · have := hdeg U hcU
    total_degree

private lemma exists_normalDownset_interpolant {F : Type*} [Field F] (ord : AdmissibleOrder ι)
    (S : Finset (ι → Bool)) (f : (ι → Bool) → F) :
    ∃ c : Finset ι → F,
      (∀ U : Finset ι, U ∉ normalDownset ord F S → c U = 0) ∧
      (∀ x ∈ S, MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c) = f x) := by
  let r := normalForm ord (vanishingIdeal F S) f
  refine ⟨fun U => (monomialBasis F ι).repr r U, fun U hUN => ?_, fun x hxS => ?_⟩
  · by_contra hne
    exact hUN ((mem_normalDownset_iff ord F S U).2
      (mem_standardSpan_iff.1 (normalForm_mem_standardSpan f) U hne))
  · rw [congrFun (eval_bitPoint_eq_sum_smul _) x, ← eq_sum_repr_smul_monomial r]
    exact sub_eq_zero.1 (neg_eq_zero.1 (by
      have := sub_normalForm_mem (o := ord) (I := vanishingIdeal F S) f x hxS
      simpa [r] using this))

private lemma eq_zero_of_normalDownset_vanish {F : Type*} [Field F] (ord : AdmissibleOrder ι)
    (S : Finset (ι → Bool)) (d : Finset ι → F)
    (hd_supp : ∀ U : Finset ι, U ∉ normalDownset ord F S → d U = 0)
    (hd_van : ∀ x ∈ S, MvPolynomial.eval (bitPoint x) (multilinFromCoeffs d) = 0) :
    ∀ U : Finset ι, d U = 0 := by
  let g : (ι → Bool) → F := ∑ U : Finset ι, d U • monomial F U
  have hrepr : ∀ U : Finset ι, (monomialBasis F ι).repr g U = d U := fun U => by
    simp [g, ← monomialBasis_apply, map_sum, map_smul, Module.Basis.repr_self,
      Finsupp.single_apply]
  have hstd : g ∈ standardSpan ord (vanishingIdeal F S) :=
    mem_standardSpan_iff.2 fun U hU => (mem_normalDownset_iff ord F S U).1 (by
      by_contra hnotN
      exact hU (hrepr U ▸ hd_supp U hnotN))
  have hgI : g ∈ vanishingIdeal F S := fun x hxS => by
    have := hd_van x hxS
    rwa [congrFun (eval_bitPoint_eq_sum_smul d) x] at this
  have hg0 : g = 0 :=
    Submodule.disjoint_def.1 (isCompl_standardSpan (o := ord) (vanishingIdeal F S)).disjoint
      g hstd hgI
  intro U
  rw [← hrepr U, hg0, map_zero, zero_apply]

private noncomputable def evalNormalLinearMap (ord : AdmissibleOrder ι) (F : Type*) [Field F]
    (S : Finset (ι → Bool)) :
    (↥(normalDownset ord F S) → F) →ₗ[F] (↥S → F) where
  toFun α x :=
    MvPolynomial.eval (bitPoint x.val)
      (multilinFromCoeffs fun U => if hU : U ∈ normalDownset ord F S then α ⟨U, hU⟩ else 0)
  map_add' α β := by
    ext x
    simp only [Pi.add_apply, eval_bitPoint_multilinFromCoeffs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    split_ifs <;> simp [add_mul]
  map_smul' r α := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, eval_bitPoint_multilinFromCoeffs,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    split_ifs <;> ring

private lemma evalNormalLinearMap_bijective (ord : AdmissibleOrder ι) (F : Type*) [Field F]
    (S : Finset (ι → Bool)) :
    Function.Bijective (evalNormalLinearMap ord F S) := by
  classical
  constructor
  · intro α β hαβ
    have hsub : evalNormalLinearMap ord F S (α - β) = 0 := by rw [map_sub, hαβ, sub_self]
    let d : Finset ι → F :=
      fun U => if hU : U ∈ normalDownset ord F S then (α - β) ⟨U, hU⟩ else 0
    have hall0 := eq_zero_of_normalDownset_vanish ord S d
      (fun U hUN => dite_eq_right hUN) (fun x hxS => congrFun hsub ⟨x, hxS⟩)
    ext ⟨U, hUN⟩
    have h0 := hall0 U
    simp only [d, dite_eq_left hUN, Pi.sub_apply] at h0
    exact sub_eq_zero.mp h0
  · intro fS
    let fFull : (ι → Bool) → F := fun x => if hx : x ∈ S then fS ⟨x, hx⟩ else 0
    obtain ⟨c, hc_supp, hc_ev⟩ := exists_normalDownset_interpolant ord S fFull
    refine ⟨fun u => c u.val, ?_⟩
    ext ⟨x, hxS⟩
    have hext : (fun U => if hU : U ∈ normalDownset ord F S then c U else 0) = c := by
      ext U
      split_ifs with hUN
      · rfl
      · exact (hc_supp U hUN).symm
    change MvPolynomial.eval (bitPoint x) (multilinFromCoeffs _) = fS ⟨x, hxS⟩
    rw [hext, hc_ev x hxS]
    simp [fFull, hxS]

/-- **Anstee–Rónyai–Sali Gröbner-downset cardinality and interpolation theorem**
[AnsteeRonyaiSali2002]: for every field `F`, admissible order `ord`, and finite
`S ⊆ {0, 1}^ι`, `(normalDownset ord F S).card = S.card` and every `f : (ι → Bool) → F` agrees on
`S` with a unique `normalDownset ord F S`-supported multilinear polynomial of total degree
`≤ Nat.log 2 S.card`. -/
public theorem normalDownset_card_and_interpolation (ord : AdmissibleOrder ι)
    (F : Type*) [Field F] (S : Finset (ι → Bool)) :
    (normalDownset ord F S).card = S.card ∧
      ∀ f : (ι → Bool) → F, ∃! c : Finset ι → F,
        (∀ U : Finset ι, U ∉ normalDownset ord F S → c U = 0) ∧
        (∀ x ∈ S, MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c) = f x) ∧
        (multilinFromCoeffs c).totalDegree ≤ Nat.log 2 S.card := by
  have hcard_eq : (normalDownset ord F S).card = S.card := by
    have hfin := (LinearEquiv.ofBijective (evalNormalLinearMap ord F S)
      (evalNormalLinearMap_bijective ord F S)).finrank_eq
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe] at hfin
  refine ⟨hcard_eq, fun f => ?_⟩
  obtain ⟨c, hc_supp, hc_ev⟩ := exists_normalDownset_interpolant ord S f
  have hc_deg : (multilinFromCoeffs c).totalDegree ≤ Nat.log 2 S.card := by
    refine totalDegree_multilinFromCoeffs_le c (Nat.log 2 S.card) fun U hcU => ?_
    have hUN : U ∈ normalDownset ord F S :=
      Decidable.byContradiction fun hnotN => hcU (hc_supp U hnotN)
    exact (normalDownset_shattered ord F S U hUN).2.2
  refine ⟨c, ⟨hc_supp, hc_ev, hc_deg⟩, ?_⟩
  rintro c' ⟨hc'_supp, hc'_ev, _⟩
  ext U
  have hdiff_van : ∀ x ∈ S,
      MvPolynomial.eval (bitPoint x) (multilinFromCoeffs fun W => c' W - c W) = 0 := by
    intro x hxS
    rw [eval_bitPoint_multilinFromCoeffs]
    have hlin : (∑ W : Finset ι, (c' W - c W) * monomial F W x) =
        MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c') -
          MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c) := by
      sum_ring [eval_bitPoint_multilinFromCoeffs]
    rw [hlin, hc'_ev x hxS, hc_ev x hxS, sub_self]
  have hdiff_supp : ∀ W : Finset ι, W ∉ normalDownset ord F S → c' W - c W = 0 := fun W hWN => by
    rw [hc'_supp W hWN, hc_supp W hWN, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_normalDownset_vanish ord S _ hdiff_supp hdiff_van U)

end CardinalityAndInterpolation

end Cslib.BooleanAnalysis.GrobnerShattering
