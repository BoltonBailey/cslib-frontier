/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Foundations.RingTheory.MvPolynomial.HyperplaneFiltration
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import CslibFrontier.Foundations.RingTheory.AffineComponentDimension
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import CslibFrontier.Foundations.Data.MvPolynomial.TotalDegreeDimension

/-!
# Comparing degree filtrations on affine components

Incomparable component primes have functions separating each component from the others.
Multiplying a polynomial algebra on each component by its separator embeds a direct
sum in the ambient degree filtration, with only a fixed shift of the degree.
Algebraically independent subsets of the generators give a lower bound for each
filtered dimension. These two estimates apply even when some affine cuts contain
entire components.

## Main results

* `Cslib.ForMathlib.MvPolynomial.sum_component_filtrations_le` bounds the sum of filtered
  dimensions.
* `Cslib.ForMathlib.MvPolynomial.choose_le_finrank_evalFiltration` bounds a filtered dimension from
  below.
* `Cslib.ForMathlib.MvPolynomial.exists_independent_coordinates` selects coordinates up to the
  transcendence degree from a generating family.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial Algebra Module Set Finset

section

variable {k A I J : Type*} [Field k] [CommRing A] [Algebra k A] [Finite I]

variable [Fintype J]

omit [Finite I] in
private theorem lift_filtered_values {B : Type*} [CommRing B] [Algebra k B] (x : I → B) (N : ℕ) :
    ∃ g : evalFiltration k x N →ₗ[k] restrictTotalDegree I k N,
      ∀ v, aeval x (g v).val = v.val := by
  let V := restrictTotalDegree I k N
  let T := evalFiltration k x N
  let u : V →ₗ[k] T := ((aeval x).toLinearMap.comp V.subtype).codRestrict T
    (fun v => ⟨v.val, v.prop, rfl⟩)
  have hu : Function.Surjective u := by
    rintro ⟨_, P, hP, rfl⟩
    exact ⟨⟨P, hP⟩, rfl⟩
  obtain ⟨g, hg⟩ := u.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hu)
  exact ⟨g, fun v => congrArg Subtype.val (LinearMap.congr_fun hg v)⟩

private theorem finrank_separated_sum_le (x : I → A) {B : J → Type*}
    [∀ j, CommRing (B j)] [∀ j, IsDomain (B j)] [∀ j, Algebra k (B j)]
    (π : ∀ j, A →ₐ[k] B j) (S : J → MvPolynomial I k)
    (hs : ∀ j, π j (aeval x (S j)) ≠ 0) (hd : ∀ i j, i ≠ j → π j (aeval x (S i)) = 0)
    (N : ℕ) : ∑ j, finrank k (evalFiltration k (π j ∘ x) N) ≤
      finrank k (evalFiltration k x (N + univ.sup (fun i => (S i).totalDegree))) := by
  classical
  let V (j : J) := evalFiltration k (π j ∘ x) N
  let W := evalFiltration k x (N + univ.sup (fun i => (S i).totalDegree))
  choose g hg using fun j => lift_filtered_values (k := k) (π j ∘ x) N
  let term (j : J) := (LinearMap.mulLeft k (aeval x (S j))).comp
    (((aeval x).toLinearMap.comp (restrictTotalDegree I k N).subtype).comp
      ((g j).comp (LinearMap.proj j (φ := fun j => V j))))
  let f := ∑ j, term j
  have he (v : ∀ j, V j) : f v = ∑ j, aeval x (S j) * aeval x (g j (v j)).val := by
    simp [f, term]
  have hW (v : ∀ j, V j) : f v ∈ W := by
    rw [he]
    apply Submodule.sum_mem
    intro j _
    refine ⟨S j * (g j (v j)).val, (mem_restrictTotalDegree _ _ _).mpr ?_, map_mul (aeval x) _ _⟩
    exact (totalDegree_mul ..).trans ((Nat.add_le_add (le_sup (f := fun i => (S i).totalDegree)
      (mem_univ j)) ((mem_restrictTotalDegree _ _ _).mp (g j (v j)).prop)).trans_eq
        (Nat.add_comm ..))
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    funext j
    have hz := congrArg (π j) hv
    rw [he, map_sum, map_zero, sum_eq_single j] at hz
    · rw [map_mul] at hz
      have h := (mul_eq_zero.mp hz).resolve_left (hs j)
      rw [comp_aeval_apply] at h
      exact Subtype.ext ((hg j (v j)).symm.trans h)
    · intro i _ hij
      rw [map_mul, hd i j hij, zero_mul]
    · simp
  have H := LinearMap.finrank_le_finrank_of_injective (f := f.codRestrict W hW)
    (fun _ _ hh => hinj (congrArg Subtype.val hh))
  simpa only [Module.finrank_pi_fintype] using H

/-- The filtered pieces on incomparable component domains fit simultaneously in the
ambient filtration after one fixed degree shift, uniform in the cutoff. -/
theorem sum_component_filtrations_le (x : I → A) (hgen : adjoin k (range x) = ⊤)
    {B : J → Type*} [∀ j, CommRing (B j)] [∀ j, IsDomain (B j)] [∀ j, Algebra k (B j)]
    (π : ∀ j, A →ₐ[k] B j)
    (hinc : ∀ i j, i ≠ j → ¬RingHom.ker (π i).toRingHom ≤ RingHom.ker (π j).toRingHom) :
    ∃ C, ∀ N, ∑ j, finrank k (evalFiltration k (π j ∘ x) N) ≤
      finrank k (evalFiltration k x (N + C)) := by
  obtain ⟨s, hs, hs'⟩ := Cslib.ForMathlib.Ideal.exists_component_separators _ (fun j =>
    RingHom.ker_isPrime (π j).toRingHom) hinc
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top] at hgen
  choose S hS using fun i => hgen (s i)
  exact ⟨_, finrank_separated_sum_le x π S (fun i => hS i ▸ hs i)
    (fun i j hij => hS i ▸ hs' i j hij)⟩

end

variable {k A I : Type*} [CommRing k]

/-- Independent coordinates supply a full polynomial space inside each filtered piece. -/
theorem choose_le_finrank_evalFiltration [StrongRankCondition k] [Finite I]
    [CommRing A] [Algebra k A] {e : ℕ} (x : I → A) (f : Fin e → I)
    (hf : AlgebraicIndependent k (x ∘ f)) (N : ℕ) :
    (N + e).choose e ≤ finrank k (evalFiltration k x N) := by
  let V := restrictTotalDegree (Fin e) k N
  let F := (aeval (R := k) (x ∘ f)).toLinearMap.comp V.subtype
  have hF (v : V) : F v ∈ evalFiltration k x N := by
    refine ⟨rename f v.val, (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_rename_le f _).trans
      ((mem_restrictTotalDegree _ _ _).mp v.prop)), ?_⟩
    exact aeval_rename f x v.val
  have h := LinearMap.finrank_le_finrank_of_injective (f := F.codRestrict _ hF)
    (fun _ _ hh => Subtype.ext (hf (congrArg Subtype.val hh)))
  simpa only [V, finrank_restrictTotalDegree, Fintype.card_fin] using h

/-- Choose independent coordinates from any generating family of a faithful domain algebra,
up to its transcendence degree. -/
theorem exists_independent_coordinates {B : Type*} [CommRing B] [IsDomain B]
    [Algebra k B] [FaithfulSMul k B] {e : ℕ} (y : I → B) (hg : adjoin k (range y) = ⊤)
    (hd : e ≤ trdeg k B) : ∃ f : Fin e → I, AlgebraicIndependent k (y ∘ f) := by
  have : Nontrivial k := (algebraMap k B).domain_nontrivial
  have : Algebra.IsAlgebraic (adjoin k (range y)) B := by
    rw [hg]
    exact ⟨fun b => isAlgebraic_algebraMap (⟨b, trivial⟩ : (⊤ : Subalgebra k B))⟩
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_subset (R := k) (range y)
  obtain ⟨g⟩ : Nonempty (Fin e ↪ s) := Cardinal.lift_mk_le'.mp (by
    simpa [hb.cardinalMk_eq_trdeg] using hd)
  choose idx hidx using fun j : s => hs j.prop
  refine ⟨idx ∘ g, ?_⟩
  convert hb.1.comp g g.injective using 1
  ext i
  exact hidx (g i)

end Cslib.ForMathlib.MvPolynomial
