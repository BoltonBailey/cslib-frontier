/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import CslibFrontier.Foundations.FieldTheory.AbelRuffiniGalois.KummerAndArtinSchreier
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Dedekind–van der Waerden `mod p` Frobenius Cycle-Type Theorem

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
proof of Dedekind's theorem relating the `mod p` irreducible factorization of a monic integer
polynomial `f ∈ ℤ[X]` (unramified at `p`, i.e., `¬ (p : ℤ) ∣ f.discr`) to the cycle type of a
Frobenius automorphism in `Gal(f / ℚ)`.

## Main definitions

* `Cslib.FieldTheory.AbelRuffiniAndGalois.RatSplittingField`: the rational splitting field
  `(f.map (Int.castRingHom ℚ)).SplittingField` of `f ∈ ℤ[X]`.
* `Cslib.FieldTheory.AbelRuffiniAndGalois.cycleTypeOfDegrees`: multiset of degrees `≥ 2` from a
  finite family of degrees.
* `Cslib.FieldTheory.AbelRuffiniAndGalois.IsRootEnumeration`: a bijection from `Fin f.natDegree`
  onto `f.natDegree` distinct roots of `f ∈ ℤ[X]` in an extension field.
* `Cslib.FieldTheory.AbelRuffiniAndGalois.DedekindCycleTypeResult`: bundled `Prop`-valued
  conclusion of Dedekind's `mod p` cycle-type theorem.

## Main results

* `Cslib.FieldTheory.AbelRuffiniAndGalois.monic_eq_prod_X_sub_C_of_roots`: a monic degree-`n`
  polynomial over a field with `n` distinct roots splits as their linear product.
* `Cslib.FieldTheory.AbelRuffiniAndGalois.exists_galRootPermHom`: Galois action on distinct roots
  of a split polynomial as a homomorphism into `Equiv.Perm (Fin n)`.
* `Cslib.FieldTheory.AbelRuffiniAndGalois.dedekind_mod_prime_cycleType`: Dedekind–van der Waerden
  `mod p` Frobenius cycle-type theorem for monic integer polynomials unramified at `p`.

## Implementation notes

* The proof avoids algebraic number theory machinery for Dedekind domains by working directly in
  the finite `ℤ`-algebra `A = ℤ[α₀, …, αₙ₋₁]` inside `RatSplittingField f`: integrality forces
  `A ∩ ℚ = ℤ` and yields a maximal ideal `𝔪` above `p` with finite residue field `κ = A ⧸ 𝔪`,
  after which van der Waerden's CRT-style element lifts the Frobenius map `x ↦ x ^ p` to an element
  of `Gal(L / ℚ)`.
* A single reusable coefficient-lifting lemma (`exists_polynomial_map_eq_of_coeff_mem_range`)
  handles both Frobenius-invariant descent to `(ZMod p)[X]` and Galois-invariant descent to `ℤ[X]`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.AbelRuffiniAndGalois

open scoped BigOperators

/-! ### Definitions and Shared Discriminant / Root-Action Lemmas -/

/-- The rational splitting field `(f.map (Int.castRingHom ℚ)).SplittingField` of `f ∈ ℤ[X]`. -/
abbrev RatSplittingField (f : Polynomial ℤ) : Type :=
  (f.map (Int.castRingHom ℚ)).SplittingField

/-- Multiset of degrees `≥ 2` in a finite family of degrees (matching the `cycleType` convention
that fixed points are omitted). -/
@[expose] def cycleTypeOfDegrees {r : ℕ} (d : Fin r → ℕ) : Multiset ℕ :=
  ((((List.finRange r).map d).filter fun k => decide (2 ≤ k)) : Multiset ℕ)

/-- An enumeration `α : Fin f.natDegree → L` of `f.natDegree` distinct roots of `f ∈ ℤ[X]` in a
field `L`. -/
structure IsRootEnumeration (f : Polynomial ℤ) {L : Type*} [Field L]
    (α : Fin f.natDegree → L) : Prop where
  /-- The enumerated roots are pairwise distinct. -/
  injective : Function.Injective α
  /-- Every enumerated element is a root of `f`. -/
  isRoot : ∀ k : Fin f.natDegree, Polynomial.aeval (α k) f = 0

/-- Conclusion of Dedekind–van der Waerden's `mod p` Frobenius cycle-type theorem for `f ∈ ℤ[X]`
and its `mod p` irreducible factors `g`. -/
structure DedekindCycleTypeResult (f : Polynomial ℤ) {p r : ℕ}
    (g : Fin r → Polynomial (ZMod p)) : Prop where
  /-- `f` admits an enumeration of `f.natDegree` distinct roots in `RatSplittingField f`. -/
  exists_roots : ∃ α : Fin f.natDegree → RatSplittingField f, IsRootEnumeration f α
  /-- For every root enumeration, some `σ ∈ Gal(f / ℚ)` induces a permutation whose cycle type
  equals the multiset of degrees `≥ 2` of the `mod p` factors `g i`. -/
  exists_frob : ∀ α : Fin f.natDegree → RatSplittingField f, IsRootEnumeration f α →
    ∃ (σ : RatSplittingField f ≃ₐ[ℚ] RatSplittingField f)
      (π : Equiv.Perm (Fin f.natDegree)),
      (∀ k : Fin f.natDegree, σ (α k) = α (π k)) ∧
      π.cycleType = cycleTypeOfDegrees (fun i => (g i).natDegree)

/-- If `f ∈ R[X]` is monic and `φ f.discr ≠ 0` in a field `K`, then `f.map φ` is separable. -/
private theorem separable_map_of_discr_ne_zero {R K : Type*} [CommRing R] [Nontrivial R]
    [Field K] (φ : R →+* K) {f : Polynomial R} (hf : f.Monic) (hdiscr : φ f.discr ≠ 0) :
    (f.map φ).Separable := by
  by_cases hdeg0 : f.natDegree = 0
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hf hdeg0, Polynomial.map_one]
    exact Polynomial.separable_one
  · have hf_pos : 0 < f.degree := by
      rw [Polynomial.degree_eq_natDegree hf.ne_zero]
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg0)
    have hmap_res :
        Polynomial.resultant (f.map φ) (f.map φ).derivative f.natDegree (f.natDegree - 1) =
          (-1 : K) ^ (f.natDegree * (f.natDegree - 1) / 2) * φ f.discr := by
      rw [Polynomial.derivative_map, Polynomial.resultant_map_map,
        Polynomial.resultant_deriv hf_pos, hf.leadingCoeff, mul_one, map_mul, map_pow, map_neg,
        map_one]
    have hdeg_map : (f.map φ).natDegree = f.natDegree := hf.natDegree_map φ
    have hderiv_le : (f.map φ).derivative.natDegree ≤ f.natDegree - 1 := by
      rw [← hdeg_map]
      exact Polynomial.natDegree_derivative_le (f.map φ)
    have hres_eq :
        Polynomial.resultant (f.map φ) (f.map φ).derivative f.natDegree (f.natDegree - 1) =
          Polynomial.resultant (f.map φ) (f.map φ).derivative := by
      have hsplit : f.natDegree - 1 =
          (f.map φ).derivative.natDegree + (f.natDegree - 1 - (f.map φ).derivative.natDegree) := by
        omega
      conv_lhs => rw [hsplit]
      rw [Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl]
      have hcoeff : (f.map φ).coeff f.natDegree = 1 := by
        rw [← hdeg_map, ← Polynomial.leadingCoeff, (hf.map φ).leadingCoeff]
      rw [hcoeff, one_pow, one_mul, hdeg_map]
    have hunit : IsUnit (Polynomial.resultant (f.map φ) (f.map φ).derivative) := by
      refine IsUnit.mk0 _ ?_
      rw [← hres_eq, hmap_res]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hdiscr
    exact (Polynomial.isUnit_resultant_iff_isCoprime (hf.map φ)).mp hunit

/-- A monic polynomial of degree `n` over a field with `n` distinct roots `α : Fin n → K` equals
`∏ k, (X - C (α k))`. -/
theorem monic_eq_prod_X_sub_C_of_roots {K : Type*} [Field K] {f : Polynomial K}
    (hf : f.Monic) {n : ℕ} (hdeg : f.natDegree = n)
    (α : Fin n → K) (hinj : Function.Injective α) (hroot : ∀ k : Fin n, f.eval (α k) = 0) :
    f = ∏ k : Fin n, (Polynomial.X - Polynomial.C (α k)) := by
  have hprod_mon : (∏ k : Fin n, (Polynomial.X - Polynomial.C (α k))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hprod_deg : (∏ k : Fin n, (Polynomial.X - Polynomial.C (α k))).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _,
      Finset.sum_congr rfl fun _ _ => Polynomial.natDegree_X_sub_C _,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hdvd : (∏ k : Fin n, (Polynomial.X - Polynomial.C (α k))) ∣ f := by
    refine Finset.prod_dvd_of_coprime ?_ fun k _ => Polynomial.dvd_iff_isRoot.mpr (hroot k)
    intro i _ j _ hne
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.mpr fun h => hne (hinj h)))
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hprod_mon hf hdvd
    (hdeg.trans hprod_deg.symm).le

/-- Given `n` distinct roots `α : Fin n → L` factoring `f.map (algebraMap K L)`, construct the
Galois root-permutation homomorphism `ρ : Gal(L / K) →* Equiv.Perm (Fin n)`. -/
theorem exists_galRootPermHom {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {f : Polynomial K} (α : Fin n → L) (hα_inj : Function.Injective α)
    (hfac : f.map (algebraMap K L) = ∏ k : Fin n, (Polynomial.X - Polynomial.C (α k))) :
    ∃ ρ : (L ≃ₐ[K] L) →* Equiv.Perm (Fin n), ∀ σ k, σ (α k) = α (ρ σ k) := by
  have hex : ∀ (σ : L ≃ₐ[K] L) (k : Fin n), ∃ j : Fin n, σ (α k) = α j := fun σ k => by
    have hrt : (f.map (algebraMap K L)).eval (σ (α k)) = 0 := by
      have h0 : Polynomial.aeval (α k) f = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hfac, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, h0, map_zero]
    obtain ⟨j, _, hj⟩ := exists_eq_of_eval_prod_X_sub_C_eq_zero (hfac ▸ hrt)
    exact ⟨j, hj⟩
  let pf : (L ≃ₐ[K] L) → Fin n → Fin n := fun σ k => (hex σ k).choose
  have hspec : ∀ σ k, σ (α k) = α (pf σ k) := fun σ k => (hex σ k).choose_spec
  refine ⟨
    { toFun := fun σ =>
        { toFun := pf σ
          invFun := pf σ⁻¹
          left_inv := fun k => hα_inj <| by
            rw [← hspec, ← hspec, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
          right_inv := fun k => hα_inj <| by
            rw [← hspec, ← hspec, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] }
      map_one' := Equiv.Perm.ext fun k => hα_inj <| by
        change α (pf 1 k) = α k
        rw [← hspec, AlgEquiv.one_apply]
      map_mul' := fun σ τ => Equiv.Perm.ext fun k => hα_inj <| by
        change α (pf (σ * τ) k) = α (pf σ (pf τ k))
        rw [← hspec, ← hspec, ← hspec, AlgEquiv.mul_apply] },
    hspec⟩

/-! ### Frobenius Orbits, Partition Cycle Types, and van der Waerden Lift -/

section DedekindHelpers

private theorem exists_polynomial_map_eq_of_coeff_mem_range {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (h : Polynomial S) (hcoeff : ∀ m : ℕ, ∃ c : R, φ c = h.coeff m) :
    ∃ h₀ : Polynomial R, h₀.map φ = h := by
  let h₀ : Polynomial R :=
    ∑ m ∈ Finset.range (h.natDegree + 1), Polynomial.C (hcoeff m).choose * Polynomial.X ^ m
  refine ⟨h₀, ?_⟩
  ext m
  dsimp only [h₀]
  rw [Polynomial.map_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m ≤ h.natDegree
  · rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte]
      exact (hcoeff m).choose_spec
    · intro i _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine (Finset.sum_eq_zero fun i hi => ?_).trans
      (Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hm)).symm
    have hi_lt : i < h.natDegree + 1 := Finset.mem_range.mp hi
    have hne : m ≠ i := by omega
    simp [hne]

section FrobeniusOrbitHelpers

variable {p : ℕ} [Fact p.Prime] {κ : Type*} [Field κ] [CharP κ p]

private theorem eval_pow_char_eq_eval_pow {P : Polynomial κ} (hP : P.map (frobenius κ p) = P)
    (x : κ) :
    P.eval (x ^ p) = (P.eval x) ^ p := by
  calc
    P.eval (x ^ p) = (P.map (frobenius κ p)).eval (frobenius κ p x) := by rw [hP, frobenius_def]
    _ = P.eval₂ (frobenius κ p) (frobenius κ p x) := Polynomial.eval_map _ _
    _ = frobenius κ p (P.eval x) := (Polynomial.hom_eval₂ P (RingHom.id κ) (frobenius κ p) x).symm
    _ = (P.eval x) ^ p := rfl

private theorem exists_frob_cycle_on_block [Algebra (ZMod p) κ] {g : Polynomial (ZMod p)}
    (hg_mon : g.Monic) (hg_irr : Irreducible g) {n : ℕ} {α : Fin n → κ}
    {π : Equiv.Perm (Fin n)} (hfrob : ∀ k : Fin n, α (π k) = (α k) ^ p)
    {B : Finset (Fin n)} (hB : ∀ k : Fin n, k ∈ B ↔ Polynomial.aeval (α k) g = 0)
    (hB_card : B.card = g.natDegree) :
    (∀ k ∈ B, π k ∈ B) ∧
    (∃ k₀ ∈ B, ∀ k ∈ B, ∃ j < g.natDegree, (π ^ j) k₀ = k) := by
  have hp : p.Prime := Fact.out
  -- Step 1: `B` is `π`-invariant because `g ∈ (ZMod p)[X]` is Frobenius-fixed.
  have hinv : ∀ k ∈ B, π k ∈ B := by
    intro k hk
    rw [hB] at hk ⊢
    rw [hfrob k]
    have hmap_frob : (g.map (algebraMap (ZMod p) κ)).map (frobenius κ p) =
        g.map (algebraMap (ZMod p) κ) := by
      rw [Polynomial.map_map]
      congr 1
      ext a
      simp only [RingHom.comp_apply, frobenius_def, ← map_pow, ZMod.pow_card]
    have hpow_g : Polynomial.aeval ((α k) ^ p) g = (Polynomial.aeval (α k) g) ^ p := by
      simpa only [Polynomial.aeval_def, ← Polynomial.eval_map] using
        eval_pow_char_eq_eval_pow hmap_frob (α k)
    rw [hpow_g, hk, zero_pow hp.ne_zero]
  have hd_pos : 1 ≤ g.natDegree := by
    by_contra h0
    have hd0 : g.natDegree = 0 := by omega
    refine hg_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr ?_)
    rw [Polynomial.degree_eq_natDegree hg_mon.ne_zero, hd0]
    rfl
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  refine ⟨hinv, k₀, hk₀, ?_⟩
  have hmin : minpoly (ZMod p) (α k₀) = g :=
    (minpoly.eq_of_irreducible_of_monic hg_irr ((hB k₀).mp hk₀) hg_mon).symm
  -- Step 2: Find the minimal positive period `e` of `k₀` under `π` inside `B`.
  have horb_mem : ∀ j : ℕ, (π ^ j) k₀ ∈ B := by
    intro j
    induction j with
    | zero => simpa only [pow_zero, Equiv.Perm.coe_one, id_eq] using hk₀
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
      exact hinv _ ih
  have hfrob_pow : ∀ j : ℕ, α ((π ^ j) k₀) = (α k₀) ^ (p ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, hfrob, ih, ← pow_mul, ← pow_succ]
  have hex_ret : ∃ e : ℕ, 1 ≤ e ∧ (π ^ e) k₀ = k₀ :=
    ⟨orderOf π, orderOf_pos_iff.mpr (isOfFinOrder_of_finite π), by
      rw [pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]⟩
  have : DecidablePred (fun e : ℕ => 1 ≤ e ∧ (π ^ e) k₀ = k₀) := Classical.decPred _
  set e := Nat.find hex_ret
  have he_spec : 1 ≤ e ∧ (π ^ e) k₀ = k₀ := Nat.find_spec hex_ret
  have he_min : ∀ m : ℕ, 1 ≤ m → m < e → (π ^ m) k₀ ≠ k₀ := fun m hm1 hmlt hEq =>
    Nat.find_min hex_ret hmlt ⟨hm1, hEq⟩
  have hinj_orb : ∀ i < e, ∀ j < e, (π ^ i) k₀ = (π ^ j) k₀ → i = j := by
    intro i hi j hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiff : (π ^ (j - i)) k₀ = k₀ := by
        apply (π ^ i).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), heq]
      exact he_min (j - i) (by omega) (by omega) hdiff
    · have hdiff : (π ^ (i - j)) k₀ = k₀ := by
        apply (π ^ j).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt), heq.symm]
      exact he_min (i - j) (by omega) (by omega) hdiff
  -- Step 3: `h = ∏_{j < e} (X - C (α ((π ^ j) k₀)))` is Frobenius-invariant, so it descends to
  -- `(ZMod p)[X]` and is divisible by `g = minpoly (ZMod p) (α k₀)`, forcing `e = g.natDegree`.
  let h : Polynomial κ := ∏ j ∈ Finset.range e, (Polynomial.X - Polynomial.C (α ((π ^ j) k₀)))
  have hh_frob : h.map (frobenius κ p) = h := by
    dsimp only [h]
    rw [Polynomial.map_prod]
    have hterm : ∀ j ∈ Finset.range e,
        (Polynomial.X - Polynomial.C (α ((π ^ j) k₀))).map (frobenius κ p) =
          Polynomial.X - Polynomial.C (α ((π ^ (j + 1)) k₀)) := fun j _ => by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, frobenius_def,
        hfrob_pow j, hfrob_pow (j + 1), ← pow_mul, ← pow_succ]
    rw [Finset.prod_congr rfl hterm]
    have h1 := Finset.prod_range_succ'
      (fun j => Polynomial.X - Polynomial.C (α ((π ^ j) k₀))) e
    have h2 := Finset.prod_range_succ
      (fun j => Polynomial.X - Polynomial.C (α ((π ^ j) k₀))) e
    have h0e : (Polynomial.X - Polynomial.C (α ((π ^ e) k₀))) =
        Polynomial.X - Polynomial.C (α ((π ^ 0) k₀)) := by
      rw [he_spec.right, pow_zero, Equiv.Perm.coe_one, id_eq]
    rw [h0e] at h2
    exact mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero _) (h1.symm.trans h2)
  have hfixed_mem : ∀ c : κ, c ^ p = c → ∃ z : ZMod p, algebraMap (ZMod p) κ z = c := by
    intro c hc
    have hpoly : (Polynomial.X ^ p - Polynomial.X : Polynomial κ) =
        ∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (0 + (j : κ))) := by
      have h1 := (artinSchreierPoly_dichotomy (K := κ) (p := p) 0).eq_prod_of_root 0
        (by simp [zero_pow hp.ne_zero])
      simpa only [artinSchreierPoly, map_zero, sub_zero] using h1
    have hrt : (∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (0 + (j : κ)))).eval c = 0 := by
      rw [← hpoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hc, sub_self]
    obtain ⟨j, _, hj⟩ := exists_eq_of_eval_prod_X_sub_C_eq_zero hrt
    refine ⟨(j : ZMod p), ?_⟩
    rw [hj, zero_add]
    simp
  obtain ⟨h₀, hh₀_map⟩ := exists_polynomial_map_eq_of_coeff_mem_range (algebraMap (ZMod p) κ) h
    fun m => hfixed_mem (h.coeff m) <| by
      have h1 := congrArg (fun q : Polynomial κ => q.coeff m) hh_frob
      rwa [Polynomial.coeff_map, frobenius_def] at h1
  have hh_deg : h.natDegree = e := by
    dsimp only [h]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hh₀_deg : h₀.natDegree = e := by rw [← hh_deg, ← hh₀_map, Polynomial.natDegree_map]
  have hh₀_ne : h₀ ≠ 0 := fun hzero => by
    have hmon : h.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    rw [hzero, Polynomial.map_zero] at hh₀_map
    exact hmon.ne_zero hh₀_map.symm
  have hh₀_root : Polynomial.aeval (α k₀) h₀ = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hh₀_map]
    dsimp only [h]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr he_spec.left) (by simp)
  have hd_le_e : g.natDegree ≤ e := by
    rw [← hh₀_deg]
    exact Polynomial.natDegree_le_of_dvd (hmin ▸ minpoly.dvd (ZMod p) (α k₀) hh₀_root) hh₀_ne
  let orbSet : Finset (Fin n) := (Finset.range e).image fun j => (π ^ j) k₀
  have horb_sub : orbSet ⊆ B := fun _ hk => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
    exact horb_mem j
  have horb_card : orbSet.card = e := by
    rw [Finset.card_image_of_injOn (fun i hi j hj heq =>
      hinj_orb i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) heq), Finset.card_range]
  have he_le_d : e ≤ g.natDegree := by
    rw [← horb_card, ← hB_card]
    exact Finset.card_le_card horb_sub
  have he_eq : e = g.natDegree := le_antisymm he_le_d hd_le_e
  have horb_eq : orbSet = B := Finset.eq_of_subset_of_card_le horb_sub (by omega)
  intro k hk
  rw [← horb_eq] at hk
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
  exact ⟨j, he_eq ▸ Finset.mem_range.mp hj, rfl⟩

end FrobeniusOrbitHelpers

private theorem perm_cycleType_of_partition_cycles {n r : ℕ} (π : Equiv.Perm (Fin n))
    (B : Fin r → Finset (Fin n)) (hcover : ∀ k : Fin n, ∃ i : Fin r, k ∈ B i)
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (B i) (B j))
    (hinv : ∀ i : Fin r, ∀ k ∈ B i, π k ∈ B i)
    (hcyc : ∀ i : Fin r, (B i).Nonempty →
      ∃ k₀ ∈ B i, ∀ k ∈ B i, ∃ j < (B i).card, (π ^ j) k₀ = k) :
    π.cycleType = cycleTypeOfDegrees (fun i => (B i).card) := by
  -- Step 1: Restrict `π` to each block `B i` as a pairwise-disjoint family `c i`.
  have hinv_iff : ∀ (i : Fin r) (k : Fin n), π k ∈ B i ↔ k ∈ B i := by
    intro i k
    constructor
    · intro hpk
      obtain ⟨j, hkj⟩ := hcover k
      by_contra hki
      have hne : i ≠ j := fun h => hki (h ▸ hkj)
      exact Finset.disjoint_left.mp (hdisj i j hne) hpk (hinv j k hkj)
    · exact hinv i k
  have hinv_symm : ∀ (i : Fin r) (k : Fin n), π.symm k ∈ B i ↔ k ∈ B i := fun i k => by
    simpa only [Equiv.apply_symm_apply] using (hinv_iff i (π.symm k)).symm
  let c : Fin r → Equiv.Perm (Fin n) := fun i =>
    { toFun := fun k => if k ∈ B i then π k else k
      invFun := fun k => if k ∈ B i then π.symm k else k
      left_inv := fun k => by
        by_cases hk : k ∈ B i
        · simp [hk, hinv i k hk]
        · simp [hk]
      right_inv := fun k => by
        by_cases hk : k ∈ B i
        · simp [hk, (hinv_symm i k).mpr hk]
        · simp [hk] }
  have hc_disj : Pairwise fun i j : Fin r => Equiv.Perm.Disjoint (c i) (c j) := by
    intro i j hne k
    by_cases hki : k ∈ B i
    · right
      have hkj : k ∉ B j := Finset.disjoint_left.mp (hdisj i j hne) hki
      simp [c, hkj]
    · left
      simp [c, hki]
  have hcomm : Set.Pairwise (↑(Finset.univ : Finset (Fin r)) : Set (Fin r))
      fun i j => Commute (c i) (c j) :=
    fun _ _ _ _ hne => (hc_disj hne).commute
  -- Step 2: Verify `∏ i, c i = π`.
  have hprod_eq : Finset.univ.noncommProd c hcomm = π := by
    ext k
    obtain ⟨i₀, hki₀⟩ := hcover k
    have hrest : ∀ j ∈ (Finset.univ : Finset (Fin r)).erase i₀, c j k = k := fun j hj => by
      have hnot : k ∉ B j :=
        Finset.disjoint_right.mp (hdisj j i₀ (Finset.ne_of_mem_erase hj)) hki₀
      simp [c, hnot]
    have hsplit : Finset.univ.noncommProd c hcomm =
        c i₀ * ((Finset.univ : Finset (Fin r)).erase i₀).noncommProd c
          (hcomm.mono fun _ _ => Finset.mem_univ _) := by
      have hins : insert i₀ ((Finset.univ : Finset (Fin r)).erase i₀) = Finset.univ :=
        Finset.insert_erase (Finset.mem_univ i₀)
      have h1 := Finset.noncommProd_insert_of_notMem ((Finset.univ : Finset (Fin r)).erase i₀) i₀ c
        (by simpa only [hins] using hcomm) (Finset.notMem_erase i₀ _)
      simpa only [hins] using h1
    rw [hsplit, Equiv.Perm.mul_apply]
    have hind : ∀ (s : Finset (Fin r)) (hs : Set.Pairwise (s : Set (Fin r))
        fun a b => Commute (c a) (c b)), (∀ j ∈ s, c j k = k) →
        (s.noncommProd c hs) k = k := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        intro _ _
        simp
      | cons a s hnot ih =>
        intro hs hfix
        rw [Finset.noncommProd_cons, Equiv.Perm.mul_apply,
          ih _ (fun j hj => hfix j (Finset.mem_cons_of_mem hj)),
          hfix a (Finset.mem_cons_self a s)]
    rw [hind _ _ hrest]
    simp [c, hki₀]
  -- Step 3: Compute `(c i).cycleType` on each block `B i` and sum disjoint cycle types.
  have hct_each : ∀ i : Fin r,
      (c i).cycleType = if 2 ≤ (B i).card then {(B i).card} else 0 := by
    intro i
    split_ifs with h2
    · obtain ⟨k₀, hk₀, hreach⟩ := hcyc i (Finset.card_pos.mp (by omega))
      have hc_pow : ∀ j : ℕ, ∀ k ∈ B i, ((c i) ^ j) k = (π ^ j) k := by
        intro j
        induction j with
        | zero =>
          intro _ _
          simp
        | succ j ih =>
          intro k hk
          rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih k hk,
            pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
          have hmem : (π ^ j) k ∈ B i := by
            clear ih
            induction j with
            | zero => simpa using hk
            | succ t iht =>
              rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
              exact hinv i _ iht
          simp [c, hmem]
      have hsupp : (c i).supportFinset = B i := by
        ext k
        rw [Equiv.Perm.mem_supportFinset_iff]
        constructor
        · intro hne
          by_contra hnot
          exact hne (by simp [c, hnot])
        · -- If `c i k = k`, transitivity on `B i` forces `B i ⊆ {k}`, contradicting `2 ≤ |B i|`.
          intro hk hfix
          have hπk : π k = k := by simpa [c, hk] using hfix
          have hπk_pow : ∀ j : ℕ, (π ^ j) k = k := fun j => by
            induction j with
            | zero => simp
            | succ j ih => rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih, hπk]
          obtain ⟨j₀, _, hj₀⟩ := hreach k hk
          have hk₀_eq : k₀ = k := by
            have h2 : π k₀ = k₀ := (π ^ j₀).injective <| by
              rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, hj₀, hπk]
            have h3 : ∀ t : ℕ, (π ^ t) k₀ = k₀ := fun t => by
              induction t with
              | zero => simp
              | succ t iht => rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, iht, h2]
            rwa [h3 j₀] at hj₀
          have hsub : B i ⊆ {k} := fun y hy => by
            obtain ⟨j, _, rfl⟩ := hreach y hy
            rw [hk₀_eq, hπk_pow j, Finset.mem_singleton]
          have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton k)
          omega
      have hisCyc : (c i).IsCycle := by
        refine ⟨k₀, ?_, fun y hy => ?_⟩
        · rw [← Equiv.Perm.mem_supportFinset_iff, hsupp]
          exact hk₀
        · rw [← Equiv.Perm.mem_supportFinset_iff, hsupp] at hy
          obtain ⟨j, _, rfl⟩ := hreach y hy
          exact ⟨(j : ℤ), by rw [zpow_natCast, hc_pow j k₀ hk₀]⟩
      rw [hisCyc.cycleType, hsupp]
    · have hci1 : c i = 1 := by
        refine Equiv.Perm.ext fun k => ?_
        by_cases hk : k ∈ B i
        · have hcard1 : (B i).card = 1 := by
            have hpos : 1 ≤ (B i).card := Finset.card_pos.mpr ⟨k, hk⟩
            omega
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
          have hky : k = y := Finset.mem_singleton.mp (hy ▸ hk)
          have hπy : π k = y := Finset.mem_singleton.mp (hy ▸ hinv i k hk)
          subst hky
          simp [c, hk, hπy]
        · simp [c, hk]
      rw [hci1, Equiv.Perm.cycleType_one]
  rw [← hprod_eq, Equiv.Perm.Disjoint.cycleType_noncommProd
    (fun _ _ _ _ hne => hc_disj hne) hcomm]
  simp only [hct_each]
  have hsum_ms : ∀ l : List (Fin r),
      (l.map fun i => if 2 ≤ (B i).card then ({(B i).card} : Multiset ℕ) else 0).sum =
        (((l.map fun i => (B i).card).filter fun d => decide (2 ≤ d)) : Multiset ℕ) := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      by_cases h2 : 2 ≤ (B i).card
      · simp [h2]
      · simp [h2]
  have hfin_eq : (∑ i : Fin r, if 2 ≤ (B i).card then ({(B i).card} : Multiset ℕ) else 0) =
      ((List.finRange r).map fun i =>
        if 2 ≤ (B i).card then ({(B i).card} : Multiset ℕ) else 0).sum := by
    have hto : (List.finRange r).toFinset = (Finset.univ : Finset (Fin r)) := by
      ext x
      simp
    rw [← hto, List.sum_toFinset _ (List.nodup_finRange r)]
  rw [hfin_eq, hsum_ms]
  rfl

private theorem exists_rootEnumeration_ratSplittingField {f : Polynomial ℤ} (hf : f.Monic)
    (hfQ_sep : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ α : Fin f.natDegree → RatSplittingField f, IsRootEnumeration f α := by
  let fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  let L := RatSplittingField f
  have hsplitL : (fQ.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits fQ
  have hroots_card : (fQ.map (algebraMap ℚ L)).roots.card = f.natDegree := by
    rw [Polynomial.splits_iff_card_roots.mp hsplitL, Polynomial.natDegree_map, hf.natDegree_map]
  have : DecidableEq L := Classical.decEq L
  have hcard_fs : (fQ.map (algebraMap ℚ L)).roots.toFinset.card = f.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hfQ_sep.map), hroots_card]
  let e := (fQ.map (algebraMap ℚ L)).roots.toFinset.equivFinOfCardEq hcard_fs
  refine ⟨fun k => (e.symm k).val, fun _ _ heq => e.symm.injective (Subtype.ext heq), fun k => ?_⟩
  have hrt : (fQ.map (algebraMap ℚ L)).eval (e.symm k).val = 0 :=
    (Polynomial.mem_roots ((hf.map _).map _).ne_zero).mp
      (Multiset.mem_toFinset.mp (e.symm k).property)
  have hmap : f.map (algebraMap ℤ (RatSplittingField f)) = fQ.map (algebraMap ℚ L) := by
    rw [Polynomial.map_map]
    exact congrArg (fun φ => f.map φ) (RingHom.ext_int _ _)
  rw [Polynomial.aeval_def, ← Polynomial.eval_map]
  exact (congrArg (Polynomial.eval (e.symm k).val) hmap).trans hrt

/-- For the subring `A = ℤ[α₀, …, αₙ₋₁] ⊆ L` generated by the roots of a monic `f ∈ ℤ[X]`, every
element of `A` is integral over `ℤ`, hence `A ∩ ℚ = ℤ` and any prime `p` lies in a maximal ideal
`𝔪` of `A`. -/
private theorem exists_maximal_ideal_above_prime {f : Polynomial ℤ} (hf : f.Monic)
    {L : Type*} [Field L] [CharZero L]
    {α : Fin f.natDegree → L} (hα_root : ∀ k, Polynomial.aeval (α k) f = 0)
    {p : ℕ} (hp : p.Prime) :
    (∀ q : ℚ, algebraMap ℚ L q ∈ Subring.closure (Set.range α) → ∃ z : ℤ, (z : ℚ) = q) ∧
    ∃ 𝔪 : Ideal (Subring.closure (Set.range α)),
      𝔪.IsMaximal ∧ ((p : ℤ) : Subring.closure (Set.range α)) ∈ 𝔪 := by
  let A : Subring L := Subring.closure (Set.range α)
  have hA_int : ∀ x : A, IsIntegral ℤ x.val := fun x =>
    Subring.closure_induction
      (fun _ ⟨k, hk⟩ => hk ▸ ⟨f, hf, hα_root k⟩)
      isIntegral_zero isIntegral_one
      (fun _ _ _ _ ih1 ih2 => ih1.add ih2)
      (fun _ _ ih => ih.neg)
      (fun _ _ _ _ ih1 ih2 => ih1.mul ih2) x.property
  have hA_cap_Q : ∀ q : ℚ, algebraMap ℚ L q ∈ A → ∃ z : ℤ, (z : ℚ) = q := by
    intro q hqA
    obtain ⟨P, hP_mon, hP_root⟩ := hA_int ⟨algebraMap ℚ L q, hqA⟩
    have hP_Q : Polynomial.aeval q P = 0 := by
      apply (algebraMap ℚ L).injective
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
      exact hP_root
    exact IsIntegrallyClosed.isIntegral_iff.mp ⟨P, hP_mon, hP_Q⟩
  have hp_not_unit : ¬ IsUnit ((p : ℤ) : A) := by
    intro hu
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    have hvL : (p : L) * v.val = 1 := by
      simpa only [Subring.coe_mul, Subring.coe_one, Int.cast_natCast, Subring.coe_natCast] using
        congrArg Subtype.val hv
    have hveq : v.val = algebraMap ℚ L ((p : ℚ)⁻¹) := by
      rw [map_inv₀, map_natCast]
      exact eq_inv_of_mul_eq_one_right hvL
    obtain ⟨z, hz⟩ := hA_cap_Q (p : ℚ)⁻¹ (hveq ▸ v.property)
    have hzmul : (z : ℚ) * (p : ℚ) = 1 := by
      rw [hz, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
    have hz_int : z * (p : ℤ) = 1 := by exact_mod_cast hzmul
    have hdvd1 : (p : ℤ) ∣ 1 := ⟨z, by linarith⟩
    have hle := Int.le_of_dvd (by decide) hdvd1
    have hp2 := hp.two_le
    omega
  have hspan_ne_top : Ideal.span {((p : ℤ) : A)} ≠ ⊤ := fun htop =>
    hp_not_unit (Ideal.span_singleton_eq_top.mp htop)
  obtain ⟨𝔪, h𝔪_max, hp_le⟩ := Ideal.exists_le_maximal _ hspan_ne_top
  exact ⟨hA_cap_Q, 𝔪, h𝔪_max, hp_le (Ideal.subset_span rfl)⟩

/-- Van der Waerden's Galois lift of Frobenius: given a maximal ideal `𝔪` above `p` in
`A = ℤ[α₀, …, αₙ₋₁] ⊆ L` with finite residue field `κ = A ⧸ 𝔪` of characteristic `p`, there exists
`σ ∈ Gal(L / ℚ)` fixing `𝔪` and inducing `x ↦ x ^ p` on `κ`. -/
private theorem exists_frobenius_lift_of_maximal_ideal {f : Polynomial ℤ}
    {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    {α : Fin f.natDegree → L}
    {πOf : (L ≃ₐ[ℚ] L) →* Equiv.Perm (Fin f.natDegree)}
    (hπFun_spec : ∀ σ k, σ (α k) = α (πOf σ k))
    (hA_cap_Q : ∀ q : ℚ, algebraMap ℚ L q ∈ Subring.closure (Set.range α) → ∃ z : ℤ, (z : ℚ) = q)
    {p : ℕ} [Fact p.Prime]
    (𝔪 : Ideal (Subring.closure (Set.range α))) (h𝔪_max : 𝔪.IsMaximal)
    [CharP (Subring.closure (Set.range α) ⧸ 𝔪) p]
    [Finite (Subring.closure (Set.range α) ⧸ 𝔪)] :
    ∃ σ : L ≃ₐ[ℚ] L,
      ∀ k : Fin f.natDegree,
        Ideal.Quotient.mk 𝔪 (⟨α (πOf σ k), Subring.subset_closure ⟨πOf σ k, rfl⟩⟩ :
          Subring.closure (Set.range α)) =
          (Ideal.Quotient.mk 𝔪 (⟨α k, Subring.subset_closure ⟨k, rfl⟩⟩ :
            Subring.closure (Set.range α))) ^ p := by
  have hp : p.Prime := Fact.out
  let A : Subring L := Subring.closure (Set.range α)
  let : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let κ := A ⧸ 𝔪
  let πA : A →+* κ := Ideal.Quotient.mk 𝔪
  let αA : Fin f.natDegree → A := fun k => ⟨α k, Subring.subset_closure ⟨k, rfl⟩⟩
  -- Step 1: Restrict `Gal(L / ℚ)` to ring automorphisms `σA : A ≃+* A`.
  have hσ_mem_A : ∀ (σ : L ≃ₐ[ℚ] L) (x : A), σ x.val ∈ A := fun σ x =>
    Subring.closure_induction
      (fun _ ⟨k, hk⟩ => hk ▸ hπFun_spec σ k ▸ Subring.subset_closure ⟨πOf σ k, rfl⟩)
      (by
        rw [map_zero]
        exact zero_mem A)
      (by
        rw [map_one]
        exact one_mem A)
      (fun _ _ _ _ ih1 ih2 => by
        rw [map_add]
        exact add_mem ih1 ih2)
      (fun _ _ ih => by
        rw [map_neg]
        exact neg_mem ih)
      (fun _ _ _ _ ih1 ih2 => by
        rw [map_mul]
        exact mul_mem ih1 ih2) x.property
  let σA : (L ≃ₐ[ℚ] L) → (A ≃+* A) := fun σ =>
    { toFun := fun x => ⟨σ x.val, hσ_mem_A σ x⟩
      invFun := fun x => ⟨σ⁻¹ x.val, hσ_mem_A σ⁻¹ x⟩
      left_inv := fun x => Subtype.ext <| by
        change σ⁻¹ (σ x.val) = x.val
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      right_inv := fun x => Subtype.ext <| by
        change σ (σ⁻¹ x.val) = x.val
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
      map_mul' := fun x y => Subtype.ext (map_mul σ x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add σ x.val y.val) }
  -- Step 2: Build a CRT element `y ∈ A` reducing to a generator `θu` of `κˣ` mod `𝔪` and to `0`
  -- mod every conjugate maximal ideal `𝔫 ≠ 𝔪`.
  have : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite _
  have : DecidableEq (Ideal A) := Classical.decEq (Ideal A)
  let Sother : Finset (Ideal A) :=
    (Finset.univ.image fun σ : L ≃ₐ[ℚ] L => Ideal.map (σA σ).toRingHom 𝔪).erase 𝔪
  have hsep_ex : ∀ 𝔫 ∈ Sother, ∃ v : A, v ∈ 𝔫 ∧ 1 - v ∈ 𝔪 := by
    intro 𝔫 h𝔫
    have hne : 𝔫 ≠ 𝔪 := Finset.ne_of_mem_erase h𝔫
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h𝔫)
    have hmax_𝔫 : (Ideal.map (σA σ).toRingHom 𝔪).IsMaximal :=
      Ideal.map_isMaximal_of_equiv (σA σ)
    have hsup : 𝔪 ⊔ Ideal.map (σA σ).toRingHom 𝔪 = ⊤ := by
      by_contra hnt
      have heq := h𝔪_max.eq_of_le hnt le_sup_left
      exact hne (hmax_𝔫.eq_of_le h𝔪_max.ne_top (le_sup_right.trans heq.symm.le))
    obtain ⟨m, hm, v, hv, hmv⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : A) ∈ _)
    exact ⟨v, hv, (by linear_combination -hmv : 1 - v = m) ▸ hm⟩
  have : Finite κˣ := Finite.of_injective Units.val Units.val_injective
  obtain ⟨θu, hθu⟩ := (inferInstance : IsCyclic κˣ)
  obtain ⟨θ, hθ⟩ := Ideal.Quotient.mk_surjective θu.val
  let y : A := θ * ∏ 𝔫 ∈ Sother.attach, (hsep_ex 𝔫.val 𝔫.property).choose
  have hπy : πA y = θu.val := by
    dsimp only [y]
    rw [map_mul, map_prod]
    have h1 : ∀ 𝔫 ∈ Sother.attach, πA (hsep_ex 𝔫.val 𝔫.property).choose = 1 := fun 𝔫 _ => by
      have h0 : πA (1 - (hsep_ex 𝔫.val 𝔫.property).choose) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (hsep_ex 𝔫.val 𝔫.property).choose_spec.right
      rw [map_sub, map_one, sub_eq_zero] at h0
      exact h0.symm
    rw [Finset.prod_congr rfl h1, Finset.prod_const_one, mul_one]
    exact hθ
  have hy_in_other : ∀ 𝔫 ∈ Sother, y ∈ 𝔫 := by
    intro 𝔫 h𝔫
    dsimp only [y]
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem
      (fun x : {x // x ∈ Sother} => (hsep_ex x.val x.property).choose)
      (Finset.mem_attach Sother ⟨𝔫, h𝔫⟩)
    rw [ht, ← mul_assoc, mul_comm θ, mul_assoc]
    exact Ideal.mul_mem_right _ 𝔫 (hsep_ex 𝔫 h𝔫).choose_spec.left
  -- Step 3: Form the Galois-invariant polynomial `QA = ∏ σ, (X - C (σA σ y)) ∈ ℤ[X]`, so
  -- `θu ^ p` is a root of `QA mod 𝔪`, giving `σ` with `πA (σA σ y) = θu ^ p`.
  let QL : Polynomial L := ∏ σ : L ≃ₐ[ℚ] L, (Polynomial.X - Polynomial.C (σ y.val))
  let QA : Polynomial A := ∏ σ : L ≃ₐ[ℚ] L, (Polynomial.X - Polynomial.C (σA σ y))
  have hQA_sub : QA.map A.subtype = QL := by
    dsimp only [QA, QL]
    rw [Polynomial.map_prod]
    exact Finset.prod_congr rfl fun σ _ => by simp [σA]
  have hQL_fix : ∀ τ : L ≃ₐ[ℚ] L, QL.map τ.toRingHom = QL := fun τ => by
    dsimp only [QL]
    rw [Polynomial.map_prod]
    have hterm : ∀ σ : L ≃ₐ[ℚ] L,
        (Polynomial.X - Polynomial.C (σ y.val)).map τ.toRingHom =
          Polynomial.X - Polynomial.C ((τ * σ) y.val) := fun σ => by simp [AlgEquiv.mul_apply]
    rw [Finset.prod_congr rfl fun σ _ => hterm σ]
    exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl
  obtain ⟨QZ, hQZ_map⟩ := exists_polynomial_map_eq_of_coeff_mem_range (Int.castRingHom A) QA
    fun m => by
      have hfix_c : ∀ τ : L ≃ₐ[ℚ] L, τ (QL.coeff m) = QL.coeff m := fun τ => by
        have h1 := congrArg (fun P : Polynomial L => P.coeff m) (hQL_fix τ)
        rwa [Polynomial.coeff_map] at h1
      obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := L)
        (QL.coeff m)).mpr hfix_c
      have hq_inA : algebraMap ℚ L q ∈ A := by
        rw [hq, ← hQA_sub, Polynomial.coeff_map]
        exact (QA.coeff m).property
      obtain ⟨z, hz⟩ := hA_cap_Q q hq_inA
      refine ⟨z, Subtype.ext ?_⟩
      have h1 : (QA.coeff m).val = QL.coeff m := by
        rw [← hQA_sub, Polynomial.coeff_map]
        rfl
      rw [h1, ← hq, ← hz]
      simp
  have hQZ_root_y : Polynomial.eval y QA = 0 := by
    dsimp only [QA]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : L ≃ₐ[ℚ] L)) (by simp [σA])
  have hQZ_root_θ : Polynomial.eval θu.val (QA.map πA) = 0 := by
    rw [← hπy, Polynomial.eval_map]
    have hhom : Polynomial.eval₂ πA (πA y) QA = πA (Polynomial.eval y QA) :=
      (Polynomial.hom_eval₂ QA (RingHom.id A) πA y).symm
    rw [hhom, hQZ_root_y, map_zero]
  have hQZ_root_θp : Polynomial.eval (θu.val ^ p) (QA.map πA) = 0 := by
    have hmap_frob : (QA.map πA).map (frobenius κ p) = QA.map πA := by
      rw [← hQZ_map, Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
      congr 1
      exact RingHom.ext_int _ _
    rw [eval_pow_char_eq_eval_pow hmap_frob θu.val, hQZ_root_θ, zero_pow hp.ne_zero]
  have hQA_map : QA.map πA = ∏ σ : L ≃ₐ[ℚ] L, (Polynomial.X - Polynomial.C (πA (σA σ y))) := by
    simp only [QA, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  obtain ⟨σ, _, hσ_eq⟩ := exists_eq_of_eval_prod_X_sub_C_eq_zero (hQA_map ▸ hQZ_root_θp)
  have hπ_σy : πA (σA σ y) = θu.val ^ p := hσ_eq.symm
  -- Step 4: Since `πA (σA σ y) = θu ^ p ≠ 0`, `σ` must stabilize `𝔪` and induce Frobenius on `κ`.
  have hσ_pres : ∀ a ∈ 𝔪, σA σ a ∈ 𝔪 := by
    have hmap_in : ∀ z : A, z ∈ Ideal.map (σA σ⁻¹).toRingHom 𝔪 → σA σ z ∈ 𝔪 := by
      intro z hz
      obtain ⟨m, hm, hmz⟩ := (Ideal.mem_map_iff_of_surjective (σA σ⁻¹).toRingHom
        (σA σ⁻¹).surjective).mp hz
      have heq : σA σ z = m := by
        rw [← hmz]
        apply Subtype.ext
        change σ (σ⁻¹ m.val) = m.val
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
      rwa [heq]
    have hinv_eq : Ideal.map (σA σ⁻¹).toRingHom 𝔪 = 𝔪 := by
      by_contra hne
      have hmem_S : Ideal.map (σA σ⁻¹).toRingHom 𝔪 ∈ Sother :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr ⟨σ⁻¹, Finset.mem_univ _, rfl⟩⟩
      have h0 : πA (σA σ y) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (hmap_in y (hy_in_other _ hmem_S))
      rw [hπ_σy] at h0
      exact pow_ne_zero p θu.ne_zero h0
    intro a ha
    exact hmap_in a (hinv_eq.symm ▸ ha)
  let σbar : κ →+* κ :=
    Ideal.Quotient.lift 𝔪 (πA.comp (σA σ).toRingHom)
      fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hσ_pres a ha)
  have hσbar_π : ∀ a : A, σbar (πA a) = πA (σA σ a) := fun _ => rfl
  have hσbar_θ : σbar θu.val = θu.val ^ p := by
    conv_lhs => rw [← hπy]
    rw [hσbar_π, hπ_σy]
  have hσbar_frob : ∀ x : κ, σbar x = x ^ p := by
    intro x
    by_cases hx0 : x = 0
    · rw [hx0, map_zero, zero_pow hp.ne_zero]
    · obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hθu (Units.mk0 x hx0))
      have hxk : x = θu.val ^ k := by
        simpa only [Units.val_mk0, Units.val_pow_eq_pow_val] using (congrArg Units.val hk).symm
      rw [hxk, map_pow, hσbar_θ, ← pow_mul, mul_comm p k, pow_mul]
  refine ⟨σ, fun k => ?_⟩
  have h1 : σA σ (αA k) = αA (πOf σ k) := Subtype.ext (hπFun_spec σ k)
  rw [← hσbar_frob (πA (αA k))]
  change πA (αA (πOf σ k)) = σbar (πA (αA k))
  rw [hσbar_π, h1]

/-- Partitioning the `n` distinct roots `αbar : Fin n → κ` of a separable monic product
`∏ i : Fin r, g i ∈ (ZMod p)[X]` by its factors `g i` yields a pairwise-disjoint covering of
`Fin n` into blocks `B i` of cardinality `(g i).natDegree`. -/
private theorem rootBlocks_partition_and_card_of_separable_prod {p r n : ℕ} [Fact p.Prime]
    {κ : Type*} [Field κ] [Algebra (ZMod p) κ]
    {g : Fin r → Polynomial (ZMod p)} (hg_monic : ∀ i : Fin r, (g i).Monic)
    (hsep : (∏ i : Fin r, g i).Separable)
    {αbar : Fin n → κ} (hαbar_inj : Function.Injective αbar)
    (hfac_κ : (∏ i : Fin r, g i).map (algebraMap (ZMod p) κ) =
      ∏ k : Fin n, (Polynomial.X - Polynomial.C (αbar k)))
    (B : Fin r → Finset (Fin n))
    (hB : ∀ (i : Fin r) (k : Fin n), k ∈ B i ↔ Polynomial.aeval (αbar k) (g i) = 0) :
    (∀ k : Fin n, ∃ i : Fin r, k ∈ B i) ∧
    (∀ i j : Fin r, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i : Fin r, (B i).card = (g i).natDegree) := by
  classical
  have hfac_gκ : ∏ i : Fin r, (g i).map (algebraMap (ZMod p) κ) =
      ∏ k : Fin n, (Polynomial.X - Polynomial.C (αbar k)) := by
    rw [← Polynomial.map_prod, hfac_κ]
  have hcover : ∀ k : Fin n, ∃ i : Fin r, k ∈ B i := by
    intro k
    have hrt : (∏ i : Fin r, (g i).map (algebraMap (ZMod p) κ)).eval (αbar k) = 0 := by
      rw [hfac_gκ, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    rw [Polynomial.eval_prod] at hrt
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hrt
    refine ⟨i, (hB i k).mpr ?_⟩
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
  have hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hne
    rw [Finset.disjoint_left]
    intro k hki hkj
    have hri : ((g i).map (algebraMap (ZMod p) κ)).IsRoot (αbar k) := by
      rw [Polynomial.IsRoot, Polynomial.eval_map]
      exact (hB i k).mp hki
    have hrj : ((g j).map (algebraMap (ZMod p) κ)).IsRoot (αbar k) := by
      rw [Polynomial.IsRoot, Polynomial.eval_map]
      exact (hB j k).mp hkj
    have hsq : (Polynomial.X - Polynomial.C (αbar k)) ^ 2 ∣
        (∏ t : Fin r, g t).map (algebraMap (ZMod p) κ) := by
      rw [Polynomial.map_prod, sq]
      have hpair : (g i).map (algebraMap (ZMod p) κ) * (g j).map (algebraMap (ZMod p) κ) ∣
          ∏ t : Fin r, (g t).map (algebraMap (ZMod p) κ) := by
        have hd := Finset.prod_dvd_prod_of_subset {i, j} Finset.univ
          (fun t => (g t).map (algebraMap (ZMod p) κ)) (Finset.subset_univ _)
        rwa [Finset.prod_pair hne] at hd
      exact (mul_dvd_mul (Polynomial.dvd_iff_isRoot.mpr hri)
        (Polynomial.dvd_iff_isRoot.mpr hrj)).trans hpair
    exact Polynomial.not_isUnit_X_sub_C (αbar k)
      (hsep.map.squarefree _ (by simpa only [sq] using hsq))
  have hB_card : ∀ i : Fin r, (B i).card = (g i).natDegree := by
    have hle : ∀ i : Fin r, (B i).card ≤ (g i).natDegree := fun i => by
      have hgi_ne : (g i).map (algebraMap (ZMod p) κ) ≠ 0 := ((hg_monic i).map _).ne_zero
      calc
        (B i).card = ((B i).image αbar).card :=
          (Finset.card_image_of_injective (B i) hαbar_inj).symm
        _ ≤ ((g i).map (algebraMap (ZMod p) κ)).roots.toFinset.card := by
          refine Finset.card_le_card fun x hx => ?_
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hgi_ne, Polynomial.IsRoot,
            Polynomial.eval_map]
          exact (hB i k).mp hk
        _ ≤ ((g i).map (algebraMap (ZMod p) κ)).roots.card := Multiset.toFinset_card_le _
        _ ≤ ((g i).map (algebraMap (ZMod p) κ)).natDegree := Polynomial.card_roots' _
        _ = (g i).natDegree := Polynomial.natDegree_map _
    have hsum_eq : ∑ i : Fin r, (B i).card = ∑ i : Fin r, (g i).natDegree := by
      have hbi : (Finset.univ : Finset (Fin r)).biUnion B = Finset.univ := by
        ext k
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        exact hcover k
      have hsumB : ∑ i : Fin r, (B i).card = n := by
        rw [← Finset.card_biUnion (fun _ _ _ _ hne => hdisj _ _ hne), hbi, Finset.card_univ,
          Fintype.card_fin]
      have hsumG : ∑ i : Fin r, (g i).natDegree = n := by
        have hmon_prod : (∏ i : Fin r, g i).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun i _ => hg_monic i
        have hdeg_eq : (∏ i : Fin r, g i).natDegree =
            (∏ k : Fin n, (Polynomial.X - Polynomial.C (αbar k))).natDegree := by
          rw [← hfac_κ, hmon_prod.natDegree_map]
        rw [← Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hg_monic i), hdeg_eq,
          Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _,
          Finset.sum_congr rfl fun _ _ => Polynomial.natDegree_X_sub_C _,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      rw [hsumB, hsumG]
    intro i
    by_contra hne
    have hlt : (B i).card < (g i).natDegree := lt_of_le_of_ne (hle i) hne
    have hsum_lt : ∑ j : Fin r, (B j).card < ∑ j : Fin r, (g j).natDegree :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
    omega
  exact ⟨hcover, hdisj, hB_card⟩

end DedekindHelpers

/-! ### Dedekind's `mod p` Cycle-Type Theorem -/

/-- **Dedekind–van der Waerden `mod p` Frobenius Cycle-Type Theorem:** if `f ∈ ℤ[X]` is monic and
unramified at prime `p` (`¬ (p : ℤ) ∣ f.discr`) and factors `mod p` into monic irreducibles
`g i`, then `Gal(f / ℚ)` contains an automorphism whose root-permutation cycle type equals the
multiset of degrees `≥ 2` of the factors `g i`. -/
theorem dedekind_mod_prime_cycleType (f : Polynomial ℤ) (hf : f.Monic) {p : ℕ} (hp : p.Prime)
    (hdisc : ¬ ((p : ℤ) ∣ f.discr)) {r : ℕ} (g : Fin r → Polynomial (ZMod p))
    (hg_monic : ∀ i : Fin r, (g i).Monic) (hg_irred : ∀ i : Fin r, Irreducible (g i))
    (hfac : f.map (Int.castRingHom (ZMod p)) = ∏ i : Fin r, g i) :
    DedekindCycleTypeResult f g := by
  have : Fact p.Prime := ⟨hp⟩
  set fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  set L := RatSplittingField f
  have hdiscr_ne0 : f.discr ≠ 0 := fun h0 => hdisc (h0 ▸ dvd_zero _)
  have hdiscrQ : (Int.castRingHom ℚ) f.discr ≠ 0 := Int.cast_ne_zero.mpr hdiscr_ne0
  have hdiscrP : (Int.castRingHom (ZMod p)) f.discr ≠ 0 := fun h0 =>
    hdisc ((ZMod.intCast_zmod_eq_zero_iff_dvd f.discr p).mp (by simpa only [eq_intCast] using h0))
  have hfQ_sep : fQ.Separable := separable_map_of_discr_ne_zero (Int.castRingHom ℚ) hf hdiscrQ
  have hfp_sep : (f.map (Int.castRingHom (ZMod p))).Separable :=
    separable_map_of_discr_ne_zero (Int.castRingHom (ZMod p)) hf hdiscrP
  refine ⟨exists_rootEnumeration_ratSplittingField hf hfQ_sep, ?_⟩
  intro α hα
  by_cases hdeg0 : f.natDegree = 0
  · -- Trivial degree-`0` case: identity permutation has empty cycle type.
    refine ⟨1, 1, fun k => by simp, ?_⟩
    rw [Equiv.Perm.cycleType_one]
    symm
    have hdeg_g : ∀ i : Fin r, (g i).natDegree = 0 := by
      have hsum : ∑ i : Fin r, (g i).natDegree = 0 := by
        rw [← Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hg_monic i), ← hfac,
          hf.natDegree_map, hdeg0]
      exact fun i => Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans_eq hsum)
    have hfilt : ((List.finRange r).map fun i => (g i).natDegree).filter (fun d => decide (2 ≤ d)) =
        [] := by
      rw [List.filter_eq_nil_iff]
      intro d hd
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
      rw [hdeg_g i]
      decide
    rw [cycleTypeOfDegrees, hfilt]
    rfl
  · -- Degree `≥ 1`: construct `A = ℤ[α]`, a maximal ideal `𝔪` above `p`, and finite residue
    -- field `κ = A ⧸ 𝔪` of characteristic `p`.
    have : IsGalois ℚ L := IsGalois.of_separable_splitting_field hfQ_sep
    have hmap_L : f.map (algebraMap ℤ (RatSplittingField f)) = fQ.map (algebraMap ℚ L) := by
      rw [Polynomial.map_map]
      exact congrArg (fun φ => f.map φ) (RingHom.ext_int _ _)
    have hα_evalL : ∀ k : Fin f.natDegree, (fQ.map (algebraMap ℚ L)).eval (α k) = 0 := fun k => by
      have h1 := hα.isRoot k
      rw [Polynomial.aeval_def, ← Polynomial.eval_map] at h1
      exact (congrArg (Polynomial.eval (α k)) hmap_L).symm.trans h1
    have hfac_L : fQ.map (algebraMap ℚ L) =
        ∏ k : Fin f.natDegree, (Polynomial.X - Polynomial.C (α k)) :=
      monic_eq_prod_X_sub_C_of_roots ((hf.map _).map _)
        (by rw [Polynomial.natDegree_map, hf.natDegree_map]) α hα.injective hα_evalL
    let A : Subring L := Subring.closure (Set.range α)
    obtain ⟨hA_cap_Q, 𝔪, h𝔪_max, hp_mem⟩ := exists_maximal_ideal_above_prime hf hα.isRoot hp
    let κ := A ⧸ 𝔪
    let : Field κ := Ideal.Quotient.field 𝔪
    let πA : A →+* κ := Ideal.Quotient.mk 𝔪
    have hp_zero : (p : κ) = 0 := by
      simpa only [Int.cast_natCast, map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem
    have : CharP κ p := by
      refine ⟨fun n => ⟨fun hn => ?_, fun ⟨k, hk⟩ => by
        rw [hk, Nat.cast_mul, hp_zero, zero_mul]⟩⟩
      by_contra hnd
      have hbez : (Nat.gcdA p n) * (p : ℤ) + (Nat.gcdB p n) * (n : ℤ) = 1 := by
        have h := Nat.gcd_eq_gcd_ab p n
        rw [hp.coprime_iff_not_dvd.mpr hnd, Nat.cast_one] at h
        linear_combination -h
      have h10 : (1 : κ) = 0 := by
        have hz := congrArg (Int.castRingHom κ) hbez
        simp only [map_add, map_mul, map_one, eq_intCast, Int.cast_natCast] at hz
        rw [hp_zero, hn, mul_zero, mul_zero, add_zero] at hz
        exact hz.symm
      exact one_ne_zero h10
    let : Algebra (ZMod p) κ := ZMod.algebra κ p
    let αA : Fin f.natDegree → A := fun k => ⟨α k, Subring.subset_closure ⟨k, rfl⟩⟩
    let αbar : Fin f.natDegree → κ := fun k => πA (αA k)
    -- Show `κ` is finite over `ZMod p` and `αbar` lists `f.natDegree` distinct roots of `f mod p`.
    have hκ_gen : Algebra.adjoin (ZMod p) (Set.range αbar) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Subring.closure_induction
        (p := fun y hy => πA ⟨y, hy⟩ ∈ Algebra.adjoin (ZMod p) (Set.range αbar))
        (fun _ ⟨k, hk⟩ => by
          subst hk
          exact Algebra.subset_adjoin ⟨k, rfl⟩)
        (by
          change πA 0 ∈ _
          rw [map_zero]
          exact zero_mem _)
        (by
          change πA 1 ∈ _
          rw [map_one]
          exact one_mem _)
        (fun z₁ z₂ hz₁ hz₂ ih1 ih2 => by
          change πA (⟨z₁, hz₁⟩ + ⟨z₂, hz₂⟩) ∈ _
          rw [map_add]
          exact add_mem ih1 ih2)
        (fun z hz ih => by
          change πA (-⟨z, hz⟩) ∈ _
          rw [map_neg]
          exact neg_mem ih)
        (fun z₁ z₂ hz₁ hz₂ ih1 ih2 => by
          change πA (⟨z₁, hz₁⟩ * ⟨z₂, hz₂⟩) ∈ _
          rw [map_mul]
          exact mul_mem ih1 ih2) a.property
    have hκ_int : ∀ y ∈ Set.range αbar, IsIntegral (ZMod p) y := by
      rintro _ ⟨k, rfl⟩
      refine ⟨f.map (Int.castRingHom (ZMod p)), hf.map _, ?_⟩
      change Polynomial.eval₂ (algebraMap (ZMod p) κ) (αbar k)
        (f.map (Int.castRingHom (ZMod p))) = 0
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap (ZMod p) κ).comp (Int.castRingHom (ZMod p)) =
          πA.comp (Int.castRingHom A) := RingHom.ext_int _ _
      rw [hcomp, ← Polynomial.hom_eval₂]
      have hrootA : Polynomial.eval₂ (Int.castRingHom A) (αA k) f = 0 := by
        apply Subtype.ext
        have hcomp2 : A.subtype.comp (Int.castRingHom A) = algebraMap ℤ L := RingHom.ext_int _ _
        have h1 : A.subtype (Polynomial.eval₂ (Int.castRingHom A) (αA k) f) =
            Polynomial.eval₂ (algebraMap ℤ L) (α k) f := by
          rw [Polynomial.hom_eval₂, hcomp2]
          rfl
        rw [Subring.coe_zero]
        exact h1.trans (hα.isRoot k)
      rw [hrootA, map_zero]
    have hfin_adj : Module.Finite (ZMod p) (Algebra.adjoin (ZMod p) (Set.range αbar)) :=
      Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range αbar) hκ_int
    have : Module.Finite (ZMod p) κ :=
      Module.Finite.equiv <|
        (Subalgebra.equivOfEq _ _ hκ_gen |>.trans Subalgebra.topEquiv).toLinearEquiv
    have : Finite κ := Module.finite_of_finite (ZMod p)
    have hfac_A : f.map (Int.castRingHom A) =
        ∏ k : Fin f.natDegree, (Polynomial.X - Polynomial.C (αA k)) := by
      apply Polynomial.map_injective A.subtype Subtype.val_injective
      rw [Polynomial.map_map, Polynomial.map_prod]
      have hcomp : A.subtype.comp (Int.castRingHom A) = algebraMap ℤ L := RingHom.ext_int _ _
      rw [hcomp, hmap_L, hfac_L]
      exact Finset.prod_congr rfl fun k _ => by simp [αA]
    have hfac_κ : (f.map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) κ) =
        ∏ k : Fin f.natDegree, (Polynomial.X - Polynomial.C (αbar k)) := by
      have hcomp : (algebraMap (ZMod p) κ).comp (Int.castRingHom (ZMod p)) =
          πA.comp (Int.castRingHom A) := RingHom.ext_int _ _
      rw [Polynomial.map_map, hcomp, ← Polynomial.map_map, hfac_A, Polynomial.map_prod]
      exact Finset.prod_congr rfl fun k _ => by simp [αbar]
    let : DecidableEq κ := Classical.decEq κ
    have hαbar_inj : Function.Injective αbar := by
      have hsep_κ : ((f.map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) κ)).Separable :=
        hfp_sep.map
      rw [hfac_κ] at hsep_κ
      have hnd := Polynomial.nodup_roots hsep_κ
      have hprod_ne : (∏ k : Fin f.natDegree, (Polynomial.X - Polynomial.C (αbar k))) ≠ 0 :=
        (Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _).ne_zero
      have hroots_eq :
          (∏ k : Fin f.natDegree, (Polynomial.X - Polynomial.C (αbar k))).roots =
            (Finset.univ : Finset (Fin f.natDegree)).val.map αbar := by
        rw [Polynomial.roots_prod (f := fun k => Polynomial.X - Polynomial.C (αbar k))
          (s := Finset.univ) hprod_ne]
        simp [Polynomial.roots_X_sub_C]
      rw [hroots_eq] at hnd
      have hinj_on := (Multiset.nodup_map_iff_inj_on (Finset.nodup _)).mp hnd
      intro k₁ k₂ heq
      exact hinj_on k₁ (Finset.mem_univ k₁) k₂ (Finset.mem_univ k₂) heq
    -- Lift the Frobenius automorphism to `σ ∈ Gal(L / ℚ)` and partition roots by factors `g i`.
    obtain ⟨πOf, hπFun_spec⟩ := exists_galRootPermHom α hα.injective hfac_L
    obtain ⟨σ, hfrob_raw⟩ := exists_frobenius_lift_of_maximal_ideal hπFun_spec hA_cap_Q 𝔪 h𝔪_max
    have hfrob_π : ∀ k : Fin f.natDegree, αbar (πOf σ k) = (αbar k) ^ p := hfrob_raw
    let B : Fin r → Finset (Fin f.natDegree) :=
      fun i => Finset.univ.filter fun k => Polynomial.aeval (αbar k) (g i) = 0
    obtain ⟨hcover, hdisj, hB_card⟩ := rootBlocks_partition_and_card_of_separable_prod
      hg_monic (hfac ▸ hfp_sep) hαbar_inj (hfac ▸ hfac_κ) B fun _ _ => by simp [B]
    have hblocks : ∀ i : Fin r,
        (∀ k ∈ B i, πOf σ k ∈ B i) ∧
        (∃ k₀ ∈ B i, ∀ k ∈ B i, ∃ j < (g i).natDegree, (πOf σ ^ j) k₀ = k) := fun i =>
      exists_frob_cycle_on_block (κ := κ) (α := αbar) (hg_monic i) (hg_irred i) hfrob_π
        (fun k => by simp [B]) (hB_card i)
    refine ⟨σ, πOf σ, fun k => hπFun_spec σ k, ?_⟩
    have hct := perm_cycleType_of_partition_cycles (πOf σ) B hcover hdisj
      (fun i => (hblocks i).left)
      (fun i _ => by
        rw [hB_card i]
        exact (hblocks i).right)
    rw [hct]
    dsimp only [cycleTypeOfDegrees]
    congr 2
    exact List.map_congr_left fun i _ => hB_card i

end Cslib.FieldTheory.AbelRuffiniAndGalois
