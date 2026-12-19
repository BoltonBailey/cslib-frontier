/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.DicksonLemmaBuchbergerGroebnerAndHilbertPolynomial.DicksonGrevlex
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

import CslibFrontier.Tactic.SumRing
import Mathlib.RingTheory.MvPolynomial.Groebner

/-!
# Gröbner Bases, Canonical Normal Forms, and Buchberger's Algorithm

Pure-algebraic (`assert_not_exists Real`, `assert_not_exists Complex`) theory of Gröbner bases,
canonical normal forms, Buchberger's `S`-polynomial criterion (`iff`), and terminating Buchberger
completion via Dickson's upper-set ACC over arbitrary fields.

## Main definitions

* `Cslib.RingTheory.BuchbergerGroebner.IsNormalRem`,
  `Cslib.RingTheory.BuchbergerGroebner.leadMonoideal`,
  `Cslib.RingTheory.BuchbergerGroebner.IsGroebnerBasis`,
  `Cslib.RingTheory.BuchbergerGroebner.groebnerNormalForm`,
  `Cslib.RingTheory.BuchbergerGroebner.groebnerNormalFormLinearMap` (with `@[simp]` lemma
  `Cslib.RingTheory.BuchbergerGroebner.groebnerNormalFormLinearMap_apply`),
  `Cslib.RingTheory.BuchbergerGroebner.HasZeroRem`.

## Main results

* `Cslib.RingTheory.BuchbergerGroebner.isUpperSet_leadMonoideal`,
  `Cslib.RingTheory.BuchbergerGroebner.exists_isGroebnerBasis_and_span`,
  `Cslib.RingTheory.BuchbergerGroebner.existsUnique_groebnerNormalForm`,
  `Cslib.RingTheory.BuchbergerGroebner.groebnerNormalForm_spec`,
  `Cslib.RingTheory.BuchbergerGroebner.groebnerNormalForm_congr`,
  `Cslib.RingTheory.BuchbergerGroebner.mem_ideal_iff_groebnerNormalForm_eq_zero`,
  `Cslib.RingTheory.BuchbergerGroebner.buchberger_sPoly_criterion_iff`,
  `Cslib.RingTheory.BuchbergerGroebner.buchberger_completion_correct`.

## References

* B. Buchberger (1965/1970/1976), Gröbner basis criterion and canonical normal forms.
* D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer,
  2015 (Ch. 2 §§5–7).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.BuchbergerGroebner

open scoped BigOperators MonomialOrder

universe u

/-! ### 1. Normal remainders, leading monoideals, and Gröbner bases -/

/-- A polynomial `r` is `G`-reduced (a normal remainder modulo `G`) if no monomial in `r.support`
is divisible by `ord.degree g` for any nonzero `g ∈ G`. -/
@[expose] def IsNormalRem {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    (G : Finset (MvPolynomial (Fin n) K)) (r : MvPolynomial (Fin n) K) : Prop :=
  ∀ α ∈ r.support, ∀ g ∈ G, g ≠ 0 → ¬ ord.degree g ≤ α

section DivHelpers
variable {n : ℕ} {K : Type u} [Field K]

private lemma isNormalRem_add (ord : MonomialOrder (Fin n)) {G : Finset (MvPolynomial (Fin n) K)}
    {r₁ r₂ : MvPolynomial (Fin n) K} (h1 : IsNormalRem ord G r₁) (h2 : IsNormalRem ord G r₂) :
    IsNormalRem ord G (r₁ + r₂) := fun α hα g hg hg0 =>
  (Finset.mem_union.mp (MvPolynomial.support_add hα)).elim
    (fun h => h1 α h g hg hg0) (fun h => h2 α h g hg hg0)

private lemma isNormalRem_smul (ord : MonomialOrder (Fin n)) {G : Finset (MvPolynomial (Fin n) K)}
    {r : MvPolynomial (Fin n) K} (c : K) (hr : IsNormalRem ord G r) :
    IsNormalRem ord G (c • r) := fun α hα g hg hg0 =>
  hr α (MvPolynomial.mem_support_iff.mpr
    (right_ne_zero_of_mul (MvPolynomial.mem_support_iff.mp hα))) g hg hg0

private lemma finset_division_of_div (ord : MonomialOrder (Fin n))
    (G : Finset (MvPolynomial (Fin n) K)) (f : MvPolynomial (Fin n) K) :
    ∃ (q : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K) (r : MvPolynomial (Fin n) K),
      f = (∑ g ∈ G, q g * g) + r ∧ IsNormalRem ord G r ∧
        (∀ g ∈ G, ord.degree (q g * g) ≼[ord] ord.degree f) ∧
        ord.degree r ≼[ord] ord.degree f := by
  let : DecidableEq (MvPolynomial (Fin n) K) := Classical.decEq _
  let B : Set (MvPolynomial (Fin n) K) := {g | g ∈ G ∧ g ≠ 0}
  obtain ⟨g', r, hdec, hq_deg, hr_norm⟩ :=
    ord.div_set (B := B) (fun _ hb => ord.isUnit_leadingCoeff.mpr hb.right) f
  let q : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K :=
    fun g => if h : g ∈ B then g' ⟨g, h⟩ else 0
  have hsum_eq : Finsupp.linearCombination (MvPolynomial (Fin n) K)
      (fun b : B => (b : MvPolynomial (Fin n) K)) g' = ∑ g ∈ G, q g * g := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hsub : g'.support.image Subtype.val ⊆ G :=
      Finset.image_subset_iff.mpr fun b _ => b.property.left
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      exact Finset.sum_congr rfl fun b _ => by simp only [q, b.property, ↓reduceDIte, smul_eq_mul]
    · intro x _ hxnot
      dsimp only [q]
      split_ifs with hxB
      · rw [Finsupp.notMem_support_iff.mp fun hm => hxnot (Finset.mem_image_of_mem Subtype.val hm),
          zero_mul]
      · exact zero_mul x
  have hdec' : f = (∑ g ∈ G, q g * g) + r := hsum_eq ▸ hdec
  have hq_le : ∀ g ∈ G, ord.degree (q g * g) ≼[ord] ord.degree f := fun g _ => by
    dsimp only [q]
    split_ifs with hgB
    · exact mul_comm (g' ⟨g, hgB⟩) g ▸ hq_deg ⟨g, hgB⟩
    · rw [zero_mul, ord.degree_zero, map_zero]
      exact ord.zero_le _
  exact ⟨q, r, hdec', fun α hα g hgG hg0 => hr_norm α hα g ⟨hgG, hg0⟩, hq_le,
    (sub_eq_of_eq_add' hdec').symm ▸ ord.degree_sub_le.trans
      (sup_le le_rfl (ord.degree_sum_le.trans (Finset.sup_le hq_le)))⟩

end DivHelpers

/-- Leading monoideal `{ord.degree f | f ∈ I, f ≠ 0}` of an ideal `I` in `Fin n →₀ ℕ`. -/
@[expose] def leadMonoideal {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) : Set (Fin n →₀ ℕ) :=
  {α : Fin n →₀ ℕ | ∃ f ∈ I, f ≠ 0 ∧ ord.degree f = α}

/-- The leading monoideal of any ideal is upward-closed (`IsUpperSet`) in `Fin n →₀ ℕ`. -/
theorem isUpperSet_leadMonoideal {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) :
    IsUpperSet (leadMonoideal ord I) := by
  rintro α β hle ⟨f, hfI, hf0, hflm⟩
  have hne : MvPolynomial.monomial (β - α) (1 : K) ≠ 0 :=
    (MvPolynomial.monomial_eq_zero.not).mpr one_ne_zero
  refine ⟨MvPolynomial.monomial (β - α) 1 * f, I.mul_mem_left _ hfI, mul_ne_zero hne hf0, ?_⟩
  classical
  rw [ord.degree_mul hne hf0, ord.degree_monomial, ite_eq_right one_ne_zero, hflm,
    tsub_add_cancel_of_le hle]

/-- `G` is a Gröbner basis of `I` with respect to `ord` if `G ⊆ I \ {0}` and the leading monomials
of `G` generate `leadMonoideal ord I`. -/
@[expose] def IsGroebnerBasis {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) (G : Finset (MvPolynomial (Fin n) K)) : Prop :=
  (G : Set (MvPolynomial (Fin n) K)) ⊆ (I : Set (MvPolynomial (Fin n) K)) ∧
    (∀ g ∈ G, g ≠ 0) ∧
    ∀ f ∈ I, f ≠ 0 → ∃ g ∈ G, ord.degree g ≤ ord.degree f

private lemma eq_zero_of_mem_of_isNormalRem {n : ℕ} {K : Type u} [Field K]
    {ord : MonomialOrder (Fin n)} {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G)
    {r : MvPolynomial (Fin n) K} (hrI : r ∈ I) (hrem : IsNormalRem ord G r) : r = 0 := by
  by_contra hr0
  obtain ⟨g, hgG, hle⟩ := hG.right.right r hrI hr0
  exact hrem (ord.degree r) (ord.degree_mem_support hr0) g hgG (hG.right.left g hgG) hle

/-- Lifting a finite generating set `B` of `upperClosure (leadMonoideal ord I)` along a section
`mk` into `I \ {0}` yields a Gröbner basis `B.image mk` of `I`. -/
theorem isGroebnerBasis_of_image_gen {n : ℕ} {K : Type u} [Field K]
    [DecidableEq (MvPolynomial (Fin n) K)] (ord : MonomialOrder (Fin n))
    {I : Ideal (MvPolynomial (Fin n) K)} {B : Finset (Fin n →₀ ℕ)}
    (hgen : upperClosure (B : Set (Fin n →₀ ℕ)) = upperClosure (leadMonoideal ord I))
    (mk : (Fin n →₀ ℕ) → MvPolynomial (Fin n) K)
    (hmk : ∀ α ∈ B, mk α ∈ I ∧ mk α ≠ 0 ∧ ord.degree (mk α) = α) :
    IsGroebnerBasis ord I (B.image mk) := by
  refine ⟨fun g hg => ?_, fun g hg => ?_, fun f hfI hf0 => ?_⟩
  · obtain ⟨α, hαB, rfl⟩ := Finset.mem_image.mp hg
    exact (hmk α hαB).left
  · obtain ⟨α, hαB, rfl⟩ := Finset.mem_image.mp hg
    exact (hmk α hαB).right.left
  · obtain ⟨α, hαB, hle⟩ : ord.degree f ∈ upperClosure (B : Set (Fin n →₀ ℕ)) :=
      hgen ▸ ⟨ord.degree f, ⟨f, hfI, hf0, rfl⟩, le_rfl⟩
    exact ⟨mk α, Finset.mem_image_of_mem mk hαB, (hmk α hαB).right.right.symm ▸ hle⟩

/-- Gröbner basis existence and ideal-span generation (Hilbert Basis Theorem): every ideal `I` of
`MvPolynomial (Fin n) K` admits a finite Gröbner basis `G`, and every Gröbner basis spans `I`. -/
theorem exists_isGroebnerBasis_and_span {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) :
    (∃ G : Finset (MvPolynomial (Fin n) K), IsGroebnerBasis ord I G) ∧
    ∀ G : Finset (MvPolynomial (Fin n) K),
      IsGroebnerBasis ord I G → Ideal.span (G : Set (MvPolynomial (Fin n) K)) = I := by
  constructor
  · obtain ⟨B, ⟨hBM, _, hgen⟩, _⟩ := dickson_existsUnique_minimal_basis (leadMonoideal ord I)
    let pick : (Fin n →₀ ℕ) → MvPolynomial (Fin n) K := fun α =>
      letI := Classical.dec (α ∈ leadMonoideal ord I)
      if h : α ∈ leadMonoideal ord I then Classical.choose h else 0
    let : DecidableEq (MvPolynomial (Fin n) K) := Classical.decEq _
    exact ⟨B.image pick, isGroebnerBasis_of_image_gen ord hgen pick fun α hα => by
      have hαM : α ∈ leadMonoideal ord I := hBM hα
      simpa only [pick, hαM, ↓reduceDIte] using Classical.choose_spec hαM⟩
  · intro G hG
    refine le_antisymm (Ideal.span_le.mpr hG.left) fun f hfI => ?_
    obtain ⟨q, r, hdec, hrem, _, _⟩ := finset_division_of_div ord G f
    have hsum_mem : (∑ g ∈ G, q g * g) ∈ Ideal.span (G : Set (MvPolynomial (Fin n) K)) :=
      (Ideal.span _).sum_mem fun g hg => (Ideal.span _).mul_mem_left (q g) (Ideal.subset_span hg)
    have hrI : r ∈ I :=
      (sub_eq_of_eq_add' hdec).symm ▸ I.sub_mem hfI (Ideal.span_le.mpr hG.left hsum_mem)
    rw [hdec, eq_zero_of_mem_of_isNormalRem hG hrI hrem, add_zero]
    exact hsum_mem

/-! ### 2. Canonical Gröbner normal forms -/

/-- Unique normal form theorem (`∃!`): for any Gröbner basis `G` of `I` and any `f`, there exists
a unique `G`-reduced polynomial `r` congruent to `f` modulo `I`. -/
theorem existsUnique_groebnerNormalForm {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G)
    (f : MvPolynomial (Fin n) K) :
    ∃! r : MvPolynomial (Fin n) K, f - r ∈ I ∧ IsNormalRem ord G r := by
  obtain ⟨q, r, hdec, hrem, _, _⟩ := finset_division_of_div ord G f
  have hfrI : f - r ∈ I :=
    (sub_eq_of_eq_add hdec).symm ▸ I.sum_mem fun g hg => I.mul_mem_left (q g) (hG.left hg)
  refine ⟨r, ⟨hfrI, hrem⟩, fun r' ⟨hr'I, hr'rem⟩ => ?_⟩
  have hsub_rem : IsNormalRem ord G (r' - r) := by
    simpa only [sub_eq_add_neg, ← neg_one_smul K r] using
      isNormalRem_add ord hr'rem (isNormalRem_smul ord (-1) hrem)
  exact sub_eq_zero.mp (eq_zero_of_mem_of_isNormalRem hG
    ((show r' - r = (f - r) - (f - r') by ring) ▸ I.sub_mem hfrI hr'I) hsub_rem)

/-- Canonical normal form of `f` modulo a Gröbner basis `G` of `I`. -/
noncomputable def groebnerNormalForm {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G)
    (f : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  Classical.choose (existsUnique_groebnerNormalForm ord hG f).exists

/-- Defining specification of `groebnerNormalForm`: `f - groebnerNormalForm ord hG f ∈ I` and
`groebnerNormalForm ord hG f` is `G`-reduced. -/
theorem groebnerNormalForm_spec {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G)
    (f : MvPolynomial (Fin n) K) :
    f - groebnerNormalForm ord hG f ∈ I ∧ IsNormalRem ord G (groebnerNormalForm ord hG f) :=
  Classical.choose_spec (existsUnique_groebnerNormalForm ord hG f).exists

/-- Uniqueness characterization of `groebnerNormalForm`: any `G`-reduced polynomial congruent to
`f` modulo `I` equals `groebnerNormalForm ord hG f`. -/
theorem groebnerNormalForm_eq_of_spec {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G)
    {f r : MvPolynomial (Fin n) K} (hfr : f - r ∈ I) (hrem : IsNormalRem ord G r) :
    groebnerNormalForm ord hG f = r := by
  obtain ⟨_, _, huniq⟩ := existsUnique_groebnerNormalForm ord hG f
  exact (huniq _ (groebnerNormalForm_spec ord hG f)).trans (huniq r ⟨hfr, hrem⟩).symm

/-- For a Gröbner basis `G` of `I`, a polynomial is `G`-reduced iff its support is disjoint from
`leadMonoideal ord I`. -/
theorem isNormalRem_iff_not_mem_leadMonoideal {n : ℕ} {K : Type u} [Field K]
    {ord : MonomialOrder (Fin n)} {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G)
    (r : MvPolynomial (Fin n) K) :
    IsNormalRem ord G r ↔ ∀ α ∈ r.support, α ∉ leadMonoideal ord I := by
  refine ⟨fun hrem α hα ⟨f, hfI, hf0, hdeg⟩ => ?_, fun hnot α hα g hgG hg0 hle =>
    hnot α hα (isUpperSet_leadMonoideal ord I hle ⟨g, hG.left hgG, hg0, rfl⟩)⟩
  obtain ⟨g, hgG, hle⟩ := hG.right.right f hfI hf0
  exact hrem α hα g hgG (hG.right.left g hgG) (hdeg ▸ hle)

/-- Basis-independence of canonical normal forms: any two Gröbner bases `G₁, G₂` of the same ideal
`I` with respect to `ord` induce the exact same normal form function. -/
theorem groebnerNormalForm_congr {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    {G₁ G₂ : Finset (MvPolynomial (Fin n) K)}
    (hG₁ : IsGroebnerBasis ord I G₁) (hG₂ : IsGroebnerBasis ord I G₂)
    (f : MvPolynomial (Fin n) K) :
    groebnerNormalForm ord hG₁ f = groebnerNormalForm ord hG₂ f :=
  have h2 := groebnerNormalForm_spec ord hG₂ f
  groebnerNormalForm_eq_of_spec ord hG₁ h2.left
    ((isNormalRem_iff_not_mem_leadMonoideal hG₁ _).mpr
      ((isNormalRem_iff_not_mem_leadMonoideal hG₂ _).mp h2.right))

/-- `K`-linear map sending each polynomial to its canonical Gröbner normal form modulo `G`. -/
noncomputable def groebnerNormalFormLinearMap {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G) :
    MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K where
  toFun := groebnerNormalForm ord hG
  map_add' f g := by
    have hf := groebnerNormalForm_spec ord hG f
    have hg := groebnerNormalForm_spec ord hG g
    refine groebnerNormalForm_eq_of_spec ord hG ?_ (isNormalRem_add ord hf.right hg.right)
    rw [show (f + g) - (groebnerNormalForm ord hG f + groebnerNormalForm ord hG g) =
        (f - groebnerNormalForm ord hG f) + (g - groebnerNormalForm ord hG g) by abel]
    exact I.add_mem hf.left hg.left
  map_smul' c f := by
    have hf := groebnerNormalForm_spec ord hG f
    refine groebnerNormalForm_eq_of_spec ord hG ?_ (isNormalRem_smul ord c hf.right)
    rw [RingHom.id_apply, ← smul_sub]
    exact I.smul_of_tower_mem c hf.left

/-- Evaluation of `groebnerNormalFormLinearMap` equals `groebnerNormalForm`. -/
@[simp] theorem groebnerNormalFormLinearMap_apply {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G)
    (f : MvPolynomial (Fin n) K) :
    groebnerNormalFormLinearMap ord hG f = groebnerNormalForm ord hG f := by rfl

/-- Ideal membership criterion: `f ∈ I` iff its canonical Gröbner normal form vanishes. -/
theorem mem_ideal_iff_groebnerNormalForm_eq_zero {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G)
    (f : MvPolynomial (Fin n) K) :
    f ∈ I ↔ groebnerNormalForm ord hG f = 0 :=
  ⟨fun hfI => groebnerNormalForm_eq_of_spec ord hG (by rwa [sub_zero])
      (fun _ hα => by simp only [MvPolynomial.support_zero, Finset.notMem_empty] at hα),
   fun h0 => by simpa only [h0, sub_zero] using (groebnerNormalForm_spec ord hG f).left⟩

/-! ### 3. Buchberger's `S`-polynomial criterion and terminating completion -/

/-- Standard zero-remainder representation of `f` modulo `G` under `ord` (automatically satisfied
whenever multivariate division of `f` by `G` produces remainder `0`). -/
@[expose] def HasZeroRem {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    (G : Finset (MvPolynomial (Fin n) K)) (f : MvPolynomial (Fin n) K) : Prop :=
  ∃ q : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K,
    f = (∑ g ∈ G, q g * g) ∧
      ∀ g ∈ G, q g * g ≠ 0 → ord.toSyn (ord.degree (q g * g)) ≤ ord.toSyn (ord.degree f)

section BuchbergerHelpers
variable {n : ℕ} {K : Type u} [Field K]

private lemma sPolynomial_mem_span (ord : MonomialOrder (Fin n))
    {G : Finset (MvPolynomial (Fin n) K)} {g₁ g₂ : MvPolynomial (Fin n) K}
    (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G) :
    ord.sPolynomial g₁ g₂ ∈ Ideal.span (G : Set (MvPolynomial (Fin n) K)) :=
  (Ideal.span _).sub_mem ((Ideal.span _).mul_mem_left _ (Ideal.subset_span hg₁))
    ((Ideal.span _).mul_mem_left _ (Ideal.subset_span hg₂))

private lemma sPoly_scaled_strict_rep (ord : MonomialOrder (Fin n))
    {G : Finset (MvPolynomial (Fin n) K)} (hG0 : ∀ g ∈ G, g ≠ 0)
    (hS : ∀ g₁ ∈ G, ∀ g₂ ∈ G, HasZeroRem ord G (ord.sPolynomial g₁ g₂))
    {δ : ord.syn} (hδ_pos : (0 : ord.syn) < δ)
    {h : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K} {g₁ g₂ : MvPolynomial (Fin n) K}
    (h1 : g₁ ∈ G ∧ h g₁ * g₁ ≠ 0 ∧ ord.toSyn (ord.degree (h g₁ * g₁)) = δ)
    (h2 : g₂ ∈ G ∧ h g₂ * g₂ ≠ 0 ∧ ord.toSyn (ord.degree (h g₂ * g₂)) = δ) (c : K) :
    ∃ q : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K,
      c • ord.sPolynomial (ord.leadingTerm (h g₁) * g₁) (ord.leadingTerm (h g₂) * g₂) =
        ∑ k ∈ G, q k * k ∧
      ∀ k ∈ G, ord.toSyn (ord.degree (q k * k)) < δ := by
  obtain ⟨hg₁G, h1ne, h1deg⟩ := h1
  obtain ⟨hg₂G, h2ne, h2deg⟩ := h2
  have hdeg1 : ord.degree (h g₁ * g₁) = ord.toSyn.symm δ :=
    ord.toSyn.injective (h1deg.trans (ord.toSyn.apply_symm_apply δ).symm)
  have hdeg2 : ord.degree (h g₂ * g₂) = ord.toSyn.symm δ :=
    ord.toSyn.injective (h2deg.trans (ord.toSyn.apply_symm_apply δ).symm)
  have hγ_le : ord.degree g₁ ⊔ ord.degree g₂ ≤ ord.toSyn.symm δ := sup_le
    (le_add_self.trans_eq
      ((ord.degree_mul (left_ne_zero_of_mul h1ne) (hG0 g₁ hg₁G)).symm.trans hdeg1))
    (le_add_self.trans_eq
      ((ord.degree_mul (left_ne_zero_of_mul h2ne) (hG0 g₂ hg₂G)).symm.trans hdeg2))
  let β : Fin n →₀ ℕ := ord.toSyn.symm δ - (ord.degree g₁ ⊔ ord.degree g₂)
  let coeff : K := c * (ord.leadingCoeff (h g₁) * ord.leadingCoeff (h g₂))
  have hterm_eq :
      c • ord.sPolynomial (ord.leadingTerm (h g₁) * g₁) (ord.leadingTerm (h g₂) * g₂) =
        MvPolynomial.monomial β coeff * ord.sPolynomial g₁ g₂ := by
    rw [ord.sPolynomial_leadingTerm_mul', hdeg1, hdeg2, sup_idem, ← smul_mul_assoc,
      MvPolynomial.smul_monomial, smul_eq_mul]
  by_cases hsp0 : ord.sPolynomial g₁ g₂ = 0
  · refine ⟨fun _ => 0, by simp only [hterm_eq, hsp0, mul_zero, zero_mul, Finset.sum_const_zero],
      fun _ _ => ?_⟩
    rw [zero_mul, ord.degree_zero, map_zero]
    exact hδ_pos
  · obtain ⟨q0, hq0_eq, hq0_le⟩ := hS g₁ hg₁G g₂ hg₂G
    refine ⟨fun k => MvPolynomial.monomial β coeff * q0 k, ?_, fun k hkG => ?_⟩
    · rw [hterm_eq, hq0_eq]
      sum_ring
    · rw [mul_assoc]
      by_cases hq0k0 : q0 k * k = 0
      · rw [hq0k0, mul_zero, ord.degree_zero, map_zero]
        exact hδ_pos
      · calc ord.toSyn (ord.degree (MvPolynomial.monomial β coeff * (q0 k * k)))
            ≤ ord.toSyn (ord.degree (MvPolynomial.monomial β coeff)) +
                ord.toSyn (ord.degree (q0 k * k)) := by
              rw [← map_add]
              exact ord.degree_mul_le
          _ ≤ ord.toSyn β + ord.toSyn (ord.degree (ord.sPolynomial g₁ g₂)) :=
              add_le_add (ord.degree_monomial_le coeff) (hq0_le k hkG hq0k0)
          _ < ord.toSyn β + ord.toSyn (ord.degree g₁ ⊔ ord.degree g₂) :=
              add_lt_add_right (ord.degree_sPolynomial_lt_sup_degree hsp0) _
          _ = δ := by rw [← map_add, tsub_add_cancel_of_le hγ_le, ord.toSyn.apply_symm_apply]

private lemma exists_lower_rep_of_degree_lt (ord : MonomialOrder (Fin n))
    {G : Finset (MvPolynomial (Fin n) K)} (hG0 : ∀ g ∈ G, g ≠ 0)
    (hS : ∀ g₁ ∈ G, ∀ g₂ ∈ G, HasZeroRem ord G (ord.sPolynomial g₁ g₂))
    {f : MvPolynomial (Fin n) K} {δ : ord.syn}
    {h : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K}
    (hf_eq : f = ∑ g ∈ G, h g * g) (hbound : ∀ g ∈ G, ord.toSyn (ord.degree (h g * g)) ≤ δ)
    (hlt_fδ : ord.toSyn (ord.degree f) < δ) :
    ∃ (δ' : ord.syn) (h' : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K),
      δ' < δ ∧ f = ∑ g ∈ G, h' g * g ∧ ∀ g ∈ G, ord.toSyn (ord.degree (h' g * g)) ≤ δ' := by
  have hδ_pos : (0 : ord.syn) < δ := lt_of_le_of_lt (ord.zero_le _) hlt_fδ
  let : DecidableEq (MvPolynomial (Fin n) K) := Classical.decEq _
  let P : MvPolynomial (Fin n) K → Prop :=
    fun g => h g * g ≠ 0 ∧ ord.toSyn (ord.degree (h g * g)) = δ
  let : DecidablePred P := Classical.decPred _
  let T : Finset (MvPolynomial (Fin n) K) := G.filter P
  let tail : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K :=
    fun g => if P g then h g - ord.leadingTerm (h g) else h g
  have htail_lt : ∀ g ∈ G, ord.toSyn (ord.degree (tail g * g)) < δ := fun g hgG => by
    dsimp only [tail]
    split_ifs with hgP
    · by_cases hsub0 : h g - ord.leadingTerm (h g) = 0
      · rw [hsub0, zero_mul, ord.degree_zero, map_zero]
        exact hδ_pos
      · rw [ord.degree_mul hsub0 (hG0 g hgG), ← hgP.right,
          ord.degree_mul (left_ne_zero_of_mul hgP.left) (hG0 g hgG), map_add, map_add]
        exact add_lt_add_left (ord.degree_sub_leadingTerm_lt_degree
          (ord.degree_ne_zero_of_sub_leadingTerm_ne_zero hsub0)) _
    · by_cases hne : h g * g = 0
      · rw [hne, ord.degree_zero, map_zero]
        exact hδ_pos
      · exact lt_of_le_of_ne (hbound g hgG) fun heq => hgP ⟨hne, heq⟩
  have hsum_split : (∑ g ∈ G, tail g * g) + ∑ g ∈ T, ord.leadingTerm (h g) * g = f := by
    rw [hf_eq, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    dsimp only [tail]
    split_ifs <;> ring
  have hsum_T_lt : ord.toSyn (ord.degree (∑ g ∈ T, ord.leadingTerm (h g) * g)) < δ :=
    (sub_eq_of_eq_add' hsum_split.symm).symm ▸ ord.degree_sub_le.trans_lt (sup_lt_iff.mpr
      ⟨hlt_fδ, ord.degree_sum_le.trans_lt ((Finset.sup_lt_iff hδ_pos).mpr htail_lt)⟩)
  obtain ⟨c, hc⟩ := ord.sPolynomial_decomposition' (B := T)
    (fun g => ord.leadingTerm (h g) * g)
    (fun g hgT => Or.inl ((ord.degree_leadingTerm_mul (h g) g).symm ▸
      (Finset.mem_filter.mp hgT).right.right)) hsum_T_lt
  choose qpair hqpair using fun g₁ (hg₁ : g₁ ∈ T) g₂ (hg₂ : g₂ ∈ T) =>
    sPoly_scaled_strict_rep ord hG0 hS hδ_pos
      (Finset.mem_filter.mp hg₁) (Finset.mem_filter.mp hg₂) (c g₁ g₂)
  let h' : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K := fun k =>
    tail k + ∑ g₁ ∈ T.attach, ∑ g₂ ∈ T.attach, qpair g₁.val g₁.property g₂.val g₂.property k
  have hf_eq' : f = ∑ k ∈ G, h' k * k := by
    rw [← hsum_split, hc, ← Finset.sum_attach (s := T), Finset.sum_congr rfl fun g₁ _ =>
      (Finset.sum_attach T _).symm.trans (Finset.sum_congr rfl fun g₂ _ =>
        (hqpair g₁.val g₁.property g₂.val g₂.property).left)]
    sum_ring [h', add_mul]
  have hlt_all : ∀ k ∈ G, ord.toSyn (ord.degree (h' k * k)) < δ := fun k hkG => by
    rw [show h' k * k = tail k * k +
        ∑ g₁ ∈ T.attach, ∑ g₂ ∈ T.attach, qpair g₁.val g₁.property g₂.val g₂.property k * k by
      sum_ring [h']]
    refine ord.degree_add_le.trans_lt (sup_lt_iff.mpr ⟨htail_lt k hkG,
      ord.degree_sum_le.trans_lt ((Finset.sup_lt_iff hδ_pos).mpr fun g₁ _ =>
        ord.degree_sum_le.trans_lt ((Finset.sup_lt_iff hδ_pos).mpr fun g₂ _ =>
          (hqpair g₁.val g₁.property g₂.val g₂.property).right k hkG))⟩)
  exact ⟨G.sup fun k => ord.toSyn (ord.degree (h' k * k)), h',
    (Finset.sup_lt_iff hδ_pos).mpr hlt_all, hf_eq', fun k hkG =>
      Finset.le_sup (f := fun k => ord.toSyn (ord.degree (h' k * k))) hkG⟩

end BuchbergerHelpers

/-- B. Buchberger's (1965/1970/1976) complete `S`-polynomial Gröbner basis criterion (`iff`) over
every field `[Field K]`: a finite set `G` of nonzero polynomials is a Gröbner basis of
`Ideal.span G` iff every pairwise `S`-polynomial `ord.sPolynomial g₁ g₂` admits a standard
zero-remainder representation `HasZeroRem ord G` modulo `G`. -/
theorem buchberger_sPoly_criterion_iff {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {G : Finset (MvPolynomial (Fin n) K)} (hG0 : ∀ g ∈ G, g ≠ 0) :
    IsGroebnerBasis ord (Ideal.span (G : Set (MvPolynomial (Fin n) K))) G ↔
      ∀ g₁ ∈ G, ∀ g₂ ∈ G, HasZeroRem ord G (ord.sPolynomial g₁ g₂) := by
  constructor
  · intro hG g₁ hg₁ g₂ hg₂
    obtain ⟨q, r, hdec, hrem, hq_le, _⟩ := finset_division_of_div ord G (ord.sPolynomial g₁ g₂)
    have hr_mem : r ∈ Ideal.span (G : Set (MvPolynomial (Fin n) K)) :=
      (sub_eq_of_eq_add' hdec).symm ▸ (Ideal.span _).sub_mem (sPolynomial_mem_span ord hg₁ hg₂)
        ((Ideal.span _).sum_mem fun g hg =>
          (Ideal.span _).mul_mem_left (q g) (Ideal.subset_span hg))
    rw [eq_zero_of_mem_of_isNormalRem hG hr_mem hrem, add_zero] at hdec
    exact ⟨q, hdec, fun g hgG _ => hq_le g hgG⟩
  · intro hS
    refine ⟨Ideal.subset_span, hG0, fun f hfI hf0 => ?_⟩
    let RepLe : ord.syn → Prop := fun δ =>
      ∃ h : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K,
        f = ∑ g ∈ G, h g * g ∧ ∀ g ∈ G, ord.toSyn (ord.degree (h g * g)) ≤ δ
    have hex_rep : ∃ δ : ord.syn, RepLe δ := by
      obtain ⟨h, _, hf_eq⟩ := Submodule.mem_span_finset.mp hfI
      exact ⟨G.sup fun g => ord.toSyn (ord.degree (h g * g)), h, hf_eq.symm,
        fun g hg => Finset.le_sup (f := fun g => ord.toSyn (ord.degree (h g * g))) hg⟩
    let δ : ord.syn := wellFounded_lt.min {δ | RepLe δ} hex_rep
    obtain ⟨h, hf_eq, hbound⟩ : RepLe δ := wellFounded_lt.min_mem {δ | RepLe δ} hex_rep
    rcases (hf_eq ▸ ord.degree_sum_le.trans (Finset.sup_le hbound)).lt_or_eq with hlt_fδ | heq_fδ
    · obtain ⟨δ', h', hδ'_lt, hf_eq', hbound'⟩ :=
        exists_lower_rep_of_degree_lt ord hG0 hS hf_eq hbound hlt_fδ
      exact False.elim (wellFounded_lt.not_lt_min {δ | RepLe δ} ⟨h', hf_eq', hbound'⟩ hδ'_lt)
    · have hf_coeff : (∑ g ∈ G, h g * g).coeff (ord.degree f) ≠ 0 :=
        hf_eq ▸ ord.coeff_degree_ne_zero_iff.mpr hf0
      rw [MvPolynomial.coeff_sum] at hf_coeff
      obtain ⟨g, hgG, hg_coeff⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf_coeff
      have hne : h g * g ≠ 0 := fun h0 =>
        hg_coeff (by rw [h0, AddMonoidAlgebra.coeff_zero, zero_apply])
      have hlm_eq : ord.degree (h g * g) = ord.degree f := ord.toSyn.injective (le_antisymm
        ((hbound g hgG).trans heq_fδ.symm.le)
        (ord.le_degree (MvPolynomial.mem_support_iff.mpr hg_coeff)))
      rw [ord.degree_mul (left_ne_zero_of_mul hne) (hG0 g hgG)] at hlm_eq
      exact ⟨g, hgG, hlm_eq ▸ le_add_self⟩

section CompletionHelpers
variable {n : ℕ} {K : Type u} [Field K]

private def BuchbergerStepWitness (ord : MonomialOrder (Fin n))
    (G : Finset (MvPolynomial (Fin n) K)) (r : MvPolynomial (Fin n) K) : Prop :=
  ∃ g₁ ∈ G, ∃ g₂ ∈ G, ∃ q : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K,
    ¬ HasZeroRem ord G (ord.sPolynomial g₁ g₂) ∧
      r ≠ 0 ∧
      ord.sPolynomial g₁ g₂ = (∑ g ∈ G, q g * g) + r ∧
      IsNormalRem ord G r ∧
      (∀ g ∈ G, q g * g ≠ 0 →
        ord.toSyn (ord.degree (q g * g)) ≤ ord.toSyn (ord.degree (ord.sPolynomial g₁ g₂))) ∧
      ord.toSyn (ord.degree r) ≤ ord.toSyn (ord.degree (ord.sPolynomial g₁ g₂))

private lemma buchberger_step_exists (ord : MonomialOrder (Fin n))
    {G : Finset (MvPolynomial (Fin n) K)} (hGnz : ∀ g ∈ G, g ≠ 0)
    (hnotgb : ¬ IsGroebnerBasis ord (Ideal.span (G : Set (MvPolynomial (Fin n) K))) G) :
    ∃ r : MvPolynomial (Fin n) K, BuchbergerStepWitness ord G r := by
  have hnotall : ¬ ∀ g₁ ∈ G, ∀ g₂ ∈ G, HasZeroRem ord G (ord.sPolynomial g₁ g₂) :=
    fun hall => hnotgb ((buchberger_sPoly_criterion_iff ord hGnz).mpr hall)
  push Not at hnotall
  obtain ⟨g₁, hg₁, g₂, hg₂, hnoz⟩ := hnotall
  obtain ⟨q, r, hdec, hrem, hq_le, hr_le⟩ := finset_division_of_div ord G (ord.sPolynomial g₁ g₂)
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hdec
    exact hnoz ⟨q, hdec, fun g hg _ => hq_le g hg⟩
  exact ⟨r, g₁, hg₁, g₂, hg₂, q, hnoz, hr0, hdec, hrem, fun g hg _ => hq_le g hg, hr_le⟩

private lemma span_insert_of_stepWitness [DecidableEq (MvPolynomial (Fin n) K)]
    (ord : MonomialOrder (Fin n)) {G : Finset (MvPolynomial (Fin n) K)}
    {r : MvPolynomial (Fin n) K} (hw : BuchbergerStepWitness ord G r) :
    Ideal.span ((insert r G : Finset (MvPolynomial (Fin n) K)) : Set (MvPolynomial (Fin n) K)) =
      Ideal.span (G : Set (MvPolynomial (Fin n) K)) := by
  obtain ⟨g₁, hg₁, g₂, hg₂, q, _, _, hdec, _, _, _⟩ := hw
  refine le_antisymm ?_ (Ideal.span_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
  rw [Finset.coe_insert, Ideal.span_le]
  rintro p (rfl | hp)
  · exact (sub_eq_of_eq_add' hdec).symm ▸ (Ideal.span _).sub_mem (sPolynomial_mem_span ord hg₁ hg₂)
      ((Ideal.span _).sum_mem fun g hg => (Ideal.span _).mul_mem_left (q g) (Ideal.subset_span hg))
  · exact Ideal.subset_span hp

end CompletionHelpers

/-- Buchberger completion step and finite termination via Dickson's upper-set ACC:
every finite generating set `G₀` of nonzero polynomials extends by finitely many nonzero normal
division remainders of failing pairwise `S`-polynomials (recording the division decomposition and
quotient/remainder multidegree bounds at every step) to a Gröbner basis spanning the same ideal. -/
theorem buchberger_completion_correct {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) (G₀ : Finset (MvPolynomial (Fin n) K))
    (hG₀ : ∀ g ∈ G₀, g ≠ 0) :
    ∃ (steps : ℕ) (chain : Fin (steps + 1) → Finset (MvPolynomial (Fin n) K)),
      chain 0 = G₀ ∧
        (∀ s : Fin steps,
          ∃ g₁ ∈ chain s.castSucc, ∃ g₂ ∈ chain s.castSucc,
            ∃ (q : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K)
              (r : MvPolynomial (Fin n) K),
              ¬ HasZeroRem ord (chain s.castSucc) (ord.sPolynomial g₁ g₂) ∧
                r ≠ 0 ∧
                ord.sPolynomial g₁ g₂ = (∑ g ∈ chain s.castSucc, q g * g) + r ∧
                IsNormalRem ord (chain s.castSucc) r ∧
                (∀ g ∈ chain s.castSucc, q g * g ≠ 0 →
                  ord.toSyn (ord.degree (q g * g)) ≤
                    ord.toSyn (ord.degree (ord.sPolynomial g₁ g₂))) ∧
                ord.toSyn (ord.degree r) ≤ ord.toSyn (ord.degree (ord.sPolynomial g₁ g₂)) ∧
                (∀ p : MvPolynomial (Fin n) K,
                  p ∈ chain s.succ ↔ p = r ∨ p ∈ chain s.castSucc)) ∧
        Ideal.span (chain (Fin.last steps) : Set (MvPolynomial (Fin n) K)) =
          Ideal.span (G₀ : Set (MvPolynomial (Fin n) K)) ∧
        IsGroebnerBasis ord (Ideal.span (G₀ : Set (MvPolynomial (Fin n) K)))
          (chain (Fin.last steps)) := by
  let : DecidableEq (MvPolynomial (Fin n) K) := Classical.decEq _
  let State := {G : Finset (MvPolynomial (Fin n) K) // ∀ g ∈ G, g ≠ 0}
  let advance : State → State := fun S =>
    letI := Classical.dec (IsGroebnerBasis ord (Ideal.span (S.val : Set _)) S.val)
    if h : IsGroebnerBasis ord (Ideal.span (S.val : Set _)) S.val then S
    else
      let hex := buchberger_step_exists ord S.property h
      ⟨insert (Classical.choose hex) S.val, fun p hp =>
        (Finset.mem_insert.mp hp).elim (fun hpeq => by
          obtain ⟨_, _, _, _, _, _, hr0, _, _, _, _⟩ := Classical.choose_spec hex
          exact hpeq ▸ hr0) (S.property p)⟩
  have hadv_neg : ∀ S : State,
      ¬ IsGroebnerBasis ord (Ideal.span (S.val : Set _)) S.val →
      ∃ r, BuchbergerStepWitness ord S.val r ∧ (advance S).val = insert r S.val := fun S hnot => by
    dsimp only [advance]
    simp only [hnot, ↓reduceDIte]
    exact ⟨_, Classical.choose_spec (buchberger_step_exists ord S.property hnot), rfl⟩
  let seq : ℕ → State := Nat.rec ⟨G₀, hG₀⟩ fun _ S => advance S
  have hstep_inv : ∀ k : ℕ, (seq k).val ⊆ (seq (k + 1)).val ∧
      Ideal.span ((seq (k + 1)).val : Set (MvPolynomial (Fin n) K)) =
        Ideal.span ((seq k).val : Set (MvPolynomial (Fin n) K)) := fun k => by
    rw [show seq (k + 1) = advance (seq k) from rfl]
    by_cases h : IsGroebnerBasis ord (Ideal.span ((seq k).val : Set _)) (seq k).val
    · simp only [advance, h, ↓reduceDIte, subset_rfl, and_self]
    · obtain ⟨_, hw, heq⟩ := hadv_neg _ h
      exact ⟨heq ▸ Finset.subset_insert _ _, heq ▸ span_insert_of_stepWitness ord hw⟩
  have hspan_seq : ∀ k : ℕ, Ideal.span ((seq k).val : Set (MvPolynomial (Fin n) K)) =
      Ideal.span (G₀ : Set (MvPolynomial (Fin n) K)) :=
    Nat.rec rfl fun k ih => (hstep_inv k).right.trans ih
  let M : ℕ → Set (Fin n →₀ ℕ) := fun k =>
    (upperClosure (((seq k).val.image ord.degree : Finset (Fin n →₀ ℕ)) :
      Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ))
  obtain ⟨N, hN⟩ := dickson_monoideal_acc M (fun _ => UpperSet.upper _) fun k β ⟨γ, hγ, hγβ⟩ => by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hγ
    exact ⟨ord.degree g, Finset.mem_image_of_mem _ ((hstep_inv k).left hg), hγβ⟩
  have hex_gb : ∃ k : ℕ, IsGroebnerBasis ord (Ideal.span ((seq k).val : Set _)) (seq k).val := by
    refine ⟨N, by_contra fun hnot => ?_⟩
    obtain ⟨r, ⟨_, _, _, _, _, _, hr0, _, hrrem, _, _⟩, heq⟩ := hadv_neg (seq N) hnot
    obtain ⟨γ, hγ, hle⟩ : ord.degree r ∈ M N := (hN (N + 1) (Nat.le_succ N)) ▸
      ⟨ord.degree r, Finset.mem_image_of_mem _ (heq ▸ Finset.mem_insert_self r _), le_rfl⟩
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hγ
    exact hrrem (ord.degree r) (ord.degree_mem_support hr0) g hg ((seq N).property g hg) hle
  let : DecidablePred (fun k : ℕ =>
      IsGroebnerBasis ord (Ideal.span ((seq k).val : Set _)) (seq k).val) := Classical.decPred _
  let steps : ℕ := Nat.find hex_gb
  refine ⟨steps, fun i => (seq i.val).val, rfl, fun s => ?_, hspan_seq steps,
    hspan_seq steps ▸ Nat.find_spec hex_gb⟩
  obtain ⟨r, ⟨g₁, hg₁, g₂, hg₂, q, hnoz, hr0, hdec, hrrem, hq_le, hr_le⟩, heq⟩ :=
    hadv_neg (seq s.val) (Nat.find_min hex_gb s.isLt)
  exact ⟨g₁, hg₁, g₂, hg₂, q, r, hnoz, hr0, hdec, hrrem, hq_le, hr_le, fun p => by
    change p ∈ (advance (seq s.val)).val ↔ p = r ∨ p ∈ (seq s.val).val
    rw [heq, Finset.mem_insert]⟩

end Cslib.RingTheory.BuchbergerGroebner
