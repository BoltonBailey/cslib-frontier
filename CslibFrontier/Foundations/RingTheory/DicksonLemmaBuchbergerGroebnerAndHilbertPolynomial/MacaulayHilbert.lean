/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.DicksonLemmaBuchbergerGroebnerAndHilbertPolynomial.Buchberger
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import CslibFrontier.Foundations.Algebra.Polynomial.BinomialBasis
import Mathlib.Data.Sym.Card

/-!
# Macaulay's Quotient Basis and Hilbert's Hilbert Polynomial Theorem

Pure-algebraic (`assert_not_exists Real`, `assert_not_exists Complex`) development of Macaulay's
standard-monomial quotient basis, zero-dimensionality, monomial and computable Hilbert functions,
stars-and-bars `hilbertMonoFunc_empty`, unique monomial Hilbert polynomials in `ℚ[X]`, and
order-independent Hilbert polynomials of homogeneous ideals.

## Main definitions

* `Cslib.RingTheory.BuchbergerGroebner.stdMonoms`,
  `Cslib.RingTheory.BuchbergerGroebner.macaulayQuotientBasis` (with `@[simp]` lemma
  `Cslib.RingTheory.BuchbergerGroebner.macaulayQuotientBasis_apply`),
  `Cslib.RingTheory.BuchbergerGroebner.hilbertMonoFunc`,
  `Cslib.RingTheory.BuchbergerGroebner.hilbertBasisFunc`,
  `Cslib.RingTheory.BuchbergerGroebner.homogQuotPiece`.

## Main results

* `Cslib.RingTheory.BuchbergerGroebner.stdMonoms_eq_of_isGroebnerBasis`,
  `Cslib.RingTheory.BuchbergerGroebner.macaulay_basis_and_finiteDimensional_iff`,
  `Cslib.RingTheory.BuchbergerGroebner.hilbertMonoFunc_upperClosure_eq_hilbertBasisFunc`,
  `Cslib.RingTheory.BuchbergerGroebner.hilbertMonoFunc_empty`,
  `Cslib.RingTheory.BuchbergerGroebner.hilbert_monoideal_polynomial_existsUnique`,
  `Cslib.RingTheory.BuchbergerGroebner.hilbert_homogeneous_ideal_polynomial`.

## References

* F. S. Macaulay (1927), *Some properties of enumeration in the theory of modular systems*, Proc.
  London Math. Soc. (2) 26, 531–555.
* D. Hilbert (1890), *Ueber die Theorie der algebraischen Formen*, Math. Ann. 36, 473–534 (§IV).
* D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer,
  2015 (Ch. 5 §3; Ch. 9 §§2–3).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.BuchbergerGroebner

open scoped BigOperators MonomialOrder

universe u v

/-! ### 1. Macaulay's standard-monomial quotient basis and zero-dimensionality -/

/-- Standard monomials of an ideal `I` under `ord` (exponent vectors outside `leadMonoideal`). -/
@[expose] def stdMonoms {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) : Set (Fin n →₀ ℕ) :=
  {α : Fin n →₀ ℕ | α ∉ leadMonoideal ord I}

/-- Explicit description of `stdMonoms ord I` from any Gröbner basis `G` of `I`. -/
theorem stdMonoms_eq_of_isGroebnerBasis {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G) :
    stdMonoms ord I = {α : Fin n →₀ ℕ | ∀ g ∈ G, ¬ ord.degree g ≤ α} := by
  ext α
  change α ∉ leadMonoideal ord I ↔ ∀ g ∈ G, ¬ ord.degree g ≤ α
  refine ⟨fun hnot g hgG hle =>
    hnot (isUpperSet_leadMonoideal ord I hle ⟨g, hG.left hgG, hG.right.left g hgG, rfl⟩), ?_⟩
  rintro hall ⟨f, hfI, hf0, rfl⟩
  obtain ⟨g, hgG, hle⟩ := hG.right.right f hfI hf0
  exact hall g hgG hle

section MacaulayHelpers
variable {n : ℕ} {K : Type u} [Field K]

private lemma stdMonoms_linearIndependent (ord : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) :
    LinearIndependent K (fun α : stdMonoms ord I =>
      Ideal.Quotient.mk I (MvPolynomial.monomial α.val (1 : K))) := by
  rw [linearIndependent_iff']
  intro s c hsum α hαs
  let r : MvPolynomial (Fin n) K := ∑ β ∈ s, c β • MvPolynomial.monomial β.val (1 : K)
  have hrI : r ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp <|
    ((map_sum (Ideal.Quotient.mkₐ K I) _ s).trans
      (Finset.sum_congr rfl fun _ _ => map_smul (Ideal.Quotient.mkₐ K I) _ _)).trans hsum
  have hcoeff : ∀ γ : Fin n →₀ ℕ, r.coeff γ = ∑ β ∈ s, if β.val = γ then c β else 0 := fun γ => by
    simp only [r, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul_apply,
      MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
    exact Finset.sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl
  have hr0 : r = 0 := by
    by_contra hne
    obtain ⟨β, _, hβne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (hcoeff (ord.degree r) ▸ ord.coeff_degree_ne_zero_iff.mpr hne)
    by_cases heq : β.val = ord.degree r
    · exact β.property (heq ▸ ⟨r, hrI, hne, rfl⟩)
    · simp only [heq, ↓reduceIte, ne_eq, not_true_eq_false] at hβne
  have hα_coeff : r.coeff α.val = c α := by
    rw [hcoeff, Finset.sum_eq_single α
      (fun β _ hβα => by
        simp only [show β.val ≠ α.val from fun h => hβα (Subtype.ext h), ↓reduceIte])
      (fun hnot => False.elim (hnot hαs))]
    simp only [↓reduceIte]
  rw [hr0, AddMonoidAlgebra.coeff_zero, zero_apply] at hα_coeff
  exact hα_coeff.symm

private lemma mk_eq_sum_support_monomial (I : Ideal (MvPolynomial (Fin n) K))
    (r : MvPolynomial (Fin n) K) :
    Ideal.Quotient.mk I r =
      ∑ α ∈ r.support, r.coeff α • Ideal.Quotient.mk I (MvPolynomial.monomial α (1 : K)) := by
  conv_lhs => rw [r.as_sum]
  exact (map_sum (Ideal.Quotient.mkₐ K I) _ _).trans (Finset.sum_congr rfl fun α _ => by
    rw [show MvPolynomial.monomial α (r.coeff α) = r.coeff α • MvPolynomial.monomial α (1 : K) by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
    exact map_smul (Ideal.Quotient.mkₐ K I) _ _)

private lemma stdMonoms_span_top (ord : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) :
    ⊤ ≤ Submodule.span K (Set.range (fun α : stdMonoms ord I =>
      Ideal.Quotient.mk I (MvPolynomial.monomial α.val (1 : K)))) := by
  intro x _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨G, hG⟩ := (exists_isGroebnerBasis_and_span ord I).left
  have hnf := groebnerNormalForm_spec ord hG f
  have hrem := (isNormalRem_iff_not_mem_leadMonoideal hG _).mp hnf.right
  rw [Ideal.Quotient.eq.mpr hnf.left, mk_eq_sum_support_monomial I _]
  exact Submodule.sum_mem _ fun α hα =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨α, hrem α hα⟩, rfl⟩)

end MacaulayHelpers

/-- F. S. Macaulay's (1927) standard-monomial quotient basis: the cosets `X^α mod I` for
`α ∈ stdMonoms ord I` form a `K`-basis of `MvPolynomial (Fin n) K ⧸ I`. -/
noncomputable def macaulayQuotientBasis {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) :
    Module.Basis (stdMonoms ord I) K (MvPolynomial (Fin n) K ⧸ I) :=
  Module.Basis.mk (stdMonoms_linearIndependent ord I) (stdMonoms_span_top ord I)

/-- Evaluation of `macaulayQuotientBasis` at a standard monomial `α`. -/
@[simp] theorem macaulayQuotientBasis_apply {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) (α : stdMonoms ord I) :
    macaulayQuotientBasis ord I α =
      Ideal.Quotient.mk I (MvPolynomial.monomial α.val (1 : K)) :=
  Module.Basis.mk_apply _ _ α

/-- Macaulay's zero-dimensionality pure-power criterion (`iff`) and exact quotient dimension:
`MvPolynomial (Fin n) K ⧸ I` is finite-dimensional over `K` iff `leadMonoideal ord I` contains a
pure power `Finsupp.single i d` for every variable `i : Fin n`, in which case its `K`-dimension
equals `(stdMonoms ord I).ncard`. -/
theorem macaulay_basis_and_finiteDimensional_iff {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) :
    (FiniteDimensional K (MvPolynomial (Fin n) K ⧸ I) ↔
      ∀ i : Fin n, ∃ d : ℕ, Finsupp.single i d ∈ leadMonoideal ord I) ∧
    (FiniteDimensional K (MvPolynomial (Fin n) K ⧸ I) →
      Module.finrank K (MvPolynomial (Fin n) K ⧸ I) = (stdMonoms ord I).ncard) := by
  refine ⟨⟨fun _ i => ?_, fun hpure => ?_⟩, fun _ => ?_⟩
  · have : Finite (stdMonoms ord I) := Module.Finite.finite_basis (macaulayQuotientBasis ord I)
    by_contra hno
    push Not at hno
    exact (Set.infinite_range_of_injective (Finsupp.single_injective i))
      ((Set.toFinite (stdMonoms ord I)).subset fun _ ⟨d, hd⟩ => hd ▸ hno d)
  · let box : Finset (Fin n → ℕ) :=
      Fintype.piFinset fun i => Finset.range (Classical.choose (hpure i))
    have hsub : stdMonoms ord I ⊆ Finsupp.equivFunOnFinite.symm '' (box : Set (Fin n → ℕ)) := by
      intro α hα
      refine ⟨Finsupp.equivFunOnFinite α, ?_, Finsupp.equivFunOnFinite.symm_apply_apply α⟩
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      by_contra hge
      push Not at hge
      exact hα (isUpperSet_leadMonoideal ord I (Finsupp.single_le_iff.mpr hge)
        (Classical.choose_spec (hpure i)))
    have : Fintype (stdMonoms ord I) :=
      ((box.finite_toSet.image Finsupp.equivFunOnFinite.symm).subset hsub).fintype
    exact Module.Finite.of_basis (macaulayQuotientBasis ord I)
  · have : Finite (stdMonoms ord I) := Module.Finite.finite_basis (macaulayQuotientBasis ord I)
    have : Fintype (stdMonoms ord I) := Fintype.ofFinite _
    rw [Module.finrank_eq_card_basis (macaulayQuotientBasis ord I), Set.fintypeCard_eq_ncard]

/-! ### 2. Monomial Hilbert functions and Hilbert polynomials -/

/-- Monomial Hilbert function `hilbertMonoFunc M d = #{α : Fin n →₀ ℕ | α.degree = d ∧ α ∉ M}`. -/
@[expose] noncomputable def hilbertMonoFunc {n : ℕ} (M : Set (Fin n →₀ ℕ)) (d : ℕ) : ℕ :=
  Set.ncard {α : Fin n →₀ ℕ | α.degree = d ∧ α ∉ M}

/-- Computable Hilbert function for a finite monomial generator set `B : Finset (Fin n →₀ ℕ)`. -/
@[expose] def hilbertBasisFunc {n : ℕ} (B : Finset (Fin n →₀ ℕ)) (d : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter fun α =>
    (∑ i : Fin n, α i) = d ∧ ∀ β ∈ B, ¬ ∀ i : Fin n, β i ≤ α i).card

/-- Agreement of `hilbertMonoFunc` on `upperClosure B` with computable `hilbertBasisFunc B`. -/
theorem hilbertMonoFunc_upperClosure_eq_hilbertBasisFunc {n : ℕ}
    (B : Finset (Fin n →₀ ℕ)) (d : ℕ) :
    hilbertMonoFunc (upperClosure (B : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ)) d =
      hilbertBasisFunc B d := by
  unfold hilbertMonoFunc hilbertBasisFunc
  let F : Finset (Fin n → ℕ) :=
    (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter fun α =>
      (∑ i : Fin n, α i) = d ∧ ∀ β ∈ B, ¬ ∀ i : Fin n, β i ≤ α i
  have hset :
      {α : Fin n →₀ ℕ | α.degree = d ∧ α ∉ (upperClosure (B : Set (Fin n →₀ ℕ)) : Set _)} =
        Finsupp.equivFunOnFinite.symm '' (F : Set (Fin n → ℕ)) := by
    ext α
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_upperClosure,
      Set.mem_image, F, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun ⟨hdeg, hnot⟩ => ⟨Finsupp.equivFunOnFinite α, ⟨fun i =>
        Nat.lt_succ_of_le (hdeg ▸ Finsupp.le_degree i α),
        (Finsupp.degree_eq_sum α).symm.trans hdeg, fun β hβ hle => hnot ⟨β, hβ, hle⟩⟩,
        Finsupp.equivFunOnFinite.symm_apply_apply α⟩,
      fun ⟨_, ⟨_, hsum, hall⟩, hf⟩ => hf ▸ ⟨(Finsupp.degree_eq_sum _).trans hsum,
        fun ⟨β, hβ, hle⟩ => hall β hβ hle⟩⟩
  rw [hset, Set.ncard_image_of_injective _ Finsupp.equivFunOnFinite.symm.injective,
    Set.ncard_coe_finset]

/-- Stars-and-bars Hilbert function of the empty monomial set in `n + 1` variables:
`hilbertMonoFunc ∅ d = C(d + n, n)`. -/
theorem hilbertMonoFunc_empty (n d : ℕ) :
    hilbertMonoFunc (∅ : Set (Fin (n + 1) →₀ ℕ)) d = Nat.choose (d + n) n := by
  unfold hilbertMonoFunc
  let e : {α : Fin (n + 1) →₀ ℕ | α.degree = d ∧ α ∉ (∅ : Set _)} ≃ Sym (Fin (n + 1)) d :=
    ((Finsupp.equivFunOnFinite (α := Fin (n + 1)) (M := ℕ)).subtypeEquiv
      (p := fun α => α.degree = d ∧ α ∉ (∅ : Set _)) (q := fun f => (∑ i, f i) = d)
      fun α => by simp only [Set.mem_empty_iff_false, not_false_eq_true, and_true,
        Finsupp.degree_eq_sum, Finsupp.equivFunOnFinite_apply]).trans
      (Sym.equivNatSumOfFintype (Fin (n + 1)) d).symm
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose,
    Fintype.card_fin, show n + 1 + d - 1 = d + n by omega, Nat.choose_symm_add]

private lemma poly_unique_eventually_eq_nat (f : ℕ → ℚ) {P Q : Polynomial ℚ} {D₁ D₂ : ℕ}
    (hP : ∀ d : ℕ, D₁ ≤ d → f d = P.eval (d : ℚ))
    (hQ : ∀ d : ℕ, D₂ ≤ d → f d = Q.eval (d : ℚ)) : P = Q := by
  refine sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot (P - Q) ?_)
  let D := max D₁ D₂
  have hginj : Function.Injective (fun k : ℕ => ((D + k : ℕ) : ℚ)) := fun _ _ h =>
    add_left_cancel (Nat.cast_injective h)
  refine (Set.infinite_range_of_injective hginj).mono ?_
  rintro _ ⟨k, rfl⟩
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub,
    ← hP (D + k) (le_trans (le_max_left D₁ D₂) (Nat.le_add_right D k)),
    ← hQ (D + k) (le_trans (le_max_right D₁ D₂) (Nat.le_add_right D k)), sub_self]

private lemma monoideal_ssupset_wf (n : ℕ) :
    WellFounded (fun A B : {S : Set (Fin n →₀ ℕ) // IsUpperSet S} => B.val ⊂ A.val) := by
  rw [RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f => ?_⟩
  obtain ⟨N, hN⟩ := dickson_monoideal_acc (fun k => (f k).val) (fun k => (f k).property)
    fun k => (f.map_rel_iff.mpr (Nat.lt_succ_self k)).subset
  exact (f.map_rel_iff.mpr (Nat.lt_succ_self N)).ne (hN (N + 1) (Nat.le_succ N)).symm

private lemma hilbertMonoFunc_split_coord {n : ℕ} (A : Set (Fin (n + 1) →₀ ℕ))
    (i₀ : Fin (n + 1)) (d' : ℕ) :
    hilbertMonoFunc A (d' + 1) =
      hilbertMonoFunc {β : Fin n →₀ ℕ | β.mapDomain i₀.succAbove ∈ A} (d' + 1) +
        hilbertMonoFunc {γ : Fin (n + 1) →₀ ℕ | γ + Finsupp.single i₀ 1 ∈ A} d' := by
  let ins : (Fin n →₀ ℕ) → (Fin (n + 1) →₀ ℕ) := Finsupp.mapDomain i₀.succAbove
  let bump : (Fin (n + 1) →₀ ℕ) → (Fin (n + 1) →₀ ℕ) := (· + Finsupp.single i₀ 1)
  let S : Set (Fin (n + 1) →₀ ℕ) := {γ | γ.degree = d' + 1 ∧ γ ∉ A}
  let S₀ : Set (Fin (n + 1) →₀ ℕ) := {γ | γ ∈ S ∧ γ i₀ = 0}
  let S₁ : Set (Fin (n + 1) →₀ ℕ) := {γ | γ ∈ S ∧ 1 ≤ γ i₀}
  have hfin : S.Finite := (Finsupp.finite_of_degree_eq _).subset fun _ h => h.left
  have hunion : S = S₀ ∪ S₁ := Set.ext fun γ =>
    ⟨fun h => (eq_or_ne (γ i₀) 0).elim (fun hz => Or.inl ⟨h, hz⟩)
      (fun hnz => Or.inr ⟨h, Nat.pos_of_ne_zero hnz⟩), fun h => h.elim And.left And.left⟩
  have hdisj : Disjoint S₀ S₁ := Set.disjoint_left.mpr fun _ h0 h1 =>
    Nat.not_le.mpr Nat.zero_lt_one (h0.right ▸ h1.right)
  have hS0 : S₀ = ins '' {β : Fin n →₀ ℕ | β.degree = d' + 1 ∧ ins β ∉ A} := by
    ext γ
    simp only [S₀, S, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨hdeg, hnotA⟩, hzi⟩ => ?_, fun ⟨β, ⟨hβdeg, hβnot⟩, hβ⟩ => hβ ▸
      ⟨⟨(Finsupp.degree_mapDomain _ β).trans hβdeg, hβnot⟩,
        Finsupp.mapDomain_of_notMem_range β i₀ fun ⟨k, hk⟩ => Fin.succAbove_ne i₀ k hk⟩⟩
    let β : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => γ (i₀.succAbove k)
    have hins : ins β = γ := Finsupp.ext fun j =>
      Fin.succAboveCases (α := fun j => ins β j = γ j) i₀
        (by
          rw [Finsupp.mapDomain_of_notMem_range β i₀ fun ⟨k, hk⟩ => Fin.succAbove_ne i₀ k hk, hzi])
        (fun k => Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective β k) j
    exact ⟨β, ⟨(Finsupp.degree_mapDomain i₀.succAbove β).symm.trans
      ((congrArg Finsupp.degree hins).trans hdeg), fun hmem => hnotA (hins ▸ hmem)⟩, hins⟩
  have hS1 : S₁ = bump '' {γ : Fin (n + 1) →₀ ℕ | γ.degree = d' ∧ bump γ ∉ A} := by
    ext γ
    simp only [S₁, S, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨hdeg, hnotA⟩, hpos⟩ => ?_, fun ⟨γ', ⟨hdeg', hnot⟩, hγ'⟩ => hγ' ▸
      ⟨⟨(map_add Finsupp.degree γ' _).trans (by rw [Finsupp.degree_single, hdeg']), hnot⟩, ?_⟩⟩
    · have hbump : bump (γ - Finsupp.single i₀ 1) = γ :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)
      have hd : (γ - Finsupp.single i₀ 1).degree + 1 = d' + 1 := by
        have h := congrArg Finsupp.degree hbump
        rwa [map_add, Finsupp.degree_single, hdeg] at h
      exact ⟨γ - Finsupp.single i₀ 1, ⟨Nat.succ.inj hd, fun hmem => hnotA (hbump ▸ hmem)⟩, hbump⟩
    · simp only [bump, FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same]
      omega
  unfold hilbertMonoFunc
  change S.ncard = _
  rw [hunion, Set.ncard_union_eq hdisj (hfin.subset fun _ h => h.left)
      (hfin.subset fun _ h => h.left),
    hS0, Set.ncard_image_of_injective _ (Finsupp.mapDomain_injective Fin.succAbove_right_injective),
    hS1, Set.ncard_image_of_injective _ (add_left_injective _)]
  rfl

private lemma hilbertPoly_step_degree {n : ℕ} {P₀ P₁ : Polynomial ℚ}
    (hdeg₀ : P₀ = 0 ∨ P₀.natDegree < n) (hdeg₁ : P₁ = 0 ∨ P₁.natDegree < n + 1) :
    P₀ + P₁.comp (Polynomial.X - 1) = 0 ∨
      (P₀ + P₁.comp (Polynomial.X - 1)).natDegree < n + 1 := by
  have hdeg_comp : P₁.comp (Polynomial.X - 1) = 0 ∨
      (P₁.comp (Polynomial.X - 1)).natDegree < n + 1 := by
    rcases hdeg₁ with rfl | hlt1
    · exact Or.inl Polynomial.zero_comp
    · right
      have hle := Polynomial.natDegree_comp_le (p := P₁) (q := Polynomial.X - 1)
      rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C, mul_one] at hle
      exact lt_of_le_of_lt hle hlt1
  rcases hdeg₀ with rfl | hlt0
  · simpa only [zero_add] using hdeg_comp
  · rcases hdeg_comp with hP1c | hlt1c
    · rw [hP1c, add_zero]
      exact Or.inr (Nat.lt_trans hlt0 (Nat.lt_succ_self n))
    · exact Or.inr (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
        (max_lt (Nat.lt_trans hlt0 (Nat.lt_succ_self n)) hlt1c))

private lemma empty_hilbertPoly_exists (n : ℕ) :
    ∃ P : Polynomial ℚ, (P = 0 ∨ P.natDegree < n + 1) ∧
      ∀ d : ℕ, ((hilbertMonoFunc (∅ : Set (Fin (n + 1) →₀ ℕ)) d : ℕ) : ℚ) = P.eval (d : ℚ) := by
  let P : Polynomial ℚ := (Polynomial.binomPoly ℚ n).comp (Polynomial.X + Polynomial.C (n : ℚ))
  refine ⟨P, Or.inr (by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_binomPoly,
      Polynomial.natDegree_X_add_C, mul_one]
    exact Nat.lt_succ_self n), fun d => ?_⟩
  rw [hilbertMonoFunc_empty, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, ← Nat.cast_add,
    Polynomial.eval_binomPoly_natCast_of_charZero]

private lemma hilbertMonoFunc_exists_poly : ∀ (n : ℕ) (M : Set (Fin n →₀ ℕ)), IsUpperSet M →
    ∃ P : Polynomial ℚ, (P = 0 ∨ P.natDegree < n) ∧
      ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d → ((hilbertMonoFunc M d : ℕ) : ℚ) = P.eval (d : ℚ)
  | 0, M, _ => by
    refine ⟨0, Or.inl rfl, 1, fun d hd => ?_⟩
    have hempty : {α : Fin 0 →₀ ℕ | α.degree = d ∧ α ∉ M} = ∅ :=
      Set.eq_empty_of_forall_notMem fun α ⟨hdeg, _⟩ =>
        Nat.pos_iff_ne_zero.mp hd
          (hdeg.symm.trans ((Finsupp.degree_eq_sum α).trans Finset.sum_empty))
    rw [hilbertMonoFunc, Polynomial.eval_zero, hempty, Set.ncard_empty, Nat.cast_zero]
  | n + 1, M, hM => by
    have ih_n := hilbertMonoFunc_exists_poly n
    suffices h : ∀ A : {S : Set (Fin (n + 1) →₀ ℕ) // IsUpperSet S},
        ∃ P : Polynomial ℚ, (P = 0 ∨ P.natDegree < n + 1) ∧
          ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d → ((hilbertMonoFunc A.val d : ℕ) : ℚ) = P.eval (d : ℚ) from
      h ⟨M, hM⟩
    intro A
    induction A using (monoideal_ssupset_wf (n + 1)).induction with
    | h A ih_M =>
      by_cases hAempty : A.val = ∅
      · obtain ⟨P, hdeg, heval⟩ := empty_hilbertPoly_exists n
        exact ⟨P, hdeg, 0, fun d _ => hAempty.symm ▸ heval d⟩
      · by_cases h0 : (0 : Fin (n + 1) →₀ ℕ) ∈ A.val
        · refine ⟨0, Or.inl rfl, 0, fun d _ => ?_⟩
          have hempty : {α : Fin (n + 1) →₀ ℕ | α.degree = d ∧ α ∉ A.val} = ∅ :=
            Set.eq_empty_of_forall_notMem fun _ h => h.right (A.property zero_le h0)
          rw [hilbertMonoFunc, Polynomial.eval_zero, hempty, Set.ncard_empty, Nat.cast_zero]
        · have hAne : A.val.Nonempty := Set.ne_empty_iff_nonempty.mp hAempty
          let α : Fin (n + 1) →₀ ℕ := wellFounded_lt.min A.val hAne
          have hαA : α ∈ A.val := wellFounded_lt.min_mem A.val hAne
          obtain ⟨i₀, hi₀_mem⟩ := Finsupp.support_nonempty_iff.mpr (fun heq => h0 (heq ▸ hαA))
          have hi₀ : 1 ≤ α i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀_mem)
          let M₀ : Set (Fin n →₀ ℕ) := {β | β.mapDomain i₀.succAbove ∈ A.val}
          let M₁ : Set (Fin (n + 1) →₀ ℕ) := {γ | γ + Finsupp.single i₀ 1 ∈ A.val}
          have hssub : A.val ⊂ M₁ := by
            refine ⟨fun _ hγ => A.property le_self_add hγ, fun hsub => ?_⟩
            have hα'_A : α - Finsupp.single i₀ 1 ∈ A.val :=
              hsub (show (α - Finsupp.single i₀ 1) + Finsupp.single i₀ 1 ∈ A.val by
                rwa [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi₀)])
            have hi_eq := congrArg (fun f : Fin (n + 1) →₀ ℕ => f i₀)
              (eq_of_le_of_not_lt tsub_le_self (wellFounded_lt.not_lt_min A.val hα'_A))
            simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at hi_eq
            omega
          obtain ⟨P₀, hdeg₀, D₀, hD₀⟩ := ih_n M₀ (fun _ _ hle h1 =>
            A.property (Finsupp.mapDomain_mono hle) h1)
          obtain ⟨P₁, hdeg₁, D₁, hD₁⟩ := ih_M ⟨M₁, fun _ _ hle h1 =>
            A.property (add_le_add_left hle _) h1⟩ hssub
          refine ⟨P₀ + P₁.comp (Polynomial.X - 1), hilbertPoly_step_degree hdeg₀ hdeg₁,
            max D₀ (D₁ + 1), fun d hd => ?_⟩
          obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
          rw [hilbertMonoFunc_split_coord A.val i₀ d', Nat.cast_add,
            hD₀ (d' + 1) (le_trans (le_max_left D₀ (D₁ + 1)) hd),
            hD₁ d' (Nat.le_of_succ_le_succ (le_trans (le_max_right D₀ (D₁ + 1)) hd)),
            Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_one]
          congr 2
          push_cast
          ring

/-- D. Hilbert's (1890) monomial Hilbert polynomial theorem (`∃!`): for every monomial upper set
`M : Set (Fin n →₀ ℕ)`, there exists a unique polynomial `P : Polynomial ℚ` that eventually agrees
with `d ↦ (hilbertMonoFunc M d : ℚ)`, and `P` satisfies `P = 0 ∨ P.natDegree < n`. -/
theorem hilbert_monoideal_polynomial_existsUnique {n : ℕ} {M : Set (Fin n →₀ ℕ)}
    (hM : IsUpperSet M) :
    (∃! P : Polynomial ℚ,
      ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d → ((hilbertMonoFunc M d : ℕ) : ℚ) = P.eval (d : ℚ)) ∧
    ∀ (P : Polynomial ℚ) (D₀ : ℕ),
      (∀ d : ℕ, D₀ ≤ d → ((hilbertMonoFunc M d : ℕ) : ℚ) = P.eval (d : ℚ)) →
        P = 0 ∨ P.natDegree < n := by
  obtain ⟨P₀, hdeg₀, D₀, hD₀⟩ := hilbertMonoFunc_exists_poly n M hM
  refine ⟨⟨P₀, ⟨D₀, hD₀⟩, fun P ⟨D, hD⟩ =>
      poly_unique_eventually_eq_nat (fun d => ((hilbertMonoFunc M d : ℕ) : ℚ)) hD hD₀⟩,
    fun P D hD => ?_⟩
  rwa [poly_unique_eventually_eq_nat (fun d => ((hilbertMonoFunc M d : ℕ) : ℚ)) hD hD₀]

/-! ### 3. Graded quotient pieces and Hilbert polynomials of homogeneous ideals -/

/-- Degree-`d` graded piece of `MvPolynomial (Fin n) K ⧸ I` (image of homogeneous degree-`d`
polynomials under `Ideal.Quotient.mkₐ K I`). -/
@[expose] noncomputable def homogQuotPiece {n : ℕ} {K : Type u} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) :
    Submodule K (MvPolynomial (Fin n) K ⧸ I) :=
  Submodule.map (Ideal.Quotient.mkₐ K I).toLinearMap
    (MvPolynomial.homogeneousSubmodule (Fin n) K d)

section GradedHilbert

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma finrank_homogQuotPiece_eq_hilbertMonoFunc {n : ℕ} {K : Type u} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K))
    (ord : MonomialOrder.{0, v} (Fin n)) (d : ℕ) :
    Module.finrank K (homogQuotPiece I d) = hilbertMonoFunc (leadMonoideal ord I) d := by
  let stdDeg : Set (Fin n →₀ ℕ) := {α : Fin n →₀ ℕ | α.degree = d ∧ α ∉ leadMonoideal ord I}
  have hfin : stdDeg.Finite := (Finsupp.finite_of_degree_eq d).subset fun _ h => h.left
  have : Fintype stdDeg := hfin.fintype
  let vec : stdDeg → homogQuotPiece I d := fun α =>
    ⟨Ideal.Quotient.mk I (MvPolynomial.monomial α.val (1 : K)),
      ⟨MvPolynomial.monomial α.val (1 : K),
        (MvPolynomial.mem_homogeneousSubmodule d _).mpr
          (MvPolynomial.isHomogeneous_monomial 1 α.property.left), rfl⟩⟩
  have hli : LinearIndependent K vec := LinearIndependent.of_comp (homogQuotPiece I d).subtype
    ((stdMonoms_linearIndependent ord I).comp (fun β : stdDeg => ⟨β.val, β.property.right⟩)
      fun _ _ h => Subtype.ext (congrArg (Subtype.val : stdMonoms ord I → Fin n →₀ ℕ) h))
  have hspan : ⊤ ≤ Submodule.span K (Set.range vec) := by
    rintro ⟨_, ⟨f, hf_hom, rfl⟩⟩ _
    obtain ⟨G, hG⟩ := (exists_isGroebnerBasis_and_span ord I).left
    have hnf := groebnerNormalForm_spec ord hG f
    have hrem := (isNormalRem_iff_not_mem_leadMonoideal hG _).mp hnf.right
    let r_d := MvPolynomial.homogeneousComponent d (groebnerNormalForm ord hG f)
    have hsubI : f - r_d ∈ I := by
      have hhc := MvPolynomial.homogeneousComponent_mem_of_mem hI hnf.left d
      rwa [map_sub, MvPolynomial.homogeneousComponent_eq_self
        ((MvPolynomial.mem_homogeneousSubmodule d f).mp hf_hom)] at hhc
    have hmem_deg : ∀ α ∈ r_d.support, α ∈ stdDeg := fun α hα => by
      rw [MvPolynomial.support_homogeneousComponent, Finset.mem_filter] at hα
      exact ⟨hα.right, hrem α hα.left⟩
    have heq_sub : (⟨(Ideal.Quotient.mkₐ K I).toLinearMap f, ⟨f, hf_hom, rfl⟩⟩ :
        homogQuotPiece I d) =
        ∑ α ∈ r_d.support.attach, r_d.coeff α.val • vec ⟨α.val, hmem_deg α.val α.property⟩ := by
      apply Subtype.ext
      change Ideal.Quotient.mk I f = (homogQuotPiece I d).subtype _
      rw [map_sum, Ideal.Quotient.eq.mpr hsubI, mk_eq_sum_support_monomial I r_d,
        ← Finset.sum_attach r_d.support]
      exact Finset.sum_congr rfl fun _ _ => rfl
    rw [heq_sub]
    exact Submodule.sum_mem _ fun α _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨α.val, hmem_deg α.val α.property⟩, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hspan), Set.fintypeCard_eq_ncard]
  rfl

/-- Macaulay–Hilbert theorem for homogeneous ideals: for every homogeneous ideal `I`
(`I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K)`) and EVERY `MonomialOrder (Fin n)`
`ord` (including ungraded `MonomialOrder.lex`), the graded quotient dimension equals
`hilbertMonoFunc (leadMonoideal ord I) d` in every degree `d`, and hence agrees for all `d ≥ D₀`
with a unique order-independent Hilbert polynomial `P ∈ ℚ[X]` of degree `< n`. -/
theorem hilbert_homogeneous_ideal_polynomial {n : ℕ} {K : Type u} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K)) :
    (∀ (ord : MonomialOrder.{0, v} (Fin n)) (d : ℕ),
      Module.finrank K (homogQuotPiece I d) = hilbertMonoFunc (leadMonoideal ord I) d) ∧
    ∃! P : Polynomial ℚ,
      (P = 0 ∨ P.natDegree < n) ∧
        ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d →
          ((Module.finrank K (homogQuotPiece I d) : ℕ) : ℚ) = P.eval (d : ℚ) := by
  have hlex := finrank_homogQuotPiece_eq_hilbertMonoFunc I hI MonomialOrder.lex
  obtain ⟨⟨P₀, ⟨D₀, hD₀⟩, hP₀uniq⟩, hdeg_all⟩ :=
    hilbert_monoideal_polynomial_existsUnique (isUpperSet_leadMonoideal MonomialOrder.lex I)
  refine ⟨fun ord d => finrank_homogQuotPiece_eq_hilbertMonoFunc I hI ord d,
    P₀, ⟨hdeg_all P₀ D₀ hD₀, D₀, fun d hd => (hlex d).symm ▸ hD₀ d hd⟩,
    fun P ⟨_, D, hD⟩ => hP₀uniq P ⟨D, fun d hd => hlex d ▸ hD d hd⟩⟩

end GradedHilbert

end Cslib.RingTheory.BuchbergerGroebner
