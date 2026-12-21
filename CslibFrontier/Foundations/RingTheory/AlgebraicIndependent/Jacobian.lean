/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivConst
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivDegree
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Jacobi's Jacobian Criterion for Algebraic Independence

In characteristic zero, polynomials `f : Fin m → MvPolynomial (Fin n) F` are algebraically
independent over a field `F` if and only if their `m × n` Jacobian matrix
`J_{i, j} = ∂f_i / ∂X_j` has a nonvanishing `m × m` minor (equivalently, full rank `m` over the
fraction field `FractionRing (MvPolynomial (Fin n) F)`).

The characteristic-free building blocks—strict degree drop of nonzero partial derivatives,
coordinate-variable transcendence-basis completion, Jacobian minor extraction from separable
coordinate relations, and adjugate annihilation of partial derivatives under a nonvanishing
Jacobian minor—are factored out as shared lemmas for positive-characteristic Jacobian criteria.

## Main definitions

* `Cslib.ForMathlib.MvPolynomial.jacobianMatrix`: the `m × n` Jacobian matrix `(∂f_i / ∂X_j)` of a
  tuple of
  multivariate polynomials `f : Fin m → MvPolynomial (Fin n) R`.

## Main results

* `Cslib.ForMathlib.MvPolynomial.eq_rename_some_of_forall_none_eq_zero`: a polynomial in `Option τ`
  whose support
  has exponent `0` at `none` pulls back along `rename some`.
* `Cslib.ForMathlib.MvPolynomial.exists_max_algIndep_coord_extension`: completes an algebraically
  independent tuple
  with coordinate variables to a maximal independent family of cardinality `n`.
* `Cslib.ForMathlib.MvPolynomial.exists_jacobian_minor_ne_zero_of_separable_relations`:
  characteristic-free Jacobian
  minor extraction from separable polynomial relations on the remaining coordinates.
* `Cslib.ForMathlib.MvPolynomial.aeval_pderiv_eq_zero_of_jacobian_minor_ne_zero`: chain-rule +
  adjugate vanishing of
  partial derivatives along any polynomial annihilating a tuple with a nonvanishing Jacobian minor.
* `Cslib.ForMathlib.MvPolynomial.algebraicIndependent_iff_exists_jacobian_minor_ne_zero`: **Jacobi's
  Jacobian
  criterion** over any characteristic-zero field `F`.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.Matrix Finset _root_.MvPolynomial

/-- The `m × n` Jacobian matrix `(∂f_i / ∂X_j)` of a family of `m` polynomials in `n` variables. -/
@[expose] noncomputable def jacobianMatrix {R : Type*} [CommSemiring R] {m n : ℕ}
    (f : Fin m → MvPolynomial (Fin n) R) :
    Matrix (Fin m) (Fin n) (MvPolynomial (Fin n) R) :=
  Matrix.of fun i j => pderiv j (f i)

/-- A polynomial in `Option τ` whose support has exponent `0` in `none` lies in the image of
`rename some`. -/
theorem eq_rename_some_of_forall_none_eq_zero {τ R : Type*} [CommSemiring R]
    {g : MvPolynomial (Option τ) R} (hnone_zero : ∀ d ∈ g.support, d none = 0) :
    ∃ g' : MvPolynomial τ R, rename some g' = g := by
  classical
  refine ⟨∑ d ∈ g.support,
      monomial (d.comapDomain some fun _ _ _ _ h => Option.some.inj h) (g.coeff d), ?_⟩
  rw [map_sum]
  conv_rhs => rw [g.as_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [rename_monomial]
  refine congrArg (fun m => monomial m (g.coeff d)) (Finsupp.ext fun u => ?_)
  cases u with
  | none =>
    rw [hnone_zero d hd, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨a, ha⟩
    cases ha
  | some a =>
    rw [Finsupp.mapDomain_apply_of_injective (Option.some_injective τ)]
    rfl

/-- If `g` has a nonzero coefficient at `d` whose `i`-th exponent is nonzero in `R`, then
`pderiv i g ≠ 0`. -/
theorem pderiv_ne_zero_of_coeff_ne_zero {σ R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {g : MvPolynomial σ R} {d : σ →₀ ℕ} {i : σ} (hd : g.coeff d ≠ 0)
    (hcast_ne : ((d i : ℕ) : R) ≠ 0) :
    pderiv i g ≠ 0 := by
  classical
  have hdi_pos : 0 < d i := Nat.pos_of_ne_zero fun h0 => hcast_ne (by rw [h0, Nat.cast_zero])
  intro h0
  let s : σ →₀ ℕ := d - Finsupp.single i 1
  have hs_add : s + Finsupp.single i 1 = d := by
    ext j
    simp only [s, FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; omega
    · simp only [Ne.symm hij, ↓reduceIte, tsub_zero, add_zero]
  have hsi : s i + 1 = d i := by
    have := congrArg (fun f : σ →₀ ℕ => f i) hs_add
    simpa only [add_apply, Finsupp.single_eq_same] using this
  have hcoeff := congrArg (fun p : MvPolynomial σ R => p.coeff s) h0
  rw [AddMonoidAlgebra.coeff_zero, zero_apply, coeff_pderiv, hs_add] at hcoeff
  have hcast' : ((s i : R) + 1) ≠ 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add, hsi]
    exact hcast_ne
  exact mul_ne_zero hd hcast' hcoeff

private theorem eq_rename_some_of_pderiv_none_eq_zero {τ F : Type*} [Field F] [CharZero F]
    {g : MvPolynomial (Option τ) F} (h0 : pderiv none g = 0) :
    ∃ g' : MvPolynomial τ F, rename some g' = g :=
  eq_rename_some_of_forall_none_eq_zero fun _ hd =>
    by_contra fun hne =>
      pderiv_ne_zero_of_coeff_ne_zero (Finsupp.mem_support_iff.1 hd) (Nat.cast_ne_zero.2 hne) h0

/-- Over any field `F`, an algebraically independent tuple `f : Fin m → MvPolynomial (Fin n) F`
extends by a subset `s : Finset (Fin n)` of coordinate variables to an algebraically independent
transcendence basis of cardinality `m + s.card = n` where no further `X k` (`k ∉ s`) remains
algebraically independent. -/
theorem exists_max_algIndep_coord_extension {F : Type*} [Field F] {m n : ℕ}
    {f : Fin m → MvPolynomial (Fin n) F} (hf : AlgebraicIndependent F f) :
    ∃ s : Finset (Fin n),
      AlgebraicIndependent F (Sum.elim f (fun j : s => (X j.val : MvPolynomial (Fin n) F))) ∧
      m + s.card = n ∧
      ∀ k : Fin n, k ∉ s →
        ¬ AlgebraicIndependent F
          (Option.elim' (X k : MvPolynomial (Fin n) F)
            (Sum.elim f (fun j : s => (X j.val : MvPolynomial (Fin n) F)))) := by
  classical
  let good : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun s =>
      AlgebraicIndependent F (Sum.elim f (fun j : s => (X j.val : MvPolynomial (Fin n) F)))
  have hemp : (∅ : Finset (Fin n)) ∈ good := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    let e : Fin m ≃ Fin m ⊕ (∅ : Finset (Fin n)) :=
      { toFun := Sum.inl
        invFun := Sum.elim id fun j => absurd j.property (Finset.notMem_empty _)
        left_inv := fun _ => rfl
        right_inv := fun u => by
          cases u with
          | inl i => rfl
          | inr j => exact absurd j.property (Finset.notMem_empty _) }
    have hcomp : Sum.elim f (fun j : (∅ : Finset (Fin n)) => (X j.val : MvPolynomial (Fin n) F)) =
        f ∘ e.symm := by
      funext u
      cases u with
      | inl i => rfl
      | inr j => exact absurd j.property (Finset.notMem_empty _)
    rw [hcomp]
    exact hf.comp e.symm e.symm.injective
  obtain ⟨s, hs_mem, hs_max⟩ := Finset.exists_max_image good Finset.card ⟨∅, hemp⟩
  have hs : AlgebraicIndependent F
      (Sum.elim f (fun j : s => (X j.val : MvPolynomial (Fin n) F))) :=
    (Finset.mem_filter.1 hs_mem).2
  let f_s : Fin m ⊕ s → MvPolynomial (Fin n) F := Sum.elim f fun j : s => X j.val
  have hnot_ind : ∀ k : Fin n, k ∉ s →
      ¬ AlgebraicIndependent F (Option.elim' (X k : MvPolynomial (Fin n) F) f_s) := by
    intro k hks hind
    have hmem_ins : insert k s ∈ good := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      let e : Fin m ⊕ (insert k s : Finset (Fin n)) → Option (Fin m ⊕ s) := fun u =>
        match u with
        | Sum.inl i => some (Sum.inl i)
        | Sum.inr ⟨j, hj⟩ =>
          if hjk : j = k then none
          else some (Sum.inr ⟨j, (Finset.mem_insert.1 hj).resolve_left hjk⟩)
      have he_inj : Function.Injective e := by
        intro a b hab
        rcases a with i₁ | ⟨j₁, hj₁⟩ <;> rcases b with i₂ | ⟨j₂, hj₂⟩
        · simp only [e, Option.some.injEq, Sum.inl.injEq] at hab; rw [hab]
        · simp only [e] at hab; split_ifs at hab; cases hab
        · simp only [e] at hab; split_ifs at hab; cases hab
        · simp only [e] at hab
          by_cases h1 : j₁ = k <;> by_cases h2 : j₂ = k <;> simp_all
      have hcomp : Sum.elim f (fun j : (insert k s : Finset (Fin n)) =>
            (X j.val : MvPolynomial (Fin n) F)) =
          Option.elim' (X k : MvPolynomial (Fin n) F) f_s ∘ e := by
        funext u
        rcases u with i | ⟨j, hj⟩
        · rfl
        · simp only [Sum.elim_inr, Function.comp_apply, e]
          split_ifs with hjk
          · subst hjk; rfl
          · rfl
      rw [hcomp]
      exact hind.comp e he_inj
    have hle := hs_max (insert k s) hmem_ins
    rw [Finset.card_insert_of_notMem hks] at hle
    omega
  have hX_alg : ∀ k : Fin n,
      IsAlgebraic (Algebra.adjoin F (Set.range f_s)) (X k : MvPolynomial (Fin n) F) := by
    intro k
    by_cases hks : k ∈ s
    · exact isAlgebraic_algebraMap
        (⟨X k, Algebra.subset_adjoin ⟨Sum.inr ⟨k, hks⟩, rfl⟩⟩ : Algebra.adjoin F (Set.range f_s))
    · refine not_not.mp fun htr => hnot_ind k hks ?_
      have hopt := (hs.option_iff_transcendental (X k)).mpr htr
      have heq : Option.elim' (X k : MvPolynomial (Fin n) F) f_s =
          fun o : Option (Fin m ⊕ s) => o.elim (X k : MvPolynomial (Fin n) F) f_s := by
        funext o; cases o <;> rfl
      rwa [heq]
  have htrb : IsTranscendenceBasis F f_s := by
    rw [hs.isTranscendenceBasis_iff_isAlgebraic]
    exact ((IsTranscendenceBasis.mvPolynomial (Fin n) F).isAlgebraic_iff).mpr hX_alg
  have hcard_eq : m + s.card = n := by
    have htr := htrb.lift_cardinalMk_eq_trdeg
    rw [MvPolynomial.trdeg_of_isDomain] at htr
    simp only [Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
      Cardinal.lift_natCast, Nat.cast_inj] at htr
    exact htr
  exact ⟨s, hs, hcard_eq, hnot_ind⟩

/-- Chain-rule differential step: a separable polynomial relation `g(X k, f, X|_s) = 0` places the
standard basis vector `e_k` in the span of the Jacobian rows and coordinate basis vectors `s` over
`FractionRing (MvPolynomial (Fin n) F)`. -/
private theorem single_mem_span_jacobian_sup_of_separable_relation {F : Type*} [Field F] {m n : ℕ}
    (f : Fin m → MvPolynomial (Fin n) F) (s : Finset (Fin n)) {k : Fin n}
    {g : MvPolynomial (Option (Fin m ⊕ s)) F}
    (hga : aeval (Option.elim' (X k : MvPolynomial (Fin n) F)
      (Sum.elim f fun j : s => (X j.val : MvPolynomial (Fin n) F))) g = 0)
    (hc_ne : aeval (Option.elim' (X k : MvPolynomial (Fin n) F)
      (Sum.elim f fun j : s => (X j.val : MvPolynomial (Fin n) F))) (pderiv none g) ≠ 0) :
    Pi.single (M := fun _ => FractionRing (MvPolynomial (Fin n) F)) k
        (1 : FractionRing (MvPolynomial (Fin n) F)) ∈
      Submodule.span (FractionRing (MvPolynomial (Fin n) F))
          (Set.range ((jacobianMatrix f).map
            (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))))) ⊔
        Submodule.span (FractionRing (MvPolynomial (Fin n) F))
          (Set.range fun j : s =>
            Pi.single (M := fun _ => FractionRing (MvPolynomial (Fin n) F)) j.val
              (1 : FractionRing (MvPolynomial (Fin n) F))) := by
  classical
  let R := MvPolynomial (Fin n) F
  let K := FractionRing R
  let algMap : R →+* K := algebraMap R K
  let J_K : Matrix (Fin m) (Fin n) K := (jacobianMatrix f).map algMap
  let f_s : Fin m ⊕ s → R := Sum.elim f fun j : s => X j.val
  let h : Option (Fin m ⊕ s) → R := Option.elim' (X k) f_s
  have hchain (l : Fin n) :
      aeval h (pderiv none g) * (if k = l then (1 : R) else 0) +
        ∑ i : Fin m, aeval h (pderiv (some (Sum.inl i)) g) * jacobianMatrix f i l +
        ∑ j : s, aeval h (pderiv (some (Sum.inr j)) g) * (if j.val = l then (1 : R) else 0) =
          0 := by
    have hcr := Cslib.ForMathlib.MvPolynomial.pderiv_aeval h g l
    rw [hga, map_zero, Fintype.sum_option, Fintype.sum_sum_type] at hcr
    have hnone_term : pderiv l (h none) = if k = l then (1 : R) else 0 := by
      simp only [h, Option.elim'_none, pderiv_X, Pi.single_apply]
    have hright_term (j : s) : pderiv l (h (some (Sum.inr j))) =
        if j.val = l then (1 : R) else 0 := by
      simp only [h, Option.elim'_some, f_s, Sum.elim_inr, pderiv_X, Pi.single_apply, eq_comm]
    have hleft_term (i : Fin m) : pderiv l (h (some (Sum.inl i))) = jacobianMatrix f i l := rfl
    simp only [hnone_term, hleft_term, hright_term] at hcr
    rw [← add_assoc] at hcr
    exact hcr.symm
  let cK : K := algMap (aeval h (pderiv none g))
  have hcK_ne : cK ≠ 0 := (map_ne_zero_iff algMap (IsFractionRing.injective R K)).2 hc_ne
  let vJ : Fin n → K := ∑ i : Fin m,
    (-(algMap (aeval h (pderiv (some (Sum.inl i)) g)) * cK⁻¹)) • J_K i
  let vS : Fin n → K := ∑ j : s,
    (-(algMap (aeval h (pderiv (some (Sum.inr j)) g)) * cK⁻¹)) •
      Pi.single (M := fun _ => K) j.val (1 : K)
  have hvJ : vJ ∈ Submodule.span K (Set.range J_K) := Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hvS : vS ∈ Submodule.span K
      (Set.range fun j : s => Pi.single (M := fun _ => K) j.val (1 : K)) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have heq : Pi.single (M := fun _ => K) k (1 : K) = vJ + vS := by
    funext l
    have hcl := congrArg algMap (hchain l)
    simp only [map_zero, map_add, map_sum, map_mul, apply_ite algMap, map_one] at hcl
    have hmul : cK * (Pi.single (M := fun _ => K) k (1 : K) l - (vJ + vS) l) = 0 := by
      simp only [Pi.add_apply, vJ, vS, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero, J_K, Matrix.map_apply]
      have h1 : cK * ∑ i : Fin m,
          -(algMap (aeval h (pderiv (some (Sum.inl i)) g)) * cK⁻¹) *
            algMap (jacobianMatrix f i l) =
          -(∑ i : Fin m, algMap (aeval h (pderiv (some (Sum.inl i)) g)) *
            algMap (jacobianMatrix f i l)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        calc cK * (-(algMap (aeval h (pderiv (some (Sum.inl i)) g)) * cK⁻¹) *
              algMap (jacobianMatrix f i l))
            = -(algMap (aeval h (pderiv (some (Sum.inl i)) g)) *
                algMap (jacobianMatrix f i l) * (cK * cK⁻¹)) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hcK_ne, mul_one]
      have h2 : cK * ∑ j : s,
          (if l = j.val then -(algMap (aeval h (pderiv (some (Sum.inr j)) g)) * cK⁻¹) else 0) =
          -(∑ j : s, algMap (aeval h (pderiv (some (Sum.inr j)) g)) *
            (if j.val = l then (1 : K) else 0)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hlj : l = j.val
        · subst hlj
          simp only [↓reduceIte, mul_one]
          calc cK * -(algMap (aeval h (pderiv (some (Sum.inr j)) g)) * cK⁻¹)
              = -(algMap (aeval h (pderiv (some (Sum.inr j)) g)) * (cK * cK⁻¹)) := by ring
            _ = _ := by rw [mul_inv_cancel₀ hcK_ne, mul_one]
        · rw [ite_eq_right hlj, ite_eq_right (Ne.symm hlj), mul_zero, mul_zero, neg_zero]
      have h3 : cK * (if l = k then (1 : K) else 0) = cK * (if k = l then (1 : K) else 0) := by
        simp only [eq_comm (a := l) (b := k)]
      rw [mul_sub, mul_add, h1, h2, h3, sub_eq_add_neg, neg_add, neg_neg, neg_neg, ← add_assoc]
      simpa only [cK, mul_ite, mul_one, mul_zero] using hcl
    exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hcK_ne)
  exact heq ▸ Submodule.add_mem_sup hvJ hvS

/-- A matrix `M : Matrix (Fin m) (Fin n) R` over an integral domain whose image over
`FractionRing R` has full row rank `m` admits a nonvanishing `m × m` minor. -/
private theorem exists_submatrix_det_ne_zero_of_rank_eq {R : Type*} [CommRing R] [IsDomain R]
    {m n : ℕ} (M : Matrix (Fin m) (Fin n) R)
    (hrank : (M.map (algebraMap R (FractionRing R))).rank = m) :
    ∃ ι : Fin m ↪ Fin n, (M.submatrix id ι).det ≠ 0 := by
  let K := FractionRing R
  let algMap : R →+* K := algebraMap R K
  let M_K : Matrix (Fin m) (Fin n) K := M.map algMap
  obtain ⟨r, c, hr_inj, hc_inj, hdet⟩ := Matrix.exists_submatrix_det_ne_zero M_K
  let e : Fin m ≃ Fin M_K.rank := finCongr hrank.symm
  have hre_inj : Function.Injective (r ∘ e) := hr_inj.comp e.injective
  let σ : Equiv.Perm (Fin m) :=
    Equiv.ofBijective (r ∘ e) (Finite.injective_iff_bijective.1 hre_inj)
  let ι : Fin m ↪ Fin n := ⟨c ∘ e ∘ σ.symm, hc_inj.comp (e.injective.comp σ.symm.injective)⟩
  refine ⟨ι, fun hdet0 => hdet ?_⟩
  have hmap_det : (M_K.submatrix id ι).det = 0 := by
    change (algMap.mapMatrix (M.submatrix id ι)).det = 0
    rw [← RingHom.map_det, hdet0, map_zero]
  have hsub_eq : (M_K.submatrix r c).submatrix e e = (M_K.submatrix id ι).submatrix σ σ := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq]
    have h1 : σ i = r (e i) := rfl
    have h2 : ι (σ j) = c (e j) := by
      change c (e (σ.symm (σ j))) = c (e j)
      rw [Equiv.symm_apply_apply]
    rw [h1, h2]
  have h1 := congrArg Matrix.det hsub_eq
  rw [Matrix.det_submatrix_equiv_self e, Matrix.det_submatrix_equiv_self σ, hmap_det] at h1
  exact h1

/-- **Characteristic-free Jacobian minor extraction from separable coordinate relations:**
if `s : Finset (Fin n)` satisfies `m + s.card ≤ n` and every coordinate `X k` (`k ∉ s`) satisfies
a polynomial relation `g(X k, f, X|_s) = 0` with nonvanishing partial derivative
`∂g/∂(X k) (X k, f, X|_s) ≠ 0`, then `jacobianMatrix f` has a nonvanishing `m × m` minor. -/
theorem exists_jacobian_minor_ne_zero_of_separable_relations {F : Type*} [Field F] {m n : ℕ}
    (f : Fin m → MvPolynomial (Fin n) F) (s : Finset (Fin n)) (hcard_le : m + s.card ≤ n)
    (hrel : ∀ k : Fin n, k ∉ s →
      ∃ g : MvPolynomial (Option (Fin m ⊕ s)) F,
        aeval (Option.elim' (X k : MvPolynomial (Fin n) F)
          (Sum.elim f fun j : s => (X j.val : MvPolynomial (Fin n) F))) g = 0 ∧
        aeval (Option.elim' (X k : MvPolynomial (Fin n) F)
          (Sum.elim f fun j : s => (X j.val : MvPolynomial (Fin n) F))) (pderiv none g) ≠ 0) :
    ∃ ι : Fin m ↪ Fin n, ((jacobianMatrix f).submatrix id ι).det ≠ 0 := by
  classical
  let R := MvPolynomial (Fin n) F
  let K := FractionRing R
  let J_K : Matrix (Fin m) (Fin n) K := (jacobianMatrix f).map (algebraMap R K)
  let W_J : Submodule K (Fin n → K) := Submodule.span K (Set.range J_K)
  let W_s : Submodule K (Fin n → K) :=
    Submodule.span K (Set.range fun j : s => Pi.single (M := fun _ => K) j.val (1 : K))
  have hbasis_mem : ∀ k : Fin n, Pi.single (M := fun _ => K) k (1 : K) ∈ W_J ⊔ W_s := by
    intro k
    by_cases hks : k ∈ s
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨k, hks⟩, rfl⟩)
    · obtain ⟨g, hga, hc_ne⟩ := hrel k hks
      exact single_mem_span_jacobian_sup_of_separable_relation f s hga hc_ne
  have htop : W_J ⊔ W_s = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ k : Fin n, v k • Pi.single (M := fun _ => K) k (1 : K) := by
      funext l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hv]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hbasis_mem k)
  have hfin_top : Module.finrank K (W_J ⊔ W_s : Submodule K (Fin n → K)) = n := by
    rw [htop, finrank_top, Module.finrank_fin_fun]
  have hfin_sup : Module.finrank K (W_J ⊔ W_s : Submodule K (Fin n → K)) ≤
      Module.finrank K W_J + Module.finrank K W_s := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W_J W_s
    omega
  have hfin_J : Module.finrank K W_J = J_K.rank := by
    rw [← Matrix.rank_transpose, ← Matrix.finrank_span_range_col]
    rfl
  have hfin_s : Module.finrank K W_s ≤ s.card := by
    have h1 := finrank_span_le_card (R := K)
      (Set.range fun j : s => Pi.single (M := fun _ => K) j.val (1 : K))
    have h2 : (Set.range fun j : s =>
        Pi.single (M := fun _ => K) j.val (1 : K)).toFinset.card ≤ s.card := by
      calc (Set.range fun j : s => Pi.single (M := fun _ => K) j.val (1 : K)).toFinset.card
          = (Finset.univ.image fun j : s => Pi.single (M := fun _ => K) j.val (1 : K)).card := by
              congr 1; ext; simp
        _ ≤ (Finset.univ : Finset s).card := Finset.card_image_le
        _ = s.card := Fintype.card_coe s
    simpa only [Nat.card_eq_fintype_card, Set.toFinset_card] using h1.trans h2
  have hrank_ge : m ≤ J_K.rank := by omega
  have hrank_le : J_K.rank ≤ m := by
    simpa only [Fintype.card_fin] using J_K.rank_le_height
  exact exists_submatrix_det_ne_zero_of_rank_eq (jacobianMatrix f) (le_antisymm hrank_le hrank_ge)

/-- If `jacobianMatrix f` has a nonvanishing `m × m` minor over an integral domain `R` (arbitrary
characteristic) and `aeval f g = 0`, then `aeval f (pderiv i g) = 0` for every `i : Fin m`. -/
theorem aeval_pderiv_eq_zero_of_jacobian_minor_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {m n : ℕ} {f : Fin m → MvPolynomial (Fin n) R} {ι : Fin m ↪ Fin n}
    (hdet : ((jacobianMatrix f).submatrix id ι).det ≠ 0) {g : MvPolynomial (Fin m) R}
    (hga : aeval f g = 0) (i : Fin m) : aeval f (pderiv i g) = 0 := by
  let M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) R) :=
    (jacobianMatrix f).submatrix id ι
  let v : Fin m → MvPolynomial (Fin n) R := fun j => aeval f (pderiv j g)
  have hvM : v ᵥ* M = 0 := by
    funext k
    have hcr := Cslib.ForMathlib.MvPolynomial.pderiv_aeval f g (ι k)
    rw [hga, map_zero] at hcr
    simpa only [vecMul, dotProduct, v, M, Matrix.submatrix_apply, id_eq, jacobianMatrix,
      Matrix.of_apply, Pi.zero_apply] using hcr.symm
  have hvAdj : v ᵥ* (M * M.adjugate) = 0 := by
    rw [← Matrix.vecMul_vecMul, hvM, Matrix.zero_vecMul]
  rw [Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at hvAdj
  have hcoord := congrFun hvAdj i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at hcoord
  exact (mul_eq_zero.1 hcoord).resolve_left hdet

/-- **Jacobi's Jacobian criterion** over any characteristic-zero field `F`: a family of `m`
polynomials `f : Fin m → MvPolynomial (Fin n) F` is algebraically independent over `F` if and only
if `m ≤ n` and their `m × n` Jacobian matrix `jacobianMatrix f` has a nonvanishing `m × m` minor. -/
theorem algebraicIndependent_iff_exists_jacobian_minor_ne_zero {F : Type*} [Field F] [CharZero F]
    {m n : ℕ} (f : Fin m → MvPolynomial (Fin n) F) :
    AlgebraicIndependent F f ↔
      ∃ ι : Fin m ↪ Fin n, ((jacobianMatrix f).submatrix id ι).det ≠ 0 := by
  classical
  constructor
  · intro hf
    obtain ⟨s, hs, hcard_eq, hnot_ind⟩ := exists_max_algIndep_coord_extension hf
    refine exists_jacobian_minor_ne_zero_of_separable_relations f s hcard_eq.le fun k hks => ?_
    let f_s : Fin m ⊕ s → MvPolynomial (Fin n) F := Sum.elim f fun j : s => X j.val
    let h : Option (Fin m ⊕ s) → MvPolynomial (Fin n) F := Option.elim' (X k) f_s
    have hnot_indep : ¬ AlgebraicIndependent F h := hnot_ind k hks
    have hex_rel : ∃ d : ℕ, ∃ g : MvPolynomial (Option (Fin m ⊕ s)) F,
        g ≠ 0 ∧ aeval h g = 0 ∧ g.totalDegree = d := by
      rw [algebraicIndependent_iff] at hnot_indep
      push Not at hnot_indep
      obtain ⟨g, hga, hg0⟩ := hnot_indep
      exact ⟨g.totalDegree, g, hg0, hga, rfl⟩
    let d₀ := Nat.find hex_rel
    obtain ⟨g, hg0, hga, hgdeg⟩ := Nat.find_spec hex_rel
    have hmin : ∀ g' : MvPolynomial (Option (Fin m ⊕ s)) F,
        g' ≠ 0 → aeval h g' = 0 → d₀ ≤ g'.totalDegree :=
      fun g' hg'0 hg'a => Nat.find_min' hex_rel ⟨g', hg'0, hg'a, rfl⟩
    have hpnone_ne : pderiv none g ≠ 0 := by
      intro hp0
      obtain ⟨g', rfl⟩ := eq_rename_some_of_pderiv_none_eq_zero hp0
      have hg'0 : g' ≠ 0 := fun h0 => hg0 (by rw [h0, map_zero])
      have hrel : aeval f_s g' = 0 := by
        have hcomp : aeval h (rename some g') = aeval f_s g' := by
          rw [aeval_rename]; rfl
        rw [← hcomp, hga]
      exact hg'0 (algebraicIndependent_iff.1 hs g' hrel)
    refine ⟨g, hga, fun hc0 => ?_⟩
    have hlt := totalDegree_pderiv_lt hpnone_ne
    have hle := hmin (pderiv none g) hpnone_ne hc0
    omega
  · rintro ⟨ι, hdet⟩
    by_contra hnot
    have hex_rel : ∃ d : ℕ, ∃ g : MvPolynomial (Fin m) F,
        g ≠ 0 ∧ aeval f g = 0 ∧ g.totalDegree = d := by
      rw [algebraicIndependent_iff] at hnot
      push Not at hnot
      obtain ⟨g, hga, hg0⟩ := hnot
      exact ⟨g.totalDegree, g, hg0, hga, rfl⟩
    let d₀ := Nat.find hex_rel
    obtain ⟨g, hg0, hga, hgdeg⟩ := Nat.find_spec hex_rel
    have hmin : ∀ g' : MvPolynomial (Fin m) F, g' ≠ 0 → aeval f g' = 0 → d₀ ≤ g'.totalDegree :=
      fun g' hg'0 hg'a => Nat.find_min' hex_rel ⟨g', hg'0, hg'a, rfl⟩
    have hex_pderiv : ∃ i₀ : Fin m, pderiv i₀ g ≠ 0 := by
      by_contra hall
      push Not at hall
      have hgC : g = C (constantCoeff g) := eq_C_of_pderiv_eq_zero hall
      rw [hgC, aeval_C] at hga
      have hc0 : constantCoeff g = 0 :=
        C_injective (Fin n) F (by simpa only [algebraMap_eq, map_zero] using hga)
      exact hg0 (by rw [hgC, hc0, map_zero])
    obtain ⟨i₀, hp_ne⟩ := hex_pderiv
    have hvi₀ : aeval f (pderiv i₀ g) = 0 :=
      aeval_pderiv_eq_zero_of_jacobian_minor_ne_zero hdet hga i₀
    have hlt := totalDegree_pderiv_lt hp_ne
    have hle := hmin (pderiv i₀ g) hp_ne hvi₀
    omega

end Cslib.ForMathlib.MvPolynomial
