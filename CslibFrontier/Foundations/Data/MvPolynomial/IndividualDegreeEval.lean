/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Individual-degree evaluation bounds and random evaluation matrices

Over any integral domain `R`, a nonzero multivariate polynomial `p ∈ R[Z₁, …, Zₘ]` whose
individual degree in each variable `Zⱼ` is at most `d j` does not vanish on at least
`∏ j, (#S - d j)` points of the finite grid `S ^ m` (`card_filter_eval_ne_zero_piFinset_ge`).
Over a field `F`, this product nonvanishing bound yields a lower bound on the number of `k`-tuples
`z : Fin k → Fin m → F` drawn from `S ^ m` whose `k × k` evaluation matrix
`(eval (z r) (P c))_{r, c}` is invertible, for any `F`-linearly independent family
`P : Fin k → MvPolynomial (Fin m) F` (`card_filter_det_evalMatrix_ne_zero_ge`).

## Main definitions

* `Cslib.ForMathlib.MvPolynomial.evalMatrix`: the `k × k` evaluation matrix
  `(eval (z r) (P c))_{r, c}` of a family
  of `k` multivariate polynomials at `k` points.

## Main results

* `Cslib.ForMathlib.MvPolynomial.one_sub_sum_le_prod_one_sub`: the union-bound inequality
  `1 - ∑ i ∈ s, α i ≤ ∏ i ∈ s, (1 - α i)` for `α i ∈ [0, 1]`.
* `Cslib.ForMathlib.MvPolynomial.prod_one_sub_le_one_sub_sum_add_sum_mul`: the Bonferroni upper
  bound
  `∏ j : Fin m, (1 - p j) ≤ 1 - ∑ j : Fin m, p j + ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, p i * p j`
  for `p j ∈ [0, 1]`.
* `Cslib.ForMathlib.MvPolynomial.card_filter_eval_ne_zero_piFinset_ge`: the counting form of the
  individual-degree
  nonvanishing bound `∏ j, (#S - d j) ≤ #{z ∈ S ^ m | eval z p ≠ 0}`.
* `Cslib.ForMathlib.MvPolynomial.card_filter_eval_ne_zero_piFinset_of_top_monomial`:
  support-restricted variant
  `(∏ j ∈ S', (#A - d j)) * #A ^ (card σ - #S') ≤ #{v ∈ A ^ σ | eval v p ≠ 0}` when
  `p.totalDegree ≤ ∑ j ∈ S', d j` and the top monomial on `S'` has nonzero coefficient.
* `Cslib.ForMathlib.MvPolynomial.prob_eval_ne_zero_piFinset_ge`: the rational-probability form
  `∏ j, (1 - d j / #S) ≤ #{z ∈ S ^ m | eval z p ≠ 0} / #S ^ m`.
* `Cslib.ForMathlib.MvPolynomial.card_filter_linearIndependent_evalRows_ge`: prefix row-independence
  lower bound
  `(∏ j, (#S - d j)) ^ r ≤ #{z ∈ (S ^ m) ^ r | LinearIndependent F (evalRows z)}`.
* `Cslib.ForMathlib.MvPolynomial.card_filter_det_evalMatrix_ne_zero_ge`: invertibility counting
  bound
  `(∏ j, (#S - d j)) ^ k ≤ #{z ∈ (S ^ m) ^ k | (evalMatrix P z).det ≠ 0}`.
* `Cslib.ForMathlib.MvPolynomial.prob_det_evalMatrix_ne_zero_ge_prod` and
  `Cslib.ForMathlib.MvPolynomial.prob_det_evalMatrix_ne_zero_ge_one_sub`: the rational-probability
  bounds
  `1 - k * (∑ j, d j) / #S ≤ ∏ j, (1 - d j / #S) ^ k ≤ Pr[det G ≠ 0]`.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open Finset Fintype _root_.MvPolynomial

/-- The `k × k` evaluation matrix `(eval (z r) (P c))_{r, c}` for a family of `k` polynomials
evaluated at `k` points in `σ → R`. -/
@[expose] noncomputable def evalMatrix {R σ : Type*} [CommSemiring R] {k : ℕ}
    (P : Fin k → MvPolynomial σ R) (z : Fin k → σ → R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun r c => eval (z r) (P c)

@[simp] theorem evalMatrix_apply {R σ : Type*} [CommSemiring R] {k : ℕ}
    (P : Fin k → MvPolynomial σ R) (z : Fin k → σ → R) (r c : Fin k) :
    evalMatrix P z r c = eval (z r) (P c) := rfl

/-- Bernoulli/union-bound inequality: for elements `α i ∈ [0, 1]` in a linearly ordered
commutative ring, `1 - ∑ i ∈ s, α i ≤ ∏ i ∈ s, (1 - α i)`. -/
theorem one_sub_sum_le_prod_one_sub {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : Finset ι) (α : ι → R)
    (hα0 : ∀ i ∈ s, 0 ≤ α i) (hα1 : ∀ i ∈ s, α i ≤ 1) :
    1 - ∑ i ∈ s, α i ≤ ∏ i ∈ s, (1 - α i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.prod_insert hat]
    have ha0 : 0 ≤ α a := hα0 a (Finset.mem_insert_self a t)
    have ha1 : 0 ≤ 1 - α a := sub_nonneg.mpr (hα1 a (Finset.mem_insert_self a t))
    have ht0 : ∀ i ∈ t, 0 ≤ α i := fun i hi => hα0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, α i ≤ 1 := fun i hi => hα1 i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ t, α i := Finset.sum_nonneg ht0
    have hmul : (1 - α a) * (1 - ∑ i ∈ t, α i) ≤ (1 - α a) * ∏ i ∈ t, (1 - α i) :=
      mul_le_mul_of_nonneg_left (ih ht0 ht1) ha1
    have hprod : 0 ≤ α a * ∑ i ∈ t, α i := mul_nonneg ha0 hsum
    have hdiff : 1 - (α a + ∑ i ∈ t, α i) ≤ (1 - α a) * (1 - ∑ i ∈ t, α i) := by
      nlinarith
    exact hdiff.trans hmul

/-- Bonferroni upper bound: for elements `p j ∈ [0, 1]` in a linearly ordered commutative ring,
`∏ j : Fin m, (1 - p j) ≤ 1 - ∑ j : Fin m, p j + ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, p i * p j`. -/
theorem prod_one_sub_le_one_sub_sum_add_sum_mul {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ∀ {m : ℕ} (p : Fin m → R), (∀ j, 0 ≤ p j) → (∀ j, p j ≤ 1) →
      ∏ j : Fin m, (1 - p j) ≤ 1 - ∑ j : Fin m, p j +
        ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, p i * p j
  | 0, _, _, _ => by simp
  | m + 1, p, hp0, hp1 => by
    let p' : Fin m → R := fun j => p j.succ
    have ih := prod_one_sub_le_one_sub_sum_add_sum_mul p' (fun j => hp0 j.succ)
      (fun j => hp1 j.succ)
    have hp0_le1 : 0 ≤ 1 - p 0 := sub_nonneg.mpr (hp1 0)
    have hpair :
        ∑ i : Fin (m + 1), ∑ j ∈ Finset.Ioi i, p i * p j =
          (∑ j : Fin m, p 0 * p' j) + ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, p' i * p' j := by
      have hioi (k : ℕ) (i : Fin k) (f : Fin k → R) :
          ∑ j ∈ Finset.Ioi i, f j = ∑ j : Fin k, if i < j then f j else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext j; simp
      simp_rw [hioi]
      rw [Fin.sum_univ_succ]
      congr 1
      · rw [Fin.sum_univ_succ]
        simp [Fin.succ_pos, p']
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_succ]
        simp [Fin.succ_lt_succ_iff, not_lt.mpr (Fin.zero_le _), p']
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, hpair]
    have hnn : 0 ≤ ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, p' i * p' j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hp0 i.succ) (hp0 j.succ)
    have hmul : ∑ j : Fin m, p 0 * p' j = p 0 * ∑ j : Fin m, p' j :=
      (Finset.mul_sum ..).symm
    calc (1 - p 0) * ∏ j : Fin m, (1 - p' j)
        ≤ (1 - p 0) * (1 - ∑ j : Fin m, p' j + ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, p' i * p' j) :=
          mul_le_mul_of_nonneg_left ih hp0_le1
      _ = 1 - (p 0 + ∑ j : Fin m, p' j) +
            (p 0 * ∑ j : Fin m, p' j + ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, p' i * p' j) -
            p 0 * ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, p' i * p' j := by ring
      _ ≤ 1 - (p 0 + ∑ j : Fin m, p' j) +
            ((∑ j : Fin m, p 0 * p' j) + ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, p' i * p' j) := by
          rw [hmul]
          exact sub_le_self _ (mul_nonneg (hp0 0) hnn)

/-- A nonzero univariate polynomial over an integral domain of degree at most `d` does not vanish
at at least `#S - d` elements of any finite subset `S`. -/
private theorem card_filter_poly_eval_ne_zero_ge {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] (S : Finset R) {f : Polynomial R} (hf : f ≠ 0) {d : ℕ}
    (hd : f.natDegree ≤ d) :
    #S - d ≤ #(S.filter fun x => f.eval x ≠ 0) := by
  have hzeros : #(S.filter fun x => f.eval x = 0) ≤ d := by
    have hsub : (S.filter fun x => f.eval x = 0) ⊆ f.roots.toFinset := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
      exact hx.2
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans hd))
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => f.eval x = 0)
  have hne : #(S.filter fun x => ¬ f.eval x = 0) = #(S.filter fun x => f.eval x ≠ 0) := rfl
  omega

/-- Bijection inequality: `Fin.snoc` maps the disjoint union of nonvanishing last-coordinate fibers
injectively into the nonvanishing set of `p` on `S ^ (m + 1)`. -/
private theorem snoc_fiber_card_le {R : Type*} [CommSemiring R] [DecidableEq R]
    {m : ℕ} (S : Finset R) (E : Finset (Fin m → R))
    (hE : E ⊆ Fintype.piFinset fun _ : Fin m => S) (p : MvPolynomial (Fin (m + 1)) R) :
    ∑ w ∈ E, #(S.filter fun x => (evalPrefix w p).eval x ≠ 0) ≤
      #((Fintype.piFinset fun _ : Fin (m + 1) => S).filter fun z => eval z p ≠ 0) := by
  let fib : (Fin m → R) → Finset R := fun w => S.filter fun x => (evalPrefix w p).eval x ≠ 0
  have hcard : #(E.sigma fib) = ∑ w ∈ E, #(fib w) := Finset.card_sigma (s := E) (t := fib)
  change ∑ w ∈ E, #(fib w) ≤ _
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun pair => Fin.snoc pair.1 pair.2) ?_ ?_
  · rintro ⟨w, x⟩ hwx
    rw [Finset.mem_coe, Finset.mem_sigma] at hwx
    have hwE : w ∈ E := hwx.1
    have hxF : x ∈ fib w := hwx.2
    rw [Finset.mem_filter] at hxF
    have hwS : w ∈ Fintype.piFinset fun _ : Fin m => S := hE hwE
    rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨?_, ?_⟩
    · intro i
      exact Fin.lastCases (by simpa only [Fin.snoc_last] using hxF.1)
        (fun j => by simpa only [Fin.snoc_castSucc] using Fintype.mem_piFinset.mp hwS j) i
    · rw [← eval_specializeLast, ← eval_evalPrefix]
      exact hxF.2
  · rintro ⟨w₁, x₁⟩ _ ⟨w₂, x₂⟩ _ heq
    have hx : x₁ = x₂ := by
      have h := congrFun heq (Fin.last m)
      simpa only [Fin.snoc_last] using h
    have hw : w₁ = w₂ := by
      ext j
      have h := congrFun heq j.castSucc
      simpa only [Fin.snoc_castSucc] using h
    exact Sigma.ext hw (heq_of_eq hx)

/-- **Individual-degree nonvanishing bound (counting form)**: over any integral domain `R`, a
nonzero polynomial `p ∈ R[Z₁, …, Zₘ]` with individual degree at most `d j` in `Zⱼ` evaluates to a
nonzero element on at least `∏ j, (#S - d j)` points of the grid `S ^ m`. -/
theorem card_filter_eval_ne_zero_piFinset_ge {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] (S : Finset R) :
    ∀ {m : ℕ} {p : MvPolynomial (Fin m) R}, p ≠ 0 →
      ∀ {d : Fin m → ℕ}, (∀ j, p.degreeOf j ≤ d j) →
        ∏ j : Fin m, (#S - d j) ≤
          #((Fintype.piFinset fun _ : Fin m => S).filter fun z => eval z p ≠ 0)
  | 0, p, hp, d, _ => by
    rw [Finset.prod_eq_one (fun j _ => Fin.elim0 j)]
    refine Finset.card_pos.mpr ⟨Fin.elim0, ?_⟩
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun j => Fin.elim0 j, ?_⟩
    have hcoeff : p = C (p.coeff 0) := by
      ext e
      have he : e = 0 := Subsingleton.elim e 0
      subst he; simp
    intro hz
    apply hp
    rw [hcoeff]
    have hc : p.coeff 0 = 0 := by
      have hz' := hz
      rw [hcoeff, eval_C] at hz'
      exact hz'
    rw [hc, map_zero]
  | m + 1, p, hp, d, hd => by
    set q := lastVariableEquiv R m p
    have hq : q ≠ 0 := fun h => hp ((lastVariableEquiv R m).injective (by rwa [map_zero]))
    set Q := q.leadingCoeff
    have hQ : Q ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    have hQdeg : ∀ j : Fin m, Q.degreeOf j ≤ d j.castSucc := fun j =>
      (degreeOf_castSucc_le_iff j p (d j.castSucc)).mp (hd j.castSucc) q.natDegree
    set E := (Fintype.piFinset fun _ : Fin m => S).filter fun w => eval w Q ≠ 0
    have hIH : ∏ j : Fin m, (#S - d j.castSucc) ≤ #E :=
      card_filter_eval_ne_zero_piFinset_ge S hQ hQdeg
    have hfiber : ∀ w ∈ E, #S - d (Fin.last m) ≤
        #(S.filter fun x => (evalPrefix w p).eval x ≠ 0) := by
      intro w hw
      have hwQ : eval w Q ≠ 0 := (Finset.mem_filter.mp hw).2
      have hfw_eq : ∀ x : R, (q.map (eval w)).eval x = (evalPrefix w p).eval x := fun x => by
        rw [eval_evalPrefix, specializeLast_apply, Polynomial.eval_map, ← Polynomial.eval₂_id,
          Polynomial.hom_eval₂, RingHom.comp_id, eval_C]
      have hfw_ne : q.map (eval w) ≠ 0 := by
        intro hzero
        have hcoeff := congrArg (fun f : Polynomial R => f.coeff q.natDegree) hzero
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
        exact hwQ hcoeff
      have hfw_deg : (q.map (eval w)).natDegree ≤ d (Fin.last m) :=
        Polynomial.natDegree_map_le.trans
          ((natDegree_lastVariableEquiv p).le.trans (hd (Fin.last m)))
      have hfilt : S.filter (fun x => (q.map (eval w)).eval x ≠ 0) =
          S.filter (fun x => (evalPrefix w p).eval x ≠ 0) := by
        ext x; simp only [Finset.mem_filter, hfw_eq x]
      rw [← hfilt]
      exact card_filter_poly_eval_ne_zero_ge S hfw_ne hfw_deg
    calc
      ∏ j : Fin (m + 1), (#S - d j)
          = (∏ j : Fin m, (#S - d j.castSucc)) * (#S - d (Fin.last m)) :=
        Fin.prod_univ_castSucc _
      _ ≤ #E * (#S - d (Fin.last m)) := Nat.mul_le_mul_right _ hIH
      _ = ∑ _w ∈ E, (#S - d (Fin.last m)) := (Finset.sum_const_nat fun _ _ => rfl).symm
      _ ≤ ∑ w ∈ E, #(S.filter fun x => (evalPrefix w p).eval x ≠ 0) :=
        Finset.sum_le_sum hfiber
      _ ≤ #((Fintype.piFinset fun _ : Fin (m + 1) => S).filter fun z => eval z p ≠ 0) :=
        snoc_fiber_card_le S E (Finset.filter_subset _ _) p

/-- Transport `card_filter_eval_ne_zero_piFinset_ge` to variables indexed by any finite type `σ`. -/
theorem card_filter_eval_ne_zero_piFinset_fintype_ge {R σ : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] [Fintype σ] [DecidableEq σ] (S : Finset R)
    {p : MvPolynomial σ R} (hp : p ≠ 0) {d : σ → ℕ} (hd : ∀ j, p.degreeOf j ≤ d j) :
    ∏ j : σ, (#S - d j) ≤
      #((Fintype.piFinset fun _ : σ => S).filter fun z => eval z p ≠ 0) := by
  set e := Fintype.equivFin σ
  have hp' : rename e p ≠ 0 :=
    fun h => hp (rename_injective _ e.injective (by rw [h, map_zero]))
  have hd' : ∀ j : Fin (Fintype.card σ), (rename e p).degreeOf j ≤ d (e.symm j) := by
    intro j
    have hdeg := degreeOf_rename_of_injective (p := p) e.injective (e.symm j)
    rw [e.apply_symm_apply] at hdeg
    exact hdeg.le.trans (hd (e.symm j))
  have hmain := card_filter_eval_ne_zero_piFinset_ge S hp' hd'
  have hprod : ∏ j : σ, (#S - d j) = ∏ j : Fin (Fintype.card σ), (#S - d (e.symm j)) :=
    Fintype.prod_equiv e (fun j => #S - d j) (fun j => #S - d (e.symm j)) fun j => by
      simp
  rw [hprod]
  refine hmain.trans_eq ?_
  refine Finset.card_bij' (fun f _ => f ∘ e) (fun g _ => g ∘ e.symm) ?_ ?_
    (fun f _ => funext fun i => by simp) (fun g _ => funext fun i => by simp)
  · intro f hf
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hf ⊢
    exact ⟨fun i => hf.1 _, by simpa only [eval_rename] using hf.2⟩
  · intro g hg
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hg ⊢
    refine ⟨fun i => hg.1 _, ?_⟩
    rw [eval_rename, Function.comp_assoc, e.symm_comp_self, Function.comp_id]
    exact hg.2

/-- Substituting constants `w` outside `S'` into a monomial yields a monomial on `S'` scaled by
the evaluation of the outside variables. -/
private theorem aeval_substOutside_monomial {R σ : Type*} [CommSemiring R] [Fintype σ]
    [DecidableEq σ] (S' : Finset σ) (w : {j : σ // j ∉ S'} → R) (t : σ →₀ ℕ) (a : R) :
    aeval (fun j : σ => if hj : j ∈ S' then X ⟨j, hj⟩ else C (w ⟨j, hj⟩)) (monomial t a) =
      monomial (t.comapDomain Subtype.val Subtype.val_injective.injOn)
        (a * ∏ j : {j : σ // j ∉ S'}, w j ^ t j.val) := by
  let φ : σ → MvPolynomial {j : σ // j ∈ S'} R := fun j =>
    if hj : j ∈ S' then X ⟨j, hj⟩ else C (w ⟨j, hj⟩)
  have h1 : ∏ j : {j : σ // j ∈ S'}, φ j.val ^ t j.val =
      ∏ j : {j : σ // j ∈ S'}, X j ^ t j.val :=
    prod_congr rfl fun j _ => by simp [φ, j.property]
  have h2 : ∏ j : {j : σ // j ∉ S'}, φ j.val ^ t j.val =
      C (∏ j : {j : σ // j ∉ S'}, w j ^ t j.val) := by
    rw [map_prod]
    exact prod_congr rfl fun j _ => by simp [φ, j.property]
  rw [aeval_monomial, algebraMap_eq, monomial_eq,
    Finsupp.prod_of_support_subset t (subset_univ _) _ (fun _ _ => pow_zero _),
    Finsupp.prod_of_support_subset _ (subset_univ _) _ (fun _ _ => pow_zero _),
    ← Finset.prod_filter_mul_prod_filter_not univ (· ∈ S'),
    Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_subtype (p := fun j => j ∈ S') S' (fun _ => Iff.rfl),
    Finset.prod_subtype (p := fun j => j ∉ S') (univ.filter fun j => j ∉ S') (fun _ => by simp),
    h1, h2, mul_comm (∏ j : {j // j ∈ S'}, _), ← mul_assoc, ← map_mul]
  rfl

/-- **Support-restricted individual-degree nonvanishing bound**: if `p ∈ R[Z_σ]` over an integral
domain has individual degree at most `d j` for `j ∈ S'`, total degree at most `∑ j ∈ S', d j`, and
nonzero coefficient at `∑ j ∈ S', single j (d j)`, then for every finite grid `A ⊆ R`, `p` does not
vanish on at least `(∏ j ∈ S', (#A - d j)) * #A ^ (card σ - #S')` points of `A ^ σ`. -/
theorem card_filter_eval_ne_zero_piFinset_of_top_monomial {R σ : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] [Fintype σ] [DecidableEq σ] (A : Finset R) (S' : Finset σ)
    {p : MvPolynomial σ R} {d : σ → ℕ}
    (hdeg : ∀ j ∈ S', p.degreeOf j ≤ d j)
    (htot : p.totalDegree ≤ ∑ j ∈ S', d j)
    (hcoeff : p.coeff (∑ j ∈ S', Finsupp.single j (d j)) ≠ 0) :
    (∏ j ∈ S', (#A - d j)) * #A ^ (Fintype.card σ - #S') ≤
      #((Fintype.piFinset fun _ : σ => A).filter fun v => eval v p ≠ 0) := by
  let proj (t : σ →₀ ℕ) : {j : σ // j ∈ S'} →₀ ℕ :=
    t.comapDomain Subtype.val Subtype.val_injective.injOn
  let eS := Equiv.piEquivPiSubtypeProd (fun j : σ => j ∈ S') (fun _ => R)
  let gridIn := Fintype.piFinset fun _ : {j : σ // j ∈ S'} => A
  let gridOut := Fintype.piFinset fun _ : {j : σ // j ∉ S'} => A
  have hbij : #((Fintype.piFinset fun _ : σ => A).filter fun v => eval v p ≠ 0) =
      ∑ w ∈ gridOut, #(gridIn.filter fun z => eval (eS.symm (z, w)) p ≠ 0) := by
    rw [card_equiv eS (t := (gridIn ×ˢ gridOut).filter fun zw => eval (eS.symm zw) p ≠ 0)
        (fun v => by
          simp only [mem_filter, mem_product, gridIn, gridOut, Fintype.mem_piFinset,
            Equiv.symm_apply_apply]
          refine and_congr_left fun _ => ⟨fun h => ⟨fun j => h j.val, fun j => h j.val⟩,
            fun ⟨h1, h2⟩ j => by by_cases hj : j ∈ S' <;> [exact h1 ⟨j, hj⟩; exact h2 ⟨j, hj⟩]⟩),
      card_filter, sum_product_right]
    exact sum_congr rfl fun _ _ => (card_filter _ _).symm
  rw [hbij]
  have hfiber (w : {j : σ // j ∉ S'} → R) :
      ∏ j ∈ S', (#A - d j) ≤ #(gridIn.filter fun z => eval (eS.symm (z, w)) p ≠ 0) := by
    let φ : σ → MvPolynomial {j : σ // j ∈ S'} R := fun j =>
      if hj : j ∈ S' then X ⟨j, hj⟩ else C (w ⟨j, hj⟩)
    let pw : MvPolynomial {j : σ // j ∈ S'} R := aeval φ p
    have hev (z : {j : σ // j ∈ S'} → R) : eval z pw = eval (eS.symm (z, w)) p := by
      dsimp only [pw]
      rw [aeval_def, hom_eval₂]
      have hcomp : (eval z).comp (algebraMap R (MvPolynomial {j : σ // j ∈ S'} R)) =
          RingHom.id R := RingHom.ext fun r => by simp [algebraMap_eq]
      rw [hcomp]
      change eval (fun j => eval z (φ j)) p = eval (eS.symm (z, w)) p
      exact congrArg (fun f => eval f p) (funext fun j => by
        by_cases hj : j ∈ S' <;> simp [φ, eS, hj])
    have hcoeff_pw (u : {j : σ // j ∈ S'} →₀ ℕ) :
        pw.coeff u = ∑ t ∈ p.support,
          if proj t = u then p.coeff t * ∏ j : {j : σ // j ∉ S'}, w j ^ t j.val else 0 := by
      conv_lhs => rw [show pw = aeval φ p from rfl, p.as_sum, map_sum, coeff_sum]
      exact sum_congr rfl fun t _ => by
        rw [aeval_substOutside_monomial, coeff_monomial]
        exact if_congr eq_comm rfl rfl
    have hpw_deg (j : {j : σ // j ∈ S'}) : pw.degreeOf j ≤ d j.val := by
      rw [degreeOf_le_iff]
      intro u hu
      have hne : pw.coeff u ≠ 0 := mem_support_iff.1 hu
      rw [hcoeff_pw] at hne
      obtain ⟨t, ht, hterm⟩ := exists_ne_zero_of_sum_ne_zero hne
      have hproj : proj t = u := by by_contra h; simp [h] at hterm
      simpa only [← hproj, proj, Finsupp.comapDomain_apply] using
        degreeOf_le_iff.1 (hdeg j.val j.property) t ht
    let t₀ : σ →₀ ℕ := ∑ j ∈ S', Finsupp.single j (d j)
    have hpw_ne : pw ≠ 0 := fun h0 => by
      have hcz : pw.coeff (proj t₀) = 0 := by rw [h0]; simp
      rw [hcoeff_pw, sum_eq_single t₀] at hcz
      · simp only [↓reduceIte, mul_eq_zero] at hcz
        have hprod1 : (∏ j : {j : σ // j ∉ S'}, w j ^ t₀ j.val) = 1 :=
          prod_eq_one fun j _ => by
            simp [t₀, j.property, sum_apply, Finsupp.single_apply]
        exact hcoeff (hcz.resolve_right (by rw [hprod1]; exact one_ne_zero))
      · intro t ht hne
        refine ite_eq_right fun hproj => hne ?_
        have hin (j : σ) (hj : j ∈ S') : t j = d j := by
          have := congrArg (fun f : {j : σ // j ∈ S'} →₀ ℕ => f ⟨j, hj⟩) hproj
          simpa [proj, t₀, hj, sum_apply, Finsupp.single_apply] using this
        have hsum_le : ∑ j ∈ univ \ S', t j + ∑ j ∈ S', d j ≤ ∑ j ∈ S', d j := by
          have h1 : t.sum (fun _ e => e) ≤ ∑ j ∈ S', d j :=
            (Finset.le_sup (f := fun t : σ →₀ ℕ => t.sum fun _ e => e) ht).trans htot
          rw [Finsupp.sum_of_support_subset t (subset_univ _) _ (fun _ _ => rfl),
            ← sum_sdiff (subset_univ S'), sum_congr rfl (fun j hj => hin j hj)] at h1
          exact h1
        have hout : ∑ j ∈ univ \ S', t j = 0 := by omega
        ext j
        by_cases hj : j ∈ S'
        · simp [t₀, hj, hin j hj, sum_apply, Finsupp.single_apply]
        · have hj0 : t j = 0 := (sum_eq_zero_iff.1 hout) j (mem_sdiff.2 ⟨mem_univ j, hj⟩)
          simp [t₀, hj, hj0, sum_apply, Finsupp.single_apply]
      · intro hnot; exact absurd (mem_support_iff.2 hcoeff) hnot
    have hcard := card_filter_eval_ne_zero_piFinset_fintype_ge A hpw_ne hpw_deg
    simpa only [Finset.prod_coe_sort S' (fun j => #A - d j), hev] using hcard
  calc (∏ j ∈ S', (#A - d j)) * #A ^ (Fintype.card σ - #S')
      = ∑ _w ∈ gridOut, ∏ j ∈ S', (#A - d j) := by
        rw [sum_const, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_subtype_compl,
          Fintype.card_coe, smul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum fun w _ => hfiber w

/-- **Individual-degree nonvanishing bound (`ℚ` probability form)**: for a nonempty finite grid
`S ⊆ R` and `d j ≤ #S`, the fraction of points in `S ^ m` where a nonzero `p` is nonzero is at
least `∏ j, (1 - d j / #S)`. -/
theorem prob_eval_ne_zero_piFinset_ge {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] {S : Finset R} (hS : S.Nonempty) {m : ℕ}
    {p : MvPolynomial (Fin m) R} (hp : p ≠ 0) {d : Fin m → ℕ}
    (hd : ∀ j, p.degreeOf j ≤ d j) (hdm : ∀ j, d j ≤ #S) :
    ∏ j : Fin m, (1 - (d j : ℚ) / #S) ≤
      (#((Fintype.piFinset fun _ : Fin m => S).filter fun z => eval z p ≠ 0) : ℚ) /
        (#S : ℚ) ^ m := by
  have hqpos : (0 : ℚ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hden : (#S : ℚ) ^ m = ∏ _j : Fin m, (#S : ℚ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod : ∏ j : Fin m, (1 - (d j : ℚ) / #S) =
      ((∏ j : Fin m, (#S - d j) : ℕ) : ℚ) / (#S : ℚ) ^ m := by
    rw [Nat.cast_prod, hden, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Nat.cast_sub (hdm j), sub_div, div_self hqpos.ne']
  rw [hprod]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast card_filter_eval_ne_zero_piFinset_ge S hp hd)
    (pow_nonneg hqpos.le m)

/-- Existence of a nonzero vector in the orthogonal complement of `r < k` rows in `F ^ k`. -/
private theorem exists_nonzero_orth_of_lt {F : Type*} [Field F] {k r : ℕ} (hr : r < k)
    (rows : Fin r → Fin k → F) :
    ∃ lam : Fin k → F, lam ≠ 0 ∧ ∀ i : Fin r, ∑ c : Fin k, lam c * rows i c = 0 := by
  let φ : (Fin k → F) →ₗ[F] (Fin r → F) :=
    { toFun := fun lam i => ∑ c : Fin k, lam c * rows i c
      map_add' := fun u v => funext fun i => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a u => funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hnotinj : ¬ Function.Injective φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨lam, hlam0, hlamne⟩
  exact ⟨lam, hlamne, fun i => congrFun hlam0 i⟩

/-- Adding a row outside the annihilating hyperplane preserves linear independence. -/
private theorem linearIndependent_snoc_of_orth {F : Type*} [Field F] {k r : ℕ}
    {rows : Fin r → Fin k → F} (hrows : LinearIndependent F rows)
    {v : Fin k → F} {lam : Fin k → F}
    (horth : ∀ i : Fin r, ∑ c : Fin k, lam c * rows i c = 0)
    (hv : ∑ c : Fin k, lam c * v c ≠ 0) :
    LinearIndependent F (Fin.snoc (α := fun _ => Fin k → F) rows v) := by
  rw [Fintype.linearIndependent_iff] at hrows ⊢
  intro a ha
  let sn : Fin (r + 1) → Fin k → F := Fin.snoc (α := fun _ => Fin k → F) rows v
  have hdot : ∑ c : Fin k, lam c * (∑ i : Fin (r + 1), a i * sn i c) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    have hc : (∑ i : Fin (r + 1), a i • sn i) c = 0 := congrFun ha c
    rw [Finset.sum_apply] at hc
    have hc' : ∑ i : Fin (r + 1), a i * sn i c = 0 := hc
    rw [hc', mul_zero]
  have hswap : ∑ c : Fin k, lam c * (∑ i : Fin (r + 1), a i * sn i c) =
      ∑ i : Fin (r + 1), a i * ∑ c : Fin k, lam c * sn i c := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [Finset.mul_sum] using Finset.sum_congr rfl fun c _ => by ring
  rw [hswap, Fin.sum_univ_castSucc] at hdot
  have hhead : ∑ i : Fin r, a i.castSucc * ∑ c : Fin k, lam c * sn i.castSucc c = 0 :=
    Finset.sum_eq_zero fun i _ => by simp only [sn, Fin.snoc_castSucc, horth i, mul_zero]
  rw [hhead, zero_add] at hdot
  have hlast_val : sn (Fin.last r) = v := by simp [sn]
  rw [hlast_val] at hdot
  have hlast : a (Fin.last r) = 0 := (mul_eq_zero.mp hdot).resolve_right hv
  have ha' : ∑ i : Fin r, a i.castSucc • rows i = 0 := by
    have hsplit : ∑ i : Fin (r + 1), a i • sn i = 0 := ha
    rw [Fin.sum_univ_castSucc, hlast, zero_smul, add_zero] at hsplit
    simpa only [sn, Fin.snoc_castSucc] using hsplit
  intro i
  refine Fin.lastCases hlast (fun j => hrows (fun j => a j.castSucc) ha' j) i

/-- Helper degree bound for an `F`-linear combination of multivariate polynomials. -/
private theorem degreeOf_linearComb_le {F : Type*} [Field F] {m k : ℕ}
    (P : Fin k → MvPolynomial (Fin m) F) {d : Fin m → ℕ}
    (hd : ∀ c j, (P c).degreeOf j ≤ d j) (lam : Fin k → F) (j : Fin m) :
    (∑ c : Fin k, lam c • P c).degreeOf j ≤ d j := by
  refine (degreeOf_sum_le j Finset.univ fun c => lam c • P c).trans ?_
  refine Finset.sup_le fun c _ => ?_
  rw [smul_eq_C_mul]
  exact (degreeOf_mul_le j _ _).trans (by rw [degreeOf_C, zero_add]; exact hd c j)

/-- Lower bound on the number of grid extensions preserving linear independence of `r < k` rows. -/
private theorem evalRows_fiber_card_ge {F : Type*} [Field F]
    (S : Finset F) {m k r : ℕ} (hrk : r < k) (P : Fin k → MvPolynomial (Fin m) F)
    (hP : LinearIndependent F P) {d : Fin m → ℕ} (hd : ∀ c j, (P c).degreeOf j ≤ d j)
    {z : Fin r → Fin m → F}
    (hzr : LinearIndependent F fun i : Fin r => fun c : Fin k => eval (z i) (P c)) :
    ∏ j : Fin m, (#S - d j) ≤
      open scoped Classical in
      #((Fintype.piFinset fun _ : Fin m => S).filter fun w =>
        LinearIndependent F fun i : Fin (r + 1) =>
          fun c : Fin k => eval (Fin.snoc (α := fun _ => Fin m → F) z w i) (P c)) := by
  classical
  let grid := Fintype.piFinset fun _ : Fin m => S
  obtain ⟨lam, hlam_ne, horth⟩ :=
    exists_nonzero_orth_of_lt hrk (fun i c => eval (z i) (P c))
  let Q : MvPolynomial (Fin m) F := ∑ c : Fin k, lam c • P c
  have hQ_ne : Q ≠ 0 := fun hQ0 =>
    hlam_ne (funext (Fintype.linearIndependent_iff.mp hP lam hQ0))
  have hQ_sub : grid.filter (fun w => eval w Q ≠ 0) ⊆
      grid.filter fun w => LinearIndependent F fun i : Fin (r + 1) =>
        fun c : Fin k => eval (Fin.snoc (α := fun _ => Fin m → F) z w i) (P c) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    refine Finset.mem_filter.mpr ⟨hw.1, ?_⟩
    have hwev : ∑ c : Fin k, lam c * eval w (P c) ≠ 0 := by
      simpa only [Q, map_sum, smul_eq_C_mul, map_mul, eval_C] using hw.2
    have hli := linearIndependent_snoc_of_orth hzr horth hwev
    have hfun : (fun i : Fin (r + 1) => fun c : Fin k =>
        eval (Fin.snoc (α := fun _ => Fin m → F) z w i) (P c)) =
        Fin.snoc (α := fun _ => Fin k → F)
          (fun i c => eval (z i) (P c)) (fun c => eval w (P c)) := by
      ext i c
      exact Fin.lastCases (by simp) (fun j => by simp) i
    rwa [hfun]
  exact (card_filter_eval_ne_zero_piFinset_ge S hQ_ne
    (degreeOf_linearComb_le P hd lam)).trans (Finset.card_le_card hQ_sub)

/-- `Fin.snoc` maps the sigma of prefix points and independent extensions injectively into
independent `(r + 1)`-tuples. -/
private theorem evalRows_snoc_card_le {F : Type*} [Field F] {m k r : ℕ}
    (S : Finset F) (P : Fin k → MvPolynomial (Fin m) F) :
    open scoped Classical in
    let grid := Fintype.piFinset fun _ : Fin m => S
    let A := (Fintype.piFinset fun _ : Fin r => grid).filter
      fun z => LinearIndependent F fun i : Fin r => fun c : Fin k => eval (z i) (P c)
    let fib : (Fin r → Fin m → F) → Finset (Fin m → F) := fun z =>
      grid.filter fun w => LinearIndependent F fun i : Fin (r + 1) =>
        fun c : Fin k => eval (Fin.snoc (α := fun _ => Fin m → F) z w i) (P c)
    #(A.sigma fib) ≤ #((Fintype.piFinset fun _ : Fin (r + 1) => grid).filter
      fun z => LinearIndependent F fun i : Fin (r + 1) => fun c : Fin k => eval (z i) (P c)) := by
  classical
  intro grid A fib
  refine Finset.card_le_card_of_injOn
    (fun pair => Fin.snoc (α := fun _ => Fin m → F) pair.1 pair.2) ?_ ?_
  · rintro ⟨z, w⟩ hzw
    rw [Finset.mem_coe, Finset.mem_sigma] at hzw
    have hwF := Finset.mem_filter.mp hzw.2
    rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Fin.lastCases (by simpa only [Fin.snoc_last] using hwF.1)
      (fun j => by
        have hzS := (Finset.mem_filter.mp hzw.1).1
        simpa only [Fin.snoc_castSucc] using Fintype.mem_piFinset.mp hzS j) i, hwF.2⟩
  · rintro ⟨z₁, w₁⟩ _ ⟨z₂, w₂⟩ _ heq
    have hw : w₁ = w₂ := by simpa only [Fin.snoc_last] using congrFun heq (Fin.last r)
    have hz : z₁ = z₂ := by
      ext i j; simpa only [Fin.snoc_castSucc] using congrFun (congrFun heq i.castSucc) j
    exact Sigma.ext hz (heq_of_eq hw)

/-- **Prefix row-independence counting bound**: for an `F`-linearly independent family
`P : Fin k → MvPolynomial (Fin m) F` with individual degrees bounded by `d`, at least
`(∏ j, (#S - d j)) ^ r` tuples `z ∈ (S ^ m) ^ r` (`r ≤ k`) yield `r` linearly independent
evaluation rows `(eval (z i) (P c))_{i, c}`. -/
theorem card_filter_linearIndependent_evalRows_ge {F : Type*} [Field F]
    (S : Finset F) {m k : ℕ} (P : Fin k → MvPolynomial (Fin m) F)
    (hP : LinearIndependent F P) {d : Fin m → ℕ} (hd : ∀ c j, (P c).degreeOf j ≤ d j) :
    ∀ {r : ℕ}, r ≤ k →
      (∏ j : Fin m, (#S - d j)) ^ r ≤
        open scoped Classical in
        #((Fintype.piFinset fun _ : Fin r => Fintype.piFinset fun _ : Fin m => S).filter
            fun z => LinearIndependent F fun i : Fin r => fun c : Fin k => eval (z i) (P c))
  | 0, _ => by
    classical
    rw [pow_zero]
    refine Finset.card_pos.mpr ⟨Fin.elim0, ?_⟩
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i => Fin.elim0 i, linearIndependent_empty_type⟩
  | r + 1, hr => by
    classical
    set grid := Fintype.piFinset fun _ : Fin m => S
    set A := (Fintype.piFinset fun _ : Fin r => grid).filter
      fun z => LinearIndependent F fun i : Fin r => fun c : Fin k => eval (z i) (P c)
    let fib : (Fin r → Fin m → F) → Finset (Fin m → F) := fun z =>
      grid.filter fun w => LinearIndependent F fun i : Fin (r + 1) =>
        fun c : Fin k => eval (Fin.snoc (α := fun _ => Fin m → F) z w i) (P c)
    have hIH : (∏ j : Fin m, (#S - d j)) ^ r ≤ #A :=
      card_filter_linearIndependent_evalRows_ge S P hP hd (Nat.le_of_succ_le hr)
    calc
      (∏ j : Fin m, (#S - d j)) ^ (r + 1)
          = (∏ j : Fin m, (#S - d j)) ^ r * ∏ j : Fin m, (#S - d j) := pow_succ _ _
      _ ≤ #A * ∏ j : Fin m, (#S - d j) := Nat.mul_le_mul_right _ hIH
      _ = ∑ _z ∈ A, ∏ j : Fin m, (#S - d j) := (Finset.sum_const_nat fun _ _ => rfl).symm
      _ ≤ ∑ z ∈ A, #(fib z) := Finset.sum_le_sum fun z hz =>
          evalRows_fiber_card_ge S (by omega : r < k) P hP hd (Finset.mem_filter.mp hz).2
      _ = #(A.sigma fib) := (Finset.card_sigma (s := A) (t := fib)).symm
      _ ≤ _ := evalRows_snoc_card_le S P

/-- **Random evaluation matrix invertibility (counting form)**: for `k` linearly independent
polynomials `P₁, …, Pₖ ∈ F[Z₁, …, Zₘ]` of individual degrees at most `d j`, at least
`(∏ j, (#S - d j)) ^ k` tuples `z ∈ (S ^ m) ^ k` produce a nonsingular evaluation matrix
`det (evalMatrix P z) ≠ 0`. -/
theorem card_filter_det_evalMatrix_ne_zero_ge {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) {m k : ℕ} (P : Fin k → MvPolynomial (Fin m) F)
    (hP : LinearIndependent F P) {d : Fin m → ℕ} (hd : ∀ c j, (P c).degreeOf j ≤ d j) :
    (∏ j : Fin m, (#S - d j)) ^ k ≤
      #((Fintype.piFinset fun _ : Fin k => Fintype.piFinset fun _ : Fin m => S).filter
        fun z => (evalMatrix P z).det ≠ 0) := by
  classical
  have hmain := card_filter_linearIndependent_evalRows_ge S P hP hd le_rfl
  refine hmain.trans_eq ?_
  congr 1
  ext z
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hli
    have hinj : Function.Injective (Matrix.mulVecLin (evalMatrix P z).transpose) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      refine funext (Fintype.linearIndependent_iff.mp hli v ?_)
      ext c
      have hvc : ∑ i : Fin k, v i * eval (z i) (P c) = 0 := by
        have h := congrFun hv c
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          evalMatrix_apply, Pi.zero_apply] at h
        simpa only [mul_comm] using h
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hvc
    have hsurj := LinearMap.injective_iff_surjective.mp hinj
    let e := LinearEquiv.ofBijective (Matrix.mulVecLin (evalMatrix P z).transpose) ⟨hinj, hsurj⟩
    have hprod : (evalMatrix P z).transpose * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
      apply Matrix.mulVecLin_injective
      refine LinearMap.ext fun v => ?_
      rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.mulVecLin_toMatrix',
        Matrix.mulVecLin_one,
        LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
      exact e.apply_symm_apply v
    intro h0
    have hdet : ((evalMatrix P z).transpose * LinearMap.toMatrix' e.symm.toLinearMap).det = 1 := by
      rw [hprod, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul] at hdet
    exact zero_ne_one hdet
  · intro hdet
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hunit : IsUnit (evalMatrix P z).det := isUnit_iff_ne_zero.mpr hdet
    have hvm : Matrix.vecMul v (evalMatrix P z) = 0 := by
      ext c
      simpa only [Matrix.vecMul, dotProduct, evalMatrix_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] using congrFun hv c
    have hv0 : v = 0 := by
      calc
        v = Matrix.vecMul (Matrix.vecMul v (evalMatrix P z)) (evalMatrix P z)⁻¹ := by
          rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hunit, Matrix.vecMul_one]
        _ = 0 := by rw [hvm, Matrix.zero_vecMul]
    intro i
    exact congrFun hv0 i

/-- **Random evaluation matrix invertibility (`ℚ` probability form, product bound)**: matches
the exact product lower bound `∏ j, (1 - d j / #S) ^ k`. -/
theorem prob_det_evalMatrix_ne_zero_ge_prod {F : Type*} [Field F] [DecidableEq F]
    {S : Finset F} (hS : S.Nonempty) {m k : ℕ}
    (P : Fin k → MvPolynomial (Fin m) F) (hP : LinearIndependent F P)
    {d : Fin m → ℕ} (hd : ∀ c j, (P c).degreeOf j ≤ d j) (hdm : ∀ j, d j ≤ #S) :
    ∏ j : Fin m, (1 - (d j : ℚ) / #S) ^ k ≤
      (#((Fintype.piFinset fun _ : Fin k => Fintype.piFinset fun _ : Fin m => S).filter
        fun z => (evalMatrix P z).det ≠ 0) : ℚ) / ((#S : ℚ) ^ m) ^ k := by
  have hqpos : (0 : ℚ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hden : (#S : ℚ) ^ m = ∏ _j : Fin m, (#S : ℚ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlhs : ∏ j : Fin m, (1 - (d j : ℚ) / #S) ^ k =
      ((∏ j : Fin m, (#S - d j) : ℕ) : ℚ) ^ k / ((#S : ℚ) ^ m) ^ k := by
    rw [Finset.prod_pow, Nat.cast_prod, hden, ← div_pow, ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Nat.cast_sub (hdm j), sub_div, div_self hqpos.ne']
  rw [hlhs]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast card_filter_det_evalMatrix_ne_zero_ge S P hP hd)
    (pow_nonneg (pow_nonneg hqpos.le m) k)

/-- **Union-bound lower bound for the product `∏ j, (1 - d j / q) ^ k`**:
`1 - k * (∑ j, d j) / q ≤ ∏ j, (1 - d j / q) ^ k`. -/
theorem one_sub_mul_sum_le_prod_pow {m k q : ℕ} (hq : 0 < q) (d : Fin m → ℕ)
    (hdm : ∀ j, d j ≤ q) :
    1 - (k : ℚ) * (∑ j : Fin m, (d j : ℚ)) / q ≤
      ∏ j : Fin m, (1 - (d j : ℚ) / q) ^ k := by
  have hqpos : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  have hber := one_sub_sum_le_prod_one_sub (Finset.univ : Finset (Fin k × Fin m))
    (fun p => (d p.2 : ℚ) / q)
    (fun p _ => div_nonneg (Nat.cast_nonneg _) hqpos.le)
    (fun p _ => (div_le_one hqpos).mpr (by exact_mod_cast hdm p.2))
  have hsum : ∑ p : Fin k × Fin m, (d p.2 : ℚ) / q =
      (k : ℚ) * (∑ j : Fin m, (d j : ℚ)) / q := by
    rw [Fintype.sum_prod_type]
    change ∑ _x : Fin k, ∑ y : Fin m, (d y : ℚ) / q = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_assoc]
  have hprod : ∏ p : Fin k × Fin m, (1 - (d p.2 : ℚ) / q) =
      ∏ j : Fin m, (1 - (d j : ℚ) / q) ^ k := by
    rw [Fintype.prod_prod_type_right]
    refine Finset.prod_congr rfl fun j _ => by
      change ∏ _x : Fin k, (1 - (d j : ℚ) / q) = _
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rwa [hsum, hprod] at hber

/-- **Random evaluation matrix invertibility (`ℚ` probability form, linearized union bound)**:
`1 - k * (∑ j, d j) / #S ≤ Pr[det G ≠ 0]`. -/
theorem prob_det_evalMatrix_ne_zero_ge_one_sub {F : Type*} [Field F] [DecidableEq F]
    {S : Finset F} (hS : S.Nonempty) {m k : ℕ}
    (P : Fin k → MvPolynomial (Fin m) F) (hP : LinearIndependent F P)
    {d : Fin m → ℕ} (hd : ∀ c j, (P c).degreeOf j ≤ d j) (hdm : ∀ j, d j ≤ #S) :
    1 - (k : ℚ) * (∑ j : Fin m, (d j : ℚ)) / #S ≤
      (#((Fintype.piFinset fun _ : Fin k => Fintype.piFinset fun _ : Fin m => S).filter
        fun z => (evalMatrix P z).det ≠ 0) : ℚ) / ((#S : ℚ) ^ m) ^ k :=
  (one_sub_mul_sum_le_prod_pow hS.card_pos d hdm).trans
    (prob_det_evalMatrix_ne_zero_ge_prod hS P hP hd hdm)

/-- **Invertible evaluation tuple existence**: whenever every individual degree satisfies
`d j < #S`, any `k` linearly independent polynomials have a `k`-tuple of points in `S ^ m`
whose evaluation matrix is nonsingular. -/
theorem exists_det_evalMatrix_ne_zero {F : Type*} [Field F]
    (S : Finset F) {m k : ℕ} (P : Fin k → MvPolynomial (Fin m) F)
    (hP : LinearIndependent F P) {d : Fin m → ℕ} (hd : ∀ c j, (P c).degreeOf j ≤ d j)
    (hdm : ∀ j, d j < #S) :
    ∃ z : Fin k → Fin m → F, (∀ r j, z r j ∈ S) ∧ (evalMatrix P z).det ≠ 0 := by
  classical
  have hpos : 0 < (∏ j : Fin m, (#S - d j)) ^ k :=
    pow_pos (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ =>
      (Nat.sub_pos_of_lt (hdm j)).ne')) k
  have hcard := hpos.trans_le (card_filter_det_evalMatrix_ne_zero_ge S P hP hd)
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hz
  exact ⟨z, fun r j => Fintype.mem_piFinset.mp (hz.1 r) j, hz.2⟩

end Cslib.ForMathlib.MvPolynomial
