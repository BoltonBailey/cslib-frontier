/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Positivstellensatz
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Static Sherali–Adams refutations, pseudo-expectations, and local distributions

Core definitions and soundness for the **static Sherali–Adams** proof system
[Sherali and Adams][SheraliAdams1990] [Dantchev, Martin and Rhodes][DantchevMartinRhodes2009]
[Fleming, Kothari and Pitassi][FlemingKothariPitassi2019] over an ordered commutative ring `R`:

* Conical juntas (`SheraliAdams.juntaPoly`) and terms (`SheraliAdams.Term`),
* Degree-`d` static Sherali–Adams refutations (`SheraliAdams.Refutation`,
  `SheraliAdams.RefutableInDegree`) and constructors (`of_sum`, `of_list`, `mono`),
* Dual pseudo-expectations (`SheraliAdams.PseudoExpectation`), multilinear moment functionals
  (`PseudoExpectation.multilinearMomentMap`, `PseudoExpectation.ofMultilinearMoments`), and
  soundness (`PseudoExpectation.not_refutableInDegree`, `RefutableInDegree.not_exists_eval`),
* Locally consistent `0/1` probability distributions (`SheraliAdams.LocalDistribution`) and their
  embedding into degree-`d` pseudo-expectations (`LocalDistribution.toPseudoExpectation`).

## Main definitions

* `Cslib.Logic.PL.SheraliAdams.juntaPoly`, `Cslib.Logic.PL.SheraliAdams.Term`: Sherali–Adams
  conical juntas and terms.
* `Cslib.Logic.PL.SheraliAdams.Refutation`, `Cslib.Logic.PL.SheraliAdams.RefutableInDegree`:
  degree-`d` static Sherali–Adams refutations.
* `Cslib.Logic.PL.SheraliAdams.PseudoExpectation`,
  `Cslib.Logic.PL.SheraliAdams.LocalDistribution`: dual pseudo-expectations and locally consistent
  `0/1` probability distributions.

## Main results

* `Cslib.Logic.PL.SheraliAdams.PseudoExpectation.not_refutableInDegree`,
  `Cslib.Logic.PL.SheraliAdams.RefutableInDegree.not_exists_eval`: soundness of static
  Sherali–Adams refutations.
* `Cslib.Logic.PL.SheraliAdams.LocalDistribution.multilinearMomentMap_juntaPoly`,
  `Cslib.Logic.PL.SheraliAdams.LocalDistribution.toPseudoExpectation`: locally consistent `0/1`
  distributions yield degree-`d` pseudo-expectations.

## References

* [H. D. Sherali, W. P. Adams, *A Hierarchy of Relaxations between the Continuous and Convex Hull
  Representations for Zero-One Programming Problems*][SheraliAdams1990]
* [S. Dantchev, B. Martin, M. Rhodes, *Tight rank lower bounds for the Sherali–Adams proof
  system*][DantchevMartinRhodes2009]
* [N. Fleming, P. K. Kothari, T. Pitassi, *Semialgebraic Proofs and Efficient Algorithm
  Design*][FlemingKothariPitassi2019]
-/

public section

namespace Cslib.Logic.PL.SheraliAdams

open MvPolynomial Finset

variable {σ R : Type*} [CommRing R]

/-- The **conical junta polynomial** `(∏ v ∈ pos, X v) * ∏ w ∈ neg, (1 - X w)`. -/
noncomputable def juntaPoly (pos neg : Finset σ) : MvPolynomial σ R :=
  (∏ v ∈ pos, X v) * ∏ w ∈ neg, (1 - X w)

theorem juntaPoly_def (pos neg : Finset σ) :
    (juntaPoly pos neg : MvPolynomial σ R) = (∏ v ∈ pos, X v) * ∏ w ∈ neg, (1 - X w) := by
  rw [juntaPoly]

/-- Total degree of `juntaPoly pos neg` is at most `#pos + #neg`. -/
theorem totalDegree_juntaPoly_le (pos neg : Finset σ) :
    (juntaPoly pos neg : MvPolynomial σ R).totalDegree ≤ #pos + #neg := by
  total_degree [juntaPoly_def]

/-- On `{0, 1}` assignments, `juntaPoly pos neg` is `1` when `pos` are `true` and `neg` are
`false`, and `0` otherwise. -/
theorem eval_juntaPoly_toInt (pos neg : Finset σ) (x : σ → Bool) :
    eval (fun v => ((x v).toInt : R)) (juntaPoly pos neg) =
      if (∀ v ∈ pos, x v = true) ∧ (∀ w ∈ neg, x w = false) then 1 else 0 := by
  rw [juntaPoly_def, map_mul, map_prod, map_prod]
  split_ifs with hcond
  · rw [prod_eq_one fun v hv => by simp [hcond.1 v hv],
      prod_eq_one fun w hw => by simp [hcond.2 w hw], mul_one]
  · rw [not_and_or] at hcond
    push Not at hcond
    rcases hcond with ⟨v, hv, hvn⟩ | ⟨w, hw, hwn⟩
    · rw [prod_eq_zero hv (by simp [Bool.eq_false_of_not_eq_true hvn]), zero_mul]
    · rw [prod_eq_zero hw (by simp [Bool.eq_true_of_not_eq_false hwn]), mul_zero]

/-- Over an ordered ring, `juntaPoly pos neg` evaluates nonnegatively on every `0/1` point. -/
theorem eval_juntaPoly_toInt_nonneg [LinearOrder R] [IsOrderedRing R] (pos neg : Finset σ)
    (x : σ → Bool) :
    0 ≤ eval (fun v => ((x v).toInt : R)) (juntaPoly pos neg) := by
  rw [eval_juntaPoly_toInt]
  split_ifs <;> simp

/-- One **Sherali–Adams term** `c * (∏ v ∈ pos, X v) * (∏ w ∈ neg, (1 - X w)) * factor`: `pos`
and `neg` are disjoint variable sets, `factor` is either `none` (`1`) or `some f` with `f ∈ I`,
and `weight ≥ 0` in a refutation. -/
structure Term (σ R : Type*) [CommRing R] where
  /-- Variables appearing positively (`X v`). -/
  pos : Finset σ
  /-- Variables appearing negatively (`1 - X w`). -/
  neg : Finset σ
  /-- `pos` and `neg` are disjoint. -/
  disjoint : Disjoint pos neg
  /-- Optional inequality factor (`none` represents `1`). -/
  factor : Option (MvPolynomial σ R)
  /-- Nonnegative weight `c`. -/
  weight : R

namespace Term

/-- The polynomial represented by a Sherali–Adams term. -/
noncomputable def toPoly (t : Term σ R) : MvPolynomial σ R :=
  C t.weight * juntaPoly t.pos t.neg * t.factor.elim 1 id

theorem toPoly_def (t : Term σ R) :
    t.toPoly = C t.weight * juntaPoly t.pos t.neg * t.factor.elim 1 id := by
  rw [toPoly]

/-- The formal degree `#pos + #neg + deg factor` of a Sherali–Adams term. -/
def degree (t : Term σ R) : ℕ :=
  #t.pos + #t.neg + t.factor.elim 0 MvPolynomial.totalDegree

theorem degree_def (t : Term σ R) :
    t.degree = #t.pos + #t.neg + t.factor.elim 0 MvPolynomial.totalDegree := by
  rw [degree]

/-- The formal degree bounds the total degree of a Sherali–Adams term. -/
theorem totalDegree_toPoly_le (t : Term σ R) : t.toPoly.totalDegree ≤ t.degree := by
  rw [toPoly_def, degree_def]
  have := totalDegree_juntaPoly_le (R := R) t.pos t.neg
  cases t.factor <;> simp only [Option.elim_none, Option.elim_some, id_eq] <;> total_degree

end Term

variable [LinearOrder R]

/-- A **static Sherali–Adams refutation of degree at most `d`** of the inequality constraints
`f ≥ 0`, `f ∈ I`, and equations `g = 0`, `g ∈ E`: equation terms `h * g` of total degree at most `d`
with `g ∈ E`, and Sherali–Adams terms `t` with factor in `I`, nonnegative weight, and formal degree
at most `d`, summing to `-1`. -/
structure Refutation (I E : Set (MvPolynomial σ R)) (d : ℕ) where
  /-- Equation terms `(h, g)` standing for `h * g` with `g ∈ E`. -/
  eqTerms : List (MvPolynomial σ R × MvPolynomial σ R)
  /-- Conical junta terms. -/
  terms : List (Term σ R)
  /-- The refutation identity. -/
  eq : (eqTerms.map fun p => p.1 * p.2).sum + (terms.map Term.toPoly).sum = -1
  /-- Every equation term multiplies a member of `E`. -/
  eqTerm_mem : ∀ p ∈ eqTerms, p.2 ∈ E
  /-- Every equation term has total degree at most `d`. -/
  totalDegree_eqTerm_le : ∀ p ∈ eqTerms, (p.1 * p.2).totalDegree ≤ d
  /-- Every Sherali–Adams term multiplies either `1` or a member of `I`. -/
  factor_mem : ∀ t ∈ terms, ∀ f ∈ t.factor, f ∈ I
  /-- Every weight is nonnegative. -/
  weight_nonneg : ∀ t ∈ terms, 0 ≤ t.weight
  /-- Every term has formal degree at most `d`. -/
  degree_le : ∀ t ∈ terms, t.degree ≤ d

/-- The constraints `(I, E)` have a static Sherali–Adams refutation of degree at most `d`. -/
def RefutableInDegree (I E : Set (MvPolynomial σ R)) (d : ℕ) : Prop :=
  Nonempty (Refutation I E d)

theorem refutableInDegree_iff {I E : Set (MvPolynomial σ R)} {d : ℕ} :
    RefutableInDegree I E d ↔ Nonempty (Refutation I E d) :=
  Iff.rfl

theorem Refutation.refutableInDegree {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (r : Refutation I E d) : RefutableInDegree I E d :=
  ⟨r⟩

/-- Sherali–Adams refutability is monotone in constraints and degree. -/
theorem RefutableInDegree.mono {I I' E E' : Set (MvPolynomial σ R)} {d d' : ℕ}
    (h : RefutableInDegree I E d) (hI : I ⊆ I') (hE : E ⊆ E') (hd : d ≤ d') :
    RefutableInDegree I' E' d' :=
  let ⟨r⟩ := h
  ⟨{ r with
    eqTerm_mem := fun p hp => hE (r.eqTerm_mem p hp)
    totalDegree_eqTerm_le := fun p hp => (r.totalDegree_eqTerm_le p hp).trans hd
    factor_mem := fun t ht f hf => hI (r.factor_mem t ht f hf)
    degree_le := fun t ht => (r.degree_le t ht).trans hd }⟩

/-- Building a Sherali–Adams refutation from finite indexed families. -/
theorem RefutableInDegree.of_sum {I E : Set (MvPolynomial σ R)} {d : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] (h g : ι → MvPolynomial σ R) (t : κ → Term σ R)
    (hg : ∀ i, g i ∈ E) (hgd : ∀ i, (h i * g i).totalDegree ≤ d)
    (ht : ∀ k, ∀ f ∈ (t k).factor, f ∈ I) (hw : ∀ k, 0 ≤ (t k).weight)
    (hd : ∀ k, (t k).degree ≤ d) (heq : ∑ i, h i * g i + ∑ k, (t k).toPoly = -1) :
    RefutableInDegree I E d := by
  refine ⟨⟨Finset.univ.toList.map fun i => (h i, g i), Finset.univ.toList.map t, ?_,
    by simp [hg], by simp [hgd], ?_, by simp [hw], by simp [hd]⟩⟩
  · rw [List.map_map, List.map_map, ← heq]
    simp only [Function.comp_def, Finset.sum_map_toList]
  · simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    exact ht

/-- Building a Sherali–Adams refutation directly from lists of equation and junta terms. -/
theorem RefutableInDegree.of_list {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (eqTerms : List (MvPolynomial σ R × MvPolynomial σ R)) (terms : List (Term σ R))
    (heq_mem : ∀ p ∈ eqTerms, p.2 ∈ E) (heq_deg : ∀ p ∈ eqTerms, (p.1 * p.2).totalDegree ≤ d)
    (ht_mem : ∀ t ∈ terms, ∀ f ∈ t.factor, f ∈ I) (ht_w : ∀ t ∈ terms, 0 ≤ t.weight)
    (ht_deg : ∀ t ∈ terms, t.degree ≤ d)
    (heq : (eqTerms.map fun p => p.1 * p.2).sum + (terms.map Term.toPoly).sum = -1) :
    RefutableInDegree I E d :=
  ⟨⟨eqTerms, terms, heq, heq_mem, heq_deg, ht_mem, ht_w, ht_deg⟩⟩

/-- A **Sherali–Adams pseudo-expectation of degree `d`** for constraints `(I, E)`: a linear map
`Ẽ` from polynomials to `R` with `Ẽ 1 = 1`, nonnegative on degree-`≤ d` Sherali–Adams terms, and
vanishing on equation multiples of degree `≤ d`. -/
structure PseudoExpectation (I E : Set (MvPolynomial σ R)) (d : ℕ) where
  /-- The pseudo-expectation linear map. -/
  toLinearMap : MvPolynomial σ R →ₗ[R] R
  /-- `Ẽ 1 = 1`. -/
  map_one : toLinearMap 1 = 1
  /-- `Ẽ` is nonnegative on every Sherali–Adams product of formal degree at most `d`. -/
  map_term_nonneg : ∀ (pos neg : Finset σ), Disjoint pos neg →
    ∀ (factor : Option (MvPolynomial σ R)), (∀ f ∈ factor, f ∈ I) →
      #pos + #neg + factor.elim 0 MvPolynomial.totalDegree ≤ d →
      0 ≤ toLinearMap (juntaPoly pos neg * factor.elim 1 id)
  /-- `Ẽ (q * g) = 0` for `g ∈ E` when `deg (q * g) ≤ d`. -/
  map_mul_eq_zero : ∀ g ∈ E, ∀ q : MvPolynomial σ R, (q * g).totalDegree ≤ d →
    toLinearMap (q * g) = 0

namespace PseudoExpectation

variable {I E : Set (MvPolynomial σ R)} {d : ℕ}

/-- Evaluation at a feasible point is a Sherali–Adams pseudo-expectation of every degree. -/
noncomputable def ofEval [IsOrderedRing R] (x : σ → R) (hI : ∀ f ∈ I, 0 ≤ eval x f)
    (hE : ∀ g ∈ E, ∀ q : MvPolynomial σ R, (q * g).totalDegree ≤ d → eval x (q * g) = 0)
    (hx01 : ∀ v, 0 ≤ x v ∧ 0 ≤ 1 - x v) :
    PseudoExpectation I E d where
  toLinearMap := (aeval x).toLinearMap
  map_one := by simp
  map_term_nonneg pos neg _ factor hf _ := by
    simp only [AlgHom.toLinearMap_apply, juntaPoly_def, map_mul, map_prod]
    refine mul_nonneg (mul_nonneg (prod_nonneg fun v _ => by simpa using (hx01 v).1)
      (prod_nonneg fun w _ => by simpa using (hx01 w).2)) ?_
    cases factor with
    | none => simp
    | some f => exact hI f (hf f rfl)
  map_mul_eq_zero g hg q hq := hE g hg q hq

/-- `PseudoExpectation.ofEval` has underlying linear map `(aeval x).toLinearMap`. -/
@[simp] theorem ofEval_toLinearMap [IsOrderedRing R] (x : σ → R) (hI : ∀ f ∈ I, 0 ≤ eval x f)
    (hE : ∀ g ∈ E, ∀ q : MvPolynomial σ R, (q * g).totalDegree ≤ d → eval x (q * g) = 0)
    (hx01 : ∀ v, 0 ≤ x v ∧ 0 ≤ 1 - x v) :
    (ofEval (d := d) x hI hE hx01).toLinearMap = (aeval x).toLinearMap := by
  rfl

/-- **Sherali–Adams pseudo-expectations rule out refutations**: over a strictly ordered commutative
ring, a degree-`d` pseudo-expectation forbids any degree-`d` Sherali–Adams refutation. -/
theorem not_refutableInDegree [IsStrictOrderedRing R] (P : PseudoExpectation I E d) :
    ¬ RefutableInDegree I E d := by
  rintro ⟨r⟩
  have heq : (r.eqTerms.map fun p => P.toLinearMap (p.1 * p.2)).sum = 0 :=
    List.sum_eq_zero <| List.forall_mem_map.2 fun p hp =>
      P.map_mul_eq_zero p.2 (r.eqTerm_mem p hp) p.1 (r.totalDegree_eqTerm_le p hp)
  have hterms : 0 ≤ (r.terms.map fun t => P.toLinearMap t.toPoly).sum := by
    refine List.sum_nonneg <| List.forall_mem_map.2 fun t ht => ?_
    rw [Term.toPoly_def, mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul]
    exact mul_nonneg (r.weight_nonneg t ht)
      (P.map_term_nonneg t.pos t.neg t.disjoint t.factor (r.factor_mem t ht) (r.degree_le t ht))
  have hneg : P.toLinearMap (-1) = (r.terms.map fun t => P.toLinearMap t.toPoly).sum := by
    rw [← r.eq, map_add, map_list_sum, map_list_sum, List.map_map, List.map_map]
    simp [Function.comp_def, heq]
  rw [map_neg, P.map_one] at hneg
  exact not_lt_of_ge (hneg ▸ hterms) (neg_lt_zero.2 zero_lt_one)

section MultilinearMoments

variable {R : Type*} [CommRing R]

/-- Helper building a linear map sending `monomial α c` to `c * mom α.support`, automatically
annihilating every multiple of `X v ^ 2 - X v`. -/
noncomputable def multilinearMomentMap (mom : Finset σ → R) : MvPolynomial σ R →ₗ[R] R :=
  (basisMonomials σ R).constr R fun α => mom α.support

@[simp] theorem multilinearMomentMap_monomial (mom : Finset σ → R) (α : σ →₀ ℕ) (c : R) :
    multilinearMomentMap (R := R) mom (monomial α c) = c * mom α.support := by
  rw [show monomial α c = c • basisMonomials σ R α by simp [smul_monomial],
    map_smul, multilinearMomentMap, Module.Basis.constr_basis, smul_eq_mul]

@[simp] theorem multilinearMomentMap_one (mom : Finset σ → R) (h0 : mom ∅ = 1) :
    multilinearMomentMap (R := R) mom 1 = 1 := by
  rw [← C_1, ← monomial_zero', multilinearMomentMap_monomial, Finsupp.support_zero, h0, mul_one]

theorem multilinearMomentMap_mul_X_sq_sub_X (mom : Finset σ → R) (q : MvPolynomial σ R) (v : σ) :
    multilinearMomentMap (R := R) mom (q * (X v ^ 2 - X v)) = 0 := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [add_mul, map_add, ih₁, ih₂]
  | monomial α c =>
    rw [mul_sub, X_pow_eq_monomial, X, monomial_mul_monomial, monomial_mul_monomial,
      map_sub, multilinearMomentMap_monomial, multilinearMomentMap_monomial]
    have hsupp : (α + Finsupp.single v 2).support = (α + Finsupp.single v 1).support := by
      ext u
      by_cases huv : u = v <;> simp [Finsupp.mem_support_iff, huv]
    rw [hsupp, sub_self]

end MultilinearMoments

/-- Construct a Sherali–Adams `PseudoExpectation` directly from multilinear moments `mom`
satisfying `mom ∅ = 1` and nonnegativity of Sherali–Adams products of degree at most `d`. -/
noncomputable def ofMultilinearMoments (mom : Finset σ → R) (h0 : mom ∅ = 1)
    (hnonneg : ∀ (pos neg : Finset σ), Disjoint pos neg →
      ∀ (factor : Option (MvPolynomial σ R)), (∀ f ∈ factor, f ∈ I) →
        #pos + #neg + factor.elim 0 MvPolynomial.totalDegree ≤ d →
        0 ≤ multilinearMomentMap (R := R) mom (juntaPoly pos neg * factor.elim 1 id)) :
    PseudoExpectation I (SOS.Psatz.booleanAxioms σ R) d where
  toLinearMap := multilinearMomentMap mom
  map_one := multilinearMomentMap_one mom h0
  map_term_nonneg := hnonneg
  map_mul_eq_zero g hg q _ := by
    obtain ⟨v, rfl⟩ := SOS.Psatz.mem_booleanAxioms.1 hg
    exact multilinearMomentMap_mul_X_sq_sub_X mom q v

/-- `PseudoExpectation.ofMultilinearMoments` has underlying linear map
`multilinearMomentMap mom`. -/
@[simp] theorem ofMultilinearMoments_toLinearMap (mom : Finset σ → R) (h0 : mom ∅ = 1)
    (hnonneg : ∀ (pos neg : Finset σ), Disjoint pos neg →
      ∀ (factor : Option (MvPolynomial σ R)), (∀ f ∈ factor, f ∈ I) →
        #pos + #neg + factor.elim 0 MvPolynomial.totalDegree ≤ d →
        0 ≤ multilinearMomentMap (R := R) mom (juntaPoly pos neg * factor.elim 1 id)) :
    (ofMultilinearMoments (d := d) mom h0 hnonneg).toLinearMap =
      multilinearMomentMap (R := R) mom := by
  rfl

end PseudoExpectation

/-- **Soundness of static Sherali–Adams refutations**: over a strictly ordered commutative ring, if
`(I, E)` has a Sherali–Adams refutation, then `I` and `E` have no common `{0, 1}`-valued (more
generally `[0, 1]`-valued) solution. -/
theorem RefutableInDegree.not_exists_eval [IsStrictOrderedRing R] {I E : Set (MvPolynomial σ R)}
    {d : ℕ} (h : RefutableInDegree I E d) :
    ¬ ∃ x : σ → R, (∀ f ∈ I, 0 ≤ eval x f) ∧ (∀ g ∈ E, eval x g = 0) ∧
      (∀ v, 0 ≤ x v ∧ 0 ≤ 1 - x v) := by
  rintro ⟨x, hI, hE, hx01⟩
  exact (PseudoExpectation.ofEval (d := d) x hI (fun g hg q _ => by
    rw [map_mul, hE g hg, mul_zero]) hx01).not_refutableInDegree h

/-- **Locally consistent `0/1` probability distributions** on variable subsets of size at most `d`
over `[CommRing R] [LinearOrder R]` that satisfy every degree-`≤ d` inequality product from `I`. -/
structure LocalDistribution [DecidableEq σ] (I : Set (MvPolynomial σ R)) (d : ℕ) where
  /-- Probability mass `μ U y` on assignments `y : ↥U → Bool` for `#U ≤ d`. -/
  prob : ∀ U : Finset σ, #U ≤ d → (↥U → Bool) → R
  /-- Probabilities are nonnegative. -/
  prob_nonneg : ∀ (U : Finset σ) (hU : #U ≤ d) (y : ↥U → Bool), 0 ≤ prob U hU y
  /-- Probabilities sum to `1` on every subset `U` of size at most `d`. -/
  sum_prob_eq_one : ∀ (U : Finset σ) (hU : #U ≤ d), ∑ y : ↥U → Bool, prob U hU y = 1
  /-- Marginal consistency: summing over extensions `↥V → Bool` recovers `prob U`. -/
  consistent : ∀ {U V : Finset σ} (hU : #U ≤ d) (hV : #V ≤ d) (hUV : U ⊆ V) (z : ↥U → Bool),
    ∑ y ∈ Finset.univ.filter (fun y : ↥V → Bool => ∀ u : ↥U, y ⟨u.val, hUV u.property⟩ = z u),
      prob V hV y = prob U hU z
  /-- Every Sherali–Adams term multiplied by an inequality `f ∈ I` has nonnegative moment. -/
  ineq_nonneg : ∀ (pos neg : Finset σ), Disjoint pos neg →
    ∀ f ∈ I, #pos + #neg + f.totalDegree ≤ d →
      0 ≤ PseudoExpectation.multilinearMomentMap (R := R)
        (fun S => if hS : #S ≤ d then
          ∑ y ∈ Finset.univ.filter (fun y : ↥S → Bool => ∀ s : ↥S, y s = true),
            prob S hS y else 0)
        (juntaPoly pos neg * f)

namespace LocalDistribution

/-- The multilinear moment of `juntaPoly pos neg` under a locally consistent `0/1` distribution `μ`
equals `μ.prob (pos ∪ neg)` on the indicator assignment of `pos` whenever `pos` and `neg` are
disjoint and `#pos + #neg ≤ d`. -/
theorem multilinearMomentMap_juntaPoly [DecidableEq σ] {I : Set (MvPolynomial σ R)} {d : ℕ}
    (μ : LocalDistribution (σ := σ) (R := R) I d)
    {pos neg : Finset σ} (hdisj : Disjoint pos neg) (hcard : #pos + #neg ≤ d) :
    PseudoExpectation.multilinearMomentMap (R := R)
      (fun S => if hS : #S ≤ d then
        ∑ y ∈ Finset.univ.filter (fun y : ↥S → Bool => ∀ s : ↥S, y s = true), μ.prob S hS y
      else 0)
      (juntaPoly pos neg) =
      μ.prob (pos ∪ neg) ((card_union_le pos neg).trans hcard)
        (fun u => decide (u.val ∈ pos)) := by
  induction neg using Finset.induction_on generalizing pos with
  | empty =>
    have hprod : (∏ v ∈ pos, (X v : MvPolynomial σ R)) =
        monomial (Finsupp.indicator pos fun _ _ => (1 : ℕ)) 1 := by
      simpa using MvPolynomial.prod_X_pow (R := R) (fun _ : σ => 1) pos
    have hsupp : (Finsupp.indicator pos fun _ _ => (1 : ℕ)).support = pos :=
      Finset.ext fun _ => by simp [Finsupp.indicator_apply]
    have hpos : #pos ≤ d := by simpa using hcard
    rw [juntaPoly_def, prod_empty, mul_one, hprod, PseudoExpectation.multilinearMomentMap_monomial,
      hsupp, one_mul, dite_eq_left hpos,
      show (Finset.univ.filter fun y : ↥pos → Bool => ∀ s : ↥pos, y s = true) =
        {fun _ => true} from Finset.ext fun _ => by simp [funext_iff], sum_singleton]
    have hcast : ∀ U (hU : #U ≤ d), U = pos →
        μ.prob pos hpos (fun _ => true) = μ.prob U hU (fun u => decide (u.val ∈ pos)) :=
      fun | _, hU, rfl => congrArg (μ.prob _ hU) (funext fun u => by simp [u.property])
    exact hcast (pos ∪ ∅) ((card_union_le pos ∅).trans hcard) (union_empty pos)
  | @insert w neg hw ih =>
    have hw_pos : w ∉ pos := Finset.disjoint_right.1 hdisj (mem_insert_self w neg)
    have hdisj' : Disjoint pos neg := Finset.disjoint_of_subset_right (subset_insert w neg) hdisj
    have hdisj_w : Disjoint (insert w pos) neg := Finset.disjoint_insert_left.2 ⟨hw, hdisj'⟩
    have hcard_w : #(insert w pos) + #neg ≤ d := by finset_card
    have hpoly : juntaPoly (R := R) pos (insert w neg) =
        juntaPoly pos neg - juntaPoly (insert w pos) neg := by
      simp only [juntaPoly_def, prod_insert hw, prod_insert hw_pos]
      ring
    rw [hpoly, map_sub, ih hdisj' (by finset_card), ih hdisj_w hcard_w]
    let U := pos ∪ neg
    let V := pos ∪ insert w neg
    let yT : ↥V → Bool := fun u => decide (u.val ∈ insert w pos)
    let yF : ↥V → Bool := fun u => decide (u.val ∈ pos)
    have hU : #U ≤ d := by finset_card
    have hV : #V ≤ d := by finset_card
    have hUV : U ⊆ V := Finset.union_subset_union_right (subset_insert w neg)
    have hwV : w ∈ V := mem_union_right pos (mem_insert_self w neg)
    have hcastW : ∀ W (hW : #W ≤ d), W = V →
        μ.prob W hW (fun u => decide (u.val ∈ insert w pos)) = μ.prob V hV yT :=
      fun | _, _, rfl => rfl
    rw [hcastW _ ((card_union_le _ _).trans hcard_w) (by simp [V, insert_union, union_insert])]
    have hcons := μ.consistent hU hV hUV (fun u => decide (u.val ∈ pos))
    have hfilt : (Finset.univ.filter fun y : ↥V → Bool =>
          ∀ u : ↥U, y ⟨u.val, hUV u.property⟩ = decide (u.val ∈ pos)) = {yT, yF} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      refine ⟨fun hy => ?_, ?_⟩
      · have hstep (b : Bool) (hb : y ⟨w, hwV⟩ = b) (v : σ) (hv : v ∈ V) :
            y ⟨v, hv⟩ = if v = w then b else decide (v ∈ pos) := by
          split_ifs with hvw
          · exact (congrArg y (Subtype.ext hvw)).trans hb
          · exact hy ⟨v, by simpa [V, U, hvw] using hv⟩
        cases hyw : y ⟨w, hwV⟩
        · exact Or.inr <| funext fun ⟨v, hv⟩ =>
            (hstep false hyw v hv).trans (by by_cases h : v = w <;> simp [yF, h, hw_pos])
        · exact Or.inl <| funext fun ⟨v, hv⟩ => by simpa [yT] using hstep true hyw v hv
      · rintro (rfl | rfl) ⟨v, hv⟩
        · simp [yT, show v ≠ w from fun h => absurd (h ▸ hv) (by simp [U, hw_pos, hw])]
        · rfl
    rw [hfilt, sum_pair (fun h => by simpa [yT, yF, hw_pos] using congrFun h ⟨w, hwV⟩)] at hcons
    exact (eq_sub_of_add_eq' hcons).symm

/-- Every locally consistent `0/1` probability distribution induces a Sherali–Adams
`PseudoExpectation` of degree `d`. -/
noncomputable def toPseudoExpectation [DecidableEq σ] {I : Set (MvPolynomial σ R)} {d : ℕ}
    (μ : LocalDistribution (σ := σ) (R := R) I d) :
    PseudoExpectation I (SOS.Psatz.booleanAxioms σ R) d :=
  PseudoExpectation.ofMultilinearMoments
    (fun S => if hS : #S ≤ d then
      ∑ y ∈ Finset.univ.filter (fun y : ↥S → Bool => ∀ s : ↥S, y s = true), μ.prob S hS y else 0)
    (by
      simp only [card_empty, Nat.zero_le, ↓reduceDIte]
      rw [filter_true_of_mem fun _ _ s => absurd s.property (notMem_empty _)]
      exact μ.sum_prob_eq_one ∅ (Nat.zero_le _))
    (fun pos neg hdisj factor hf hdeg => by
      cases factor with
      | none =>
        simp only [Option.elim_none, mul_one] at hdeg ⊢
        rw [μ.multilinearMomentMap_juntaPoly hdisj hdeg]
        exact μ.prob_nonneg _ _ _
      | some f =>
        exact μ.ineq_nonneg pos neg hdisj f (hf f rfl) hdeg)

/-- `LocalDistribution.toPseudoExpectation` evaluates monomials via the all-`true` marginal mass
on subsets of size at most `d`. -/
@[simp] theorem toPseudoExpectation_toLinearMap [DecidableEq σ] {I : Set (MvPolynomial σ R)}
    {d : ℕ} (μ : LocalDistribution (σ := σ) (R := R) I d) :
    μ.toPseudoExpectation.toLinearMap =
      PseudoExpectation.multilinearMomentMap (R := R)
        (fun S => if hS : #S ≤ d then
          ∑ y ∈ Finset.univ.filter (fun y : ↥S → Bool => ∀ s : ↥S, y s = true), μ.prob S hS y
        else 0) := by
  rfl

end LocalDistribution

end Cslib.Logic.PL.SheraliAdams
