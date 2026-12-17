/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import CslibFrontier.Logics.Propositional.Pigeonhole
public import CslibFrontier.Logics.Propositional.Resolution.SizeWidth
public import CslibFrontier.Logics.Propositional.Tseitin
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Pigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Tseitin
import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Static Sherali–Adams, Positivstellensatz bridge, and unconditional degree lower bounds

The **static Sherali–Adams** proof system [Sherali and Adams][SheraliAdams1990]
[Dantchev, Martin and Rhodes][DantchevMartinRhodes2009]
[Fleming, Kothari and Pitassi][FlemingKothariPitassi2019] refutes a system of inequality
constraints `f ≥ 0`, `f ∈ I`, and equation constraints `g = 0`, `g ∈ E`, over an ordered
commutative ring `R` by an identity

`∑ⱼ hⱼ gⱼ + ∑ₖ cₖ (∏_{v ∈ Aₖ} Xᵥ) (∏_{w ∈ Bₖ} (1 - X_w)) fₖ = -1`

where each `gⱼ ∈ E`, each `Aₖ, Bₖ : Finset σ` are disjoint, `cₖ ≥ 0`, and `fₖ ∈ {1} ∪ I`. The
**degree** of the refutation (`SheraliAdams.Refutation I E d`) bounds `(hⱼ gⱼ).totalDegree ≤ d` and
`#Aₖ + #Bₖ + deg fₖ ≤ d`. For CNF formulas, `I = SOS.Psatz.cnfIneqs φ` and
`E = SOS.Psatz.booleanAxioms σ R`.

Every Sherali–Adams refutation of `(I, E)` in degree `d` translates without degree loss into a
Positivstellensatz refutation (`SOS.Psatz.RefutableInDegree.of_sheraliAdams`, `SA ≤ Psatz`)
whenever the box constraints `Xᵥ ≥ 0`, `1 - Xᵥ ≥ 0` belong to `I`. Conversely, we formalize:

1. **Soundness, local distributions, and completeness**: pseudo-expectations and local
   probability distributions on subsets of size `≤ d` rule out degree-`d` refutations
   (`SheraliAdams.PseudoExpectation.not_refutableInDegree`,
   `SheraliAdams.LocalDistribution.toPseudoExpectation`), and every unsatisfiable CNF over `n`
   variables admits a degree-`(n + 1)` Sherali–Adams refutation
   (`SheraliAdams.refutableInDegree_of_not_satisfiable`).
2. **Resolution width simulation**: any Resolution refutation of width `w` converts
   constructively to a Sherali–Adams refutation of degree `w + 1`
   (`CNF.RefutableInWidth.sheraliAdams`).
3. **Unconditional `Ω(n)` pigeonhole lower bound & SoS separation**
   [Dantchev, Martin and Rhodes][DantchevMartinRhodes2009]:
   `PHP^m_n` requires static Sherali–Adams degree at least `n`
   (`SheraliAdams.le_of_refutableInDegree_pigeonhole`) over every strictly ordered commutative ring,
   `ℤ` included (matching the linear rank lower bound of
   [Dantchev, Martin and Rhodes][DantchevMartinRhodes2009] up to the standard `+1` convention
   between lift-and-project rank and static formal degree), and has a matching `n + 1` upper
   bound for `m > n` (`SheraliAdams.refutableInDegree_add_one_pigeonhole`), pairing with
   `SOS.Psatz.refutableInDegree_two_pigeonhole` to give an unconditional degree-`2` versus
   degree-`n` separation (`SheraliAdams.separation_sos_two_vs_sheraliAdams_pigeonhole`).
4. **Unconditional `Ω(n)` Tseitin expander lower bound**: composing the `0/1` Positivstellensatz
   Tseitin degree lower bound (`SOS.Psatz.minBalancedCut_le_of_tseitinFormula` in
   `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Tseitin`) with `SA ≤ Psatz` shows
   that Tseitin formulas on `120`-regular expanders require Sherali–Adams degree
   `n / 4320000 = Ω(n)` (`SheraliAdams.exists_forall_refutableInDegree_tseitin_le`).

## Main definitions

* `Cslib.Logic.PL.SheraliAdams.juntaPoly`, `Cslib.Logic.PL.SheraliAdams.Term`: Sherali–Adams
  conical juntas and terms.
* `Cslib.Logic.PL.SheraliAdams.Refutation`, `Cslib.Logic.PL.SheraliAdams.RefutableInDegree`:
  degree-`d` static Sherali–Adams refutations.
* `Cslib.Logic.PL.SheraliAdams.PseudoExpectation`,
  `Cslib.Logic.PL.SheraliAdams.LocalDistribution`: dual pseudo-expectations and locally consistent
  `0/1` probability distributions.

## Main results

* `Cslib.Logic.PL.SOS.Psatz.RefutableInDegree.of_sheraliAdams`,
  `Cslib.Logic.PL.SOS.Psatz.RefutableInDegree.of_sheraliAdams_cnf`: the `SA ≤ Psatz` degree bridge.
* `Cslib.Logic.PL.SheraliAdams.refutableInDegree_of_not_satisfiable`,
  `Cslib.Logic.PL.SheraliAdams.exists_refutableInDegree_iff_not_satisfiable`: completeness of
  static Sherali–Adams for unsatisfiable CNFs.
* `Cslib.Logic.PL.CNF.RefutableInWidth.sheraliAdams`: width-`w` resolution simulates in
  Sherali–Adams degree `w + 1`.
* `Cslib.Logic.PL.SheraliAdams.le_of_refutableInDegree_pigeonhole`,
  `Cslib.Logic.PL.SheraliAdams.separation_sos_two_vs_sheraliAdams_pigeonhole`: unconditional `n ≤ d`
  Sherali–Adams lower bound on `PHP^m_n` and degree-`2` SoS vs. `n`-degree SA separation.
* `Cslib.Logic.PL.SheraliAdams.minBalancedCut_le_of_tseitinFormula`,
  `Cslib.Logic.PL.SheraliAdams.exists_forall_refutableInDegree_tseitin_le`: unconditional `Ω(n)`
  Sherali–Adams degree lower bounds for Tseitin expanders (via
  `Cslib.Logic.PL.SOS.Psatz.minBalancedCut_le_of_tseitinFormula` in
  `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Tseitin`).

## References

* [H. D. Sherali, W. P. Adams, *A Hierarchy of Relaxations between the Continuous and Convex Hull
  Representations for Zero-One Programming Problems*][SheraliAdams1990]
* [S. Dantchev, B. Martin, M. Rhodes, *Tight rank lower bounds for the Sherali–Adams proof
  system*][DantchevMartinRhodes2009]
* [N. Fleming, P. K. Kothari, T. Pitassi, *Semialgebraic Proofs and Efficient Algorithm
  Design*][FlemingKothariPitassi2019]
* [D. Grigoriev, E. A. Hirsch, D. V. Pasechnik, *Complexity of semialgebraic proofs*]
  [GrigorievHirschPasechnik2002]
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Finset

/-! ### 1. Static Sherali–Adams refutations and local distributions -/

namespace SheraliAdams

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
  refine ⟨⟨Finset.univ.toList.map fun i => (h i, g i), Finset.univ.toList.map t, ?_, ?_, ?_, ?_,
    ?_, ?_⟩⟩
  · rw [List.map_map, List.map_map, ← heq]
    simp only [Function.comp_def, Finset.sum_map_toList]
  all_goals simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  · rintro _ ⟨i, rfl⟩
    exact hg i
  · rintro _ ⟨i, rfl⟩
    exact hgd i
  · rintro _ ⟨k, rfl⟩ f hf
    exact ht k f hf
  · rintro _ ⟨k, rfl⟩
    exact hw k
  · rintro _ ⟨k, rfl⟩
    exact hd k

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
  linarith [zero_lt_one (α := R)]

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
  have hmon (α : σ →₀ ℕ) (c : R) :
      multilinearMomentMap (R := R) mom (monomial α c * (X v ^ 2 - X v)) = 0 := by
    rw [mul_sub, X_pow_eq_monomial, X, monomial_mul_monomial, monomial_mul_monomial,
      map_sub, multilinearMomentMap_monomial, multilinearMomentMap_monomial]
    have hsupp : (α + Finsupp.single v 2).support = (α + Finsupp.single v 1).support := by
      ext u
      simp only [Finsupp.mem_support_iff, FunLike.coe_add, Pi.add_apply, ne_eq]
      by_cases huv : u = v
      · subst huv
        simp
      · simp [huv]
    rw [hsupp, sub_self]
  induction q using MvPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [add_mul, map_add, ih₁, ih₂]
  | monomial α c => exact hmon α c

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
    rw [SOS.Psatz.mem_booleanAxioms] at hg
    obtain ⟨v, rfl⟩ := hg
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
    rw [card_insert_of_notMem hw] at hcard
    have hcard_w : #(insert w pos) + #neg ≤ d := by linarith [card_insert_of_notMem hw_pos]
    have hpoly : juntaPoly (R := R) pos (insert w neg) =
        juntaPoly pos neg - juntaPoly (insert w pos) neg := by
      simp only [juntaPoly_def, prod_insert hw, prod_insert hw_pos]
      ring
    rw [hpoly, map_sub, ih hdisj' (by omega), ih hdisj_w hcard_w]
    let U := pos ∪ neg
    let V := pos ∪ insert w neg
    let yT : ↥V → Bool := fun u => decide (u.val ∈ insert w pos)
    let yF : ↥V → Bool := fun u => decide (u.val ∈ pos)
    have hU : #U ≤ d := (card_union_le pos neg).trans (by omega)
    have hV : #V ≤ d := (card_union_le pos (insert w neg)).trans (by omega)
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
      · have hy_eq : y = fun u : ↥V => if u.val = w then y ⟨w, hwV⟩ else decide (u.val ∈ pos) :=
          funext fun ⟨v, hv⟩ => dite (v = w)
            (fun h => (congrArg y (Subtype.ext h)).trans (ite_eq_left h).symm)
            (fun h => (hy ⟨v, by simpa [V, U, h] using hv⟩).trans (ite_eq_right h).symm)
        rcases Bool.dichotomy (y ⟨w, hwV⟩) with hyw | hyw
        · exact Or.inr (hy_eq.trans (funext fun ⟨v, _⟩ => by
            simpa [yF, hyw] using fun h (hvw : v = w) => hw_pos (hvw ▸ h)))
        · exact Or.inl (hy_eq.trans (funext fun ⟨v, _⟩ => by simp [yT, hyw]))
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
      have hsub : (Finset.univ.filter fun y : ↥(∅ : Finset σ) → Bool => ∀ s, y s = true) =
          Finset.univ := by
        ext y
        simp only [mem_filter, mem_univ, true_and, iff_true]
        intro s
        exact absurd s.property (notMem_empty _)
      rw [hsub]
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

end SheraliAdams

/-! ### 2. The `SA ≤ Psatz` bridge and CNF completeness -/

namespace SOS.Psatz

open MvPolynomial Finset SheraliAdams

section BridgeHelpers

variable {σ R : Type*} [CommRing R]

private theorem one_sub_X_injective [Nontrivial R] :
    Function.Injective (fun v => (1 - X v : MvPolynomial σ R)) := fun u v h =>
  MvPolynomial.X_injective (by linear_combination -h : (X u : MvPolynomial σ R) = X v)

private theorem X_ne_one_sub_X [Nontrivial R] (u v : σ) :
    (X u : MvPolynomial σ R) ≠ 1 - X v := fun h => by
  have hc := congrArg constantCoeff h
  simp at hc

private noncomputable def termToSummand [DecidableEq σ] [DecidableEq R]
    (t : SheraliAdams.Term σ R) : Summand σ R :=
  let S₀ : Finset (MvPolynomial σ R) :=
    t.pos.image (X (R := R)) ∪ t.neg.image (fun w => (1 - X w : MvPolynomial σ R))
  match t.factor with
  | none => ⟨S₀, t.weight, 1⟩
  | some f => if f ∈ S₀ then ⟨S₀.erase f, t.weight, f⟩ else ⟨insert f S₀, t.weight, 1⟩

private theorem juntaImage_spec [DecidableEq σ] [DecidableEq R] [Nontrivial R]
    {I : Set (MvPolynomial σ R)} (hX : ∀ v, (X v : MvPolynomial σ R) ∈ I)
    (h1X : ∀ v, (1 - X v : MvPolynomial σ R) ∈ I) (pos neg : Finset σ) :
    let S₀ : Finset (MvPolynomial σ R) :=
      pos.image (X (R := R)) ∪ neg.image (fun w => (1 - X w : MvPolynomial σ R))
    (∏ g ∈ S₀, g = juntaPoly pos neg) ∧
      (S₀ : Set (MvPolynomial σ R)) ⊆ I ∧
      ∑ g ∈ S₀, g.totalDegree ≤ #pos + #neg := by
  intro S₀
  have hdisj : Disjoint (pos.image (X (R := R)))
      (neg.image fun w => (1 - X w : MvPolynomial σ R)) := by
    rw [disjoint_left]
    rintro g hg1 hg2
    obtain ⟨u, _, rfl⟩ := mem_image.1 hg1
    obtain ⟨v, _, hEq⟩ := mem_image.1 hg2
    exact X_ne_one_sub_X u v hEq.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [juntaPoly_def, prod_union hdisj,
      prod_image (fun u _ v _ h => X_injective h),
      prod_image (fun u _ v _ h => one_sub_X_injective h)]
  · intro g hg
    rcases mem_union.1 (mem_coe.1 hg) with hg1 | hg2
    · obtain ⟨u, _, rfl⟩ := mem_image.1 hg1
      exact hX u
    · obtain ⟨w, _, rfl⟩ := mem_image.1 hg2
      exact h1X w
  · rw [sum_union hdisj,
      sum_image (fun u _ v _ h => X_injective h),
      sum_image (fun u _ v _ h => one_sub_X_injective h)]
    refine add_le_add ?_ ?_
    · calc ∑ v ∈ pos, (X v : MvPolynomial σ R).totalDegree
          ≤ ∑ _ ∈ pos, 1 := sum_le_sum fun v _ => totalDegree_X_le v
        _ = #pos := by simp
    · calc ∑ w ∈ neg, (1 - X w : MvPolynomial σ R).totalDegree
          ≤ ∑ _ ∈ neg, 1 := sum_le_sum fun w _ => totalDegree_one_sub_X_le w
        _ = #neg := by simp

private theorem termToSummand_spec [DecidableEq σ] [DecidableEq R] [Nontrivial R]
    {I : Set (MvPolynomial σ R)} (hX : ∀ v, (X v : MvPolynomial σ R) ∈ I)
    (h1X : ∀ v, (1 - X v : MvPolynomial σ R) ∈ I) (t : SheraliAdams.Term σ R)
    (hf : ∀ f ∈ t.factor, f ∈ I) :
    (termToSummand t).toPoly = t.toPoly ∧
      ↑(termToSummand t).factors ⊆ I ∧
      (termToSummand t).weight = t.weight ∧
      (termToSummand t).degree ≤ t.degree := by
  classical
  set S₀ : Finset (MvPolynomial σ R) :=
    t.pos.image (X (R := R)) ∪ t.neg.image (fun w => (1 - X w : MvPolynomial σ R))
  obtain ⟨hprod, hS₀_sub, hS₀_deg⟩ := juntaImage_spec hX h1X t.pos t.neg
  cases hfac : t.factor with
  | none =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [termToSummand, hfac, Summand.toPoly_def, Term.toPoly_def, Option.elim_none]
      change C t.weight * 1 ^ 2 * ∏ g ∈ S₀, g = C t.weight * juntaPoly t.pos t.neg * 1
      rw [hprod]
      ring
    · simp only [termToSummand, hfac]
      exact hS₀_sub
    · simp only [termToSummand, hfac]
    · simp only [termToSummand, hfac, Summand.degree_def, Term.degree_def, Option.elim_none,
        totalDegree_one, mul_zero, zero_add, add_zero]
      exact hS₀_deg
  | some f =>
    simp only [termToSummand, hfac]
    split_ifs with hfS₀
    · refine ⟨?_, ?_, rfl, ?_⟩
      · simp only [Summand.toPoly_def, Term.toPoly_def, hfac, Option.elim_some, id_eq]
        rw [← hprod, ← prod_erase_mul S₀ (fun x : MvPolynomial σ R => x) hfS₀]
        ring
      · rw [coe_erase]
        exact Set.sdiff_subset.trans hS₀_sub
      · simp only [Summand.degree_def, Term.degree_def, hfac, Option.elim_some]
        have hsum_er := add_sum_erase S₀ (fun g : MvPolynomial σ R => g.totalDegree) hfS₀
        linarith
    · refine ⟨?_, ?_, rfl, ?_⟩
      · simp only [Summand.toPoly_def, Term.toPoly_def, hfac, Option.elim_some, id_eq, one_pow,
          mul_one]
        change C t.weight * ∏ g ∈ insert f S₀, g = C t.weight * juntaPoly t.pos t.neg * f
        rw [prod_insert hfS₀, hprod]
        ring
      · rw [coe_insert, Set.insert_subset_iff]
        exact ⟨hf f (Option.mem_def.2 hfac), hS₀_sub⟩
      · simp only [Summand.degree_def, Term.degree_def, hfac, Option.elim_some, totalDegree_one,
          mul_zero, zero_add, sum_insert hfS₀]
        rw [add_comm f.totalDegree]
        exact Nat.add_le_add_right hS₀_deg f.totalDegree

end BridgeHelpers

private theorem sum_fin_eq_list_map {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) :
    (∑ i : Fin l.length, f l[i]) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [Fin.sum_univ_succ]

variable {σ R : Type*} [CommRing R] [LinearOrder R]

/-- **`SA ≤ Psatz` degree simulation**: whenever the box constraints `Xᵥ` and `1 - Xᵥ` belong to
`I`, every degree-`d` static Sherali–Adams refutation of `(I, E)` gives a degree-`d`
Positivstellensatz refutation of `(I, E)` with zero degree loss. -/
theorem RefutableInDegree.of_sheraliAdams {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (hX : ∀ v, (X v : MvPolynomial σ R) ∈ I) (h1X : ∀ v, (1 - X v : MvPolynomial σ R) ∈ I)
    (h : SheraliAdams.RefutableInDegree I E d) :
    RefutableInDegree I E d := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · refine RefutableInDegree.of_sum (fun i : Fin 0 => (0 : MvPolynomial σ R))
      (fun i : Fin 0 => 0) (fun k : Fin 0 => ⟨∅, 0, 1⟩)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) ?_
    simp [Subsingleton.elim (-1 : MvPolynomial σ R) 0]
  · obtain ⟨r⟩ := h
    let hs (k : Fin r.terms.length) :=
      termToSummand_spec hX h1X r.terms[k] (r.factor_mem _ (List.getElem_mem _))
    refine RefutableInDegree.of_sum
      (fun i : Fin r.eqTerms.length => r.eqTerms[i].1)
      (fun i : Fin r.eqTerms.length => r.eqTerms[i].2)
      (fun k : Fin r.terms.length => termToSummand r.terms[k])
      (fun i => r.eqTerm_mem _ (List.getElem_mem _))
      (fun i => r.totalDegree_eqTerm_le _ (List.getElem_mem _))
      (fun k => (hs k).2.1)
      (fun k => by
        rw [(hs k).2.2.1]
        exact r.weight_nonneg _ (List.getElem_mem _))
      (fun k => (hs k).2.2.2.trans (r.degree_le _ (List.getElem_mem _)))
      ?_
    have h1 : (∑ i : Fin r.eqTerms.length, r.eqTerms[i].1 * r.eqTerms[i].2) =
        (r.eqTerms.map fun p => p.1 * p.2).sum :=
      sum_fin_eq_list_map r.eqTerms fun p => p.1 * p.2
    have h2 : (∑ k : Fin r.terms.length, (termToSummand r.terms[k]).toPoly) =
        (r.terms.map Term.toPoly).sum := by
      calc (∑ k : Fin r.terms.length, (termToSummand r.terms[k]).toPoly)
          = ∑ k : Fin r.terms.length, r.terms[k].toPoly :=
            Finset.sum_congr rfl fun k _ => (hs k).1
        _ = (r.terms.map Term.toPoly).sum := sum_fin_eq_list_map r.terms Term.toPoly
    rw [h1, h2, r.eq]

/-- **`SA ≤ Psatz` for CNF formulas**: every degree-`d` static Sherali–Adams refutation of
`(cnfIneqs φ, booleanAxioms σ R)` is a degree-`d` Positivstellensatz refutation of the same
system. -/
theorem RefutableInDegree.of_sheraliAdams_cnf [DecidableEq σ] {φ : CNF σ} {d : ℕ}
    (h : SheraliAdams.RefutableInDegree (cnfIneqs φ) (booleanAxioms σ R) d) :
    RefutableInDegree (cnfIneqs φ) (booleanAxioms σ R) d :=
  RefutableInDegree.of_sheraliAdams (X_mem_cnfIneqs φ) (one_sub_X_mem_cnfIneqs φ) h

/-- Dual `SA ≤ Psatz`: every Positivstellensatz pseudo-expectation induces a Sherali–Adams
pseudo-expectation of the same degree whenever the box constraints belong to `I`. -/
def PseudoExpectation.sheraliAdams {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (P : PseudoExpectation I E d) (hX : ∀ v, (X v : MvPolynomial σ R) ∈ I)
    (h1X : ∀ v, (1 - X v : MvPolynomial σ R) ∈ I) :
    SheraliAdams.PseudoExpectation I E d where
  toLinearMap := P.toLinearMap
  map_one := P.map_one
  map_term_nonneg pos neg hdisj factor hf hdeg := by
    classical
    rcases subsingleton_or_nontrivial R with hsub | hnontriv
    · simp [Subsingleton.elim (juntaPoly pos neg * factor.elim 1 id : MvPolynomial σ R) 0]
    · let t : SheraliAdams.Term σ R := ⟨pos, neg, hdisj, factor, 1⟩
      have hs := termToSummand_spec hX h1X t hf
      have hpoly : (termToSummand t).toPoly = juntaPoly pos neg * factor.elim 1 id := by
        simpa [t, SheraliAdams.Term.toPoly_def] using hs.1
      rw [← hpoly, Summand.toPoly_def, hs.2.2.1]
      simp only [t]
      have hdeg' : 2 * (termToSummand t).base.totalDegree +
          ∑ f ∈ (termToSummand t).factors, f.totalDegree ≤ d := by
        rw [← Summand.degree_def]
        exact hs.2.2.2.trans hdeg
      simpa using P.map_sq_mul_prod_nonneg (termToSummand t).factors (termToSummand t).base
        hs.2.1 hdeg'
  map_mul_eq_zero := P.map_mul_eq_zero

/-- `SOS.Psatz.PseudoExpectation.sheraliAdams` preserves the underlying linear functional. -/
@[simp] theorem PseudoExpectation.sheraliAdams_toLinearMap {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (P : PseudoExpectation I E d) (hX : ∀ v, (X v : MvPolynomial σ R) ∈ I)
    (h1X : ∀ v, (1 - X v : MvPolynomial σ R) ∈ I) :
    (P.sheraliAdams hX h1X).toLinearMap = P.toLinearMap := by
  rfl

end SOS.Psatz

namespace SheraliAdams

open SOS.Psatz

section SoundnessAndCompleteness

private theorem totalDegree_eqTerm_junta_le {σ R : Type*} [CommRing R] (pos neg : Finset σ)
    (h : MvPolynomial σ R) (v : σ) (hne : 1 ≤ #pos + #neg)
    (hh : h.totalDegree ≤ #pos + #neg - 1)
    (hv : (X v ^ 2 - X v : MvPolynomial σ R).totalDegree ≤ 2) :
    (h * (X v ^ 2 - X v)).totalDegree ≤ #pos + #neg + 1 :=
  (totalDegree_mul _ _).trans (by omega)

variable {σ R : Type*} [CommRing R] [LinearOrder R] [DecidableEq σ]

/-- **Soundness of Sherali–Adams for CNFs**: a CNF with a Sherali–Adams refutation is
unsatisfiable. -/
theorem not_satisfiable_of_refutableInDegree [IsStrictOrderedRing R] {φ : CNF σ} {d : ℕ}
    (h : RefutableInDegree (cnfIneqs φ) (booleanAxioms σ R) d) : ¬ φ.Satisfiable :=
  SOS.Psatz.not_satisfiable_of_refutableInDegree (SOS.Psatz.RefutableInDegree.of_sheraliAdams_cnf h)

/-- Representation of a polynomial modulo `booleanAxioms` and Sherali–Adams terms of `φ` within
degree `d`. -/
private def Decomp (φ : CNF σ) (d : ℕ) (p : MvPolynomial σ R) : Prop :=
  ∃ (eqTerms : List (MvPolynomial σ R × MvPolynomial σ R)) (terms : List (Term σ R)),
    (∀ e ∈ eqTerms, e.2 ∈ booleanAxioms σ R ∧ (e.1 * e.2).totalDegree ≤ d) ∧
    (∀ t ∈ terms, (∀ f ∈ t.factor, f ∈ cnfIneqs φ) ∧ 0 ≤ t.weight ∧ t.degree ≤ d) ∧
    (eqTerms.map fun e => e.1 * e.2).sum + (terms.map Term.toPoly).sum = p

private theorem decomp_zero (φ : CNF σ) (d : ℕ) : Decomp (R := R) φ d 0 :=
  ⟨[], [], by simp, by simp, by simp⟩

private theorem decomp_add {φ : CNF σ} {d : ℕ} {p q : MvPolynomial σ R}
    (hp : Decomp (R := R) φ d p) (hq : Decomp (R := R) φ d q) :
    Decomp (R := R) φ d (p + q) := by
  obtain ⟨e₁, t₁, he₁, ht₁, hsum₁⟩ := hp
  obtain ⟨e₂, t₂, he₂, ht₂, hsum₂⟩ := hq
  refine ⟨e₁ ++ e₂, t₁ ++ t₂, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.1 he with h | h
    exacts [he₁ e h, he₂ e h]
  · intro t ht
    rcases List.mem_append.1 ht with h | h
    exacts [ht₁ t h, ht₂ t h]
  · simp only [List.map_append, List.sum_append]
    linear_combination hsum₁ + hsum₂

private theorem decomp_sum {ι : Type*} {φ : CNF σ} {d : ℕ} (s : Finset ι)
    (p : ι → MvPolynomial σ R) (hp : ∀ i ∈ s, Decomp (R := R) φ d (p i)) :
    Decomp (R := R) φ d (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using decomp_zero φ d
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact decomp_add (hp a (mem_insert_self a s)) (ih fun i hi => hp i (mem_insert_of_mem hi))

private theorem decomp_of_neg_one {φ : CNF σ} {d : ℕ} (h : Decomp (R := R) φ d (-1)) :
    RefutableInDegree (cnfIneqs φ) (booleanAxioms σ R) d := by
  obtain ⟨eqT, terms, he, ht, hsum⟩ := h
  exact RefutableInDegree.of_list eqT terms (fun p hp => (he p hp).1)
    (fun p hp => (he p hp).2) (fun t ht' f hf => (ht t ht').1 f hf)
    (fun t ht' => (ht t ht').2.1) (fun t ht' => (ht t ht').2.2) hsum

private theorem decomp_eqTerm {φ : CNF σ} {d : ℕ} (h : MvPolynomial σ R) (v : σ)
    (hd : (h * (X v ^ 2 - X v)).totalDegree ≤ d) :
    Decomp (R := R) φ d (h * (X v ^ 2 - X v)) :=
  ⟨[(h, X v ^ 2 - X v)], [], fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨X_sq_sub_X_mem_booleanAxioms v, hd⟩,
    by simp, by simp⟩

private theorem filter_subtype_insert_map {σ : Type*} [DecidableEq σ] (a : σ) (U : Finset σ)
    (x : ↥(insert a U) → Bool) (b : Bool) :
    (Finset.univ.filter fun v : ↥(insert a U) => x v = b).map
        ⟨Subtype.val, Subtype.val_injective⟩ =
      if x ⟨a, mem_insert_self a U⟩ = b then
        insert a ((Finset.univ.filter fun u : ↥U => x ⟨u.val,
            mem_insert_of_mem u.property⟩ = b).map
          ⟨Subtype.val, Subtype.val_injective⟩)
      else (Finset.univ.filter fun u : ↥U => x ⟨u.val,
          mem_insert_of_mem u.property⟩ = b).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext v
  split_ifs with hb <;> simp only [mem_insert, mem_map, mem_filter, mem_univ, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists]
  · constructor
    · rintro ⟨w, hw, hwx, rfl⟩
      rcases hw with rfl | hwU
      · exact Or.inl rfl
      · exact Or.inr ⟨w, hwU, hwx, rfl⟩
    · rintro (rfl | ⟨w, hwU, hwx, rfl⟩)
      · exact ⟨v, Or.inl rfl, hb, rfl⟩
      · exact ⟨w, Or.inr hwU, hwx, rfl⟩
  · constructor
    · rintro ⟨w, hw, hwx, rfl⟩
      rcases hw with rfl | hwU
      · exact absurd hwx hb
      · exact ⟨w, hwU, hwx, rfl⟩
    · rintro ⟨w, hwU, hwx, rfl⟩
      exact ⟨w, Or.inr hwU, hwx, rfl⟩

omit [LinearOrder R] in
private theorem partition_of_unity_finset (U : Finset σ) :
    (∑ x : ↥U → Bool,
      juntaPoly (R := R) (Finset.univ.filter (fun v : ↥U => x v = true) |>.map
          ⟨Subtype.val, Subtype.val_injective⟩)
        (Finset.univ.filter (fun v : ↥U => x v = false) |>.map
          ⟨Subtype.val, Subtype.val_injective⟩)) = 1 := by
  induction U using Finset.induction_on with
  | empty =>
    simp only [juntaPoly_def]
    rw [Fintype.sum_unique]
    simp
  | @insert a U ha ih =>
    let e : (↥(insert a U) → Bool) ≃ Bool × (↥U → Bool) :=
      { toFun := fun x => (x ⟨a, mem_insert_self a U⟩, fun u => x ⟨u.val,
          mem_insert_of_mem u.property⟩)
        invFun := fun ⟨b, y⟩ v =>
          if h : v.val = a then b else y ⟨v.val, (mem_insert.1 v.property).resolve_left h⟩
        left_inv := fun x => funext fun ⟨v, hv⟩ => by
          by_cases hva : v = a <;> simp [hva]
        right_inv := fun ⟨b, y⟩ => by
          ext
          · simp
          · simp [show ∀ u : ↥U, u.val ≠ a from fun u hu => ha (hu ▸ u.property)] }
    have hsplit : (∑ x : ↥(insert a U) → Bool,
        juntaPoly (R := R) ((Finset.univ.filter fun v => x v = true).map
            ⟨Subtype.val, Subtype.val_injective⟩)
          ((Finset.univ.filter fun v => x v = false).map
            ⟨Subtype.val, Subtype.val_injective⟩)) =
        ∑ b : Bool, ∑ y : ↥U → Bool,
          (if b then X a else (1 - X a : MvPolynomial σ R)) *
            juntaPoly ((Finset.univ.filter fun v => y v = true).map
                ⟨Subtype.val, Subtype.val_injective⟩)
              ((Finset.univ.filter fun v => y v = false).map
                ⟨Subtype.val, Subtype.val_injective⟩) := by
      rw [Fintype.sum_equiv e _ (fun ⟨b, y⟩ =>
          (if b then X a else (1 - X a : MvPolynomial σ R)) *
            juntaPoly ((Finset.univ.filter fun v => y v = true).map
                ⟨Subtype.val, Subtype.val_injective⟩)
              ((Finset.univ.filter fun v => y v = false).map
                ⟨Subtype.val, Subtype.val_injective⟩)) (fun x => ?_),
        Fintype.sum_prod_type]
      simp only [e, Equiv.coe_fn_mk, juntaPoly_def,
        filter_subtype_insert_map a U x true, filter_subtype_insert_map a U x false]
      have ha1 : a ∉ (Finset.univ.filter fun u : ↥U =>
            x ⟨u.val, mem_insert_of_mem u.property⟩ = true).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by simp [ha]
      have ha2 : a ∉ (Finset.univ.filter fun u : ↥U =>
            x ⟨u.val, mem_insert_of_mem u.property⟩ = false).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by simp [ha]
      by_cases hb : x ⟨a, mem_insert_self a U⟩ = true
      · simp only [hb, Bool.true_eq_false, ↓reduceIte, prod_insert ha1]
        ring
      · have hbf : x ⟨a, mem_insert_self a U⟩ = false := Bool.eq_false_iff.2 hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, prod_insert ha2]
        ring
    rw [hsplit]
    simp only [← mul_sum, ih, mul_one, Fintype.sum_bool]
    simp [add_sub_cancel]

omit [LinearOrder R] in
private theorem partition_of_unity [Fintype σ] :
    (∑ x : σ → Bool,
      juntaPoly (R := R) (Finset.univ.filter fun v => x v = true)
        (Finset.univ.filter fun v => x v = false)) = 1 := by
  let hequiv : (σ → Bool) ≃ (↥(Finset.univ : Finset σ) → Bool) :=
    { toFun := fun x v => x v.val
      invFun := fun y v => y ⟨v, mem_univ v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← partition_of_unity_finset (R := R) (Finset.univ : Finset σ),
    Fintype.sum_equiv hequiv _ _ (fun x => ?_)]
  congr 1
  · ext v
    simp [hequiv]
  · ext v
    simp [hequiv]

private theorem decomp_neg_juntaPoly_mul_lit [Fintype σ] {φ : CNF σ} (x : σ → Bool)
    {pos neg : Finset σ} (hpos : pos = Finset.univ.filter fun v : σ => x v = true)
    (hneg : neg = Finset.univ.filter fun v : σ => x v = false)
    (hcard : #pos + #neg = Fintype.card σ) {l : Literal σ} (hlval : l.eval x = false) :
    Decomp (R := R) φ (Fintype.card σ + 1)
      (-(juntaPoly pos neg * (bif l.2 then X l.1 else 1 - X l.1))) := by
  rcases l with ⟨v, b⟩
  let rest : MvPolynomial σ R :=
    if b then juntaPoly pos (neg.erase v) else juntaPoly (pos.erase v) neg
  have hmem : if b then v ∈ neg else v ∈ pos := by
    cases b
    · have hxv : x v = true := by simpa [Literal.eval] using hlval
      simpa [hpos] using hxv
    · have hxv : x v = false := by simpa [Literal.eval] using hlval
      simpa [hneg] using hxv
  have hid : -(juntaPoly pos neg * (bif b then X v else 1 - X v)) = rest * (X v ^ 2 - X v) := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hmem ⊢
      simp only [rest, Bool.false_eq_true, ↓reduceIte, juntaPoly_def, Bool.cond_false,
        ← prod_erase_mul _ _ hmem]
      ring
    · simp only [↓reduceIte] at hmem ⊢
      simp only [rest, ↓reduceIte, juntaPoly_def, Bool.cond_true, ← prod_erase_mul _ _ hmem]
      ring
  have hne : 1 ≤ #pos + #neg := by
    cases b
    · exact Nat.le_add_right_of_le (card_pos.2 ⟨v, hmem⟩)
    · exact Nat.le_add_left_of_le (card_pos.2 ⟨v, hmem⟩)
  have hrest_deg : rest.totalDegree ≤ #pos + #neg - 1 := by
    cases b
    · simp only [rest, Bool.false_eq_true, ↓reduceIte]
      have hle := totalDegree_juntaPoly_le (R := R) (pos.erase v) neg
      have her : #(pos.erase v) = #pos - 1 := card_erase_of_mem hmem
      have hv1 : 1 ≤ #pos := card_pos.2 ⟨v, hmem⟩
      omega
    · simp only [rest, ↓reduceIte]
      have hle := totalDegree_juntaPoly_le (R := R) pos (neg.erase v)
      have her : #(neg.erase v) = #neg - 1 := card_erase_of_mem hmem
      have hv1 : 1 ≤ #neg := card_pos.2 ⟨v, hmem⟩
      omega
  rw [hid]
  exact decomp_eqTerm rest v
    ((totalDegree_eqTerm_junta_le pos neg rest v hne hrest_deg
      (SOS.Psatz.totalDegree_X_sq_sub_X_le v)).trans (by omega))

private theorem decomp_juntaPoly_mul_clause [IsStrictOrderedRing R] [Fintype σ] {φ : CNF σ}
    {c : Clause σ} (hc : c ∈ φ) {pos neg : Finset σ} (hdisj : Disjoint pos neg)
    (hcard : #pos + #neg = Fintype.card σ) :
    Decomp (R := R) φ (Fintype.card σ + 1) (juntaPoly pos neg * c.toIneq.toPoly) := by
  let t : Term σ R := ⟨pos, neg, hdisj, some c.toIneq.toPoly, 1⟩
  have hdeg : t.degree ≤ Fintype.card σ + 1 := by
    rw [Term.degree_def, Option.elim_some, hcard]
    exact Nat.add_le_add_left (Ineq.totalDegree_toPoly_le _) _
  refine ⟨[], [t], by simp, ?_, ?_⟩
  · intro t' ht'
    simp only [List.mem_singleton] at ht'
    subst ht'
    refine ⟨fun f hf => ?_, by simp [t], hdeg⟩
    dsimp only [t] at hf
    rw [Option.mem_def] at hf
    injection hf with hEq
    rw [← hEq]
    exact toPoly_mem_cnfIneqs hc
  · simp [t, Term.toPoly_def]

/-- **Completeness of static Sherali–Adams for unsatisfiable CNFs**: every unsatisfiable CNF over
`n` variables admits a degree-`(n + 1)` Sherali–Adams refutation. -/
theorem refutableInDegree_of_not_satisfiable [IsStrictOrderedRing R] [Fintype σ] {φ : CNF σ}
    (hφ : ¬ φ.Satisfiable) :
    RefutableInDegree (cnfIneqs φ) (booleanAxioms σ R) (Fintype.card σ + 1) := by
  refine decomp_of_neg_one ?_
  rw [← partition_of_unity (R := R) (σ := σ), ← sum_neg_distrib]
  refine decomp_sum Finset.univ _ fun x _ => ?_
  have hfal : ∃ c ∈ φ, c.eval x = false := by
    by_contra h
    push Not at h
    exact hφ ⟨x, (CNF.eval_eq_true_iff x φ).2 fun c hc => Bool.eq_true_of_not_eq_false (h c hc)⟩
  obtain ⟨c, hc, hcx⟩ := hfal
  let pos := Finset.univ.filter fun v : σ => x v = true
  let neg := Finset.univ.filter fun v : σ => x v = false
  have hdisj : Disjoint pos neg := by
    rw [disjoint_left]
    intro v hv1 hv2
    simp only [pos, neg, mem_filter, mem_univ, true_and] at hv1 hv2
    exact Bool.false_ne_true (hv2.symm.trans hv1)
  have hcard : #pos + #neg = Fintype.card σ := by
    rw [← card_union_of_disjoint hdisj]
    have hun : pos ∪ neg = Finset.univ := by
      ext v
      cases hxv : x v <;> simp [pos, neg, hxv]
    rw [hun, card_univ]
  have hl_kill : ∀ l ∈ c.toFinset,
      Decomp (R := R) φ (Fintype.card σ + 1)
        (-(juntaPoly pos neg * (bif l.2 then X l.1 else 1 - X l.1))) := fun l hl => by
    have hlval : l.eval x = false := by
      simp only [Clause.eval, List.any_eq_false] at hcx
      exact Bool.eq_false_iff.2 (hcx l (List.mem_toFinset.1 hl))
    exact decomp_neg_juntaPoly_mul_lit x rfl rfl hcard hlval
  have hid : -juntaPoly (R := R) pos neg =
      juntaPoly (R := R) pos neg * c.toIneq.toPoly +
        ∑ l ∈ c.toFinset, -(juntaPoly (R := R) pos neg * (bif l.2 then X l.1 else 1 - X l.1)) := by
    sum_ring [Clause.toPoly_toIneq, sum_neg_distrib]
  rw [hid]
  exact decomp_add (decomp_juntaPoly_mul_clause hc hdisj hcard) (decomp_sum c.toFinset _ hl_kill)

/-- **Completeness equivalence for static Sherali–Adams**: a CNF formula is refutable in static
Sherali–Adams (at some degree) if and only if it is unsatisfiable. -/
theorem exists_refutableInDegree_iff_not_satisfiable [IsStrictOrderedRing R] [Finite σ]
    {φ : CNF σ} :
    (∃ d, RefutableInDegree (cnfIneqs φ) (booleanAxioms σ R) d) ↔ ¬ φ.Satisfiable :=
  ⟨fun ⟨_, h⟩ => not_satisfiable_of_refutableInDegree h, fun h => by
    let := Fintype.ofFinite σ
    exact ⟨Fintype.card σ + 1, refutableInDegree_of_not_satisfiable h⟩⟩

end SoundnessAndCompleteness

end SheraliAdams

/-! ### 3. Resolution width to Sherali–Adams degree simulation -/

namespace CNF

open SheraliAdams SOS.Psatz

section ResolutionHelpers

variable {σ R : Type*} [CommRing R]

/-- The linear polynomial falsified by a literal: `1 - X v` for `(v, true)` and `X v` for
`(v, false)`. -/
private noncomputable def litNegPoly (l : Literal σ) : MvPolynomial σ R :=
  if l.2 then 1 - X l.1 else X l.1

/-- The polynomial of a negated clause: `∏ l ∈ c.toFinset, litNegPoly l`. -/
private noncomputable def negJuntaPoly [DecidableEq σ] (c : Clause σ) : MvPolynomial σ R :=
  ∏ l ∈ c.toFinset, litNegPoly l

private theorem litNegPoly_add_litNegPoly_not (v : σ) :
    (litNegPoly (R := R) (v, true)) + litNegPoly (v, false) = 1 := by
  simp only [litNegPoly, ↓reduceIte, Bool.false_eq_true]
  ring

private theorem exists_junta_of_nonTaut (S : Finset (Literal σ))
    (htaut : ¬ ∃ v : σ, (v, true) ∈ S ∧ (v, false) ∈ S) :
    ∃ (pos neg : Finset σ), Disjoint pos neg ∧ #pos + #neg = #S ∧
      juntaPoly (R := R) pos neg = ∏ l ∈ S, litNegPoly l := by
  classical
  push Not at htaut
  let pos : Finset σ := (S.filter fun l => !l.2).image Prod.fst
  let neg : Finset σ := (S.filter fun l => l.2).image Prod.fst
  have hdisj : Disjoint pos neg := by
    rw [disjoint_left]
    intro v hv1 hv2
    obtain ⟨⟨v₁, b₁⟩, h₁, rfl⟩ := mem_image.1 hv1
    obtain ⟨⟨v₂, b₂⟩, h₂, hEq⟩ := mem_image.1 hv2
    dsimp only at hEq
    subst hEq
    simp only [mem_filter, Bool.not_eq_true'] at h₁ h₂
    obtain ⟨h₁S, rfl⟩ := h₁
    obtain ⟨h₂S, rfl⟩ := h₂
    exact htaut _ h₂S h₁S
  have hpos_inj : Set.InjOn (Prod.fst : Literal σ → σ) ↑(S.filter fun l => !l.2) := by
    rintro ⟨v₁, b₁⟩ h₁ ⟨v₂, b₂⟩ h₂ hEq
    simp only [mem_coe, mem_filter, Bool.not_eq_true'] at h₁ h₂
    dsimp only at hEq
    subst hEq
    rw [h₁.2, h₂.2]
  have hneg_inj : Set.InjOn (Prod.fst : Literal σ → σ) ↑(S.filter fun l => l.2) := by
    rintro ⟨v₁, b₁⟩ h₁ ⟨v₂, b₂⟩ h₂ hEq
    simp only [mem_coe, mem_filter] at h₁ h₂
    dsimp only at hEq
    subst hEq
    rw [h₁.2, h₂.2]
  have hsplit : S = (S.filter fun l => !l.2) ∪ (S.filter fun l => l.2) := by
    ext ⟨v, b⟩
    cases b <;> simp
  have hdisjS : Disjoint (S.filter fun l => !l.2) (S.filter fun l => l.2) := by
    rw [disjoint_left]
    rintro ⟨v, b⟩ h₁ h₂
    simp only [mem_filter] at h₁ h₂
    rw [h₂.2] at h₁
    simp at h₁
  have hprod_eq : juntaPoly (R := R) pos neg = ∏ l ∈ S, litNegPoly l := by
    dsimp only [pos, neg]
    rw [juntaPoly_def, prod_image hpos_inj, prod_image hneg_inj]
    conv_rhs => rw [hsplit, prod_union hdisjS]
    congr 1
    · refine prod_congr rfl fun ⟨v, b⟩ hl => ?_
      have hb : b = false := by simpa using (mem_filter.1 hl).2
      simp [litNegPoly, hb]
    · refine prod_congr rfl fun ⟨v, b⟩ hl => ?_
      have hb : b = true := (mem_filter.1 hl).2
      simp [litNegPoly, hb]
  have hcard : #pos + #neg = #S := by
    dsimp only [pos, neg]
    rw [card_image_of_injOn hpos_inj, card_image_of_injOn hneg_inj,
      ← card_union_of_disjoint hdisjS, ← hsplit]
  exact ⟨pos, neg, hdisj, hcard, hprod_eq⟩

private theorem taut_prod_eq [DecidableEq σ] {S : Finset (Literal σ)} {v : σ}
    (hv1 : (v, true) ∈ S) (hv2 : (v, false) ∈ S) :
    (∏ l ∈ S, litNegPoly (R := R) l) =
      (-(∏ l ∈ (S.erase (v, true)).erase (v, false), litNegPoly l)) * (X v ^ 2 - X v) := by
  have hne : ((v, true) : Literal σ) ≠ (v, false) := by simp
  have hv2' : (v, false) ∈ S.erase (v, true) := mem_erase.2 ⟨hne.symm, hv2⟩
  rw [← prod_erase_mul S _ hv1, ← prod_erase_mul (S.erase (v, true)) _ hv2']
  simp only [litNegPoly, ↓reduceIte, Bool.false_eq_true]
  ring

private theorem card_erase_compl_pair [DecidableEq σ] {S : Finset (Literal σ)} {v : σ}
    (hv1 : (v, true) ∈ S) (hv2 : (v, false) ∈ S) :
    #((S.erase (v, true)).erase (v, false)) + 2 = #S := by
  have hne : ((v, true) : Literal σ) ≠ (v, false) := by simp
  have hv2' : (v, false) ∈ S.erase (v, true) := mem_erase.2 ⟨hne.symm, hv2⟩
  rw [card_erase_of_mem hv2', card_erase_of_mem hv1]
  have hsub : {(v, true), (v, false)} ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h2le : 2 ≤ #S :=
    (by simp [hne] : ({(v, true), (v, false)} : Finset (Literal σ)).card = 2) ▸
      card_le_card hsub
  omega

private theorem taut_prod_deg [DecidableEq σ] {S : Finset (Literal σ)} {v : σ}
    (hv1 : (v, true) ∈ S) (hv2 : (v, false) ∈ S) {w : ℕ} (hSw : #S ≤ w) :
    ((-(∏ l ∈ (S.erase (v, true)).erase (v, false), litNegPoly (R := R) l)) *
        (X v ^ 2 - X v)).totalDegree ≤ w := by
  total_degree [litNegPoly, card_erase_compl_pair hv1 hv2]

end ResolutionHelpers

variable {σ R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [DecidableEq σ]

private theorem prod_litNegPoly_decomp {φ : CNF σ} {w : ℕ} (S : Finset (Literal σ))
    (hSw : #S ≤ w) :
    SheraliAdams.Decomp (R := R) φ w (∏ l ∈ S, litNegPoly l) := by
  classical
  by_cases htaut : ∃ v : σ, (v, true) ∈ S ∧ (v, false) ∈ S
  · obtain ⟨v, hv1, hv2⟩ := htaut
    rw [taut_prod_eq hv1 hv2]
    exact SheraliAdams.decomp_eqTerm _ v (taut_prod_deg hv1 hv2 hSw)
  · obtain ⟨pos, neg, hdisj, hcard, hprod⟩ := exists_junta_of_nonTaut (R := R) S htaut
    let t : Term σ R := ⟨pos, neg, hdisj, none, 1⟩
    refine ⟨[], [t], by simp, fun t' ht' => ?_, ?_⟩
    · simp only [List.mem_singleton] at ht'
      subst ht'
      refine ⟨by simp [t], by simp [t, zero_le_one], ?_⟩
      change #pos + #neg + (none : Option (MvPolynomial σ R)).elim 0 MvPolynomial.totalDegree ≤ w
      simp [hcard, hSw]
    · simp [t, Term.toPoly_def, hprod]

private theorem decomp_prod_litNegPoly_mul_lit {φ : CNF σ} {w : ℕ}
    (S₁ : Finset (Literal σ)) (a' : Literal σ) (hS₁ : #S₁ + 1 ≤ w) :
    SheraliAdams.Decomp (R := R) φ w ((∏ l ∈ S₁, litNegPoly l) * litNegPoly a') := by
  classical
  by_cases ha' : a' ∈ S₁
  · have hprod1 : (∏ l ∈ S₁, litNegPoly (R := R) l) * litNegPoly a' =
        (∏ l ∈ S₁, litNegPoly l) +
          (∏ l ∈ S₁.erase a', litNegPoly l) * (X a'.1 ^ 2 - X a'.1) := by
      conv_lhs => rw [← prod_erase_mul _ _ ha']
      conv_rhs =>
        arg 1
        rw [← prod_erase_mul _ _ ha']
      rcases a' with ⟨v, b⟩
      cases b <;> simp [litNegPoly] <;> ring
    have hdeg1 : ((∏ l ∈ S₁.erase a', litNegPoly (R := R) l) *
        (X a'.1 ^ 2 - X a'.1)).totalDegree ≤ w := by
      total_degree [litNegPoly, card_erase_of_mem ha', card_pos.2 ⟨a', ha'⟩]
    rw [hprod1]
    exact SheraliAdams.decomp_add (prod_litNegPoly_decomp S₁ (by omega))
      (SheraliAdams.decomp_eqTerm _ a'.1 hdeg1)
  · have hS₁a' : #(insert a' S₁) ≤ w := by
      rw [card_insert_of_notMem ha']
      exact hS₁
    have hdec := prod_litNegPoly_decomp (R := R) (φ := φ) (insert a' S₁) hS₁a'
    rwa [prod_insert ha', mul_comm (litNegPoly a')] at hdec

private theorem decomp_one_sub_negJunta_prod {φ : CNF σ} {w : ℕ}
    (S₁ S₂ : Finset (Literal σ)) (hdisj : Disjoint S₁ S₂) (hcard : #(S₁ ∪ S₂) ≤ w) :
    SheraliAdams.Decomp (R := R) φ w
      ((∏ l ∈ S₁, litNegPoly l) * (1 - ∏ l ∈ S₂, litNegPoly l)) := by
  classical
  induction S₂ using Finset.induction_on generalizing S₁ with
  | empty =>
    simpa using SheraliAdams.decomp_zero φ w
  | @insert a S₂ ha ih =>
    have haS₁ : a ∉ S₁ := fun h => (disjoint_left.1 hdisj) h (mem_insert_self a S₂)
    have hdisj' : Disjoint (insert a S₁) S₂ := by
      rw [disjoint_left]
      intro l hl₁ hl₂
      rcases mem_insert.1 hl₁ with rfl | hl₁'
      · exact ha hl₂
      · exact (disjoint_left.1 hdisj) hl₁' (mem_insert_of_mem hl₂)
    have hcard' : #(insert a S₁ ∪ S₂) ≤ w := by
      have hun : insert a S₁ ∪ S₂ = S₁ ∪ insert a S₂ := by
        ext x
        simp only [mem_union, mem_insert]
        tauto
      rw [hun]
      exact hcard
    have hid : (∏ l ∈ S₁, litNegPoly (R := R) l) * (1 - ∏ l ∈ insert a S₂, litNegPoly l) =
        (∏ l ∈ S₁, litNegPoly l) * litNegPoly (a.1, !a.2) +
          (∏ l ∈ insert a S₁, litNegPoly l) * (1 - ∏ l ∈ S₂, litNegPoly l) := by
      rw [prod_insert ha, prod_insert haS₁]
      have hcomp : (1 - litNegPoly (R := R) a) = litNegPoly (a.1, !a.2) := by
        rcases a with ⟨v, _ | _⟩ <;> simp [litNegPoly]
      rw [← hcomp]
      ring
    have hS₁ : #S₁ + 1 ≤ w := by
      have : #S₁ + 1 = #(insert a S₁) := (card_insert_of_notMem haS₁).symm
      have hsub : insert a S₁ ⊆ S₁ ∪ insert a S₂ := by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx'
        · exact mem_union_right _ (mem_insert_self _ _)
        · exact mem_union_left _ hx'
      exact (this ▸ card_le_card hsub).trans hcard
    rw [hid]
    exact SheraliAdams.decomp_add (decomp_prod_litNegPoly_mul_lit S₁ (a.1, !a.2) hS₁)
      (ih (insert a S₁) hdisj' hcard')

private theorem decomp_negJunta_mul_clause {φ : CNF σ} {w : ℕ} {c : Clause σ} (hc : c ∈ φ)
    (hcw : c.width ≤ w) :
    SheraliAdams.Decomp (R := R) φ (w + 1) (negJuntaPoly c * c.toIneq.toPoly) := by
  classical
  by_cases htaut : ∃ v : σ, (v, true) ∈ c.toFinset ∧ (v, false) ∈ c.toFinset
  · obtain ⟨v, hv1, hv2⟩ := htaut
    let S' := (c.toFinset.erase (v, true)).erase (v, false)
    have hid : negJuntaPoly (R := R) c * c.toIneq.toPoly =
        ((-(∏ l ∈ S', litNegPoly l)) * c.toIneq.toPoly) * (X v ^ 2 - X v) := by
      rw [negJuntaPoly, taut_prod_eq hv1 hv2]
      ring
    have hdeg : (((-(∏ l ∈ S', litNegPoly (R := R) l)) * c.toIneq.toPoly) *
        (X v ^ 2 - X v)).totalDegree ≤ w + 1 := by
      have hcard : #S' + 2 = #c.toFinset := card_erase_compl_pair hv1 hv2
      total_degree [litNegPoly, Ineq.totalDegree_toPoly_le, Clause.width]
    rw [hid]
    exact SheraliAdams.decomp_eqTerm _ v hdeg
  · obtain ⟨pos, neg, hdisj, hcard, hprod⟩ :=
      exists_junta_of_nonTaut (R := R) c.toFinset htaut
    let t : Term σ R := ⟨pos, neg, hdisj, some c.toIneq.toPoly, 1⟩
    have hdeg : t.degree ≤ w + 1 := by
      dsimp only [t]
      rw [Term.degree_def, Option.elim_some, hcard]
      have hcw' : #c.toFinset ≤ w := hcw
      exact add_le_add hcw' (Ineq.totalDegree_toPoly_le _)
    refine ⟨[], [t], by simp, fun t' ht' => ?_, ?_⟩
    · simp only [List.mem_singleton] at ht'
      subst ht'
      refine ⟨fun f hf => ?_, by simp [t, zero_le_one], hdeg⟩
      dsimp only [t] at hf
      rw [Option.mem_def] at hf
      injection hf with hEq
      rw [← hEq]
      exact toPoly_mem_cnfIneqs hc
    · simp [t, Term.toPoly_def, negJuntaPoly, hprod]

omit [IsStrictOrderedRing R] in
private theorem decomp_neg_negJunta_mul_lit {φ : CNF σ} {w : ℕ} {c : Clause σ}
    (hcw : c.width ≤ w) {l : Literal σ} (hl : l ∈ c.toFinset) :
    SheraliAdams.Decomp (R := R) φ (w + 1)
      (-(negJuntaPoly c * (bif l.2 then X l.1 else 1 - X l.1))) := by
  have hid : -(negJuntaPoly (R := R) c * (bif l.2 then X l.1 else 1 - X l.1)) =
      (∏ l' ∈ c.toFinset.erase l, litNegPoly l') * (X l.1 ^ 2 - X l.1) := by
    rw [negJuntaPoly, ← prod_erase_mul _ _ hl]
    rcases l with ⟨v, _ | _⟩ <;> simp [litNegPoly] <;> ring
  have hdeg : ((∏ l' ∈ c.toFinset.erase l, litNegPoly (R := R) l') *
      (X l.1 ^ 2 - X l.1)).totalDegree ≤ w + 1 := by
    total_degree [litNegPoly, card_erase_of_mem hl, card_pos.2 ⟨l, hl⟩, Clause.width]
  rw [hid]
  exact SheraliAdams.decomp_eqTerm _ l.1 hdeg

private theorem decomp_negJunta_of_mem {φ : CNF σ} {w : ℕ} {c : Clause σ} (hc : c ∈ φ)
    (hcw : c.width ≤ w) :
    SheraliAdams.Decomp (R := R) φ (w + 1) (-negJuntaPoly c) := by
  have hid_eq : -negJuntaPoly (R := R) c =
      negJuntaPoly c * c.toIneq.toPoly +
        ∑ l ∈ c.toFinset, -(negJuntaPoly c * (bif l.2 then X l.1 else 1 - X l.1)) := by
    sum_ring [Clause.toPoly_toIneq, sum_neg_distrib]
  rw [hid_eq]
  exact SheraliAdams.decomp_add (decomp_negJunta_mul_clause hc hcw)
    (SheraliAdams.decomp_sum c.toFinset _ fun _ hl => decomp_neg_negJunta_mul_lit hcw hl)

private theorem decomp_neg_litNegPoly_mul {φ : CNF σ} {w : ℕ} {a : Literal σ}
    {c c' : Clause σ} (ha : a ∈ c') (hsub : c'.toFinset.erase a ⊆ c.toFinset) (hcw : c.width ≤ w)
    (hdec : SheraliAdams.Decomp (R := R) φ (w + 1) (-negJuntaPoly c')) :
    SheraliAdams.Decomp (R := R) φ (w + 1) (-(litNegPoly a * negJuntaPoly c)) := by
  classical
  have h1 : SheraliAdams.Decomp (R := R) φ (w + 1)
      (∏ l ∈ insert a c.toFinset, litNegPoly l - litNegPoly a * negJuntaPoly c) := by
    by_cases hac : a ∈ c.toFinset
    · have hid : (∏ l ∈ insert a c.toFinset, litNegPoly (R := R) l) -
          litNegPoly a * negJuntaPoly c =
          (-(∏ l ∈ c.toFinset.erase a, litNegPoly l)) * (X a.1 ^ 2 - X a.1) := by
        rw [insert_eq_of_mem hac, negJuntaPoly, ← prod_erase_mul _ _ hac]
        rcases a with ⟨v, _ | _⟩ <;> simp [litNegPoly] <;> ring
      have hdeg : ((-(∏ l ∈ c.toFinset.erase a, litNegPoly (R := R) l)) *
          (X a.1 ^ 2 - X a.1)).totalDegree ≤ w + 1 := by
        total_degree [litNegPoly, card_erase_of_mem hac, card_pos.2 ⟨a, hac⟩, Clause.width]
      rw [hid]
      exact SheraliAdams.decomp_eqTerm _ a.1 hdeg
    · rw [negJuntaPoly, prod_insert hac, sub_self]
      exact SheraliAdams.decomp_zero φ (w + 1)
  let D : Finset (Literal σ) := insert a c.toFinset \ c'.toFinset
  have hdisj : Disjoint c'.toFinset D := disjoint_sdiff_self_right
  have hc'_sub : c'.toFinset ⊆ insert a c.toFinset := by
    intro l hl
    by_cases hla : l = a
    · subst hla
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (hsub (mem_erase.2 ⟨hla, hl⟩))
  have hun : c'.toFinset ∪ D = insert a c.toFinset := Finset.union_sdiff_of_subset hc'_sub
  have hcard : #(c'.toFinset ∪ D) ≤ w + 1 := by
    rw [hun]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right hcw 1)
  have hdiff := decomp_one_sub_negJunta_prod (R := R) (φ := φ) c'.toFinset D hdisj hcard
  have hprod_un : (∏ l ∈ insert a c.toFinset, litNegPoly (R := R) l) =
      negJuntaPoly c' * ∏ l ∈ D, litNegPoly l := by
    rw [← hun, prod_union hdisj, negJuntaPoly]
  have hid_main : -(litNegPoly (R := R) a * negJuntaPoly c) =
      ((-negJuntaPoly c') + negJuntaPoly c' * (1 - ∏ l ∈ D, litNegPoly l)) +
        ((∏ l ∈ insert a c.toFinset, litNegPoly l) - litNegPoly a * negJuntaPoly c) := by
    rw [hprod_un]
    ring
  rw [hid_main]
  exact SheraliAdams.decomp_add (SheraliAdams.decomp_add hdec hdiff) h1

private theorem erase_subset_resolvent (c₁ c₂ : Clause σ) (v : σ) :
    c₁.toFinset.erase (v, true) ⊆ (c₁.resolvent c₂ v).toFinset ∧
      c₂.toFinset.erase (v, false) ⊆ (c₁.resolvent c₂ v).toFinset :=
  ⟨fun _ hl => List.mem_toFinset.2 <| Clause.mem_resolvent.2 <|
      Or.inl ⟨List.mem_toFinset.1 (mem_erase.1 hl).2, (mem_erase.1 hl).1⟩,
    fun _ hl => List.mem_toFinset.2 <| Clause.mem_resolvent.2 <|
      Or.inr ⟨List.mem_toFinset.1 (mem_erase.1 hl).2, (mem_erase.1 hl).1⟩⟩

private theorem decomp_negJunta_of_isProof {φ : CNF σ} {w : ℕ} {ls : List (Clause σ)}
    (h : φ.IsProof ls) (hw : ∀ c ∈ ls, c.width ≤ w) {c : Clause σ} (hc : c ∈ ls) :
    SheraliAdams.Decomp (R := R) φ (w + 1) (-negJuntaPoly c) := by
  induction h generalizing c with
  | nil => simp at hc
  | @mem ls d hls hd ih =>
    rcases List.mem_cons.1 hc with rfl | hmem
    · exact decomp_negJunta_of_mem hd (hw _ List.mem_cons_self)
    · exact ih (fun e he => hw e (List.mem_cons_of_mem _ he)) hmem
  | @resolvent ls c₁ c₂ v hls h₁ h₂ hv₁ hv₂ ih =>
    rcases List.mem_cons.1 hc with rfl | hmem
    · have hw' : ∀ e ∈ ls, e.width ≤ w := fun e he => hw e (List.mem_cons_of_mem _ he)
      have hc_w : (c₁.resolvent c₂ v).width ≤ w := hw _ List.mem_cons_self
      obtain ⟨hsub₁, hsub₂⟩ := erase_subset_resolvent c₁ c₂ v
      have hp1 := decomp_neg_litNegPoly_mul hv₁ hsub₁ hc_w (ih hw' h₁)
      have hp2 := decomp_neg_litNegPoly_mul hv₂ hsub₂ hc_w (ih hw' h₂)
      have hid : -negJuntaPoly (R := R) (c₁.resolvent c₂ v) =
          -(litNegPoly (v, true) * negJuntaPoly (c₁.resolvent c₂ v)) +
            -(litNegPoly (v, false) * negJuntaPoly (c₁.resolvent c₂ v)) := by
        have h1' := congrArg (· * negJuntaPoly (R := R) (c₁.resolvent c₂ v))
          (litNegPoly_add_litNegPoly_not (R := R) v)
        rw [add_mul, one_mul] at h1'
        conv_lhs => rw [← h1']
        ring
      rw [hid]
      exact SheraliAdams.decomp_add hp1 hp2
    · exact ih (fun e he => hw e (List.mem_cons_of_mem _ he)) hmem

/-- **Resolution width simulates in Sherali–Adams degree**: every CNF refutable in Resolution
width `w` admits a static Sherali–Adams refutation of degree at most `w + 1`. -/
theorem RefutableInWidth.sheraliAdams {φ : CNF σ} {w : ℕ}
    (h : φ.RefutableInWidth w) :
    SheraliAdams.RefutableInDegree (cnfIneqs φ) (booleanAxioms σ R) (w + 1) := by
  obtain ⟨ls, hls, hnil, hw⟩ := h
  have hdec := decomp_negJunta_of_isProof (R := R) hls hw hnil
  have hneg1 : (- negJuntaPoly (R := R) ([] : Clause σ)) = -1 := by
    simp [negJuntaPoly]
  rw [hneg1] at hdec
  exact SheraliAdams.decomp_of_neg_one hdec

end CNF

/-! ### 4. Dantchev–Martin–Rhodes `Ω(n)` pigeonhole lower bound and separation from SoS -/

namespace SheraliAdams

open SOS.Psatz CNF

section PigeonholeLowerBound

variable {R : Type*} [CommRing R]

/-- A finite set of pigeon–hole pairs is a partial matching if no pigeon maps to two holes and no
hole receives two pigeons. -/
private abbrev IsPartialMatching {m n : ℕ} (S : Finset (Fin m × Fin n)) : Prop :=
  (∀ i j₁ j₂, (i, j₁) ∈ S → (i, j₂) ∈ S → j₁ = j₂) ∧
    (∀ i₁ i₂ j, (i₁, j) ∈ S → (i₂, j) ∈ S → i₁ = i₂)

private theorem isPartialMatching_card_eq {m n : ℕ} {S : Finset (Fin m × Fin n)}
    (hS : IsPartialMatching S) :
    #(S.image Prod.fst) = #S ∧ #(S.image Prod.snd) = #S := by
  refine ⟨card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hEq => ?_,
    card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hEq => ?_⟩
  · exact Prod.ext hEq (hS.1 p₁.1 p₁.2 p₂.2 hp₁ (by rwa [hEq]))
  · exact Prod.ext (hS.2 p₁.1 p₂.1 p₁.2 hp₁ (by rwa [hEq])) hEq

private theorem partialMatching_exists_unique {m n : ℕ} {S : Finset (Fin m × Fin n)}
    (hPM : IsPartialMatching S) {i : Fin m} (hi : i ∈ S.image Prod.fst) :
    ∃ j : Fin n, (i, j) ∈ S ∧ ∀ j', (i, j') ∈ S → j' = j := by
  obtain ⟨⟨i', j⟩, hp, rfl⟩ := mem_image.1 hi
  exact ⟨j, hp, fun j' hj' => hPM.1 i' j' j hj' hp⟩

private noncomputable def partialMatchingExtInv {m n : ℕ} {P : Finset (Fin m)}
    {S : Finset (Fin m × Fin n)} (hPM : IsPartialMatching S) (hSP : ∀ p ∈ S, p.1 ∈ P)
    (g : ↥(P \ S.image Prod.fst) ↪ ↥(Finset.univ \ S.image Prod.snd)) :
    { π : ↥P ↪ Fin n // ∀ p, (hp : p ∈ S) → π ⟨p.1, hSP p hp⟩ = p.2 } :=
  ⟨⟨fun i => if hi : i.val ∈ S.image Prod.fst then
      Classical.choose (partialMatching_exists_unique hPM hi) else
      (g ⟨i.val, mem_sdiff.2 ⟨i.property, hi⟩⟩).val,
    fun i₁ i₂ hEq => by
      by_cases hi₁ : i₁.val ∈ S.image Prod.fst <;> by_cases hi₂ : i₂.val ∈ S.image Prod.fst
      · simp only [hi₁, hi₂, ↓reduceDIte] at hEq
        have h₁ := (Classical.choose_spec (partialMatching_exists_unique hPM hi₁)).1
        have h₂ := (Classical.choose_spec (partialMatching_exists_unique hPM hi₂)).1
        exact Subtype.ext (hPM.2 i₁.val i₂.val _ h₁ (hEq ▸ h₂))
      · simp only [hi₁, hi₂, ↓reduceDIte] at hEq
        have hmem : Classical.choose (partialMatching_exists_unique hPM hi₁) ∈ S.image Prod.snd :=
          mem_image.2 ⟨⟨i₁.val, _⟩,
            (Classical.choose_spec (partialMatching_exists_unique hPM hi₁)).1, rfl⟩
        have hnot := (mem_sdiff.1 (g ⟨i₂.val, mem_sdiff.2 ⟨i₂.property, hi₂⟩⟩).property).2
        exact absurd (hEq ▸ hmem) hnot
      · simp only [hi₁, hi₂, ↓reduceDIte] at hEq
        have hmem : Classical.choose (partialMatching_exists_unique hPM hi₂) ∈ S.image Prod.snd :=
          mem_image.2 ⟨⟨i₂.val, _⟩,
            (Classical.choose_spec (partialMatching_exists_unique hPM hi₂)).1, rfl⟩
        have hnot := (mem_sdiff.1 (g ⟨i₁.val, mem_sdiff.2 ⟨i₁.property, hi₁⟩⟩).property).2
        exact absurd (hEq.symm ▸ hmem) hnot
      · simp only [hi₁, hi₂, ↓reduceDIte] at hEq
        have hsub := (EmbeddingLike.apply_eq_iff_eq g).1 (Subtype.ext hEq)
        exact Subtype.ext (congrArg (Subtype.val : ↥(P \ S.image Prod.fst) → Fin m) hsub)⟩,
    fun p hp => by
      have hpPS : p.1 ∈ S.image Prod.fst := mem_image.2 ⟨p, hp, rfl⟩
      change (if hi : p.1 ∈ S.image Prod.fst then
          Classical.choose (partialMatching_exists_unique hPM hi) else
          (g ⟨p.1, mem_sdiff.2 ⟨hSP p hp, hi⟩⟩).val) = p.2
      simp only [hpPS, ↓reduceDIte]
      exact ((Classical.choose_spec (partialMatching_exists_unique hPM hpPS)).2 p.2 hp).symm⟩

private noncomputable def partialMatchingExtEquiv {m n : ℕ} {P : Finset (Fin m)}
    {S : Finset (Fin m × Fin n)} (hPM : IsPartialMatching S) (hSP : ∀ p ∈ S, p.1 ∈ P) :
    { π : ↥P ↪ Fin n // ∀ p, (hp : p ∈ S) → π ⟨p.1, hSP p hp⟩ = p.2 } ≃
      (↥(P \ S.image Prod.fst) ↪ ↥(Finset.univ \ S.image Prod.snd)) where
  toFun := fun ⟨π, hπ⟩ =>
    ⟨fun i => ⟨π ⟨i.val, (mem_sdiff.1 i.property).1⟩, by
      refine mem_sdiff.2 ⟨mem_univ _, fun hH => ?_⟩
      obtain ⟨⟨i', j'⟩, hp', hj'⟩ := mem_image.1 hH
      have hEq : π ⟨i.val, (mem_sdiff.1 i.property).1⟩ = π ⟨i', hSP _ hp'⟩ := by
        rw [hπ _ hp', hj']
      have hSub := Subtype.ext_iff.1 (π.injective hEq)
      exact (mem_sdiff.1 i.property).2 (hSub ▸ mem_image.2 ⟨(i', j'), hp', rfl⟩)⟩,
    fun i₁ i₂ hEq => by
      have hEq' : π ⟨i₁.val, (mem_sdiff.1 i₁.property).1⟩ = π ⟨i₂.val,
          (mem_sdiff.1 i₂.property).1⟩ :=
        Subtype.ext_iff.1 hEq
      have hsub := (EmbeddingLike.apply_eq_iff_eq π).1 hEq'
      exact Subtype.ext (congrArg (Subtype.val : ↥P → Fin m) hsub)⟩
  invFun := partialMatchingExtInv hPM hSP
  left_inv := fun ⟨π, hπ⟩ => by
    refine Subtype.ext (Function.Embedding.ext fun i => ?_)
    change (if hi : i.val ∈ S.image Prod.fst then
        Classical.choose (partialMatching_exists_unique hPM hi) else π i) = π i
    split_ifs with hi
    · exact (hπ _ (Classical.choose_spec (partialMatching_exists_unique hPM hi)).1).symm
    · rfl
  right_inv := fun g => by
    refine Function.Embedding.ext fun i => Subtype.ext ?_
    have hi : i.val ∉ S.image Prod.fst := (mem_sdiff.1 i.property).2
    change (if hi' : i.val ∈ S.image Prod.fst then
        Classical.choose (partialMatching_exists_unique hPM hi') else
        (g ⟨i.val, mem_sdiff.2 ⟨(mem_sdiff.1 i.property).1, hi'⟩⟩).val) = (g i).val
    simp only [hi, ↓reduceDIte]

private theorem card_partialMatching_extensions {m n : ℕ} (P : Finset (Fin m))
    (hPn : #P ≤ n) (S : Finset (Fin m × Fin n)) (hSP : ∀ p ∈ S, p.1 ∈ P) :
    ((n - #P).factorial) *
        #(Finset.univ.filter fun π : ↥P ↪ Fin n => ∀ p, (hp : p ∈ S) → π ⟨p.1, hSP p hp⟩ = p.2) =
      if IsPartialMatching S then (n - #S).factorial else 0 := by
  classical
  split_ifs with hPM
  · obtain ⟨hPScard, hHScard⟩ := isPartialMatching_card_eq hPM
    have hPS_sub : S.image Prod.fst ⊆ P := fun i hi => by
      obtain ⟨⟨i', j'⟩, hp, rfl⟩ := mem_image.1 hi
      exact hSP _ hp
    have hScard_le_P : #S ≤ #P := hPScard ▸ card_le_card hPS_sub
    have hScard_le_n : #S ≤ n := hScard_le_P.trans hPn
    have hfilter_card :
        #(Finset.univ.filter fun π : ↥P ↪ Fin n =>
            ∀ p, (hp : p ∈ S) → π ⟨p.1, hSP p hp⟩ = p.2) =
          Fintype.card { π : ↥P ↪ Fin n // ∀ p, (hp : p ∈ S) → π ⟨p.1, hSP p hp⟩ = p.2 } :=
      (Fintype.card_subtype _).symm
    rw [hfilter_card, Fintype.card_congr (partialMatchingExtEquiv hPM hSP),
      Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]
    have hP_rem : #(P \ S.image Prod.fst) = #P - #S := by
      rw [← hPScard]
      exact card_sdiff_of_subset hPS_sub
    have hH_rem : #(Finset.univ \ S.image Prod.snd) = n - #S := by
      rw [← hHScard]
      have h1 := card_sdiff_of_subset (subset_univ (S.image Prod.snd))
      rwa [card_univ, Fintype.card_fin] at h1
    rw [hP_rem, hH_rem]
    have hle : #P - #S ≤ n - #S := Nat.sub_le_sub_right hPn #S
    have hsub_eq : (n - #S) - (#P - #S) = n - #P := by omega
    rw [← hsub_eq]
    exact Nat.factorial_mul_descFactorial hle
  · have hemp : (Finset.univ.filter fun π : ↥P ↪ Fin n =>
        ∀ p, (hp : p ∈ S) → π ⟨p.1, hSP p hp⟩ = p.2) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro π hπ
      have hcond := (mem_filter.1 hπ).2
      apply hPM
      refine ⟨fun i j₁ j₂ h₁ h₂ => ?_, fun i₁ i₂ j h₁ h₂ => ?_⟩
      · change (i, j₁).2 = (i, j₂).2
        rw [← hcond _ h₁, ← hcond _ h₂]
      · have hEq : π ⟨i₁, hSP _ h₁⟩ = π ⟨i₂, hSP _ h₂⟩ := by rw [hcond _ h₁, hcond _ h₂]
        exact congrArg Subtype.val (π.injective hEq)
    rw [hemp, card_empty, mul_zero]

private noncomputable def phpDmrMap (m n : ℕ) : MvPolynomial (Fin m × Fin n) R →ₗ[R] R :=
  PseudoExpectation.multilinearMomentMap fun S =>
    if IsPartialMatching S then ((n - #S).factorial : R) else 0

private theorem phpDmrMap_eval_sum {m n : ℕ} (P : Finset (Fin m)) (hPn : #P ≤ n)
    (p : MvPolynomial (Fin m × Fin n) R)
    (hp : ∀ α ∈ p.support, ∀ e ∈ α.support, e.1 ∈ P) :
    ((n - #P).factorial : R) *
        ∑ π : ↥P ↪ Fin n,
          eval (fun e => if h : e.1 ∈ P then if π ⟨e.1, h⟩ = e.2 then 1 else 0 else 0) p =
      phpDmrMap (R := R) m n p := by
  classical
  have hmon (α : Fin m × Fin n →₀ ℕ) (hα : ∀ e ∈ α.support, e.1 ∈ P) (c : R) :
      ((n - #P).factorial : R) *
          ∑ π : ↥P ↪ Fin n,
            eval (fun e => if h : e.1 ∈ P then if π ⟨e.1, h⟩ = e.2 then 1 else 0 else 0)
              (monomial α c) =
        phpDmrMap (R := R) m n (monomial α c) := by
    rw [phpDmrMap, PseudoExpectation.multilinearMomentMap_monomial]
    simp only [eval_monomial, Finsupp.prod]
    have hprod_val (π : ↥P ↪ Fin n) :
        (∏ e ∈ α.support,
            (if h : e.1 ∈ P then if π ⟨e.1, h⟩ = e.2 then (1 : R) else 0 else 0) ^ α e) =
          if ∀ e, (he : e ∈ α.support) → π ⟨e.1, hα e he⟩ = e.2 then 1 else 0 := by
      split_ifs with hmatch
      · refine prod_eq_one fun e he => ?_
        simp [hα e he, hmatch e he]
      · push Not at hmatch
        obtain ⟨e, he, hne⟩ := hmatch
        refine prod_eq_zero he ?_
        have hpos : α e ≠ 0 := Finsupp.mem_support_iff.1 he
        simp [hα e he, hne, hpos]
    simp only [hprod_val, mul_ite, mul_one, mul_zero, sum_ite, sum_const_zero,
      add_zero, sum_const, nsmul_eq_mul]
    have hcnt := congrArg (Nat.cast (R := R))
      (card_partialMatching_extensions P hPn α.support hα)
    push_cast at hcnt
    rw [← mul_assoc]
    calc ((n - #P).factorial : R) *
          ((Finset.card (Finset.univ.filter (fun π : ↥P ↪ Fin n =>
            ∀ e, (he : e ∈ α.support) → π ⟨e.1, hα e he⟩ = e.2))) : R) * c
        = (if IsPartialMatching α.support then ((n - #α.support).factorial : R) else 0) * c :=
          congrArg (· * c) hcnt
      _ = if IsPartialMatching α.support then c * ((n - #α.support).factorial : R) else 0 := by
          split_ifs <;> ring
  rw [p.as_sum]
  simp_rw [map_sum]
  conv_lhs =>
    arg 2
    rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun α hα => hmon α (hp α hα) (p.coeff α)

private theorem vars_juntaPoly_subset {σ R : Type*} [CommRing R] [Nontrivial R] [DecidableEq σ]
    (pos neg : Finset σ) : (juntaPoly (R := R) pos neg).vars ⊆ pos ∪ neg := by
  rw [juntaPoly_def]
  refine (vars_mul _ _).trans (union_subset_union ?_ ?_)
  · refine (vars_prod _).trans (biUnion_subset.2 fun v hv => ?_)
    rw [vars_X]
    exact singleton_subset_iff.2 hv
  · refine (vars_prod _).trans (biUnion_subset.2 fun w hw => ?_)
    refine (vars_sub_subset _).trans (union_subset ?_ ?_)
    · simp [vars_one]
    · rw [vars_X]
      exact singleton_subset_iff.2 hw

private theorem one_le_totalDegree_of_coeff_single {σ R : Type*} [CommRing R]
    {p : MvPolynomial σ R} {v : σ} (hv : p.coeff (Finsupp.single v 1) ≠ 0) :
    1 ≤ p.totalDegree := by
  have hmem : Finsupp.single v 1 ∈ p.support := mem_support_iff.2 hv
  have hle := MvPolynomial.le_totalDegree hmem
  simpa using hle

private theorem mem_cnfIneqs_cases {σ R : Type*} [CommRing R] [DecidableEq σ]
    {φ : CNF σ} {f : MvPolynomial σ R} (hf : f ∈ SOS.Psatz.cnfIneqs φ) :
    (∃ c ∈ φ, f = c.toIneq.toPoly) ∨ (∃ v, f = X v) ∨ (∃ v, f = 1 - X v) :=
  (SOS.Psatz.forall_mem_cnfIneqs_iff (R := R) (φ := φ)
    (p := fun g => (∃ c ∈ φ, g = c.toIneq.toPoly) ∨ (∃ v, g = X v) ∨ (∃ v, g = 1 - X v))).mpr
    ⟨fun c hc => Or.inl ⟨c, hc, rfl⟩, fun v => Or.inr (Or.inl ⟨v, rfl⟩),
      fun v => Or.inr (Or.inr ⟨v, rfl⟩)⟩ f hf

private noncomputable def evalOfPhpEmb {m n : ℕ} (P : Finset (Fin m)) (π : ↥P ↪ Fin n) :
    MvPolynomial (Fin m × Fin n) R →+* R :=
  eval fun e => if h : e.1 ∈ P then if π ⟨e.1, h⟩ = e.2 then 1 else 0 else 0

private theorem phpDmrMap_junta_mul_nonneg_of_eval [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} {pos neg : Finset (Fin m × Fin n)} {f : MvPolynomial (Fin m × Fin n) R}
    (P : Finset (Fin m)) (hPn : #P ≤ n) (hposP : (pos ∪ neg).image Prod.fst ⊆ P)
    (hfvars : ∀ e ∈ f.vars, e.1 ∈ P) (heval : ∀ π : ↥P ↪ Fin n, 0 ≤ evalOfPhpEmb P π f) :
    0 ≤ phpDmrMap (R := R) m n (juntaPoly pos neg * f) := by
  classical
  have hp' : ∀ α ∈ (juntaPoly (R := R) pos neg * f).support, ∀ e ∈ α.support, e.1 ∈ P := by
    intro α hα e he
    have hev := vars_mul (juntaPoly (R := R) pos neg) f (support_subset_vars_of_mem_support hα he)
    rcases mem_union.1 hev with hj | hf'
    · exact hposP (mem_image_of_mem _ (vars_juntaPoly_subset pos neg hj))
    · exact hfvars e hf'
  rw [← phpDmrMap_eval_sum P hPn _ hp']
  refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun π _ => ?_)
  change 0 ≤ evalOfPhpEmb P π (juntaPoly pos neg * f)
  rw [map_mul]
  refine mul_nonneg ?_ (heval π)
  rw [juntaPoly_def, map_mul, map_prod, map_prod]
  refine mul_nonneg (prod_nonneg fun e _ => ?_) (prod_nonneg fun e _ => ?_)
  · simp only [evalOfPhpEmb, eval_X]
    split_ifs <;> norm_num
  · rw [map_sub, map_one]
    simp only [evalOfPhpEmb, eval_X]
    split_ifs <;> norm_num

private theorem phpDmrMap_junta_mul_pigeon_nonneg [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} {pos neg : Finset (Fin m × Fin n)} (i : Fin m)
    (hcard : #pos + #neg ≤ n - 1) (hn : 1 ≤ n) :
    0 ≤ phpDmrMap (R := R) m n
      (juntaPoly pos neg *
        ((CNF.pigeonClause n i).toIneq.toPoly : MvPolynomial (Fin m × Fin n) R)) := by
  classical
  let P₀ : Finset (Fin m) := (pos ∪ neg).image Prod.fst
  have hP₀_card : #P₀ ≤ #pos + #neg := card_image_le.trans (card_union_le pos neg)
  let P := insert i P₀
  have hPn : #P ≤ n := (card_insert_le _ _).trans (by omega)
  refine phpDmrMap_junta_mul_nonneg_of_eval P hPn (subset_insert i P₀) ?_ fun π => ?_
  · intro e he
    rw [SOS.Psatz.toPoly_toIneq_pigeonClause (m := m)] at he
    rcases mem_union.1 (vars_sub_subset _ he) with hsum | h1
    · obtain ⟨j, _, hj⟩ := mem_biUnion.1 (vars_sum_subset _ _ hsum)
      rw [vars_X, mem_singleton] at hj
      subst hj
      exact mem_insert_self i P₀
    · simp [vars_one] at h1
  · simp only [SOS.Psatz.toPoly_toIneq_pigeonClause (m := m), map_sub, map_one, map_sum]
    have hiP : i ∈ P := mem_insert_self i P₀
    have hsum1 : (∑ j : Fin n, evalOfPhpEmb (R := R) P π (X (i, j))) = 1 := by
      have h1 : ∀ j : Fin n,
          evalOfPhpEmb (R := R) P π (X (i, j)) = if π ⟨i, hiP⟩ = j then (1 : R) else 0 :=
        fun j => by simp [evalOfPhpEmb, hiP]
      simp_rw [h1]
      simp
    rw [hsum1, sub_self]

private theorem phpDmrMap_junta_mul_hole_nonneg [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} {pos neg : Finset (Fin m × Fin n)} {i i' : Fin m} (hii' : i < i') (j : Fin n)
    (hdeg : #pos + #neg +
      ((CNF.holeClause i i' j).toIneq.toPoly :
        MvPolynomial (Fin m × Fin n) R).totalDegree ≤ n - 1) :
    0 ≤ phpDmrMap (R := R) m n
      (juntaPoly pos neg *
        ((CNF.holeClause i i' j).toIneq.toPoly : MvPolynomial (Fin m × Fin n) R)) := by
  classical
  let P₀ : Finset (Fin m) := (pos ∪ neg).image Prod.fst
  have hP₀_card : #P₀ ≤ #pos + #neg := card_image_le.trans (card_union_le pos neg)
  let P := insert i (insert i' P₀)
  have h1_deg : 1 ≤ ((CNF.holeClause i i' j).toIneq.toPoly :
      MvPolynomial (Fin m × Fin n) R).totalDegree := by
    rw [SOS.Psatz.toPoly_toIneq_holeClause (m := m) (ne_of_lt hii')]
    refine one_le_totalDegree_of_coeff_single (v := (i, j)) ?_
    have hne_pair : ((i, j) : Fin m × Fin n) ≠ (i', j) := fun hEq =>
      (ne_of_lt hii') (congrArg Prod.fst hEq)
    have h0 : Finsupp.single (i, j) 1 ≠ (0 : Fin m × Fin n →₀ ℕ) :=
      Finsupp.single_ne_zero.2 Nat.one_ne_zero
    have hne_single : Finsupp.single (i', j) 1 ≠ Finsupp.single (i, j) 1 := fun h => by
      have := congrArg (fun f => f (i, j)) h
      simp [hne_pair.symm] at this
    rw [AddMonoidAlgebra.coeff_sub_apply, AddMonoidAlgebra.coeff_sub_apply,
      MvPolynomial.coeff_one, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
    simp [h0, hne_single.symm]
  have hPn : #P ≤ n := by
    have hP_card : #P ≤ #P₀ + 2 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
    omega
  have hposP : P₀ ⊆ P := (subset_insert i' P₀).trans (subset_insert i _)
  refine phpDmrMap_junta_mul_nonneg_of_eval P hPn hposP ?_ fun π => ?_
  · intro e he
    rw [SOS.Psatz.toPoly_toIneq_holeClause (m := m) (ne_of_lt hii')] at he
    rcases mem_union.1 (vars_sub_subset _ he) with h1 | h2
    · rcases mem_union.1 (vars_sub_subset _ h1) with h1a | h1b
      · simp [vars_one] at h1a
      · rw [vars_X, mem_singleton] at h1b
        subst h1b
        exact mem_insert_self i _
    · rw [vars_X, mem_singleton] at h2
      subst h2
      exact mem_insert_of_mem (mem_insert_self i' P₀)
  · simp only [SOS.Psatz.toPoly_toIneq_holeClause (m := m) (ne_of_lt hii'),
      map_sub, map_one, evalOfPhpEmb, eval_X]
    have hiP : i ∈ P := mem_insert_self i _
    have hi'P : i' ∈ P := mem_insert_of_mem (mem_insert_self i' P₀)
    have hne_pi : π ⟨i, hiP⟩ ≠ π ⟨i', hi'P⟩ := fun hEq =>
      (ne_of_lt hii') (congrArg Subtype.val (π.injective hEq))
    simp only [hiP, hi'P, ↓reduceDIte]
    by_cases h1 : π ⟨i, hiP⟩ = j <;> by_cases h2 : π ⟨i', hi'P⟩ = j
    · exact absurd (h1.trans h2.symm) hne_pi
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]

private theorem phpDmrMap_junta_mul_box_nonneg [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} {pos neg : Finset (Fin m × Fin n)} (v : Fin m × Fin n) (b : Bool)
    (hdeg : #pos + #neg +
      (if b then (X v : MvPolynomial (Fin m × Fin n) R) else 1 - X v).totalDegree ≤ n - 1) :
    0 ≤ phpDmrMap (R := R) m n
      (juntaPoly pos neg * (if b then (X v : MvPolynomial (Fin m × Fin n) R) else 1 - X v)) := by
  classical
  let P₀ : Finset (Fin m) := (pos ∪ neg).image Prod.fst
  have hP₀_card : #P₀ ≤ #pos + #neg := card_image_le.trans (card_union_le pos neg)
  let P := insert v.1 P₀
  have h1_deg :
      (if b then (X v : MvPolynomial (Fin m × Fin n) R) else 1 - X v).totalDegree = 1 := by
    cases b
    · exact totalDegree_one_sub_X v
    · exact totalDegree_X v
  have hPn : #P ≤ n := (card_insert_le _ _).trans (by omega)
  refine phpDmrMap_junta_mul_nonneg_of_eval P hPn (subset_insert v.1 P₀) ?_ fun π => ?_
  · intro e he
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at he
      rcases mem_union.1 (vars_sub_subset _ he) with h1 | h2
      · simp [vars_one] at h1
      · rw [vars_X, mem_singleton] at h2
        rw [h2]
        exact mem_insert_self v.1 P₀
    · simp only [↓reduceIte, vars_X, mem_singleton] at he
      rw [he]
      exact mem_insert_self v.1 P₀
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_one, evalOfPhpEmb, eval_X]
      split_ifs <;> norm_num
    · simp only [↓reduceIte, evalOfPhpEmb, eval_X]
      split_ifs <;> norm_num

private theorem phpDmrMap_junta_mul_factor_nonneg [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} (hn : 1 ≤ n) (pos neg : Finset (Fin m × Fin n))
    (factor : Option (MvPolynomial (Fin m × Fin n) R))
    (hf : ∀ f ∈ factor, f ∈ cnfIneqs (CNF.pigeonhole m n))
    (hdeg : #pos + #neg + factor.elim 0 MvPolynomial.totalDegree ≤ n - 1) :
    0 ≤ phpDmrMap (R := R) m n (juntaPoly pos neg * factor.elim 1 id) := by
  classical
  cases factor with
  | none =>
    let P₀ : Finset (Fin m) := (pos ∪ neg).image Prod.fst
    have hP₀_card : #P₀ ≤ #pos + #neg := card_image_le.trans (card_union_le pos neg)
    simp only [Option.elim_none] at hdeg ⊢
    exact phpDmrMap_junta_mul_nonneg_of_eval P₀ (hP₀_card.trans (by omega)) subset_rfl
      (by simp [vars_one]) (fun _ => by simp)
  | some f =>
    simp only [Option.elim_some, id_eq] at hdeg ⊢
    rcases mem_cnfIneqs_cases (hf f rfl) with ⟨c, hc, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rcases CNF.mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
      · exact phpDmrMap_junta_mul_pigeon_nonneg i (by omega) hn
      · exact phpDmrMap_junta_mul_hole_nonneg hii' j hdeg
    · exact phpDmrMap_junta_mul_box_nonneg v true hdeg
    · exact phpDmrMap_junta_mul_box_nonneg v false hdeg

/-- **Dantchev–Martin–Rhodes degree lower bound**: `PHP^m_n` has no static Sherali–Adams
refutation of degree `n - 1` (for `n ≥ 1`) over any strictly ordered commutative ring. -/
theorem not_refutableInDegree_pigeonhole_sub_one [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} (hn : 1 ≤ n) :
    ¬ RefutableInDegree (cnfIneqs (CNF.pigeonhole m n)) (booleanAxioms (Fin m × Fin n) R)
      (n - 1) := by
  rintro ⟨r⟩
  let φ := phpDmrMap (R := R) m n
  have h := congrArg φ r.eq
  rw [map_add, map_list_sum, map_list_sum, List.map_map, List.map_map, map_neg] at h
  have h1 : φ 1 = ((n.factorial : ℕ) : R) := by
    change phpDmrMap (R := R) m n 1 = _
    rw [← C_1, ← monomial_zero', phpDmrMap, PseudoExpectation.multilinearMomentMap_monomial,
      Finsupp.support_zero]
    simp
  rw [h1] at h
  dsimp only [Function.comp_def] at h
  have heq0 : (r.eqTerms.map fun p => φ (p.1 * p.2)).sum = 0 := by
    refine List.sum_eq_zero (List.forall_mem_map.2 fun p hp => ?_)
    have hmem := r.eqTerm_mem p hp
    rw [SOS.Psatz.mem_booleanAxioms] at hmem
    obtain ⟨v, hv⟩ := hmem
    rw [← hv]
    exact PseudoExpectation.multilinearMomentMap_mul_X_sq_sub_X _ p.1 v
  rw [heq0, zero_add] at h
  have h2 : 0 ≤ (r.terms.map fun t => φ t.toPoly).sum := by
    refine List.sum_nonneg (List.forall_mem_map.2 fun t ht => ?_)
    rw [Term.toPoly_def, mul_assoc, C_mul', map_smul, smul_eq_mul]
    exact mul_nonneg (r.weight_nonneg t ht)
      (phpDmrMap_junta_mul_factor_nonneg hn t.pos t.neg t.factor (r.factor_mem t ht)
        (r.degree_le t ht))
  have hpos : (0 : R) < ((n.factorial : ℕ) : R) := Nat.cast_pos.2 (Nat.factorial_pos n)
  linarith

/-- **Linear Sherali–Adams degree lower bound for pigeonhole**: every static Sherali–Adams
refutation of `PHP^m_n` over a strictly ordered commutative ring has degree at least `n`. -/
theorem le_of_refutableInDegree_pigeonhole [LinearOrder R] [IsStrictOrderedRing R]
    {m n d : ℕ}
    (h : RefutableInDegree (cnfIneqs (CNF.pigeonhole m n)) (booleanAxioms (Fin m × Fin n) R) d) :
    n ≤ d := by
  by_cases hn : 1 ≤ n
  · by_contra hlt
    have hle : d ≤ n - 1 := by omega
    exact not_refutableInDegree_pigeonhole_sub_one hn (h.mono Set.Subset.rfl Set.Subset.rfl hle)
  · omega

end PigeonholeLowerBound

section PigeonholeUpperBoundAndSeparation

variable {R : Type*} [CommRing R]

private def embedSuccInv {k n : ℕ} (f : Fin k ↪ Fin n) (j : Fin n)
    (hj : j ∉ Finset.univ.image f) : Fin (k + 1) ↪ Fin n :=
  ⟨fun t => if h : t.val < k then f ⟨t.val, h⟩ else j, fun t₁ t₂ hEq => by
    dsimp only at hEq
    by_cases h1 : t₁.val < k <;> by_cases h2 : t₂.val < k
    · simp only [h1, h2, ↓reduceDIte] at hEq
      have hsub := (EmbeddingLike.apply_eq_iff_eq f).1 hEq
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hsub)
    · simp only [h1, h2, ↓reduceDIte] at hEq
      exfalso
      exact hj (mem_image.2 ⟨⟨t₁.val, h1⟩, mem_univ _, hEq⟩)
    · simp only [h1, h2, ↓reduceDIte] at hEq
      exfalso
      exact hj (mem_image.2 ⟨⟨t₂.val, h2⟩, mem_univ _, hEq.symm⟩)
    · ext
      have h1' : t₁.val = k := by omega
      have h2' : t₂.val = k := by omega
      exact h1'.trans h2'.symm⟩

private abbrev embedSuccRestrict {k n : ℕ} (g : Fin (k + 1) ↪ Fin n) : Fin k ↪ Fin n :=
  ⟨fun i => g i.castSucc, g.injective.comp (Fin.castSucc_injective k)⟩

private theorem embedSuccToFun_last_notMem {k n : ℕ} (g : Fin (k + 1) ↪ Fin n) :
    g (Fin.last k) ∉ Finset.univ.image (embedSuccRestrict g) := by
  intro h
  rw [mem_image] at h
  obtain ⟨i, _, hi⟩ := h
  exact Fin.castSucc_ne_last i ((EmbeddingLike.apply_eq_iff_eq g).1 hi)

private abbrev embedSuccToFun (k n : ℕ) (g : Fin (k + 1) ↪ Fin n) :
    Σ f : Fin k ↪ Fin n, {j : Fin n // j ∉ Finset.univ.image f} :=
  ⟨embedSuccRestrict g, ⟨g (Fin.last k), embedSuccToFun_last_notMem g⟩⟩

private theorem embedSuccEquiv_left_inv (k n : ℕ) (g : Fin (k + 1) ↪ Fin n) :
    embedSuccInv (embedSuccToFun k n g).1 (embedSuccToFun k n g).2.val
      (embedSuccToFun k n g).2.property = g := by
  refine Function.Embedding.ext fun t => ?_
  change (if h : t.val < k then g ((⟨t.val, h⟩ : Fin k).castSucc) else g (Fin.last k)) = g t
  split_ifs with ht
  · rfl
  · have htk : t.val = k := by omega
    have hlast : t = Fin.last k := Fin.ext htk
    rw [hlast]

private theorem embedSuccEquiv_right_inv (k n : ℕ)
    (p : Σ f : Fin k ↪ Fin n, {j : Fin n // j ∉ Finset.univ.image f}) :
    embedSuccToFun k n (embedSuccInv p.1 p.2.val p.2.property) = p := by
  rcases p with ⟨f, ⟨j, hj⟩⟩
  have hfst : embedSuccRestrict (embedSuccInv f j hj) = f :=
    Function.Embedding.ext fun x => by
      change (if h : (x.castSucc : Fin (k + 1)).val < k then f ⟨_, h⟩ else j) = f x
      simp
  have hsnd : (embedSuccInv f j hj) (Fin.last k) = j := by
    change (if h : (Fin.last k : Fin (k + 1)).val < k then f ⟨_, h⟩ else j) = j
    simp
  refine Sigma.ext hfst ?_
  refine (Subtype.heq_iff_coe_eq (fun a => ?_)).2 hsnd
  dsimp only
  rw [hfst]

private def embedSuccEquiv (k n : ℕ) :
    (Fin (k + 1) ↪ Fin n) ≃
      Σ f : Fin k ↪ Fin n, {j : Fin n // j ∉ Finset.univ.image f} where
  toFun := embedSuccToFun k n
  invFun p := embedSuccInv p.1 p.2.val p.2.property
  left_inv := embedSuccEquiv_left_inv k n
  right_inv := embedSuccEquiv_right_inv k n

private def phpPair {m n k : ℕ} (hm : n < m) (hk : k ≤ n) (i : Fin k) (f : Fin k ↪ Fin n) :
    Fin m × Fin n :=
  (⟨i.val, Nat.lt_of_lt_of_le i.isLt (hk.trans hm.le)⟩, f i)

private def phpPos {m n k : ℕ} (hm : n < m) (hk : k ≤ n) (f : Fin k ↪ Fin n) :
    Finset (Fin m × Fin n) :=
  Finset.univ.image fun i : Fin k => phpPair hm hk i f

private noncomputable def phpLayer {m n : ℕ} (hm : n < m) (k : ℕ) :
    MvPolynomial (Fin m × Fin n) R :=
  if hk : k ≤ n then ∑ f : Fin k ↪ Fin n, juntaPoly (phpPos hm hk f) ∅ else 0

private theorem php_decomp_hole_cancel [LinearOrder R] [IsStrictOrderedRing R] {m n k : ℕ}
    (hm : n < m) (hk : k ≤ n) (f : Fin k ↪ Fin n) (i : Fin k) :
    let pk : Fin m := ⟨k, Nat.lt_of_le_of_lt hk hm⟩
    Decomp (R := R) (CNF.pigeonhole m n) (n + 1)
      (-(juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, f i))) := by
  intro pk
  have hi_lt : i.val < k := i.isLt
  have hii' : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (hk.trans hm.le)⟩ : Fin m) ≠ pk := fun hEq => by
    have hval := congrArg Fin.val hEq
    dsimp only [pk] at hval
    omega
  have hmem_pair : phpPair hm hk i f ∈ phpPos hm hk f := mem_image_of_mem _ (mem_univ i)
  let S_rem := (phpPos hm hk f).erase (phpPair hm hk i f)
  let Q : MvPolynomial (Fin m × Fin n) R := ∏ x ∈ S_rem, X x
  have hprod_split : juntaPoly (R := R) (phpPos hm hk f) ∅ = Q * X (phpPair hm hk i f) := by
    rw [juntaPoly_def, prod_empty, mul_one]
    exact (prod_erase_mul _ _ hmem_pair).symm
  have hid : -(juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, f i)) =
      Q * (X (phpPair hm hk i f) ^ 2 - X (phpPair hm hk i f)) +
        juntaPoly (phpPos hm hk f) ∅ *
          (CNF.holeClause (⟨i.val, Nat.lt_of_lt_of_le i.isLt (hk.trans hm.le)⟩) pk
            (f i)).toIneq.toPoly := by
    rw [SOS.Psatz.toPoly_toIneq_holeClause (m := m) hii', hprod_split]
    change -(Q * X (phpPair hm hk i f) * X (pk, f i)) =
      Q * (X (phpPair hm hk i f) ^ 2 - X (phpPair hm hk i f)) +
        Q * X (phpPair hm hk i f) * (1 - X (phpPair hm hk i f) - X (pk, f i))
    ring
  have hcard : #(phpPos hm hk f) ≤ k := card_image_le.trans (by simp)
  have hQ_deg : Q.totalDegree ≤ k - 1 := by
    have h2 : #S_rem = #(phpPos hm hk f) - 1 := card_erase_of_mem hmem_pair
    total_degree
  have heq_deg : (Q * (X (phpPair hm hk i f) ^ 2 - X (phpPair hm hk i f))).totalDegree ≤ n + 1 := by
    total_degree
  have hterm_deg : #(phpPos hm hk f) + #(∅ : Finset (Fin m × Fin n)) +
      ((CNF.holeClause (⟨i.val, Nat.lt_of_lt_of_le i.isLt (hk.trans hm.le)⟩) pk
        (f i)).toIneq.toPoly : MvPolynomial (Fin m × Fin n) R).totalDegree ≤ n + 1 := by
    have h1 := Ineq.totalDegree_toPoly_le (R := R)
      (CNF.holeClause (⟨i.val, Nat.lt_of_lt_of_le i.isLt (hk.trans hm.le)⟩) pk (f i)).toIneq
    simp only [card_empty, add_zero]
    omega
  rw [hid]
  refine decomp_add (decomp_eqTerm Q (phpPair hm hk i f) heq_deg) ?_
  let tH : Term (Fin m × Fin n) R :=
    ⟨phpPos hm hk f, ∅, disjoint_empty_right _,
      some (CNF.holeClause (⟨i.val, Nat.lt_of_lt_of_le i.isLt (hk.trans hm.le)⟩) pk
        (f i)).toIneq.toPoly, 1⟩
  refine ⟨[], [tH], by simp, fun t' ht' => ?_, ?_⟩
  · simp only [List.mem_singleton] at ht'
    subst ht'
    refine ⟨fun g hg => ?_, by simp [tH, zero_le_one], hterm_deg⟩
    dsimp only [tH] at hg
    rw [Option.mem_def] at hg
    injection hg with hEq
    rw [← hEq, SOS.Psatz.toPoly_toIneq_holeClause (m := m) hii']
    exact SOS.Psatz.holePoly_mem_cnfIneqs (R := R) hii' (f i)
  · simp [tH, Term.toPoly_def]

private theorem php_decomp_per_emb [LinearOrder R] [IsStrictOrderedRing R] {m n k : ℕ}
    (hm : n < m) (hk : k ≤ n) (f : Fin k ↪ Fin n) :
    let pk : Fin m := ⟨k, Nat.lt_of_le_of_lt hk hm⟩
    Decomp (R := R) (CNF.pigeonhole m n) (n + 1)
      ((∑ j ∈ Finset.univ \ Finset.univ.image f,
          juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, j)) -
        juntaPoly (R := R) (phpPos hm hk f) ∅) := by
  intro pk
  have hpig_deg : #(phpPos hm hk f) + #(∅ : Finset (Fin m × Fin n)) +
      ((CNF.pigeonClause n pk).toIneq.toPoly : MvPolynomial (Fin m × Fin n) R).totalDegree ≤
      n + 1 := by
    have hcard : #(phpPos hm hk f) ≤ k := card_image_le.trans (by simp)
    have h1 := Ineq.totalDegree_toPoly_le (R := R) (CNF.pigeonClause n pk).toIneq
    simp only [card_empty, add_zero]
    omega
  let tPig : Term (Fin m × Fin n) R :=
    ⟨phpPos hm hk f, ∅, disjoint_empty_right _, some (CNF.pigeonClause n pk).toIneq.toPoly, 1⟩
  have hdPig : Decomp (R := R) (CNF.pigeonhole m n) (n + 1)
      (juntaPoly (R := R) (phpPos hm hk f) ∅ * (∑ j : Fin n, X (pk, j) - 1)) := by
    refine ⟨[], [tPig], by simp, fun t' ht' => ?_, ?_⟩
    · simp only [List.mem_singleton] at ht'
      subst ht'
      refine ⟨fun g hg => ?_, by simp [tPig, zero_le_one], hpig_deg⟩
      dsimp only [tPig] at hg
      rw [Option.mem_def] at hg
      injection hg with hEq
      rw [← hEq]
      exact SOS.Psatz.toPoly_mem_cnfIneqs (CNF.mem_pigeonhole.2 (Or.inl ⟨pk, rfl⟩))
    · simp [tPig, Term.toPoly_def, SOS.Psatz.toPoly_toIneq_pigeonClause (m := m)]
  have hid_f : (∑ j ∈ Finset.univ \ Finset.univ.image f,
        juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, j)) -
      juntaPoly (R := R) (phpPos hm hk f) ∅ =
      juntaPoly (R := R) (phpPos hm hk f) ∅ * (∑ j : Fin n, X (pk, j) - 1) +
        ∑ i : Fin k, -(juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, f i)) := by
    have himg : (∑ i : Fin k, juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, f i)) =
        ∑ j ∈ Finset.univ.image f, juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, j) := by
      rw [sum_image]
      intro a _ b _ hEq
      exact f.injective hEq
    rw [sum_neg_distrib, himg, mul_sub, mul_sum, mul_one]
    have hsplit : (∑ j : Fin n, juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, j)) =
        (∑ j ∈ Finset.univ.image f, juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, j)) +
          (∑ j ∈ Finset.univ \ Finset.univ.image f,
            juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, j)) := by
      rw [← sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (subset_univ _)]
    linear_combination -hsplit
  rw [hid_f]
  exact decomp_add hdPig (decomp_sum univ _ fun i _ => php_decomp_hole_cancel hm hk f i)

private theorem phpLayer_succ_eq {m n k : ℕ} (hm : n < m) (hk : k ≤ n) :
    let pk : Fin m := ⟨k, Nat.lt_of_le_of_lt hk hm⟩
    phpLayer (R := R) hm (k + 1) = ∑ f : Fin k ↪ Fin n,
      ∑ j ∈ Finset.univ \ Finset.univ.image f,
        juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, j) := by
  intro pk
  by_cases hk1 : k + 1 ≤ n
  · simp only [phpLayer, hk1, ↓reduceDIte]
    rw [Fintype.sum_equiv (embedSuccEquiv k n)
        (fun g => juntaPoly (R := R) (phpPos hm hk1 g) ∅)
        (fun p => juntaPoly (R := R) (phpPos hm hk p.1) ∅ * X (pk, p.2.val)) ?_]
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_subtype (Finset.univ \ Finset.univ.image f)
        (p := fun j => j ∉ Finset.univ.image f) (by simp)]
    · intro g
      let p := embedSuccEquiv k n g
      have hpos_eq : phpPos hm hk1 g = insert (pk, p.2.val) (phpPos hm hk p.1) := by
        ext x
        simp only [phpPos, mem_insert, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          by_cases hik : i.val < k
          · right
            refine ⟨⟨i.val, hik⟩, Prod.ext (Fin.ext rfl) (congrArg g (Fin.ext rfl)).symm⟩
          · left
            have hi_lt : i.val < k + 1 := i.isLt
            have hi_last : i = Fin.last k := by
              apply Fin.ext
              rw [Fin.val_last]
              omega
            subst hi_last
            exact Prod.ext (Fin.ext rfl) rfl
        · rintro (rfl | ⟨i, rfl⟩)
          · exact ⟨Fin.last k, Prod.ext (Fin.ext rfl) rfl⟩
          · exact ⟨i.castSucc, Prod.ext (Fin.ext rfl) rfl⟩
      have hnot_mem : (pk, p.2.val) ∉ phpPos hm hk p.1 := by
        intro hmem
        obtain ⟨i, _, hEq⟩ := mem_image.1 hmem
        have hi_lt : i.val < k := i.isLt
        have hval := congrArg (fun q : Fin m × Fin n => q.1.val) hEq
        simp [phpPair, pk] at hval
        omega
      rw [juntaPoly_def, prod_empty, mul_one, hpos_eq, prod_insert hnot_mem,
        juntaPoly_def, prod_empty, mul_one, mul_comm]
  · have hk_eq : k = n := by omega
    have hnot : ¬ (k + 1 ≤ n) := by omega
    simp only [phpLayer, hnot, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun f _ => ?_
    have himg_eq : Finset.univ.image f = Finset.univ := by
      rw [eq_univ_iff_forall]
      intro j
      have hcard : #(Finset.univ.image f) = n := by
        rw [card_image_of_injective _ f.injective, card_univ, Fintype.card_fin, hk_eq]
      have hsub : Finset.univ.image f ⊆ Finset.univ := subset_univ _
      have huniv_card : #(Finset.univ : Finset (Fin n)) = n := by simp
      rw [eq_of_subset_of_card_le hsub (by rw [huniv_card, hcard])]
      exact mem_univ j
    simp [himg_eq]

/-- **Matching Sherali–Adams upper bound for pigeonhole**: `PHP^m_n` (`n < m`) admits a
static Sherali–Adams refutation of degree `n + 1` over every strictly ordered commutative ring. -/
theorem refutableInDegree_add_one_pigeonhole [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} (hm : n < m) :
    RefutableInDegree (cnfIneqs (CNF.pigeonhole m n)) (booleanAxioms (Fin m × Fin n) R)
      (n + 1) := by
  classical
  have hM0 : phpLayer (R := R) hm 0 = 1 := by
    have h0n : 0 ≤ n := Nat.zero_le n
    simp only [phpLayer, h0n, ↓reduceDIte]
    have huniq : Unique (Fin 0 ↪ Fin n) :=
      ⟨⟨Function.Embedding.ofIsEmpty⟩, fun f => Function.Embedding.ext fun i => Fin.elim0 i⟩
    rw [Fintype.sum_unique]
    simp [phpPos, juntaPoly_def]
  have hM_succ : phpLayer (R := R) hm (n + 1) = 0 := by
    have hnot : ¬ (n + 1 ≤ n) := by omega
    simp [phpLayer, hnot]
  have hstep : ∀ k ∈ Finset.range (n + 1),
      Decomp (R := R) (CNF.pigeonhole m n) (n + 1)
        (phpLayer hm (k + 1) - phpLayer hm k) := by
    intro k hk_range
    have hk : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk_range)
    have hM_k : phpLayer (R := R) hm k = ∑ f : Fin k ↪ Fin n, juntaPoly (phpPos hm hk f) ∅ := by
      simp [phpLayer, hk]
    rw [phpLayer_succ_eq hm hk, hM_k, ← sum_sub_distrib]
    exact decomp_sum univ _ fun f _ => php_decomp_per_emb hm hk f
  have htel := decomp_sum (Finset.range (n + 1))
    (fun k => phpLayer (R := R) hm (k + 1) - phpLayer hm k) hstep
  rw [Finset.sum_range_sub (fun k => phpLayer (R := R) hm k) (n + 1), hM_succ, hM0,
    zero_sub] at htel
  exact decomp_of_neg_one htel

/-- **Degree-`2` Positivstellensatz vs. `n`-degree Sherali–Adams separation**: on `PHP^{n+1}_n`
over every strictly ordered commutative ring (`ℤ` included), Positivstellensatz refutes in
degree `2` while every static Sherali–Adams refutation requires degree at least `n` (and `n + 1`
suffices). -/
theorem separation_sos_two_vs_sheraliAdams_pigeonhole [LinearOrder R] [IsStrictOrderedRing R]
    (n : ℕ) :
    SOS.Psatz.RefutableInDegree (cnfIneqs (CNF.pigeonhole (n + 1) n))
        (booleanAxioms (Fin (n + 1) × Fin n) R) 2 ∧
      (∀ d : ℕ,
        SheraliAdams.RefutableInDegree (cnfIneqs (CNF.pigeonhole (n + 1) n))
          (booleanAxioms (Fin (n + 1) × Fin n) R) d → n ≤ d) ∧
      SheraliAdams.RefutableInDegree (cnfIneqs (CNF.pigeonhole (n + 1) n))
        (booleanAxioms (Fin (n + 1) × Fin n) R) (n + 1) :=
  ⟨SOS.Psatz.refutableInDegree_two_pigeonhole (Nat.lt_succ_self n),
    fun _ h => le_of_refutableInDegree_pigeonhole h,
    refutableInDegree_add_one_pigeonhole (Nat.lt_succ_self n)⟩

end PigeonholeUpperBoundAndSeparation

end SheraliAdams

/-! ### 5. Expander Tseitin `Ω(n)` degree lower bound -/

section TseitinLowerBound

open Finset

namespace SheraliAdams

open SOS.Psatz

/-- **Linear Sherali–Adams degree lower bound for Tseitin CNF formulas**: on a connected
multigraph with at least two vertices and maximum non-loop vertex degree `K`, every static
Sherali–Adams refutation over a strictly ordered commutative ring of `CNF.tseitinFormula ends χ`
has degree `d` satisfying `Multigraph.minBalancedCut ends ≤ 2 * K * d`. -/
theorem minBalancedCut_le_of_tseitinFormula
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hV : 2 ≤ Fintype.card V) {K : ℕ}
    (hdeg : ∀ v, #(Multigraph.incidence ends v) ≤ K) {χ : V → Bool}
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {d : ℕ}
    (h : RefutableInDegree (cnfIneqs (CNF.tseitinFormula ends χ)) (booleanAxioms E R) d) :
    Multigraph.minBalancedCut ends ≤ 2 * K * d :=
  SOS.Psatz.minBalancedCut_le_of_tseitinFormula hG hV hdeg
    (SOS.Psatz.RefutableInDegree.of_sheraliAdams_cnf h)

/-- **Linear Sherali–Adams degree lower bound on constant-degree expanders**: for every `n ≥ 2`
there is an unsatisfiable CNF formula on at most `120 n` variables with at most `2 ^ 120 · n`
clauses of width at most `120` whose static Sherali–Adams refutations over every strictly ordered
commutative ring (`ℤ` included) require degree at least `n / 4320000` (`n ≤ 4320000 * d`). -/
theorem exists_forall_refutableInDegree_tseitin_le :
    ∀ n ≥ 2, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
      ∀ (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (d : ℕ),
        RefutableInDegree (cnfIneqs φ) (booleanAxioms (Fin m) R) d →
          n ≤ 4320000 * d := by
  intro n hn
  obtain ⟨m, hm, ends, χ, hdeg, hG, he, hlen, -, hw, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n hn
  refine ⟨m, hm, CNF.tseitinFormula ends χ, hlen, hw, hunsat, fun R _ _ _ d hd => ?_⟩
  have hcut := minBalancedCut_le_of_tseitinFormula hG (by simpa using hn) hdeg hd
  have hmul : (n : ℕ∞) ≤ 18000 * (2 * 120 * (d : ℕ∞)) :=
    he.trans (mul_le_mul_right hcut 18000)
  have hnat : n ≤ 18000 * (2 * 120 * d) := by exact_mod_cast hmul
  omega

end SheraliAdams

end TseitinLowerBound

end Cslib.Logic.PL

