/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Parity
public import CslibFrontier.Logics.Propositional.ParitySystem.Tseitin
public import CslibFrontier.Logics.Propositional.Tseitin
import CslibFrontier.Foundations.Data.Finset.SymmDiff
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grigoriev's sum-of-squares degree lower bound for Tseitin parity systems and CNF formulas

Let `ends : E → Sym2 V` be a connected multigraph with expansion `e(G)`
(`Cslib.Multigraph.minBalancedCut`): the least number of edges leaving a set of between a third and
two thirds of the vertices. Every equation obtained by summing vertex equations of a Tseitin parity
system is the equation of the edge cut of the set `U` of summed vertices, with right-hand side the
total charge of `U`. Below width `e(G)`, the dichotomy
`Cslib.Multigraph.three_mul_card_lt_of_card_edgeCut_lt` keeps `U` smaller than a third of the
vertices along every width-`d` derivation, so `0 = 1`, the equation of the cut of the set of all
vertices, is never reached (`Cslib.Logic.PL.ParitySystem.not_derives_tseitin_empty_true`). This is
the argument of [Ben-Sasson and Wigderson][BenSassonWigderson2001] for resolution width, run on
parity equations.

With Schoenebeck's lemma (`Cslib.Logic.PL.ParitySystem.not_sos_refutableInDegree_toPolys`) it gives
**Grigoriev's theorem**: the `±1` encoding of a Tseitin parity system on a connected multigraph has
no sum-of-squares refutation of degree less than `e(G)`
(`Cslib.Logic.PL.Tseitin.minBalancedCut_le_of_sos_refutableInDegree`), over every strictly ordered
commutative ring. Lifting this `±1` bound via the division-free scaled substitution
`X e ↦ (1 - X e) / 2` yields the `0/1` Positivstellensatz degree lower bound
`Cslib.Logic.PL.SOS.Psatz.minBalancedCut_le_of_tseitinFormula` (`e(G) ≤ 2 K d` for maximum
non-loop degree `K`) over every strictly ordered commutative ring, `ℤ` included. Linear degree
lower bounds of this kind for Positivstellensatz refutations of parity systems are due to
[Grigoriev][Grigoriev2001] (whose text was not consulted for this file).
[Barak and Steurer, lecture "Higher-degree integrality gaps", Lemma 24][BarakSteurer2016] state the
Tseitin case for a `(1 + ε)`-vertex-expanding `d`-regular graph on `n` vertices, all charges `1`
and the `0/1` encoding, with a pseudo-distribution of degree `n / 4`. The statement here instead
measures expansion by `e(G)`, allows any multigraph and any charges, and treats both the `±1`
parity encoding and the `0/1` CNF encoding. The proof follows the pseudo-expectation of
[Schoenebeck, Lemma 13][Schoenebeck2008], as presented for random `3`-XOR in
[Barak and Steurer, lecture "Higher-degree integrality gaps", Theorem 2 and
Lemma 7][BarakSteurer2016]; random `3`-XOR itself is not treated.

## Main results

* `Cslib.Logic.PL.ParitySystem.not_derives_tseitin_empty_true`: on a connected multigraph,
  width-`d` derivations from a Tseitin parity system do not reach `0 = 1` when `d < e(G)`.
* `Cslib.Logic.PL.Tseitin.not_sos_refutableInDegree_of_lt_minBalancedCut`,
  `Cslib.Logic.PL.Tseitin.minBalancedCut_le_of_sos_refutableInDegree`: **Grigoriev's theorem**,
  sum-of-squares refutations of `±1` Tseitin parity systems have degree at least `e(G)`.
* `Cslib.Logic.PL.SOS.Psatz.minBalancedCut_le_of_tseitinFormula`: linear `0/1` Positivstellensatz
  degree lower bound `e(G) ≤ 2 K d` for `CNF.tseitinFormula` over any strictly ordered commutative
  ring.

## References

* [D. Grigoriev, *Linear lower bound on degrees of Positivstellensatz calculus proofs for the
  parity*][Grigoriev2001]
* [G. Schoenebeck, *Linear level Lasserre lower bounds for certain k-CSPs*][Schoenebeck2008]
* [B. Barak, D. Steurer, *Proofs, beliefs, and algorithms through the lens of sum-of-squares*,
  lecture notes][BarakSteurer2016]
* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
-/

public section

namespace Cslib.Logic.PL

open Finset
open scoped symmDiff

namespace ParitySystem

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {ends : E → Sym2 V} {χ : V → Bool}

/-- Below width `e(G)`, every equation derived from a Tseitin parity system is the equation of the
edge cut of a set `U` of fewer than a third of the vertices, with right-hand side the total charge
of `U`. -/
private theorem exists_of_derives (hV : 2 ≤ Fintype.card V) {d : ℕ}
    (hd : (d : ℕ∞) < Multigraph.minBalancedCut ends) {T : Finset E}
    {c : Bool} (h : (tseitin ends χ).Derives d T c) :
    ∃ U, Multigraph.edgeCut ends U = T ∧ parityOn U χ = c ∧ 3 * #U < Fintype.card V := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  induction h with
  | empty => exact ⟨∅, Multigraph.edgeCut_empty ends, parityOn_empty χ, by simp; omega⟩
  | mem he hS =>
    obtain ⟨v, hv⟩ := mem_tseitin.1 he
    obtain ⟨rfl, rfl⟩ := ParityEquation.mk.inj hv
    refine ⟨{v}, Multigraph.edgeCut_singleton ends v, parityOn_singleton v χ,
      Multigraph.three_mul_card_lt_of_card_edgeCut_lt (ends := ends) ?_ ?_⟩
    · rw [Multigraph.edgeCut_singleton]
      exact (Nat.cast_le.2 hS).trans_lt hd
    · rw [Finset.card_singleton]
      omega
  | symmDiff _ _ hST ih₁ ih₂ =>
    obtain ⟨U₁, rfl, rfl, h₁⟩ := ih₁
    obtain ⟨U₂, rfl, rfl, h₂⟩ := ih₂
    refine ⟨U₁ ∆ U₂, Multigraph.edgeCut_symmDiff ends U₁ U₂, parityOn_symmDiff U₁ U₂ χ,
      Multigraph.three_mul_card_lt_of_card_edgeCut_lt (ends := ends)
        (by rw [Multigraph.edgeCut_symmDiff]; exact (Nat.cast_le.2 hST).trans_lt hd) ?_⟩
    have := card_symmDiff_le U₁ U₂
    omega

/-- **Width-`d` derivations from Tseitin parity systems do not reach `0 = 1` below `e(G)`**: on a
connected multigraph with at least two vertices, if `d < e(G)` then `0 = 1` is not derivable in
width `d` from the Tseitin parity system, whatever the charges. -/
theorem not_derives_tseitin_empty_true (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hV : 2 ≤ Fintype.card V) {d : ℕ} (hd : (d : ℕ∞) < Multigraph.minBalancedCut ends) :
    ¬ (tseitin ends χ).Derives d ∅ true := by
  intro h
  obtain ⟨U, hU, hc, hcard⟩ := exists_of_derives hV hd h
  rcases Multigraph.eq_empty_or_eq_univ_of_edgeCut_eq_empty hG hU with rfl | rfl
  · exact Bool.false_ne_true (parityOn_empty χ ▸ hc)
  · rw [card_univ] at hcard
    omega

end ParitySystem

namespace Tseitin

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {ends : E → Sym2 V} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Grigoriev's theorem** [Grigoriev][Grigoriev2001] (compare [Barak and Steurer, lecture
"Higher-degree integrality gaps", Lemma 24][BarakSteurer2016]), through Schoenebeck's
pseudo-expectation [Schoenebeck, Lemma 13][Schoenebeck2008]: over a strictly ordered commutative
ring, the `±1` encoding of a Tseitin parity system on a connected multigraph with at least two
vertices, with any charges, has no sum-of-squares refutation of degree less than `e(G)`. -/
theorem not_sos_refutableInDegree_of_lt_minBalancedCut
    (hG : (Multigraph.toSimpleGraph ends).Connected) (hV : 2 ≤ Fintype.card V) (χ : V → Bool)
    {d : ℕ} (hd : (d : ℕ∞) < Multigraph.minBalancedCut ends) :
    ¬ SOS.RefutableInDegree ((ParitySystem.tseitin ends χ).toPolys R) d := by
  classical
  exact ParitySystem.not_sos_refutableInDegree_toPolys
    (ParitySystem.not_derives_tseitin_empty_true hG hV hd)

/-- **Grigoriev's theorem**, in the form `e(G) ≤ d`: a sum-of-squares refutation of degree at most
`d` of the `±1` encoding of a Tseitin parity system on a connected multigraph with at least two
vertices has `e(G) ≤ d`. -/
theorem minBalancedCut_le_of_sos_refutableInDegree
    (hG : (Multigraph.toSimpleGraph ends).Connected) (hV : 2 ≤ Fintype.card V) {χ : V → Bool}
    {d : ℕ} (h : SOS.RefutableInDegree ((ParitySystem.tseitin ends χ).toPolys R) d) :
    Multigraph.minBalancedCut ends ≤ d :=
  not_lt.1 fun hd => not_sos_refutableInDegree_of_lt_minBalancedCut hG hV χ hd h

end Tseitin

/-! ### `0/1` Positivstellensatz degree lower bound for Tseitin CNF formulas -/

section PsatzTseitinLowerBound

open MvPolynomial CNF Multigraph

private noncomputable def scaleSubst {σ R : Type*} [CommRing R] (D : ℕ) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  letI := Classical.decEq σ
  (basisMonomials σ R).constr R fun α =>
    C ((2 : R) ^ (D - α.degree)) * α.prod fun e k => (1 - X e) ^ k

section ScaleSubst

variable {σ R : Type*} [CommRing R]

private theorem scaleSubst_monomial (D : ℕ) (α : σ →₀ ℕ) (c : R) :
    scaleSubst D (monomial α c) =
      C (c * (2 : R) ^ (D - α.degree)) * α.prod fun e k => (1 - X e) ^ k := by
  classical
  rw [show monomial α c = c • basisMonomials σ R α by simp [smul_monomial],
    map_smul, scaleSubst, Module.Basis.constr_basis, smul_eq_C_mul, ← mul_assoc, ← C_mul]

private theorem scaleSubst_C (D : ℕ) (c : R) :
    scaleSubst D (C c : MvPolynomial σ R) = C (c * (2 : R) ^ D) := by
  rw [← monomial_zero', scaleSubst_monomial, map_zero, Nat.sub_zero,
    Finsupp.prod_zero_index, mul_one]
  rfl

private theorem scaleSubst_one (D : ℕ) :
    scaleSubst D (1 : MvPolynomial σ R) = C ((2 : R) ^ D) := by
  rw [← C_1, scaleSubst_C, one_mul]

private theorem scaleSubst_X {D : ℕ} (_hD : 1 ≤ D) (v : σ) :
    scaleSubst D (X v : MvPolynomial σ R) = C ((2 : R) ^ (D - 1)) * (1 - X v) := by
  have hdeg : (Finsupp.single v 1 : σ →₀ ℕ).degree = 1 := by
    rw [Finsupp.degree_apply]
    simp
  have hsingle : ((Finsupp.single v 1).prod fun e k => (1 - X e : MvPolynomial σ R) ^ k) =
      1 - X v := by
    rw [Finsupp.prod, Finsupp.support_single v Nat.one_ne_zero, Finset.prod_singleton,
      Finsupp.single_eq_same, pow_one]
  conv_lhs => rw [← pow_one (X v), X_pow_eq_monomial]
  rw [scaleSubst_monomial, hdeg, one_mul, hsingle]

private theorem scaleSubst_one_sub_X {D : ℕ} (hD : 1 ≤ D) (v : σ) :
    scaleSubst D (1 - X v : MvPolynomial σ R) = C ((2 : R) ^ (D - 1)) * (1 + X v) := by
  have hpow : (C ((2 : R) ^ D) : MvPolynomial σ R) = C ((2 : R) ^ (D - 1)) * 2 := by
    rw [← map_ofNat C 2, ← C_mul, ← pow_succ, Nat.sub_add_cancel hD]
  rw [map_sub, scaleSubst_one, scaleSubst_X hD v, hpow]
  ring

private theorem scaleSubst_totalDegree_le (D : ℕ) (p : MvPolynomial σ R) :
    (scaleSubst D p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  total_degree [scaleSubst_monomial, Finsupp.prod]

private theorem scaleSubst_shift {D k : ℕ} {p : MvPolynomial σ R} (hp : p.totalDegree ≤ D) :
    scaleSubst (D + k) p = C ((2 : R) ^ k) * scaleSubst D p := by
  conv_lhs => rw [p.as_sum, map_sum]
  conv_rhs => rw [p.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α.degree ≤ D := (le_totalDegree hα).trans hp
  have hsub : D + k - α.degree = k + (D - α.degree) := by omega
  rw [scaleSubst_monomial, scaleSubst_monomial, hsub, pow_add, ← mul_assoc (p.coeff α),
    mul_comm (p.coeff α) ((2 : R) ^ k), mul_assoc ((2 : R) ^ k), C_mul, mul_assoc]

private theorem scaleSubst_mul {d₁ d₂ : ℕ} {p q : MvPolynomial σ R}
    (hp : p.totalDegree ≤ d₁) (hq : q.totalDegree ≤ d₂) :
    scaleSubst (d₁ + d₂) (p * q) = scaleSubst d₁ p * scaleSubst d₂ q := by
  conv_lhs =>
    rw [p.as_sum, q.as_sum, sum_mul_sum]
    simp only [map_sum]
  conv_rhs => rw [p.as_sum, q.as_sum, map_sum, map_sum, sum_mul_sum]
  refine Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => ?_
  have ha : α.degree ≤ d₁ := (le_totalDegree hα).trans hp
  have hb : β.degree ≤ d₂ := (le_totalDegree hβ).trans hq
  have hdeg : (α + β).degree = α.degree + β.degree := map_add Finsupp.degree α β
  have hsub : d₁ + d₂ - (α + β).degree = (d₁ - α.degree) + (d₂ - β.degree) := by omega
  have hprod : (α + β).prod (fun e k => (1 - X e : MvPolynomial σ R) ^ k) =
      (α.prod fun e k => (1 - X e) ^ k) * (β.prod fun e k => (1 - X e) ^ k) :=
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
  rw [monomial_mul_monomial, scaleSubst_monomial, scaleSubst_monomial, scaleSubst_monomial,
    hsub, hprod, pow_add]
  simp only [C_mul]
  ring

private theorem scaleSubst_finsetProd_one (S : Finset (MvPolynomial σ R))
    (hS : ∀ f ∈ S, f.totalDegree ≤ 1) :
    scaleSubst (#S) (∏ f ∈ S, f) = ∏ f ∈ S, scaleSubst 1 f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [scaleSubst_one]
  | insert a t ha ih =>
    have hdeg_prod : (∏ f ∈ t, f).totalDegree ≤ #t := by
      total_degree [fun f (hf : f ∈ t) => hS f (mem_insert_of_mem hf)]
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Nat.add_comm #t 1, scaleSubst_mul (hS a (mem_insert_self a t)) hdeg_prod,
      ih fun f hf => hS f (mem_insert_of_mem hf)]

private theorem scaleSubst_boolAxiom (v : σ) :
    scaleSubst 2 (X v ^ 2 - X v : MvPolynomial σ R) = X v ^ 2 - 1 := by
  have hdeg : (Finsupp.single v 2 : σ →₀ ℕ).degree = 2 := by
    rw [Finsupp.degree_apply]
    simp
  have hsingle : ((Finsupp.single v 2).prod fun e k => (1 - X e : MvPolynomial σ R) ^ k) =
      (1 - X v) ^ 2 := by
    rw [Finsupp.prod, Finsupp.support_single v (by decide), Finset.prod_singleton,
      Finsupp.single_eq_same]
  conv_lhs =>
    rw [map_sub, X_pow_eq_monomial, scaleSubst_monomial,
      scaleSubst_X (R := R) (D := 2) (by omega) v, hdeg, Nat.sub_self, pow_zero, one_mul,
      C_1, one_mul, hsingle]
  simp only [Nat.reduceSub, pow_one, map_ofNat]
  ring

end ScaleSubst

section EqIdealAndSOS

variable {σ R : Type*} [CommRing R]

private def EqIdealDeg (F : List (MvPolynomial σ R)) (d : ℕ) (p : MvPolynomial σ R) : Prop :=
  ∃ eqs : List (MvPolynomial σ R × MvPolynomial σ R),
    (∀ e ∈ eqs, e.2 ∈ F ∧ (e.1 * e.2).totalDegree ≤ d) ∧
    (eqs.map fun e => e.1 * e.2).sum = p

private theorem eqIdealDeg_zero (F : List (MvPolynomial σ R)) (d : ℕ) :
    EqIdealDeg F d 0 :=
  ⟨[], by simp, by simp⟩

private theorem eqIdealDeg_of_mem {F : List (MvPolynomial σ R)} {d : ℕ}
    (h f : MvPolynomial σ R) (hf : f ∈ F) (hd : (h * f).totalDegree ≤ d) :
    EqIdealDeg F d (h * f) :=
  ⟨[(h, f)], by simp [hf, hd], by simp⟩

private theorem eqIdealDeg_mono {F : List (MvPolynomial σ R)} {d₁ d₂ : ℕ}
    {p : MvPolynomial σ R} (hle : d₁ ≤ d₂) (hp : EqIdealDeg F d₁ p) :
    EqIdealDeg F d₂ p :=
  let ⟨eqs, he, hsum⟩ := hp
  ⟨eqs, fun e heq => ⟨(he e heq).1, (he e heq).2.trans hle⟩, hsum⟩

private theorem eqIdealDeg_add {F : List (MvPolynomial σ R)} {d : ℕ}
    {p q : MvPolynomial σ R} (hp : EqIdealDeg F d p) (hq : EqIdealDeg F d q) :
    EqIdealDeg F d (p + q) := by
  obtain ⟨e₁, he₁, hs₁⟩ := hp
  obtain ⟨e₂, he₂, hs₂⟩ := hq
  refine ⟨e₁ ++ e₂, fun e he => ?_, ?_⟩
  · rcases List.mem_append.1 he with h | h
    exacts [he₁ e h, he₂ e h]
  · simp [hs₁, hs₂]

private theorem sum_map_neg_eqs (eqs : List (MvPolynomial σ R × MvPolynomial σ R)) :
    (eqs.map fun e => (-e.1) * e.2).sum = -(eqs.map fun e => e.1 * e.2).sum := by
  induction eqs with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem eqIdealDeg_neg {F : List (MvPolynomial σ R)} {d : ℕ}
    {p : MvPolynomial σ R} (hp : EqIdealDeg F d p) :
    EqIdealDeg F d (-p) := by
  obtain ⟨eqs, he, hsum⟩ := hp
  refine ⟨eqs.map fun e => (-e.1, e.2), ?_, ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨e, heq, rfl⟩
    exact ⟨(he e heq).1, by simpa [neg_mul] using (he e heq).2⟩
  · rw [List.map_map, ← hsum]
    exact sum_map_neg_eqs eqs

private theorem eqIdealDeg_sub {F : List (MvPolynomial σ R)} {d : ℕ}
    {p q : MvPolynomial σ R} (hp : EqIdealDeg F d p) (hq : EqIdealDeg F d q) :
    EqIdealDeg F d (p - q) := by
  rw [sub_eq_add_neg]
  exact eqIdealDeg_add hp (eqIdealDeg_neg hq)

private theorem eqIdealDeg_sum {ι : Type*} (F : List (MvPolynomial σ R)) (d : ℕ)
    (s : Finset ι) (f : ι → MvPolynomial σ R) (hf : ∀ i ∈ s, EqIdealDeg F d (f i)) :
    EqIdealDeg F d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using eqIdealDeg_zero F d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact eqIdealDeg_add (hf a (mem_insert_self a t)) (ih fun i hi => hf i (mem_insert_of_mem hi))

private theorem sum_map_mul_eqs (q : MvPolynomial σ R)
    (eqs : List (MvPolynomial σ R × MvPolynomial σ R)) :
    (eqs.map fun e => (q * e.1) * e.2).sum = q * (eqs.map fun e => e.1 * e.2).sum := by
  induction eqs with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem eqIdealDeg_mul_left {F : List (MvPolynomial σ R)} {d : ℕ}
    (q : MvPolynomial σ R) {p : MvPolynomial σ R} (hp : EqIdealDeg F d p) :
    EqIdealDeg F (q.totalDegree + d) (q * p) := by
  obtain ⟨eqs, he, hsum⟩ := hp
  refine ⟨eqs.map fun e => (q * e.1, e.2), ?_, ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨e, heq, rfl⟩
    refine ⟨(he e heq).1, ?_⟩
    rw [mul_assoc]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left (he e heq).2 _)
  · rw [List.map_map, ← hsum]
    exact sum_map_mul_eqs q eqs

private theorem eqIdealDeg_mul_right {F : List (MvPolynomial σ R)} {d : ℕ}
    {p : MvPolynomial σ R} (q : MvPolynomial σ R) (hp : EqIdealDeg F d p) :
    EqIdealDeg F (d + q.totalDegree) (p * q) := by
  rw [mul_comm, add_comm]
  exact eqIdealDeg_mul_left q hp

private theorem eqIdealDeg_mem_cone [LinearOrder R] {F : List (MvPolynomial σ R)} {d : ℕ}
    {p : MvPolynomial σ R} (hp : EqIdealDeg F d p) :
    p ∈ SOS.Psatz.cone (∅ : Set (MvPolynomial σ R)) {g | g ∈ F} d :=
  let ⟨eqs, he, hsum⟩ := hp
  ⟨eqs, [], by simpa using hsum, fun e h => (he e h).1, fun e h => (he e h).2,
    by simp, by simp, by simp⟩

end EqIdealAndSOS

namespace SOS.Psatz

section TseitinProof

variable {E R : Type*} [CommRing R]

private noncomputable def pmLit (a : E → Bool) (i : E) : MvPolynomial E R :=
  if a i then 1 + X i else 1 - X i

private noncomputable def pmDual (a : E → Bool) (i : E) : MvPolynomial E R :=
  if a i then 1 - X i else 1 + X i

private theorem totalDegree_pmLit_le (a : E → Bool) (i : E) :
    (pmLit (R := R) a i).totalDegree ≤ 1 := by
  total_degree [pmLit]

private theorem totalDegree_pmDual_le (a : E → Bool) (i : E) :
    (pmDual (R := R) a i).totalDegree ≤ 1 := by
  total_degree [pmDual]

private theorem totalDegree_prod_pmDual_le (a : E → Bool) (S : Finset E) :
    (∏ i ∈ S, pmDual (R := R) a i).totalDegree ≤ #S := by
  total_degree [pmDual]

private theorem pmLit_add_pmDual (a : E → Bool) (i : E) :
    pmLit (R := R) a i + pmDual a i = 2 := by
  dsimp only [pmLit, pmDual]
  cases a i <;> simp <;> ring

private theorem pmLit_mul_pmDual (a : E → Bool) (i : E) :
    pmLit (R := R) a i * pmDual a i = (-1) * (X i ^ 2 - 1) := by
  dsimp only [pmLit, pmDual]
  cases a i <;> simp <;> ring

private theorem pmLit_sq_sub_two (a : E → Bool) (i : E) :
    pmLit (R := R) a i ^ 2 - C (2 : R) * pmLit a i = 1 * (X i ^ 2 - 1) := by
  dsimp only [pmLit]
  cases a i <;> simp only [↓reduceIte, Bool.false_eq_true, map_ofNat] <;> ring

private theorem pmDual_sq_sub_two (a : E → Bool) (i : E) :
    pmDual (R := R) a i ^ 2 - C (2 : R) * pmDual a i = 1 * (X i ^ 2 - 1) := by
  dsimp only [pmDual]
  cases a i <;> simp only [↓reduceIte, Bool.false_eq_true, map_ofNat] <;> ring

private theorem X_mul_pmDual_sub (a : E → Bool) (i : E) :
    X i * pmDual (R := R) a i - C ((-1 : R) ^ (a i).toNat) * pmDual a i =
      C ((-1 : R) ^ (a i).toNat) * (X i ^ 2 - 1) := by
  dsimp only [pmDual]
  cases a i <;> simp <;> ring

private theorem pmCube_sq_sub_pow_two (F : List (MvPolynomial E R))
    (g : E → MvPolynomial E R) (hg_deg : ∀ i, (g i).totalDegree ≤ 1)
    (hg_sq : ∀ i, EqIdealDeg F 2 (g i ^ 2 - C (2 : R) * g i)) (S : Finset E) :
    EqIdealDeg F (2 * #S) ((∏ i ∈ S, g i) ^ 2 - C ((2 : R) ^ #S) * ∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using eqIdealDeg_zero F 0
  | insert x t hx ih =>
    have hid : (∏ i ∈ insert x t, g i) ^ 2 - C ((2 : R) ^ #(insert x t)) * ∏ i ∈ insert x t, g i =
        (g x ^ 2 - C (2 : R) * g x) * (∏ i ∈ t, g i) ^ 2 +
          (C (2 : R) * g x) * ((∏ i ∈ t, g i) ^ 2 - C ((2 : R) ^ #t) * ∏ i ∈ t, g i) := by
      rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ (2 : R) #t, C_mul]
      ring
    rw [hid]
    have h1 := eqIdealDeg_mul_right ((∏ i ∈ t, g i) ^ 2) (hg_sq x)
    have h2 := eqIdealDeg_mul_left (C (2 : R) * g x) ih
    have hdeg1 : 2 + ((∏ i ∈ t, g i) ^ 2).totalDegree ≤ 2 * #(insert x t) := by
      have : ((∏ i ∈ t, g i) ^ 2).totalDegree ≤ 2 * #t := by total_degree
      finset_card
    have hdeg2 : (C (2 : R) * g x).totalDegree + 2 * #t ≤ 2 * #(insert x t) := by
      have hgx : (C (2 : R) * g x).totalDegree ≤ 1 := (totalDegree_C_mul_le _ _).trans (hg_deg x)
      finset_card
    exact eqIdealDeg_add (eqIdealDeg_mono hdeg1 h1) (eqIdealDeg_mono hdeg2 h2)

section Mix

variable [DecidableEq E]

private noncomputable def pmMix (a : E → Bool) (B T : Finset E) : MvPolynomial E R :=
  (∏ i ∈ T, pmLit a i) * (∏ j ∈ B \ T, pmDual a j)

private theorem totalDegree_pmMix_le (a : E → Bool) {B T : Finset E} (hT : T ⊆ B) :
    (pmMix (R := R) a B T).totalDegree ≤ #B := by
  total_degree [pmMix, pmLit, pmDual, card_sdiff_add_card_eq_card hT]

private theorem sum_pmMix (a : E → Bool) (B : Finset E) :
    ∑ T ∈ B.powerset, pmMix (R := R) a B T = C ((2 : R) ^ #B) := by
  classical
  have hprod : ∏ i ∈ B, (pmLit (R := R) a i + pmDual a i) = C ((2 : R) ^ #B) := by
    calc ∏ i ∈ B, (pmLit (R := R) a i + pmDual a i)
        = ∏ _ ∈ B, (2 : MvPolynomial E R) := prod_congr rfl fun i _ => pmLit_add_pmDual a i
      _ = (2 : MvPolynomial E R) ^ #B := by simp
      _ = C ((2 : R) ^ #B) := by simp only [map_pow, map_ofNat]
  rw [← hprod, Finset.prod_add]
  simp only [pmMix]

private theorem eqIdealDeg_pmMix_sq_sub (F : List (MvPolynomial E R))
    (hX : ∀ i, X i ^ 2 - 1 ∈ F) (a : E → Bool) {B T : Finset E} (hT : T ⊆ B) :
    EqIdealDeg F (2 * #B)
      (pmMix (R := R) a B T ^ 2 - C ((2 : R) ^ #B) * pmMix a B T) := by
  have h1 : EqIdealDeg F (2 * #T)
      ((∏ i ∈ T, pmLit (R := R) a i) ^ 2 - C ((2 : R) ^ #T) * ∏ i ∈ T, pmLit a i) :=
    pmCube_sq_sub_pow_two F (pmLit a) (totalDegree_pmLit_le a)
      (fun i => by
        rw [pmLit_sq_sub_two]
        exact eqIdealDeg_of_mem 1 _ (hX i) (by total_degree)) T
  have h2 : EqIdealDeg F (2 * #(B \ T))
      ((∏ j ∈ B \ T, pmDual (R := R) a j) ^ 2 -
        C ((2 : R) ^ #(B \ T)) * ∏ j ∈ B \ T, pmDual a j) :=
    pmCube_sq_sub_pow_two F (pmDual a) (totalDegree_pmDual_le a)
      (fun i => by
        rw [pmDual_sq_sub_two]
        exact eqIdealDeg_of_mem 1 _ (hX i) (by total_degree)) (B \ T)
  have hcard : #(B \ T) + #T = #B := card_sdiff_add_card_eq_card hT
  have hpow : (2 : R) ^ #B = (2 : R) ^ #T * (2 : R) ^ #(B \ T) := by
    rw [← pow_add, add_comm, hcard]
  have hid : pmMix (R := R) a B T ^ 2 - C ((2 : R) ^ #B) * pmMix a B T =
      ((∏ i ∈ T, pmLit a i) ^ 2 - C ((2 : R) ^ #T) * ∏ i ∈ T, pmLit a i) *
        (∏ j ∈ B \ T, pmDual a j) ^ 2 +
        (C ((2 : R) ^ #T) * ∏ i ∈ T, pmLit a i) *
          ((∏ j ∈ B \ T, pmDual a j) ^ 2 - C ((2 : R) ^ #(B \ T)) * ∏ j ∈ B \ T, pmDual a j) := by
    rw [pmMix, hpow, C_mul]
    ring
  rw [hid]
  have hdeg1 : 2 * #T + ((∏ j ∈ B \ T, pmDual (R := R) a j) ^ 2).totalDegree ≤ 2 * #B := by
    have : ((∏ j ∈ B \ T, pmDual (R := R) a j) ^ 2).totalDegree ≤ 2 * #(B \ T) := by
      total_degree [pmDual]
    omega
  have hdeg2 : (C ((2 : R) ^ #T) * ∏ i ∈ T, pmLit (R := R) a i).totalDegree + 2 * #(B \ T) ≤
      2 * #B := by
    have : (C ((2 : R) ^ #T) * ∏ i ∈ T, pmLit (R := R) a i).totalDegree ≤ #T := by
      total_degree [pmLit]
    omega
  exact eqIdealDeg_add
    (eqIdealDeg_mono hdeg1 (eqIdealDeg_mul_right _ h1))
    (eqIdealDeg_mono hdeg2 (eqIdealDeg_mul_left _ h2))

private theorem eqIdealDeg_pmLit_mul_pmMix (F : List (MvPolynomial E R))
    (hX : ∀ i, X i ^ 2 - 1 ∈ F) (a : E → Bool) {B T : Finset E} (hT : T ⊆ B)
    {i : E} (hi : i ∈ B) :
    EqIdealDeg F (#B + 1)
      (pmLit (R := R) a i * pmMix a B T - if i ∈ T then C (2 : R) * pmMix a B T else 0) := by
  have hBpos : 1 ≤ #B := card_pos.2 ⟨i, hi⟩
  have hcs := card_sdiff_add_card_eq_card hT
  have := totalDegree_pmLit_le (R := R) a
  have := totalDegree_pmDual_le (R := R) a
  by_cases hiT : i ∈ T
  · simp only [hiT, ↓reduceIte]
    let rest : MvPolynomial E R :=
      (∏ i' ∈ T.erase i, pmLit a i') * (∏ j ∈ B \ T, pmDual a j)
    have hmix : pmMix (R := R) a B T = pmLit a i * rest := by
      rw [pmMix, ← prod_erase_mul T (pmLit a) hiT]
      dsimp only [rest]
      ring
    have hid : pmLit (R := R) a i * pmMix a B T - C (2 : R) * pmMix a B T =
        rest * (X i ^ 2 - 1) := by
      rw [hmix]
      calc pmLit (R := R) a i * (pmLit a i * rest) - C (2 : R) * (pmLit a i * rest)
          = (pmLit a i ^ 2 - C (2 : R) * pmLit a i) * rest := by ring
        _ = (1 * (X i ^ 2 - 1)) * rest := by rw [pmLit_sq_sub_two]
        _ = rest * (X i ^ 2 - 1) := by ring
    rw [hid]
    exact eqIdealDeg_of_mem rest (X i ^ 2 - 1) (hX i)
      (by total_degree [pmLit, pmDual, card_erase_of_mem hiT, card_pos.2 ⟨i, hiT⟩])
  · simp only [hiT, ↓reduceIte, sub_zero]
    have hiBT : i ∈ B \ T := mem_sdiff.2 ⟨hi, hiT⟩
    let rest : MvPolynomial E R :=
      (∏ i' ∈ T, pmLit a i') * (∏ j ∈ (B \ T).erase i, pmDual a j)
    have hmix : pmMix (R := R) a B T = pmDual a i * rest := by
      rw [pmMix, ← prod_erase_mul (B \ T) (pmDual a) hiBT]
      dsimp only [rest]
      ring
    have hid : pmLit (R := R) a i * pmMix a B T = (-rest) * (X i ^ 2 - 1) := by
      rw [hmix]
      calc pmLit (R := R) a i * (pmDual a i * rest)
          = (pmLit a i * pmDual a i) * rest := by ring
        _ = ((-1) * (X i ^ 2 - 1)) * rest := by rw [pmLit_mul_pmDual]
        _ = (-rest) * (X i ^ 2 - 1) := by ring
    rw [hid]
    exact eqIdealDeg_of_mem (-rest) (X i ^ 2 - 1) (hX i)
      (by total_degree [pmLit, pmDual, card_erase_of_mem hiBT, card_pos.2 ⟨i, hiBT⟩])

private theorem eqIdealDeg_sum_pmLit_mul_pmMix (F : List (MvPolynomial E R))
    (hX : ∀ i, X i ^ 2 - 1 ∈ F) (a : E → Bool) {B T : Finset E} (hT : T ⊆ B) :
    EqIdealDeg F (#B + 1)
      ((∑ i ∈ B, pmLit (R := R) a i) * pmMix a B T - C (2 * (#T : R)) * pmMix a B T) := by
  classical
  have hsum_rhs : C (2 * (#T : R)) * pmMix (R := R) a B T =
      ∑ i ∈ B, if i ∈ T then C (2 : R) * pmMix a B T else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hT,
      Finset.sum_const, nsmul_eq_mul]
    simp only [map_mul, map_ofNat, map_natCast]
    ring
  rw [Finset.sum_mul, hsum_rhs, ← Finset.sum_sub_distrib]
  exact eqIdealDeg_sum F (#B + 1) B _ fun i hi => eqIdealDeg_pmLit_mul_pmMix F hX a hT hi

omit [DecidableEq E] in
private theorem eqIdealDeg_prod_X_mul_pmDual (F : List (MvPolynomial E R))
    (hX : ∀ i, X i ^ 2 - 1 ∈ F) (a : E → Bool) (S : Finset E) :
    EqIdealDeg F (2 * #S)
      ((∏ i ∈ S, X i) * (∏ i ∈ S, pmDual (R := R) a i) -
        C ((-1 : R) ^ (parityOn S a).toNat) * ∏ i ∈ S, pmDual a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [parityOn] using eqIdealDeg_zero F 0
  | insert x t hx ih =>
    have hpar : parityOn (insert x t) a = Bool.xor (a x) (parityOn t a) := by
      rw [parityOn_eq_sum, Finset.sum_insert hx, ← parityOn_eq_sum, Bool.add_eq_xor]
    have hpow : (-1 : R) ^ (parityOn (insert x t) a).toNat =
        (-1 : R) ^ (a x).toNat * (-1 : R) ^ (parityOn t a).toNat := by
      rw [hpar]
      cases a x <;> cases parityOn t a <;> simp
    have hid : (∏ i ∈ insert x t, X i) * (∏ i ∈ insert x t, pmDual (R := R) a i) -
          C ((-1 : R) ^ (parityOn (insert x t) a).toNat) * ∏ i ∈ insert x t, pmDual a i =
        (X x * pmDual a x - C ((-1 : R) ^ (a x).toNat) * pmDual a x) *
            ((∏ i ∈ t, X i) * (∏ i ∈ t, pmDual a i)) +
          (C ((-1 : R) ^ (a x).toNat) * pmDual a x) *
            ((∏ i ∈ t, X i) * (∏ i ∈ t, pmDual a i) -
              C ((-1 : R) ^ (parityOn t a).toNat) * ∏ i ∈ t, pmDual a i) := by
      rw [Finset.prod_insert hx, Finset.prod_insert hx, hpow, C_mul]
      ring
    rw [hid]
    have h1 : EqIdealDeg F 2
        (X x * pmDual (R := R) a x - C ((-1 : R) ^ (a x).toNat) * pmDual a x) := by
      rw [X_mul_pmDual_sub]
      exact eqIdealDeg_of_mem _ _ (hX x) (by total_degree)
    have hPD := totalDegree_prod_pmDual_le (R := R) a t
    have hdeg1 : 2 + ((∏ i ∈ t, (X i : MvPolynomial E R)) * ∏ i ∈ t, pmDual a i).totalDegree ≤
        2 * #(insert x t) := by
      have : ((∏ i ∈ t, (X i : MvPolynomial E R)) * ∏ i ∈ t, pmDual a i).totalDegree ≤ #t + #t := by
        total_degree
      finset_card
    have hdeg2 : (C ((-1 : R) ^ (a x).toNat) * pmDual (R := R) a x).totalDegree + 2 * #t ≤
        2 * #(insert x t) := by
      have hterm : (C ((-1 : R) ^ (a x).toNat) * pmDual (R := R) a x).totalDegree ≤ 1 :=
        (totalDegree_C_mul_le _ _).trans (totalDegree_pmDual_le a x)
      finset_card
    exact eqIdealDeg_add
      (eqIdealDeg_mono hdeg1 (eqIdealDeg_mul_right _ h1))
      (eqIdealDeg_mono hdeg2 (eqIdealDeg_mul_left _ ih))

private theorem clause_exclude_toPoly (B : Finset E) (a : E → Bool) :
    ((Clause.exclude B a).toIneq.toPoly : MvPolynomial E R) =
      (∑ i ∈ B, if a i then (1 - X i : MvPolynomial E R) else X i) - 1 := by
  classical
  have hfin : (Clause.exclude B a).toFinset = B.image fun i => (i, !a i) := by
    ext ⟨i, s⟩
    simp only [List.mem_toFinset, Clause.mem_exclude, mem_image]
    constructor
    · rintro ⟨hi, hs⟩
      exact ⟨i, hi, Prod.ext rfl hs.symm⟩
    · rintro ⟨i', hi', hEq⟩
      cases hEq
      exact ⟨hi', rfl⟩
  have hinj : Function.Injective fun i : E => (i, !a i) := fun _ _ h => congrArg Prod.fst h
  rw [Clause.toPoly_toIneq, hfin, Finset.sum_image fun x _ y _ h => hinj h]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases a i <;> simp

private theorem scaleSubst_one_clause_exclude (B : Finset E) (a : E → Bool) :
    scaleSubst (R := R) 1 (Clause.exclude B a).toIneq.toPoly =
      (∑ i ∈ B, pmLit a i) - C (2 : R) := by
  rw [clause_exclude_toPoly, map_sub, map_sum, scaleSubst_one]
  simp only [pow_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hi : a i
  · simp only [pmLit, hi, Bool.false_eq_true, ↓reduceIte]
    rw [scaleSubst_X (R := R) (D := 1) (le_refl 1) i, Nat.sub_self, pow_zero, C_1, one_mul]
  · simp only [pmLit, hi, ↓reduceIte]
    rw [scaleSubst_one_sub_X (R := R) (D := 1) (le_refl 1) i, Nat.sub_self, pow_zero, C_1, one_mul]

omit [DecidableEq E] in
private theorem eqIdealDeg_neg_two_prod_pmDual {F : List (MvPolynomial E R)}
    (hX : ∀ i, X i ^ 2 - 1 ∈ F) {B : Finset E} {b : Bool}
    (hb : ParitySystem.parityPoly R B b ∈ F) {a : E → Bool} (hneq : parityOn B a ≠ b) :
    EqIdealDeg F (2 * #B) (-C (2 : R) * ∏ i ∈ B, pmDual a i) := by
  have hPXD := eqIdealDeg_prod_X_mul_pmDual (R := R) F hX a B
  have hcoeff : (-1 : R) ^ (!b).toNat * ((-1 : R) ^ b.toNat - (-1 : R) ^ (parityOn B a).toNat) =
      -2 := by
    cases hb' : b <;> cases ha' : parityOn B a
    · exact absurd (ha'.trans hb'.symm) hneq
    · norm_num
    · norm_num
    · exact absurd (ha'.trans hb'.symm) hneq
  have hid_par : - C (2 : R) * ∏ i ∈ B, pmDual (R := R) a i =
      C ((-1 : R) ^ (!b).toNat) *
          ((∏ i ∈ B, X i) * (∏ i ∈ B, pmDual a i) -
            C ((-1 : R) ^ (parityOn B a).toNat) * ∏ i ∈ B, pmDual a i) -
        (C ((-1 : R) ^ (!b).toNat) * ∏ i ∈ B, pmDual a i) * ParitySystem.parityPoly R B b := by
    rw [ParitySystem.parityPoly]
    have hmul : (C ((-1 : R) ^ (!b).toNat) *
        (C ((-1 : R) ^ b.toNat) - C ((-1 : R) ^ (parityOn B a).toNat)) : MvPolynomial E R) =
        - C (2 : R) := by
      rw [← C_sub, ← C_mul, hcoeff, C_neg, map_ofNat]
    calc - C (2 : R) * ∏ i ∈ B, pmDual a i
        = (C ((-1 : R) ^ (!b).toNat) *
            (C ((-1 : R) ^ b.toNat) - C ((-1 : R) ^ (parityOn B a).toNat))) *
              ∏ i ∈ B, pmDual a i := by rw [hmul]
      _ = _ := by ring
  rw [hid_par]
  have hPD_deg := totalDegree_prod_pmDual_le (R := R) a B
  have hpar_deg : (ParitySystem.parityPoly R B b).totalDegree ≤ #B :=
    ParitySystem.totalDegree_parityPoly_le B b
  have h2 := eqIdealDeg_of_mem (d := 2 * #B) (C ((-1 : R) ^ (!b).toNat) * ∏ i ∈ B, pmDual a i)
    (ParitySystem.parityPoly R B b) hb (by total_degree)
  have h1 := eqIdealDeg_mul_left (C ((-1 : R) ^ (!b).toNat)) hPXD
  exact eqIdealDeg_sub (eqIdealDeg_mono (by rw [totalDegree_C, zero_add]) h1) h2

private theorem pmMix_term_mem_cone [LinearOrder R] [IsStrictOrderedRing R]
    {F : List (MvPolynomial E R)} (hX : ∀ i, X i ^ 2 - 1 ∈ F) {B T : Finset E}
    (hB : 1 ≤ #B) (hTB : T ⊆ B) {a : E → Bool}
    (hneg2 : EqIdealDeg F (2 * #B) (-C (2 : R) * ∏ i ∈ B, pmDual a i)) :
    C ((2 : R) ^ #B) * ((∑ i ∈ B, pmLit (R := R) a i - C (2 : R)) * pmMix a B T) ∈
      cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * #B) := by
  have hsumL := eqIdealDeg_mono (by omega : #B + 1 ≤ 2 * #B)
    (eqIdealDeg_sum_pmLit_mul_pmMix (R := R) F hX a hTB)
  by_cases hTe : T = ∅
  · subst hTe
    have hmix0 : pmMix (R := R) a B ∅ = ∏ j ∈ B, pmDual a j := by simp [pmMix]
    have hid0 : C ((2 : R) ^ #B) * ((∑ i ∈ B, pmLit (R := R) a i - C (2 : R)) * pmMix a B ∅) =
        C ((2 : R) ^ #B) * ((∑ i ∈ B, pmLit a i) * pmMix a B ∅ -
          C (2 * (#(∅ : Finset E) : R)) * pmMix a B ∅) +
        C ((2 : R) ^ #B) * (- C (2 : R) * ∏ j ∈ B, pmDual a j) := by
      rw [hmix0]
      simp only [card_empty, Nat.cast_zero, mul_zero, C_0, zero_mul, sub_zero]
      ring
    rw [hid0]
    exact eqIdealDeg_mem_cone (eqIdealDeg_add
      (eqIdealDeg_mono (by rw [totalDegree_C, zero_add])
        (eqIdealDeg_mul_left (C ((2 : R) ^ #B)) hsumL))
      (eqIdealDeg_mono (by rw [totalDegree_C, zero_add])
        (eqIdealDeg_mul_left (C ((2 : R) ^ #B)) hneg2)))
  · have hTpos : 1 ≤ #T := card_pos.2 (ne_empty_iff_nonempty.1 hTe)
    have hsq_sub := eqIdealDeg_pmMix_sq_sub F hX a hTB
    have hidT : C ((2 : R) ^ #B) * ((∑ i ∈ B, pmLit (R := R) a i - C (2 : R)) * pmMix a B T) =
        C ((2 : R) ^ #B) *
          ((∑ i ∈ B, pmLit a i) * pmMix a B T - C (2 * (#T : R)) * pmMix a B T) +
        (C (2 * (#T - 1 : R)) * pmMix a B T ^ 2 +
          -(C (2 * (#T - 1 : R)) * (pmMix a B T ^ 2 - C ((2 : R) ^ #B) * pmMix a B T))) := by
      have hnat : (2 * (#T : R)) - 2 = 2 * (#T - 1 : R) := by
        have hcast : (#T : R) = ((#T - 1 + 1 : ℕ) : R) := by rw [Nat.sub_add_cancel hTpos]
        rw [hcast, Nat.cast_add, Nat.cast_one]
        ring
      calc C ((2 : R) ^ #B) * ((∑ i ∈ B, pmLit a i - C (2 : R)) * pmMix a B T)
          = C ((2 : R) ^ #B) *
              ((∑ i ∈ B, pmLit a i) * pmMix a B T - C (2 * (#T : R)) * pmMix a B T) +
            C ((2 * (#T : R)) - 2) * (C ((2 : R) ^ #B) * pmMix a B T) := by
              simp only [C_sub, C_mul, map_ofNat, map_natCast]
              ring
        _ = _ := by
              rw [hnat]
              ring
    rw [hidT]
    refine add_mem_cone ?_ (add_mem_cone ?_ ?_)
    · exact eqIdealDeg_mem_cone (eqIdealDeg_mono (by rw [totalDegree_C, zero_add])
        (eqIdealDeg_mul_left (C ((2 : R) ^ #B)) hsumL))
    · have hw : (0 : R) ≤ 2 * ((#T - 1 : ℕ) : R) := by positivity
      have hdeg : 2 * (pmMix (R := R) a B T).totalDegree ≤ 2 * #B :=
        Nat.mul_le_mul_left 2 (totalDegree_pmMix_le a hTB)
      rw [show (2 * (#T - 1 : R)) = 2 * ((#T - 1 : ℕ) : R) by
        rw [Nat.cast_sub hTpos, Nat.cast_one]]
      exact nonneg_mul_sq_mem_cone hw hdeg
    · exact eqIdealDeg_mem_cone (eqIdealDeg_neg (eqIdealDeg_mono
        (by rw [totalDegree_C, zero_add]) (eqIdealDeg_mul_left (C (2 * (#T - 1 : R))) hsq_sub)))

private theorem clause_exclude_mem_cone [LinearOrder R] [IsStrictOrderedRing R]
    {F : List (MvPolynomial E R)} (hX : ∀ i, X i ^ 2 - 1 ∈ F) {B : Finset E} (hB : 1 ≤ #B)
    {b : Bool} (hb : ParitySystem.parityPoly R B b ∈ F) {A : Finset E}
    (hneq : parityOn B (fun i => decide (i ∈ A)) ≠ b) :
    C ((2 : R) ^ (2 * #B)) *
        scaleSubst 1 (Clause.exclude B fun i => decide (i ∈ A)).toIneq.toPoly ∈
      cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * #B) := by
  classical
  let a : E → Bool := fun i => decide (i ∈ A)
  have hneg2 := eqIdealDeg_neg_two_prod_pmDual (R := R) hX hb hneq
  have hmain :
      C ((2 : R) ^ #B) * ((∑ i ∈ B, pmLit a i - C (2 : R)) * C ((2 : R) ^ #B)) ∈
        cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * #B) := by
    have hid_sum : C ((2 : R) ^ #B) * ((∑ i ∈ B, pmLit a i - C (2 : R)) * C ((2 : R) ^ #B)) =
        ∑ T ∈ B.powerset, C ((2 : R) ^ #B) * ((∑ i ∈ B, pmLit a i - C (2 : R)) * pmMix a B T) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, sum_pmMix a B]
    rw [hid_sum]
    exact sum_mem_cone B.powerset fun T hT =>
      pmMix_term_mem_cone hX hB (mem_powerset.1 hT) hneg2
  have hpow2 : (2 : R) ^ (2 * #B) = (2 : R) ^ #B * (2 : R) ^ #B := by rw [← pow_add, two_mul]
  have hfin_eq : C ((2 : R) ^ (2 * #B)) * scaleSubst 1 (Clause.exclude B a).toIneq.toPoly =
      C ((2 : R) ^ #B) * ((∑ i ∈ B, pmLit a i - C (2 : R)) * C ((2 : R) ^ #B)) := by
    rw [scaleSubst_one_clause_exclude, hpow2, C_mul]
    ring
  rwa [hfin_eq]

private theorem totalDegree_clause_exclude [Nontrivial R] {B : Finset E} (hB : 1 ≤ #B)
    (a : E → Bool) :
    ((Clause.exclude B a).toIneq.toPoly : MvPolynomial E R).totalDegree = 1 := by
  classical
  refine le_antisymm (Ineq.totalDegree_toPoly_le _) ?_
  obtain ⟨i₀, hi₀⟩ := card_pos.1 hB
  have hne : (((Clause.exclude B a).toIneq.toPoly : MvPolynomial E R)).coeff
      (Finsupp.single i₀ 1) ≠ 0 := by
    have h0 : Finsupp.single i₀ 1 ≠ (0 : E →₀ ℕ) :=
      Finsupp.single_ne_zero.2 Nat.one_ne_zero
    have hcoeff_single : ∀ i ∈ B,
        ((if a i then (1 - X i : MvPolynomial E R) else X i).coeff (Finsupp.single i₀ 1)) =
          if i = i₀ then (if a i₀ then (-1 : R) else 1) else 0 := by
      intro i _
      by_cases hii : i = i₀
      · subst hii
        cases a i
        · simp
        · simp only [↓reduceIte]
          rw [AddMonoidAlgebra.coeff_sub_apply, ← C_1, coeff_C, MvPolynomial.coeff_X]
          simp [h0]
      · have hs : Finsupp.single i 1 ≠ Finsupp.single i₀ 1 :=
          fun h => hii ((Finsupp.single_left_inj Nat.one_ne_zero).1 h)
        cases a i
        · simp [hii, Ne.symm hii]
        · simp only [↓reduceIte]
          rw [AddMonoidAlgebra.coeff_sub_apply, ← C_1, coeff_C, MvPolynomial.coeff_X]
          simp [h0, hs.symm, hii]
    rw [clause_exclude_toPoly, AddMonoidAlgebra.coeff_sub_apply, coeff_sum]
    have h1 : (1 : MvPolynomial E R).coeff (Finsupp.single i₀ 1) = 0 := by
      rw [← C_1, coeff_C]
      simp [h0]
    rw [h1, sub_zero, Finset.sum_congr rfl hcoeff_single, Finset.sum_ite_eq']
    simp only [hi₀, ↓reduceIte]
    cases a i₀
    · exact one_ne_zero
    · exact neg_ne_zero.2 one_ne_zero
  exact le_totalDegree (mem_support_iff.2 hne) |> fun h => by simpa using h

end Mix

private theorem one_le_card_incidence_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {ends : E → Sym2 V}
    (hG : (Multigraph.toSimpleGraph ends).Connected) (hV2 : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ #(Multigraph.incidence ends v) := by
  have hne : ∃ w : V, w ≠ v := by
    by_contra hw
    push Not at hw
    have : Subsingleton V := ⟨fun x y => (hw x).trans (hw y).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.2 this
    omega
  obtain ⟨w, hvw⟩ := hne
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hvw.symm
  | @cons _ u _ hadj _ =>
    obtain ⟨hvu, e, he⟩ := Multigraph.toSimpleGraph_adj.1 hadj
    refine card_pos.2 ⟨e, Multigraph.mem_incidence.2 ⟨?_, ?_⟩⟩
    · rw [he]
      exact Sym2.mem_mk_left v u
    · rw [he, Sym2.mk_isDiag_iff]
      exact hvu

private theorem box_pmLit_mem_cone [LinearOrder R] [IsStrictOrderedRing R]
    {F : List (MvPolynomial E R)} (hX : ∀ i, X i ^ 2 - 1 ∈ F) {K : ℕ} (hK : 1 ≤ K)
    (v : E) (s : Bool) :
    C ((2 : R) ^ (2 * K)) * (if s then 1 + X v else 1 - X v) ∈
      cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * K) := by
  let p : MvPolynomial E R := if s then 1 + X v else 1 - X v
  have hp_deg : p.totalDegree ≤ 1 := by total_degree
  have hid : C (2 : R) * p = C (1 : R) * p ^ 2 + (-1) * (X v ^ 2 - 1) := by
    dsimp only [p]
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true, map_one, map_ofNat] <;> ring
  have hcore : C (2 : R) * p ∈ cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} 2 := by
    rw [hid]
    exact add_mem_cone (nonneg_mul_sq_mem_cone zero_le_one (by omega))
      (mul_mem_cone_of_mem_E (hX v) (by total_degree))
  have hpow : (2 : R) ^ (2 * K) = (2 : R) ^ (2 * K - 1) * 2 := by
    conv_lhs => rw [show 2 * K = (2 * K - 1) + 1 by omega, pow_add, pow_one]
  rw [hpow, C_mul, mul_assoc, ← smul_eq_C_mul]
  exact cone_mono le_rfl le_rfl (by omega)
    (smul_mem_cone (pow_nonneg (by norm_num) _) hcore)

private theorem tseitin_cnfIneqs_prop {V : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [LinearOrder R] [IsStrictOrderedRing R] {ends : E → Sym2 V} {K : ℕ}
    (hK : 1 ≤ K) (hinc_pos : ∀ v, 1 ≤ #(Multigraph.incidence ends v))
    (hdeg : ∀ v, #(Multigraph.incidence ends v) ≤ K) (χ : V → Bool) :
    let F := (ParitySystem.tseitin ends χ).toPolys R
    ∀ f ∈ cnfIneqs (CNF.tseitinFormula ends χ),
      f.totalDegree = 1 ∧
        C ((2 : R) ^ (2 * K)) * scaleSubst 1 f ∈
          cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * K) := by
  intro F f hf
  have hX : ∀ i : E, (X i ^ 2 - 1 : MvPolynomial E R) ∈ F :=
    fun i => ParitySystem.X_sq_sub_one_mem_toPolys _ i
  refine (forall_mem_cnfIneqs_iff (R := R) (φ := CNF.tseitinFormula ends χ)
      (p := fun g => g.totalDegree = 1 ∧
        C ((2 : R) ^ (2 * K)) * scaleSubst 1 g ∈
          cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * K))).mpr
      ⟨fun c hc => ?_, fun v => ?_, fun v => ?_⟩ f hf
  · obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hc
    rw [CNF.parityOnEq, List.mem_map] at hv
    obtain ⟨A, hA, rfl⟩ := hv
    rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_powerset] at hA
    have hB1 := hinc_pos v
    have hBK := hdeg v
    have hb : ParitySystem.parityPoly R (Multigraph.incidence ends v) (χ v) ∈ F :=
      ParitySystem.parityPoly_mem_toPolys (ParitySystem.incidence_mem_tseitin v)
    refine ⟨totalDegree_clause_exclude hB1 _, ?_⟩
    have hcore := clause_exclude_mem_cone hX hB1 hb hA.2
    have hpow : (2 : R) ^ (2 * K) =
        (2 : R) ^ (2 * (K - #(Multigraph.incidence ends v))) *
          (2 : R) ^ (2 * #(Multigraph.incidence ends v)) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, C_mul, mul_assoc, ← smul_eq_C_mul]
    exact cone_mono le_rfl le_rfl (by omega)
      (smul_mem_cone (pow_nonneg (by norm_num) _) hcore)
  · refine ⟨totalDegree_X v, ?_⟩
    rw [scaleSubst_X (le_refl 1) v, Nat.sub_self, pow_zero, C_1, one_mul]
    simpa using box_pmLit_mem_cone hX hK v false
  · refine ⟨totalDegree_one_sub_X v, ?_⟩
    rw [scaleSubst_one_sub_X (le_refl 1) v, Nat.sub_self, pow_zero, C_1, one_mul]
    simpa using box_pmLit_mem_cone hX hK v true

private theorem scaleSubst_eqTerm_mem_cone [LinearOrder R] [IsStrictOrderedRing R]
    {F : List (MvPolynomial E R)} (hX : ∀ i, X i ^ 2 - 1 ∈ F) {K d : ℕ} (hK : 1 ≤ K)
    {p : MvPolynomial E R × MvPolynomial E R} (hmem : p.2 ∈ booleanAxioms E R)
    (hdegp : (p.1 * p.2).totalDegree ≤ d) :
    C ((2 : R) ^ (2 * K * d)) * scaleSubst d (p.1 * p.2) ∈
      cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * K * d) := by
  classical
  rw [mem_booleanAxioms] at hmem
  obtain ⟨e, he⟩ := hmem
  rw [← he] at hdegp ⊢
  by_cases hp1 : p.1 = 0
  · simp only [hp1, zero_mul, map_zero, mul_zero]
    exact zero_mem_cone
  · have hne : (X e ^ 2 - X e : MvPolynomial E R) ≠ 0 := by
      intro hz
      have hev := congrArg (eval (fun _ => (2 : R))) hz
      simp only [eval_sub, eval_pow, eval_X, map_zero] at hev
      exact (two_ne_zero (α := R)) (by linear_combination hev)
    have hdeg_ax : (X e ^ 2 - X e : MvPolynomial E R).totalDegree = 2 := by
      refine le_antisymm (SOS.Psatz.totalDegree_X_sq_sub_X_le e) ?_
      have hcoeff : ((X e ^ 2 - X e : MvPolynomial E R).coeff (Finsupp.single e 2)) ≠ 0 := by
        rw [AddMonoidAlgebra.coeff_sub_apply, X_pow_eq_monomial]
        simp
      exact (le_totalDegree (mem_support_iff.2 hcoeff)).trans' (by simp)
    rw [totalDegree_mul_of_isDomain hp1 hne, hdeg_ax] at hdegp
    have hshift : d = (d - 2) + 2 := by omega
    have hp1_le : p.1.totalDegree ≤ d - 2 := by omega
    have hss : scaleSubst d (p.1 * (X e ^ 2 - X e)) =
        scaleSubst (d - 2) p.1 * (X e ^ 2 - 1) := by
      rw [hshift, scaleSubst_mul hp1_le hdeg_ax.le, scaleSubst_boolAxiom, Nat.add_sub_cancel]
    rw [hss]
    have hmult_deg :
        ((C ((2 : R) ^ (2 * K * d)) * scaleSubst (d - 2) p.1) * (X e ^ 2 - 1)).totalDegree ≤
          2 * K * d := by
      have hsd := (scaleSubst_totalDegree_le (d - 2) p.1).trans hp1_le
      total_degree
      nlinarith
    rw [← mul_assoc]
    exact mul_mem_cone_of_mem_E (hX e) hmult_deg

private theorem scaleSubst_summand_mem_cone [LinearOrder R] [IsStrictOrderedRing R]
    {F : List (MvPolynomial E R)} {I : Set (MvPolynomial E R)} {K d : ℕ} (hK : 1 ≤ K)
    (hineq : ∀ f ∈ I, f.totalDegree = 1 ∧
      C ((2 : R) ^ (2 * K)) * scaleSubst 1 f ∈
        cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * K))
    (t : Summand E R) (hfac : ↑t.factors ⊆ I) (hw : 0 ≤ t.weight) (hdegt : t.degree ≤ d) :
    C ((2 : R) ^ (2 * K * d)) * scaleSubst d t.toPoly ∈
      cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * K * d) := by
  have hsum1 : ∑ f ∈ t.factors, f.totalDegree = #t.factors := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun f hf => (hineq f (hfac hf)).1
  rw [Summand.degree_def, hsum1] at hdegt
  let b := t.base.totalDegree
  let s := #t.factors
  have hbase_deg : (C t.weight * t.base ^ 2).totalDegree ≤ 2 * b := by total_degree
  have hprod_deg : (∏ f ∈ t.factors, f).totalDegree ≤ s := by
    have h1 : ∀ f ∈ t.factors, f.totalDegree ≤ 1 := fun f hf => (hineq f (hfac hf)).1.le
    total_degree
  have hshift : d = (2 * b + s) + (d - (2 * b + s)) := by omega
  have hs_le : s ≤ d := by omega
  have hpoly_eq : scaleSubst d t.toPoly =
      C ((2 : R) ^ (d - (2 * b + s))) *
        (scaleSubst (2 * b) (C t.weight * t.base ^ 2) *
          scaleSubst s (∏ f ∈ t.factors, f)) := by
    conv_lhs => rw [Summand.toPoly_def, hshift]
    rw [scaleSubst_shift ((totalDegree_mul _ _).trans (add_le_add hbase_deg hprod_deg)),
      scaleSubst_mul hbase_deg hprod_deg]
  have hsq_eq : scaleSubst (2 * b) (C t.weight * t.base ^ 2) =
      C t.weight * (scaleSubst b t.base) ^ 2 := by
    rw [C_mul', map_smul, show 2 * b = b + b by omega, sq,
      scaleSubst_mul (le_refl b) (le_refl b), smul_eq_C_mul, ← sq]
  have hprod_eq : scaleSubst s (∏ f ∈ t.factors, f) = ∏ f ∈ t.factors, scaleSubst 1 f :=
    scaleSubst_finsetProd_one t.factors fun f hf => (hineq f (hfac hf)).1.le
  have hpow2 : (2 : R) ^ (2 * K * d) =
      (2 : R) ^ (2 * K * (d - s)) * (2 : R) ^ (2 * K * s) := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hs_le]
  have hprod_c : C ((2 : R) ^ (2 * K * s)) * ∏ f ∈ t.factors, scaleSubst 1 f =
      ∏ f ∈ t.factors, (C ((2 : R) ^ (2 * K)) * scaleSubst 1 f) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_pow, ← pow_mul, mul_comm (2 * K)]
  have hfull : C ((2 : R) ^ (2 * K * d)) * scaleSubst d t.toPoly =
      (C (t.weight * (2 : R) ^ (d - (2 * b + s) + 2 * K * (d - s))) *
          (scaleSubst b t.base) ^ 2) *
        ∏ f ∈ t.factors, (C ((2 : R) ^ (2 * K)) * scaleSubst 1 f) := by
    rw [hpoly_eq, hsq_eq, hprod_eq, hpow2, ← hprod_c]
    simp only [pow_add, C_mul]
    ring
  rw [hfull]
  have hc_nonneg : 0 ≤ t.weight * (2 : R) ^ (d - (2 * b + s) + 2 * K * (d - s)) :=
    mul_nonneg hw (pow_nonneg (by norm_num) _)
  have hprod_sos := prod_mem_cone t.factors (fun _ => 2 * K) fun f hf => (hineq f (hfac hf)).2
  rw [Finset.sum_const, nsmul_eq_mul] at hprod_sos
  have hsq_sos :
      C (t.weight * (2 : R) ^ (d - (2 * b + s) + 2 * K * (d - s))) *
          (scaleSubst b t.base) ^ 2 ∈
        cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * (scaleSubst b t.base).totalDegree) :=
    nonneg_mul_sq_mem_cone hc_nonneg le_rfl
  have hsmul := mul_mem_cone hsq_sos hprod_sos
  have hdeg_final : 2 * (scaleSubst b t.base).totalDegree + s * (2 * K) ≤ 2 * K * d := by
    have hsb := scaleSubst_totalDegree_le b t.base
    have h2K : 2 * b ≤ 2 * K * (2 * b) := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith
  exact cone_mono le_rfl le_rfl hdeg_final hsmul

/-- **Linear Positivstellensatz degree lower bound for Tseitin CNF formulas**: on a connected
multigraph with at least two vertices and maximum non-loop vertex degree `K`, every
Positivstellensatz refutation over a strictly ordered commutative ring of the CNF encoding
`CNF.tseitinFormula ends χ` has degree `d` satisfying
`Multigraph.minBalancedCut ends ≤ 2 * K * d`. -/
theorem minBalancedCut_le_of_tseitinFormula
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hV : 2 ≤ Fintype.card V) {K : ℕ}
    (hdeg : ∀ v, #(Multigraph.incidence ends v) ≤ K) {χ : V → Bool}
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {d : ℕ}
    (h : RefutableInDegree (cnfIneqs (CNF.tseitinFormula ends χ)) (booleanAxioms E R) d) :
    Multigraph.minBalancedCut ends ≤ 2 * K * d := by
  classical
  have hinc_pos := one_le_card_incidence_of_connected hG hV
  have hK : 1 ≤ K := by
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card V)
    exact (hinc_pos v₀).trans (hdeg v₀)
  let F := (ParitySystem.tseitin ends χ).toPolys R
  have hX : ∀ i : E, (X i ^ 2 - 1 : MvPolynomial E R) ∈ F :=
    fun i => ParitySystem.X_sq_sub_one_mem_toPolys _ i
  have hineq_prop := tseitin_cnfIneqs_prop (R := R) hK hinc_pos hdeg χ
  obtain ⟨r⟩ := refutableInDegree_iff.1 h
  have htrans := congrArg (fun p => C ((2 : R) ^ (2 * K * d)) * scaleSubst d p) r.eq
  rw [map_add, map_list_sum, map_list_sum, List.map_map, List.map_map, map_neg,
    scaleSubst_one, mul_add, mul_neg, ← C_mul, ← pow_add] at htrans
  have heq_sos :
      C ((2 : R) ^ (2 * K * d)) * (r.eqTerms.map (scaleSubst d ∘ fun p => p.1 * p.2)).sum ∈
        cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * K * d) := by
    rw [← List.sum_map_mul_left]
    exact list_sum_mem_cone <| List.forall_mem_map.2 fun p hp =>
      scaleSubst_eqTerm_mem_cone hX hK (r.eqTerm_mem p hp) (r.totalDegree_eqTerm_le p hp)
  have hsum_sos :
      C ((2 : R) ^ (2 * K * d)) * (r.summands.map (scaleSubst d ∘ Summand.toPoly)).sum ∈
        cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * K * d) := by
    rw [← List.sum_map_mul_left]
    exact list_sum_mem_cone <| List.forall_mem_map.2 fun t ht =>
      scaleSubst_summand_mem_cone hK hineq_prop t (r.factors_subset t ht)
        (r.weight_nonneg t ht) (r.degree_le t ht)
  have hneg_sos := add_mem_cone heq_sos hsum_sos
  rw [htrans] at hneg_sos
  by_contra hlt
  have hlt' : ((2 * K * d : ℕ) : ℕ∞) < Multigraph.minBalancedCut ends := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using not_le.1 hlt
  have hnd := ParitySystem.not_derives_tseitin_empty_true (χ := χ) hG hV hlt'
  let P := (ParitySystem.pseudoExpectation (R := R) hnd).psatz
  have hnn := P.nonneg_of_mem_cone hneg_sos
  rw [map_neg, show (C ((2 : R) ^ (2 * K * d + d)) : MvPolynomial E R) =
      (2 : R) ^ (2 * K * d + d) • (1 : MvPolynomial E R) by simp [smul_eq_C_mul],
    map_smul, P.map_one, smul_eq_mul, mul_one] at hnn
  linarith [pow_pos (by norm_num : (0 : R) < 2) (2 * K * d + d)]

end TseitinProof

end SOS.Psatz

end PsatzTseitinLowerBound

end Cslib.Logic.PL
