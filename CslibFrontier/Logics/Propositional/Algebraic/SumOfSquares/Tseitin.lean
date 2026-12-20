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
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Linarith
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

private theorem scaleSubst_X (D : ℕ) (v : σ) :
    scaleSubst D (X v : MvPolynomial σ R) = C ((2 : R) ^ (D - 1)) * (1 - X v) := by
  conv_lhs =>
    rw [X, scaleSubst_monomial, Finsupp.degree_single, one_mul,
      Finsupp.prod_single_index (h := fun e k => (1 - X e : MvPolynomial σ R) ^ k) (pow_zero _),
      pow_one]

private theorem scaleSubst_one_sub_X {D : ℕ} (hD : 1 ≤ D) (v : σ) :
    scaleSubst D (1 - X v : MvPolynomial σ R) = C ((2 : R) ^ (D - 1)) * (1 + X v) := by
  have hpow : (C ((2 : R) ^ D) : MvPolynomial σ R) = C ((2 : R) ^ (D - 1)) * 2 := by
    rw [← map_ofNat C 2, ← C_mul, ← pow_succ, Nat.sub_add_cancel hD]
  rw [map_sub, scaleSubst_one, scaleSubst_X D v, hpow]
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
  conv_lhs =>
    rw [map_sub, X_pow_eq_monomial, scaleSubst_monomial, scaleSubst_X,
      Finsupp.degree_single, Nat.sub_self, pow_zero, one_mul, C_1, one_mul,
      Finsupp.prod_single_index (h := fun e k => (1 - X e : MvPolynomial σ R) ^ k) (pow_zero _)]
  simp only [Nat.reduceSub, pow_one, map_ofNat]
  ring

end ScaleSubst

namespace SOS.Psatz

section TseitinProof

variable {E R : Type*} [CommRing R]

private theorem C_mul_mem_eqIdeal {G : Set (MvPolynomial E R)} {d : ℕ} (c : R)
    {p : MvPolynomial E R} (hp : p ∈ eqIdeal G d) : C c * p ∈ eqIdeal G d :=
  eqIdeal_mono Set.Subset.rfl (by rw [totalDegree_C, zero_add]) (mul_mem_eqIdeal (C c) hp)

private noncomputable def pmLit (a : E → Bool) (i : E) : MvPolynomial E R :=
  if a i then 1 + X i else 1 - X i

private noncomputable def pmDual (a : E → Bool) (i : E) : MvPolynomial E R :=
  pmLit (fun j => !a j) i

private theorem totalDegree_pmLit_le (a : E → Bool) (i : E) :
    (pmLit (R := R) a i).totalDegree ≤ 1 := by
  total_degree [pmLit]

private theorem totalDegree_pmDual_le (a : E → Bool) (i : E) :
    (pmDual (R := R) a i).totalDegree ≤ 1 :=
  totalDegree_pmLit_le (fun j => !a j) i

private theorem totalDegree_prod_pmDual_le (a : E → Bool) (S : Finset E) :
    (∏ i ∈ S, pmDual (R := R) a i).totalDegree ≤ #S :=
  (totalDegree_finsetProd_le fun i _ => totalDegree_pmDual_le a i).trans_eq (by simp)

private theorem pmLit_add_pmDual (a : E → Bool) (i : E) :
    pmLit (R := R) a i + pmDual a i = 2 := by
  dsimp only [pmDual, pmLit]
  by_cases h : a i <;> simp [h] <;> ring

private theorem pmLit_mul_pmDual (a : E → Bool) (i : E) :
    pmLit (R := R) a i * pmDual a i = (-1) * (X i ^ 2 - 1) := by
  dsimp only [pmDual, pmLit]
  by_cases h : a i <;> simp [h] <;> ring

private theorem pmLit_sq_sub_two (a : E → Bool) (i : E) :
    pmLit (R := R) a i ^ 2 - C (2 : R) * pmLit a i = 1 * (X i ^ 2 - 1) := by
  dsimp only [pmLit]
  cases a i <;> simp only [↓reduceIte, Bool.false_eq_true, map_ofNat] <;> ring

private theorem pmDual_sq_sub_two (a : E → Bool) (i : E) :
    pmDual (R := R) a i ^ 2 - C (2 : R) * pmDual a i = 1 * (X i ^ 2 - 1) :=
  pmLit_sq_sub_two (fun j => !a j) i

private theorem X_mul_pmDual_sub (a : E → Bool) (i : E) :
    X i * pmDual (R := R) a i - C ((-1 : R) ^ (a i).toNat) * pmDual a i =
      C ((-1 : R) ^ (a i).toNat) * (X i ^ 2 - 1) := by
  dsimp only [pmDual, pmLit]
  by_cases h : a i <;> simp [h] <;> ring

private theorem prod_mul_sub_C_mul_prod_mem_eqIdeal {G : Set (MvPolynomial E R)}
    (f g : E → MvPolynomial E R) (c : E → R) {S : Finset E}
    (hf : ∀ i ∈ S, (f i).totalDegree ≤ 1) (hg : ∀ i ∈ S, (g i).totalDegree ≤ 1)
    (hfg : ∀ i ∈ S, f i * g i - C (c i) * g i ∈ eqIdeal G 2) :
    (∏ i ∈ S, f i) * (∏ i ∈ S, g i) - C (∏ i ∈ S, c i) * (∏ i ∈ S, g i) ∈
      eqIdeal G (2 * #S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zero_mem]
  | insert x t hx ih =>
    have hgx := hg x (mem_insert_self x t)
    have hft : ∀ i ∈ t, (f i).totalDegree ≤ 1 := fun i hi => hf i (mem_insert_of_mem hi)
    have hgt : ∀ i ∈ t, (g i).totalDegree ≤ 1 := fun i hi => hg i (mem_insert_of_mem hi)
    have hprod_deg : ((∏ i ∈ t, f i) * ∏ i ∈ t, g i).totalDegree ≤ 2 * #t :=
      (totalDegree_mul _ _).trans <|
        (add_le_add (totalDegree_finsetProd_le hft) (totalDegree_finsetProd_le hgt)).trans_eq
          (by simp [two_mul])
    have hid : (∏ i ∈ insert x t, f i) * (∏ i ∈ insert x t, g i) -
          C (∏ i ∈ insert x t, c i) * (∏ i ∈ insert x t, g i) =
        ((∏ i ∈ t, f i) * ∏ i ∈ t, g i) * (f x * g x - C (c x) * g x) +
          (C (c x) * g x) * ((∏ i ∈ t, f i) * (∏ i ∈ t, g i) -
            C (∏ i ∈ t, c i) * (∏ i ∈ t, g i)) := by
      rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.prod_insert hx, C_mul]
      ring
    rw [hid, Finset.card_insert_of_notMem hx]
    refine add_mem
      (eqIdeal_mono Set.Subset.rfl (by omega)
        (mul_mem_eqIdeal _ (hfg x (mem_insert_self x t))))
      (eqIdeal_mono Set.Subset.rfl ?_
        (mul_mem_eqIdeal _ (ih hft hgt fun i hi => hfg i (mem_insert_of_mem hi))))
    have : (C (c x) * g x).totalDegree ≤ 1 := (totalDegree_C_mul_le _ _).trans hgx
    omega

section Mix

variable [DecidableEq E]

private noncomputable def pmMix (a : E → Bool) (B T : Finset E) : MvPolynomial E R :=
  ∏ i ∈ B, if i ∈ T then pmLit a i else pmDual a i

private theorem totalDegree_pmMix_le (a : E → Bool) (B T : Finset E) :
    (pmMix (R := R) a B T).totalDegree ≤ #B := by
  total_degree [pmMix, pmLit, pmDual]

private theorem sum_pmMix (a : E → Bool) (B : Finset E) :
    ∑ T ∈ B.powerset, pmMix (R := R) a B T = C ((2 : R) ^ #B) := by
  have hprod : ∏ i ∈ B, (pmLit (R := R) a i + pmDual a i) = C ((2 : R) ^ #B) := by
    rw [prod_congr rfl fun i _ => pmLit_add_pmDual a i, prod_const, map_pow, map_ofNat]
  rw [← hprod, Finset.prod_add]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [pmMix, Finset.prod_ite, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 (mem_powerset.1 hT), ← Finset.sdiff_eq_filter]

private theorem eqIdeal_pmMix_sq_sub {F : List (MvPolynomial E R)}
    (hX : ∀ i, X i ^ 2 - 1 ∈ F) (a : E → Bool) (B T : Finset E) :
    pmMix (R := R) a B T ^ 2 - C ((2 : R) ^ #B) * pmMix a B T ∈
      eqIdeal {g | g ∈ F} (2 * #B) := by
  let g : E → MvPolynomial E R := fun i => if i ∈ T then pmLit a i else pmDual a i
  have hg : ∀ i ∈ B, (g i).totalDegree ≤ 1 := fun i _ => by
    dsimp only [g]
    split_ifs
    · exact totalDegree_pmLit_le a i
    · exact totalDegree_pmDual_le a i
  have h := prod_mul_sub_C_mul_prod_mem_eqIdeal (G := {g | g ∈ F}) g g (fun _ => 2) (S := B)
    hg hg fun i _ => by
      dsimp only [g]
      split_ifs
      · rw [← sq, pmLit_sq_sub_two]
        exact mul_mem_eqIdeal_of_mem (hX i) (by total_degree)
      · rw [← sq, pmDual_sq_sub_two]
        exact mul_mem_eqIdeal_of_mem (hX i) (by total_degree)
  simpa only [pmMix, ← sq, Finset.prod_const] using h

private theorem eqIdeal_pmLit_mul_pmMix {F : List (MvPolynomial E R)}
    (hX : ∀ i, X i ^ 2 - 1 ∈ F) (a : E → Bool) {B T : Finset E} {i : E} (hi : i ∈ B) :
    pmLit (R := R) a i * pmMix a B T -
        (if i ∈ T then C (2 : R) * pmMix a B T else 0) ∈
      eqIdeal {g | g ∈ F} (#B + 1) := by
  let g : E → MvPolynomial E R := fun j => if j ∈ T then pmLit a j else pmDual a j
  let rest : MvPolynomial E R := ∏ j ∈ B.erase i, g j
  have hmix : pmMix (R := R) a B T = g i * rest := (Finset.mul_prod_erase B g hi).symm
  have hrest_deg : rest.totalDegree ≤ #B - 1 := by
    refine (totalDegree_finsetProd_le (g := fun _ => 1) fun j _ => ?_).trans_eq ?_
    · dsimp only [g]
      split_ifs
      · exact totalDegree_pmLit_le a j
      · exact totalDegree_pmDual_le a j
    · simp [card_erase_of_mem hi]
  have hid : pmLit (R := R) a i * pmMix a B T -
        (if i ∈ T then C (2 : R) * pmMix a B T else 0) =
      ((if i ∈ T then (1 : MvPolynomial E R) else -1) * rest) * (X i ^ 2 - 1) := by
    rw [hmix]
    dsimp only [g]
    split_ifs
    · calc pmLit a i * (pmLit a i * rest) - C (2 : R) * (pmLit a i * rest)
          = (pmLit a i ^ 2 - C (2 : R) * pmLit a i) * rest := by ring
        _ = (1 * (X i ^ 2 - 1)) * rest := by rw [pmLit_sq_sub_two]
        _ = (1 * rest) * (X i ^ 2 - 1) := by ring
    · calc pmLit a i * (pmDual a i * rest) - 0
          = (pmLit a i * pmDual a i) * rest := by ring
        _ = ((-1) * (X i ^ 2 - 1)) * rest := by rw [pmLit_mul_pmDual]
        _ = ((-1) * rest) * (X i ^ 2 - 1) := by ring
  rw [hid]
  refine mul_mem_eqIdeal_of_mem (hX i) ?_
  have hBpos : 1 ≤ #B := card_pos.2 ⟨i, hi⟩
  have hsign : (if i ∈ T then (1 : MvPolynomial E R) else -1).totalDegree = 0 := by
    split_ifs <;> simp
  have hX2 : (X i ^ 2 - 1 : MvPolynomial E R).totalDegree ≤ 2 := by total_degree
  have hmr : ((if i ∈ T then (1 : MvPolynomial E R) else -1) * rest).totalDegree ≤ #B - 1 :=
    (totalDegree_mul _ _).trans (by rw [hsign, zero_add]; exact hrest_deg)
  exact (totalDegree_mul _ _).trans ((add_le_add hmr hX2).trans (by omega))

private theorem eqIdeal_sum_pmLit_mul_pmMix {F : List (MvPolynomial E R)}
    (hX : ∀ i, X i ^ 2 - 1 ∈ F) (a : E → Bool) {B T : Finset E} (hT : T ⊆ B) :
    (∑ i ∈ B, pmLit (R := R) a i) * pmMix a B T - C (2 * (#T : R)) * pmMix a B T ∈
      eqIdeal {g | g ∈ F} (#B + 1) := by
  have hsum_rhs : C (2 * (#T : R)) * pmMix (R := R) a B T =
      ∑ i ∈ B, if i ∈ T then C (2 : R) * pmMix a B T else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hT,
      Finset.sum_const, nsmul_eq_mul]
    simp only [map_mul, map_ofNat, map_natCast]
    ring
  rw [Finset.sum_mul, hsum_rhs, ← Finset.sum_sub_distrib]
  exact sum_mem fun i hi => eqIdeal_pmLit_mul_pmMix hX a hi

omit [DecidableEq E] in
private theorem eqIdeal_prod_X_mul_pmDual {F : List (MvPolynomial E R)}
    (hX : ∀ i, X i ^ 2 - 1 ∈ F) (a : E → Bool) (S : Finset E) :
    (∏ i ∈ S, X i) * (∏ i ∈ S, pmDual (R := R) a i) -
        C ((-1 : R) ^ (parityOn S a).toNat) * ∏ i ∈ S, pmDual a i ∈
      eqIdeal {g | g ∈ F} (2 * #S) := by
  classical
  have hprod : ∏ i ∈ S, (-1 : R) ^ (a i).toNat = (-1 : R) ^ (parityOn S a).toNat := by
    induction S using Finset.induction_on with
    | empty => simp [parityOn]
    | insert x t hx ih =>
      rw [Finset.prod_insert hx, ih]
      conv_rhs => rw [parityOn_eq_sum, Finset.sum_insert hx, ← parityOn_eq_sum, Bool.add_eq_xor]
      cases a x <;> cases parityOn t a <;> simp
  rw [← hprod]
  exact prod_mul_sub_C_mul_prod_mem_eqIdeal (fun i => X i) (pmDual a)
    (fun i => (-1 : R) ^ (a i).toNat)
    (fun i _ => totalDegree_X_le i) (fun i _ => totalDegree_pmDual_le a i)
    fun i _ => by
      rw [X_mul_pmDual_sub]
      exact mul_mem_eqIdeal_of_mem (hX i) (by total_degree)

private theorem clause_exclude_toPoly (B : Finset E) (a : E → Bool) :
    ((Clause.exclude B a).toIneq.toPoly : MvPolynomial E R) =
      (∑ i ∈ B, if a i then (1 - X i : MvPolynomial E R) else X i) - 1 := by
  have hfin : (Clause.exclude B a).toFinset = B.image fun i => (i, !a i) := by
    ext ⟨i, s⟩
    simp only [List.mem_toFinset, Clause.mem_exclude, mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨hi, hs⟩ => ⟨i, hi, rfl, hs.symm⟩, fun ⟨_, hi, rfl, hs⟩ => ⟨hi, hs.symm⟩⟩
  have hinj : Function.Injective fun i : E => (i, !a i) := fun _ _ h => congrArg Prod.fst h
  rw [Clause.toPoly_toIneq, hfin, Finset.sum_image fun _ _ _ _ h => hinj h]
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
    rw [scaleSubst_X 1 i, Nat.sub_self, pow_zero, C_1, one_mul]
  · simp only [pmLit, hi, ↓reduceIte]
    rw [scaleSubst_one_sub_X (le_refl 1) i, Nat.sub_self, pow_zero, C_1, one_mul]

omit [DecidableEq E] in
private theorem eqIdeal_neg_two_prod_pmDual {F : List (MvPolynomial E R)}
    (hX : ∀ i, X i ^ 2 - 1 ∈ F) {B : Finset E} {b : Bool}
    (hb : ParitySystem.parityPoly R B b ∈ F) {a : E → Bool} (hneq : parityOn B a ≠ b) :
    -C (2 : R) * ∏ i ∈ B, pmDual a i ∈ eqIdeal {g | g ∈ F} (2 * #B) := by
  have hPD_deg := totalDegree_prod_pmDual_le (R := R) a B
  have hpar_deg := ParitySystem.totalDegree_parityPoly_le (R := R) B b
  convert sub_mem (C_mul_mem_eqIdeal ((-1 : R) ^ (!b).toNat) (eqIdeal_prod_X_mul_pmDual hX a B))
    (mul_mem_eqIdeal_of_mem (h := C ((-1 : R) ^ (!b).toNat) * ∏ i ∈ B, pmDual a i) hb
      (by total_degree [hPD_deg, hpar_deg])) using 1
  have hcoeff : (-1 : R) ^ (!b).toNat * ((-1 : R) ^ b.toNat - (-1 : R) ^ (parityOn B a).toNat) =
      -2 := by
    cases hb' : b <;> cases ha' : parityOn B a
    · exact absurd (ha'.trans hb'.symm) hneq
    · norm_num
    · norm_num
    · exact absurd (ha'.trans hb'.symm) hneq
  have hmul : (C ((-1 : R) ^ (!b).toNat) *
      (C ((-1 : R) ^ b.toNat) - C ((-1 : R) ^ (parityOn B a).toNat)) : MvPolynomial E R) =
      -C (2 : R) := by
    rw [← C_sub, ← C_mul, hcoeff, C_neg, map_ofNat]
  rw [ParitySystem.parityPoly]
  linear_combination (∏ i ∈ B, pmDual (R := R) a i) * hmul.symm

private theorem pmMix_term_mem_cone [LinearOrder R] [IsStrictOrderedRing R]
    {F : List (MvPolynomial E R)} (hX : ∀ i, X i ^ 2 - 1 ∈ F) {B T : Finset E}
    (hB : 1 ≤ #B) (hTB : T ⊆ B) {a : E → Bool}
    (hneg2 : -C (2 : R) * ∏ i ∈ B, pmDual a i ∈ eqIdeal {g | g ∈ F} (2 * #B)) :
    C ((2 : R) ^ #B) * ((∑ i ∈ B, pmLit (R := R) a i - C (2 : R)) * pmMix a B T) ∈
      cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * #B) := by
  have hsumL := eqIdeal_mono Set.Subset.rfl (by omega : #B + 1 ≤ 2 * #B)
    (eqIdeal_sum_pmLit_mul_pmMix (R := R) hX a hTB)
  by_cases hTe : T = ∅
  · subst hTe
    convert eqIdeal_le_cone (add_mem (C_mul_mem_eqIdeal ((2 : R) ^ #B) hsumL)
      (C_mul_mem_eqIdeal ((2 : R) ^ #B) hneg2)) using 1
    simp only [pmMix, notMem_empty, ↓reduceIte, card_empty, Nat.cast_zero, mul_zero, C_0,
      zero_mul, sub_zero]
    ring
  · have hTpos : 1 ≤ #T := card_pos.2 (ne_empty_iff_nonempty.1 hTe)
    convert add_mem_cone (eqIdeal_le_cone (C_mul_mem_eqIdeal ((2 : R) ^ #B) hsumL))
      (add_mem_cone (nonneg_mul_sq_mem_cone (by positivity : (0 : R) ≤ 2 * ((#T - 1 : ℕ) : R))
        (Nat.mul_le_mul_left 2 (totalDegree_pmMix_le a B T)))
        (eqIdeal_le_cone (neg_mem (C_mul_mem_eqIdeal (2 * ((#T - 1 : ℕ) : R))
          (eqIdeal_pmMix_sq_sub (R := R) hX a B T))))) using 1
    rw [Nat.cast_sub hTpos, Nat.cast_one]
    simp only [C_sub, C_mul, C_1, map_ofNat, map_natCast]
    ring

private theorem clause_exclude_mem_cone [LinearOrder R] [IsStrictOrderedRing R]
    {F : List (MvPolynomial E R)} (hX : ∀ i, X i ^ 2 - 1 ∈ F) {B : Finset E} (hB : 1 ≤ #B)
    {b : Bool} (hb : ParitySystem.parityPoly R B b ∈ F) {A : Finset E}
    (hneq : parityOn B (fun i => decide (i ∈ A)) ≠ b) :
    C ((2 : R) ^ (2 * #B)) *
        scaleSubst 1 (Clause.exclude B fun i => decide (i ∈ A)).toIneq.toPoly ∈
      cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * #B) := by
  let a : E → Bool := fun i => decide (i ∈ A)
  have hneg2 := eqIdeal_neg_two_prod_pmDual (R := R) hX hb hneq
  have hfin_eq : C ((2 : R) ^ (2 * #B)) * scaleSubst 1 (Clause.exclude B a).toIneq.toPoly =
      ∑ T ∈ B.powerset, C ((2 : R) ^ #B) * ((∑ i ∈ B, pmLit a i - C (2 : R)) * pmMix a B T) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_pmMix a B, scaleSubst_one_clause_exclude,
      two_mul, pow_add, C_mul]
    ring
  rw [hfin_eq]
  exact sum_mem_cone B.powerset fun T hT =>
    pmMix_term_mem_cone hX hB (mem_powerset.1 hT) hneg2

private theorem totalDegree_clause_exclude [Nontrivial R] {B : Finset E} (hB : 1 ≤ #B)
    (a : E → Bool) :
    ((Clause.exclude B a).toIneq.toPoly : MvPolynomial E R).totalDegree = 1 := by
  refine le_antisymm (Ineq.totalDegree_toPoly_le _) ?_
  obtain ⟨i₀, hi₀⟩ := card_pos.1 hB
  refine one_le_totalDegree_of_coeff_single_ne_zero (v := i₀) ?_
  rw [clause_exclude_toPoly, ← lcoeff_apply, map_sub, map_sum, lcoeff_apply, coeff_one,
    ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero), sub_zero,
    Finset.sum_eq_single i₀
      (fun i _ hne => by
        cases a i <;>
          simp [map_sub, coeff_one, coeff_X, Finsupp.single_left_inj one_ne_zero, hne.symm])
      (fun h => absurd hi₀ h)]
  cases a i₀ <;> simp [map_sub, coeff_one]

end Mix

private theorem one_le_card_incidence_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {ends : E → Sym2 V}
    (hG : (Multigraph.toSimpleGraph ends).Connected) (hV2 : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ #(Multigraph.incidence ends v) := by
  obtain ⟨w, hvw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hvw.symm
  | @cons _ u _ hadj _ =>
    obtain ⟨hvu, e, he⟩ := Multigraph.toSimpleGraph_adj.1 hadj
    exact card_pos.2 ⟨e, Multigraph.mem_incidence.2
      ⟨he ▸ Sym2.mem_mk_left v u, by rwa [he, Sym2.mk_isDiag_iff]⟩⟩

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
    rw [scaleSubst_X 1 v, Nat.sub_self, pow_zero, C_1, one_mul]
    simpa using box_pmLit_mem_cone hX hK v false
  · refine ⟨totalDegree_one_sub_X v, ?_⟩
    rw [scaleSubst_one_sub_X (le_refl 1) v, Nat.sub_self, pow_zero, C_1, one_mul]
    simpa using box_pmLit_mem_cone hX hK v true

private theorem scaleSubst_eqTerm_mem_cone [LinearOrder R] [IsStrictOrderedRing R]
    {F : List (MvPolynomial E R)} (hX : ∀ i, X i ^ 2 - 1 ∈ F) {K d : ℕ} (hK : 1 ≤ K)
    {q g : MvPolynomial E R} (hmem : g ∈ booleanAxioms E R) (hdegp : (q * g).totalDegree ≤ d) :
    C ((2 : R) ^ (2 * K * d)) * scaleSubst d (q * g) ∈
      cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * K * d) := by
  obtain ⟨e, rfl⟩ := mem_booleanAxioms.1 hmem
  by_cases hq : q = 0
  · simp [hq, zero_mem_cone]
  · have hdeg_ax : (X e ^ 2 - X e : MvPolynomial E R).totalDegree = 2 := totalDegree_X_sq_sub_X e
    have hne : (X e ^ 2 - X e : MvPolynomial E R) ≠ 0 := fun hz => by simp [hz] at hdeg_ax
    rw [totalDegree_mul_of_isDomain hq hne, hdeg_ax] at hdegp
    have hq_le : q.totalDegree ≤ d - 2 := by omega
    have hss : scaleSubst d (q * (X e ^ 2 - X e)) = scaleSubst (d - 2) q * (X e ^ 2 - 1) := by
      rw [show d = (d - 2) + 2 by omega, scaleSubst_mul hq_le hdeg_ax.le,
        scaleSubst_boolAxiom, Nat.add_sub_cancel]
    rw [hss, ← mul_assoc]
    refine mul_mem_cone_of_mem_E (hX e) ?_
    have hsd := (scaleSubst_totalDegree_le (d - 2) q).trans hq_le
    have hX2 : (X e ^ 2 - 1 : MvPolynomial E R).totalDegree ≤ 2 := by total_degree
    have hKd : d ≤ 2 * K * d := Nat.le_mul_of_pos_left d (by omega)
    exact (totalDegree_mul _ _).trans <|
      (add_le_add ((totalDegree_C_mul_le _ _).trans hsd) hX2).trans (by omega)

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
  have hbase_deg : (C t.weight * t.base ^ 2).totalDegree ≤ 2 * b :=
    (totalDegree_C_mul_le _ _).trans (totalDegree_pow _ _)
  have hprod_deg : (∏ f ∈ t.factors, f).totalDegree ≤ s :=
    (totalDegree_finsetProd_le fun f hf => (hineq f (hfac hf)).1.le).trans_eq (by simp [s])
  have hs_le : s ≤ d := by omega
  have hpoly_eq : scaleSubst d t.toPoly =
      C ((2 : R) ^ (d - (2 * b + s))) *
        (C t.weight * (scaleSubst b t.base) ^ 2 * ∏ f ∈ t.factors, scaleSubst 1 f) := by
    have hsq : scaleSubst (2 * b) (C t.weight * t.base ^ 2) =
        C t.weight * (scaleSubst b t.base) ^ 2 := by
      rw [C_mul', map_smul, two_mul, sq, scaleSubst_mul le_rfl le_rfl, smul_eq_C_mul, ← sq]
    conv_lhs => rw [Summand.toPoly_def, show d = (2 * b + s) + (d - (2 * b + s)) by omega]
    rw [scaleSubst_shift ((totalDegree_mul _ _).trans (add_le_add hbase_deg hprod_deg)),
      scaleSubst_mul hbase_deg hprod_deg, hsq,
      scaleSubst_finsetProd_one t.factors fun f hf => (hineq f (hfac hf)).1.le]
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
    rw [hpoly_eq, hpow2, ← hprod_c, pow_add, C_mul, C_mul, C_mul]
    set P := ∏ f ∈ t.factors, scaleSubst 1 f
    set B := (scaleSubst b t.base) ^ 2
    ring
  rw [hfull]
  have hprod_sos := prod_mem_cone t.factors (fun _ => 2 * K) fun f hf => (hineq f (hfac hf)).2
  rw [Finset.sum_const, nsmul_eq_mul] at hprod_sos
  have hsq_sos := nonneg_mul_sq_mem_cone (I := (∅ : Set (MvPolynomial E R))) (E := {g | g ∈ F})
    (mul_nonneg hw (pow_nonneg (by norm_num : (0 : R) ≤ 2) (d - (2 * b + s) + 2 * K * (d - s))))
    (s := scaleSubst b t.base) le_rfl
  have hdeg_final : 2 * (scaleSubst b t.base).totalDegree + s * (2 * K) ≤ 2 * K * d :=
    calc 2 * (scaleSubst b t.base).totalDegree + s * (2 * K)
        ≤ 2 * b + 2 * K * s := by
          rw [mul_comm s (2 * K)]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (scaleSubst_totalDegree_le b t.base)) _
      _ ≤ 2 * K * (2 * b) + 2 * K * s :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) _
      _ = 2 * K * (2 * b + s) := (Nat.mul_add _ _ _).symm
      _ ≤ 2 * K * d := Nat.mul_le_mul_left _ hdegt
  exact cone_mono le_rfl le_rfl hdeg_final (mul_mem_cone hsq_sos hprod_sos)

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
  have hneg_sos : C ((2 : R) ^ (2 * K * d)) * scaleSubst d (-1 : MvPolynomial E R) ∈
      cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * K * d) :=
    cone_induction
      (P := fun p => C ((2 : R) ^ (2 * K * d)) * scaleSubst d p ∈
        cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * K * d))
      (fun hp hq => by rw [map_add, mul_add]; exact add_mem_cone hp hq)
      (fun hg hdg => scaleSubst_eqTerm_mem_cone hX hK hg hdg)
      (fun t hf hw hdt => scaleSubst_summand_mem_cone hK hineq_prop t hf hw hdt)
      (neg_one_mem_cone_iff.2 h)
  rw [map_neg, scaleSubst_one, mul_neg, ← C_mul, ← pow_add] at hneg_sos
  by_contra hlt
  have hlt' : ((2 * K * d : ℕ) : ℕ∞) < Multigraph.minBalancedCut ends := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using not_le.1 hlt
  have hnn := (ParitySystem.pseudoExpectation (R := R)
    (ParitySystem.not_derives_tseitin_empty_true (χ := χ) hG hV hlt')).psatz.nonneg_of_mem_cone
    hneg_sos
  rw [map_neg, PseudoExpectation.map_C] at hnn
  linarith [pow_pos (by norm_num : (0 : R) < 2) (2 * K * d + d)]

end TseitinProof

end SOS.Psatz

end PsatzTseitinLowerBound

end Cslib.Logic.PL
