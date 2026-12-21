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
  | empty => exact ⟨∅, Multigraph.edgeCut_empty ends, parityOn_empty χ, card_empty ▸ (by omega)⟩
  | mem he hS =>
    obtain ⟨v, hmk⟩ := mem_tseitin.1 he
    cases hmk
    exact ⟨{v}, Multigraph.edgeCut_singleton ends v, parityOn_singleton v χ,
      Multigraph.three_mul_card_lt_of_card_edgeCut_lt
        (Multigraph.edgeCut_singleton ends v ▸ (Nat.cast_le.2 hS).trans_lt hd)
        (card_singleton v ▸ (by omega))⟩
  | symmDiff _ _ hST ih₁ ih₂ =>
    obtain ⟨U₁, rfl, rfl, h₁⟩ := ih₁
    obtain ⟨U₂, rfl, rfl, h₂⟩ := ih₂
    exact ⟨U₁ ∆ U₂, Multigraph.edgeCut_symmDiff ends U₁ U₂, parityOn_symmDiff U₁ U₂ χ,
      Multigraph.three_mul_card_lt_of_card_edgeCut_lt
        (Multigraph.edgeCut_symmDiff ends U₁ U₂ ▸ (Nat.cast_le.2 hST).trans_lt hd)
        ((Nat.mul_le_mul_left 3 (card_symmDiff_le U₁ U₂)).trans (by omega))⟩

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

private theorem scaleSubst_one (D : ℕ) :
    scaleSubst D (1 : MvPolynomial σ R) = C ((2 : R) ^ D) := by
  simpa [C_1, monomial_zero'] using scaleSubst_monomial (σ := σ) (R := R) D 0 1

private theorem scaleSubst_X (D : ℕ) (v : σ) :
    scaleSubst D (X v : MvPolynomial σ R) = C ((2 : R) ^ (D - 1)) * (1 - X v) := by
  simpa [X, Finsupp.prod_single_index] using scaleSubst_monomial (R := R) D (Finsupp.single v 1) 1

private theorem scaleSubst_one_sub_X {D : ℕ} (hD : 1 ≤ D) (v : σ) :
    scaleSubst D (1 - X v : MvPolynomial σ R) = C ((2 : R) ^ (D - 1)) * (1 + X v) := by
  have h2 : (2 : R) ^ D = (2 : R) ^ (D - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hD]
  rw [map_sub, scaleSubst_one, scaleSubst_X, h2, C_mul, map_ofNat]
  ring

private theorem scaleSubst_totalDegree_le (D : ℕ) (p : MvPolynomial σ R) :
    (scaleSubst D p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  total_degree [scaleSubst_monomial, Finsupp.prod]

private theorem scaleSubst_shift {D k : ℕ} {p : MvPolynomial σ R} (hp : p.totalDegree ≤ D) :
    scaleSubst (D + k) p = C ((2 : R) ^ k) * scaleSubst D p := by
  rw [p.as_sum, map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun α hα => ?_
  have : α.degree ≤ D := (le_totalDegree hα).trans hp
  rw [scaleSubst_monomial, scaleSubst_monomial, show D + k - α.degree = k + (D - α.degree) by omega,
    pow_add]
  simp only [C_mul]
  ring

private theorem scaleSubst_mul {d₁ d₂ : ℕ} {p q : MvPolynomial σ R}
    (hp : p.totalDegree ≤ d₁) (hq : q.totalDegree ≤ d₂) :
    scaleSubst (d₁ + d₂) (p * q) = scaleSubst d₁ p * scaleSubst d₂ q := by
  rw [p.as_sum, q.as_sum, sum_mul_sum, map_sum, map_sum, map_sum, sum_mul_sum]
  refine sum_congr rfl fun α hα => (map_sum _ _ _).trans <| sum_congr rfl fun β hβ => ?_
  have : α.degree ≤ d₁ := (le_totalDegree hα).trans hp
  have : β.degree ≤ d₂ := (le_totalDegree hβ).trans hq
  rw [monomial_mul_monomial, scaleSubst_monomial, scaleSubst_monomial, scaleSubst_monomial,
    map_add, show d₁ + d₂ - (α.degree + β.degree) = (d₁ - α.degree) + (d₂ - β.degree) by omega,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), pow_add]
  simp only [C_mul]
  ring

private theorem scaleSubst_finsetProd_one (S : Finset (MvPolynomial σ R))
    (hS : ∀ f ∈ S, f.totalDegree ≤ 1) :
    scaleSubst (#S) (∏ f ∈ S, f) = ∏ f ∈ S, scaleSubst 1 f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [scaleSubst_one]
  | insert a t ha ih =>
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha, Nat.add_comm #t 1,
      scaleSubst_mul (hS a (mem_insert_self a t))
        (by total_degree [fun f (hf : f ∈ t) => hS f (mem_insert_of_mem hf)]),
      ih fun f hf => hS f (mem_insert_of_mem hf)]

private theorem scaleSubst_boolAxiom (v : σ) :
    scaleSubst 2 (X v ^ 2 - X v : MvPolynomial σ R) = X v ^ 2 - 1 := by
  rw [map_sub, sq, scaleSubst_mul (d₁ := 1) (d₂ := 1) (totalDegree_X_le v) (totalDegree_X_le v),
    scaleSubst_shift (D := 1) (k := 1) (totalDegree_X_le v), scaleSubst_X]
  simp only [Nat.sub_self, pow_zero, C_1, one_mul, pow_one, map_ofNat]
  ring

end ScaleSubst

namespace SOS.Psatz

section TseitinProof

variable {E R : Type*} [CommRing R]

private theorem C_mul_mem_eqIdeal {G : Set (MvPolynomial E R)} {d : ℕ} (c : R)
    {p : MvPolynomial E R} (hp : p ∈ eqIdeal G d) : C c * p ∈ eqIdeal G d :=
  eqIdeal_mono Set.Subset.rfl (by rw [totalDegree_C, zero_add]) (mul_mem_eqIdeal (C c) hp)

private noncomputable def pmLit (s : Bool) (i : E) : MvPolynomial E R :=
  if s then 1 + X i else 1 - X i

private theorem totalDegree_pmLit_le (s : Bool) (i : E) :
    (pmLit (R := R) s i).totalDegree ≤ 1 := by
  total_degree [pmLit]

private theorem pmLit_add_not (s : Bool) (i : E) :
    pmLit (R := R) s i + pmLit (!s) i = 2 := by
  cases s <;>
    simp only [pmLit, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;> ring

private theorem X_mul_pmLit_not (s : Bool) (i : E) :
    X i * pmLit (R := R) (!s) i - C ((-1 : R) ^ s.toNat) * pmLit (!s) i =
      C ((-1 : R) ^ s.toNat) * (X i ^ 2 - 1) := by
  cases s <;> simp only [pmLit, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
    Bool.toNat_true, Bool.toNat_false, pow_one, pow_zero, C_1, map_neg] <;> ring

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
    have hft := fun i hi => hf i (mem_insert_of_mem hi)
    have hgt := fun i hi => hg i (mem_insert_of_mem hi)
    rw [prod_insert hx, prod_insert hx, prod_insert hx, C_mul, card_insert_of_notMem hx]
    convert add_mem
      (eqIdeal_mono Set.Subset.rfl (d' := 2 * (#t + 1))
        (Nat.add_le_add_right (by total_degree [hft, hgt] : _ ≤ 2 * #t) 2)
        (mul_mem_eqIdeal ((∏ i ∈ t, f i) * ∏ i ∈ t, g i) (hfg x (mem_insert_self x t))))
      (eqIdeal_mono Set.Subset.rfl (d' := 2 * (#t + 1))
        ((Nat.add_le_add_right (by total_degree [hg x (mem_insert_self x t)] : _ ≤ 1) _).trans
          (by omega))
        (mul_mem_eqIdeal (C (c x) * g x)
          (ih hft hgt fun i hi => hfg i (mem_insert_of_mem hi)))) using 1
    ring

section Mix

variable [DecidableEq E]

private noncomputable def pmMix (a : E → Bool) (B T : Finset E) : MvPolynomial E R :=
  ∏ i ∈ B, pmLit (if i ∈ T then a i else !a i) i

private theorem totalDegree_pmMix_le (a : E → Bool) (B T : Finset E) :
    (pmMix (R := R) a B T).totalDegree ≤ #B := by
  total_degree [pmMix, pmLit]

private theorem sum_pmMix (a : E → Bool) (B : Finset E) :
    ∑ T ∈ B.powerset, pmMix (R := R) a B T = C ((2 : R) ^ #B) := by
  rw [show C ((2 : R) ^ #B) = ∏ i ∈ B, (pmLit (R := R) (a i) i + pmLit (!a i) i) by
    rw [prod_congr rfl fun i _ => pmLit_add_not (a i) i, prod_const, map_pow, map_ofNat], prod_add]
  refine sum_congr rfl fun T hT => ?_
  rw [pmMix, prod_congr rfl fun i _ => apply_ite (fun s => pmLit (R := R) s i) _ _ _, prod_ite,
    filter_mem_eq_inter, inter_eq_right.2 (mem_powerset.1 hT), ← sdiff_eq_filter]

private theorem eqIdeal_pmMix_sq_sub {F : List (MvPolynomial E R)}
    (hX : ∀ i, X i ^ 2 - 1 ∈ F) (a : E → Bool) (B T : Finset E) :
    pmMix (R := R) a B T ^ 2 - C ((2 : R) ^ #B) * pmMix a B T ∈
      eqIdeal {g | g ∈ F} (2 * #B) := by
  let g : E → MvPolynomial E R := fun i => pmLit (if i ∈ T then a i else !a i) i
  simpa only [pmMix, ← sq, prod_const] using
    prod_mul_sub_C_mul_prod_mem_eqIdeal (G := {g | g ∈ F}) g g (fun _ => 2) (S := B)
      (fun i _ => totalDegree_pmLit_le _ i) (fun i _ => totalDegree_pmLit_le _ i) fun i _ => by
        convert mul_mem_eqIdeal_of_mem (E := {g | g ∈ F}) (d := 2) (h := 1)
          (hX i) (by total_degree) using 1
        dsimp only [g]
        cases (if i ∈ T then a i else !a i) <;>
          simp only [pmLit, ↓reduceIte, Bool.false_eq_true, map_ofNat] <;> ring

private theorem eqIdeal_pmLit_mul_pmMix {F : List (MvPolynomial E R)}
    (hX : ∀ i, X i ^ 2 - 1 ∈ F) (a : E → Bool) {B T : Finset E} {i : E} (hi : i ∈ B) :
    pmLit (R := R) (a i) i * pmMix a B T -
        (if i ∈ T then C (2 : R) * pmMix a B T else 0) ∈
      eqIdeal {g | g ∈ F} (#B + 1) := by
  let rest : MvPolynomial E R := ∏ j ∈ B.erase i, pmLit (if j ∈ T then a j else !a j) j
  have hrest : rest.totalDegree ≤ #B - 1 :=
    (totalDegree_finsetProd_le fun _ _ => totalDegree_pmLit_le _ _).trans_eq
      (by simp [card_erase_of_mem hi])
  have hBpos : 1 ≤ #B := card_pos.2 ⟨i, hi⟩
  convert mul_mem_eqIdeal_of_mem (E := {g | g ∈ F}) (d := #B + 1)
    (h := (if i ∈ T then (1 : MvPolynomial E R) else -1) * rest) (hX i)
    (by total_degree [hrest]) using 1
  rw [show pmMix (R := R) a B T = pmLit (if i ∈ T then a i else !a i) i * rest from
    (mul_prod_erase B _ hi).symm]
  by_cases hiT : i ∈ T <;> cases a i <;>
    simp only [hiT, ↓reduceIte, pmLit, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      map_ofNat] <;> ring

private theorem eqIdeal_sum_pmLit_mul_pmMix {F : List (MvPolynomial E R)}
    (hX : ∀ i, X i ^ 2 - 1 ∈ F) (a : E → Bool) {B T : Finset E} (hT : T ⊆ B) :
    (∑ i ∈ B, pmLit (R := R) (a i) i) * pmMix a B T - C (2 * (#T : R)) * pmMix a B T ∈
      eqIdeal {g | g ∈ F} (#B + 1) := by
  rw [sum_mul, show C (2 * (#T : R)) * pmMix (R := R) a B T =
      ∑ i ∈ B, if i ∈ T then C (2 : R) * pmMix a B T else 0 by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hT, sum_const, nsmul_eq_mul]
    simp only [map_mul, map_ofNat, map_natCast]
    ring, ← sum_sub_distrib]
  exact sum_mem fun i hi => eqIdeal_pmLit_mul_pmMix hX a hi

omit [DecidableEq E] in
private theorem eqIdeal_prod_X_mul_pmDual {F : List (MvPolynomial E R)}
    (hX : ∀ i, X i ^ 2 - 1 ∈ F) (a : E → Bool) (S : Finset E) :
    (∏ i ∈ S, X i) * (∏ i ∈ S, pmLit (R := R) (!a i) i) -
        C ((-1 : R) ^ (parityOn S a).toNat) * ∏ i ∈ S, pmLit (!a i) i ∈
      eqIdeal {g | g ∈ F} (2 * #S) := by
  classical
  have hprod : ∏ i ∈ S, (-1 : R) ^ (a i).toNat = (-1 : R) ^ (parityOn S a).toNat := by
    induction S using Finset.induction_on with
    | empty => simp [parityOn]
    | insert x t hx ih =>
      rw [prod_insert hx, ih]
      conv_rhs => rw [parityOn_eq_sum, sum_insert hx, ← parityOn_eq_sum, Bool.add_eq_xor]
      cases a x <;> cases parityOn t a <;> simp
  rw [← hprod]
  exact prod_mul_sub_C_mul_prod_mem_eqIdeal X (fun i => pmLit (!a i) i)
    (fun i => (-1 : R) ^ (a i).toNat)
    (fun i _ => totalDegree_X_le i) (fun i _ => totalDegree_pmLit_le _ i) fun i _ =>
    X_mul_pmLit_not (R := R) (a i) i ▸ mul_mem_eqIdeal_of_mem (hX i) (by total_degree)

private theorem clause_exclude_toPoly (B : Finset E) (a : E → Bool) :
    ((Clause.exclude B a).toIneq.toPoly : MvPolynomial E R) =
      (∑ i ∈ B, if a i then (1 - X i : MvPolynomial E R) else X i) - 1 := by
  rw [Clause.toPoly_toIneq,
    show (Clause.exclude B a).toFinset = B.image fun i => (i, !a i) from
      Finset.ext fun ⟨_, _⟩ => by simp [Clause.mem_exclude, eq_comm],
    sum_image fun _ _ _ _ h => congrArg Prod.fst h]
  exact congrArg (· - 1) (sum_congr rfl fun i _ => by cases a i <;> simp)

private theorem scaleSubst_one_clause_exclude (B : Finset E) (a : E → Bool) :
    scaleSubst (R := R) 1 (Clause.exclude B a).toIneq.toPoly =
      (∑ i ∈ B, pmLit (a i) i) - C (2 : R) := by
  rw [clause_exclude_toPoly, map_sub, map_sum, scaleSubst_one, pow_one]
  exact congrArg (· - C 2) (sum_congr rfl fun i _ => by
    cases a i <;> simp [pmLit, scaleSubst_X, scaleSubst_one_sub_X])

omit [DecidableEq E] in
private theorem eqIdeal_neg_two_prod_pmDual {F : List (MvPolynomial E R)}
    (hX : ∀ i, X i ^ 2 - 1 ∈ F) {B : Finset E} {b : Bool}
    (hb : ParitySystem.parityPoly R B b ∈ F) {a : E → Bool} (hneq : parityOn B a ≠ b) :
    -C (2 : R) * ∏ i ∈ B, pmLit (!a i) i ∈ eqIdeal {g | g ∈ F} (2 * #B) := by
  have hPD : (∏ i ∈ B, pmLit (R := R) (!a i) i).totalDegree ≤ #B := by total_degree [pmLit]
  convert sub_mem (C_mul_mem_eqIdeal ((-1 : R) ^ (!b).toNat) (eqIdeal_prod_X_mul_pmDual hX a B))
    (mul_mem_eqIdeal_of_mem (h := C ((-1 : R) ^ (!b).toNat) * ∏ i ∈ B, pmLit (!a i) i) hb
      (by total_degree [hPD, ParitySystem.totalDegree_parityPoly_le (R := R) B b])) using 1
  rw [ParitySystem.parityPoly]
  cases b <;> cases ha' : parityOn B a <;> simp_all [map_ofNat] <;> ring

private theorem pmMix_term_mem_cone [LinearOrder R] [IsStrictOrderedRing R]
    {F : List (MvPolynomial E R)} (hX : ∀ i, X i ^ 2 - 1 ∈ F) {B T : Finset E}
    (hB : 1 ≤ #B) (hTB : T ⊆ B) {a : E → Bool}
    (hneg2 : -C (2 : R) * ∏ i ∈ B, pmLit (!a i) i ∈ eqIdeal {g | g ∈ F} (2 * #B)) :
    C ((2 : R) ^ #B) * ((∑ i ∈ B, pmLit (R := R) (a i) i - C (2 : R)) * pmMix a B T) ∈
      cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * #B) := by
  have hsumL := eqIdeal_mono Set.Subset.rfl (by omega : #B + 1 ≤ 2 * #B)
    (eqIdeal_sum_pmLit_mul_pmMix (R := R) hX a hTB)
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · convert eqIdeal_le_cone (C_mul_mem_eqIdeal ((2 : R) ^ #B) (add_mem hsumL hneg2)) using 1
    simp only [pmMix, notMem_empty, ↓reduceIte, card_empty, Nat.cast_zero, mul_zero, C_0,
      zero_mul, sub_zero]
    ring
  · convert add_mem_cone (eqIdeal_le_cone (C_mul_mem_eqIdeal ((2 : R) ^ #B) hsumL))
      (add_mem_cone (nonneg_mul_sq_mem_cone (by positivity : (0 : R) ≤ 2 * ((#T - 1 : ℕ) : R))
        (Nat.mul_le_mul_left 2 (totalDegree_pmMix_le a B T)))
        (eqIdeal_le_cone (neg_mem (C_mul_mem_eqIdeal (2 * ((#T - 1 : ℕ) : R))
          (eqIdeal_pmMix_sq_sub (R := R) hX a B T))))) using 1
    simp only [Nat.cast_sub (card_pos.2 hTne), Nat.cast_one, C_sub, C_mul, C_1, map_ofNat,
      map_natCast]
    ring

private theorem clause_exclude_mem_cone [LinearOrder R] [IsStrictOrderedRing R]
    {F : List (MvPolynomial E R)} (hX : ∀ i, X i ^ 2 - 1 ∈ F) {B : Finset E} (hB : 1 ≤ #B)
    {b : Bool} (hb : ParitySystem.parityPoly R B b ∈ F) {A : Finset E}
    (hneq : parityOn B (fun i => decide (i ∈ A)) ≠ b) :
    C ((2 : R) ^ (2 * #B)) *
        scaleSubst 1 (Clause.exclude B fun i => decide (i ∈ A)).toIneq.toPoly ∈
      cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * #B) := by
  let a : E → Bool := fun i => decide (i ∈ A)
  rw [show C ((2 : R) ^ (2 * #B)) * scaleSubst 1 (Clause.exclude B a).toIneq.toPoly =
      ∑ T ∈ B.powerset, C ((2 : R) ^ #B) * ((∑ i ∈ B, pmLit (a i) i - C (2 : R)) * pmMix a B T) by
    rw [← mul_sum, ← mul_sum, sum_pmMix a B, scaleSubst_one_clause_exclude, two_mul, pow_add, C_mul]
    ring]
  exact sum_mem_cone B.powerset fun T hT =>
    pmMix_term_mem_cone hX hB (mem_powerset.1 hT) (eqIdeal_neg_two_prod_pmDual hX hb hneq)

private theorem totalDegree_clause_exclude [Nontrivial R] {B : Finset E} (hB : 1 ≤ #B)
    (a : E → Bool) :
    ((Clause.exclude B a).toIneq.toPoly : MvPolynomial E R).totalDegree = 1 := by
  obtain ⟨i₀, hi₀⟩ := card_pos.1 hB
  refine le_antisymm (Ineq.totalDegree_toPoly_le _)
    (one_le_totalDegree_of_coeff_single_ne_zero (v := i₀) ?_)
  rw [clause_exclude_toPoly, ← lcoeff_apply, map_sub, map_sum, lcoeff_apply, coeff_one,
    ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero), sub_zero,
    sum_eq_single i₀ (fun i _ hne => by
      cases a i <;> simp [coeff_one, coeff_X, Finsupp.single_left_inj one_ne_zero, hne.symm])
      (fun h => absurd hi₀ h)]
  cases a i₀ <;> simp [coeff_one]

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

private theorem C_two_pow_mul_mem_cone_of_le [LinearOrder R] [IsStrictOrderedRing R]
    {I S : Set (MvPolynomial E R)} {m n d₁ d₂ : ℕ} {p : MvPolynomial E R}
    (hmn : m ≤ n) (hd : d₁ ≤ d₂) (hp : C ((2 : R) ^ m) * p ∈ cone I S d₁) :
    C ((2 : R) ^ n) * p ∈ cone I S d₂ := by
  rw [show (2 : R) ^ n = (2 : R) ^ (n - m) * (2 : R) ^ m by
    rw [← pow_add, Nat.sub_add_cancel hmn], C_mul, mul_assoc, ← smul_eq_C_mul]
  exact cone_mono le_rfl le_rfl hd (smul_mem_cone (by positivity) hp)

private theorem box_pmLit_mem_cone [LinearOrder R] [IsStrictOrderedRing R]
    {F : List (MvPolynomial E R)} (hX : ∀ i, X i ^ 2 - 1 ∈ F) {K : ℕ} (hK : 1 ≤ K)
    (v : E) (s : Bool) :
    C ((2 : R) ^ (2 * K)) * pmLit s v ∈
      cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * K) := by
  refine C_two_pow_mul_mem_cone_of_le (m := 1) (d₁ := 2) (by omega) (by omega) ?_
  convert add_mem_cone (nonneg_mul_sq_mem_cone (I := ∅) (E := {g | g ∈ F}) (d := 2) zero_le_one
      (Nat.mul_le_mul_left 2 (totalDegree_pmLit_le s v)))
    (mul_mem_cone_of_mem_E (I := ∅) (E := {g | g ∈ F}) (d := 2) (h := -1) (hX v)
      (by total_degree)) using 1
  cases s <;>
    simp only [pmLit, ↓reduceIte, Bool.false_eq_true, C_1, one_mul, pow_one, map_ofNat] <;> ring

private theorem tseitin_cnfIneqs_prop {V : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [LinearOrder R] [IsStrictOrderedRing R] {ends : E → Sym2 V} {K : ℕ}
    (hK : 1 ≤ K) (hinc_pos : ∀ v, 1 ≤ #(Multigraph.incidence ends v))
    (hdeg : ∀ v, #(Multigraph.incidence ends v) ≤ K) (χ : V → Bool) :
    ∀ f ∈ cnfIneqs (CNF.tseitinFormula ends χ),
      f.totalDegree = 1 ∧
        C ((2 : R) ^ (2 * K)) * scaleSubst 1 f ∈
          cone (∅ : Set (MvPolynomial E R)) {g | g ∈ (ParitySystem.tseitin ends χ).toPolys R}
            (2 * K) := by
  have hX := ParitySystem.X_sq_sub_one_mem_toPolys (R := R) (ParitySystem.tseitin ends χ)
  refine (forall_mem_cnfIneqs_iff (R := R) (φ := CNF.tseitinFormula ends χ)).2 ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hc
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hv
    exact ⟨totalDegree_clause_exclude (hinc_pos v) _,
      C_two_pow_mul_mem_cone_of_le (Nat.mul_le_mul_left 2 (hdeg v)) (Nat.mul_le_mul_left 2 (hdeg v))
        (clause_exclude_mem_cone hX (hinc_pos v)
          (ParitySystem.parityPoly_mem_toPolys (ParitySystem.incidence_mem_tseitin v))
          (mem_filter.1 (mem_toList.1 hA)).2)⟩
  · exact fun v => ⟨totalDegree_X v, by
      simpa [scaleSubst_X, pmLit] using box_pmLit_mem_cone hX hK v false⟩
  · exact fun v => ⟨totalDegree_one_sub_X v, by
      simpa [scaleSubst_one_sub_X le_rfl, pmLit] using box_pmLit_mem_cone hX hK v true⟩

private theorem scaleSubst_eqTerm_mem_cone [LinearOrder R] [IsStrictOrderedRing R]
    {F : List (MvPolynomial E R)} (hX : ∀ i, X i ^ 2 - 1 ∈ F) {K d : ℕ} (hK : 1 ≤ K)
    {q g : MvPolynomial E R} (hmem : g ∈ booleanAxioms E R) (hdegp : (q * g).totalDegree ≤ d) :
    C ((2 : R) ^ (2 * K * d)) * scaleSubst d (q * g) ∈
      cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * K * d) := by
  obtain ⟨e, rfl⟩ := mem_booleanAxioms.1 hmem
  rcases eq_or_ne q 0 with rfl | hq
  · simp [zero_mem_cone]
  · have hax : (X e ^ 2 - X e : MvPolynomial E R).totalDegree = 2 := totalDegree_X_sq_sub_X e
    rw [totalDegree_mul_of_isDomain hq (fun hz => by simp [hz] at hax), hax] at hdegp
    rw [show scaleSubst d (q * (X e ^ 2 - X e)) = scaleSubst (d - 2) q * (X e ^ 2 - 1) by
        rw [← scaleSubst_boolAxiom, ← scaleSubst_mul (by omega : q.totalDegree ≤ d - 2) hax.le,
          Nat.sub_add_cancel (by omega)],
      ← mul_assoc]
    have hsd := scaleSubst_totalDegree_le (d - 2) q
    have hKd : d ≤ 2 * K * d := Nat.le_mul_of_pos_left d (by omega)
    exact mul_mem_cone_of_mem_E (hX e) (by total_degree [hsd])

private theorem scaleSubst_summand_mem_cone [LinearOrder R] [IsStrictOrderedRing R]
    {F : List (MvPolynomial E R)} {I : Set (MvPolynomial E R)} {K d : ℕ} (hK : 1 ≤ K)
    (hineq : ∀ f ∈ I, f.totalDegree = 1 ∧
      C ((2 : R) ^ (2 * K)) * scaleSubst 1 f ∈
        cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * K))
    (t : Summand E R) (hfac : ↑t.factors ⊆ I) (hw : 0 ≤ t.weight) (hdegt : t.degree ≤ d) :
    C ((2 : R) ^ (2 * K * d)) * scaleSubst d t.toPoly ∈
      cone (∅ : Set (MvPolynomial E R)) {g | g ∈ F} (2 * K * d) := by
  have hfac1 : ∀ f ∈ t.factors, f.totalDegree = 1 := fun f hf => (hineq f (hfac hf)).1
  rw [Summand.degree_def, sum_congr rfl hfac1, sum_const, smul_eq_mul, mul_one] at hdegt
  have hprod_deg : (∏ f ∈ t.factors, f).totalDegree ≤ #t.factors :=
    (totalDegree_finsetProd_le fun f hf => (hfac1 f hf).le).trans_eq (by simp)
  have hss : scaleSubst d t.toPoly =
      C ((2 : R) ^ (d - (2 * t.base.totalDegree + #t.factors))) *
        (C t.weight * scaleSubst t.base.totalDegree t.base ^ 2 *
          ∏ f ∈ t.factors, scaleSubst 1 f) := by
    conv_lhs => rw [Summand.toPoly_def, ← Nat.add_sub_of_le hdegt]
    rw [scaleSubst_shift (by total_degree [hprod_deg]),
      scaleSubst_mul (by total_degree) hprod_deg, C_mul' (a := t.weight), map_smul,
      two_mul t.base.totalDegree, sq, scaleSubst_mul le_rfl le_rfl, smul_eq_C_mul, ← sq,
      scaleSubst_finsetProd_one t.factors fun f hf => (hfac1 f hf).le]
  rw [hss, ← mul_assoc, ← C_mul, ← pow_add]
  refine C_two_pow_mul_mem_cone_of_le (m := 2 * K * #t.factors)
    (d₁ := 2 * (scaleSubst t.base.totalDegree t.base).totalDegree + #t.factors * (2 * K))
    (by nlinarith) (by nlinarith [scaleSubst_totalDegree_le t.base.totalDegree t.base]) ?_
  convert mul_mem_cone
    (nonneg_mul_sq_mem_cone hw (s := scaleSubst t.base.totalDegree t.base) le_rfl)
    (((sum_const (2 * K)).trans (smul_eq_mul #t.factors (2 * K))) ▸
      prod_mem_cone t.factors (fun _ => 2 * K) fun f hf => (hineq f (hfac hf)).2) using 1
  rw [prod_mul_distrib, prod_const, ← C_pow, ← pow_mul]
  ring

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
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card V)
  have hK : 1 ≤ K := (hinc_pos v₀).trans (hdeg v₀)
  by_contra hlt
  have hnn := (ParitySystem.pseudoExpectation (R := R)
    (ParitySystem.not_derives_tseitin_empty_true (χ := χ) hG hV
      (by exact_mod_cast not_le.1 hlt))).psatz.nonneg_of_mem_cone
    (by
      simpa only [map_neg, scaleSubst_one, mul_neg, ← C_mul, ← pow_add] using cone_induction
        (P := fun p => C ((2 : R) ^ (2 * K * d)) * scaleSubst d p ∈
          cone (∅ : Set (MvPolynomial E R)) {g | g ∈ (ParitySystem.tseitin ends χ).toPolys R}
            (2 * K * d))
        (fun hp hq => map_add (scaleSubst (σ := E) (R := R) d) _ _ ▸
          mul_add (C ((2 : R) ^ (2 * K * d)) : MvPolynomial E R) _ _ ▸ add_mem_cone hp hq)
        (fun hg hdg =>
          scaleSubst_eqTerm_mem_cone (ParitySystem.X_sq_sub_one_mem_toPolys _) hK hg hdg)
        (scaleSubst_summand_mem_cone hK (tseitin_cnfIneqs_prop hK hinc_pos hdeg χ))
        (neg_one_mem_cone_iff.2 h))
  rw [map_neg, PseudoExpectation.map_C] at hnn
  linarith [pow_pos (by norm_num : (0 : R) < 2) (2 * K * d + d)]

end TseitinProof

end SOS.Psatz

end PsatzTseitinLowerBound

end Cslib.Logic.PL
