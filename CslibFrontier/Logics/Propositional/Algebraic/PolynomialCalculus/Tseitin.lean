/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Tseitin
import CslibFrontier.Foundations.Data.Finset.SymmDiff
import CslibFrontier.Foundations.Data.Finsupp.OddSupport
import CslibFrontier.Logics.Propositional.Algebraic.CNF.Parity
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Polynomial calculus degree lower bound for Tseitin formulas

Let `ends : E → Sym2 V` be a connected multigraph and `χ : V → Bool` a charge with odd total. Over a
field `K` with `2 ≠ 0`, every polynomial calculus refutation of the Tseitin formula
`CNF.tseitinFormula ends χ`, given as its clause polynomials together with the Boolean axioms, has
degree at least `e(G) / 2`. Here `e(G)` (`Cslib.Multigraph.minBalancedCut`) is the expansion of
[Ben-Sasson and Wigderson][BenSassonWigderson2001], the least number of edges leaving a set of
between a third and two thirds of the vertices
(`Cslib.Logic.PL.Tseitin.minBalancedCut_le_two_mul_of_pc_refutableInDegree`). Since a
Nullstellensatz refutation of degree `d` gives a polynomial calculus refutation of degree `d`, the
same bound holds for the Nullstellensatz
(`Cslib.Logic.PL.Tseitin.minBalancedCut_le_two_mul_of_ns_refutableInDegree`). On expanders the
bound is linear in the number of vertices
(`CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.TseitinExpander`). The
sum-of-squares counterpart, for the `±1` encoding of the Tseitin parity system over strictly
ordered rings, is Grigoriev's bound `e(G) ≤ d`
(`Cslib.Logic.PL.Tseitin.minBalancedCut_le_of_sos_refutableInDegree`).

**Sources.** That Tseitin formulas are hard for polynomial calculus over fields of characteristic
other than `2` is due to
[Buss, Grigoriev, Impagliazzo and Pitassi][BussGrigorievImpagliazzoPitassi2001], and, for the
Nullstellensatz, to [Grigoriev][Grigoriev1998]. [Buss and Nordström, §7.5.4][BussNordstrom2021]
record this hardness qualitatively, citing the former, and describe the `R`-operator method for
degree lower bounds. The quantitative form `e(G) ≤ 2 d`, with the expansion of Ben-Sasson and
Wigderson, is the form proved here; it is not taken from a checked source statement. The theorem
numbers and constants of the two original papers have not been checked against a copy.

Both hypotheses are needed. In characteristic `2` the clause polynomials add up to `1`, which is a
refutation of degree the largest number of edges at a vertex
(`Cslib.Logic.PL.CNF.ns_refutableInDegree_tseitinFormula_of_charP_two`). On a disconnected
multigraph, an isolated vertex with charge `1` contributes the empty clause, a refutation of degree
`0`, while `e(G)` can be positive.

## Proof

The proof is by the invariant method (`Cslib.Logic.PL.PC.IsProof.mem_of_degree_le`). The change of
variables `x ↦ (1 - y) / 2` takes `{0, 1}` to `{1, -1}`. Call a set of edges `D` a *small cut* if
it is the edge cut of a set `U` of fewer than a third of the vertices; on a connected multigraph
`U` is then unique, and the *sign* of `D` is `(-1) ^ χ(U)`, where `χ(U)` is the total charge of
`U`. Other sets of edges have sign `0`. For a set of edges `T`, the *sign functional* at `T` sends
a monomial to the sign of the symmetric difference of `T` and its variables of odd degree. The
polynomials `p` such that, after the change of variables, the sign functionals at all sets of at
most `d` edges vanish on `p` form a subspace. If `2 d < e(G)`, it contains the inputs of degree at
most `d`: the Boolean axioms, and the clause polynomials, whose terms cancel in pairs (this is
where `2 ≠ 0` is used). It is closed under multiplication by a variable within degree `d`, by a
re-basing argument: signs of small cuts are multiplicative while the cuts stay below `e(G)`. It
does not contain `1`, on which the sign functional at `∅` is `1`. So there is no refutation of
degree `d`.

## Main results

* `Cslib.Logic.PL.Tseitin.minBalancedCut_le_two_mul_of_pc_refutableInDegree`: over a field with
  `2 ≠ 0`, on a connected multigraph, polynomial calculus refutations of a Tseitin formula have
  degree at least `e(G) / 2`.
* `Cslib.Logic.PL.Tseitin.minBalancedCut_le_two_mul_of_ns_refutableInDegree`: the same bound for
  Nullstellensatz refutations.

## References

* [S. Buss, D. Grigoriev, R. Impagliazzo, T. Pitassi, *Linear gaps between degrees for the
  polynomial calculus modulo distinct primes*][BussGrigorievImpagliazzoPitassi2001]
* [S. Buss, J. Nordström, *Proof complexity and SAT solving*, §7.5.4][BussNordstrom2021]
* [D. Grigoriev, *Tseitin's tautologies and lower bounds for Nullstellensatz
  proofs*][Grigoriev1998]
* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow — resolution made
  simple*][BenSassonWigderson2001]
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset MvPolynomial Cslib.Logic.PL.Algebraic Cslib.ForMathlib.Finsupp
open scoped symmDiff

variable {V E K : Type*} [Field K]

/-! ### Signs -/

/-- The sign `(-1) ^ b` of a bit. -/
private def boolSign (b : Bool) : K := cond b (-1) 1

private theorem boolSign_xor (a b : Bool) :
    (boolSign (a ^^ b) : K) = boolSign a * boolSign b := by
  cases a <;> cases b <;> simp [boolSign]

/-- The product of the signs of the bits of `y` in `B` is the sign of their parity. -/
private theorem prod_boolSign (B : Finset E) (y : E → Bool) :
    ∏ i ∈ B, (boolSign (y i) : K) = boolSign (parityOn B y) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [boolSign]
  | insert i B hi ih => rw [prod_insert hi, ih, parityOn_insert hi, boolSign_xor]

/-! ### Signs of small cuts -/

section Cut

variable [Fintype V] [DecidableEq V] [Fintype E] {ends : E → Sym2 V} {χ : V → Bool}

/-- `D` is the edge cut of `U`, a set of fewer than a third of the vertices. -/
private def IsSmallCut (ends : E → Sym2 V) (D : Finset E) (U : Finset V) : Prop :=
  3 * #U < Fintype.card V ∧ Multigraph.edgeCut ends U = D

open scoped Classical in
/-- The sign of a set of edges `D`: if `D` is the edge cut of a set `U` of fewer than a third of
the vertices, the sign `(-1) ^ χ(U)` of the total charge of `U`; otherwise `0`. On a connected
multigraph such a `U` is unique (`Cslib.Logic.PL.Tseitin.eq_of_isSmallCut`). -/
private noncomputable def cutSign (ends : E → Sym2 V) (χ : V → Bool) (D : Finset E) : K :=
  if h : ∃ U, IsSmallCut ends D U then boolSign (parityOn h.choose χ) else 0

private theorem cutSign_of_not {D : Finset E} (h : ¬ ∃ U, IsSmallCut ends D U) :
    (cutSign ends χ D : K) = 0 := by
  simp only [cutSign, h, dite_false]

/-- The symmetric difference of two sets of fewer than a third of the vertices has at most two
thirds of the vertices. -/
private theorem three_mul_card_symmDiff_le {U₁ U₂ : Finset V} (h₁ : 3 * #U₁ < Fintype.card V)
    (h₂ : 3 * #U₂ < Fintype.card V) : 3 * #(U₁ ∆ U₂) ≤ 2 * Fintype.card V := by
  linarith [card_symmDiff_le U₁ U₂]

/-- On a connected multigraph, two sets of fewer than a third of the vertices with the same edge
cut are equal. -/
private theorem eq_of_isSmallCut (hG : (Multigraph.toSimpleGraph ends).Connected) {D : Finset E}
    {U₁ U₂ : Finset V} (h₁ : IsSmallCut ends D U₁) (h₂ : IsSmallCut ends D U₂) : U₁ = U₂ := by
  classical
  exact (Multigraph.eq_empty_or_eq_univ_of_edgeCut_eq_empty hG (S := U₁ ∆ U₂)
    (by rw [Multigraph.edgeCut_symmDiff, h₁.2, h₂.2, symmDiff_self, bot_eq_empty])).elim
    symmDiff_eq_empty.1 fun h => by
      linarith [three_mul_card_symmDiff_le h₁.1 h₂.1, h ▸ card_univ (α := V), h₁.1]

private theorem cutSign_of_isSmallCut (hG : (Multigraph.toSimpleGraph ends).Connected)
    {D : Finset E} {U : Finset V} (hU : IsSmallCut ends D U) :
    (cutSign ends χ D : K) = boolSign (parityOn U χ) := by
  simp only [cutSign, show ∃ U, IsSmallCut ends D U from ⟨U, hU⟩, ↓reduceDIte]
  rw [eq_of_isSmallCut hG (Exists.choose_spec _) hU]

variable [DecidableEq E]

private theorem card_symmDiff_lt_of_le {A B : Finset E} {a b d : ℕ}
    (hA : #A ≤ a) (hB : #B ≤ b) (hab : a + b ≤ 2 * d)
    (hd : ((2 * d : ℕ) : ℕ∞) < Multigraph.minBalancedCut ends) :
    (#(A ∆ B) : ℕ∞) < Multigraph.minBalancedCut ends :=
  (Nat.cast_le.2 ((card_symmDiff_le A B).trans (by omega))).trans_lt hd

/-- **Signs of small cuts are multiplicative.** If `D₂` is a small cut and fewer than `e(G)` edges
lie in `D₁` and in `D₁ ∆ D₂`, the sign of `D₁ ∆ D₂` is the product of the signs. Both sides vanish
when `D₁` is not a small cut. -/
private theorem cutSign_symmDiff (hG : (Multigraph.toSimpleGraph ends).Connected)
    {D₁ D₂ : Finset E} {U₂ : Finset V} (h₂ : IsSmallCut ends D₂ U₂)
    (hD₁ : (#D₁ : ℕ∞) < Multigraph.minBalancedCut ends)
    (hD : (#(D₁ ∆ D₂) : ℕ∞) < Multigraph.minBalancedCut ends) :
    (cutSign ends χ (D₁ ∆ D₂) : K) = cutSign ends χ D₁ * cutSign ends χ D₂ := by
  have : Nonempty V := hG.nonempty
  have step {A : Finset E} {U : Finset V} (hU : IsSmallCut ends A U)
      (hA : (#(A ∆ D₂) : ℕ∞) < Multigraph.minBalancedCut ends) :
      IsSmallCut ends (A ∆ D₂) (U ∆ U₂) :=
    ⟨Multigraph.three_mul_card_lt_of_card_edgeCut_lt (ends := ends) (S := U ∆ U₂)
      (by rwa [Multigraph.edgeCut_symmDiff, hU.2, h₂.2]) (three_mul_card_symmDiff_le hU.1 h₂.1),
      by rw [Multigraph.edgeCut_symmDiff, hU.2, h₂.2]⟩
  rcases em (∃ U₁, IsSmallCut ends D₁ U₁) with ⟨U₁, h₁⟩ | h₁
  · rw [cutSign_of_isSmallCut hG h₂, cutSign_of_isSmallCut hG (step h₁ hD),
      cutSign_of_isSmallCut hG h₁, parityOn_symmDiff, boolSign_xor]
  · rw [cutSign_of_not h₁, zero_mul, cutSign_of_not fun ⟨U, hU⟩ => h₁ ⟨U ∆ U₂,
      symmDiff_symmDiff_cancel_right D₂ D₁ ▸ step hU (by rwa [symmDiff_symmDiff_cancel_right])⟩]

end Cut

/-! ### The change of variables `x ↦ (1 - y) / 2` -/

/-- The change of variables `x ↦ (1 - y) / 2` from `{0, 1}` to `{1, -1}`. -/
private noncomputable def toSign : MvPolynomial E K →ₐ[K] MvPolynomial E K :=
  aeval fun i => C 2⁻¹ * (1 - X i)

private theorem toSign_X (i : E) : (toSign (X i) : MvPolynomial E K) = C 2⁻¹ * (1 - X i) :=
  aeval_X _ i

private theorem C_inv_two_mul_two (h2 : (2 : K) ≠ 0) :
    (C 2⁻¹ : MvPolynomial E K) * 2 = 1 := by
  rw [← map_ofNat C 2, ← C_mul, inv_mul_cancel₀ h2, C_1]

/-! ### The sign functionals -/

section Functional

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {ends : E → Sym2 V}
  {χ : V → Bool}

/-- The sign functional at `T`: the linear functional sending each monomial `m` to the sign of
`oddSupport m ∆ T`. -/
private noncomputable def signFunctional (ends : E → Sym2 V) (χ : V → Bool) (T : Finset E) :
    MvPolynomial E K →ₗ[K] K :=
  (basisMonomials E K).constr K fun m => cutSign ends χ (oddSupport m ∆ T)

private theorem signFunctional_C_mul (T : Finset E) (c : K) (p : MvPolynomial E K) :
    signFunctional ends χ T (C c * p) = c * signFunctional ends χ T p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

private theorem signFunctional_monomial (T : Finset E) (m : E →₀ ℕ) (c : K) :
    signFunctional ends χ T (monomial m c) = c * cutSign ends χ (oddSupport m ∆ T) := by
  rw [show monomial m c = c • basisMonomials E K m by simp [coe_basisMonomials, smul_monomial],
    map_smul, signFunctional, Module.Basis.constr_basis, smul_eq_mul]

/-- Multiplying by a variable shifts the sign functional. -/
private theorem signFunctional_X_mul (T : Finset E) (e : E) (q : MvPolynomial E K) :
    signFunctional ends χ T (X e * q) = signFunctional ends χ (T ∆ {e}) q := by
  rw [q.as_sum, mul_sum, map_sum, map_sum]
  exact sum_congr rfl fun m _ => by
    rw [X, monomial_mul_monomial, one_mul, signFunctional_monomial, signFunctional_monomial,
      oddSupport_add, oddSupport_single_one, symmDiff_comm {e} (oddSupport m), symmDiff_assoc,
      symmDiff_comm {e} T]

/-- **Re-basing.** Let every monomial of `q` have at most `k` variables of odd degree, where
`k + 1 ≤ d` and `2 d < e(G)`. If the sign functionals at all sets of at most `d` edges vanish on
`q`, then so do those at sets of `d + 1` edges. -/
private theorem signFunctional_eq_zero (hG : (Multigraph.toSimpleGraph ends).Connected)
    {d k : ℕ} (hd : ((2 * d : ℕ) : ℕ∞) < Multigraph.minBalancedCut ends) (hk : k + 1 ≤ d)
    {q : MvPolynomial E K} (hq : ∀ m ∈ q.support, #(oddSupport m) ≤ k)
    (h0 : ∀ A : Finset E, #A ≤ d → signFunctional ends χ A q = 0) {T : Finset E}
    (hT : #T ≤ d + 1) : signFunctional ends χ T q = 0 := by
  rcases em (∃ m₀ ∈ q.support, ∃ U₀, IsSmallCut ends (oddSupport m₀ ∆ T) U₀) with
    ⟨m₀, hm₀, U₀, hU₀⟩ | hex
  · rw [← zero_mul (cutSign ends χ (oddSupport m₀ ∆ T) : K),
      ← h0 _ ((hq m₀ hm₀).trans (by omega)), q.as_sum, map_sum, map_sum, sum_mul]
    exact sum_congr rfl fun m hm => by
      rw [signFunctional_monomial, signFunctional_monomial, mul_assoc,
        ← cutSign_symmDiff hG hU₀ (card_symmDiff_lt_of_le (hq m hm) (hq m₀ hm₀) (by omega) hd)
          (by simpa only [symmDiff_assoc, symmDiff_symmDiff_cancel_left] using
            card_symmDiff_lt_of_le (hq m hm) hT (by omega) hd),
        symmDiff_assoc, symmDiff_symmDiff_cancel_left]
  · exact (q.as_sum ▸ map_sum (signFunctional ends χ T) _ _).trans <| sum_eq_zero fun m hm => by
      rw [signFunctional_monomial, cutSign_of_not fun h => hex ⟨m, hm, h⟩, mul_zero]

/-- The sign functionals vanish on the Boolean axioms after the change of variables. -/
private theorem signFunctional_toSign_boolAxiom (h2 : (2 : K) ≠ 0) (T : Finset E) (e : E) :
    signFunctional ends χ T (toSign (boolAxiom e : MvPolynomial E K)) = 0 := by
  rw [show toSign (boolAxiom e : MvPolynomial E K) = C (2⁻¹ * 2⁻¹) * (X e * (X e * 1) - 1) by
    rw [boolAxiom, map_sub, map_pow, toSign_X, C_mul]
    linear_combination (1 - X e) * C 2⁻¹ * C_inv_two_mul_two (E := E) h2,
    signFunctional_C_mul, map_sub, signFunctional_X_mul, signFunctional_X_mul,
    symmDiff_symmDiff_cancel_right, sub_self, mul_zero]

/-- The sign functionals at sets of at most `d` edges vanish on the clauses of the parity
constraint at a vertex `v` after the change of variables, when `v` has at most `d` edges and
`2 d < e(G)`. This is where the characteristic matters: the terms cancel in pairs, and `2 ≠ 0`
turns `2 S = 0` into `S = 0`. -/
private theorem signFunctional_toSign_exclude (h2 : (2 : K) ≠ 0)
    (hG : (Multigraph.toSimpleGraph ends).Connected) (hV : 2 ≤ Fintype.card V) {d : ℕ}
    (hd : ((2 * d : ℕ) : ℕ∞) < Multigraph.minBalancedCut ends) {v : V} {B : Finset E}
    (hBv : Multigraph.incidence ends v = B) {y : E → Bool} (hy : parityOn B y ≠ χ v)
    (hB : #B ≤ d) {T : Finset E} (hT : #T ≤ d) :
    signFunctional ends χ T (toSign ((Clause.exclude B y).toBoolPoly K)) = 0 := by
  rw [Clause.toBoolPoly_exclude, map_prod, prod_congr rfl fun i _ => show
      toSign (if y i then X i else 1 - X i : MvPolynomial E K) =
        C 2⁻¹ * (1 + C (boolSign (y i)) * X i) by
      cases y i <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_add, map_neg, map_one,
        toSign_X, boolSign, Bool.cond_false, Bool.cond_true, neg_one_mul, sub_eq_add_neg]
      linear_combination -C_inv_two_mul_two (E := E) h2,
    prod_mul_distrib, prod_const, prod_one_add, ← C_pow, signFunctional_C_mul, map_sum,
    sum_congr rfl fun t _ => by
      rw [prod_mul_distrib, ← map_prod, signFunctional_C_mul, show (∏ i ∈ t,
        (X i : MvPolynomial E K)) = monomial _ 1 from (monomial_sum_one t _).symm,
        signFunctional_monomial, one_mul, oddSupport_sum_single, prod_boolSign]]
  refine mul_eq_zero_of_right _ ?_
  have : Nonempty V := hG.nonempty
  have hcutv : Multigraph.edgeCut ends {v} = B := by rw [Multigraph.edgeCut_singleton, hBv]
  have hv : IsSmallCut ends B {v} := ⟨Multigraph.three_mul_card_lt_of_card_edgeCut_lt
    (hcutv ▸ (Nat.cast_le.2 (by omega : #B ≤ 2 * d)).trans_lt hd)
    (card_singleton v ▸ by omega), hcutv⟩
  have hflip {t} (ht : t ⊆ B) :
      boolSign (parityOn (B \ t) y) * (cutSign ends χ ((B \ t) ∆ T) : K) =
        -(boolSign (parityOn t y) * cutSign ends χ (t ∆ T)) := by
    rw [← symmDiff_of_le ht, parityOn_symmDiff, boolSign_xor, symmDiff_right_comm,
      cutSign_symmDiff hG hv (card_symmDiff_lt_of_le (card_le_card ht) hT (by omega) hd)
        ((symmDiff_right_comm t B T).symm ▸ symmDiff_of_le ht ▸
          card_symmDiff_lt_of_le (card_le_card sdiff_subset) hT (by omega) hd),
      cutSign_of_isSmallCut hG hv, parityOn_singleton, mul_assoc,
      mul_left_comm (boolSign (parityOn B y)), ← boolSign_xor, Bool.xor_iff_ne.2 hy]
    simp [boolSign]
  refine sum_involution (fun t _ => B \ t)
    (fun t ht => by rw [hflip (mem_powerset.1 ht), add_neg_cancel])
    (fun t ht hn he => hn ((mul_eq_zero.1 ((two_mul _).trans
      (eq_neg_iff_add_eq_zero.1 (by simpa [he] using hflip (mem_powerset.1 ht))))).resolve_left h2))
    (fun _ _ => mem_powerset.2 sdiff_subset)
    fun t ht => Finset.sdiff_sdiff_eq_self (mem_powerset.1 ht)

/-- The polynomials on which, after the change of variables, the sign functionals at all sets of at
most `d` edges vanish. -/
private noncomputable def invariant (K : Type*) [Field K] (ends : E → Sym2 V) (χ : V → Bool)
    (d : ℕ) : Submodule K (MvPolynomial E K) where
  carrier := {p | ∀ T : Finset E, #T ≤ d → signFunctional ends χ T (toSign p) = 0}
  add_mem' {p q} hp hq T hT := by rw [map_add, map_add, hp T hT, hq T hT, add_zero]
  zero_mem' T _ := by rw [map_zero, map_zero]
  smul_mem' c p hp T hT := by rw [map_smul, map_smul, hp T hT, smul_zero]

end Functional

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {ends : E → Sym2 V}
  {χ : V → Bool}

/-- **The polynomial calculus degree lower bound for Tseitin formulas.** Over a field of
characteristic other than `2`, on a connected multigraph with at least two vertices, every
polynomial calculus refutation of a Tseitin formula has degree at least half the expansion `e(G)`.
That such formulas are hard over these fields is due to
[Buss, Grigoriev, Impagliazzo and Pitassi][BussGrigorievImpagliazzoPitassi2001], and is recorded
qualitatively in [Buss and Nordström, §7.5.4][BussNordstrom2021]; the quantitative form
`e(G) ≤ 2 d` is the one proved here, not a checked source statement. -/
theorem minBalancedCut_le_two_mul_of_pc_refutableInDegree (h2 : (2 : K) ≠ 0)
    (hG : (Multigraph.toSimpleGraph ends).Connected) (hV : 2 ≤ Fintype.card V) {d : ℕ}
    (h : PC.RefutableInDegree ((CNF.tseitinFormula ends χ).toBoolPolys K ++ boolAxioms E K) d) :
    Multigraph.minBalancedCut ends ≤ 2 * d := by
  by_contra! hd
  have hd' : ((2 * d : ℕ) : ℕ∞) < Multigraph.minBalancedCut ends := by simpa using hd
  obtain ⟨ls, hls, h1, hdeg⟩ := h
  have h0 := hls.mem_of_degree_le hdeg (invariant K ends χ d) (fun f hf hfd T hT => by
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨_, hc, rfl⟩ := List.mem_map.1 hf
      obtain ⟨_, hv⟩ := CNF.mem_tseitinFormula.1 hc
      obtain ⟨_, hA, rfl⟩ := List.mem_map.1 hv
      exact signFunctional_toSign_exclude h2 hG hV hd' rfl (mem_filter.1 (mem_toList.1 hA)).2
        (by rwa [Clause.totalDegree_toBoolPoly_exclude] at hfd) hT
    · exact (mem_boolAxioms.1 hf).elim fun e he => he ▸ signFunctional_toSign_boolAxiom h2 T e)
    (fun e p hp hpd T hT => (eq_or_ne p 0).elim (fun h => by simp [h]) fun hp0 => by
      rw [totalDegree_mul_of_isDomain (X_ne_zero e) hp0, totalDegree_X, add_comm] at hpd
      have hzero A (hA : #A ≤ d + 1) := signFunctional_eq_zero hG hd' hpd (fun m hm =>
        ((card_oddSupport_le_degree m).trans (le_totalDegree hm)).trans (by total_degree [toSign]))
        hp hA
      rw [map_mul, toSign_X, mul_assoc, sub_mul, one_mul, signFunctional_C_mul, map_sub,
        signFunctional_X_mul, hzero T (by omega),
        hzero _ ((card_symmDiff_le T {e}).trans (card_singleton e ▸ Nat.add_le_add_right hT 1)),
        sub_self, mul_zero]) 1 h1 ∅ (Nat.zero_le d)
  rw [map_one, ← C_1, C_apply, signFunctional_monomial, one_mul, oddSupport_zero, symmDiff_self,
    bot_eq_empty, cutSign_of_isSmallCut hG
      ⟨card_empty ▸ by omega, Multigraph.edgeCut_empty ends⟩, parityOn_empty] at h0
  exact one_ne_zero h0

/-- **The Nullstellensatz degree lower bound for Tseitin formulas.** Over a field of characteristic
other than `2`, on a connected multigraph with at least two vertices, every Nullstellensatz
refutation of a Tseitin formula has degree at least half the expansion `e(G)`. Linear
Nullstellensatz degree lower bounds for Tseitin formulas are due to [Grigoriev][Grigoriev1998];
only the title and venue of that paper have been checked, not its constant, and the quantitative
form `e(G) ≤ 2 d` is the one proved here. -/
theorem minBalancedCut_le_two_mul_of_ns_refutableInDegree (h2 : (2 : K) ≠ 0)
    (hG : (Multigraph.toSimpleGraph ends).Connected) (hV : 2 ≤ Fintype.card V) {d : ℕ}
    (h : NS.RefutableInDegree ((CNF.tseitinFormula ends χ).toBoolPolys K ++ boolAxioms E K) d) :
    Multigraph.minBalancedCut ends ≤ 2 * d :=
  minBalancedCut_le_two_mul_of_pc_refutableInDegree h2 hG hV (PC.RefutableInDegree.of_ns h)

end Cslib.Logic.PL.Tseitin
