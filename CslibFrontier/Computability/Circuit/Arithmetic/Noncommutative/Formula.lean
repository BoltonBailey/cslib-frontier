/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Weighted.Rat
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Palindrome
public import CslibFrontier.Computability.Circuit.Formula
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Nisan

/-!
# Non-commutative formulas: Nisan's rank bounds

An arithmetic formula `F` over `arithSignature K` computes, read in the free algebra
`FreeAlgebra K (Fin n)` with its inputs at the variables, a non-commutative polynomial
(`Cslib.Circuits.Formula.noncommPolynomial`). Its coefficients, as a series on words in the
variables, have a linear representation of dimension `2 * F.leafCount`, where `leafCount` counts
the input leaves and the constants: a variable is a series of dimension at most `2`, a constant
has dimension `1`, and sums and products add the dimensions
(`Cslib.Circuits.Formula.ratLe_coeff_noncommPolynomial`). Every Nisan matrix `M_{k,m}` of the
polynomial is a submatrix of the Hankel matrix of that series, so it has rank at most
`2 * F.leafCount`; for a polynomial homogeneous of degree `d`, the ranks of `M_0, …, M_d` add up
to at most `2 * F.leafCount`. With Nisan's theorem that the least size of a homogeneous layered ABP
is the sum of these ranks, a formula of `ℓ` leaves for a polynomial homogeneous of degree `d ≥ 1`
gives an ABP of at most `d * (ℓ + 1)` vertices, and the palindrome needs `n ^ m / 2` leaves.

## Main definitions

* `Cslib.Circuits.Formula.noncommPolynomial`: the non-commutative polynomial of a formula.

## Main results

* `Cslib.Circuits.Formula.ratLe_coeff_noncommPolynomial`: the coefficients of the polynomial of a
  formula have a linear representation of dimension `2 * F.leafCount`.
* `Cslib.Circuits.Formula.rank_nisanMatrix_le_two_mul_leafCount`: every Nisan matrix has rank at
  most `2 * F.leafCount`; `Cslib.Circuits.Formula.sum_rank_nisanMatrix_le_two_mul_leafCount`: the
  sum over `k ≤ d` for a homogeneous polynomial of degree `d`, and
  `Cslib.Circuits.Formula.sum_rank_nisanMatrix_le_two_mul_size_add_two` the same in the number of
  operation nodes, `2 * F.size + 2`.
* `Cslib.Circuits.Formula.exists_noncommABP_size_le`: Nisan's Lemma 1.1 ([Nisan1991NonCommutative],
  §2, p. 4): a homogeneous polynomial of degree `d ≥ 1` computed by a formula with `ℓ` leaves is
  computed by a homogeneous layered ABP with at most `d * (ℓ + 1)` vertices.
* `Cslib.Circuits.Formula.pow_le_two_mul_leafCount_of_eq_palindrome`: a formula computing the
  palindrome `Pal_{2m}` over `n` variables has `n ^ m ≤ 2 * ℓ` for its `ℓ` leaves; the lower-bound
  half of [Nisan1991NonCommutative], Theorem 4 (3), whose proof goes through Lemma 1.1.
* `Cslib.Circuits.Formula.pow_le_two_mul_leafCount_of_eq_doubled`: the same for the double
  `Doub_{2m}` of [Saptharishi2026Survey] (§11.1.2), which [Nisan1991NonCommutative] does not
  contain.

**Scope.** [Nisan1991NonCommutative], §2, allows addition, subtraction and multiplication at unit
cost, and its Definition 2 leaves the size measure `F(f)` informal. The proof sketch of Lemma 1.1
builds a non-homogeneous ABP with at most `F(f) + 1` vertices, which holds if `F(f)` counts the
leaves, and fails for a single variable if it counts operations (`B = 2`, `d (F + 1) = 1`). Here
`ℓ` is `Cslib.Circuits.Formula.leafCount`, which counts constants too. It is not
`Cslib.Circuits.Formula.leafSize`, which does not count constants: the linear representation of
a formula has a state for each constant, so the dimension bound is in the total number of leaves,
and a bound in `leafSize` would need the subformulas without input leaves to be folded into scalars,
which is not done here. `arithSignature` has no subtraction, so `x - y` is `x + (-1) * y`, with one
more leaf. The second stage of the sketch homogenizes the ABP with a blow-up by a factor of at most
`d`; the bound here has no such blow-up, since the representation gives the rank bound directly
(`Cslib.Circuits.Arithmetic.rank_nisanMatrix_le_card`). The statements are over every field, not the
reals; Lemma 1.1 excludes `d = 0`, as `Cslib.Circuits.Arithmetic.NoncommABP.isLeast_size` does,
because a degree-`0` ABP computes `1`. Theorem 4 of the source is over two variables and gives
`F(f_d) = 2 ^ Θ(d)`; the lower bound here is over `n` variables and explicit.

## References

* [N. Nisan, *Lower bounds for non-commutative computation*][Nisan1991NonCommutative], §2
  (Lemma 1.1) and §4.2 (Theorem 4).
* [R. Saptharishi, *A survey of lower bounds in arithmetic circuit
  complexity*][Saptharishi2026Survey], §11.1.2 (the double `Doub_{2m}`).
-/

public section

namespace Cslib.Circuits.Formula

open FreeAlgebra Cslib.Automata.Weighted Cslib.Circuits.Arithmetic

variable {K : Type*} {n : ℕ}

/-- Arithmetic operations have arity at most two. -/
private theorem arity_le_two (op : (arithSignature K).Op) : (arithSignature K).Arity op ≤ 2 := by
  cases op <;> simp [ArithOp.arity]

section Defs

variable [CommSemiring K]

/-- **The non-commutative polynomial of an arithmetic formula**: that of its circuit
(`Cslib.Circuits.Formula.toCircuit`), the formula evaluated in the free algebra
`FreeAlgebra K (Fin n)` at the variables, the constant symbol `a` denoting `algebraMap K _ a`.
Multiplication gates keep the order of their arguments. -/
noncomputable def noncommPolynomial (F : Formula (arithSignature K) n) : FreeAlgebra K (Fin n) :=
  F.toCircuit.noncommPolynomial 0

/-- The non-commutative polynomial of a formula is its evaluation in the free algebra. -/
theorem noncommPolynomial_eq_eval (F : Formula (arithSignature K) n) :
    F.noncommPolynomial =
      F.eval (arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin n)))) (ι K) := by
  rw [noncommPolynomial, Circuit.noncommPolynomial_eq_eval, eval_toCircuit]

/-- The polynomial of an input leaf is the variable. -/
@[simp] theorem noncommPolynomial_input (i : Fin n) :
    (Formula.input i : Formula (arithSignature K) n).noncommPolynomial = ι K i := by
  rw [noncommPolynomial_eq_eval]
  rfl

/-- The polynomial of a sum is the sum of the polynomials. -/
@[simp] theorem noncommPolynomial_add (args : Fin 2 → Formula (arithSignature K) n) :
    (Formula.gate ArithOp.add args).noncommPolynomial =
      (args 0).noncommPolynomial + (args 1).noncommPolynomial := by
  simp only [noncommPolynomial_eq_eval]
  rfl

/-- The polynomial of a product is the product of the polynomials, in the order of the gate. -/
@[simp] theorem noncommPolynomial_mul (args : Fin 2 → Formula (arithSignature K) n) :
    (Formula.gate ArithOp.mul args).noncommPolynomial =
      (args 0).noncommPolynomial * (args 1).noncommPolynomial := by
  simp only [noncommPolynomial_eq_eval]
  rfl

/-- The polynomial of a constant is the scalar. -/
@[simp] theorem noncommPolynomial_const (c : K) (args : Fin 0 → Formula (arithSignature K) n) :
    (Formula.gate (ArithOp.const c) args).noncommPolynomial =
      algebraMap K (FreeAlgebra K (Fin n)) c := by
  rw [noncommPolynomial_eq_eval]
  rfl

/-- The non-commutative polynomial of the circuit of a formula is that of the formula. -/
theorem noncommPolynomial_toCircuit (F : Formula (arithSignature K) n) :
    F.toCircuit.noncommPolynomial 0 = F.noncommPolynomial := by
  rw [noncommPolynomial]

end Defs

section Representation

variable [CommRing K]

/-- The coefficient series of a variable is the indicator of the one-letter word. -/
private theorem coeff_ofList_ι (i : Fin n) :
    (fun o : List (Fin n) => coeff (FreeMonoid.ofList o) (ι K i)) = Series.letter i := by
  classical
  funext o
  simp only [coeff_ι, Series.letter]
  rw [Finsupp.single_apply]
  exact if_congr ⟨fun h => (congrArg FreeMonoid.toList h), fun h => by rw [h]; rfl⟩ rfl rfl

/-- The coefficient series of a scalar is the scalar times the unit series. -/
private theorem coeff_ofList_algebraMap (c : K) :
    (fun o : List (Fin n) => coeff (FreeMonoid.ofList o) (algebraMap K (FreeAlgebra K (Fin n)) c)) =
      c • Series.one := by
  classical
  funext o
  simp only [coeff_algebraMap, Pi.smul_apply, Series.one, smul_eq_mul]
  rw [Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  exact if_congr ⟨fun h => (congrArg FreeMonoid.toList h), fun h => by rw [h]; rfl⟩ rfl rfl

/-- The coefficient series of a product is the Cauchy product of the coefficient series. -/
private theorem coeff_ofList_mul (a b : FreeAlgebra K (Fin n)) :
    (fun o : List (Fin n) => coeff (FreeMonoid.ofList o) (a * b)) =
      Series.mul (fun o => coeff (FreeMonoid.ofList o) a)
        fun o => coeff (FreeMonoid.ofList o) b := by
  funext o
  rw [coeff_mul]
  rfl

/-- **A formula of `ℓ` leaves has coefficients of dimension `2 ℓ`.** The coefficients of the
non-commutative polynomial of `F`, as a series on words in the variables, have a linear
representation of dimension at most `2 * F.leafCount`. -/
theorem ratLe_coeff_noncommPolynomial (F : Formula (arithSignature K) n) :
    RatLe (2 * F.leafCount)
      fun o : List (Fin n) => coeff (FreeMonoid.ofList o) F.noncommPolynomial := by
  induction F with
  | input i =>
    simp only [noncommPolynomial_input]
    rw [coeff_ofList_ι]
    exact (RatLe.letter i).mono (by simp)
  | gate op args ih =>
    cases op with
    | add =>
      simp only [noncommPolynomial_add, map_add]
      exact ((ih 0).add (ih 1)).mono (by simp [ArithOp.arity, Fin.sum_univ_two]; omega)
    | mul =>
      simp only [noncommPolynomial_mul]
      rw [coeff_ofList_mul]
      exact ((ih 0).mul (ih 1)).mono (by simp [ArithOp.arity, Fin.sum_univ_two]; omega)
    | const c =>
      simp only [noncommPolynomial_const]
      rw [coeff_ofList_algebraMap]
      exact (RatLe.one.smul c).mono (by simp [ArithOp.arity])

/-- **Every Nisan matrix of the polynomial of a formula has rank at most twice the number of
leaves.** -/
theorem rank_nisanMatrix_le_two_mul_leafCount [StrongRankCondition K]
    (F : Formula (arithSignature K) n) (k m : ℕ) :
    (nisanMatrix k m F.noncommPolynomial).rank ≤ 2 * F.leafCount := by
  obtain ⟨Q, _, r, hQ, hr⟩ := ratLe_coeff_noncommPolynomial F
  exact (rank_nisanMatrix_le_card hr k m).trans hQ

end Representation

section Field

variable [Field K]

/-- **The Nisan ranks of a homogeneous formula add up to at most twice its leaves.** If the
polynomial of `F` is homogeneous of degree `d`, then `∑_{k ≤ d} rank M_k ≤ 2 * F.leafCount`. -/
theorem sum_rank_nisanMatrix_le_two_mul_leafCount (F : Formula (arithSignature K) n) {d : ℕ}
    (hd : F.noncommPolynomial.IsHomogeneous d) :
    ∑ k ∈ Finset.range (d + 1), (nisanMatrix k (d - k) F.noncommPolynomial).rank ≤
      2 * F.leafCount := by
  obtain ⟨Q, _, r, hQ, hr⟩ := ratLe_coeff_noncommPolynomial F
  exact (sum_rank_nisanMatrix_le_card hr hd).trans hQ

/-- The same bound in the size of the formula: `∑_{k ≤ d} rank M_k ≤ 2 * F.size + 2`. -/
theorem sum_rank_nisanMatrix_le_two_mul_size_add_two (F : Formula (arithSignature K) n) {d : ℕ}
    (hd : F.noncommPolynomial.IsHomogeneous d) :
    ∑ k ∈ Finset.range (d + 1), (nisanMatrix k (d - k) F.noncommPolynomial).rank ≤
      2 * F.size + 2 :=
  (sum_rank_nisanMatrix_le_two_mul_leafCount F hd).trans
    (by
      have := leafCount_le arity_le_two F
      simp only [Nat.reduceSub, one_mul] at this
      omega)

/-- A degree `d ≥ 1` ABP computing `0` with one vertex in each layer and zero edges. -/
private theorem exists_noncommABP_zero {d : ℕ} (hd0 : d ≠ 0) :
    ∃ A : NoncommABP K (Fin n) d, A.polynomial = 0 ∧ A.size = d + 1 := by
  let A : NoncommABP K (Fin n) d :=
    { width := fun _ => 1, width_zero := rfl, width_deg := rfl, weight := fun _ _ => 0 }
  refine ⟨A, ?_, by simp [NoncommABP.size, A]⟩
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
  simp [NoncommABP.polynomial, NoncommABP.pre_succ, NoncommABP.edge, A]

/-- **From formulas to homogeneous ABPs** ([Nisan1991NonCommutative], Lemma 1.1, p. 4). A
homogeneous polynomial of degree `d ≥ 1` computed by a formula with `ℓ` leaves, input leaves and
constants alike, is computed by a homogeneous layered ABP with at most `d * (ℓ + 1)` vertices.
Here `ℓ` is `Cslib.Circuits.Formula.leafCount`; the bound fails for a single variable if the
operation nodes are counted instead. -/
theorem exists_noncommABP_size_le (F : Formula (arithSignature K) n) {d : ℕ}
    (hd : F.noncommPolynomial.IsHomogeneous d) (hd0 : d ≠ 0) :
    ∃ A : NoncommABP K (Fin n) d,
      A.polynomial = F.noncommPolynomial ∧ A.size ≤ d * (F.leafCount + 1) := by
  have h1 := F.one_le_leafCount
  by_cases hf : F.noncommPolynomial = 0
  · obtain ⟨A, hA, hs⟩ := exists_noncommABP_zero (K := K) (n := n) hd0
    refine ⟨A, hA.trans hf.symm, ?_⟩
    rw [hs]
    calc d + 1 ≤ d * 2 := by have := Nat.pos_of_ne_zero hd0; omega
      _ ≤ d * (F.leafCount + 1) := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨A, hA, hs⟩ := (NoncommABP.isLeast_size hd hf hd0).1
  refine ⟨A, hA, ?_⟩
  rw [hs]
  rcases Nat.lt_or_ge d 2 with h | h
  · obtain rfl : d = 1 := by omega
    simp [Finset.sum_range_succ, rank_nisanMatrix_zero_left hd hf,
      rank_nisanMatrix_zero_right hd hf]
    omega
  · calc _ ≤ 2 * F.leafCount := sum_rank_nisanMatrix_le_two_mul_leafCount F hd
      _ ≤ d * F.leafCount := Nat.mul_le_mul_right _ h
      _ ≤ d * (F.leafCount + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- **A formula for the palindrome has exponentially many leaves** (the lower-bound half of
[Nisan1991NonCommutative], Theorem 4 (3), explicitly): a formula computing `Pal_{2m}` over `n`
variables has `n ^ m ≤ 2 * ℓ` for `ℓ` leaves. -/
theorem pow_le_two_mul_leafCount_of_eq_palindrome (F : Formula (arithSignature K) n) {m : ℕ}
    (h : F.noncommPolynomial = palindrome K (Fin n) m) : n ^ m ≤ 2 * F.leafCount := by
  have := rank_nisanMatrix_le_two_mul_leafCount F m m
  rwa [h, rank_nisanMatrix_palindrome, Fintype.card_fin] at this

/-- A formula for the double `Doub_{2m}` of [Saptharishi2026Survey] (§11.1.2), which
[Nisan1991NonCommutative] does not contain, has `n ^ m ≤ 2 * ℓ` for `ℓ` leaves. -/
theorem pow_le_two_mul_leafCount_of_eq_doubled (F : Formula (arithSignature K) n) {m : ℕ}
    (h : F.noncommPolynomial = doubled K (Fin n) m) : n ^ m ≤ 2 * F.leafCount := by
  have := rank_nisanMatrix_le_two_mul_leafCount F m m
  rwa [h, rank_nisanMatrix_doubled, Fintype.card_fin] at this

end Field

end Cslib.Circuits.Formula
