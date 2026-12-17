/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basis sensitivity of `COMP_n`: `{-1, 1}` upper bound and integer boundary

Formalizes the corrected `{-1, 1}` upper bound of Theorem 7 of Alman, Chattopadhyay, and Williams
[AlmanChattopadhyayWilliams2025] (LIPIcs Vol. 325, Art. 3, p. 3:5) together with its sharp integer
obstruction:

* **Source-to-Lean deviation (`char ≠ 2` vs `IsUnit (2 : R)`):** the printed paper states
  Theorem 7 for commutative rings *not of characteristic `2`*, which fails over `ℤ` (characteristic
  `0 ≠ 2`, yet `¬ IsUnit (2 : ℤ)`). This formalization requires the strictly stronger (and
  corrected) hypothesis `IsUnit (2 : R)` (i.e., `2` is invertible in `R`), as witnessed over `ℤ`
  by `compBool_two_int_pmOne_error_ge_quarter` (error `≥ 1 / 4` for `COMP_2`).

1. Over every commutative ring `R` with `IsUnit (2 : R)` (including every field of characteristic
   `≠ 2` and `ZMod m` for odd `m`), for all `n, k : ℕ`, `compBool n` admits a `{-1, 1}`-basis
   probabilistic polynomial of sparsity `≤ 2 ^ k` and error `≤ (2 ^ k : ℝ)⁻¹`
   (`exists_probPoly_compBool_pmOne`), yielding for all `n, d : ℕ` polynomial sparsity
   `≤ 2 * (n + 2) ^ d` and inverse-polynomial error `≤ ((n + 2 : ℝ) ^ d)⁻¹`
   (`exists_poly_probPoly_compBool_pmOne`).
2. Over `ℤ` (characteristic `0 ≠ 2`, where `2` is not a unit), every `{-1, 1}`-basis probabilistic
   polynomial computing `compBool 2` has worst-case error at least `1 / 4`
   (`compBool_two_int_pmOne_error_ge_quarter`), showing that `IsUnit (2 : R)` cannot be weakened to
   `CharP R 0`, `¬ CharP R 2`, or `2 ≠ 0`.

## Main results

* `Cslib.Circuits.Boolean.ProbabilisticPoly.exists_probPoly_compBool_pmOne`: `2 ^ k`-sparse
  and `2 ^ (-k)`-error `{-1, 1}` probabilistic polynomial for `COMP_n` whenever `IsUnit (2 : R)`.
* `Cslib.Circuits.Boolean.ProbabilisticPoly.exists_poly_probPoly_compBool_pmOne`: `poly(n)`-sparse,
  `1 / poly(n)`-error instantiation ([AlmanChattopadhyayWilliams2025], Theorem 7, under the
  corrected hypothesis `IsUnit (2 : R)` rather than characteristic `≠ 2`).
* `Cslib.Circuits.Boolean.ProbabilisticPoly.compBool_two_int_pmOne_error_ge_quarter`: sharp `1 / 4`
  error lower bound over `ℤ`.

## Implementation notes

* The `{-1, 1}` construction multiplies `k` independent random subset parity checks
  `q(T) = (-1)^|T| ∏_{i ∈ T} x_i y_i`, expanding `-1 + 2 * ∏_j (1 + q(T_j)) / 2` into at most
  `2 ^ k` multilinear pair monomials by reducing squared `{-1, 1}` variables via `paritySupport`.
* For the integer obstruction, summing any `p ∈ ℤ[x₁, x₂, y₁, y₂]` over the four inputs
  `(x, y) = ((1, 1), (b₁, b₂))` yields a multiple of `4` monomial-by-monomial, whereas the target
  truth-table sum is `-2`.

## References

* [J. Alman, A. Chattopadhyay, and R. R. Williams, *Sparsity Lower Bounds for Probabilistic
  Polynomials*][AlmanChattopadhyayWilliams2025]
-/

public section

namespace Cslib.Circuits.Boolean.ProbabilisticPoly

open Finset MvPolynomial
open scoped symmDiff

variable {R : Type*} [CommRing R]

private noncomputable def uliftProbPoly.{u, v, w₁, w₂} {R : Type u} [CommRing R] {σ : Type v}
    (P : ProbPoly.{u, v, w₁} R σ) : ProbPoly.{u, v, max w₁ w₂} R σ where
  Seed := ULift.{w₂} P.Seed
  fintypeSeed := inferInstance
  weight := fun ω => P.weight ω.down
  weight_nonneg := fun ω => P.weight_nonneg ω.down
  sum_weight_eq_one :=
    (Fintype.sum_equiv Equiv.ulift _ P.weight fun _ => rfl).trans P.sum_weight_eq_one
  poly := fun ω => P.poly ω.down

/-- Coordinate index projection `Fin n ⊕ Fin n → Fin n` collapsing `x_i` and `y_i` to `i`. -/
private def pairCoord {n : ℕ} : Fin n ⊕ Fin n → Fin n := Sum.elim id id

/-- Exponent vector of the multilinear pair monomial `∏ i ∈ S, x_i y_i`. -/
private noncomputable def pairExpo {n : ℕ} (S : Finset (Fin n)) : (Fin n ⊕ Fin n) →₀ ℕ :=
  Finsupp.onFinset (S.image Sum.inl ∪ S.image Sum.inr)
    (fun v => if pairCoord v ∈ S then 1 else 0)
    (fun v hv => by
      have hmem : pairCoord v ∈ S := by
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hv
        exact hv rfl
      cases v with
      | inl i => exact mem_union_left _ (mem_image.2 ⟨i, hmem, rfl⟩)
      | inr i => exact mem_union_right _ (mem_image.2 ⟨i, hmem, rfl⟩))

/-- The single multilinear pair monomial `∏ i ∈ S, x_i y_i` in `MvPolynomial (Fin n ⊕ Fin n) R`. -/
private noncomputable def pairMonomial {n : ℕ} (S : Finset (Fin n)) :
    MvPolynomial (Fin n ⊕ Fin n) R :=
  MvPolynomial.monomial (pairExpo S) 1

private theorem eval_pairMonomial {n : ℕ} (S : Finset (Fin n)) (f : (Fin n ⊕ Fin n) → R) :
    MvPolynomial.eval f (pairMonomial S) = ∏ i ∈ S, (f (.inl i) * f (.inr i)) := by
  rw [pairMonomial, MvPolynomial.eval_monomial, one_mul]
  have hsupp : (pairExpo S).support = S.image Sum.inl ∪ S.image Sum.inr := by
    ext v
    cases v with
    | inl i => by_cases hi : i ∈ S <;> simp [pairExpo, pairCoord, hi]
    | inr i => by_cases hi : i ∈ S <;> simp [pairExpo, pairCoord, hi]
  have hdisj : Disjoint (S.image Sum.inl) (S.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases mem_image.1 hv1 with ⟨_, _, rfl⟩
    rcases mem_image.1 hv2 with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  rw [Finsupp.prod, hsupp, Finset.prod_union hdisj,
    Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h),
    Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  simp [pairExpo, pairCoord, hi]

/-- Parity-reduced support `{i | Odd #{j ∈ U | i ∈ T j}}` for collapsing products of `{-1, 1}`
monomials. -/
private def paritySupport {n k : ℕ} (T : Fin k → Finset (Fin n)) (U : Finset (Fin k)) :
    Finset (Fin n) :=
  univ.filter fun i => Odd #(U.filter fun j => i ∈ T j)

/-- Single-seed `{-1, 1}`-basis polynomial for `COMP_n` at seed `T` over a commutative ring `R`,
parameterized by a unit `u2 : Rˣ` (instantiated with `(u2 : R) = 2` in
`exists_probPoly_compBool_pmOne`). -/
private noncomputable def compPmOnePoly {n k : ℕ} (u2 : Rˣ)
    (T : Fin k → Finset (Fin n)) : MvPolynomial (Fin n ⊕ Fin n) R :=
  C (-1) + C (2 * (u2.inv ^ k)) *
    ∑ U : Finset (Fin k),
      C ((-1 : R) ^ (∑ j ∈ U, #(T j))) * pairMonomial (paritySupport T U)

private theorem support_card_compPmOnePoly_le {n k : ℕ} (u2 : Rˣ)
    (T : Fin k → Finset (Fin n)) :
    (compPmOnePoly u2 T).support.card ≤ 2 ^ k := by
  have hexpo_empty : pairExpo (n := n) ∅ = 0 := by
    ext v
    simp [pairExpo]
  have hsub : (compPmOnePoly u2 T).support ⊆
      (univ : Finset (Finset (Fin k))).image (fun U => pairExpo (paritySupport T U)) := by
    intro α hα
    rw [MvPolynomial.mem_support_iff] at hα
    by_contra hnot
    apply hα
    have hα_ne0 : α ≠ 0 := by
      intro h0
      apply hnot
      rw [h0]
      refine mem_image.2 ⟨∅, mem_univ _, ?_⟩
      have hpar0 : paritySupport T ∅ = ∅ := by
        ext i
        simp [paritySupport]
      rw [hpar0, hexpo_empty]
    have hsum0 : ∑ U : Finset (Fin k),
        (-1 : R) ^ (∑ j ∈ U, #(T j)) * (pairMonomial (R := R) (paritySupport T U)).coeff α = 0 := by
      refine Finset.sum_eq_zero fun U _ => ?_
      have hne : pairExpo (paritySupport T U) ≠ α :=
        fun h => hnot (mem_image.2 ⟨U, mem_univ _, h⟩)
      rw [pairMonomial, MvPolynomial.coeff_monomial, ite_eq_right hne.symm, mul_zero]
    rw [compPmOnePoly, AddMonoidAlgebra.coeff_add, add_apply,
      MvPolynomial.coeff_C_of_ne_zero hα_ne0, zero_add, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul, hsum0, mul_zero]
  calc (compPmOnePoly u2 T).support.card
      ≤ ((univ : Finset (Finset (Fin k))).image (fun U => pairExpo (paritySupport T U))).card :=
        Finset.card_le_card hsub
    _ ≤ (univ : Finset (Finset (Fin k))).card := Finset.card_image_le
    _ = 2 ^ k := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

private theorem eval_compPmOnePoly {n k : ℕ} (u2 : Rˣ)
    (T : Fin k → Finset (Fin n)) (z : (Fin n ⊕ Fin n) → Bool) :
    MvPolynomial.eval (encodeBits (-1) 1 z) (compPmOnePoly u2 T) =
      -1 + 2 * ∏ j : Fin k, (u2.inv * (1 + (-1 : R) ^ #(T j) *
        ∏ i ∈ T j, (encodeBit (-1) 1 (z (.inl i)) * encodeBit (-1) 1 (z (.inr i))))) := by
  let g (i : Fin n) : R := encodeBit (-1) 1 (z (.inl i)) * encodeBit (-1) 1 (z (.inr i))
  have hg_sq (i : Fin n) : g i ^ 2 = 1 := by
    simp only [g]
    cases z (.inl i) <;> cases z (.inr i) <;> simp only [encodeBit_false, encodeBit_true] <;> ring
  have hg_pow (i : Fin n) (m : ℕ) : g i ^ m = if Odd m then g i else 1 := by
    rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hnot : ¬ Odd (t + t) := by
        rw [← two_mul]
        exact Nat.not_odd_iff_even.2 (even_two_mul t)
      rw [ite_eq_right hnot, ← two_mul, pow_mul, hg_sq, one_pow]
    · have hodd : Odd (2 * t + 1) := ⟨t, rfl⟩
      rw [ite_eq_left hodd, pow_succ, pow_mul, hg_sq, one_pow, one_mul]
  let q (j : Fin k) : R := (-1 : R) ^ #(T j) * ∏ i ∈ T j, g i
  -- Reduce the product `∏ j ∈ U, q j` via `g i ^ 2 = 1` to the parity support of `U`.
  have hprod_U (U : Finset (Fin k)) :
      ∏ j ∈ U, q j = (-1 : R) ^ (∑ j ∈ U, #(T j)) * ∏ i ∈ paritySupport T U, g i := by
    calc ∏ j ∈ U, q j
        = (∏ j ∈ U, (-1 : R) ^ #(T j)) * (∏ j ∈ U, ∏ i ∈ T j, g i) :=
          Finset.prod_mul_distrib
      _ = (-1 : R) ^ (∑ j ∈ U, #(T j)) * (∏ j ∈ U, ∏ i : Fin n, if i ∈ T j then g i else 1) := by
          rw [Finset.prod_pow_eq_pow_sum]
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Finset.prod_ite_mem, Finset.univ_inter]
      _ = (-1 : R) ^ (∑ j ∈ U, #(T j)) * (∏ i : Fin n, ∏ j ∈ U, if i ∈ T j then g i else 1) := by
          rw [Finset.prod_comm]
      _ = (-1 : R) ^ (∑ j ∈ U, #(T j)) * (∏ i : Fin n, g i ^ #(U.filter fun j => i ∈ T j)) := by
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Finset.prod_filter, Finset.prod_const]
      _ = (-1 : R) ^ (∑ j ∈ U, #(T j)) * ∏ i ∈ paritySupport T U, g i := by
          congr 1
          calc ∏ i : Fin n, g i ^ #(U.filter fun j => i ∈ T j)
              = ∏ i : Fin n, if Odd #(U.filter fun j => i ∈ T j) then g i else 1 :=
                Finset.prod_congr rfl fun i _ => hg_pow i _
            _ = ∏ i ∈ paritySupport T U, g i := by
                rw [paritySupport, Finset.prod_filter]
  -- Expand `∏ j, (1 + q j)` over subsets `U : Finset (Fin k)`.
  simp only [compPmOnePoly, map_add, map_mul, map_sum, MvPolynomial.eval_C, eval_pairMonomial]
  have hsum :
      ∑ U : Finset (Fin k), (-1 : R) ^ (∑ j ∈ U, #(T j)) * ∏ i ∈ paritySupport T U, g i =
        ∏ j : Fin k, (1 + q j) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun U _ => (hprod_U U).symm
  change -1 + 2 * u2.inv ^ k *
      (∑ U : Finset (Fin k), (-1 : R) ^ (∑ j ∈ U, #(T j)) * ∏ i ∈ paritySupport T U, g i) =
    -1 + 2 * ∏ j : Fin k, (u2.inv * (1 + q j))
  rw [hsum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private theorem compPmOne_badS_card_le {n : ℕ}
    (z : (Fin n ⊕ Fin n) → Bool) (iStar : Fin n) (hiStar : z (.inl iStar) = z (.inr iStar)) :
    open Classical in
    2 * #(univ.filter fun S : Finset (Fin n) =>
      (-1 : R) ^ #S * ∏ i ∈ S, encodeBit (-1) 1 (z (.inl i)) * encodeBit (-1) 1 (z (.inr i)) ≠
        -1) ≤ 2 ^ n := by
  classical
  let g (i : Fin n) : R := encodeBit (-1) 1 (z (.inl i)) * encodeBit (-1) 1 (z (.inr i))
  let q (S : Finset (Fin n)) : R := (-1 : R) ^ #S * ∏ i ∈ S, g i
  have hgiStar : g iStar = 1 := by
    simp only [g, hiStar]
    cases z (.inr iStar) <;> simp
  -- Toggling the matching coordinate `iStar` flips the sign of `q S` without changing the product.
  have hq_toggle (S : Finset (Fin n)) : q (S ∆ {iStar}) = -q S := by
    by_cases hi : iStar ∈ S
    · rw [symmDiff_of_ge (Finset.singleton_subset_iff.2 hi), Finset.sdiff_singleton_eq_erase]
      have hcard : #S = #(S.erase iStar) + 1 := (Finset.card_erase_add_one hi).symm
      have hprod : ∏ i ∈ S, g i = ∏ i ∈ S.erase iStar, g i := by
        rw [← Finset.mul_prod_erase S g hi, hgiStar, one_mul]
      simp only [q, hcard, hprod, pow_succ]
      ring
    · rw [(Finset.disjoint_singleton_right.2 hi).symmDiff_eq_sup, Finset.union_singleton]
      have hcard : #(insert iStar S) = #S + 1 := Finset.card_insert_of_notMem hi
      have hprod : ∏ i ∈ insert iStar S, g i = ∏ i ∈ S, g i := by
        rw [Finset.prod_insert hi, hgiStar, one_mul]
      simp only [q, hcard, hprod, pow_succ]
      ring
  have hq_pm (S : Finset (Fin n)) : q S = 1 ∨ q S = -1 := by
    have hprod_pm : ∀ A : Finset (Fin n), (∏ i ∈ A, g i) = 1 ∨ (∏ i ∈ A, g i) = -1 := by
      intro A
      induction A using Finset.induction_on with
      | empty => exact Or.inl Finset.prod_empty
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hga : g a = 1 ∨ g a = -1 := by
          dsimp only [g]
          cases z (.inl a) <;> cases z (.inr a) <;> simp
        rcases hga with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
    rcases Nat.even_or_odd #S with hev | hodd
    · rcases hprod_pm S with hp | hp <;> simp [q, hev.neg_one_pow, hp]
    · rcases hprod_pm S with hp | hp <;> simp [q, hodd.neg_one_pow, hp]
  -- Pair bad subsets with good subsets via the involution `S ↦ S ∆ {iStar}`.
  set BadS : Finset (Finset (Fin n)) := univ.filter fun S => q S ≠ -1
  set GoodS : Finset (Finset (Fin n)) := univ.filter fun S => q S = -1
  have htot : #BadS + #GoodS = 2 ^ n := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin n))))
      (p := fun S => q S = -1)
    rw [add_comm] at h
    simpa only [BadS, GoodS, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] using h
  have hle : #BadS ≤ #GoodS :=
    Finset.card_le_card_of_injOn (· ∆ {iStar})
      (fun S hS => by
        simp only [BadS, GoodS, Finset.coe_filter, Set.mem_ofPred_eq, mem_univ,
          true_and] at hS ⊢
        rcases hq_pm S with h1 | h1
        · rw [hq_toggle, h1]
        · exact absurd h1 hS)
      (fun S₁ _ S₂ _ h => by
        simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ {iStar}) h)
  omega

/-- **Alman–Chattopadhyay–Williams ([AlmanChattopadhyayWilliams2025], Theorem 7, LIPIcs Vol. 325,
Art. 3, p. 3:5 — `{-1, 1}` upper bound):** over every commutative ring `R` with `IsUnit (2 : R)`
(including every field of characteristic `≠ 2`, `ℚ`, `ℝ`, and `ZMod m` for odd `m`), for all
`n, k : ℕ`, `compBool n` admits a `{-1, 1}`-basis (`(-1, 1)`) probabilistic polynomial (witnessed
in the proof by the uniform distribution over `compPmOnePoly`) of sparsity at most `2 ^ k` and
worst-case error at most `(2 ^ k : ℝ)⁻¹`.

*Source-to-Lean deviation:* the printed paper states Theorem 7 for commutative rings not of
characteristic `2`, which fails over `ℤ` (characteristic `0 ≠ 2`, yet `¬ IsUnit (2 : ℤ)`). This
formalization requires the strictly stronger (and corrected) hypothesis `IsUnit (2 : R)` (`2` is
invertible in `R`), as witnessed over `ℤ` by `compBool_two_int_pmOne_error_ge_quarter` showing
every `(-1, 1)` probabilistic polynomial for `COMP_2` over `ℤ` has worst-case error at least
`1 / 4`. -/
theorem exists_probPoly_compBool_pmOne (h2 : IsUnit (2 : R)) (n k : ℕ) :
    ∃ P : ProbPoly R (Fin n ⊕ Fin n),
      P.SparsityLe (2 ^ k) ∧
      P.ComputesWithError (-1) 1 (compBool n) ((2 ^ k : ℝ)⁻¹) := by
  classical
  obtain ⟨u2, hu2⟩ := h2
  let P : ProbPoly.{_, 0, 0} R (Fin n ⊕ Fin n) :=
    ProbPoly.uniform (Fin k → Finset (Fin n)) (compPmOnePoly u2)
  refine ⟨uliftProbPoly P, fun T _ => support_card_compPmOnePoly_le u2 T.down, fun z => ?_⟩
  have hlift : (uliftProbPoly P).errorProb (-1) 1 (compBool n) z =
      P.errorProb (-1) 1 (compBool n) z :=
    Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl
  rw [hlift]
  let g (i : Fin n) : R := encodeBit (-1) 1 (z (.inl i)) * encodeBit (-1) 1 (z (.inr i))
  let q (S : Finset (Fin n)) : R := (-1 : R) ^ #S * ∏ i ∈ S, g i
  by_cases hcomp : compBool n z = true
  · -- Case 1 (`COMP_n z = true`): every factor equals `1`, giving zero error on every seed.
    have hzero : P.errorProb (-1) 1 (compBool n) z = 0 := by
      simp only [ProbPoly.errorProb, P, ProbPoly.uniform, hcomp, encodeBit_true]
      refine Finset.sum_eq_zero fun T _ => ?_
      have hall : ∀ i : Fin n, z (.inl i) ≠ z (.inr i) := of_decide_eq_true hcomp
      have hg_neg (i : Fin n) : g i = -1 := by
        have hi := hall i
        dsimp only [g]
        cases h1 : z (.inl i) <;> cases h2 : z (.inr i) <;> simp_all
      have heval : MvPolynomial.eval (encodeBits (-1) 1 z) (compPmOnePoly u2 T) = 1 := by
        rw [eval_compPmOnePoly]
        have hP : ∏ j : Fin k, u2.inv * (1 + (-1 : R) ^ #(T j) * ∏ i ∈ T j, g i) = 1 :=
          Finset.prod_eq_one fun j _ => by
            have hprod : ∏ i ∈ T j, g i = (-1 : R) ^ #(T j) := by
              rw [Finset.prod_congr rfl fun i _ => hg_neg i, Finset.prod_const]
            have h2u : (1 : R) + 1 = (u2 : R) := by
              rw [hu2]
              ring
            rw [hprod, ← mul_pow, neg_one_mul, neg_neg, one_pow, h2u]
            exact u2.inv_val
        change -1 + 2 * (∏ j : Fin k, u2.inv * (1 + (-1 : R) ^ #(T j) * ∏ i ∈ T j, g i)) = 1
        rw [hP]
        ring
      rw [ite_eq_left heval]
    rw [hzero]
    positivity
  · -- Case 2 (`COMP_n z = false`): at least one coordinate matches, so each of the `k` checks
    -- independently fails to cancel with probability at most `1 / 2`.
    have hfalse : compBool n z = false := Bool.eq_false_iff.2 hcomp
    have hex : ∃ i : Fin n, z (.inl i) = z (.inr i) := by
      have hnot : ¬ ∀ i : Fin n, z (.inl i) ≠ z (.inr i) := of_decide_eq_false hfalse
      push Not at hnot
      exact hnot
    obtain ⟨iStar, hiStar⟩ := hex
    set BadS : Finset (Finset (Fin n)) := univ.filter fun S => q S ≠ -1
    have hBadS_card : 2 * #BadS ≤ 2 ^ n := compPmOne_badS_card_le (R := R) z iStar hiStar
    have herr_sub :
        (univ.filter fun T : Fin k → Finset (Fin n) =>
          MvPolynomial.eval (encodeBits (-1) 1 z) (compPmOnePoly u2 T) ≠ -1) ⊆
          Fintype.piFinset (fun _ : Fin k => BadS) := by
      intro T hT
      rw [mem_filter] at hT
      rw [Fintype.mem_piFinset]
      intro j
      rw [mem_filter]
      refine ⟨mem_univ _, fun hj => hT.2 ?_⟩
      rw [eval_compPmOnePoly]
      have hzero : ∏ j' : Fin k, u2.inv * (1 + q (T j')) = 0 :=
        Finset.prod_eq_zero (mem_univ j) (by rw [hj, add_neg_cancel, mul_zero])
      change -1 + 2 * (∏ j' : Fin k, u2.inv * (1 + q (T j'))) = -1
      rw [hzero, mul_zero, add_zero]
    have hcard_err :
        #(univ.filter fun T : Fin k → Finset (Fin n) =>
          MvPolynomial.eval (encodeBits (-1) 1 z) (compPmOnePoly u2 T) ≠ -1) * 2 ^ k ≤
          (2 ^ n) ^ k := by
      calc _ ≤ #(Fintype.piFinset (fun _ : Fin k => BadS)) * 2 ^ k :=
            Nat.mul_le_mul_right _ (Finset.card_le_card herr_sub)
        _ = (2 * #BadS) ^ k := by
            rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              mul_pow, mul_comm]
        _ ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left hBadS_card k
    have hcard_T : (Fintype.card (Fin k → Finset (Fin n)) : ℝ) = (2 ^ n : ℝ) ^ k := by
      simp
    have herr_eq :
        P.errorProb (-1) 1 (compBool n) z =
          (#(univ.filter fun T : Fin k → Finset (Fin n) =>
            MvPolynomial.eval (encodeBits (-1) 1 z) (compPmOnePoly u2 T) ≠ -1) : ℝ) /
            ((2 ^ n : ℝ) ^ k) := by
      simp only [ProbPoly.errorProb, P, ProbPoly.uniform, hfalse, encodeBit_false]
      rw [Finset.card_filter, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul, hcard_T]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases h : MvPolynomial.eval (encodeBits (-1) 1 z) (compPmOnePoly u2 T) = -1
      · rw [ite_eq_left h, ite_eq_right (not_not.2 h), Nat.cast_zero, zero_mul]
      · rw [ite_eq_right h, ite_eq_left h, Nat.cast_one, one_mul]
    rw [herr_eq, div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ n : ℝ) ^ k),
      mul_comm ((2 ^ k : ℝ)⁻¹), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ k : ℝ))]
    exact_mod_cast hcard_err

/-- **Polynomial sparsity and inverse-polynomial error for `COMP_n` over `{-1, 1}`**
([AlmanChattopadhyayWilliams2025], Theorem 7, LIPIcs Vol. 325, Art. 3, p. 3:5): for every
commutative ring `R` with `IsUnit (2 : R)` and all `n, d : ℕ`, `compBool n` admits a
`{-1, 1}`-basis (`(-1, 1)`) probabilistic polynomial with sparsity at most `2 * (n + 2) ^ d` and
worst-case error at most `((n + 2 : ℝ) ^ d)⁻¹`.

*Source-to-Lean deviation:* the printed paper states Theorem 7 for commutative rings not of
characteristic `2`, which fails over `ℤ` (characteristic `0 ≠ 2`, yet `¬ IsUnit (2 : ℤ)`). This
formalization requires the strictly stronger (and corrected) hypothesis `IsUnit (2 : R)` (`2` is
invertible in `R`), as witnessed over `ℤ` by `compBool_two_int_pmOne_error_ge_quarter` showing
every `(-1, 1)` probabilistic polynomial for `COMP_2` over `ℤ` has worst-case error at least
`1 / 4`. -/
theorem exists_poly_probPoly_compBool_pmOne (h2 : IsUnit (2 : R)) (n d : ℕ) :
    ∃ P : ProbPoly R (Fin n ⊕ Fin n),
      P.SparsityLe (2 * (n + 2) ^ d) ∧
      P.ComputesWithError (-1) 1 (compBool n) (((n + 2 : ℝ) ^ d)⁻¹) := by
  let k : ℕ := Nat.clog 2 ((n + 2) ^ d)
  obtain ⟨P, hS, herr⟩ := exists_probPoly_compBool_pmOne h2 n k
  have hk_ge : (n + 2) ^ d ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) _
  have hk_le : 2 ^ k ≤ 2 * (n + 2) ^ d := by
    by_cases hk0 : k = 0
    · rw [hk0, pow_zero]
      have hpos : 1 ≤ (n + 2) ^ d := Nat.one_le_pow d (n + 2) (by omega)
      omega
    · have hlt : 2 ^ (k - 1) < (n + 2) ^ d :=
        (Nat.lt_clog_iff_pow_lt (by norm_num)).1 (Nat.pred_lt hk0)
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk0), pow_succ, mul_comm]
      omega
  refine ⟨P, fun ω hω => (hS ω hω).trans hk_le, fun z => (herr z).trans ?_⟩
  have hgeR : ((n + 2 : ℝ) ^ d) ≤ (2 ^ k : ℝ) := by exact_mod_cast hk_ge
  exact inv_anti₀ (by positivity) hgeR

/-- **Sharp integer boundary for Theorem 7:** over `ℤ` (characteristic `0 ≠ 2`, where `2` is not a
unit), every `{-1, 1}`-basis probabilistic polynomial computing `compBool 2` has worst-case error
at least `1 / 4`, because for any `p ∈ ℤ[x₁, x₂, y₁, y₂]` the sum of `p(1, 1, y₁, y₂)` over
`(y₁, y₂) ∈ {-1, 1}²` is divisible by `4`, whereas the target truth-table sum is `-2`. -/
theorem compBool_two_int_pmOne_error_ge_quarter {ε : ℝ}
    (P : ProbPoly ℤ (Fin 2 ⊕ Fin 2))
    (herr : P.ComputesWithError (-1) 1 (compBool 2) ε) :
    1 / 4 ≤ ε := by
  classical
  -- Four slice inputs `u (b₁, b₂)` with `x = (true, true)` and `y = (b₁, b₂)`.
  let u (b : Bool × Bool) : (Fin 2 ⊕ Fin 2) → Bool
    | .inl _ => true
    | .inr ⟨0, _⟩ => b.1
    | .inr ⟨1, _⟩ => b.2
  -- Phase 1: Every deterministic `p ∈ ℤ[x, y]` errs on at least one of the 4 slice inputs,
  -- because `4 ∣ ∑ b, p(u b)` while `∑ b, target(u b) = -2`.
  have hdet (p : MvPolynomial (Fin 2 ⊕ Fin 2) ℤ) :
      ∃ b : Bool × Bool,
        MvPolynomial.eval (encodeBits (-1) 1 (u b)) p ≠
          encodeBit (-1) 1 (compBool 2 (u b)) := by
    by_contra hall
    push Not at hall
    have hsum_target : ∑ b : Bool × Bool, encodeBit (-1 : ℤ) 1 (compBool 2 (u b)) = -2 := by
      decide
    have hdiv4 : (4 : ℤ) ∣ ∑ b : Bool × Bool, MvPolynomial.eval (encodeBits (-1) 1 (u b)) p := by
      simp only [MvPolynomial.eval_eq']
      rw [Finset.sum_comm]
      refine Finset.dvd_sum fun α _ => ?_
      have hprod_eval (b : Bool × Bool) :
          (∏ v, (encodeBits (-1 : ℤ) 1 (u b) v) ^ (α v)) =
            (encodeBit (-1 : ℤ) 1 b.1) ^ α (.inr 0) * (encodeBit (-1 : ℤ) 1 b.2) ^ α (.inr 1) := by
        rw [Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two]
        simp [encodeBits, u]
      have hfac :
          ∑ b : Bool × Bool, p.coeff α * ∏ v, (encodeBits (-1 : ℤ) 1 (u b) v) ^ (α v) =
            p.coeff α * (((-1 : ℤ) ^ α (.inr 0) + 1) * ((-1 : ℤ) ^ α (.inr 1) + 1)) := by
        simp only [hprod_eval, Fintype.sum_prod_type, Fintype.sum_bool, encodeBit_false,
          encodeBit_true, one_pow]
        ring
      rw [hfac]
      have h2dvd (e : ℕ) : (2 : ℤ) ∣ (-1 : ℤ) ^ e + 1 := by
        rcases Nat.even_or_odd e with hev | hodd
        · rw [hev.neg_one_pow]
          norm_num
        · rw [hodd.neg_one_pow]
          norm_num
      exact dvd_mul_of_dvd_right (mul_dvd_mul (h2dvd _) (h2dvd _)) _
    have heq_sum :
        ∑ b : Bool × Bool, MvPolynomial.eval (encodeBits (-1) 1 (u b)) p = -2 :=
      (Finset.sum_congr rfl fun b _ => hall b).trans hsum_target
    rw [heq_sum] at hdiv4
    norm_num at hdiv4
  -- Phase 2: Average the error over the 4 slice inputs to deduce `1 ≤ 4 * ε`.
  have hsum_err : 1 ≤ ∑ b : Bool × Bool, P.errorProb (-1) 1 (compBool 2) (u b) := by
    rw [← P.sum_weight_eq_one]
    simp only [ProbPoly.errorProb]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ => ?_
    obtain ⟨b₀, hb₀⟩ := hdet (P.poly ω)
    refine le_trans ?_ (Finset.single_le_sum (fun b _ => ?_) (mem_univ b₀))
    · rw [ite_eq_right hb₀]
    · split_ifs
      · exact le_rfl
      · exact P.weight_nonneg ω
  have h4 : ∑ b : Bool × Bool, P.errorProb (-1) 1 (compBool 2) (u b) ≤ 4 * ε := by
    calc ∑ b : Bool × Bool, P.errorProb (-1) 1 (compBool 2) (u b)
        ≤ ∑ _b : Bool × Bool, ε := Finset.sum_le_sum fun b _ => herr (u b)
      _ = 4 * ε := by
          rw [Finset.sum_const, Finset.card_univ]
          norm_num
  linarith

end Cslib.Circuits.Boolean.ProbabilisticPoly
