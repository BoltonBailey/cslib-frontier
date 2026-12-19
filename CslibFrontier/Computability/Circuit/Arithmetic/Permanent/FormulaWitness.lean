/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Projection
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP

import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Formula
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.FormulaWitness.Internal.DegreeFormula
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Converting `VP` witness circuits to Boolean sums of arithmetic formulas

Over any commutative ring `K`, every arithmetic circuit `c : Circuit (arithSignature K) n 1`
computing a formal polynomial of total degree at most `d` can be written as a Boolean sum
`booleanSum m (F.eval (arithInterpretationWith K C) X)` of an arithmetic formula `F` whose
number of Boolean variables `m` and formula size `F.size` are bounded by explicit polynomials in
`(n, d, c.size)` (`Cslib.Circuits.Arithmetic.exists_booleanSum_formula_of_circuit`).

The construction avoids depth reduction and requires no field or characteristic assumption, and is
organized across three private internal submodules:

1. **Homogeneous components and parse-tree expansion (`FormulaWitness.Internal.ParseTree`):**
   degree-independent linear transition weights and binary parse-tree (`PTree`) decomposition of
   `MvPolynomial.homogeneousComponent k` for `k ≥ 1`.
2. **Interval-DP Boolean tree encoding (`FormulaWitness.Internal.TreeEncoding`):**
   bijective encoding of parse trees as valid Boolean assignments on splits `(a, m, b)` and
   non-unit-interval gate labels `(a, b, g)`.
3. **Interval-DP formula witness and degree padding (`FormulaWitness.Internal.DegreeFormula`):**
   polynomial-size interval-DP formulas for each homogeneous degree `k = 0..d`, padded and summed
   into a single Boolean-sum formula (`circuitFormula`).

This module combines nested Boolean sums (`booleanSum_add`), exposes the circuit-to-formula witness
theorem (`exists_booleanSum_formula_of_circuit`), lifts any `f ∈ VNP K` to a Boolean sum of
polynomial-size arithmetic formulas (`exists_booleanSum_formula_of_mem_VNP`), and applies
`Formula.isProjection_permanent` to obtain polynomial-dimension permanent projections
(`exists_booleanSum_isProjection_permanent_of_mem_VNP`).

## Main results

* `Cslib.Circuits.Arithmetic.booleanSum_add`: nested Boolean sums combine into one Boolean sum.
* `Cslib.Circuits.Arithmetic.exists_booleanSum_formula_of_circuit`: every arithmetic circuit of
  degree `≤ d` over a commutative ring is a Boolean sum of a polynomial-size arithmetic formula.
* `Cslib.Circuits.Arithmetic.exists_booleanSum_formula_of_mem_VNP`: every family in `VNP K` is a
  Boolean sum of polynomial-size arithmetic formulas.
* `Cslib.Circuits.Arithmetic.exists_booleanSum_isProjection_permanent_of_mem_VNP`: every family in
  `VNP K` is a Boolean sum of polynomial-dimension projections of the generic permanent.

## References

* [L. G. Valiant, *Completeness classes in algebra*][Valiant1979Algebra]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Finset Cslib.Circuits FormulaWitness.Internal

universe u

section BooleanSumCombinators

variable {K : Type u} [CommSemiring K]

/-- Nested Boolean sums combine into a single Boolean sum over the concatenated Boolean inputs. -/
theorem booleanSum_add {n m₁ m₂ : ℕ} (P : MvPolynomial (Fin ((n + m₁) + m₂)) K) :
    booleanSum m₁ (booleanSum m₂ P) =
      booleanSum (m₁ + m₂)
        (projection (fun i : Fin ((n + m₁) + m₂) => Sum.inl (Fin.cast (Nat.add_assoc n m₁ m₂) i))
          P) := by
  dsimp only [booleanSum]
  simp only [map_sum]
  rw [← Fintype.sum_prod_type', ← (finAddEquivProd m₁ m₂).sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [projection_projection, projection_projection]
  congr 2 with i
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left x =>
      simp only [booleanAssignment, Fin.append_left, Sum.elim_inl, finAddEquivProd, Equiv.coe_fn_mk,
        show Fin.cast (Nat.add_assoc n m₁ m₂) (Fin.castAdd m₂ (Fin.castAdd m₁ x)) =
          Fin.castAdd (m₁ + m₂) x from Fin.ext rfl]
    | right y =>
      simp only [booleanAssignment, Fin.append_left, Fin.append_right, Sum.elim_inl,
        finAddEquivProd, Equiv.coe_fn_mk,
        show Fin.cast (Nat.add_assoc n m₁ m₂) (Fin.castAdd m₂ (Fin.natAdd n y)) =
          Fin.natAdd n (Fin.castAdd m₂ y) from Fin.ext rfl]
  | right z =>
    simp only [booleanAssignment, Fin.append_right, Sum.elim_inl, Sum.elim_inr, finAddEquivProd,
      Equiv.coe_fn_mk,
      show Fin.cast (Nat.add_assoc n m₁ m₂) (Fin.natAdd (n + m₁) z) =
        Fin.natAdd n (Fin.natAdd m₁ z) from Fin.ext (Nat.add_assoc n m₁ z)]

end BooleanSumCombinators

variable {K : Type u} [CommRing K]

/-- **Circuit-to-Boolean-sum-of-formulas conversion:** over every commutative ring `K`, any
arithmetic circuit `c : Circuit (arithSignature K) n 1` computing a formal polynomial of total
degree at most `d` equals `booleanSum m (F.eval (arithInterpretationWith K C) X)` for a formula
`F` with `m ≤ (d + 1) ^ 3 + (d + 1) ^ 2 * c.size` Boolean variables and explicitly polynomially
bounded size `F.size`. -/
theorem exists_booleanSum_formula_of_circuit {n d : ℕ}
    (c : Circuit (arithSignature K) n 1) (hd : (c.polynomial 0).totalDegree ≤ d) :
    ∃ (m : ℕ) (F : Formula (arithSignature K) (n + m)),
      m ≤ (d + 1) ^ 3 + (d + 1) ^ 2 * c.size ∧
      F.size ≤ 70 * (d + 1) ^ 5 * (c.size + 1) ^ 2 * (n + 1) +
        60 * (d + 1) ^ 5 * (c.size + 1) + 100 * (d + 1) ^ 2 + 100 ∧
      booleanSum m (F.eval (arithInterpretationWith K C) X) = c.polynomial 0 :=
  ⟨(d + 1) ^ 3 + (d + 1) ^ 2 * c.size, circuitFormula c.program (c.outputs 0) d, le_rfl,
    size_circuitFormula_le c.program (c.outputs 0),
    booleanSum_circuitFormula c.program (c.outputs 0) hd⟩

/-- **Formula witnesses for `VNP`:** over every commutative ring `K`, every family `f ∈ VNP K` is
the Boolean sum of polynomially bounded arithmetic formulas. -/
theorem exists_booleanSum_formula_of_mem_VNP {f : PolynomialFamily K} (hf : f ∈ VNP K) :
    ∃ (M S : ℕ → ℕ) (F : ∀ n, Formula (arithSignature K) (f.vars n + M n)),
      PolynomiallyBounded M ∧ PolynomiallyBounded S ∧
      (∀ n, (F n).size ≤ S n) ∧
      (∀ n, f.poly n = booleanSum (M n) ((F n).eval (arithInterpretationWith K C) X)) := by
  obtain ⟨m, g, ⟨⟨hgvars, hgdeg⟩, c, hcsize, hcg⟩, hfg⟩ := hf
  have hdeg_c : ∀ n, ((c n).polynomial 0).totalDegree ≤ (g n).totalDegree := fun n => by
    rw [hcg n]
  choose k F hk_le hF_size hF_sum using
    fun n => exists_booleanSum_formula_of_circuit (c n) (hdeg_c n)
  let F' : ∀ n, Formula (arithSignature K) (f.vars n + (m n + k n)) :=
    fun n => (F n).rename (Fin.cast (Nat.add_assoc (f.vars n) (m n) (k n)))
  let M : ℕ → ℕ := fun n => m n + k n
  let S : ℕ → ℕ := fun n =>
    70 * ((g n).totalDegree + 1) ^ 5 * ((c n).size + 1) ^ 2 * ((f.vars n + m n) + 1) +
      60 * ((g n).totalDegree + 1) ^ 5 * ((c n).size + 1) +
      100 * ((g n).totalDegree + 1) ^ 2 + 100
  have hm_pb : PolynomiallyBounded m :=
    hgvars.mono_of_le fun n => Nat.le_add_left (m n) (f.vars n)
  have hk_pb : PolynomiallyBounded k :=
    PolynomiallyBounded.mono_of_le (by fun_prop) hk_le
  refine ⟨M, S, F', by fun_prop, by fun_prop, fun n => ?_, fun n => ?_⟩
  · simpa only [F', Formula.size, Formula.cost_rename] using hF_size n
  · have hcg' : (c n).polynomial 0 = g n := hcg n
    rw [hfg n, ← hcg', ← hF_sum n, booleanSum_add]
    congr 1
    simpa [F', Formula.eval_rename, Function.comp_def] using
      projection_fEval (fun i => Sum.inl (Fin.cast (Nat.add_assoc (f.vars n) (m n) (k n)) i)) (F n)

/-- **Permanent-projection witnesses for `VNP`:** over every commutative ring `K`, every family
`f ∈ VNP K` is the Boolean sum of polynomially bounded projections of the generic permanent. -/
theorem exists_booleanSum_isProjection_permanent_of_mem_VNP {f : PolynomialFamily K}
    (hf : f ∈ VNP K) :
    ∃ (M D : ℕ → ℕ) (Q : ∀ n, MvPolynomial (Fin (f.vars n + M n)) K),
      PolynomiallyBounded M ∧ PolynomiallyBounded D ∧
      (∀ n, IsProjection (Q n) (genericMatrix K (D n)).permanent) ∧
      (∀ n, f.poly n = booleanSum (M n) (Q n)) := by
  obtain ⟨M, S, F, hM, hS, hFsize, hFsum⟩ := exists_booleanSum_formula_of_mem_VNP hf
  refine ⟨M, fun n => S n + 1, fun n => (F n).eval (arithInterpretationWith K C) X,
    hM, by fun_prop, fun n => ?_, hFsum⟩
  exact isProjection_permanent_mono (Nat.add_le_add_right (hFsize n) 1) (F n).isProjection_permanent

end Cslib.Circuits.Arithmetic
