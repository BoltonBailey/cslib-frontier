/-
Copyright (c) 2026 Anton Kovsharov, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Rational.Runtime.HermiteCramer
meta import CslibFrontier.Computability.Circuit.Rational.Runtime.HermiteCramer
import CslibFrontier.Foundations.Data.Polynomial.HermiteInterpolation
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Regression tests for signed binary integer division and Hermite Cramer recovery

Concrete `#eval` / kernel checks, nonvacuous theorem instantiations, bit-length bound checks, and
plain `ComputableInPolyTime` composition tests for:
* `CslibFrontier.Computability.PolyTime.Int.ExactDiv` (`tdiv`, `tmod`, `ediv`, `emod`, `modPowTwo`,
  exact division, and `encIntBin` code-length bounds across signed and zero-divisor edge cases);
* `CslibFrontier.Computability.Circuit.Rational.Runtime.HermiteCramer` (recovering `H(0)` for a
  concrete degree-5 polynomial `H ∈ ℚ[X]` with non-integer rational coefficients from `r = 2,
  J = 3` scaled Taylor jets with `Ω = 6 > 1`, modular count recovery mod `2 ^ ℓ`, and `intBits`
  bit-length bounds).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.HermiteCramer

open Polynomial
open Cslib.ForMathlib.Polynomial (hermiteMatrix_apply)
open Cslib.ForMathlib.Int (ediv_mul_left_exact modPowTwo)
open Turing MultiTapeTM
open Cslib.Circuits.Rational

/-! ### Signed division, remainder, and `modPowTwo` edge cases -/

-- Truncated vs Euclidean division and remainder across all sign quadrants and zero divisor.
example :
    (7 : ℤ).tdiv 3 = 2 ∧ (7 : ℤ).tmod 3 = 1 ∧
    (7 : ℤ).ediv 3 = 2 ∧ (7 : ℤ).emod 3 = 1 ∧
    (7 : ℤ).tdiv (-3) = -2 ∧ (7 : ℤ).tmod (-3) = 1 ∧
    (7 : ℤ).ediv (-3) = -2 ∧ (7 : ℤ).emod (-3) = 1 ∧
    (-7 : ℤ).tdiv 3 = -2 ∧ (-7 : ℤ).tmod 3 = -1 ∧
    (-7 : ℤ).ediv 3 = -3 ∧ (-7 : ℤ).emod 3 = 2 ∧
    (-7 : ℤ).tdiv (-3) = 2 ∧ (-7 : ℤ).tmod (-3) = -1 ∧
    (-7 : ℤ).ediv (-3) = 3 ∧ (-7 : ℤ).emod (-3) = 2 ∧
    (-7 : ℤ).tdiv 0 = 0 ∧ (-7 : ℤ).tmod 0 = -7 ∧
    (-7 : ℤ).ediv 0 = 0 ∧ (-7 : ℤ).emod 0 = -7 := by
  decide +kernel

-- Exact signed multiples and `modPowTwo` wraparound.
example :
    ediv_mul_left_exact (-17) (d := -12) (by decide) = rfl ∧
    modPowTwo (-17 : ℤ) 5 = 15 ∧
    modPowTwo (-32 : ℤ) 5 = 0 ∧
    modPowTwo (0 : ℤ) 0 = 0 := by
  refine ⟨rfl, ?_⟩
  decide +kernel

-- Concrete `encIntBin` code-length and `intBits` bounds on negative division and modular reduction.
example :
    (encIntBin ((-1 : ℤ).ediv 100)).length ≤ (encIntBin (-1)).length ∧
    (encIntBin ((-7 : ℤ).emod (-3))).length ≤ (encIntBin (-3)).length ∧
    (encIntBin (modPowTwo (-17 : ℤ) 5)).length ≤ 5 + 1 ∧
    intBits ((-1 : ℤ).ediv 100) ≤ intBits (-1) ∧
    intBits ((-7 : ℤ).ediv 3) ≤ intBits (-7) ∧
    intBits ((-7 : ℤ).emod (-3)) ≤ intBits (-3) + 1 ∧
    intBits (modPowTwo (-17 : ℤ) 5) ≤ 5 + 1 :=
  ⟨length_encIntBin_ediv_le (-1) 100, length_encIntBin_emod_le_of_ne_zero (-7) (by decide),
    length_encIntBin_modPowTwo_le (-17) 5, intBits_ediv_le (-1) 100, intBits_ediv_le (-7) 3,
    intBits_emod_le_add_one_of_ne_zero (-7) (by decide), intBits_modPowTwo_le (-17) 5⟩

/-! ### Concrete degree-5 Hermite Cramer recovery (`r = 2, J = 3, Ω = 6 > 1`) -/

/-- Concrete degree-5 polynomial with non-integer rational coefficients and integer `H(0) = -17`:
`H(T) = -17 + (1/2) T - (1/3) T^2 + (5/6) T^3 - (1/2) T^4 + (1/6) T^5`. -/
noncomputable def testPoly : ℚ[X] :=
  C (-17) + C (1 / 2) * X - C (1 / 3) * X ^ 2 + C (5 / 6) * X ^ 3 -
    C (1 / 2) * X ^ 4 + C (1 / 6) * X ^ 5

/-- Scaled order-3 Taylor jets `6 · [z ^ j] testPoly(t + z)` at nodes `[1, 2]`. -/
def testJetsPos : List (List ℤ) :=
  [[-98, 7, 5], [-80, 39, 36]]

/-- Scaled order-3 Taylor jets `6 · [z ^ j] testPoly(t + z)` at signed nodes `[-1, 2]`. -/
def testJetsSigned : List (List ℤ) :=
  [[-116, 39, -45], [-80, 39, 36]]

/-- info: (-17, -17, 15, 1, -102, 19683, -2007666, 1, []) -/
#guard_msgs in
#eval
  let jetsPos : List (List ℤ) := [[-98, 7, 5], [-80, 39, 36]]
  let jetsSigned : List (List ℤ) := [[-116, 39, -45], [-80, 39, 36]]
  (hermiteRecoverZero [1, 2] 3 6 jetsPos,
    hermiteRecoverZero [-1, 2] 3 6 jetsSigned,
    hermiteRecoverModPowTwo [1, 2] 3 5 6 jetsPos,
    detRows (hermiteRows [1, 2] 3),
    detRows (cramerColZeroRows (hermiteRows [1, 2] 3) jetsPos.flatten),
    detRows (hermiteRows [-1, 2] 3),
    detRows (cramerColZeroRows (hermiteRows [-1, 2] 3) jetsSigned.flatten),
    detRows (hermiteRows [1, 2] 0),
    hermiteRows [] 3)

example :
    hermiteRecoverZero [1, 2] 3 6 testJetsPos = -17 ∧
    hermiteRecoverZero [-1, 2] 3 6 testJetsSigned = -17 ∧
    hermiteRecoverModPowTwo [1, 2] 3 5 6 testJetsPos = 15 := by
  decide +kernel

-- Nonvacuous propositional instantiation of `hermiteRecoverZero_eq` and
-- `hermiteRecoverModPowTwo_eq` on `testPoly` (`r = 2, J = 3, Ω = 6`).
private lemma testPoly_natDegree_eq : testPoly.natDegree = 5 := by
  unfold testPoly
  compute_degree!

private lemma testPoly_natDegree_lt (nodes : List ℤ) (h : nodes.length = 2) :
    testPoly.natDegree < nodes.length * 3 := by
  rw [testPoly_natDegree_eq, h]
  omega

private lemma testPoly_eval_zero : testPoly.eval 0 = ((-17 : ℤ) : ℚ) := by
  unfold testPoly
  norm_num

private lemma testPoly_jets_pos (i : Fin ([1, 2] : List ℤ).length) (j : Fin 3) :
    (rowEntry testJetsPos i j : ℚ) =
      (6 : ℚ) * (Polynomial.taylor (([1, 2] : List ℤ)[i] : ℚ) testPoly).coeff j := by
  have hp : testPoly.degree < ↑(([1, 2] : List ℤ).length * 3) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    exact fun m hm => Polynomial.coeff_eq_zero_of_natDegree_lt
      ((testPoly_natDegree_lt [1, 2] rfl).trans_le hm)
  have hm := congrFun
    (Polynomial.hermiteMatrix_mulVec (J := 3) (fun k : Fin 2 => ([1, 2] : List ℤ)[k]) hp) (i, j)
  rw [Polynomial.taylorJet_apply] at hm
  rw [← hm]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_three, Matrix.map_apply, hermiteMatrix_apply,
      testJetsPos, testPoly, rowEntry, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, coeff_add, coeff_sub, coeff_C_mul,
      coeff_X_pow, coeff_X, coeff_C] <;>
    norm_num
  all_goals
    rw [show Nat.choose 4 2 = 6 by decide, show Nat.choose 5 2 = 10 by decide]
    norm_num

private lemma testPoly_jets_signed (i : Fin ([-1, 2] : List ℤ).length) (j : Fin 3) :
    (rowEntry testJetsSigned i j : ℚ) =
      (6 : ℚ) * (Polynomial.taylor (([-1, 2] : List ℤ)[i] : ℚ) testPoly).coeff j := by
  have hp : testPoly.degree < ↑(([-1, 2] : List ℤ).length * 3) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    exact fun m hm => Polynomial.coeff_eq_zero_of_natDegree_lt
      ((testPoly_natDegree_lt [-1, 2] rfl).trans_le hm)
  have hm := congrFun
    (Polynomial.hermiteMatrix_mulVec (J := 3) (fun k : Fin 2 => ([-1, 2] : List ℤ)[k]) hp) (i, j)
  rw [Polynomial.taylorJet_apply] at hm
  rw [← hm]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_three, Matrix.map_apply, hermiteMatrix_apply,
      testJetsSigned, testPoly, rowEntry, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, coeff_add, coeff_sub, coeff_C_mul,
      coeff_X_pow, coeff_X, coeff_C] <;>
    norm_num
  all_goals
    rw [show Nat.choose 4 2 = 6 by decide, show Nat.choose 5 2 = 10 by decide]
    norm_num

theorem recover_testPoly_zero : hermiteRecoverZero [1, 2] 3 6 testJetsPos = -17 :=
  hermiteRecoverZero_eq (H := testPoly) (by decide) (by decide) (testPoly_natDegree_lt [1, 2] rfl)
    testPoly_eval_zero rfl (by decide) fun i j => by
      have h := testPoly_jets_pos i j
      fin_cases i <;> fin_cases j <;> simpa [testJetsPos, rowEntry] using h

theorem recover_testPoly_signed : hermiteRecoverZero [-1, 2] 3 6 testJetsSigned = -17 :=
  hermiteRecoverZero_eq (H := testPoly) (by decide) (by decide) (testPoly_natDegree_lt [-1, 2] rfl)
    testPoly_eval_zero rfl (by decide) fun i j => by
      have h := testPoly_jets_signed i j
      fin_cases i <;> fin_cases j <;> simpa [testJetsSigned, rowEntry] using h

theorem recover_testPoly_mod32 : hermiteRecoverModPowTwo [1, 2] 3 5 6 testJetsPos = 15 :=
  hermiteRecoverModPowTwo_eq (H := testPoly) (H_zero := -17) (by decide) (by decide)
    (testPoly_natDegree_lt [1, 2] rfl) testPoly_eval_zero (by decide) testPoly_jets_pos
    (by decide) (by decide) ⟨-1, by decide⟩

-- Concrete entry bit-length bounds on the `6 × 6` Hermite and Cramer tables, and plain
-- `ComputableInPolyTime` composition checks (zero `Tidy` annotations).
example {row₁ row₂ : List ℤ} (hrow₁ : row₁ ∈ hermiteRows [-1, 2] 3) {z₁ : ℤ} (hz₁ : z₁ ∈ row₁)
    (hrow₂ : row₂ ∈ cramerColZeroRows (hermiteRows [-1, 2] 3) testJetsSigned.flatten)
    {z₂ : ℤ} (hz₂ : z₂ ∈ row₂) :
    intBits z₁ ≤ 6 * (2 + 1) + 1 ∧
    intBits z₂ ≤ 18 + 1 ∧
    ComputableInPolyTime
      (fun p : (ℤ × ℤ) × ℕ => modPowTwo ((p.1.1.ediv p.1.2) + (p.1.1.tdiv p.1.2)) p.2)
      (encProd (encProd encIntBin encIntBin) encUnary) encIntBin ∧
    ComputableInPolyTime
      (fun p : ℤ × ℤ => (p.1 / p.2) * (p.1 % p.2) + p.1.tmod p.2)
      (encProd encIntBin encIntBin) encIntBin ∧
    ComputableInPolyTime
      (fun q : (((List ℤ × ℕ) × ℕ) × ℤ) × List (List (List ℤ)) =>
        modPowTwo ((q.2.map (hermiteRecoverZero q.1.1.1.1 q.1.1.1.2 q.1.2)).sum) q.1.1.2)
      (encProd (encProd (encProd (encProd (encList encIntBin) encUnary) encUnary) encIntBin)
        (encList (encList (encList encIntBin))))
      encIntBin :=
  ⟨intBits_le_of_mem_hermiteRows (b := 2) (by decide +kernel) hrow₁ hz₁,
    intBits_le_of_mem_cramerColZeroRows (B := 18)
      (fun _ hr _ hz' => intBits_le_of_mem_hermiteRows (b := 2) (by decide +kernel) hr hz')
      (by decide +kernel) hrow₂ hz₂,
    by fun_prop, by fun_prop, by fun_prop⟩

end CslibFrontierTests.HermiteCramer

-- Regression tests intentionally export no declarations.

/-! Tests for confluent Hermite interpolation: Taylor jets, node-varying multiplicities and the
Chinese-remainder form. -/

namespace CslibFrontierTests.HermiteInterpolation

open Polynomial
open Cslib.ForMathlib.Polynomial (hermiteBasis hermiteMatrix)

/-! ### Concrete jets and matrix entries -/

/-- `p (1 + z) = 1 + 2 z + z ^ 2` for `p = X ^ 2`: the order-2 jet at `1` is `(1, 2)`. -/
example :
    taylorJet ![(1 : ℚ)] 2 (X ^ 2) (0, 0) = 1 ∧ taylorJet ![(1 : ℚ)] 2 (X ^ 2) (0, 1) = 2 := by
  refine ⟨?_, ?_⟩
  · change (taylor (1 : ℚ) (X ^ 2)).coeff 0 = 1
    rw [taylor_coeff_zero]
    simp
  · change (taylor (1 : ℚ) (X ^ 2)).coeff 1 = 2
    rw [taylor_coeff_one]
    norm_num

/-- Row `(t, j) = (2, 1)`, column `X ^ 3` (`finProdFinEquiv (1, 1) = 3`): `(3 choose 1) 2 ^ 2`. -/
example : hermiteMatrix ![1, 2] 2 (1, 1) (1, 1) = 12 := by
  decide

/-- The Hermite matrix of distinct nodes is nonsingular. -/
example : (hermiteMatrix ![1, 2, 3] 4).det ≠ 0 :=
  det_hermiteMatrix_ne_zero (by decide)

/-! ### Degenerate cases -/

/-- With no nodes the degree bound forces the zero polynomial. -/
example (p : ℚ[X]) (hp : p.degree < ↑(0 * 3)) : p = 0 :=
  eq_zero_of_taylorJet_eq_zero (t := Fin.elim0) (fun i => i.elim0) hp
    (funext fun r => r.1.elim0)

/-- With empty jets (`J = 0`) the degree bound forces the zero polynomial. -/
example (p : ℚ[X]) (hp : p.degree < ↑(2 * 0)) : p = 0 :=
  eq_zero_of_taylorJet_eq_zero (t := ![0, 1]) (fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all) hp (funext fun r => r.2.elim0)

/-! ### The hypotheses are needed -/

/-- The degree bound is sharp: `(X - 1) ^ 2` has degree `2 = 1 * 2` and vanishing order-2 jet at
the node `1`. -/
example : taylorJet ![(1 : ℚ)] 2 ((X - 1) ^ 2) = 0 ∧ ((X - 1) ^ 2 : ℚ[X]) ≠ 0 := by
  refine ⟨funext fun r => ?_, pow_ne_zero 2 (X_sub_C_ne_zero 1)⟩
  obtain ⟨i, j⟩ := r
  fin_cases i
  fin_cases j <;> simp

/-- Unit differences are needed: over `ZMod 4`, `2 X` has degree `1 < 2 * 1` and vanishes at the
nodes `0` and `2`, whose difference `2` is not a unit. -/
example : taylorJet ![(0 : ZMod 4), 2] 1 (C 2 * X) = 0 ∧ (C 2 * X : (ZMod 4)[X]) ≠ 0 := by
  refine ⟨funext fun r => ?_, ?_⟩
  · obtain ⟨i, j⟩ := r
    fin_cases i <;> fin_cases j
    all_goals simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, taylorJet_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, taylor_mul, taylor_C,
      taylor_X, Fin.val_eq_zero, mul_coeff_zero, coeff_C_zero, coeff_add, coeff_X_zero, zero_add,
      Pi.zero_apply]
    all_goals decide
  · intro h
    have := congrArg (·.coeff 1) h
    simp only [coeff_C_mul_X, coeff_zero] at this
    exact absurd this (by decide)

/-! ### Reconstruction -/

/-- The value at `0` of `X ^ 2 + 3`, recovered from its order-2 jets at the nodes `1, 2`. -/
example : (3 : ℚ) = ((hermiteMatrix ![1, 2] 2).det : ℚ)⁻¹ •
    (((hermiteMatrix ![1, 2] 2).map (Int.cast : ℤ → ℚ)).updateCol (⟨0, by decide⟩, ⟨0, by decide⟩)
      (taylorJet (fun i => ((![1, 2] : Fin 2 → ℤ) i : ℚ)) 2 (X ^ 2 + C 3))).det := by
  have h := eval_zero_eq_of_taylorJet ℚ (t := ![1, 2]) (J := 2) (by decide) (by decide)
    (by decide) (p := X ^ 2 + C 3) (by
      rw [show (X ^ 2 + C 3 : ℚ[X]).degree = 2 by compute_degree!]
      exact WithBot.coe_lt_coe.mpr (by norm_num))
  rw [← h]
  simp


/-! ### Node-varying multiplicities

Two nodes `1, 2` with multiplicities `1, 2`, and polynomials of degree less than `1 + 2 = 3`. The
Hermite basis polynomials are `E₀ = ((X - 2) / (1 - 2)) ^ 2 = (X - 2) ^ 2` and
`E₁ = (X - 1) / (2 - 1) = X - 1`, so `E₀ (0) = 4` and `E₁ (0) = -1`. For `p = X ^ 2 + 3`, at node
`1`, `p (1 + z) / E₀ (1 + z) = (4 + 2 z + z ^ 2) / (1 - z) ^ 2 ≡ 4 (mod z)`; at node `2`,
`p (2 + z) / E₁ (2 + z) = (7 + 4 z + z ^ 2) / (1 + z) ≡ 7 - 3 z (mod z ^ 2)`. Hence
`p = 4 (X - 2) ^ 2 + (X - 1) (7 - 3 (X - 2))`, and at `0`, `3 = 4 * 4 + (-1) * 13`. -/

/-- The nodes `1, 2`. -/
private abbrev node : Fin 2 → ℚ := ![1, 2]

/-- The multiplicities `1, 2`. -/
private abbrev mult : Fin 2 → ℕ := ![1, 2]

private theorem node_pairwise :
    ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).Pairwise fun i j => IsUnit (node i - node j) :=
  fun i _ j _ hij => isUnit_iff_ne_zero.mpr <| by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num

private theorem hermiteBasis_zero : hermiteBasis Finset.univ node mult 0 = (X - C 2) ^ 2 := by
  rw [hermiteBasis, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
    Finset.prod_singleton]
  norm_num [Ring.inverse_eq_inv']
  ring

private theorem hermiteBasis_one : hermiteBasis Finset.univ node mult 1 = X - C 1 := by
  rw [hermiteBasis, show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
    Finset.prod_singleton]
  norm_num [Ring.inverse_eq_inv']

/-- The Hermite quotient of `X ^ 2 + 3` at the node `1` of multiplicity `1` is `4`. -/
example : hermiteQuotient Finset.univ node mult 1 0 ((X ^ 2 + C 3 : ℚ[X]).comp (C 1 + C 1 * X)) =
    C 4 := by
  refine hermiteQuotient_eq_of_X_pow_dvd node_pairwise 1 (Finset.mem_univ 0)
    ((degree_C_le).trans_lt (by decide)) ⟨C 10 - C 3 * X, ?_⟩
  rw [hermiteBasis_zero]
  simp only [node, Matrix.cons_val_zero, add_comp, pow_comp, sub_comp, X_comp, C_comp]
  simp only [map_ofNat, map_one]
  ring

/-- The Hermite quotient of `X ^ 2 + 3` at the node `2` of multiplicity `2` is `7 - 3 z`. -/
example : hermiteQuotient Finset.univ node mult 1 1 ((X ^ 2 + C 3 : ℚ[X]).comp (C 2 + C 1 * X)) =
    C 7 - C 3 * X := by
  refine hermiteQuotient_eq_of_X_pow_dvd node_pairwise 1 (Finset.mem_univ 1) ?_ ⟨C 4, ?_⟩
  · refine (degree_sub_le _ _).trans_lt (max_lt ((degree_C_le).trans_lt (by decide)) ?_)
    exact (degree_C_mul_X_le _).trans_lt (by decide)
  · rw [hermiteBasis_one]
    simp only [node, Matrix.cons_val_one, Matrix.cons_val_zero, add_comp, pow_comp, sub_comp,
      X_comp, C_comp]
    simp only [map_ofNat, map_one]
    ring

/-- **(D.9) at two nodes of multiplicities `1, 2`.** Every polynomial of degree less than `3` has
`p (0) = E₀ (0) Q₀ (-1) + E₁ (0) Q₁ (-2) = 4 Q₀ (-1) - Q₁ (-2)`, where `Q_i` is the Hermite quotient
of `p` at the node `i`. -/
example (p : ℚ[X]) (hp : p.degree < 3) :
    p.eval 0 =
      4 * (hermiteQuotient Finset.univ node mult 1 0 (p.comp (C 1 + C 1 * X))).eval (-1) -
        (hermiteQuotient Finset.univ node mult 1 1 (p.comp (C 2 + C 1 * X))).eval (-2) := by
  have h3 : ∑ i ∈ Finset.univ, mult i = 3 := by decide
  rw [eval_eq_sum_hermiteBasis_mul_hermiteQuotient (J := mult) node_pairwise 1
      (by rw [h3]; exact_mod_cast hp) 0,
    Fin.sum_univ_two, hermiteBasis_zero, hermiteBasis_one]
  norm_num
  ring

end CslibFrontierTests.HermiteInterpolation
