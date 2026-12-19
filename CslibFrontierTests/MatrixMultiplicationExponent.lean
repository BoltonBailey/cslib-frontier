/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.AsymptoticRank
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.NineQuarters
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Characteristic
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Perimeter
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.ValuedPerimeter
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Specialization
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # The matrix multiplication exponent: checked instances

The trivial algorithm shows that `3` is an admissible exponent over `ℚ`, so the set of admissible
exponents is nonempty; every admissible exponent is at least `2`, so `omega ℚ` is a true infimum
with `2 ≤ omega ℚ ≤ 3`; and the headline gives `omega ℚ ≤ 9 / 4` and circuits of size
`O(n ^ (9/4 + 1/100))`. Over `𝔽₂` a circuit can output the product of every pair of matrices
without computing matrix multiplication in the formal model. Over every nontrivial commutative
semiring `omega` is the rank exponent. For example, `ℕ × ℤ` has exponent three. -/

namespace CslibFrontierTests.MatrixMultiplicationExponent

open Cslib.Circuits.Arithmetic.MatrixMultiplication

/-- The trivial algorithm: `3` is admissible. -/
example : AdmissibleExponent ℚ 3 :=
  admissibleExponent_three

/-- Admissible exponents are at least `2`. -/
example : 2 ≤ (3 : ℝ) :=
  two_le_of_admissibleExponent (K := ℚ) admissibleExponent_three

/-- `omega ℚ ≤ 3`. -/
example : omega ℚ ≤ 3 :=
  omega_le_of_admissibleExponent admissibleExponent_three

/-- `omega ℚ ≥ 2`: the infimum is over exponents at least `2`. -/
example : 2 ≤ omega ℚ :=
  le_csInf ⟨3, admissibleExponent_three⟩ fun _ hτ => two_le_of_admissibleExponent hτ

/-- Block recursion on the trivial algorithm for `2 × 2` matrices (`8 ≤ 2 ^ 3`) recovers the
exponent `3`. -/
example : AdmissibleExponent ℚ 3 :=
  admissibleExponent_of_rank (by norm_num) (Cslib.Tensor.rank_mm 2 2 2)
    (by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num) (by norm_num)

/-- Nonzero additive units and zero divisors can coexist with a cubic exponent.
In `ℕ × ℤ` the first coordinate of `1` still has no additive inverse. -/
example : omega (ℕ × ℤ) = 3 := by
  rw [omega_eq_three_iff, isAddUnit_iff_exists]
  rintro ⟨d, -, hd⟩
  exact Nat.succ_ne_zero d.1 (congrArg Prod.fst hd)

/-- **`ω ≤ 9/4` over `ℚ`.** -/
example : omega ℚ ≤ 9 / 4 :=
  omega_le_nine_quarters ℚ

open Cslib.Circuits in
/-- Circuits of size `O(n ^ (9/4 + 1/100))` for every positive `n`. -/
example : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ C : Circuit (arithSignature ℚ) (n * n + n * n) (n * n),
      ComputesMatMul ℚ C ∧ (C.size : ℝ) ≤ c * (n : ℝ) ^ (9 / 4 + 1 / 100 : ℝ) :=
  admissibleExponent_nine_quarters ℚ (1 / 100) (by norm_num)

/-- The same over any field of characteristic zero, for instance `ℝ`. -/
example : omega ℝ ≤ 9 / 4 :=
  omega_le_nine_quarters ℝ

/-- The finite field itself realizes the exponent, with arbitrarily small positive slack. -/
example : AdmissibleExponent (ZMod 2) (9 / 4) :=
  admissibleExponent_nine_quarters _

/-- Distinct evaluation nodes exist in the algebraic closure of the two-element field. -/
example : omega (AlgebraicClosure (ZMod 2)) ≤ 9 / 4 :=
  omega_le_nine_quarters _

/-! ### Formal versus semantic correctness

Over `𝔽₂` every element satisfies `c ^ 2 = c`. So a circuit that multiplies the `1 × 1` matrices
`(a)` and `(b)` and squares the result outputs `a b` on every input. It does not compute matrix
multiplication: its output is the polynomial `(X₀ X₁) ^ 2`, not `X₀ X₁`. -/

section Formal

open Cslib.Circuits MvPolynomial

/-- The polynomials in the inputs of `1 × 1` matrix multiplication over `𝔽₂`. -/
private abbrev P := MvPolynomial (Fin (1 * 1 + 1 * 1)) (ZMod 2)

/-- The product of the two inputs, as a function of the inputs. -/
private def ab {U : Type*} [Mul U] (x : Fin (1 * 1 + 1 * 1) → U) : U :=
  leftMatrix x 0 0 * rightMatrix x 0 0

/-- A circuit that outputs the square of the product of the two inputs. -/
private theorem exists_squaring :
    ∃ C : Circuit (arithSignature (ZMod 2)) (1 * 1 + 1 * 1) (1 * 1),
      C.Computes (arithInterpretationWith (ZMod 2) (MvPolynomial.C : ZMod 2 → P))
        fun x _ => ab x * ab x := by
  have h : Synthesis (arithInterpretationWith (ZMod 2) (MvPolynomial.C : ZMod 2 → P))
      (inputs _) {fun x => ab x * ab x} 2 :=
    (Synthesis.arith_mul (s := inputs _) (f := fun x : Fin (1 * 1 + 1 * 1) → P => leftMatrix x 0 0)
      (g := fun x => rightMatrix x 0 0) ⟨_, rfl⟩ ⟨_, rfl⟩).trans
      (Synthesis.arith_mul (f := ab) (g := ab) (Set.mem_union_right _ rfl)
        (Set.mem_union_right _ rfl))
  obtain ⟨C, hC, -⟩ := (h.mono Set.Subset.rfl (fun _ ⟨_, e⟩ => e.symm) le_rfl :
    Synthesis _ (inputs _) (Set.range fun (_ : Fin (1 * 1)) x => ab x * ab x) 2)
      |>.exists_circuit_outputs
  exact ⟨C, hC⟩

/-- The squaring circuit outputs the product of any two `1 × 1` matrices over `𝔽₂`. -/
example : ∃ C : Circuit (arithSignature (ZMod 2)) (1 * 1 + 1 * 1) (1 * 1),
    (∀ A B : Matrix (Fin 1) (Fin 1) (ZMod 2),
      C.eval (arithInterpretation (ZMod 2)) (matrixInputs (ZMod 2) A B) = entry (ZMod 2) (A * B)) ∧
    ¬ ComputesMatMul (ZMod 2) C := by
  obtain ⟨C, hC⟩ := exists_squaring
  refine ⟨C, fun A B => funext fun t => ?_, fun h => ?_⟩
  · change C.eval (arithInterpretationWith (ZMod 2) id) _ t = _
    have e := C.eval_arithInterpretationWith_mvPolynomial id (matrixInputs (ZMod 2) A B) t
    rw [Function.comp_id, hC] at e
    have hl : eval (matrixInputs (ZMod 2) A B) (leftMatrix X 0 0) = A 0 0 := by
      rw [leftMatrix_apply, eval_X]
      exact congrFun (congrFun (leftMatrix_matrixInputs A B) 0) 0
    have hr : eval (matrixInputs (ZMod 2) A B) (rightMatrix X 0 0) = B 0 0 := by
      rw [rightMatrix_apply, eval_X]
      exact congrFun (congrFun (rightMatrix_matrixInputs A B) 0) 0
    have hsq : ∀ c : ZMod 2, c * c = c := by decide
    rw [← e]
    simp only [ab, map_mul, hl, hr, hsq]
    simp [entry, Matrix.mul_apply, Fin.eq_zero]
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have e := congrFun h 0
    rw [hC] at e
    have hx : (ab (X : Fin (1 * 1 + 1 * 1) → P)) ≠ 0 := mul_ne_zero (X_ne_zero _) (X_ne_zero _)
    have hd : (ab (X : Fin (1 * 1 + 1 * 1) → P)).totalDegree = 2 := by
      rw [ab, leftMatrix_apply, rightMatrix_apply,
        totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _), totalDegree_X, totalDegree_X]
    have he : entry P (leftMatrix X * rightMatrix X) 0 = ab X := by
      simp [entry, Matrix.mul_apply, ab, Fin.eq_zero]
    rw [he] at e
    have := congrArg totalDegree e
    rw [totalDegree_mul_of_isDomain hx hx, hd] at this
    omega

end Formal

/-! ### Rank of a fixed tensor and its powers -/

open Cslib Cslib.Tensor in
/-- An empty input leg gives rank zero even with infinitely many output coordinates. -/
example (T : Tensor ℕ (Fin 0) (Fin 3) ℕ) : rank T = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact rank_le_iff.mpr ⟨0, 0, 0, funext fun x => Fin.elim0 x⟩

open Cslib Cslib.Tensor in
/-- The quadratic lower bound guarantees asymptotic rank at least four at side two over `𝔽₂`. -/
example : 4 ≤ asymptoticRank (mm 2 2 2 : Tensor (ZMod 2) _ _ _) := by
  rw [asymptoticRank_mm (ZMod 2) 2 (by decide)]
  calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (two_le_omega (ZMod 2))

/-! ### The exponent is the rank exponent, over every field -/

section RankExponent

open Cslib Cslib.Tensor

/-- The flattening bound: a rank decomposition of `⟨2, 2, 2⟩` has at least `4` terms. -/
example {r : ℕ} (h : Rank r (mm 2 2 2 : Tensor (ZMod 2) _ _ _)) : 4 ≤ r :=
  mul_self_le_of_rank_mm h

/-- Over `𝔽₂`, `omega` is the rank exponent. -/
example : omega (ZMod 2) = rankExponent (ZMod 2) :=
  omega_eq_rankExponent (ZMod 2)

/-- Over `𝔽₂`, circuits below an exponent give rank decompositions below it. -/
example {τ : ℝ} (hτ : omega (ZMod 2) < τ) : ∃ c : ℝ, 0 < c ∧ ∀ D : ℕ, 1 ≤ D →
    ∃ r : ℕ, (r : ℝ) ≤ c * (D : ℝ) ^ τ ∧ Rank r (mm D D D : Tensor (ZMod 2) _ _ _) :=
  exists_rank_mm_le_rpow (ZMod 2) hτ

/-- Neither of the fields of orders four and eight contains the other. Their exponents agree. -/
example : omega (GaloisField 2 2) = omega (GaloisField 2 3) :=
  omega_eq_of_charP _ _ 2

/-- The integer criterion recovers the quadratic lower bound from flattening rank. -/
example : 2 ≤ omega (ZMod 2) := by
  have h := (div_le_omega_iff_rank_pow (ZMod 2) 2 1 (by decide)).mpr fun n r _ hr => by
    simpa [pow_two] using mul_self_le_of_rank_mm hr
  simpa using h

/-- Over the rational function field, even transcendental coefficients preserve the exponent. -/
example : omega (RatFunc (ZMod 2)) = omega (ZMod 2) :=
  omega_eq_of_algebra _ _

/-- The extension of four elements has degree two in characteristic two. Expanding the two
inputs of the rectangular product costs a factor of four. -/
example : Rank 120 (mm 2 3 5 : Tensor (ZMod 2) _ _ _) := by
  have h := Rank.restrictScalars (K := ZMod 2) (L := GaloisField 2 2)
    (T := mm 2 3 5) (r := 30) (by rw [map_mm]; exact rank_mm 2 3 5)
  simpa [GaloisField.finrank 2 (by decide : 2 ≠ 0)] using h

/-- The strict saving below `5/2` over the rationals also occurs over some prime field. -/
example : ∃ (p : ℕ) (_ : Fact p.Prime), omega (ZMod p) < 5 / 2 :=
  exists_prime_field_of_omega_lt ((omega_le_nine_quarters ℚ).trans_lt (by norm_num))

/-- The integer per-size lower bound over prime fields would give the exponent lower bound over
every nontrivial commutative ring. -/
example (R : Type*) [CommRing R] [Nontrivial R]
    (h : ∀ (p : ℕ) [Fact p.Prime], ∀ n r : ℕ, 2 ≤ n →
      Rank r (mm n n n : Tensor (ZMod p) _ _ _) → n ^ 9 ≤ r ^ 4) :
    9 / 4 ≤ omega R := by
  by_contra! hs
  obtain ⟨p, _, hp⟩ := exists_prime_field_of_omega_lt hs
  exact hp.not_ge ((div_le_omega_iff_rank_pow (ZMod p) 9 4 (by decide)).mpr (h p))

end RankExponent

/-- Combining the characteristic-zero upper bound with the spectral lower bound constrains
every triangular placement over the rationals, including a shared label of price zero. -/
example (F : Cslib.PartyTensor.SpectralPoint ℚ (Fin 3)) :
    F.wireExponent 0 2 + F.wireExponent 0 1 + F.wireExponent 1 2 ≤
      9 / 4 * F.unitExponent ![0, 1, 2] :=
  (perimeter_le_omega_mul_unitExponent F 0 1 2).trans
    (mul_le_mul_of_nonneg_right (omega_le_nine_quarters ℚ) (F.unitExponent_nonneg _))

/-- The tripod comparison of §1.3: a perimeter of six and a shared-label rate of eight thirds,
in the same positive units, force the exponent to be at least nine fourths. -/
example {K : Type} [Field K] (F : Cslib.PartyTensor.SpectralPoint K (Fin 3)) {u : ℝ} (hu : 0 < u)
    (hP : F.wireExponent 0 2 + F.wireExponent 0 1 + F.wireExponent 1 2 = 6 * u)
    (hD : F.unitExponent ![0, 1, 2] = (8 / 3) * u) : 9 / 4 ≤ omega K := by
  have h := perimeter_le_omega_mul_unitExponent F 0 1 2
  rw [hP, hD] at h
  apply le_of_mul_le_mul_right _ hu
  nlinarith only [h]

/-- Over `𝔽₂`, a slope-`2` valued integral spectral lift on `HahnSeries ℚ (AlgebraicClosure 𝔽₂)`
attains `omega (ZMod 2)` and assigns exact weight `exp (-1)` to the valuation-`1/2` uniformizer. -/
example :
    ∃ G : Cslib.PartyTensor.IntegralSpectralPoint
        (Cslib.PartyTensor.HahnValRing (AlgebraicClosure (ZMod 2))) (Fin 3),
      (G (Cslib.PartyTensor.scalar _ (Fin 3) (HahnSeries.single (1 / 2 : ℚ) 1)) : ℝ) =
        Real.exp (-1) ∧
      2 ≤ (G.comapBase Cslib.PartyTensor.constants_le_hahnValRing).toSpectralPoint.wireExponent 0 2
          + (G.comapBase Cslib.PartyTensor.constants_le_hahnValRing).toSpectralPoint.wireExponent
            0 1
          + (G.comapBase Cslib.PartyTensor.constants_le_hahnValRing).toSpectralPoint.wireExponent
            1 2 ∧
      (G.comapBase Cslib.PartyTensor.constants_le_hahnValRing).toSpectralPoint.wireExponent 0 2
          + (G.comapBase Cslib.PartyTensor.constants_le_hahnValRing).toSpectralPoint.wireExponent
            0 1
          + (G.comapBase Cslib.PartyTensor.constants_le_hahnValRing).toSpectralPoint.wireExponent
            1 2 ≤ 9 / 4 := by
  obtain ⟨G, hval, hperim⟩ :=
    exists_hahn_valued_lift_attaining_omega (ZMod 2) (b := 2) two_pos
  refine ⟨G, ?_, hperim ▸ two_le_omega (ZMod 2), hperim ▸ omega_le_nine_quarters (ZMod 2)⟩
  have h1 := hval (HahnSeries.single (1 / 2 : ℚ) 1) (1 / 2)
    (Cslib.PartyTensor.hahnAddVal_single_one _)
  simpa [show -((1 / 2 : ℚ) : ℝ) * 2 = -1 by norm_num] using h1

end CslibFrontierTests.MatrixMultiplicationExponent
