/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger, Anthropic, PBC,
Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger, Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.StraightLineProgram
import Mathlib.Data.Fintype.Perm -- shake: keep
import CslibFrontier.Foundations.Algebra.Group.ZPowCoprime
import Mathlib.Data.ZMod.Units -- shake: keep
import Mathlib.RingTheory.Int.Basic
import CslibFrontier.Foundations.Algebra.Negacyclic
import CslibFrontier.Foundations.Algebra.BigOperators.WriteSteps
import CslibFrontier.Foundations.Algebra.Polynomial.LagrangeInversion
import Mathlib.RingTheory.Polynomial.Basic
import CslibFrontier.Foundations.Algebra.Quaternion.BpInfinity

/-!
# Algebraic foundations tests

Consolidated tests for group straight-line programs, coprime integer powers,
negacyclic quotients, write-step sums, Lagrange inversion, and `B_{p,∞}`.
-/

set_option linter.privateModule false

/-! ## Group straight-line programs: checked executable witnesses -/
namespace CslibFrontierTests.Foundations.Algebra.Group.StraightLineProgram

open Cslib.Circuits Cslib.Group.StraightLineProgram

private abbrev S3 := Equiv.Perm (Fin 3)

/-- Standard generators of `S₃`: the transposition `(0 1)` of order `2` and the 3-cycle
`(0 1 2) = (0 1) * (1 2)` of order `3` (under left-action composition `(f * g) x = f (g x)`). -/
private def genS3 : Fin 2 → S3
  | 0 => Equiv.swap 0 1
  | 1 => Equiv.swap 0 1 * Equiv.swap 1 2

/-- 5-gate group circuit computing `(gen 1)⁻¹ * (gen 0 * gen 1)` in `S₃`. -/
private def sampleCircuit : Circuit (groupSignature (Fin 2)) 0 1 :=
  let p0 : Program (groupSignature (Fin 2)) 0 0 := .empty
  let p1 := p0.gate ⟨.gen 0, Fin.elim0⟩
  let p2 := p1.gate ⟨.gen 1, Fin.elim0⟩
  let p3 := p2.gate ⟨.mul, fun i ↦ if i = 0 then .gate 0 else .gate 1⟩
  let p4 := p3.gate ⟨.inv, fun _ ↦ .gate 1⟩
  let p5 := p4.gate ⟨.mul, fun i ↦ if i = 0 then .gate 3 else .gate 2⟩
  ⟨p5, fun _ ↦ .gate 4⟩

/-- Concrete evaluation in `S₃` with `genS3 0 = (0 1)` and `genS3 1 = (0 1 2)`:
`(0 1 2)⁻¹ * ((0 1) * (0 1 2)) = (0 2)`. This value differs from the `inv ↦ id` evaluation
`(0 1 2) * ((0 1) * (0 1 2)) = (0 1)`, the reversed-`.mul` evaluation
`((0 1 2) * (0 1)) * (0 1 2)⁻¹ = (1 2)`, and their combination
`((0 1 2) * (0 1)) * (0 1 2) = (0 1)`. -/
example :
    sampleCircuit.size = 5 ∧
    sampleCircuit.eval (groupInterpretation genS3) Fin.elim0 0 = Equiv.swap 0 2 ∧
    sampleCircuit.eval (groupInterpretation genS3) Fin.elim0 0 =
      (genS3 1)⁻¹ * (genS3 0 * genS3 1) ∧
    sampleCircuit.eval (groupInterpretation genS3) Fin.elim0 0 ≠
      genS3 1 * (genS3 0 * genS3 1) ∧
    sampleCircuit.eval (groupInterpretation genS3) Fin.elim0 0 ≠
      (genS3 1 * genS3 0) * (genS3 1)⁻¹ ∧
    sampleCircuit.eval (groupInterpretation genS3) Fin.elim0 0 ≠
      (genS3 1 * genS3 0) * genS3 1 := by
  decide

/-- Empty-generator / trivial-group boundary witness: a 1-gate `.one` circuit over
`∅ : Set (Equiv.Perm (Fin 1))` evaluates to `1` in size `1 = (1 + Nat.log 2 1) ^ 2`. -/
private def oneCircuit : Circuit (groupSignature (∅ : Set (Equiv.Perm (Fin 1)))) 0 1 :=
  ⟨.gate .empty ⟨.one, Fin.elim0⟩, fun _ ↦ .gate 0⟩

example :
    oneCircuit.size = 1 ∧
    oneCircuit.eval (groupInterpretation Subtype.val) Fin.elim0 0 = 1 := by
  decide

end CslibFrontierTests.Foundations.Algebra.Group.StraightLineProgram

/-! ## Common roots for coprime integer exponents: checked instances -/
namespace CslibFrontierTests.Foundations.Algebra.ZPowCoprime

/-! ### The root formula -/

/-- The root `y ^ s * w ^ t` of `y`, with Mathlib's extended Euclidean coefficients
`s = Int.gcdA e f`, `t = Int.gcdB e f`. -/
example {N : ℕ} (e f : ℤ) (w y : (ZMod N)ˣ) (hef : Int.gcd e f = 1) (h : w ^ e = y ^ f) :
    (y ^ Int.gcdA e f * w ^ Int.gcdB e f) ^ e = y :=
  (Commute.all w y).zpow_mul_zpow_zpow_eq_right
    (by have := Int.gcd_eq_gcd_ab e f; rw [hef] at this; exact_mod_cast this.symm) h

/-- The same element is an `f`-th root of `w`. -/
example {N : ℕ} (e f : ℤ) (w y : (ZMod N)ˣ) (hef : Int.gcd e f = 1) (h : w ^ e = y ^ f) :
    (y ^ Int.gcdA e f * w ^ Int.gcdB e f) ^ f = w :=
  (Commute.all w y).zpow_mul_zpow_zpow_eq_left
    (by have := Int.gcd_eq_gcd_ab e f; rw [hef] at this; exact_mod_cast this.symm) h

/-- The warm-up `e = 3`, `f = 2`: from `w ^ 3 = y ^ 2`, `(y / w) ^ 3 = y` (`s = 1`, `t = -1`). -/
example {N : ℕ} (w y : (ZMod N)ˣ) (h : w ^ (3 : ℤ) = y ^ (2 : ℤ)) : (y / w) ^ 3 = y := by
  have := (Commute.all w y).zpow_mul_zpow_zpow_eq_right (s := 1) (t := -1) (by norm_num) h
  rw [zpow_one, zpow_neg_one, ← div_eq_mul_inv] at this
  exact_mod_cast this

/-- A negative exponent in the hypothesis: `w ^ 5 = y ^ (-3)` gives `(y ^ 2 * w ^ 3) ^ 5 = y`. -/
example {N : ℕ} (w y : (ZMod N)ˣ) (h : w ^ (5 : ℤ) = y ^ (-3 : ℤ)) :
    (y ^ (2 : ℤ) * w ^ (3 : ℤ)) ^ (5 : ℤ) = y :=
  (Commute.all w y).zpow_mul_zpow_zpow_eq_right (by norm_num) h

/-- Edge case `m = 1`, `n = 0`, which are coprime: then `a = b ^ 0 = 1` and the root is `b`. -/
example {N : ℕ} (a b : (ZMod N)ˣ) (h : a ^ (1 : ℤ) = b ^ (0 : ℤ)) :
    (b ^ (1 : ℤ) * a ^ (0 : ℤ)) ^ (1 : ℤ) = b :=
  (Commute.all a b).zpow_mul_zpow_zpow_eq_right (by norm_num) h

/-- Uniqueness needs no commutativity: in any group, an element with `c ^ 2 = b` and `c ^ 3 = a`
is `b ^ (-1) * a`. -/
example {G : Type*} [Group G] {a b c : G} (hb : c ^ (2 : ℤ) = b) (ha : c ^ (3 : ℤ) = a) :
    c = b ^ (-1 : ℤ) * a ^ (1 : ℤ) :=
  eq_zpow_mul_zpow_of_zpow_eq (by norm_num) hb ha

/-- The additive form, in `ℤ`: `3 • 10 = 2 • 15` gives the common root `5 = 1 • 15 + (-1) • 10`. -/
example : (1 : ℤ) • (15 : ℤ) + (-1 : ℤ) • (10 : ℤ) = 5 ∧
    (3 : ℤ) • ((1 : ℤ) • (15 : ℤ) + (-1 : ℤ) • (10 : ℤ)) = 15 :=
  ⟨by norm_num, AddCommute.zsmul_add_zsmul_zsmul_eq_right (n := 2) (AddCommute.all _ _)
    (by norm_num) (by norm_num)⟩

/-! ### A concrete instance in `(ZMod 35)ˣ` -/

/-- `32 = 2 ^ 5` as a unit modulo `35`, with inverse `23`. The inverse is explicit so that `decide`
evaluates negative powers; `ZMod.unitOfCoprime` does not reduce under `decide`. -/
def a35 : (ZMod 35)ˣ := ⟨32, 23, by decide, by decide⟩

/-- `8 = 2 ^ 3` as a unit modulo `35`, with inverse `22`. -/
def b35 : (ZMod 35)ˣ := ⟨8, 22, by decide, by decide⟩

example : a35 ^ (3 : ℤ) = b35 ^ (5 : ℤ) := by decide

/-- With `3 * 2 + 5 * (-1) = 1`, the root `b ^ 2 * a ^ (-1)` is `2`. -/
example : ((b35 ^ (2 : ℤ) * a35 ^ (-1 : ℤ) : (ZMod 35)ˣ) : ZMod 35) = 2 := by decide

example : (b35 ^ (2 : ℤ) * a35 ^ (-1 : ℤ)) ^ (3 : ℤ) = b35 :=
  (Commute.all a35 b35).zpow_mul_zpow_zpow_eq_right (n := 5) (by norm_num) (by decide)

example : (b35 ^ (2 : ℤ) * a35 ^ (-1 : ℤ)) ^ (5 : ℤ) = a35 :=
  (Commute.all a35 b35).zpow_mul_zpow_zpow_eq_left (m := 3) (by norm_num) (by decide)

/-! ### Client steps -/

/-- The step before the identity in the proof of Theorem 10.7 of [BonehShoup2023]: a prime `e`
and `f ≠ 0` with `|f| < e` are coprime. -/
example {e : ℕ} (he : e.Prime) {f : ℤ} (hf : f ≠ 0) (hlt : |f| < e) : IsCoprime (e : ℤ) f :=
  ((Nat.prime_iff_prime_int.mp he).irreducible.coprime_iff_not_dvd).mpr
    fun hdvd => hf (Int.eq_zero_of_abs_lt_dvd hdvd hlt)

/-- Splitting an aggregated relation: from `πx ^ p = πy ^ r` with `p`, `r` coprime, one element
`π` has `π ^ r = πx` and `π ^ p = πy`. -/
example {N : ℕ} (πx πy : (ZMod N)ˣ) {p r : ℤ} (hpr : IsCoprime p r) (h : πx ^ p = πy ^ r) :
    ∃ π : (ZMod N)ˣ, π ^ r = πx ∧ π ^ p = πy := by
  obtain ⟨π, h1, h2⟩ := (zpow_eq_zpow_iff_of_isCoprime hpr).mp h
  exact ⟨π, h1.symm, h2.symm⟩

/-- The characterization for commuting elements of a noncommutative group: `c ^ 3` and `c ^ 2`
commute in `Equiv.Perm (Fin 3)`, and `2`, `3` are coprime. -/
example (c : Equiv.Perm (Fin 3)) :
    (c ^ (3 : ℤ)) ^ (2 : ℤ) = (c ^ (2 : ℤ)) ^ (3 : ℤ) ↔
      ∃ d, c ^ (3 : ℤ) = d ^ (3 : ℤ) ∧ c ^ (2 : ℤ) = d ^ (2 : ℤ) :=
  ((Commute.refl c).zpow_zpow 3 2).zpow_eq_zpow_iff_of_isCoprime ⟨-1, 1, by norm_num⟩

/-! ### The hypotheses are needed -/

/-- Coprimality: in `(ZMod 3)ˣ`, `1 ^ 2 = (-1) ^ 2`, and `-1` is not a square. -/
example : ∃ w y : (ZMod 3)ˣ, w ^ (2 : ℤ) = y ^ (2 : ℤ) ∧ ∀ c : (ZMod 3)ˣ, c ^ (2 : ℤ) ≠ y :=
  ⟨1, -1, by decide, by decide⟩

/-- Coprimality, with `m = n = 0`: `a ^ 0 = b ^ 0` always holds, a common root would force
`a = 1`, and `0`, `0` are not coprime. -/
example : ¬ IsCoprime (0 : ℤ) 0 ∧ ∃ a b : (ZMod 3)ˣ, a ^ (0 : ℤ) = b ^ (0 : ℤ) ∧
    ¬ ∃ c : (ZMod 3)ˣ, a = c ^ (0 : ℤ) ∧ b = c ^ (0 : ℤ) :=
  ⟨by rw [isCoprime_zero_left]; exact not_isUnit_zero, -1, 1, by decide, by decide⟩

/-- Commutativity: a transposition `a` and a 3-cycle `b` in `Equiv.Perm (Fin 3)` have
`a ^ 2 = b ^ 3` with `2 * (-1) + 3 * 1 = 1`, but `(b ^ (-1) * a) ^ 2 ≠ b`, and no `c` has
`a = c ^ 3` and `b = c ^ 2`. -/
example : ∃ a b : Equiv.Perm (Fin 3), a ^ (2 : ℤ) = b ^ (3 : ℤ) ∧
    (b ^ (-1 : ℤ) * a ^ (1 : ℤ)) ^ (2 : ℤ) ≠ b ∧
    ¬ ∃ c : Equiv.Perm (Fin 3), a = c ^ (3 : ℤ) ∧ b = c ^ (2 : ℤ) :=
  ⟨Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2, by decide, by decide, by decide⟩

end CslibFrontierTests.Foundations.Algebra.ZPowCoprime

/-! ## Checked computations in the negacyclic ring `Negacyclic R n`, which is `R[X] / (X^n + 1)`
for -/
namespace CslibFrontierTests.Foundations.Algebra.Negacyclic

open Cslib Negacyclic

/-- `X` in `(ZMod 7)[X] / (X^4 + 1)`. -/
abbrev X₇ : Negacyclic (ZMod 7) 4 := ofCoeffs ![0, 1, 0, 0]

/-- `X^4 = -1`: the fourth power wraps with a sign. -/
example : X₇ ^ 4 = -1 := by decide

/-- `X^3 · X = -1` over `ℤ`, with no wrap modulus. -/
example : (ofCoeffs ![0, 0, 0, 1] : Negacyclic ℤ 4) * ofCoeffs ![0, 1, 0, 0] = -1 := by decide

/-- `(1 + X) (1 + X^3) = X + X^3` modulo `X^4 + 1`. -/
example : (ofCoeffs ![1, 1, 0, 0] : Negacyclic ℤ 4) * ofCoeffs ![1, 0, 0, 1] =
    ofCoeffs ![0, 1, 0, 1] := by decide

/-- The same coefficient vectors multiply differently pointwise: `*` is never the Pi product. -/
example : (ofCoeffs ![1, 1, 0, 0] : Negacyclic ℤ 4) * ofCoeffs ![1, 0, 0, 1] ≠
    ofCoeffs (![1, 1, 0, 0] * ![1, 0, 0, 1]) := by decide

/-- `1` is the constant polynomial, and `algebraMap` embeds constants. -/
example : (1 : Negacyclic ℤ 3) = ofCoeffs ![1, 0, 0] := by decide

example : (algebraMap ℤ (Negacyclic ℤ 3) 5).coeffs = ![5, 0, 0] := by
  ext i
  fin_cases i <;> simp

/-- Numerals are constant polynomials. -/
example : (7 : Negacyclic ℤ 2).coeffs = ![7, 0] := by
  ext i
  fin_cases i <;> simp

/-- At `n = 0` the ring is the zero ring by choice; the quotient `ℤ[X] / (2)` is not. -/
example : (1 : Negacyclic ℤ 0) = 0 := by decide

example : Fintype.card (Negacyclic (ZMod 3) 2) = 9 := by
  rw [Fintype.card_congr coeffsEquiv]
  simp

/-- `innerPoly` is the dot product over `Negacyclic`. -/
example : ofCoeffs (innerPoly ![![0, 1], ![1, 1]] ![![0, 1], ![2, 0]] : Fin 2 → ℤ) =
    ![ofCoeffs ![0, 1], ofCoeffs ![1, 1]] ⬝ᵥ ![ofCoeffs ![0, 1], ofCoeffs ![2, 0]] := by
  decide

end CslibFrontierTests.Foundations.Algebra.Negacyclic

/-! ## Tests of sums over contents, as a client: two cells with contents in `Bool`. The first step
Tests of sums over contents, as a client: two cells with contents in `Bool`. The first step -/
namespace CslibFrontierTests.Foundations.Algebra.BigOperators.WriteSteps

open Finset

/-- Guess the cell `false`: the content `true` has the weight `2`, and `false` the weight `3`. -/
def guess : WriteStep ℤ Bool Bool where
  Choice := Bool
  choices := univ
  written := {false}
  weight ω _ := if ω then 2 else 3
  contents ω _ _ := ω
  read := ∅

/-- Write the negation of the cell `false` in the cell `true`, with the weight `5` or `7`. -/
def negate : WriteStep ℤ Bool Bool where
  Choice := Unit
  choices := univ
  written := {true}
  weight _ y := if y false then 5 else 7
  contents _ y _ := !y false
  read := {false}

/-- The weight of the executions that end with `true` in the second cell: `3 * 7`. -/
theorem exec_eq (σ : Bool → Bool) :
    WriteStep.exec [guess, negate] (fun y => if y true then 1 else 0) σ = 21 := by
  simp [guess, negate, Finset.piecewise]

theorem sequential : WriteStep.Sequential [guess, negate] := by
  refine WriteStep.Sequential.of_pairwise ?_ ?_
  · simp [guess, negate]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨by simp [guess], fun _ _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩⟩,
      by simp [negate], fun _ _ y y' h => by simp [negate, h false]⟩

/-- The sum over the contents of the two cells of the product of the factors. -/
example (σ : Bool → Bool) :
    ∑ y with ∀ c ∉ WriteStep.writtenCells [guess, negate], y c = σ c,
      ([guess, negate].map fun s => s.factor y).prod * (if y true then 1 else 0) = 21 :=
  (WriteStep.sum_prod_factor_mul_eq_exec sequential _ σ).trans (exec_eq σ)

end CslibFrontierTests.Foundations.Algebra.BigOperators.WriteSteps

/-! ## Lagrange inversion for a fixed point: concrete checks -/
namespace CslibFrontierTests.LagrangeInversion

open Polynomial

/-- The fixed point `t` of the nonlinear polynomial `G(y) = (t - 2 t²) + t y + y²` agrees with the
degree-`4` Lagrange sum modulo `(t)²` while leaving a strictly nonzero remainder `∉ (t)⁴`. -/
example :
    let t : ℚ[X] := X
    let J : Ideal ℚ[X] := Ideal.span {t}
    let G : ℚ[X][X] := C (t - 2 * t ^ 2) + C t * X + X ^ 2
    let rem : ℚ[X] := t - ∑ m ∈ Finset.range 4, ((m : ℚ) + 1)⁻¹ • (G ^ (m + 1)).coeff m
    G.coeff 0 ≠ 0 ∧ G.coeff 1 ≠ 0 ∧ derivative G ≠ 0 ∧
      rem ∈ J ^ 2 ∧ rem ≠ 0 ∧ rem ∉ J ^ 4 := by
  intro t J G rem
  set a : ℚ[X] := t - 2 * t ^ 2
  have hG_c : G.coeff 0 = a ∧ G.coeff 1 = t ∧ G.coeff 2 = 1 := by
    simp only [G, a, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]
    refine ⟨?_, ?_, ?_⟩ <;> simp
  have h0_mem : G.coeff 0 ∈ J := by
    rw [hG_c.1]
    change t - 2 * t ^ 2 ∈ J
    rw [sq, ← mul_assoc]
    exact Ideal.sub_mem _ (Ideal.subset_span rfl) (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  have hfix : G.eval t = t := by
    simp only [G, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    ring
  have hG2 : G ^ 2 = C (a ^ 2) + C (2 * t ^ 2 - 4 * t ^ 3) * X + C (2 * a + t ^ 2) * X ^ 2 +
      C (2 * t) * X ^ 3 + X ^ 4 := by
    simp only [G, a, map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have hG2_c : (G ^ 2).coeff 0 = a ^ 2 ∧ (G ^ 2).coeff 1 = 2 * t ^ 2 - 4 * t ^ 3 ∧
      (G ^ 2).coeff 2 = 2 * a + t ^ 2 ∧ (G ^ 2).coeff 3 = 2 * t := by
    simp only [hG2, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  have hG3_2 : (G ^ 3).coeff 2 = 3 * t ^ 2 - 9 * t ^ 3 + 6 * t ^ 4 := by
    rw [show G ^ 3 = G ^ 2 * G by ring, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      hG2_c.1, hG2_c.2.1, hG2_c.2.2.1, hG_c.1, hG_c.2.1, hG_c.2.2]
    simp only [a]
    ring
  have hG4_3 : (G ^ 4).coeff 3 = 12 * t ^ 3 - 44 * t ^ 4 + 40 * t ^ 5 := by
    rw [show G ^ 4 = G ^ 2 * G ^ 2 by ring, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      hG2_c.1, hG2_c.2.1, hG2_c.2.2.1, hG2_c.2.2.2]
    simp only [a]
    ring
  have hcoeff3 : rem.coeff 3 = 2 := by
    simp only [rem, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_one, hG_c.1, hG2_c.2.1, hG3_2, hG4_3, Algebra.smul_def, Polynomial.algebraMap_eq,
      coeff_sub, coeff_add, coeff_C_mul, a, t, coeff_X, coeff_X_pow, coeff_ofNat_mul]
    norm_num
  have hnot_mem : rem ∉ J ^ 4 := by
    intro hmem4
    rw [show J ^ 4 = Ideal.span {t ^ 4} from Ideal.span_singleton_pow t 4,
      Ideal.mem_span_singleton] at hmem4
    obtain ⟨q, hq⟩ := hmem4
    have hc : rem.coeff 3 = 0 := by
      rw [hq]
      simp [t, coeff_X_pow_mul']
    linarith
  refine ⟨fun h => ?_, hG_c.2.1 ▸ X_ne_zero, fun h => ?_,
    sub_sum_coeff_pow_mem_of_eval_eq (F := ℚ) h0_mem (hG_c.2.1 ▸ Ideal.subset_span rfl)
      (Ideal.subset_span rfl) hfix (e := 2) (N := 4) (by norm_num),
    fun h => hnot_mem (h ▸ Ideal.zero_mem _), hnot_mem⟩
  · have hc := congrArg (fun p : ℚ[X] => p.coeff 1) (hG_c.1.symm.trans h)
    simp [a, t, coeff_X_pow] at hc
  · have hc := congrArg (fun p : ℚ[X][X] => p.coeff 1) h
    simp [G, derivative_C, derivative_X, derivative_pow] at hc

/-- `t + y ^ 2` has weight at least two for the ideal `(t)`. -/
example : HasWeight (Ideal.span {(X : ℚ[X])}) 2 (C X + X ^ 2 : ℚ[X][X]) :=
  hasWeight_two_of_coeff_mem (by simp) (by simp)

end CslibFrontierTests.LagrangeInversion

/-! ## Checked clients for the `B_{p,∞}` quaternion algebra presentation and reduced norm. -/
namespace Cslib.BpInfinity

open scoped Quaternion

example : i 3 * i 3 = (-1 : BpInfinity 3) := by simp

example : j 3 * j 3 = (-3 : BpInfinity 3) := by simp

example : i 3 * j 3 = k 3 ∧ j 3 * i 3 = -k 3 := by simp

example :
    reducedNorm ((1 : BpInfinity 3) + (2 : ℚ) • i 3 + (3 : ℚ) • j 3 + (4 : ℚ) • k 3) =
      80 := by
  rw [i_eq_mk, j_eq_mk, k_eq_mk]
  rw [show
    (1 : BpInfinity 3) + (2 : ℚ) • QuaternionAlgebra.mk 0 1 0 0 +
        (3 : ℚ) • QuaternionAlgebra.mk 0 0 1 0 +
        (4 : ℚ) • QuaternionAlgebra.mk 0 0 0 1 =
      QuaternionAlgebra.mk 1 2 3 4 by ext <;> norm_num]
  norm_num

example :
    reducedNorm (QuaternionAlgebra.mk 1 2 3 4 : BpInfinity 3) = 80 := by
  norm_num

example :
    0 < reducedNorm (QuaternionAlgebra.mk 1 2 3 4 : BpInfinity 3) := by
  apply reducedNorm_pos (by norm_num)
  intro h
  have := congrArg QuaternionAlgebra.re h
  norm_num at this

end Cslib.BpInfinity
