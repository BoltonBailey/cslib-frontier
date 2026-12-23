/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
import CslibFrontier.Logics.Propositional.Algebraic.Induction
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Restriction
import CslibFrontier.Logics.Propositional.Algebraic.SubsetSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.LinearCombination

/-!
# Tests: algebraic refutations over the Boolean cube

An explicit Nullstellensatz refutation of `1/2 - x` of degree two, which has no polynomial
calculus refutation of degree one; the Impagliazzo–Pudlák–Sgall degree lower bound for the
unsatisfiable subset-sum instance `x₁ + x₂ + x₃ + x₄ = 5` over `ℚ` and over `ZMod 7`, next to the
refutations given by completeness; an instance over the field with nine elements, where `3!`
vanishes but `⌈3/2⌉! = 2` does not; the instance with no variables, which shows that the lower
bound needs `n ≥ 1`; a satisfiable system without refutations; and the clause polynomials of a
contradictory and of a satisfiable CNF formula.
-/

namespace CslibFrontierTests.ProofComplexity.Algebraic

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.Algebraic MvPolynomial

/-! ### The polynomial `1/2 - x` -/

/-- The polynomial `1/2 - x` in one variable over `ℚ`. -/
private noncomputable abbrev half : MvPolynomial (Fin 1) ℚ :=
  subsetSumPoly (fun _ => 1) (1 / 2)

/-- The identity `(1/2 - x) (2 - 4x) + (x² - x) (-4) = 1`. -/
private theorem half_identity :
    half * (C 2 - C 4 * X 0) + boolAxiom 0 * C (-4) = 1 := by
  have h2 : (C (1 / 2 : ℚ) : MvPolynomial (Fin 1) ℚ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← C_mul]; norm_num
  simp only [half, subsetSumPoly, boolAxiom, Fin.sum_univ_one, map_one, one_mul, map_neg,
    map_ofNat C 2, map_ofNat C 4]
  linear_combination (1 - 2 * X 0) * h2

private theorem totalDegree_X_le (i : Fin 1) : (X i : MvPolynomial (Fin 1) ℚ).totalDegree ≤ 1 :=
  (totalDegree_monomial_le _ _).trans (by simp)

/-- The identity `half_identity` is a Nullstellensatz refutation of `1/2 - x` with the Boolean
axiom, of degree two. -/
theorem half_ns : NS.RefutableInDegree ([half] ++ boolAxioms (Fin 1) ℚ) 2 := by
  have hmem : ∀ t ∈ (Finset.univ : Finset Bool),
      (if t then half else boolAxiom 0) ∈ [half] ++ boolAxioms (Fin 1) ℚ := by
    intro t _
    cases t
    · exact List.mem_append_right _ (boolAxiom_mem_boolAxioms 0)
    · exact List.mem_append_left _ (List.mem_singleton_self _)
  have hdeg : ∀ t ∈ (Finset.univ : Finset Bool),
      (if t then C 2 - C 4 * X 0 else C (-4) : MvPolynomial (Fin 1) ℚ) ≠ 0 →
        (if t then half else boolAxiom 0).totalDegree +
          (if t then C 2 - C 4 * X 0 else C (-4) : MvPolynomial (Fin 1) ℚ).totalDegree ≤ 2 := by
    intro t _ _
    cases t
    · simp only [Bool.false_eq_true, ite_false, totalDegree_C, add_zero]
      exact totalDegree_boolAxiom_le 0
    · simp only [ite_true]
      have h1 : half.totalDegree ≤ 1 := totalDegree_subsetSumPoly_le _ _
      have h2 : (C 2 - C 4 * X 0 : MvPolynomial (Fin 1) ℚ).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; omega)
          ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact totalDegree_X_le 0)))
      omega
  obtain ⟨P, hP, hPd⟩ := NS.exists_isProof_of_sum Finset.univ _ _ hmem hdeg
  refine ⟨P, ?_, hPd⟩
  convert hP using 1
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  exact half_identity.symm

/-- By the simulation of Nullstellensatz, `1/2 - x` is refuted by polynomial calculus in degree
two. -/
example : PC.RefutableInDegree ([half] ++ boolAxioms (Fin 1) ℚ) 2 := .of_ns half_ns

/-- Theorem 5.1 of Impagliazzo–Pudlák–Sgall for `n = 1`: no polynomial calculus refutation of
`1/2 - x` has degree one, so degree two is optimal. -/
example : ¬ PC.RefutableInDegree ([half] ++ boolAxioms (Fin 1) ℚ) 1 :=
  PC.not_refutableInDegree_subsetSumPoly (fun _ => one_ne_zero) _
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) (by simp)

/-- A satisfiable system has no refutation of any degree: `x = 1` solves `1 - x = 0`. -/
example (d : ℕ) : ¬ NS.RefutableInDegree
    ([subsetSumPoly (fun _ : Fin 1 => (1 : ℚ)) 1] ++ boolAxioms (Fin 1) ℚ) d := fun h =>
  h.not_isBoolSolution (fun _ => true) ((isBoolSolution_subsetSumPoly_iff _ _ _).2 (by simp))

/-- With no variables the subset-sum polynomial is the constant `m`, which refutes itself in
degree `0` when `m ≠ 0`. So Theorem 5.1 needs at least one variable. -/
example : PC.RefutableInDegree
    ([subsetSumPoly (fun _ : Fin 0 => (1 : ℚ)) 1] ++ boolAxioms (Fin 0) ℚ) 0 := by
  refine ⟨[1], .mem .nil ?_, List.mem_singleton_self _, by simp⟩
  simp [subsetSumPoly]

/-! ### Unsatisfiable subset-sum instances -/

/-- `x₁ + x₂ + x₃ + x₄ = 5` has no `0/1` solution over `ℚ`. -/
theorem five_ne (x : Fin 4 → Bool) : ∑ i, (fun _ => (1 : ℚ)) i * bitVal ℚ (x i) ≠ 5 := by
  rw [Fin.sum_univ_four]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> norm_num

/-- By completeness, `x₁ + x₂ + x₃ + x₄ = 5` is refuted by polynomial calculus in degree
`4 + 1`. -/
example : PC.RefutableInDegree
    ([subsetSumPoly (fun _ : Fin 4 => (1 : ℚ)) 5] ++ boolAxioms (Fin 4) ℚ) 5 :=
  (PC.refutableInDegree_subsetSumPoly_iff _ _).2 five_ne

/-- Theorem 5.1 of Impagliazzo–Pudlák–Sgall: `x₁ + x₂ + x₃ + x₄ = 5` has no polynomial calculus
refutation of degree `⌈4/2⌉ = 2` over `ℚ`. -/
example : ¬ PC.RefutableInDegree
    ([subsetSumPoly (fun _ : Fin 4 => (1 : ℚ)) 5] ++ boolAxioms (Fin 4) ℚ) 2 :=
  PC.not_refutableInDegree_subsetSumPoly (fun _ => one_ne_zero) _
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) (by simp)

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `x₁ + x₂ + x₃ + x₄ = 5` has no `0/1` solution over `ZMod 7`. -/
theorem five_ne_zmod (x : Fin 4 → Bool) :
    ∑ i, (fun _ => (1 : ZMod 7)) i * bitVal (ZMod 7) (x i) ≠ 5 := by
  rw [Fin.sum_univ_four]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> decide

/-- Over `ZMod 7`, where `⌈4/2⌉! = 2` is nonzero, the same instance is refuted in degree `5` but has
no Nullstellensatz refutation of degree `2`. -/
example :
    PC.RefutableInDegree
      ([subsetSumPoly (fun _ : Fin 4 => (1 : ZMod 7)) 5] ++ boolAxioms (Fin 4) (ZMod 7)) 5 ∧
    ¬ NS.RefutableInDegree
      ([subsetSumPoly (fun _ : Fin 4 => (1 : ZMod 7)) 5] ++ boolAxioms (Fin 4) (ZMod 7)) 2 :=
  ⟨(PC.refutableInDegree_subsetSumPoly_iff _ _).2 five_ne_zmod,
    NS.not_refutableInDegree_subsetSumPoly (fun _ => one_ne_zero) _ (by decide) (by simp)⟩

/-- Any ring `K` of cardinality strictly greater than `k` contains an element outside the
images of `0, …, k - 1`. -/
private theorem exists_ne_natCast_lt {K : Type*} [Ring K] {k : ℕ}
    (hk : k < Nat.card K) : ∃ m : K, ∀ j : ℕ, j < k → (j : K) ≠ m := by
  by_contra h
  push Not at h
  have hsurj : Function.Surjective fun j : Fin k => (j.val : K) := fun m => by
    obtain ⟨j, hj, hjm⟩ := h m
    exact ⟨⟨j, hj⟩, hjm⟩
  have hle := Nat.card_le_card_of_surjective _ hsurj
  rw [Nat.card_fin] at hle
  omega

/-- The field with nine elements, of characteristic three. -/
private abbrev GF9 := GaloisField 3 2

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The PC lower bound needs only `⌈n/2⌉!` to be nonzero. Over the field with nine elements, where
`3! = 6` vanishes but `⌈3/2⌉! = 2` does not, `x₁ + x₂ + x₃ = m` for an `m` outside `0, 1, 2, 3`
has exact PC degree threshold `⌈3/2⌉ + 1 = 3` (refutable in degrees `3` and `4`, not in degree
`2`). -/
example : ((Fintype.card (Fin 3)).factorial : GF9) = 0 ∧ ∃ m : GF9, ∀ d : ℕ,
    PC.RefutableInDegree ([subsetSumPoly (fun _ : Fin 3 => (1 : GF9)) m] ++ boolAxioms (Fin 3) GF9)
      d ↔ 3 ≤ d := by
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_fin, CharP.cast_eq_zero_iff GF9 3]
    decide
  obtain ⟨m, hm⟩ := exists_ne_natCast_lt (K := GF9) (k := 4) (by
    rw [GaloisField.card 3 2 (by norm_num)]; omega)
  refine ⟨m, fun d => ?_⟩
  have h2 : (((Fintype.card (Fin 3) + 1) / 2).factorial : GF9) ≠ 0 := by
    rw [Fintype.card_fin, Ne, CharP.cast_eq_zero_iff GF9 3]
    decide
  simpa using PC.refutableInDegree_subsetSumPoly_one_iff
    (fun j hj => hm j (by rw [Fintype.card_fin] at hj; omega)) h2 (d := d)

/-- Over `GF(4)` (characteristic `2`), where `2! = 0`, the arbitrary-field PC upper bound still
yields a degree-`3` refutation of `x₁ + x₂ + x₃ = m` for `m ∉ {0, 1}`, exercising the repeated-root
case. -/
example : ∃ m : GaloisField 2 2,
    PC.RefutableInDegree
      ([subsetSumPoly (fun _ : Fin 3 => (1 : GaloisField 2 2)) m] ++
        boolAxioms (Fin 3) (GaloisField 2 2)) 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, hm2⟩ := exists_ne_natCast_lt (K := GaloisField 2 2) (k := 2) (by
    rw [GaloisField.card 2 2 (by norm_num)]; omega)
  refine ⟨m, ?_⟩
  have hm : ∀ j : ℕ, j ≤ Fintype.card (Fin 3) → (j : GaloisField 2 2) ≠ m := by
    intro j hj
    rw [Fintype.card_fin] at hj
    have h2 : (2 : GaloisField 2 2) = 0 := by
      exact_mod_cast (CharP.cast_eq_zero_iff (GaloisField 2 2) 2 2).2 dvd_rfl
    interval_cases j
    · exact hm2 0 (by omega)
    · exact hm2 1 (by omega)
    · simpa [h2] using hm2 0 (by omega)
    · have h3 : (3 : GaloisField 2 2) = 1 := by
        calc (3 : GaloisField 2 2) = 2 + 1 := by norm_num
          _ = 1 := by rw [h2, zero_add]
      simpa [h3] using hm2 1 (by omega)
  simpa using PC.refutableInDegree_subsetSumPoly_one (ι := Fin 3) (F := GaloisField 2 2) hm

/-! ### CNF formulas -/

/-- The clause `x₀ ∨ ¬x₁` becomes `(1 - x₀) x₁`, which vanishes exactly where it is satisfied. -/
example : Clause.toBoolPoly ℚ [((0 : Fin 2), true), (1, false)] = (1 - X 0) * X 1 := by
  simp [Literal.truthPoly]

/-- The contradictory formula `v ∧ ¬v`. -/
def contra : CNF (Fin 1) := [[(0, true)], [(0, false)]]

/-- `v ∧ ¬v` is refuted by polynomial calculus in degree one, by adding its two clause
polynomials `1 - X v` and `X v`. -/
theorem contra_pc : PC.RefutableInDegree (contra.toBoolPolys ℚ ++ boolAxioms (Fin 1) ℚ) 1 := by
  have hpos : (1 - X 0 : MvPolynomial (Fin 1) ℚ) ∈ contra.toBoolPolys ℚ ++ boolAxioms (Fin 1) ℚ :=
    List.mem_append_left _ (by simp [contra, CNF.toBoolPolys, Literal.truthPoly])
  have hneg : (X 0 : MvPolynomial (Fin 1) ℚ) ∈ contra.toBoolPolys ℚ ++ boolAxioms (Fin 1) ℚ :=
    List.mem_append_left _ (by simp [contra, CNF.toBoolPolys, Literal.truthPoly])
  have h := PC.IsProof.linear 1 1 ((PC.IsProof.nil.mem hpos).mem hneg)
    (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (List.mem_cons_self ..)
  rw [map_one, one_mul, one_mul, sub_add_cancel] at h
  refine ⟨_, h, List.mem_cons_self .., ?_⟩
  rw [PC.degree_le_iff]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · simp
  · exact totalDegree_X_le 0
  · exact (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X_le 0))

/-- Soundness for CNF formulas: `v ∧ ¬v` is unsatisfiable. -/
example : ¬ contra.Satisfiable :=
  let ⟨_, hls, h1, _⟩ := contra_pc
  CNF.not_satisfiable_of_pc hls h1

/-- Completeness for CNF formulas: `v ∧ ¬v` is refuted by Nullstellensatz in degree `1 + 1`. -/
example : NS.RefutableInDegree (contra.toBoolPolys ℚ ++ boolAxioms (Fin 1) ℚ)
    (Fintype.card (Fin 1) + 1) :=
  (CNF.ns_refutableInDegree_iff (w := 1) (by decide)).2
    (let ⟨_, hls, h1, _⟩ := contra_pc; CNF.not_satisfiable_of_pc hls h1)

/-- The satisfiable formula `v` has no refutation of any degree. -/
example (d : ℕ) : ¬ NS.RefutableInDegree
    (CNF.toBoolPolys ℚ [[((0 : Fin 1), true)]] ++ boolAxioms (Fin 1) ℚ) d := fun ⟨_, hP, _⟩ =>
  CNF.not_satisfiable_of_ns hP ⟨fun _ => true, by decide⟩

/-! ### Completeness degree: `max D (n + 1)` for PC vs. `n + D` for NS -/

private noncomputable abbrev oneAddProd : MvPolynomial (Fin 2) ℚ :=
  1 + X 0 * X 1

private theorem totalDegree_oneAddProd : oneAddProd.totalDegree = 2 := by
  have hprod : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ).totalDegree = 2 := by
    rw [totalDegree_mul_of_isDomain (X_ne_zero 0) (X_ne_zero 1), totalDegree_X, totalDegree_X]
  rw [oneAddProd,
    totalDegree_add_eq_right_of_totalDegree_lt (by rw [totalDegree_one, hprod]; omega), hprod]

private theorem not_isBoolSolution_oneAddProd (x : Fin 2 → Bool) :
    ¬ IsBoolSolution [oneAddProd] x := by
  intro h
  have hx := h oneAddProd (List.mem_singleton_self _)
  simp only [oneAddProd, map_add, map_one, map_mul, eval_X, bitPoint] at hx
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hx0, hx1] at hx

private def pairBool (b₀ b₁ : Bool) : Fin 2 → Bool := fun i => if i = 0 then b₀ else b₁

private theorem eval_parallelogram_of_totalDegree_le_one {p : MvPolynomial (Fin 2) ℚ}
    (hp : p.totalDegree ≤ 1) :
    eval (bitPoint (pairBool false false)) p + eval (bitPoint (pairBool true true)) p =
      eval (bitPoint (pairBool true false)) p + eval (bitPoint (pairBool false true)) p := by
  rw [p.as_sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m 0 + m 1 ≤ 1 := by
    have hle : (m.sum fun _ e => e) ≤ 1 := (Finset.le_sup hm).trans hp
    rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
  have hmon (b₀ b₁ : Bool) :
      eval (bitPoint (pairBool b₀ b₁)) (monomial m (p.coeff m)) =
        p.coeff m * (bitVal ℚ b₀ ^ m 0 * bitVal ℚ b₁ ^ m 1) := by
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp [bitPoint, pairBool]
  rw [hmon, hmon, hmon, hmon]
  have hcases : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]

/-- For `1 + X₀ X₁` (`n = 2`, `D = 2`), polynomial calculus refutes the system in degree
`max D (n + 1) = 3` by the refutation bound, whereas Nullstellensatz requires
degree `n + D = 4` (showing `n + D` is sharp for Nullstellensatz). -/
example :
    PC.RefutableInDegree ([oneAddProd] ++ boolAxioms (Fin 2) ℚ) 3 ∧
    NS.RefutableInDegree ([oneAddProd] ++ boolAxioms (Fin 2) ℚ) 4 ∧
    ¬ NS.RefutableInDegree ([oneAddProd] ++ boolAxioms (Fin 2) ℚ) 3 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (PC.refutableInDegree_max_iff (F := [oneAddProd]) (D := 2)
      (by simpa using totalDegree_oneAddProd.le)).2 not_isBoolSolution_oneAddProd
  · simpa using (NS.refutableInDegree_iff (F := [oneAddProd]) (D := 2)
      (by simpa using totalDegree_oneAddProd.le)).2 not_isBoolSolution_oneAddProd
  · rintro ⟨P, hP, hdeg⟩
    let G := [oneAddProd] ++ boolAxioms (Fin 2) ℚ
    let i0 : Fin G.length := ⟨0, by simp [G]⟩
    have heval (x : Fin 2 → Bool) :
        eval (bitPoint x) oneAddProd * eval (bitPoint x) (P i0) = 1 := by
      have h1 := congrArg (eval (bitPoint x)) hP
      rw [map_sum, map_one, Finset.sum_eq_single i0] at h1
      · simpa [i0, G] using h1
      · rintro ⟨k, hk⟩ _ hi
        cases k with
        | zero => exact absurd rfl hi
        | succ k =>
          have hmem : (boolAxioms (Fin 2) ℚ).get ⟨k, by simpa [G] using hk⟩ ∈
              boolAxioms (Fin 2) ℚ := List.get_mem _ _
          obtain ⟨j, hj⟩ := mem_boolAxioms.1 hmem
          have hget : G.get ⟨k + 1, hk⟩ = boolAxiom j := by
            simpa [G] using hj.symm
          rw [map_mul, hget, eval_boolAxiom, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have h00 : eval (bitPoint (pairBool false false)) (P i0) = 1 := by
      simpa [oneAddProd, bitPoint, pairBool] using heval (pairBool false false)
    have h10 : eval (bitPoint (pairBool true false)) (P i0) = 1 := by
      simpa [oneAddProd, bitPoint, pairBool] using heval (pairBool true false)
    have h01 : eval (bitPoint (pairBool false true)) (P i0) = 1 := by
      simpa [oneAddProd, bitPoint, pairBool] using heval (pairBool false true)
    have h11 : eval (bitPoint (pairBool true true)) (P i0) = 1 / 2 := by
      have h := heval (pairBool true true)
      simp [oneAddProd, bitPoint, pairBool] at h
      linarith
    have hpne : P i0 ≠ 0 := fun h => by simp [h] at h00
    have hdp : oneAddProd.totalDegree + (P i0).totalDegree ≤ 3 := by
      have := (NS.degree_le_iff.1 hdeg) i0 hpne
      simpa [i0, G] using this
    have hp1 : (P i0).totalDegree ≤ 1 := by
      have := totalDegree_oneAddProd; omega
    have hpar := eval_parallelogram_of_totalDegree_le_one hp1
    linarith

/-! ### Exact PC vs. static NS thresholds for unit-weight subset sum -/

/-- Exact thresholds on `x₁ + x₂ + x₃ + x₄ = 5` over `ℚ`: dynamic polynomial calculus has exact
threshold `⌈4/2⌉ + 1 = 3` (Impagliazzo–Pudlák–Sgall), whereas static Nullstellensatz has exact
threshold `4 + 1 = 5` (Forbes–Shpilka–Tzameret–Wigderson; ratio `5/3`, approaching `2` as
`n → ∞`). -/
example (d : ℕ) :
    (PC.RefutableInDegree
      ([subsetSumPoly (fun _ : Fin 4 => (1 : ℚ)) 5] ++ boolAxioms (Fin 4) ℚ) d ↔ 3 ≤ d) ∧
    (NS.RefutableInDegree
      ([subsetSumPoly (fun _ : Fin 4 => (1 : ℚ)) 5] ++ boolAxioms (Fin 4) ℚ) d ↔ 5 ≤ d) := by
  have hm : ∀ j : ℕ, j ≤ Fintype.card (Fin 4) → (j : ℚ) ≠ 5 := by
    intro j hj
    rw [Fintype.card_fin] at hj
    exact_mod_cast (show j ≠ 5 by omega)
  exact ⟨by simpa using PC.refutableInDegree_subsetSumPoly_one_iff hm (by norm_num),
    by simpa using NS.refutableInDegree_subsetSumPoly_one_iff hm
        (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))⟩

/-- Over `ZMod 7` (`4! = 24 ≡ 3 ≠ 0`), `x₁ + x₂ + x₃ + x₄ = 5` has PC threshold `3` and NS
threshold `5`. -/
example :
    PC.RefutableInDegree
      ([subsetSumPoly (fun _ : Fin 4 => (1 : ZMod 7)) 5] ++ boolAxioms (Fin 4) (ZMod 7)) 3 ∧
    ¬ NS.RefutableInDegree
      ([subsetSumPoly (fun _ : Fin 4 => (1 : ZMod 7)) 5] ++ boolAxioms (Fin 4) (ZMod 7)) 4 ∧
    NS.RefutableInDegree
      ([subsetSumPoly (fun _ : Fin 4 => (1 : ZMod 7)) 5] ++ boolAxioms (Fin 4) (ZMod 7)) 5 := by
  have hm : ∀ j : ℕ, j ≤ Fintype.card (Fin 4) → (j : ZMod 7) ≠ 5 := by
    intro j hj
    rw [Fintype.card_fin] at hj
    interval_cases j <;> decide
  exact ⟨(PC.refutableInDegree_subsetSumPoly_one_iff hm (by decide)).2 (by simp),
    NS.not_refutableInDegree_subsetSumPoly_one 5 (by decide) (by simp),
    (NS.refutableInDegree_subsetSumPoly_one_iff hm (by decide)).2 (by simp)⟩

/-! ### Induction principle: concrete clause-level and polynomial-encoding boundary checks -/

/-- The `0`-step induction principle `IND₁` consists of the two unit clauses `x₀` and `¬x₀`,
translating to `[1 - X 0, X 0]`. -/
example :
    CNF.inductionCNF 0 = [[(0, true)], [(0, false)]] ∧
    (CNF.inductionCNF 0).toBoolPolys ℤ = [1 - X (0 : Fin 1), X (0 : Fin 1)] := by
  have h : CNF.inductionCNF 0 = [[(0, true)], [(0, false)]] := by decide
  refine ⟨h, ?_⟩
  rw [h]
  simp [CNF.toBoolPolys, Clause.toBoolPoly, Literal.truthPoly, Std.Internal.Sat.Literal.negate]

/-- The `2`-step induction principle `IND₃` (Buss–Pitassi 1998, §3 Example 1, p. 4) has the four
clauses `x₀`, `¬x₀ ∨ x₁`, `¬x₁ ∨ x₂`, and `¬x₂`, translating to `1 - X 0`, `X 0 * (1 - X 1)`,
`X 1 * (1 - X 2)`, and `X 2`. -/
example :
    CNF.inductionCNF 2 =
      [[(0, true)], [(0, false), (1, true)], [(1, false), (2, true)], [(2, false)]] ∧
    (CNF.inductionCNF 2).toBoolPolys ℤ =
      [1 - X (0 : Fin 3), X 0 * (1 - X 1), X 1 * (1 - X 2), X 2] := by
  have h : CNF.inductionCNF 2 =
      [[(0, true)], [(0, false), (1, true)], [(1, false), (2, true)], [(2, false)]] := by decide
  refine ⟨h, ?_⟩
  rw [h]
  simp [CNF.toBoolPolys, Clause.toBoolPoly, Literal.truthPoly, Std.Internal.Sat.Literal.negate]

/-- Sharp `n + 1 < 2 ^ d` static Nullstellensatz thresholds at `n = 0` (`IND₁`), `n = 2` (`IND₃`),
`n = 3` (`IND₄`), `n = 6` (`IND₇`), and `n = 7` (`IND₈`) across `ℤ`, `ℚ`, `ZMod 2`, and the
non-domain ring `ZMod 4`, alongside constant Resolution, PC, and PCR upper bounds. -/
example :
    NS.RefutableInDegree ((CNF.inductionCNF 0).toBoolPolys ℤ) 1 ∧
    ¬ NS.RefutableInDegree ((CNF.inductionCNF 0).toBoolPolys ℤ ++ boolAxioms (Fin 1) ℤ) 0 ∧
    NS.RefutableInDegree ((CNF.inductionCNF 2).toBoolPolys (ZMod 4)) 2 ∧
    ¬ NS.RefutableInDegree
      ((CNF.inductionCNF 3).toBoolPolys (ZMod 4) ++ boolAxioms (Fin 4) (ZMod 4)) 2 ∧
    NS.RefutableInDegree ((CNF.inductionCNF 6).toBoolPolys ℤ) 3 ∧
    ¬ NS.RefutableInDegree ((CNF.inductionCNF 7).toBoolPolys ℚ ++ boolAxioms (Fin 8) ℚ) 3 ∧
    PC.RefutableInDegree ((CNF.inductionCNF 3).toBoolPolys (ZMod 4)) 2 ∧
    PC.RefutableInSize ((CNF.inductionCNF 3).toBoolPolys (ZMod 4)) 16 ∧
    PC.RefutableInDegree ((CNF.inductionCNF 3).toPCRPolys (ZMod 4)) 3 ∧
    (CNF.inductionCNF 3).RefutableInWidth 2 ∧
    (CNF.inductionCNF 3).RefutableInSize 9 := by
  have : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨NS.refutableInDegree_inductionCNF 0,
    NS.not_refutableInDegree_inductionCNF 0,
    NS.refutableInDegree_inductionCNF 2,
    fun h => absurd ((NS.refutableInDegree_inductionCNF_iff (R := ZMod 4)).1 h) (by decide),
    NS.refutableInDegree_inductionCNF 6,
    fun h => absurd ((NS.refutableInDegree_inductionCNF_iff (R := ℚ)).1 h) (by decide),
    PC.refutableInDegree_inductionCNF 3,
    PC.refutableInSize_inductionCNF 3,
    PC.refutableInDegree_inductionCNF_toPCRPolys 3,
    CNF.refutableInWidth_inductionCNF 3,
    CNF.refutableInSize_inductionCNF 3⟩

/-- Concrete instantiation of the unbounded separation `exists_inductionCNF_degree_separation`
at `c = 10` across `ℚ`, `ZMod 2`, and `ZMod 4`. -/
example :
    ∃ n : ℕ,
      (CNF.inductionCNF n).RefutableInWidth 2 ∧
      PC.RefutableInDegree ((CNF.inductionCNF n).toBoolPolys ℚ) 2 ∧
      PC.RefutableInDegree ((CNF.inductionCNF n).toPCRPolys (ZMod 2)) 3 ∧
      ¬ NS.RefutableInDegree
        ((CNF.inductionCNF n).toBoolPolys (ZMod 4) ++ boolAxioms (Fin (n + 1)) (ZMod 4)) 10 := by
  have : Fact (1 < 4) := ⟨by decide⟩
  obtain ⟨n, hres, hpc, hpcr, hns⟩ := exists_inductionCNF_degree_separation.{0} 10
  exact ⟨n, hres, hpc ℚ, hpcr (ZMod 2), hns (ZMod 4)⟩

end CslibFrontierTests.ProofComplexity.Algebraic
