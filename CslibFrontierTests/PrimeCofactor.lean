/-
Copyright (c) 2026 Erik Demaine, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Christian Reitwiessner
-/

module

import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.PrimeCofactor
import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.ResidueAccess
import CslibFrontier.Foundations.Data.BitString.MultiplicativeEnumeration
import CslibFrontier.Foundations.Data.BitString.WeightedEnumeration
import CslibFrontier.Foundations.NumberTheory.FiniteField.GeneratorProducts
import CslibFrontier.Foundations.NumberTheory.PrimeCollisionWindow
import CslibFrontier.Foundations.NumberTheory.PrimeWindowBounds
import CslibFrontier.Foundations.NumberTheory.PrimeWindowSign
import Mathlib.Tactic.NormNum

/-!
# Prime-window cofactor, bounds, sign, collision windows, and finite-field products

Consolidated concrete checks covering prime cofactors, weighted residues, closed prime
collision windows, prime-window product bounds, prime-window CRT sign detection, and
finite-field generator products.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PrimeCofactor

open Cslib Cslib.Complexity Turing.MultiTapeTM Finset

-- The numerator mask and cofactor factors share the same total window predicate.
example : primeWindowTest 7 3 5 = true := by decide
example : primeWindowTest 7 3 7 = true := by decide
example : primeWindowTest 7 3 3 = false := by decide
example : primeWindowTest 7 3 4 = false := by decide
example : primeWindowTest 7 3 11 = false := by decide
example : primeWindowTest 7 3 0 = false := by decide

example : (fun p : ℕ => if primeWindowTest 7 3 p then 4 else 0) ∈
    CountingFunction 1 encNat encNat :=
  CountingFunction.ite
    (CountingFunction.primeWindowTest_mem (.const 7) (.const 3) ComputableInPolyTime.id')
    (CountingFunction.of_polyTime (.const 4)) (CountingFunction.of_polyTime (.const 0))

instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩
instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem cofactor_five : primeCofactor 7 3 5 = 2 := by
  rw [primeCofactor_eq_val]
  decide

private theorem cofactor_seven : primeCofactor 7 3 7 = 5 := by
  rw [primeCofactor_eq_val]
  decide

-- The cofactor is one when the only prime is omitted, or when the window is empty.
private theorem cofactor_two : primeCofactor 2 1 2 = 1 := by
  rw [primeCofactor_eq_val]
  decide

example : primeCofactor 3 7 5 = 1 := by
  rw [primeCofactor_eq_val]
  decide

example : (primeCofactor 7 3 5 : ZMod 5) ≠ 0 := primeCofactor_ne_zero _ _

example : primeCofactor 7 3 0 = 0 := primeCofactor_eq_zero_of_not_prime (by decide) _ _
example : primeCofactor 7 3 1 = 0 := primeCofactor_eq_zero_of_not_prime (by decide) _ _
example : primeCofactor 7 3 4 = 0 := primeCofactor_eq_zero_of_not_prime (by decide) _ _

example : primeWindowCoefficient 7 3 5 0 4 = 2 := by
  rw [primeWindowCoefficient_eq_val, cofactor_five]
  decide +kernel

example : primeWindowCoefficient 7 3 5 1 4 = 4 := by
  rw [primeWindowCoefficient_eq_val, cofactor_five]
  decide +kernel

example : primeWindowCoefficient 7 3 7 0 6 = 4 := by
  rw [primeWindowCoefficient_eq_val, cofactor_seven]
  decide +kernel

example : primeWindowCoefficient 7 3 7 1 6 = 1 := by
  rw [primeWindowCoefficient_eq_val, cofactor_seven]
  decide +kernel

example : primeWindowCoefficient 2 1 2 0 1 = 1 := by
  rw [primeWindowCoefficient_eq_val, cofactor_two]
  decide +kernel

example : primeWindowCoefficient 2 1 2 1 1 = 0 := by
  rw [primeWindowCoefficient_eq_val, cofactor_two]
  decide +kernel

example : primeWindowCoefficient 7 3 0 10 4 = 0 :=
  primeWindowCoefficient_eq_zero_of_not_prime (by decide) _ _ _ _
example : primeWindowCoefficient 7 3 1 10 4 = 0 :=
  primeWindowCoefficient_eq_zero_of_not_prime (by decide) _ _ _ _
example : primeWindowCoefficient 7 3 4 10 4 = 0 :=
  primeWindowCoefficient_eq_zero_of_not_prime (by decide) _ _ _ _

example : primeWindowCoefficient 7 3 5 100 0 = 0 := primeWindowCoefficient_zero _ _ _ _

-- The hypothesis accepts the exact natural-to-integer congruence of the residue interface.
example : (primeWindowCoefficient 7 3 5 1 4 : ℤ) *
    (∏ q ∈ (Nat.primesLE 7 \ Nat.primesLE 3).erase 5, (q : ℤ)) ≡ -2 [ZMOD 5] := by
  have h := primeWindowCoefficient_modEq (Y := 7) (L := 3) (p := 5) (k := 1) (r := 4)
    (X := -1) (by decide) (by decide)
  norm_num at h ⊢
  exact h

-- The subtype bridge does not need a nonzero distinguished modulus.
example : crtCofactor (fun q : ↥({0, 5} : Finset ℕ) => (q.val : ℤ)) ⟨0, by decide⟩ = 5 := by
  rw [crtCofactor_finset]
  decide

example : (∏ w : Fin 2 → Bool,
    if BitString.binaryValue (List.ofFn w) ∈ ({1, 3} : Finset ℕ)
      then BitString.binaryValue (List.ofFn w) + 1 else 1) = 8 := by
  rw [BitString.prod_binaryValue_mem (k := 4) (by decide) ({1, 3} : Finset ℕ)
    (by decide) (fun i : ℕ => i + 1)]
  decide

example : (∏ w : Fin 0 → Bool,
    if BitString.binaryValue (List.ofFn w) < 0 then (7 : ℕ) else 1) = 1 := by
  rw [BitString.prod_binaryValue_lt (by decide : 0 ≤ 2 ^ 0) (fun _ => (7 : ℕ))]
  decide

/-- A variable binary window endpoint is handled by one uniform F_5 cofactor certificate. -/
example : (fun Y : ℕ => primeCofactor (Y + 7) 3 5) ∈ CountingFunction 5 encNat encNat :=
  CountingFunction.primeCofactor_mem Decoder.nat
    (ComputableInPolyTime.binary_add' ComputableInPolyTime.id' (.const 7)) (.const 3) (.const 5)

/-- A binary exponent of unbounded value is kept inside modular powering. -/
example : (fun k : ℕ => primeWindowCoefficient 7 3 5 k (k % 5)) ∈
    CountingFunction 5 encNat encNat := by
  simpa only [Nat.zero_max, Function.comp_apply] using
    CountingFunction.primeWindowCoefficient_mem (a := 0) Decoder.nat
      (.const 7) (.const 3) (.const 5) ComputableInPolyTime.id'
      (CountingFunction.of_polyTime
        (ComputableInPolyTime.binary_mod.comp (ComputableInPolyTime.id'.prod (.const 5))))

/-- The parent's access interface supplies the congruence directly, with no magnitude or
canonicality premise needed by the coefficient theorem. -/
example {α : Type} {X : α → ℤ} (R : IntegerResidueAccess X) (w : α) (Y L k : ℕ)
    (p : ↥(Nat.primesLE Y \ Nat.primesLE L)) (hp : R.admissible w p.val) :
    (primeWindowCoefficient Y L p.val k (R.residue (w, p.val)) : ℤ) *
        crtCofactor (fun q : ↥(Nat.primesLE Y \ Nat.primesLE L) => (q.val : ℤ)) p ≡
      (2 : ℤ) ^ k * X w [ZMOD (p.val : ℤ)] :=
  primeWindowCoefficient_modEq_subtype Y L k _ p (R.residue_modEq hp)

/-- The one uniform residue certificate composes with the polynomial-time selected modulus.
The represented integer is absent from the resulting machine inputs and outputs. -/
example {α : Type} {enc : α ↪ List Bool} {X : α → ℤ} {a : ℕ}
    (D : Decoder enc) (R : IntegerResidueAccess X) (hR : R.InCountingFunction a enc)
    {Y L p k : α → ℕ} (hY : ComputableInPolyTime Y enc encNat)
    (hL : ComputableInPolyTime L enc encNat) (hp : ComputableInPolyTime p enc encNat)
    (hk : ComputableInPolyTime k enc encNat) :
    (fun w => primeWindowCoefficient (Y w) (L w) (p w) (k w) (R.residue (w, p w))) ∈
      CountingFunction (max a 5) enc encNat :=
  CountingFunction.primeWindowCoefficient_mem D hY hL hp hk
    (CountingFunction.preprocess hR.2 (ComputableInPolyTime.id'.prod hp))

end CslibFrontierTests.PrimeCofactor

namespace CslibFrontierTests.PrimeCollisionWindow

open Nat Cslib.ForMathlib.Nat

example : closedPrimes 3 7 = {3, 5, 7} := by decide
example : closedPrimes 7 14 = {7, 11, 13} := by decide
example : ((closedPrimes 3 7).filter fun p => Nat.ModEq p 0 21).card = 2 := by decide
example : ((closedPrimes 7 14).filter fun p => Nat.ModEq p 0 21).card = 1 := by decide
example : Nat.ModEq 7 0 21 := by decide

example : (((closedPrimes 3 7).filter fun p => Nat.ModEq p 0 21).card : ℝ) /
    (closedPrimes 3 7).card = 2 / 3 := by
  have hbad : ((closedPrimes 3 7).filter fun p => Nat.ModEq p 0 21).card = 2 := by decide
  have hcard : (closedPrimes 3 7).card = 3 := by decide
  rw [hbad, hcard]
  norm_num

example : (((closedPrimes 7 14).filter fun p => Nat.ModEq p 21 0).card : ℝ) /
    (closedPrimes 7 14).card = 1 / 3 := by
  have hbad : ((closedPrimes 7 14).filter fun p => Nat.ModEq p 21 0).card = 1 := by decide
  have hcard : (closedPrimes 7 14).card = 3 := by decide
  rw [hbad, hcard]
  norm_num

example (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    (Q.filter fun p => Nat.ModEq p 0 1).card = 0 := by
  have := card_filter_modEq_le_log hQ (M := 1) (a := 0) (b := 1) (by omega) (by omega) (by decide)
  simpa using this

example {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, C ≤ L →
      ∀ Q ∈ [closedPrimes 3 L, closedPrimes L (2 * L)],
        Q.Nonempty ∧ ∀ a b : ℕ, a ≤ 2 → b ≤ 2 → a ≠ b →
          ((Q.filter fun p => Nat.ModEq p a b).card : ℝ) / Q.card ≤ δ := by
  obtain ⟨C, hC, h⟩ := exists_closedPrimes_collision_bound hδ
  refine ⟨C, hC, fun L hL => ?_⟩
  exact h 2 L (by decide) (by simpa using hL)

example {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      let L := ⌈C * (Nat.log2 M : ℝ) ^ 2⌉₊
      ∀ Q ∈ [closedPrimes 3 L, closedPrimes L (2 * L)],
        Q.Nonempty ∧ ∀ a b : ℕ, a ≤ M → b ≤ M → a ≠ b →
          ((Q.filter fun p => Nat.ModEq p a b).card : ℝ) / Q.card ≤ δ :=
  exists_ceil_closedPrimes_collision_bound hδ

end CslibFrontierTests.PrimeCollisionWindow

namespace CslibFrontierTests.PrimeFieldProducts

open Cslib
open Cslib.ForMathlib.ZMod (generatorLogSum prod_eq_generator_average)

private def factors : Fin 3 → ZMod 5 := ![2, 3, 4]

example : generatorLogSum 5 (2 : ZMod 5) 3 = 3 := by decide
example : generatorLogSum 2 (1 : ZMod 2) 1 = 0 := by decide
example : generatorLogSum 5 (2 : ZMod 5) 0 = 0 := by decide
example : (∏ i, factors i) = 4 := by decide

/-- The average evaluates a product without selecting a generator. -/
example :
    (∑ γ ∈ primitiveRoots 4 (ZMod 5),
      if ∃ i : Fin 3, factors i = 0 then 0
      else γ ^ ((∑ i, generatorLogSum 5 γ (factors i)) % 4)) /
        ((primitiveRoots 4 (ZMod 5)).card : ZMod 5) = 4 := by
  have h := (prod_eq_generator_average Finset.univ factors).symm
  simpa only [Finset.mem_univ, true_and] using h.trans (by decide)

/-- A short interval can be enumerated by wider words without multiplying its weights. -/
example : (∑ w : Fin 3 → Bool,
    if BitString.binaryValue (List.ofFn w) < 5
      then (BitString.binaryValue (List.ofFn w) : ℤ) - 2 else 0) = 0 := by
  rw [BitString.sum_binaryValue_lt (by decide : 5 ≤ 2 ^ 3) (fun i => (i : ℤ) - 2)]
  decide

example : (∑ w : Fin 0 → Bool,
    if BitString.binaryValue (List.ofFn w) < 0 then (7 : ℕ) else 0) = 0 := by decide

end CslibFrontierTests.PrimeFieldProducts

namespace CslibFrontierTests.PrimeWindowBounds

open Finset

example : Nat.primesLE 11 \ Nat.primesLE 5 = {7, 11} := by decide
example : (∏ p ∈ Nat.primesLE 11 \ Nat.primesLE 5, p) = 77 := by decide
example : (∏ p ∈ Nat.primesLE 5 \ Nat.primesLE 11, p) = 1 := by decide

example {p : ℕ} (hp : p ∈ Nat.primesLE 11 \ Nat.primesLE 5) : 5 < p ∧ p ≤ 11 := by
  obtain ⟨_, hlo, hhi⟩ := Nat.mem_primesLE_sdiff_primesLE_iff.mp hp
  exact ⟨hlo, hhi⟩

-- The manuscript's complete numerical contract, with its actual three input bounds.
example (m L : ℕ) :
    let Z := max 16 (max m L)
    let Y := 2 * Z ^ 4
    3 * Z ≤ #(Nat.primesLE Y \ Nat.primesLE L) ∧
      2 ^ (3 * Z) ≤ (∏ p ∈ Nat.primesLE Y \ Nat.primesLE L, p) ∧
      (∏ p ∈ Nat.primesLE Y \ Nat.primesLE L, p) ≤ 2 ^ (Y * Y.size) ∧
      6 * 2 ^ m < (∏ p ∈ Nat.primesLE Y \ Nat.primesLE L, p) := by
  dsimp only
  have hZ : 16 ≤ max 16 (max m L) := le_max_left _ _
  have hm : m ≤ max 16 (max m L) := (le_max_left m L).trans (le_max_right _ _)
  have hL : L ≤ max 16 (max m L) := (le_max_right m L).trans (le_max_right _ _)
  exact ⟨Nat.three_mul_le_card_primesLE_sdiff hZ hL,
    Nat.two_pow_three_mul_le_prod_primesLE_sdiff hZ hL,
    Nat.prod_primesLE_sdiff_le_two_pow _ _,
    Nat.six_mul_two_pow_lt_prod_primesLE_sdiff hZ hL hm⟩

example {Z k : ℕ} (hk : k ≤ (2 * Z ^ 4) * (2 * Z ^ 4).size + 1) :
    k.size + ((2 * Z ^ 4).size + 10).size ≤ 12 * Z.size + 16 := by
  have := Nat.size_prime_window_doubling_index_le hk
  have := Nat.size_prime_window_precision_le Z
  omega

example : (2 * 16 ^ 4).size = 18 := by decide

end CslibFrontierTests.PrimeWindowBounds

namespace CslibFrontierTests.PrimeWindowSign

open Cslib Cslib.PrimeWindowSign

example : cutoff 0 16 = 131072 := by norm_num [cutoff]

example : 17 ∈ primes 0 16 := by
  apply Nat.mem_primesLE_sdiff_primesLE_iff.mpr
  exact ⟨by decide, by decide, by norm_num [cutoff]⟩

example : 2 ∉ primes 0 16 := by
  intro h
  have := Nat.mem_primesLE_sdiff_primesLE_iff.mp h
  omega

-- Zero coefficients give a nonvacuous, unconditional zero instance at every input bound.
example (m L : ℕ) :
    ¬ CircleFlag (1 / 8)
      (crtCircleApprox (modulus m L) ((cutoff m L).size + 10) (fun _ => 0)) := by
  apply not_flag_zero_of_coefficients
  intro p
  simp

-- The positive client removes the sign iff after checking the integer magnitude bound.
example (L : ℕ) (c : ℕ → primes 0 L → ℤ)
    (hc : ∀ k ≤ cutoff 0 L * (cutoff 0 L).size + 1, ∀ p,
      c k p * crtCofactor (modulus 0 L) p ≡ (2 : ℤ) ^ k [ZMOD modulus 0 L p]) :
    ∃ k ≤ cutoff 0 L * (cutoff 0 L).size + 1,
      FirstCircleFlag (1 / 8)
        (fun j => crtCircleApprox (modulus 0 L) ((cutoff 0 L).size + 10) (c j)) k ∧
      crtCircleApprox (modulus 0 L) ((cutoff 0 L).size + 10) (c k) < 1 / 2 := by
  have hc' : ∀ k ≤ cutoff 0 L * (cutoff 0 L).size + 1, ∀ p,
      c k p * crtCofactor (modulus 0 L) p ≡ (2 : ℤ) ^ k * 1 [ZMOD modulus 0 L p] := by
    simpa only [mul_one] using hc
  obtain ⟨k, hk, hf, hs, _⟩ :=
    firstCircleFlag_sign_of_coefficients 0 L c 1 (by norm_num) (by norm_num) hc'
  exact ⟨k, hk, hf, hs.mp (by norm_num)⟩

-- The same precision and cutoff handle a negative integer, without a positive representative.
example (L : ℕ) (c : ℕ → primes 0 L → ℤ)
    (hc : ∀ k ≤ cutoff 0 L * (cutoff 0 L).size + 1, ∀ p,
      c k p * crtCofactor (modulus 0 L) p ≡ (2 : ℤ) ^ k * (-1) [ZMOD modulus 0 L p]) :
    ∃ k ≤ cutoff 0 L * (cutoff 0 L).size + 1,
      FirstCircleFlag (1 / 8)
        (fun j => crtCircleApprox (modulus 0 L) ((cutoff 0 L).size + 10) (c j)) k ∧
      1 / 2 < crtCircleApprox (modulus 0 L) ((cutoff 0 L).size + 10) (c k) := by
  obtain ⟨k, hk, hf, _, hs⟩ :=
    firstCircleFlag_sign_of_coefficients 0 L c (-1) (by norm_num) (by norm_num) hc
  exact ⟨k, hk, hf, hs.mp (by norm_num)⟩

end CslibFrontierTests.PrimeWindowSign
