/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

import CslibFrontier.Computability.Complexity.Classes.ModP.Composite
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Complexity.Classes.ModP.PrimePower
import CslibFrontier.Computability.Complexity.Classes.SharpP.Choose
import CslibFrontier.Foundations.Data.Nat.Choose.PrimePowerDvd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Complexity.Classes.ModP.GapP

/-! # Composite, prime-power, and GapP tests for ModP classes -/

open Cslib.ForMathlib.Nat (pow_dvd_iff_forall_dvd_choose)

namespace Cslib.Complexity.Tests

open Turing.MultiTapeTM Cslib.Complexity

variable {α : Type} {enc : α ↪ List Bool}

example (A B : Set α) (hA : A ∈ ParityP enc) (hB : B ∈ ModP 3 enc) : A ∪ B ∈ ModP 6 enc := by
  have hA2 : A ∈ ModP 2 enc := ModP_two ▸ hA
  have hA6 : A ∈ ModP 6 enc := ModP_subset_ModP_of_dvd (by decide) (by decide) hA2
  have hB6 : B ∈ ModP 6 enc := ModP_subset_ModP_of_dvd (by decide) (by decide) hB
  exact supClosed_ModP 6 hA6 hB6

example (A B : Set α) (hA : A ∈ ModP 6 enc) (hB : B ∈ ModP 6 enc) : A ∪ B ∈ ModP 6 enc :=
  supClosed_ModP 6 hA hB

example : ModP 12 enc = ModP 6 enc := by
  have hk : 12 ≠ 0 := by decide
  have h : ModP 12 enc = ModP (∏ p ∈ (12 : ℕ).primeFactors, p) enc :=
    ModP_eq_ModP_prod_primeFactors hk
  have h_prod : (∏ p ∈ (12 : ℕ).primeFactors, p) = 6 := by
    have h_factors : (12 : ℕ).primeFactors = {2, 3} := by
      ext x
      simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        have : x ≤ 12 := Nat.le_of_dvd (by decide) hdvd
        revert hdvd hp
        rcases Nat.eq_zero_or_pos x with rfl | hpos
        · decide
        · interval_cases x <;> decide
      · rintro (rfl | rfl)
        · exact ⟨Nat.prime_two, by decide, by decide⟩
        · exact ⟨Nat.prime_three, by decide, by decide⟩
    rw [h_factors]
    exact rfl
  rw [h_prod] at h
  exact h

example : ModP 0 enc = NP enc := ModP_zero

example : ModP 1 enc = { ∅ } := by
  ext A
  simp only [Set.mem_singleton_iff]
  exact mem_ModP_one

/-- The language of lists of booleans where the number of `true` elements is not divisible by 6.
This acts as a concrete count example for `ModP 6`. -/
def trueCount (w : List Bool) : ℕ := w.count true
def notDiv6Lang : Set (List Bool) := {w | trueCount w % 6 ≠ 0}

instance (w : List Bool) : Decidable (w ∈ notDiv6Lang) :=
  inferInstanceAs (Decidable (trueCount w % 6 ≠ 0))

theorem trueCount_mem_SharpP : trueCount ∈ SharpP encBits := by
  apply mem_SharpP_of_polyTime
  have hcount : ComputableInPolyTime (fun x : List Bool => x.count true) encBits encUnary :=
    ComputableInPolyTime.bitsCountWithInput ComputableInPolyTime.id' (.const true)
  exact (ComputableInPolyTime.unary_to_binary.comp hcount).of_enc_eq (fun _ => rfl)

example : notDiv6Lang ∈ ModP 6 encBits :=
  ⟨trueCount, trueCount_mem_SharpP, fun _ => Iff.rfl⟩

/-- Concrete evaluation of accepted input: count is 7, 7 % 6 = 1 ≠ 0, so it is accepted. -/
example : [true, true, true, true, true, true, true] ∈ notDiv6Lang := by decide

/-- Concrete evaluation of rejected input: count is 6, 6 % 6 = 0, so it is rejected. -/
example : [true, true, true, true, true, true] ∉ notDiv6Lang := by decide

end Cslib.Complexity.Tests

namespace CslibFrontierTests.ModPPrimePower

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Base-`p` digits as binomial coefficients -/

/-- `10 = 1010₂`: `C(10, 2 ^ i)` is odd exactly at the binary digits `1` of `10`. -/
example : (10 : ℕ).choose 1 % 2 = 0 ∧ (10 : ℕ).choose 2 % 2 = 1 ∧ (10 : ℕ).choose 4 % 2 = 0 ∧
    (10 : ℕ).choose 8 % 2 = 1 := by decide

/-- `21 = 210₃`: `C(21, 3) = 1330 ≡ 1` and `C(21, 9) = 293930 ≡ 2` modulo `3`. -/
example : (21 : ℕ).choose 3 % 3 = 1 ∧ (21 : ℕ).choose 9 % 3 = 2 := by decide

/-- `9 ∣ 18` and `27 ∤ 18`, read from the binomial coefficients at `3 ^ 0, 3 ^ 1, 3 ^ 2`. -/
example : 3 ^ 2 ∣ 18 ∧ ¬3 ^ 3 ∣ 18 := by
  refine ⟨(pow_dvd_iff_forall_dvd_choose Nat.prime_three 2 18).mpr fun i hi => ?_,
    fun h => ?_⟩
  · interval_cases i <;> decide
  · have := (pow_dvd_iff_forall_dvd_choose Nat.prime_three 3 18).mp h 2 (by decide)
    revert this
    decide

/-! ### Binomial coefficients of #P counts -/

/-- The number of `2`-element sets of length-`|w|` words is in #P. -/
example : (fun w : List Bool => (2 ^ w.length).choose 2) ∈ SharpP encBits := by
  have h := SharpP.choose_mem (SharpP.two_pow_mem (enc := encBits) Polynomial.X)
    (ComputableInPolyTime.const 2)
  simpa [encBits_apply] using h

/-- With five accepted rows of width three, the subset test accepts `C(5, 2) = 10` words using
three rows, the last of which must be zero. -/
example : (Finset.univ.filter fun zs : Fin (3 * 3) → Bool =>
    SharpP.subsetTest (fun w => decide (w ≠ [true, true, true] ∧ w ≠ [true, true, false] ∧
      w ≠ [true, false, true])) 3 3 2 (List.ofFn zs) = true).card = 10 := by
  rw [SharpP.card_filter_subsetTest _ 3 (by decide)]
  decide

/-! ### The prime-power collapse -/

private theorem isPrimePow_nine : IsPrimePow 9 :=
  ⟨3, 2, Nat.prime_three.prime, by decide, by decide⟩

/-- The odd-head language: one witness exactly when the first bit is `true`. -/
private theorem head_mem_ModP_nine : {w : List Bool | w.headD false = true} ∈ ModP 9 encBits :=
  P_subset_ModP (by decide) ⟨fun w => w.headD false, by fun_prop, fun _ => Iff.rfl⟩

/-- Prime-power complement closure, on a language with a single-witness count. -/
example : {w : List Bool | w.headD false = true}ᶜ ∈ ModP 9 encBits :=
  compl_mem_ModP_of_isPrimePow isPrimePow_nine head_mem_ModP_nine

example : {w : List Bool | w.headD false = true}ᶜ ∈ coModP 9 encBits := by
  rw [coModP_eq_ModP_of_isPrimePow isPrimePow_nine]
  exact compl_mem_ModP_of_isPrimePow isPrimePow_nine head_mem_ModP_nine

example : (Set.univ : Set (List Bool)) ∈ ModP 9 encBits := by
  simpa using union_mem_ModP_of_isPrimePow isPrimePow_nine head_mem_ModP_nine
    (compl_mem_ModP_of_isPrimePow isPrimePow_nine head_mem_ModP_nine)

end CslibFrontierTests.ModPPrimePower

namespace CslibFrontierTests.ModularGap

open Cslib.Complexity Turing.MultiTapeTM

/-- A negative gap has a nonzero residue modulo six on every input, including the empty word. -/
example : (Set.univ : Set (List Bool)) ∈ ModP 6 encBits :=
  (mem_ModP_iff_exists_GapP (by decide)).mpr
    ⟨-1, GapP.neg_mem GapP.one_mem, fun _ => by norm_num⟩

/-- The signed characterization remains valid at one, where all residues are zero. -/
example : (Set.univ : Set (List Bool)) ∈ coModP 1 encBits :=
  (mem_coModP_iff_exists_GapP (by decide)).mpr
    ⟨-1, GapP.neg_mem GapP.one_mem, fun _ => by norm_num⟩

end CslibFrontierTests.ModularGap
