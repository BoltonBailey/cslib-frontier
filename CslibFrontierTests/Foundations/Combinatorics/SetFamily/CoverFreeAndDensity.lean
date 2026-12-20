/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.Polynomial.BinomialBasis
import CslibFrontier.Foundations.Combinatorics.SetFamily.CoverFree
import CslibFrontier.Foundations.Combinatorics.SetFamily.FranklWilsonInclusion
import CslibFrontier.Foundations.Combinatorics.SetFamily.KruskalKatonaDensity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

namespace CslibFrontierTests.Combinatorics.SetFamily.CoverFreeAndDensity

/-!
Ordinary-import `module` usability and boundary tests for `CoverFree` and `KruskalKatonaDensity`.
-/


open Finset Cslib.ForMathlib.Finset Cslib.ForMathlib.Fintype Cslib Cslib.Combinatorics.SetFamily

/-! ### `CoverFree` witnesses -/

private def singletons4 : Finset (Finset (Fin 4)) :=
  {{(0 : Fin 4)}, {1}, {2}, {3}}

private theorem singletons4_coverFree : IsRCoverFree 2 singletons4 := by
  refine ⟨by decide, fun A hA G hG _ hsub ↦ ?_⟩
  have hsingle : ∀ B ∈ singletons4, ∃ i : Fin 4, B = {i} := by
    intro B hB
    simp only [singletons4, mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨i, rfl⟩ := hsingle A hA
  obtain ⟨B, hBG, hiB⟩ := mem_biUnion.mp (hsub (mem_singleton_self i))
  obtain ⟨hBne, hBF⟩ := mem_erase.mp (hG hBG)
  obtain ⟨j, rfl⟩ := hsingle B hBF
  exact hBne (by rw [mem_singleton.mp hiB])

-- Nonvacuity witness for `coverFree_groundSet_lower`.
example :
    (1 / 64 : ℝ) * (2 : ℝ) ^ 2 * Real.logb 2 (singletons4.card : ℝ) / Real.logb 2 (2 : ℝ) ≤
      (Fintype.card (Fin 4) : ℝ) :=
  coverFree_groundSet_lower (by decide) (by decide) singletons4_coverFree

-- Negative witness: `{0, 1}` is covered by the union of `{0}` and `{1}`.
private def coveredFamily : Finset (Finset (Fin 2)) :=
  {{(0 : Fin 2)}, {1}, {0, 1}}

example : ¬ IsRCoverFree 2 coveredFamily := by
  intro hcf
  exact hcf.2 {0, 1} (by decide) {{0}, {1}} (by decide) (by decide) (by decide)

-- Size-boundary negative witness: two singletons fail `2 + 1 ≤ F.card`.
example : ¬ IsRCoverFree 2 ({{(0 : Fin 2)}, {1}} : Finset (Finset (Fin 2))) := by
  intro hcf
  have hcard : ({{(0 : Fin 2)}, {1}} : Finset (Finset (Fin 2))).card = 2 := by decide
  have := hcf.1
  omega

/-! ### `KruskalKatonaDensity` computable shadows and density witnesses -/

private def bit110 : BitString 3 := ![true, true, false]
private def bit100 : BitString 3 := ![true, false, false]
private def bit010 : BitString 3 := ![false, true, false]
private def bit111 : BitString 3 := ![true, true, true]

-- Computable one-step shadow checks on `BitString 3`.
example : lowerShadow 3 2 {bit110} = {bit100, bit010} := by decide
example : upperShadow 3 2 {bit110} = {bit111} := by decide

-- Model boundary: elements outside `BitString.weightLayer n k` yield `∅`.
example : upperShadow 3 1 {fun _ ↦ false} = ∅ := by decide
example : lowerShadow 3 1 {bit111} = ∅ := by decide

-- Concrete `sliceMeasure` evaluation via ordinary-import equation `sliceMeasure_eq`.
private def pairInSlice2 : Finset (BitString 4) :=
  {![true, true, false, false], ![true, false, true, false]}

example : sliceMeasure 4 2 pairInSlice2 = 1 / 3 := by
  rw [sliceMeasure_eq]
  have hcard : (pairInSlice2 ∩ BitString.weightLayer 4 2).card = 2 := by decide
  have hch : Nat.choose 4 2 = 6 := by decide
  rw [hcard, hch]
  norm_num

end CslibFrontierTests.Combinatorics.SetFamily.CoverFreeAndDensity

/-! ## Consolidated tests from `Combinatorics/SetFamily/FranklWilsonInclusion.lean` -/

/-!
# Tests: inclusion-matrix modular Frankl–Wilson theorem (`|L| ≤ d`)

Concrete witnesses exercising
`CslibFrontier.Foundations.Combinatorics.SetFamily.FranklWilsonInclusion` beyond the `|L| ≤ d % p`
restriction of the triangular polynomial method, together with inclusion-matrix composition,
boundary, and binomial-basis witnesses.
-/

namespace CslibFrontierTests.FranklWilsonInclusion

open Finset Cslib.ForMathlib.Finset Cslib.ForMathlib.Fintype

private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def fixedPairFamily : Finset (Finset (Fin 6)) :=
  ((univ : Finset (Fin 6)).powersetCard 4).filter fun A => ({0, 1} : Finset (Fin 6)) ⊆ A

/-- Non-vacuous concrete `4`-uniform family on `Fin 6` with all pairwise intersections in `{2, 3}`,
i.e. residues `{0, 2} : Finset (ZMod 3)` (`|L| = 2 ≤ 4`, `2 > 4 % 3 = 1`), exercising both
`Cslib.ForMathlib.Fintype.card_le_choose_of_card_inter_mem_zmod` and
`Cslib.ForMathlib.Fintype.card_le_choose_of_card_inter_ne_zmod` beyond `|L| ≤ d % p`. -/
example :
    #fixedPairFamily = 6 ∧
      (∀ A ∈ fixedPairFamily, #A = 4) ∧
      (∀ A ∈ fixedPairFamily, ∀ B ∈ fixedPairFamily, A ≠ B →
        (#(A ∩ B) : ZMod 3) ∈ ({0, 2} : Finset (ZMod 3))) ∧
      #fixedPairFamily ≤ 15 := by
  have h6 : #fixedPairFamily = 6 := by decide
  have hcard : ∀ A ∈ fixedPairFamily, #A = 4 := by decide
  have hinter : ∀ A ∈ fixedPairFamily, ∀ B ∈ fixedPairFamily, A ≠ B →
      (#(A ∩ B) : ZMod 3) ∈ ({0, 2} : Finset (ZMod 3)) := by decide
  have hne : ∀ A B : fixedPairFamily, A ≠ B → (#(A.val ∩ B.val) : ZMod 3) ≠ (4 : ZMod 3) := by
    decide
  have hbound : Fintype.card fixedPairFamily ≤ (Fintype.card (Fin 6)).choose 2 :=
    (card_le_choose_of_card_inter_mem_zmod (p := 3) (fun A : fixedPairFamily => A.val)
      ({0, 2} : Finset (ZMod 3)) (fun A => hcard A.val A.property)
      (fun A B hAB => hinter A.val A.property B.val B.property (mt Subtype.ext hAB))
      (by decide) (by decide)).trans (by decide)
  have _hbound_ne : Fintype.card fixedPairFamily ≤ (Fintype.card (Fin 6)).choose 2 :=
    card_le_choose_of_card_inter_ne_zmod (p := 3) (fun A : fixedPairFamily => A.val)
      (fun A => hcard A.val A.property) hne (by decide)
  rw [Fintype.card_coe] at hbound
  exact ⟨h6, hcard, hinter, hbound.trans (by decide)⟩

/-- Gottlieb's full-row-rank theorem over `ZMod 3` for singletons vs. pairs on `Fin 5`. -/
example :
    (inclusionMatrix (ZMod 3) (univ : Finset (Fin 5)) 1 2).rank = 5 := by
  simpa using
    rank_inclusionMatrix_zmod_eq_choose (p := 3) (univ : Finset (Fin 5))
      (t := 1) (k := 2) (by decide) (by decide) (by decide)

/-- Inclusion-matrix composition identity `W_{1, 2} * W_{2, 4} = C(3, 1) • W_{1, 4}` on `Fin 5`,
checking the non-transposed multiplication convention. -/
example :
    inclusionMatrix ℚ (univ : Finset (Fin 5)) 1 2 *
        inclusionMatrix ℚ (univ : Finset (Fin 5)) 2 4 =
      (3 : ℚ) • inclusionMatrix ℚ (univ : Finset (Fin 5)) 1 4 := by
  simpa using
    inclusionMatrix_mul_inclusionMatrix ℚ (univ : Finset (Fin 5))
      (t := 1) (s := 2) (k := 4) (by decide)

/-- Boundary case `k < s` of `Cslib.ForMathlib.Finset.inclusionMatrix_mul_inclusionMatrix`:
`W_{1, 3} * W_{3, 2} = 0` without an `s ≤ k` hypothesis. -/
example :
    inclusionMatrix ℚ (univ : Finset (Fin 5)) 1 3 *
        inclusionMatrix ℚ (univ : Finset (Fin 5)) 3 2 = 0 := by
  simpa using
    inclusionMatrix_mul_inclusionMatrix ℚ (univ : Finset (Fin 5))
      (t := 1) (s := 3) (k := 2) (by decide)

/-- Falling-factorial binomial polynomial evaluation over `ZMod 5`: `C(4, 2) = 6 ≡ 1 (mod 5)`. -/
example : (Polynomial.binomPoly (ZMod 5) 2).eval (4 : ZMod 5) = 1 := by
  have h := Polynomial.eval_binomPoly_natCast (K := ZMod 5) (t := 2)
    (fun j hj0 hj2 => by
      obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      all_goals decide) 4
  exact h.trans (by decide)

end CslibFrontierTests.FranklWilsonInclusion
