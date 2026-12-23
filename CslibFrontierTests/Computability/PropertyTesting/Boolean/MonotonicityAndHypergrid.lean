/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PropertyTesting.Boolean.MonotonicityAndHypergrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Client tests for violated-pair matchings, sharp GGLRS, and hypergrid monotonicity testing

Concrete non-vacuous witnesses for:
- `PosetMonotonicity`: exact violated-pair matching and vertex-cover equivalence on `Fin 4` and
  `Fin 3 → Bool`.
- `BitString`: sharp factor-`1` GGLRS attainment on anti-dictators `x ↦ !x i` (`Fin 3`, `Fin 4`)
  and `⌈n / ε⌉₊`-trial edge-tester soundness at `n = 4, ε = 1 / 2, k = 8`.
- `HypergridMonotonicity`: binary-search pivot separation (`m = 8`), 1D `ℕ`-valued, non-linear
  partial-order (`Fin 2 → Bool`, exercising incomparable violations), and empty-codomain (`PEmpty`)
  line bounds, linear-order equivalence with strict reversal, computable `Decidable` acceptance on
  `hypergridMonoTest`, and concrete completeness + soundness on `[4] ^ 2` (`k = 32`, `ε = 1 / 2`)
  with explicit matching-certified distance `relDistMonotoneGrid`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.PropertyTesting.Boolean.MonotonicityAndHypergrid

open Finset Cslib Cslib.PosetMonotonicity Cslib.BitString Cslib.HypergridMonotonicity

-- 1. Concrete finite poset (`Fin 4`): violated-pair matching of size 2 and exact distance 2.
private def altFour : Fin 4 → Bool := ![true, false, true, false]

private def altFourMatching : Finset (Fin 4 × Fin 4) := {(0, 1), (2, 3)}

private theorem isViolatedMatching_altFour : IsViolatedMatching altFour altFourMatching := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [altFourMatching, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  · intro p hp q hq h
    simp only [altFourMatching, coe_insert, coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp_all
  · intro p hp q hq h
    simp only [altFourMatching, coe_insert, coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp_all

example : #(altFourMatching.image Prod.fst ∪ altFourMatching.image Prod.snd) = 4 ∧
    2 ≤ distMonotonePoset altFour := by
  simpa [altFourMatching] using isViolatedMatching_altFour.card_le_distMonotonePoset

example : ∃ g : Fin 4 → Bool, Monotone g ∧ ∀ z : Fin 4, z ∉ ({0, 2} : Finset (Fin 4)) →
    g z = altFour z :=
  (isVertexCover_violated_iff_exists_monotone altFour {0, 2}).1 (by decide)

example : ∃ M : Finset (Fin 4 × Fin 4), IsViolatedMatching altFour M ∧
    #M = distMonotonePoset altFour :=
  exists_violatedMatching_card_eq_distMonotonePoset altFour

-- 2. Agreement with `BitString.distMonotone`, sharp GGLRS tightness, and `⌈n / ε⌉₊` edge tester.
example : distMonotonePoset (fun x : Fin 3 → Bool => !x 0) = 4 := by
  rw [distMonotonePoset_eq_distMonotone, (distMonotone_not_coord_eq (0 : Fin 3)).1]
  decide

example : distMonotone (fun x : Fin 3 → Bool => !(x 0 && x 1)) ≤ 4 :=
  (distMonotone_le_sum_violatedEdges (fun x : Fin 3 → Bool => !(x 0 && x 1))).trans_eq (by decide)

example : distMonotone (fun x : Fin 4 → Bool => !x 2) = 8 ∧
    ∑ j : Fin 4, #(violatedEdges (fun x : Fin 4 → Bool => !x 2) j) = 8 := by
  simpa using distMonotone_not_coord_eq (2 : Fin 4)

example : ∃ M : Finset ((Fin 3 → Bool) × (Fin 3 → Bool)),
    IsViolatedMatching (fun x : Fin 3 → Bool => !x 0) M ∧ #M = 4 := by
  obtain ⟨M, hM, hcard⟩ :=
    exists_violatedMatching_card_eq_distMonotone (fun x : Fin 3 → Bool => !x 0)
  rw [(distMonotone_not_coord_eq (0 : Fin 3)).1] at hcard
  exact ⟨M, hM, hcard⟩

example : (1 / 4 : ℝ) ≤ violatedEdgeFraction (fun x : Fin 4 → Bool => !x 0) := by
  have hrel : (1 / 2 : ℝ) ≤ relDistMonotone (fun x : Fin 4 → Bool => !x 0) := by
    rw [relDistMonotone_eq, (distMonotone_not_coord_eq (0 : Fin 4)).1, Fintype.card_fin]
    norm_num
  have h := two_mul_div_card_le_violatedEdgeFraction hrel
  rw [Fintype.card_fin] at h
  norm_num at h
  exact h

-- Sharp `k = 8 = ⌈4 / (1/2)⌉₊` trials (half of `2 n / ε = 16`).
example :
    ((edgeTest (Fin 4)).repeatAll 8).acceptProb (fun x : Fin 4 → Bool => !x 0) ≤ 1 / 3 := by
  have hrel : (1 / 2 : ℝ) ≤ relDistMonotone (fun x : Fin 4 → Bool => !x 0) := by
    rw [relDistMonotone_eq, (distMonotone_not_coord_eq (0 : Fin 4)).1, Fintype.card_fin]
    norm_num
  exact acceptProb_repeatAll_edgeTest_sharp_le_one_third (by norm_num) hrel
    (by
      rw [Fintype.card_fin]
      norm_num)

-- 3. Hypergrid binary-search pivots, 1D `ℕ`-valued bound, decidable acceptance, and `[4] ^ 2`.
example : (binSearchPivots 8 (1 : Fin 8)).length ≤ 3 ∧
    ∃ p : Fin 8, p ∈ binSearchPivots 8 1 ∧ p ∈ binSearchPivots 8 6 ∧
      (1 : Fin 8) ≤ p ∧ p < 6 := by
  have h := binSearchPivots_length_and_sep (m := 8) 1 6 (by decide)
  have hclog : Nat.clog 2 8 = 3 := by decide
  rwa [hclog] at h

example :
    distMonotonePoset (![3, 1, 4, 0] : Fin 4 → ℕ) ≤
      #{x : Fin 4 | BinSearchViol (![3, 1, 4, 0] : Fin 4 → ℕ) x} :=
  distMonotoneLine_le_card_binSearchViol (![3, 1, 4, 0] : Fin 4 → ℕ)

-- Non-linear partial-order witness (`Fin 2 → Bool`): incomparable outputs `![true, false]` and
-- `![false, true]` have no strict reversal (`¬ h 1 < h 0`), yet `BinSearchViol` detects the
-- violation at `x = 1` and `distMonotoneLine_le_card_binSearchViol` gives exact distance `1`.
private def incompLine : Fin 2 → (Fin 2 → Bool) :=
  ![![true, false], ![false, true]]

example :
    (¬ incompLine 0 ≤ incompLine 1) ∧
    (¬ incompLine 1 < incompLine 0) ∧
    BinSearchViol incompLine 1 ∧
    #{x : Fin 2 | BinSearchViol incompLine x} = 1 ∧
    distMonotonePoset incompLine = 1 := by
  have hnotle : ¬ incompLine 0 ≤ incompLine 1 := by decide
  have hnotlt : ¬ incompLine 1 < incompLine 0 :=
    fun h => (by decide : ¬ incompLine 1 ≤ incompLine 0) h.le
  have hviol : BinSearchViol incompLine 1 := by decide
  have hcard : #{x : Fin 2 | BinSearchViol incompLine x} = 1 := by decide
  have hle : distMonotonePoset incompLine ≤ 1 :=
    (distMonotoneLine_le_card_binSearchViol incompLine).trans_eq hcard
  have hge : 1 ≤ distMonotonePoset incompLine := by
    by_contra hlt
    have hzero : distMonotonePoset incompLine = 0 := by omega
    have hmem : 0 ∈ (fun g : Fin 2 → (Fin 2 → Bool) =>
        @hammingDist (Fin 2) (fun _ => Fin 2 → Bool) _ (fun _ => Classical.decEq _)
          incompLine g) '' {g | Monotone g} := by
      rw [← hzero]
      exact Nat.sInf_mem ⟨_, fun _ => incompLine 0, monotone_const, rfl⟩
    obtain ⟨g, hg_mono, hdist⟩ := hmem
    have heq : incompLine = g :=
      (@hammingDist_eq_zero (Fin 2) (fun _ => Fin 2 → Bool) _ (fun _ => Classical.decEq _)
        incompLine g).1 hdist
    exact hnotle (heq ▸ hg_mono (by decide : (0 : Fin 2) ≤ 1))
  exact ⟨hnotle, hnotlt, hviol, hcard, by omega⟩

-- Under `[LinearOrder α]`, `BinSearchViol` agrees with strict-reversal violation.
example {m : ℕ} {α : Type*} [LinearOrder α] (h : Fin m → α) (x : Fin m) :
    BinSearchViol h x ↔
      ∃ p ∈ binSearchPivots m x, (x < p ∧ h p < h x) ∨ (p < x ∧ h x < h p) := by
  simp only [BinSearchViol, not_le]

-- Empty codomain (`m = 0`, `α = PEmpty`): `distMonotoneLine_le_card_binSearchViol` needs no
-- `[Nonempty α]` hypothesis.
example (h : Fin 0 → PEmpty) :
    distMonotonePoset h ≤ #{x : Fin 0 | BinSearchViol h x} :=
  distMonotoneLine_le_card_binSearchViol h

-- Computable `Decidable` acceptance on `hypergridMonoTest`.
example (r : Fin 2 × (Fin 2 → Fin 4) × Fin (Nat.clog 2 4)) :
    decide ((hypergridMonoTest (Fin 2) 4).Accepts r ![false, true]) = true ∧
    decide ((hypergridMonoTest (Fin 2) 4).Accepts r ![true, false]) = false :=
  ⟨rfl, rfl⟩

-- Concrete completeness on monotone function on `[4] ^ 2`.
example :
    ((hypergridMonoTest (Fin 2) 4).repeatAll 32).acceptProb
      (fun x : Fin 2 → Fin 4 => decide (2 ≤ (x 0).val)) = 1 := by
  refine (hypergridMonoTest_complete_and_sound (ι := Fin 2) (m := 4) (k := 32)
    (by decide)).1 _ ?_
  intro x y hxy
  simp only [Bool.le_iff_imp, decide_eq_true_eq]
  intro hx
  exact hx.trans (hxy 0)

-- Concrete soundness on far anti-monotone step function on `[4] ^ 2` (`ε = 1 / 2`, `k = 32`).
private def gridStepAnti (x : Fin 2 → Fin 4) : Bool := decide ((x 0).val < 2)

example : distMonotonePoset gridStepAnti ≤ 16 :=
  (distMonotoneHypergrid_le_two_mul_sum_binSearchViol gridStepAnti).trans_eq (by decide)

example :
    ((hypergridMonoTest (Fin 2) 4).repeatAll 32).acceptProb gridStepAnti ≤ 1 / 3 := by
  let S : Finset (Fin 2 → Fin 4) := univ.filter (fun x => (x 0).val < 2)
  let M : Finset ((Fin 2 → Fin 4) × (Fin 2 → Fin 4)) :=
    S.attach.image (fun x =>
      let y : Fin 2 → Fin 4 :=
        Function.update x.val 0 ⟨(x.val 0).val + 2, by
          have := (mem_filter.1 x.property).2
          omega⟩
      (x.val, y))
  have hM : IsViolatedMatching gridStepAnti M := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.1 hp
      have hxlt : (x 0).val < 2 := (mem_filter.1 hx).2
      refine ⟨?_, ?_, ?_⟩
      · refine lt_of_le_of_ne ?_ ?_
        · intro i
          by_cases hi : i = 0
          · subst hi
            simp [Fin.le_def]
          · simp [hi]
        · intro heq
          have h0 := congrFun heq 0
          simp only [Function.update_self, Fin.ext_iff] at h0
          omega
      · simp [gridStepAnti, hxlt]
      · simp only [gridStepAnti, Function.update_self, decide_eq_false_iff_not]
        omega
    · intro p hp q hq h
      obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.1 (mem_coe.1 hp)
      obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.1 (mem_coe.1 hq)
      dsimp only at h
      subst h
      rfl
    · intro p hp q hq h
      obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.1 (mem_coe.1 hp)
      obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.1 (mem_coe.1 hq)
      dsimp only at h
      have hxy : x = y := funext fun i => by
        by_cases hi : i = 0
        · subst hi
          have h0 := congrFun h 0
          simp only [Function.update_self, Fin.ext_iff] at h0
          exact Fin.ext (by omega)
        · have hi' := congrFun h i
          simpa [hi] using hi'
      subst hxy
      rfl
  have hM_card : #M = #S := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro x y h
    have h1 : x.val = y.val := (Prod.mk.inj h).1
    exact Subtype.ext h1
  have hS_card : #S = 8 := by decide
  have hdist : 8 ≤ distMonotonePoset gridStepAnti := by
    have hle := hM.card_le_distMonotonePoset.2
    omega
  have hrel : (1 / 2 : ℝ) ≤ relDistMonotoneGrid gridStepAnti := by
    rw [relDistMonotoneGrid, Fintype.card_fin]
    have hcast : (8 : ℝ) ≤ (distMonotonePoset gridStepAnti : ℝ) := by exact_mod_cast hdist
    linarith
  have hclog : Nat.clog 2 4 = 2 := by decide
  exact (hypergridMonoTest_complete_and_sound (ι := Fin 2) (m := 4) (k := 32)
    (by decide)).2 gridStepAnti (1 / 2) (by norm_num) hrel
    (by
      rw [Fintype.card_fin, hclog]
      norm_num)

end CslibFrontierTests.Computability.PropertyTesting.Boolean.MonotonicityAndHypergrid
