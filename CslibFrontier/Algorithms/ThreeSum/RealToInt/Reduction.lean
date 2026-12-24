/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.Convolution
public import CslibFrontier.Algorithms.ThreeSum.RealToInt.ConvToInt
public import CslibFrontier.Algorithms.ThreeSum.RealToInt.ListingToDecision
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supporting Components for the Real-to-Integer 3SUM Reduction and Real Exact Triangle

This module collects supporting combinatorial, Boolean-oracle, and algebraic exponent-inequality
steps after Sections 4 (`RealToConv.lean`) and 5 (`ListingToDecision.lean`, `ConvToInt.lean`) of
[FischerPolakSchmidt2026] (`arXiv:2610.10153v1`: Theorem 1.1 & Corollary 1.2, p. 2; computational
model §1.1, p. 3; input conventions §2.2, p. 9; §4, pp. 20–24; §5, pp. 24–34). It does **not**
compose these steps into a certified Real 3SUM decider with comparison-addition model operation
costs; the full comparison-addition runtime endpoints for Theorem 1.1 and Corollary 1.2 remain open:

1. **Canonical 3SUM bridges:**
   * `hasDistinctThreeSum_to_cases` decomposes canonical `Cslib.Query.ThreeSum.HasDistinctThreeSum`
     into the degenerate repeated-value case (`x i = x j ∧ x k = -(2 * x i)`) and three
     pairwise-distinct values in `Finset.univ.image x` summing to zero.
   * `threeSetsToArray` and `hasThreeSetSolution_iff_hasSolution` reduce canonical three-set
     Integer 3SUM (`Cslib.Algorithms.ThreeSum.HasThreeSetSolution`) to canonical distinct-position
     Integer 3SUM (`Cslib.Algorithms.ThreeSum.HasSolution`) with size `#A + #B + #C` via modular
     tagging (`10 * a + 1`, `10 * b + 2`, `10 * c - 3`).
   * `listing_to_decision_via_hasSolution` instantiates the constructive Lemma 5.2 (p. 25)
     procedure `listThreeSumBoxes` / `listThreeSumOut` against a correctness-specified Boolean
     `Cslib.Algorithms.ThreeSum.HasSolution` oracle, bounding singleton box width `#b.first ≤ 1`,
     query count `≤ 3 * k ^ 2 + 2 * T * Nat.clog 2 blkSize`, and every queried array length
     `≤ 3 * blkSize`.
2. **Supporting Stage-1, Stage-2, and algebraic exponent steps (after Theorem 1.1, p. 2;
   §4, pp. 20–24; §5, pp. 24–34):**
   * `modeledConvReduction_full_spec` and `modeledDecomp_to_symmRealConv_spec` combine the Stage-1
     set-based decomposition (`modeledDecomp`, `modeledDecomp_threeSum_iff`,
     `exists_modeled_conv_reduction`, `goodBuckets_to_realConv`, and
     `hasRealConvolution_iff_hasSymmRealConv`), covering `directPairs`, `unpopPairs`,
     `badSet ω ×ˢ A`, and good-bucket `HasSymmRealConv` instances.
   * `conv3Sum_peeling_round_via_hasSolution` wires a single Stage-2 peeling round
     (`conv3Sum_peeling_round`) into `listThreeSumOut` driven by a correctness-specified Boolean
     `HasSolution` oracle (sizing the Type-1 listing call by `#d.P` and preserving the preimage
     zero-sum count and `#out ≤ T` bounds), with Type 3 hitting `fredmanCandidates` and Type 4
     passing to the smaller peeled remainder `a_rem`.
   * `realToInt_3sum_exponent_transfer` proves numerical real-exponent inequalities
     (`2 - ε ↦ 2 - ε ^ 4 / (64000000 * D ^ 2)`) on the chosen Stage-1, Stage-2, and Lemma 5.2 work
     terms (quantifying over real `ε, D, n` rather than certifying comparison-addition runtime).
3. **Real Convolution 3SUM → Real Exact Triangle instance reduction & separate `3 - ε` exponent
   algebra ([VassilevskaWilliamsWilliams2013], Theorem 4.3; background for
   [FischerPolakSchmidt2026], Corollary 1.2, p. 2):**
   * Reuses polymorphic `Cslib.Algorithms.ExactTriangle.HasZeroTriangleOver` and
     `Cslib.Algorithms.ThreeSum.convolutionOver_iff` / `convolutionOver_iff_sqrt` via
     `realArrayPad` to reduce length-`N` `Cslib.Query.ThreeSum.HasRealConvolution` to
     `2 * (Nat.sqrt N + 1)` instances of `HasZeroTriangleOver` on `ℝ` with `Nat.sqrt N + 1`
     vertices per part (`hasRealConvolution_iff_exists_hasZeroTriangle`,
     `hasRealConvolution_iff_sqrt`).
   * `realExactTriangle_to_conv_exponent` and `realExactTriangle_to_real3Sum_exponent_transfer`
     prove separate algebraic exponent inequalities starting from a subcubic `3 - ε` exponent
     (`3 - ε ↦ 2 - ε / 2 ↦ 2 - (min (ε / 2) (1 / D)) ^ 2 / 10000`). Note that the pinned preprint
     ([FischerPolakSchmidt2026], Corollary 1.2, p. 2) prints an `O(n ^ (2 - ε))` Real Exact
     Triangle hypothesis; this separate `3 - ε` algebraic calculation is kept distinct from the
     printed hypothesis, and neither certifies a comparison-addition runtime implication.

## Main definitions

* `Cslib.Algorithms.ThreeSum.RealToInt.threeSetsToArray`: modular-tagged packing of three integer
  sets into a single distinct-position Integer 3SUM array.
* `Cslib.Algorithms.ThreeSum.RealToInt.realArrayPad`: zero-padded `ℕ → ℝ` view of `Fin N → ℝ`.

## Main results

* `Cslib.Algorithms.ThreeSum.RealToInt.hasDistinctThreeSum_to_cases`: decomposition of
  `HasDistinctThreeSum` into repeated-value and distinct-value zero-sum cases.
* `Cslib.Algorithms.ThreeSum.RealToInt.hasThreeSetSolution_iff_hasSolution`: exact equivalence
  between `HasThreeSetSolution` and `HasSolution (threeSetsToArray A B C)`.
* `Cslib.Algorithms.ThreeSum.RealToInt.listing_to_decision_via_hasSolution`: constructive
  Lemma 5.2 (p. 25) listing via `listThreeSumBoxes` / `listThreeSumOut` over a Boolean
  `HasSolution` oracle.
* `Cslib.Algorithms.ThreeSum.RealToInt.modeledConvReduction_full_spec`,
  `Cslib.Algorithms.ThreeSum.RealToInt.modeledDecomp_to_symmRealConv_spec`: supporting Stage-1
  set-based decomposition for concrete `modeledDecomp` from `HasFinsetThreeSum` to
  `HasSymmRealConv` covering `directPairs`, `unpopPairs`, `badSet`, and good buckets.
* `Cslib.Algorithms.ThreeSum.RealToInt.conv3Sum_peeling_round_via_hasSolution`: supporting single
  Stage-2 peeling round wired into `listThreeSumOut` over a Boolean `HasSolution` oracle.
* `Cslib.Algorithms.ThreeSum.RealToInt.realToInt_3sum_exponent_transfer`: supporting algebraic
  exponent inequalities (`2 - ε ↦ 2 - ε ^ 4 / (64000000 * D ^ 2)`) for the chosen work terms
  (a step of Theorem 1.1, p. 2).
* `Cslib.Algorithms.ThreeSum.RealToInt.hasZeroTriangle_iff_real`,
  `Cslib.Algorithms.ThreeSum.RealToInt.hasRealConvolution_iff_exists_hasZeroTriangle`,
  `Cslib.Algorithms.ThreeSum.RealToInt.hasRealConvolution_iff_sqrt`: exact Real Convolution 3SUM
  → Real Exact Triangle instance reduction reusing `ThreeSum.convolutionOver_iff`.
* `Cslib.Algorithms.ThreeSum.RealToInt.realExactTriangle_to_conv_exponent`,
  `Cslib.Algorithms.ThreeSum.RealToInt.realExactTriangle_to_real3Sum_exponent_transfer`: separate
  algebraic exponent inequalities starting from `3 - ε`
  (`3 - ε ↦ 2 - (min (ε / 2) (1 / D)) ^ 2 / 10000`, distinct from the printed `O(n ^ (2 - ε))`
  hypothesis of Corollary 1.2, p. 2).

## References

* [N. Fischer, A. Polak, and J. Schmidt, *3SUM Is Really Hard: A Real-to-Integer
  Reduction*][FischerPolakSchmidt2026], Theorem 1.1 & Corollary 1.2 (p. 2), §1.1 (p. 3),
  §2.2 (p. 9), §4 (pp. 20–24), and §5 (pp. 24–34).
* [V. Vassilevska Williams and R. Williams, *Finding, minimizing, and counting weighted
  subgraphs*][VassilevskaWilliamsWilliams2013], Theorem 4.3.
-/

public section

namespace Cslib.Algorithms.ThreeSum.RealToInt

open Finset Cslib.Algorithms.ThreeSum Cslib.Algorithms.ExactTriangle Cslib.Query.ThreeSum

/-! ### Section 1: Canonical 3SUM Frontend & Backend Bridges -/

/-- Any canonical distinct-position Real 3SUM solution on `x : Fin n → ℝ` falls into one of two
cases: (1) a repeated entry `x i = x j` together with `x k = -(2 * x i)` at three distinct
positions (covering `0 + 0 + 0 = 0`), or (2) three pairwise-distinct values in
`Finset.univ.image x` summing to zero (which in particular implies
`HasFinsetThreeSum (Finset.univ.image x)`). -/
theorem hasDistinctThreeSum_to_cases {n : ℕ} (x : Fin n → ℝ) :
    HasDistinctThreeSum x ↔
      (∃ i j k : Fin n, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ x i = x j ∧ x k = -(2 * x i)) ∨
      (∃ a ∈ Finset.univ.image x, ∃ b ∈ Finset.univ.image x, ∃ c ∈ Finset.univ.image x,
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a + b + c = 0) := by
  classical
  constructor
  · rintro ⟨i, j, k, hij, hjk, hik, hsum⟩
    by_cases h1 : x i = x j
    · exact Or.inl ⟨i, j, k, hij, hjk, hik, h1, by linarith⟩
    · by_cases h2 : x j = x k
      · exact Or.inl ⟨j, k, i, hjk, hik.symm, hij.symm, h2, by linarith⟩
      · by_cases h3 : x i = x k
        · exact Or.inl ⟨i, k, j, hik, hjk.symm, hij, h3, by linarith⟩
        · exact Or.inr ⟨x i, mem_image_of_mem _ (mem_univ _),
            x j, mem_image_of_mem _ (mem_univ _), x k, mem_image_of_mem _ (mem_univ _),
            h1, h2, h3, hsum⟩
  · rintro (⟨i, j, k, hij, hjk, hik, h1, h2⟩ | ⟨a, ha, b, hb, c, hc, hab, hbc, hac, hsum⟩)
    · exact ⟨i, j, k, hij, hjk, hik, by linarith⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      obtain ⟨k, _, rfl⟩ := mem_image.mp hc
      exact ⟨i, j, k, fun h => hab (congrArg x h), fun h => hbc (congrArg x h),
        fun h => hac (congrArg x h), hsum⟩

/-- Pack three integer sets `A, B, C : Finset ℤ` into a single array of length `#A + #B + #C`
by modular tagging `a ↦ 10 * a + 1`, `b ↦ 10 * b + 2`, `c ↦ 10 * c - 3`. -/
@[expose] def threeSetsToArray (A B C : Finset ℤ) (idx : Fin (#A + #B + #C)) : ℤ :=
  let LA := A.sort (· ≤ ·)
  let LB := B.sort (· ≤ ·)
  let LC := C.sort (· ≤ ·)
  if h1 : idx.val < #A then
    10 * LA[idx.val]'(by rw [Finset.length_sort]; exact h1) + 1
  else if h2 : idx.val < #A + #B then
    10 * LB[idx.val - #A]'(by rw [Finset.length_sort]; omega) + 2
  else
    10 * LC[idx.val - (#A + #B)]'(by rw [Finset.length_sort]; omega) - 3

/-- Helper: every entry of `threeSetsToArray A B C` has residue `1`, `2`, or `7` modulo `10`,
identifying its originating set (`A`, `B`, or `C`). -/
private theorem threeSetsToArray_classify (A B C : Finset ℤ) (idx : Fin (#A + #B + #C)) :
    (idx.val < #A ∧ ∃ a ∈ A, threeSetsToArray A B C idx = 10 * a + 1) ∨
    (#A ≤ idx.val ∧ idx.val < #A + #B ∧ ∃ b ∈ B, threeSetsToArray A B C idx = 10 * b + 2) ∨
    (#A + #B ≤ idx.val ∧ ∃ c ∈ C, threeSetsToArray A B C idx = 10 * c - 3) := by
  unfold threeSetsToArray
  by_cases h1 : idx.val < #A
  · rw [dite_eq_left h1]
    exact Or.inl ⟨h1, _, (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _), rfl⟩
  · rw [dite_eq_right h1]
    by_cases h2 : idx.val < #A + #B
    · rw [dite_eq_left h2]
      exact Or.inr (Or.inl
        ⟨by omega, h2, _, (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _), rfl⟩)
    · rw [dite_eq_right h2]
      exact Or.inr (Or.inr ⟨by omega, _, (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _), rfl⟩)

/-- Exact equivalence between canonical three-set Integer 3SUM (`HasThreeSetSolution`) and canonical
distinct-position Integer 3SUM (`HasSolution`) on the modular-tagged array `threeSetsToArray`. -/
theorem hasThreeSetSolution_iff_hasSolution (A B C : Finset ℤ) :
    HasThreeSetSolution A B C ↔ HasSolution (threeSetsToArray A B C) := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    set LA := A.sort (· ≤ ·)
    set LB := B.sort (· ≤ ·)
    set LC := C.sort (· ≤ ·)
    have hia : LA.idxOf a < #A := by
      rw [← Finset.length_sort (s := A) (· ≤ ·)]
      exact List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr ha)
    have hib : LB.idxOf b < #B := by
      rw [← Finset.length_sort (s := B) (· ≤ ·)]
      exact List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hb)
    have hic : LC.idxOf c < #C := by
      rw [← Finset.length_sort (s := C) (· ≤ ·)]
      exact List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hc)
    let i : Fin (#A + #B + #C) := ⟨LA.idxOf a, by omega⟩
    let j : Fin (#A + #B + #C) := ⟨#A + LB.idxOf b, by omega⟩
    let k : Fin (#A + #B + #C) := ⟨#A + #B + LC.idxOf c, by omega⟩
    refine ⟨i, j, k, fun h => by
        have := congrArg Fin.val h
        dsimp [i, j] at this
        omega,
      fun h => by
        have := congrArg Fin.val h
        dsimp [j, k] at this
        omega,
      fun h => by
        have := congrArg Fin.val h
        dsimp [i, k] at this
        omega, ?_⟩
    have hi_eq : threeSetsToArray A B C i = 10 * a + 1 := by
      unfold threeSetsToArray
      dsimp only [i]
      rw [dite_eq_left hia]
      dsimp only [LA]
      rw [List.getElem_idxOf]
    have hj_eq : threeSetsToArray A B C j = 10 * b + 2 := by
      unfold threeSetsToArray
      dsimp only [j]
      rw [dite_eq_right (by omega : ¬(#A + LB.idxOf b < #A)),
        dite_eq_left (by omega : #A + LB.idxOf b < #A + #B)]
      simp only [Nat.add_sub_cancel_left]
      dsimp only [LB]
      rw [List.getElem_idxOf]
    have hk_eq : threeSetsToArray A B C k = 10 * c - 3 := by
      unfold threeSetsToArray
      dsimp only [k]
      rw [dite_eq_right (by omega : ¬(#A + #B + LC.idxOf c < #A)),
        dite_eq_right (by omega : ¬(#A + #B + LC.idxOf c < #A + #B))]
      simp only [Nat.add_sub_cancel_left]
      dsimp only [LC]
      rw [List.getElem_idxOf]
    omega
  · rintro ⟨i, j, k, -, -, -, hsum⟩
    rcases threeSetsToArray_classify A B C i with
      ⟨_, a, ha, hi⟩ | ⟨_, _, b, hb, hi⟩ | ⟨_, c, hc, hi⟩ <;>
    rcases threeSetsToArray_classify A B C j with
      ⟨_, a', ha', hj⟩ | ⟨_, _, b', hb', hj⟩ | ⟨_, c', hc', hj⟩ <;>
    rcases threeSetsToArray_classify A B C k with
      ⟨_, a'', ha'', hk⟩ | ⟨_, _, b'', hb'', hk⟩ | ⟨_, c'', hc'', hk⟩ <;>
    rw [hi, hj, hk] at hsum
    any_goals omega
    · exact ⟨a, ha, b', hb', c'', hc'', by omega⟩
    · exact ⟨a, ha, b'', hb'', c', hc', by omega⟩
    · exact ⟨a', ha', b, hb, c'', hc'', by omega⟩
    · exact ⟨a'', ha'', b, hb, c', hc', by omega⟩
    · exact ⟨a', ha', b'', hb'', c, hc, by omega⟩
    · exact ⟨a'', ha'', b', hb', c, hc, by omega⟩

/-- Constructive instantiation of Lemma 5.2 (`listing_to_decision_spec`) directly on
`listThreeSumBoxes` / `listThreeSumOut` driven by a canonical
`Cslib.Algorithms.ThreeSum.HasSolution` decision oracle via `threeSetsToArray`. Every oracle query
`q` packs to an array of length `#q.first + #q.second + #q.third ≤ 3 * blkSize`. -/
theorem listing_to_decision_via_hasSolution
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool)
    (hintOracle : ∀ {m : ℕ} (x : Fin m → ℤ), intOracle x = true ↔ HasSolution x)
    {n T : ℕ} {A B C : Finset ℤ} (hA : #A ≤ n) (hB : #B ≤ n) (hC : #C ≤ n) :
    let oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool :=
      fun X Y Z => intOracle (threeSetsToArray X Y Z)
    let k := Nat.sqrt T + 1
    let blkSize := (n + k - 1) / k + 1
    let totalSols := (A ×ˢ B ×ˢ C).filter fun (a, b, c) => a + b + c = 0
    let res := listThreeSumBoxes oracle n T A B C
    let out := listThreeSumOut oracle n T A B C
    res.1.length ≤ T ∧
    res.1.Pairwise (fun b₁ b₂ => Disjoint (threeSetSols b₁) (threeSetSols b₂)) ∧
    (∀ b ∈ res.1, threeSetSols b ⊆ totalSols ∧ (threeSetSols b).Nonempty ∧
      #b.first ≤ 1 ∧ #b.second ≤ blkSize ∧ #b.third ≤ blkSize) ∧
    out ⊆ totalSols ∧
    min T #totalSols ≤ #out ∧
    res.2.length ≤ 3 * k ^ 2 + 2 * T * Nat.clog 2 blkSize ∧
    (∀ q ∈ res.2, #q.first + #q.second + #q.third ≤ 3 * blkSize) := by
  have hspec := listing_to_decision_spec
    (fun X Y Z => intOracle (threeSetsToArray X Y Z))
    (fun X Y Z => (hintOracle _).trans (hasThreeSetSolution_iff_hasSolution X Y Z).symm)
    (T := T) hA hB hC
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
    hspec.2.2.2.2.2.1, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hspec.2.2.2.2.2.2 q hq
  omega

/-! ### Section 2: Supporting Stage-1 + Stage-2 Steps & Exponent Inequalities (Theorem 1.1, p. 2) -/

open Classical in
/-- **Supporting Stage-1 coverage step for a modeled instance** (a step of
[FischerPolakSchmidt2026], Lemma 4.4, pp. 22–23; no comparison-addition runtime is proved):
combines `red.unpopPairs`, bad-bucket pairs `red.badSet ω ×ˢ A` (under the Markov bound
`#(red.badSet ω) * t ≤ 2 * (27 * 25 ^ 3) * (65 * c + 4) * g * s`), and `goodBuckets_to_realConv`
(bridged via `oneArrayToSymmConv` into Stage-2 `HasSymmRealConv`) for `HasFinsetThreeSum A`. -/
theorem modeledConvReduction_full_spec {g s c K t : ℕ}
    {A : Finset ℝ} {mod : RealModeling g s c A} {P : Finset ℝ}
    (red : ModeledConvReduction mod P K t) :
    let Idx := ↥(Finset.Icc (-(3 * g + 1 : ℤ)) (3 * g + 1))
    let Pick := Idx → Fin (s * t)
    let Mconv := 3 * (4 * (4 * (3 * g + 1) + 1)) + 2
    let convInst (ω : red.hash.Seed) (pA pB pC : Pick) :=
      symmThreeConvToOneArray (3 * g + 1)
        (goodBucketSeq red ω pA) (goodBucketSeq red ω pB) (goodBucketSeq red ω pC)
    (((∃ p ∈ red.unpopPairs, p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A) ∨
      (∃ ω : red.hash.Seed, (∃ u ∈ red.badSet ω, ∃ v ∈ A, -(u + v) ∈ A) ∨
        ∃ pA pB pC : Pick, HasSymmRealConv Mconv (oneArrayToSymmConv (convInst ω pA pB pC)))) →
      HasFinsetThreeSum A) ∧
    (HasFinsetThreeSum A →
      (∃ p ∈ red.unpopPairs, p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A) ∨
      Fintype.card red.hash.Seed ≤
        (2 * 27 * 25 ^ 3) * #(Finset.univ.filter fun ω : red.hash.Seed =>
          #(red.badSet ω) * t ≤ 2 * (27 * 25 ^ 3) * (65 * c + 4) * g * s ∧
          ((∃ u ∈ red.badSet ω, ∃ v ∈ A, -(u + v) ∈ A) ∨
            Fintype.card (Pick × Pick × Pick) ≤
              (s * t) ^ 3 * #(Finset.univ.filter fun (pA, pB, pC) =>
                HasSymmRealConv Mconv (oneArrayToSymmConv (convInst ω pA pB pC)))))) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rintro (⟨⟨u, v⟩, _, hu, hv, hw⟩ | ⟨ω, ⟨u, hu, v, hv, hw⟩ | ⟨pA, pB, pC, hsym⟩⟩)
    · exact ⟨u, hu, v, hv, -(u + v), hw, by ring⟩
    · exact ⟨u, red.popSet_subset ((red.badSet_eq ω u).mp hu).1, v, hv, -(u + v), hw, by ring⟩
    · exact (goodBuckets_to_realConv red ω).1 pA pB pC
        ((hasRealConvolution_iff_hasSymmRealConv _).mpr hsym)
  · rintro ⟨a, ha, b, hb, c', hc', hsum⟩
    rcases red.solution_split ha hb hc' hsum with (hab | hba | hac) | ⟨haP, hbP, hcP⟩
    · exact Or.inl ⟨(a, b), hab, ha, hb, (show -(a + b) = c' by linarith) ▸ hc'⟩
    · exact Or.inl ⟨(b, a), hba, hb, ha, (show -(b + a) = c' by linarith) ▸ hc'⟩
    · exact Or.inl ⟨(a, c'), hac, ha, hc', (show -(a + c') = b by linarith) ▸ hb⟩
    · refine Or.inr ((red.joint_good_seed haP hbP hcP hsum).trans
        (Nat.mul_le_mul_left _ (card_le_card fun ω hω => ?_)))
      obtain ⟨hhash, hbad_le⟩ := (mem_filter.mp hω).2
      refine mem_filter.mpr ⟨mem_univ _, hbad_le, ?_⟩
      by_cases hbad : a ∈ red.badSet ω ∨ b ∈ red.badSet ω ∨ c' ∈ red.badSet ω
      · rcases hbad with haB | hbB | hcB
        · exact Or.inl ⟨a, haB, b, hb, by rw [show -(a + b) = c' by linarith]; exact hc'⟩
        · exact Or.inl ⟨b, hbB, a, ha, by rw [show -(b + a) = c' by linarith]; exact hc'⟩
        · exact Or.inl ⟨c', hcB, a, ha, by rw [show -(c' + a) = b by linarith]; exact hb⟩
      · push Not at hbad
        refine Or.inr ?_
        have hgood := (goodBuckets_to_realConv red ω).2
          a (mem_sdiff.mpr ⟨haP, hbad.1⟩) b (mem_sdiff.mpr ⟨hbP, hbad.2.1⟩)
          c' (mem_sdiff.mpr ⟨hcP, hbad.2.2⟩) hsum hhash
        refine hgood.trans (Nat.mul_le_mul_left _ (card_le_card fun t ht => ?_))
        exact mem_filter.mpr ⟨mem_univ _,
          (hasRealConvolution_iff_hasSymmRealConv _).mp (mem_filter.mp ht).2⟩

open Classical in
/-- **Supporting Stage-1 Set-Based Decomposition Step for `modeledDecomp`**
(a step of [FischerPolakSchmidt2026], Theorem 4.1, pp. 20–24; set-based combinatorial
decomposition for the concrete `modeledDecomp` procedure, not a comparison-addition runtime
decider): combines `modeledDecomp_threeSum_iff`, `exists_modeled_conv_reduction`,
`modeledConvReduction_full_spec`, and `hasRealConvolution_iff_hasSymmRealConv` to decompose
`HasFinsetThreeSum A` (`#A ≤ n`) across `dec := modeledDecomp M htLow hR hs hn ht0 A hA` into
direct/unpopular/bad-bucket pair checks plus symmetric `HasSymmRealConv` instances of domain
parameter `Mconv = 3 * (4 * (4 * (3 * (5 * n / tLow) + 1) + 1)) + 2`. -/
theorem modeledDecomp_to_symmRealConv_spec {n tLow R L B s K t : ℕ} (M : ℕ)
    (htLow : 1 ≤ tLow) (hR : 1 ≤ R) (hs : 2 ≤ s)
    (hn : n ≤ B ^ L) (ht0 : tLow * R ^ L ≤ s) {A : Finset ℝ} (hA : #A ≤ n) :
    let g := 5 * n / tLow
    let dec := modeledDecomp M htLow hR hs hn ht0 A hA
    let Idx := ↥(Finset.Icc (-(3 * g + 1 : ℤ)) (3 * g + 1))
    let Pick := Idx → Fin (s * t)
    let Mconv := 3 * (4 * (4 * (3 * g + 1) + 1)) + 2
    (∀ inst ∈ dec.instances, ∃ P : Finset ℝ, Nonempty (ModeledConvReduction inst.modeling P K t)) ∧
    (∀ (Ps : ∀ inst ∈ dec.instances, Finset ℝ)
      (reds : ∀ inst (hinst : inst ∈ dec.instances),
        ModeledConvReduction inst.modeling (Ps inst hinst) K t),
      -- Soundness across all direct pairs and every modeled subinstance's 3 branches
      (((∃ p ∈ dec.directPairs, p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A) ∨
        ∃ inst, ∃ hinst : inst ∈ dec.instances,
          (∃ p ∈ (reds inst hinst).unpopPairs,
            p.1 ∈ inst.subset ∧ p.2 ∈ inst.subset ∧ -(p.1 + p.2) ∈ inst.subset) ∨
          ∃ ω : (reds inst hinst).hash.Seed,
            (∃ u ∈ (reds inst hinst).badSet ω, ∃ v ∈ inst.subset, -(u + v) ∈ inst.subset) ∨
            ∃ pA pB pC : Pick, HasSymmRealConv Mconv (oneArrayToSymmConv
              (symmThreeConvToOneArray (3 * g + 1)
                (goodBucketSeq (reds inst hinst) ω pA) (goodBucketSeq (reds inst hinst) ω pB)
                (goodBucketSeq (reds inst hinst) ω pC)))) →
        HasFinsetThreeSum A) ∧
      -- Completeness covering every exact triple in `HasFinsetThreeSum A`
      (HasFinsetThreeSum A →
        (∃ p ∈ dec.directPairs, p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A) ∨
        ∃ inst, ∃ hinst : inst ∈ dec.instances,
          (∃ p ∈ (reds inst hinst).unpopPairs,
            p.1 ∈ inst.subset ∧ p.2 ∈ inst.subset ∧ -(p.1 + p.2) ∈ inst.subset) ∨
          Fintype.card (reds inst hinst).hash.Seed ≤
            (2 * 27 * 25 ^ 3) *
              #(Finset.univ.filter fun ω : (reds inst hinst).hash.Seed =>
                #((reds inst hinst).badSet ω) * t ≤
                  2 * (27 * 25 ^ 3) * (65 * 5 + 4) * g * s ∧
                ((∃ u ∈ (reds inst hinst).badSet ω, ∃ v ∈ inst.subset, -(u + v) ∈ inst.subset) ∨
                  Fintype.card (Pick × Pick × Pick) ≤
                    (s * t) ^ 3 * #(Finset.univ.filter fun (pA, pB, pC) =>
                      HasSymmRealConv Mconv (oneArrayToSymmConv
                        (symmThreeConvToOneArray (3 * g + 1)
                          (goodBucketSeq (reds inst hinst) ω pA)
                          (goodBucketSeq (reds inst hinst) ω pB)
                          (goodBucketSeq (reds inst hinst) ω pC)))))))) := by
  have hiff := modeledDecomp_threeSum_iff M htLow hR hs hn ht0 hA
  refine ⟨fun inst _ => exists_modeled_conv_reduction inst.modeling, fun Ps reds => ⟨?_, ?_⟩⟩
  · rintro (hdir | ⟨inst, hinst, hbr⟩)
    · exact hiff.mpr (Or.inl hdir)
    · exact hiff.mpr
        (Or.inr ⟨inst, hinst, (modeledConvReduction_full_spec (reds inst hinst)).1 hbr⟩)
  · intro hsum
    rcases hiff.mp hsum with hdir | ⟨inst, hinst, hinst_sum⟩
    · exact Or.inl hdir
    · exact Or.inr ⟨inst, hinst, (modeledConvReduction_full_spec (reds inst hinst)).2 hinst_sum⟩

/-- Helper: if an integer 3SUM instance `(X, Y, Z)` of sizes `≤ N` has at most `T` zero-sum
triples, then `listThreeSumOut` driven by a `HasSolution` oracle lists every single zero-sum
triple `(x, y, z) ∈ X × Y × Z`, with explicit query-count and query-size bounds. -/
private theorem mem_listThreeSumOut_of_card_le
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool)
    (hintOracle : ∀ {m : ℕ} (x : Fin m → ℤ), intOracle x = true ↔ HasSolution x)
    {N T : ℕ} {X Y Z : Finset ℤ} (hX : #X ≤ N) (hY : #Y ≤ N) (hZ : #Z ≤ N)
    (hT : #((X ×ˢ Y ×ˢ Z).filter fun (a, b, c) => a + b + c = 0) ≤ T)
    {x y z : ℤ} (hx : x ∈ X) (hy : y ∈ Y) (hz : z ∈ Z) (hxyz : x + y + z = 0) :
    let oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool :=
      fun A B C => intOracle (threeSetsToArray A B C)
    let k := Nat.sqrt T + 1
    let blkSize := (N + k - 1) / k + 1
    (x, y, z) ∈ listThreeSumOut oracle N T X Y Z ∧
    #(listThreeSumOut oracle N T X Y Z) ≤ T ∧
    (listThreeSumBoxes oracle N T X Y Z).2.length ≤ 3 * k ^ 2 + 2 * T * Nat.clog 2 blkSize ∧
    (∀ q ∈ (listThreeSumBoxes oracle N T X Y Z).2,
      #q.first + #q.second + #q.third ≤ 3 * blkSize) := by
  have hspec := listing_to_decision_via_hasSolution intOracle hintOracle (T := T) hX hY hZ
  set totalSols := (X ×ˢ Y ×ˢ Z).filter fun (a, b, c) => a + b + c = 0
  have heq : listThreeSumOut (fun A B C => intOracle (threeSetsToArray A B C)) N T X Y Z =
      totalSols := by
    refine Finset.eq_of_subset_of_card_le hspec.2.2.2.1 ?_
    have hmin : min T #totalSols = #totalSols := min_eq_right hT
    exact hmin ▸ hspec.2.2.2.2.1
  refine ⟨?_, heq ▸ hT, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2⟩
  rw [heq]
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, mem_product.mpr ⟨hy, hz⟩⟩, hxyz⟩

/-- Helper: bounding hashed integer 3-sums on images `f(A) × f(B) × f(C)` by index-level
solutions on `A × B × C`. -/
private theorem card_image_zeroSum_le (A B C : Finset ℤ) (f : ℤ → ℤ) :
    #(((A.image f) ×ˢ (B.image f) ×ˢ (C.image f)).filter fun (x, y, z) => x + y + z = 0) ≤
      #((A ×ˢ B ×ˢ C).filter fun (u, v, w) => f u + f v + f w = 0) := by
  refine (card_le_card (t := ((A ×ˢ B ×ˢ C).filter fun (u, v, w) =>
      f u + f v + f w = 0).image fun (u, v, w) => (f u, f v, f w)) ?_).trans card_image_le
  rintro ⟨x, y, z⟩ ht
  obtain ⟨hp, hsum⟩ := mem_filter.mp ht
  obtain ⟨hx, hyz⟩ := mem_product.mp hp
  obtain ⟨hy, hz⟩ := mem_product.mp hyz
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨(u, v, w),
    mem_filter.mpr ⟨mem_product.mpr ⟨hu, mem_product.mpr ⟨hv, hw⟩⟩, hsum⟩, rfl⟩

/-- **Supporting Single Stage-2 Peeling Round Wired to a Boolean `HasSolution` Oracle**
(a step of [FischerPolakSchmidt2026], Theorem 5.1 + Lemma 5.2, pp. 24-34; single peeling round with
a correctness-specified Boolean oracle, not a full comparison-addition runtime reduction): composes
`conv3Sum_peeling_round` directly with constructive `listThreeSumBoxes` / `listThreeSumOut` driven
by a canonical `Cslib.Algorithms.ThreeSum.HasSolution` Boolean oracle `intOracle`, preserving the
explicit `convPopHashBound` inner-hash and Bertrand seed-cardinality bounds on `H₁` and `H₂`. If
`HasSymmRealConv n a` holds, then some exact solution `(i, j, k)` satisfies one of:
1. on at least a `1 / (2 * 27 * 25 ^ 3)` fraction of seeds `ω : H₁.Seed`, the hashed triple
   `(f i, f j, f k)` appears inside `listThreeSumOut` on the Type-1 hashed integer instance sized
   by `#d.P` (listing cap `T₁ = #(convIdxTriples n) / K`, `blk₁ = (#d.P + k₁ - 1) / k₁ + 1`,
   `#out ≤ T₁`, `K * #preimages < #(convIdxTriples n)`, `≤ 3 * k₁² + 2 * T₁ * ⌈log₂ blk₁⌉`
   queries of length `≤ 3 * blk₁`),
2. on at least a `1 / (2 * 27 * 25 ^ 3)` fraction of seeds `ω : H₂.Seed`, the hashed triple
   `(f i, f j, f k)` appears inside `listThreeSumOut` on the Type-2 hashed integer instance
   (listing cap `T₂ = Nat.sqrt (9 * N ^ 4 / L)`, `#out ≤ T₂`, `L * (#preimages)² ≤ 9 * N⁴`,
   `≤ 3 * k₂² + 2 * T₂ * ⌈log₂ blk₂⌉` queries of length `≤ 3 * blk₂`),
3. `(j, k)` hits `fredmanCandidates` on `4 * L * #shifts ≥ (#d.P)²` shift pairs (with Type-3 work
   bound), or
4. `HasSymmRealConv n a_rem` holds on the strictly smaller peeled remainder (disjoint from `d.P`,
   with `(n + 1)² ≤ 2 * K * (#d.P)²`, bounding pairwise-disjoint rounds by `I = O(√K)` via
   `peeling_rounds_sq_le`). -/
theorem conv3Sum_peeling_round_via_hasSolution
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool)
    (hintOracle : ∀ {m : ℕ} (x : Fin m → ℤ), intOracle x = true ↔ HasSolution x)
    {n K L M : ℕ} {a : ℤ → Option ℝ} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hK : 1 ≤ K) (hLM : L ≤ M) (hLK : 20736 * K ^ 2 ≤ L)
    (hΔ_lt : K * #(approxConvTriples n a Δ) < #(convIdxTriples n))
    (h2Δ : #(convIdxTriples n) ≤ K * #(approxConvTriples n a (2 * Δ))) :
    let W := seqEmbedScale n a Δ
    let m := 2 * (27 * 25 ^ 3) * 50 * (2 * n + 1) ^ 3 + 1
    let oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool :=
      fun X Y Z => intOracle (threeSetsToArray X Y Z)
    let T₁ := #(convIdxTriples n) / K
    let T₂ := Nat.sqrt (9 * (2 * n + 1) ^ 4 / L)
    let N := 2 * n + 1
    ∃ (d : ConvPQUDecomp n L M a Δ W)
      (H₁ : ComposedPopHash (Δ / 100) 1 m (d.P.image (embedVal W a)))
      (H₂ : ComposedPopHash (Δ / 100) 1 m ((d.P ∪ d.Q).image (embedVal W a))),
      let a_rem : ℤ → Option ℝ := fun i => if i ∈ d.P then none else a i
      H₁.popHash.bound ≤ convPopHashBound (4 * L) #d.P ∧
      Fintype.card H₁.Seed ≤
        75 ^ #d.P * (2 * max (4 * convPopHashBound (4 * L) #d.P + 1) m) ^ 2 ∧
      H₂.popHash.bound ≤ convPopHashBound (4 * M) #(d.P ∪ d.Q) ∧
      Fintype.card H₂.Seed ≤
        75 ^ #(d.P ∪ d.Q) * (2 * max (4 * convPopHashBound (4 * M) #(d.P ∪ d.Q) + 1) m) ^ 2 ∧
      (n + 1) ^ 2 ≤ 2 * K * (#d.P) ^ 2 ∧
      Disjoint d.P (activeDom n a_rem) ∧
      (HasSymmRealConv n a_rem → HasSymmRealConv n a) ∧
      M * (∑ gh ∈ idxDom (2 * n) ×ˢ idxDom (2 * n),
        #(fredmanCandidates n a d.U Δ gh.1 gh.2)) ^ 2 ≤ 9 * N ^ 8 ∧
      (HasSymmRealConv n a →
        (∃ i ∈ d.P, ∃ j ∈ d.P, ∃ k ∈ d.P,
          i + j + k = 0 ∧ (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0 ∧
          Fintype.card H₁.Seed ≤ (2 * 27 * 25 ^ 3) *
            #(Finset.univ.filter fun ω : H₁.Seed =>
              let f := fun u => H₁.eval ω (embedVal W a u)
              let S₁ := d.P.image f
              let k₁ := Nat.sqrt T₁ + 1
              let blk₁ := (#d.P + k₁ - 1) / k₁ + 1
              K * #((d.P ×ˢ d.P ×ˢ d.P).filter fun (u, v, w) => f u + f v + f w = 0) <
                #(convIdxTriples n) ∧
              (f i, f j, f k) ∈ listThreeSumOut oracle #d.P T₁ S₁ S₁ S₁ ∧
              #(listThreeSumOut oracle #d.P T₁ S₁ S₁ S₁) ≤ T₁ ∧
              (listThreeSumBoxes oracle #d.P T₁ S₁ S₁ S₁).2.length ≤
                3 * k₁ ^ 2 + 2 * T₁ * Nat.clog 2 blk₁ ∧
              (∀ q ∈ (listThreeSumBoxes oracle #d.P T₁ S₁ S₁ S₁).2,
                #q.first + #q.second + #q.third ≤ 3 * blk₁))) ∨
        (∃ i ∈ d.P ∪ d.Q, ∃ j ∈ d.Q, ∃ k ∈ d.P ∪ d.Q,
          i + j + k = 0 ∧ (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0 ∧
          Fintype.card H₂.Seed ≤ (2 * 27 * 25 ^ 3) *
            #(Finset.univ.filter fun ω : H₂.Seed =>
              let f := fun u => H₂.eval ω (embedVal W a u)
              let S₂ := (d.P ∪ d.Q).image f
              let Q₂ := d.Q.image f
              let k₂ := Nat.sqrt T₂ + 1
              let blk₂ := (N + k₂ - 1) / k₂ + 1
              L * (#(((d.P ∪ d.Q) ×ˢ d.Q ×ˢ (d.P ∪ d.Q)).filter fun (u, v, w) =>
                f u + f v + f w = 0)) ^ 2 ≤ 9 * N ^ 4 ∧
              (f i, f j, f k) ∈ listThreeSumOut oracle N T₂ S₂ Q₂ S₂ ∧
              #(listThreeSumOut oracle N T₂ S₂ Q₂ S₂) ≤ T₂ ∧
              (listThreeSumBoxes oracle N T₂ S₂ Q₂ S₂).2.length ≤
                3 * k₂ ^ 2 + 2 * T₂ * Nat.clog 2 blk₂ ∧
              (∀ q ∈ (listThreeSumBoxes oracle N T₂ S₂ Q₂ S₂).2,
                #q.first + #q.second + #q.third ≤ 3 * blk₂))) ∨
        (∃ i ∈ d.P, ∃ j ∈ d.U, ∃ k ∈ activeDom n a,
          i + j + k = 0 ∧ (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0 ∧
          (#d.P) ^ 2 ≤ 4 * L *
            #((idxDom (2 * n) ×ˢ idxDom (2 * n)).filter fun (g, h) =>
              (j, k) ∈ fredmanCandidates n a d.U Δ g h)) ∨
        HasSymmRealConv n a_rem) := by
  classical
  obtain ⟨d, H₁, H₂, hH₁_bound, hH₁_seed, hH₂_bound, hH₂_seed, hlb, hdisj, hsound, hwork, hcov⟩ :=
    conv3Sum_peeling_round hΔ hLM hLK hΔ_lt h2Δ
  have hPQ_sub : d.P ∪ d.Q ⊆ activeDom n a := d.union_eq ▸ subset_union_left
  have hQ_sub : d.Q ⊆ activeDom n a := subset_union_right.trans hPQ_sub
  have hA_le : #(activeDom n a) ≤ 2 * n + 1 :=
    (card_le_card (filter_subset _ _)).trans (by simp [idxDom]; omega)
  have hK2 : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K hK
  have hL_pos : 0 < L := by omega
  refine ⟨d, H₁, H₂, hH₁_bound, hH₁_seed, hH₂_bound, hH₂_seed,
    hlb, hdisj, hsound, hwork, fun hsym => ?_⟩
  rcases hcov hsym with
    ⟨i, hi, j, hj, k, hk, hijk, h0, hseeds⟩ |
    ⟨i, hi, j, hj, k, hk, hijk, h0, hseeds⟩ | hT3 | hT4
  · refine Or.inl ⟨i, hi, j, hj, k, hk, hijk, h0,
      hseeds.trans (Nat.mul_le_mul_left _ (card_le_card fun ω hω => ?_))⟩
    obtain ⟨hzero, hcnt⟩ := (mem_filter.mp hω).2
    have hT₁ : #(((d.P.image fun u => H₁.eval ω (embedVal (seqEmbedScale n a Δ) a u)) ×ˢ
        (d.P.image fun u => H₁.eval ω (embedVal (seqEmbedScale n a Δ) a u)) ×ˢ
        (d.P.image fun u => H₁.eval ω (embedVal (seqEmbedScale n a Δ) a u))).filter
          fun (x, y, z) => x + y + z = 0) ≤ #(convIdxTriples n) / K := by
      refine (card_image_zeroSum_le d.P d.P d.P _).trans ?_
      exact (Nat.le_div_iff_mul_le hK).mpr (by rw [mul_comm]; exact Nat.le_of_lt hcnt)
    have hS₁ : #(d.P.image fun u => H₁.eval ω (embedVal (seqEmbedScale n a Δ) a u)) ≤ #d.P :=
      card_image_le
    exact mem_filter.mpr ⟨mem_univ _, hcnt,
      mem_listThreeSumOut_of_card_le intOracle hintOracle hS₁ hS₁ hS₁ hT₁
        (mem_image_of_mem _ hi) (mem_image_of_mem _ hj) (mem_image_of_mem _ hk) hzero⟩
  · refine Or.inr (Or.inl ⟨i, hi, j, hj, k, hk, hijk, h0,
      hseeds.trans (Nat.mul_le_mul_left _ (card_le_card fun ω hω => ?_))⟩)
    obtain ⟨hzero, hcnt⟩ := (mem_filter.mp hω).2
    have hT₂ : #((((d.P ∪ d.Q).image fun u => H₂.eval ω (embedVal (seqEmbedScale n a Δ) a u)) ×ˢ
        (d.Q.image fun u => H₂.eval ω (embedVal (seqEmbedScale n a Δ) a u)) ×ˢ
        ((d.P ∪ d.Q).image fun u => H₂.eval ω (embedVal (seqEmbedScale n a Δ) a u))).filter
          fun (x, y, z) => x + y + z = 0) ≤ Nat.sqrt (9 * (2 * n + 1) ^ 4 / L) := by
      refine (card_image_zeroSum_le (d.P ∪ d.Q) d.Q (d.P ∪ d.Q) _).trans ?_
      rw [Nat.le_sqrt]
      exact (Nat.le_div_iff_mul_le hL_pos).mpr (by rw [mul_comm, ← sq]; exact hcnt)
    have hS₂ : #((d.P ∪ d.Q).image fun u => H₂.eval ω (embedVal (seqEmbedScale n a Δ) a u)) ≤
        2 * n + 1 := card_image_le.trans ((card_le_card hPQ_sub).trans hA_le)
    have hQ₂ : #(d.Q.image fun u => H₂.eval ω (embedVal (seqEmbedScale n a Δ) a u)) ≤
        2 * n + 1 := card_image_le.trans ((card_le_card hQ_sub).trans hA_le)
    exact mem_filter.mpr ⟨mem_univ _, hcnt,
      mem_listThreeSumOut_of_card_le intOracle hintOracle hS₂ hQ₂ hS₂ hT₂
        (mem_image_of_mem _ hi) (mem_image_of_mem _ hj) (mem_image_of_mem _ hk) hzero⟩
  · exact Or.inr (Or.inr (Or.inl hT3))
  · exact Or.inr (Or.inr (Or.inr hT4))

/-- **Supporting Algebraic Exponent Inequalities for Real-to-Integer 3SUM**
(a step of [FischerPolakSchmidt2026], Theorem 1.1, p. 2; numerical inequalities on chosen work
terms quantifying over real `ε, D, n`, not a comparison-addition runtime decider):
composing `convToInt_exponent_transfer` (`2 - ε ↦ 2 - ε ^ 2 / (80 * D)`),
`listing_to_decision_exponent`, and `realToConv_exponent_transfer`
(`2 - ε' ↦ 2 - (ε') ^ 2 / 10000`, since `ε' ≤ 1 / D`), any `ε ∈ (0, 1]` and `D ≥ 1` yield
`ε' = ε ^ 2 / (80 * D)` and `η = ε ^ 4 / (64000000 * D ^ 2) > 0` (`Ω(ε ^ 4)`) such that for all
`n ≥ 1`, each chosen Stage-2 work term is `≤ n ^ (2 - ε')`, the Lemma 5.2 listing identity holds
at `T = n ^ 2 / K`, and each chosen Stage-1 work term (including the `⌈1 / γ⌉₊` scale-level slack
and the degree-`D` Lemma 3.9 / LLL term `n ^ (3 * γ) * (g * g ^ (2 * β * D))`) is
`≤ n ^ (2 - η)`. -/
theorem realToInt_3sum_exponent_transfer {ε D : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hD : 1 ≤ D)
    {n : ℝ} (hn : 1 ≤ n) :
    let ε' : ℝ := ε ^ 2 / (80 * D)
    let η : ℝ := ε ^ 4 / (64000000 * D ^ 2)
    let K : ℝ := n ^ (ε / (40 * D))
    let L : ℝ := K ^ (4 / ε)
    let M : ℝ := L ^ (2 : ℝ) * K ^ (4 : ℝ)
    let γ : ℝ := ε' / 100
    let δ : ℝ := 4 * γ
    let β : ℝ := ε' / 8
    let g : ℝ := n ^ (1 - δ / 2)
    let s : ℝ := n ^ δ
    0 < η ∧
    (n ^ (2 : ℝ) / K) * (n / Real.sqrt (n ^ (2 : ℝ) / K)) ^ (2 - ε) =
      n ^ (2 - ε) * (n ^ (2 : ℝ) / K) ^ (ε / 2) ∧
    n * (K * L * M) ^ D ≤ n ^ (2 - ε') ∧
    n ^ (2 : ℝ) / K ^ (ε / 2) ≤ n ^ (2 - ε') ∧
    n ^ (2 : ℝ) * K ^ ((1 : ℝ) / 2) / L ^ (ε / 4) ≤ n ^ (2 - ε') ∧
    n ^ (2 : ℝ) * K ^ ((3 : ℝ) / 2) * L / M ^ ((1 : ℝ) / 2) ≤ n ^ (2 - ε') ∧
    n ^ (2 - δ / (2 * (⌈1 / γ⌉₊ : ℝ))) ≤ n ^ (2 - η) ∧
    n ^ (2 - δ * γ / 2) ≤ n ^ (2 - η) ∧
    n ^ (2 - γ) ≤ n ^ (2 - η) ∧
    n ^ (3 * γ) * g ^ (2 : ℝ) ≤ n ^ (2 - η) ∧
    n ^ (3 * γ) * (s ^ (2 : ℝ) * g ^ (2 - β)) ≤ n ^ (2 - η) ∧
    n ^ (3 * γ) * (s ^ (3 : ℝ) * g ^ (2 - ε' + 4 * β)) ≤ n ^ (2 - η) ∧
    n ^ (3 * γ) * (s ^ (3 : ℝ) * g ^ (1 + 4 * β)) ≤ n ^ (2 - η) ∧
    n ^ (3 * γ) * (g * g ^ (2 * β * D)) ≤ n ^ (2 - η) := by
  dsimp only
  obtain ⟨hε'0, hc1, hc2, hc3, hc4⟩ := convToInt_exponent_transfer hε0 hε1 hD hn
  have hmin : min (ε ^ 2 / (80 * D)) (1 / D) = ε ^ 2 / (80 * D) :=
    min_eq_left (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
      nlinarith)
  obtain ⟨hη0, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩ :=
    realToConv_exponent_transfer hε'0 hD hn
  rw [hmin] at hη0 hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7
  have hη_eq : 4 * (ε ^ 2 / (80 * D) / 100) * (ε ^ 2 / (80 * D) / 100) / 4 =
      ε ^ 4 / (64000000 * D ^ 2) := by ring
  rw [hη_eq] at hη0 hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7
  have hn_pos : 0 < n := by linarith
  have hT_pos : 0 < n ^ (2 : ℝ) / n ^ (ε / (40 * D)) :=
    div_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hn_pos _)
  exact ⟨hη0, listing_to_decision_exponent hn_pos hT_pos,
    hc1, hc2, hc3, hc4, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩

/-! ### Section 3: Real Convolution 3SUM → Real Exact Triangle & `3 - ε` Exponent Algebra -/

/-- Zero-padded `ℕ → ℝ` view of `x : Fin N → ℝ`, bridging `HasRealConvolution x` to polymorphic
`Cslib.Algorithms.ThreeSum.ConvolutionOver N`. -/
@[expose] def realArrayPad {N : ℕ} (x : Fin N → ℝ) (i : ℕ) : ℝ :=
  if h : i < N then x ⟨i, h⟩ else 0

/-- Exact equivalence between `Cslib.Query.ThreeSum.HasRealConvolution x` and polymorphic
`Cslib.Algorithms.ThreeSum.ConvolutionOver N (realArrayPad x)`. -/
private theorem hasRealConvolution_iff_convolutionOver {N : ℕ} (x : Fin N → ℝ) :
    HasRealConvolution x ↔ ConvolutionOver N (realArrayPad x) := by
  constructor
  · rintro ⟨i, j, hij, hsum⟩
    refine ⟨i.val, j.val, hij, ?_⟩
    unfold realArrayPad
    rw [dite_eq_left i.isLt, dite_eq_left j.isLt, dite_eq_left hij]
    exact hsum
  · rintro ⟨i, j, hij, hsum⟩
    unfold realArrayPad at hsum
    rw [dite_eq_left (by omega : i < N), dite_eq_left (by omega : j < N),
      dite_eq_left hij] at hsum
    exact ⟨⟨i, by omega⟩, ⟨j, by omega⟩, hij, hsum⟩

/-- Exact equivalence between canonical integer `ExactTriangle.HasZeroTriangle` and polymorphic
`ExactTriangle.HasZeroTriangleOver` on integer-valued weight matrices cast to `ℝ`. -/
theorem hasZeroTriangle_iff_real {t : ℕ} (wAB wBC wAC : Fin t → Fin t → ℤ) :
    HasZeroTriangle wAB wBC wAC ↔
      HasZeroTriangleOver (fun a b => (wAB a b : ℝ)) (fun b c => (wBC b c : ℝ))
        (fun a c => (wAC a c : ℝ)) := by
  constructor
  · rintro ⟨a, b, c, h⟩; exact ⟨a, b, c, by dsimp only; exact_mod_cast h⟩
  · rintro ⟨a, b, c, h⟩; dsimp only at h; exact ⟨a, b, c, by exact_mod_cast h⟩

/-- **Real Convolution 3SUM → Real Exact Triangle Instance Reduction**
([VassilevskaWilliamsWilliams2013], Theorem 4.3; supporting combinatorial step related to
[FischerPolakSchmidt2026], Corollary 1.2, p. 2):
instantiates polymorphic `Cslib.Algorithms.ThreeSum.convolutionOver_iff` over `ℝ` so that for any
`N < t * t` and `U ≥ 0` bounding `|x i| ≤ U`, `HasRealConvolution x` holds iff at least one of the
`2 * t` tripartite `t`-vertex instances `s < 2 * t` has a real zero-weight triangle
(`ExactTriangle.HasZeroTriangleOver`). -/
theorem hasRealConvolution_iff_exists_hasZeroTriangle {t N : ℕ} {x : Fin N → ℝ} {U : ℝ}
    (hU : 0 ≤ U) (hNt : N < t * t) (hx : ∀ i : Fin N, |x i| ≤ U) :
    HasRealConvolution x ↔
      ∃ s < 2 * t, HasZeroTriangleOver
        (weightABOver (t := t) N (realArrayPad x) (2 * U + 1))
        (weightBCOver (t := t) N s (realArrayPad x) (2 * U + 1))
        (weightACOver (t := t) N s (realArrayPad x) (2 * U + 1)) :=
  (hasRealConvolution_iff_convolutionOver x).trans
    (convolutionOver_iff hU hNt fun i hi => by
      unfold realArrayPad; rw [dite_eq_left hi]; exact hx ⟨i, hi⟩)

/-- Square-root instantiation `t = Nat.sqrt N + 1` of the Real Convolution 3SUM → Real Exact
Triangle reduction, using the automatic bound `U = ∑ i : Fin N, |x i|`. -/
theorem hasRealConvolution_iff_sqrt {N : ℕ} (x : Fin N → ℝ) :
    let t := Nat.sqrt N + 1
    let U := ∑ i : Fin N, |x i|
    HasRealConvolution x ↔
      ∃ s < 2 * t, HasZeroTriangleOver
        (weightABOver (t := t) N (realArrayPad x) (2 * U + 1))
        (weightBCOver (t := t) N s (realArrayPad x) (2 * U + 1))
        (weightACOver (t := t) N s (realArrayPad x) (2 * U + 1)) :=
  hasRealConvolution_iff_exists_hasZeroTriangle
    (Finset.sum_nonneg fun i _ => abs_nonneg (x i))
    (by simpa only [sq] using Nat.lt_succ_sqrt' N)
    (fun i => Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (mem_univ i))

/-- Exact real-exponent identity for the `O(√N)`-instance square-root Exact Triangle reduction:
`√N * (√N) ^ (3 - ε) = N ^ (2 - ε / 2)`. -/
theorem realExactTriangle_to_conv_exponent {N ε : ℝ} (hN : 0 < N) :
    Real.sqrt N * (Real.sqrt N) ^ (3 - ε) = N ^ (2 - ε / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le, ← Real.rpow_add hN]
  congr 1; ring

/-- **Supporting Algebraic Exponent Inequalities Starting from Subcubic `3 - ε`**
(separate algebraic calculation kept distinct from the printed `O(n ^ (2 - ε))` Real Exact Triangle
hypothesis of [FischerPolakSchmidt2026], Corollary 1.2, p. 2; numerical inequalities only, not a
certified comparison-addition runtime implication):
combining `realExactTriangle_to_conv_exponent` (`3 - ε ↦ 2 - ε / 2`) with
`realToConv_exponent_transfer` (`2 - ε / 2 ↦ 2 - (min (ε / 2) (1 / D)) ^ 2 / 10000`), for any
real `ε > 0`, degree `D ≥ 1`, and `n ≥ 1`, each chosen Stage-1 work term (including the
`⌈1 / γ⌉₊` scale-level slack and the degree-`D` Lemma 3.9 / LLL term) is bounded by
`n ^ (2 - α)`. -/
theorem realExactTriangle_to_real3Sum_exponent_transfer {ε D : ℝ} (hε0 : 0 < ε)
    (hD : 1 ≤ D) {n : ℝ} (hn : 1 ≤ n) :
    let ε' : ℝ := ε / 2
    let ε₀ : ℝ := min ε' (1 / D)
    let γ : ℝ := ε₀ / 100
    let δ : ℝ := 4 * γ
    let β : ℝ := ε₀ / 8
    let α : ℝ := δ * γ / 4
    let g : ℝ := n ^ (1 - δ / 2)
    let s : ℝ := n ^ δ
    0 < α ∧
    Real.sqrt n * (Real.sqrt n) ^ (3 - ε) = n ^ (2 - ε') ∧
    n ^ (2 - δ / (2 * (⌈1 / γ⌉₊ : ℝ))) ≤ n ^ (2 - α) ∧
    n ^ (2 - δ * γ / 2) ≤ n ^ (2 - α) ∧
    n ^ (2 - γ) ≤ n ^ (2 - α) ∧
    n ^ (3 * γ) * g ^ (2 : ℝ) ≤ n ^ (2 - α) ∧
    n ^ (3 * γ) * (s ^ (2 : ℝ) * g ^ (2 - β)) ≤ n ^ (2 - α) ∧
    n ^ (3 * γ) * (s ^ (3 : ℝ) * g ^ (2 - ε' + 4 * β)) ≤ n ^ (2 - α) ∧
    n ^ (3 * γ) * (s ^ (3 : ℝ) * g ^ (1 + 4 * β)) ≤ n ^ (2 - α) ∧
    n ^ (3 * γ) * (g * g ^ (2 * β * D)) ≤ n ^ (2 - α) := by
  dsimp only
  have hconv := realExactTriangle_to_conv_exponent (ε := ε) (by linarith : 0 < n)
  obtain ⟨hα0, h0, h1, h2, h3, h4, h5, h6, h7⟩ :=
    realToConv_exponent_transfer (ε := ε / 2) (D := D) (by linarith) hD hn
  exact ⟨hα0, hconv, h0, h1, h2, h3, h4, h5, h6, h7⟩

/-! ### Inline Non-Vacuity & Boundary Examples -/

private example :
    HasSolution (threeSetsToArray ({1} : Finset ℤ) ({2} : Finset ℤ) ({-3} : Finset ℤ)) :=
  (hasThreeSetSolution_iff_hasSolution {1} {2} {-3}).mp
    ⟨1, by decide, 2, by decide, -3, by decide, by decide⟩

private example :
    ¬HasSolution (threeSetsToArray ({1} : Finset ℤ) ({2} : Finset ℤ) ({4} : Finset ℤ)) := by
  rw [← hasThreeSetSolution_iff_hasSolution]
  rintro ⟨a, ha, b, hb, c, hc, hsum⟩
  simp only [Finset.mem_singleton] at ha hb hc
  omega

private example :
    let x : Fin 3 → ℝ := ![1, 2, 4]
    let t := Nat.sqrt 3 + 1
    let U := ∑ i : Fin 3, |x i|
    ∃ s < 2 * t, HasZeroTriangleOver
      (weightABOver (t := t) 3 (realArrayPad x) (2 * U + 1))
      (weightBCOver (t := t) 3 s (realArrayPad x) (2 * U + 1))
      (weightACOver (t := t) 3 s (realArrayPad x) (2 * U + 1)) :=
  (hasRealConvolution_iff_sqrt (![1, 2, 4] : Fin 3 → ℝ)).mp
    ⟨⟨1, by decide⟩, ⟨1, by decide⟩, by decide, by norm_num⟩

private example :
    let x : Fin 0 → ℝ := Fin.elim0
    let t := Nat.sqrt 0 + 1
    let U := ∑ i : Fin 0, |x i|
    ¬∃ s < 2 * t, HasZeroTriangleOver
      (weightABOver (t := t) 0 (realArrayPad x) (2 * U + 1))
      (weightBCOver (t := t) 0 s (realArrayPad x) (2 * U + 1))
      (weightACOver (t := t) 0 s (realArrayPad x) (2 * U + 1)) := by
  intro x t U h
  obtain ⟨i, -⟩ := (hasRealConvolution_iff_sqrt x).mpr h
  exact i.elim0

open Classical in
private example :
    let A : Finset ℝ := {-1, 0, 1}
    have hA : #A ≤ 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
    let g : ℕ := 5 * 3 / 1
    let dec := modeledDecomp (n := 3) (tLow := 1) (R := 1) (L := 1) (B := 3) (s := 2) 1
      le_rfl le_rfl le_rfl (by norm_num) (by norm_num) A hA
    let Idx := ↥(Finset.Icc (-(3 * g + 1 : ℤ)) (3 * g + 1))
    let Pick := Idx → Fin (2 * 1)
    let Mconv : ℕ := 3 * (4 * (4 * (3 * g + 1) + 1)) + 2
    (∀ inst ∈ dec.instances, ∃ P : Finset ℝ, Nonempty (ModeledConvReduction inst.modeling P 1 1)) ∧
    (∀ (Ps : ∀ inst ∈ dec.instances, Finset ℝ)
      (reds : ∀ inst (hinst : inst ∈ dec.instances),
        ModeledConvReduction inst.modeling (Ps inst hinst) 1 1),
      (∃ p ∈ dec.directPairs, p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A) ∨
      ∃ inst, ∃ hinst : inst ∈ dec.instances,
        (∃ p ∈ (reds inst hinst).unpopPairs,
          p.1 ∈ inst.subset ∧ p.2 ∈ inst.subset ∧ -(p.1 + p.2) ∈ inst.subset) ∨
        Fintype.card (reds inst hinst).hash.Seed ≤
          (2 * 27 * 25 ^ 3) *
            #(Finset.univ.filter fun ω : (reds inst hinst).hash.Seed =>
              #((reds inst hinst).badSet ω) * 1 ≤
                2 * (27 * 25 ^ 3) * (65 * 5 + 4) * g * 2 ∧
              ((∃ u ∈ (reds inst hinst).badSet ω, ∃ v ∈ inst.subset, -(u + v) ∈ inst.subset) ∨
                Fintype.card (Pick × Pick × Pick) ≤
                  (2 * 1) ^ 3 * #(Finset.univ.filter fun (pA, pB, pC) =>
                    HasSymmRealConv Mconv (oneArrayToSymmConv
                      (symmThreeConvToOneArray (3 * g + 1)
                        (goodBucketSeq (reds inst hinst) ω pA)
                        (goodBucketSeq (reds inst hinst) ω pB)
                        (goodBucketSeq (reds inst hinst) ω pC))))))) := by
  intro A hA g dec Idx Pick Mconv
  have hspec := modeledDecomp_to_symmRealConv_spec (n := 3) (tLow := 1) (R := 1) (L := 1)
    (B := 3) (s := 2) (K := 1) (t := 1) 1 le_rfl le_rfl le_rfl (by norm_num)
    (by norm_num) hA
  exact ⟨hspec.1, fun Ps reds =>
    (hspec.2 Ps reds).2 ⟨-1, by simp [A], 0, by simp [A], 1, by simp [A], by norm_num⟩⟩

private example :
    (0 : ℝ) < (1 : ℝ) ^ 4 / (64000000 * (1 : ℝ) ^ 2) ∧
    (0 : ℝ) < 4 * (min ((1 : ℝ) / 2) (1 / 9) / 100) * (min ((1 : ℝ) / 2) (1 / 9) / 100) / 4 :=
  ⟨(realToInt_3sum_exponent_transfer (ε := 1) (D := 1) (n := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1,
    (realExactTriangle_to_real3Sum_exponent_transfer (ε := 1) (D := 9) (n := 2)
      (by norm_num) (by norm_num) (by norm_num)).1⟩

-- Concrete check: an admissible popular set size `#d.P = 2 < 2 * n + 1 = 5` at `n = 2, K = 4`
-- satisfies Lemma 5.6's progress bound `(n + 1) ^ 2 ≤ 2 * K * (#d.P) ^ 2` and strictly shrinks the
-- Type-1 block size `blk₁` relative to ambient `2 * n + 1`.
private example :
    let T₁ := #(convIdxTriples 2) / 4
    let k₁ := Nat.sqrt T₁ + 1
    (2 + 1) ^ 2 ≤ 2 * 4 * 2 ^ 2 ∧
    (2 + k₁ - 1) / k₁ + 1 < (5 + k₁ - 1) / k₁ + 1 := by
  dsimp only
  have hcard : #(convIdxTriples 2) = 19 := by decide
  have hsqrt : Nat.sqrt (19 / 4) = 2 := by
    rw [show 19 / 4 = 2 * 2 from rfl, Nat.sqrt_eq]
  rw [hcard, hsqrt]
  decide

-- Boundary check: the all-zero map `f := fun _ => 0` fails the retained Type-1 preimage-count
-- filter on `P = idxDom 1` (`K * (#P) ^ 3 = 27 ≥ 7 = #(convIdxTriples 1)`), while
-- `mem_listThreeSumOut_of_card_le` certifies both membership and `#out ≤ T`.
private example :
    let P : Finset ℤ := idxDom 1
    let f : ℤ → ℤ := fun _ => 0
    ¬ (1 * #((P ×ˢ P ×ˢ P).filter fun (u, v, w) => f u + f v + f w = 0) < #(convIdxTriples 1)) ∧
    (∀ (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool),
      (∀ {m : ℕ} (x : Fin m → ℤ), intOracle x = true ↔ HasSolution x) →
      let oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool :=
        fun X Y Z => intOracle (threeSetsToArray X Y Z)
      (0, 0, 0) ∈ listThreeSumOut oracle 1 1 {0} {0} {0} ∧
      #(listThreeSumOut oracle 1 1 {0} {0} {0}) ≤ 1) := by
  refine ⟨by decide, fun intOracle hintOracle => ?_⟩
  have h := mem_listThreeSumOut_of_card_le intOracle hintOracle (N := 1) (T := 1)
    (X := {0}) (Y := {0}) (Z := {0}) (by decide) (by decide) (by decide) (by decide)
    (mem_singleton_self 0) (mem_singleton_self 0) (mem_singleton_self 0) rfl
  exact ⟨h.1, h.2.1⟩

end Cslib.Algorithms.ThreeSum.RealToInt
