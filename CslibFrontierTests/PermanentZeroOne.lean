/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.Permanent.MatchingParity
import CslibFrontier.Computability.Complexity.Problems.Permanent.Membership
import CslibFrontier.Computability.Complexity.Problems.Permanent.Nonnegative
import CslibFrontier.Computability.Complexity.Problems.Permanent.Search
import CslibFrontier.Computability.Complexity.Problems.Permanent.ThreeSAT
import CslibFrontier.Computability.Complexity.Problems.Permanent.XorGadget
import CslibFrontier.Computability.Complexity.Problems.Permanent.ZeroOne

/-! # Checked clients of permanent complexity reductions, matchings, and gadgets

Consolidated concrete checks covering:
* 0/1 permanent reduction (`ZeroOnePermanent`, `natTableToZeroOne`, `intTableToZeroOne`)
* Determinant-parity matching algorithm on both sides of its promise (`MatchingParity`)
* 0/1 permanent verifier accept/reject witnesses (`Membership`)
* Non-negative support tables and cancellation counterexample (`Nonnegative`)
* Perfect-matching search relation boundary witnesses and searcher client (`Search`)
* `#3SAT`-to-permanent gadget minors, concrete formulas, and rejection guards (`ThreeSAT`)
* Arora–Barak XOR gadget on a concrete `3 × 3` digraph (`XorGadget`)
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PermanentZeroOne

open Cslib.Complexity Turing.MultiTapeTM

/-- The `1 × 1` table `[[2]]` becomes a `5 × 5` 0/1 table: the original vertex, then a doubling
and a relay vertex for each of the two bits of `2`. -/
example : natTableToZeroOne [[2]] =
    [[false, true, false, false, false],
     [true, true, true, false, false],
     [true, false, true, false, false],
     [false, true, false, true, true],
     [false, true, false, false, true]] := by
  decide

/-- Its permanent is the original entry. -/
example : ZeroOnePermanent (natTableToZeroOne [[2]]) = 2 := by
  rw [zeroOnePermanent_natTableToZeroOne]
  simp [Matrix.permanent, tableMatrix_apply]

/-- A negative entry is recovered from the residue of the 0/1 permanent. -/
example : recoverPermanent ([[-3]], ZeroOnePermanent (intTableToZeroOne [[-3]])) = -3 := by
  rw [← intPermanent_eq_recoverPermanent_intTableToZeroOne]
  simp [IntPermanent, Matrix.permanent, tableMatrix_apply]

end CslibFrontierTests.PermanentZeroOne

namespace CslibFrontierTests.PermanentMatchingParity

open Cslib.Complexity

/-- The empty graph has one empty perfect matching. -/
example : [] ∈ uniqueBipartiteMatching.yes := by
  change BipartitePerfectMatchingCount [] = 1
  rw [bipartitePerfectMatchingCount_eq_zeroOnePermanent]
  simp [ZeroOnePermanent, Matrix.permanent]

/-- An isolated vertex on each side has no matching. -/
example : [[false]] ∈ uniqueBipartiteMatching.no := by
  change BipartitePerfectMatchingCount [[false]] = 0
  rw [bipartitePerfectMatchingCount_eq_zeroOnePermanent, zeroOnePermanent_eq_card]
  decide

/-- A ragged identity table still has a unique perfect matching. -/
example : [[true], [false, true]] ∈ uniqueBipartiteMatching.yes := by
  change BipartitePerfectMatchingCount _ = 1
  rw [bipartitePerfectMatchingCount_eq_zeroOnePermanent, zeroOnePermanent_eq_card]
  decide

/-- A table with a negative integer determinant is accepted. -/
example : bipartiteMatchingParity [[false, true], [true, false]] = true := by decide

/-- Two matchings are outside the promise and have even parity. -/
example : BipartitePerfectMatchingCount [[true, true], [true, true]] = 2 ∧
    bipartiteMatchingParity [[true, true], [true, true]] = false := by
  constructor
  · rw [bipartitePerfectMatchingCount_eq_zeroOnePermanent, zeroOnePermanent_eq_card]
    decide
  · decide

/-- Three matchings are also outside the promise, and have odd parity. -/
example :
    BipartitePerfectMatchingCount
      [[true, true, false], [true, true, true], [false, true, true]] = 3 ∧
    bipartiteMatchingParity
      [[true, true, false], [true, true, true], [false, true, true]] = true := by
  constructor
  · rw [bipartitePerfectMatchingCount_eq_zeroOnePermanent, zeroOnePermanent_eq_card]
    decide
  · decide

/-- The solver supplied by promise-P accepts a concrete unique-matching instance and rejects a
concrete no-matching instance; clients need no determinant or permanent representation work. -/
example : ∃ f : List (List Bool) → Bool,
    Turing.MultiTapeTM.ComputableInPolyTime f encBoolTable Turing.MultiTapeTM.encBool ∧
    f [[true], [false, true]] = true ∧ f [[false]] = false := by
  obtain ⟨f, hf, hy, hn⟩ := mem_PromiseP_iff.mp uniqueBipartiteMatching_mem_PromiseP
  refine ⟨f, hf, hy _ ?_, hn _ ?_⟩ <;>
    change BipartitePerfectMatchingCount _ = _ <;>
    rw [bipartitePerfectMatchingCount_eq_zeroOnePermanent, zeroOnePermanent_eq_card] <;> decide

end CslibFrontierTests.PermanentMatchingParity

namespace CslibFrontierTests.PermanentMembership

open Cslib.Complexity

/-- The identity permutation matrix of size two is accepted for the all-ones table; a matrix with
two entries in one row is rejected. -/
example : ZeroOnePermanent.verifier ([[true, true], [true, true]], [true, false, false, true]) =
    true := by decide

example : ZeroOnePermanent.verifier ([[true, true], [true, true]], [true, true, false, false]) =
    false := by decide

/-- A permutation matrix off the support of the table is rejected. -/
example : ZeroOnePermanent.verifier ([[true, false], [true, true]], [false, true, true, false]) =
    false := by decide

end CslibFrontierTests.PermanentMembership

namespace CslibFrontierTests.PermanentNonnegative

open Cslib.Complexity Cslib.Logic.PL

-- The support marks the non-zero entries, keeping ragged rows.
example : supportTable [[0, 2], [-1]] = [[false, true], [true]] := by decide

-- Non-negative tables: the anti-diagonal table has a non-zero permanent and so has its support.
example :
    IntPermanent [[0, 2], [3, 0]] ≠ 0 ↔ ZeroOnePermanent (supportTable [[0, 2], [3, 0]]) ≠ 0 :=
  intPermanent_ne_zero_iff_zeroOnePermanent_supportTable (by decide)

-- Without non-negativity the support can have a matching while the permanent cancels:
-- `perm [[1, 1], [1, -1]] = 1 * (-1) + 1 * 1 = 0`, while its support is the all-ones table.
example :
    IntPermanent [[1, 1], [1, -1]] = 0 ∧ ZeroOnePermanent (supportTable [[1, 1], [1, -1]]) = 2 := by
  decide

/-- Exercise 6.25 applied to the library's Proposition 6.21: unless `P = NP`, Goldreich's matrices
(`c = 12`) have a negative entry on some 3CNF formula. -/
example (h : P encCNF ≠ NP encCNF) :
    ∃ φ : CNF ℕ, (∀ C ∈ φ, C.length ≤ 3) ∧ ∃ row ∈ cnfToPermanentTable φ, ∃ x ∈ row, x < 0 := by
  by_contra hneg
  push Not at hneg
  refine exercise_6_25 h ⟨12, by norm_num, {x | 0 ≤ x}, fun _ hx => hx, cnfToPermanentTable,
    computableInPolyTime_cnfToPermanentTable, fun φ hφ => ⟨hneg φ hφ, ?_⟩⟩
  rw [intPermanent_cnfToPermanentTable]

end CslibFrontierTests.PermanentNonnegative

namespace CslibFrontierTests.PermanentSearch

open Cslib.Complexity Turing.MultiTapeTM BipartitePerfectMatching

-- The empty graph has an empty certificate; padding is not a second solution.
example : searchRel [] [] := by
  unfold searchRel
  decide
example : ¬ searchRel [] [false] := by
  unfold searchRel
  decide

-- Missing entries are false. Two explicit certificates for the complete 2-by-2 table
-- represent its two matchings, while an isolated vertex has no accepted certificate.
example : searchRel [[true], [false, true]] [true, false, false, true] := by
  unfold searchRel
  decide
example : searchRel [[true, true], [true, true]] [false, true, true, false] := by
  unfold searchRel
  decide
example : ¬ searchRel [[false]] [true] := by
  unfold searchRel
  decide

example : searchCount searchRel [[true, true], [true, true]] = 2 := by
  rw [searchCount_searchRel, bipartitePerfectMatchingCount_eq_zeroOnePermanent,
    zeroOnePermanent_eq_card]
  decide

-- A caller obtains a certified searcher without reconstructing the edge-list/matrix bridge.
example : ∃ f : List (List Bool) → Option (List Bool),
    ComputableInPolyTime f encBoolTable (encSilentOption encBits) ∧
      (∃ w, f [[true], [false, true]] = some w ∧
        searchRel [[true], [false, true]] w) ∧ f [[false]] = none := by
  obtain ⟨_, f, hf, hsolve⟩ := searchRel_mem_FPSearch
  refine ⟨f, hf, ?_, ?_⟩
  · have hex : [[true], [false, true]] ∈ searchDomain searchRel :=
      ⟨[true, false, false, true], by unfold searchRel; decide⟩
    cases h : f [[true], [false, true]] with
    | none => exact (hsolve.notMem h hex).elim
    | some w => exact ⟨w, rfl, hsolve.rel h⟩
  · cases h : f [[false]] with
    | none => rfl
    | some w =>
      have hw := hsolve.rel h
      have hpos : 0 < acceptCount ZeroOnePermanent.verifier [[false]] (1 * 1) :=
        acceptCount_pos_iff.mpr ⟨w, hw⟩
      change 0 < acceptCount ZeroOnePermanent.verifier [[false]]
        (([[false]] : List (List Bool)).length * ([[false]] : List (List Bool)).length) at hpos
      rw [ZeroOnePermanent.acceptCount_verifier, zeroOnePermanent_eq_card] at hpos
      norm_num at hpos

-- The faithful 6.36(b) endpoint includes all three certificates for the same relation.
example : searchRel ∈ FNP encBoolTable ∧
    SharpPMetricComplete encBoolTable (searchCount searchRel) :=
  ⟨exercise_6_36b.1.1, exercise_6_36b.2.1⟩

-- Exercise 6.22(a): total domain is explicit, and completeness is metric.
example : ∃ R : List (List Bool) → List Bool → Prop, R ∈ FNP encBoolTable ∧
    searchDomain R = Set.univ ∧ SharpPMetricComplete encBoolTable (searchCount R) := by
  obtain ⟨R, hR, htotal, hcomplete⟩ := exists_mem_FPSearch_sharpPMetricComplete
  exact ⟨R, hR.1, isTotalSearch_iff_searchDomain_eq_univ.mp htotal, hcomplete⟩

-- Exercise 6.22(b) applies to arbitrary PC relations, not only complete counts.
example {α : Type} {enc : α ↪ List Bool} {R : α → List Bool → Prop} (hR : R ∈ FNP enc) :
    ∃ S : α → List Bool → Prop, S ∈ FPSearch enc ∧ IsTotalSearch S ∧
      ∀ a, searchCount S a = searchCount R a + 1 :=
  exists_mem_FPSearch_searchCount_add_one hR

end CslibFrontierTests.PermanentSearch

namespace CslibFrontierTests.PermanentThreeSAT

open Cslib.Complexity Cslib.Complexity.PermanentThreeSAT Cslib.Complexity.PermanentGadget Matrix
open Cslib.ForMathlib.Matrix (permOnList)

/-- The clause gadget passes one literal track with weight `12`. -/
example : permOnList gadget (keptRows {0}) (keptCols {0}) = 12 := by
  rw [gadget_minor]; decide

/-- Mismatched literal tracks cancel. -/
example : permOnList gadget (keptRows {0}) (keptCols {1}) = 0 := by
  rw [gadget_minor]; decide

/-- The gadget alone, with no track passing, has permanent `0`. -/
example : permOnList gadget (keptRows ∅) (keptCols ∅) = 0 := by
  rw [gadget_minor]; decide

/-- One variable and one clause `x₀`: nine vertices, permanent `12 · 1`. -/
example : (cnfToPermanentTable [[(0, true)]]).length = 9 := by decide

example : IntPermanent (cnfToPermanentTable [[(0, true)]]) = 12 := by
  rw [intPermanent_cnfToPermanentTable]; decide

/-- The contradictory formula `x₀ ∧ ¬x₀` has permanent `0`, with two clause gadgets. -/
example : IntPermanent (cnfToPermanentTable [[(0, true)], [(0, false)]]) = 0 := by
  rw [intPermanent_cnfToPermanentTable]; decide

/-- The track from the auxiliary vertex of `x₀` enters the first occurrence of `x₀`, and the
negative track, without occurrences, is a self-loop. -/
example : matrixEntry [[(0, true)]] 0 1 = 1 ∧ matrixEntry [[(0, true)]] 0 0 = 1 := by decide

/-- An empty clause or a clause of four literals is rejected to the zero matrix. -/
example : cnfToPermanentTable [[]] = [[0]] := by decide

example : cnfToPermanentTable [[(0, true), (1, true), (2, true), (3, true)]] = [[0]] := by decide

/-- Every entry of a concrete matrix lies in `{-1, 0, 1, 2, 3}`, even with a repeated literal. -/
example : ∀ row ∈ cnfToPermanentTable [[(0, true), (0, true), (1, false)]], ∀ x ∈ row,
    x ∈ ({-1, 0, 1, 2, 3} : Finset ℤ) :=
  mem_entries_cnfToPermanentTable _

end CslibFrontierTests.PermanentThreeSAT

namespace CslibFrontierTests.PermanentXorGadget

open Cslib.Complexity.XorGadget Finset Equiv

/-- The complete digraph with loops on three vertices, every edge of weight `1`. -/
private def ones : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun _ _ => 1

/-- Two of the six cycle covers of the complete digraph use exactly one of the edges `0 → 1`
and `1 → 2`: `(0 1)` and `(1 2)`. Replacing both edges by the gadget therefore gives a digraph
on seven vertices whose permanent is `4 · 2 = 8`. -/
example : (replace ones 0 1 1 2).permanent = 8 := by
  rw [permanent_replace ones (by decide)]
  simp only [ones, Matrix.of_apply, prod_const_one, sum_const, nsmul_eq_mul, mul_one]
  rw [show (univ.filter fun σ : Perm (Fin 3) => Xor (σ 0 = 1) (σ 1 = 2)).card = 2 by decide]
  rfl

/-- The cover `(0 1)` uses `0 → 1` but not `1 → 2`; its corresponding covers of the replaced
digraph weigh `4` in total. -/
example : ∑ π ∈ lift 0 1 1 2 (swap (0 : Fin 3) 1), ∏ z, replace ones 0 1 1 2 z (π z) = 4 := by
  rw [sum_lift ones (Or.inl ⟨by decide, by decide⟩)]
  simp [ones]

end CslibFrontierTests.PermanentXorGadget
