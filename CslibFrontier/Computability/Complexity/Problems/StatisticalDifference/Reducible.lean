/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.PolyTime
import Mathlib.Tactic.NormNum

/-!
# Problems polynomial-time reducible to Statistical Difference

This module defines the classes of promise problems (`PromiseReducibleToSD`) and languages
(`ReducibleToSD`) that polynomial-time many-one reduce to `StatisticalDifference (2 / 3) (1 / 3)`.
The language class uses the total promise with the language as its yes-set and the complement as
its no-set.

These classes are the polynomial-time downward closure of Statistical Difference, not the
interactive statistical zero-knowledge classes `PromiseSZK` and `SZK` defined via interactive
proof systems and PPT simulators. The interactive definition and the completeness equivalence of
[SahaiVadhan2003, Theorem 3.1 and Corollary 4.3] remain open under
[#3205](https://github.com/cslib-community/cslib-frontier/issues/3205).

We use the library's closed thresholds, `2 / 3` for yes and `1 / 3` for no. Polynomial-time
polarization (`StatisticalDifference.polyTimeReducible`) shows that any constant thresholds
`0 < lo < hi ^ 2` with `0 ≤ hi < 1` yield the same class
(`mem_PromiseReducibleToSD_iff_polyTimeReducible`), and closure under promise reductions is given
by `mem_PromiseReducibleToSD_of_polyTimeReducible`. Polarizing to a strictly larger yes threshold
and strictly smaller no threshold also recovers the strict inequalities in
[SahaiVadhan2003, §3.1].

## Main definitions

* `Cslib.Complexity.PromiseReducibleToSD`: promise problems polynomial-time reducible to
  `StatisticalDifference (2 / 3) (1 / 3)`.
* `Cslib.Complexity.ReducibleToSD`: languages whose total promise belongs to
  `PromiseReducibleToSD`.

## Main results

* `Cslib.Complexity.mem_PromiseReducibleToSD_iff_polyTimeReducible`: equivalence across constant
  thresholds with a quadratic gap.

## References

* [A. Sahai, S. Vadhan, *A complete problem for statistical zero knowledge*][SahaiVadhan2003]
-/

public section

namespace Cslib.Complexity

/-- Promise problems polynomial-time many-one reducible to `StatisticalDifference (2 / 3) (1 / 3)`.

The reduction maps yes- and no-instances into the respective sides of the target promise. This is
the downward closure of Statistical Difference under promise reductions, not interactive
`PromiseSZK`; the interactive definition and the Sahai–Vadhan completeness equivalence
([SahaiVadhan2003, Theorem 3.1 and Corollary 4.3]) remain open under
[#3205](https://github.com/cslib-community/cslib-frontier/issues/3205). -/
@[expose] def PromiseReducibleToSD {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {X | PromiseProblem.PolyTimeReducible enc encSDInstance X
    (StatisticalDifference (2 / 3) (1 / 3))}

/-- A language belongs to `ReducibleToSD` when its total promise belongs to `PromiseReducibleToSD`,
i.e., reduces in polynomial time to `StatisticalDifference (2 / 3) (1 / 3)`.

This is not interactive `SZK`, which remains open under
[#3205](https://github.com/cslib-community/cslib-frontier/issues/3205). -/
@[expose] def ReducibleToSD {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | PromiseProblem.ofSet A ∈ PromiseReducibleToSD enc}

variable {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
  {X : PromiseProblem α} {Y : PromiseProblem β}

/-- `PromiseReducibleToSD` is closed under polynomial-time many-one reductions. -/
theorem mem_PromiseReducibleToSD_of_polyTimeReducible
    (hXY : PromiseProblem.PolyTimeReducible encA encB X Y)
    (hY : Y ∈ PromiseReducibleToSD encB) : X ∈ PromiseReducibleToSD encA :=
  hXY.trans hY

/-- Any fixed internal thresholds with a quadratic gap (`0 < lo < hi ^ 2`, `0 ≤ hi < 1`) give the
same class `PromiseReducibleToSD`, by polynomial-time polarization. -/
theorem mem_PromiseReducibleToSD_iff_polyTimeReducible {hi lo : ℝ}
    (hlo : 0 < lo) (hgap : lo < hi ^ 2) (hhi : 0 ≤ hi) (hhi1 : hi < 1) :
    X ∈ PromiseReducibleToSD encA ↔
      PromiseProblem.PolyTimeReducible encA encSDInstance X (StatisticalDifference hi lo) := by
  have hlohi : lo < hi := hgap.trans_le (pow_le_of_le_one hhi hhi1.le two_ne_zero)
  constructor
  · intro hX
    exact PromiseProblem.PolyTimeReducible.trans hX
      (StatisticalDifference.polyTimeReducible (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hlo hlohi hhi1)
  · intro hX
    exact hX.trans (StatisticalDifference.polyTimeReducible hlo.le hgap hhi hhi1.le
      (by norm_num) (by norm_num) (by norm_num))

end Cslib.Complexity
