/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Arith.BulkOps
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ForneyDecoding
public import CslibFrontier.Foundations.Data.Fin.ZeroPad

/-!
# Syndrome computation for generalized Reed–Solomon codes

For step 1 of [Roth2006], Figure 6.2, p. 195, take `r = d - 1`, the received word
`w = y`, locators `loc = α` and column multipliers `v`. The syndrome formula holds for
arbitrary input vectors over any field, independently of the error bound. The first
coefficient sums the products `w i * v i`. For each new coefficient, multiply each previous
summand by its locator. This recurrence needs no precomputed parity-check matrix.

## Main definitions

* `Cslib.Query.grsSyndrome` computes the syndrome coefficients in increasing order.

## Main results

* `Cslib.Query.eval_grsSyndrome` identifies the result with the coefficients of the
  existing syndrome polynomial on the weighted word.
* `Cslib.Query.zeroPadNat_eval_grsSyndrome` lifts that equality to the zero-padded
  coefficient sequence consumed by key equation solvers.
* `Cslib.Query.cost_grsSyndrome` gives an original exact count of `n * r` additions and
  `n * r` multiplications for this recurrence. At `r = d - 1` this yields the step 1 bound
  on p. 196. The count covers arithmetic queries alone and makes no claim about machine
  running time or the circuit schedule in Figure 6.3.

## References

* [Roth2006], §6.6, pp. 195–196.
-/

public section

namespace Cslib.Query

open Cslib.ForMathlib.Fin (zeroPadNat zeroPadNat_of_lt zeroPadNat_of_not_lt)
open FieldQuery Code.BerlekampMasseyBCHForney

variable {F : Type} {n : ℕ}

/-- `grsSyndrome loc r v w` computes `r` syndrome coefficients for word `w`, column
multipliers `v` and locators `loc`. Each sum starts from zero. -/
def grsSyndrome [Zero F] (loc : Fin n → F) :
    (r : ℕ) → (Fin n → F) → (Fin n → F) → FreeM (FieldQuery F) (Fin r → F)
  | 0, _, _ => pure Fin.elim0
  | r + 1, v, w => do
    let terms ← FreeM.tabulate n fun i => doMul (w i) (v i)
    let s ← (List.ofFn terms).foldlM doAdd 0
    let rest ← grsSyndrome loc r loc terms
    return Fin.cons s rest

/-- With honest answers, coefficient `j` is the sum of `w i * v i * loc i ^ j`
over all coordinates, starting at exponent zero. -/
theorem eval_grsSyndrome [Field F] (loc : Fin n → F) (r : ℕ) (v w : Fin n → F) :
    (grsSyndrome loc r v w).eval honest =
      fun j => (bchSyndromePrefix loc 0 r (w * v)).coeff j.val := by
  induction r generalizing v w with
  | zero => exact funext fun j => j.elim0
  | succ r ih =>
    simp only [grsSyndrome, FreeM.eval_bind, FreeM.eval_tabulate, doMul, FreeM.eval_lift,
      honest, FreeM.eval_foldlM honest doAdd (fun a b : F => a + b)
        (fun _ _ => by simp [doAdd, honest]), ← List.sum_eq_foldl, List.sum_ofFn,
      ih, FreeM.eval_pure]
    funext j
    rw [bchSyndromePrefix_coeff _ _ _ _ j.isLt]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp [bchSyndromePrefix_coeff _ _ _ _ i.isLt, pow_succ', mul_assoc]

/-- For every oracle, each coefficient costs exactly `n` multiplications and `n` additions.
This includes formation of the weighted word whenever at least one coefficient is needed. -/
theorem cost_grsSyndrome [Zero F] (oracle : {ι : Type} → FieldQuery F ι → ι)
    (cAdd cMul cInv : ℕ) (loc : Fin n → F) (r : ℕ) (v w : Fin n → F) :
    (grsSyndrome loc r v w).cost oracle (weight cAdd cMul cInv) = n * r * (cAdd + cMul) := by
  induction r generalizing v w with
  | zero => simp [grsSyndrome]
  | succ r ih =>
    simp only [grsSyndrome, FreeM.cost_bind, FreeM.cost_tabulate, doMul, FreeM.cost_lift,
      weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      FreeM.cost_foldlM oracle (weight cAdd cMul cInv) doAdd cAdd (fun _ _ => rfl),
      List.length_ofFn, smul_eq_mul, ih, FreeM.cost_pure]
    ring

open Polynomial in
/-- Zero-padding the honestly evaluated syndrome vector supplies all coefficients of
`bchSyndromePrefix loc 0 r (w * v)` to a key equation solver. -/
theorem zeroPadNat_eval_grsSyndrome [Field F] (loc : Fin n → F) (r : ℕ)
    (v w : Fin n → F) :
    zeroPadNat ((grsSyndrome loc r v w).eval honest) =
      (bchSyndromePrefix loc 0 r (w * v)).coeff := by
  funext i
  rw [eval_grsSyndrome]
  by_cases h : i < r
  · exact zeroPadNat_of_lt _ h
  · rw [zeroPadNat_of_not_lt _ h]
    exact ((degree_lt_iff_coeff_zero _ _).mp (bchSyndromePrefix_degree_lt _ _ _ _) i
      (le_of_not_gt h)).symm

/-- Unit-cost query count for the syndrome computation. -/
theorem countQueries_grsSyndrome [Zero F] (oracle : {ι : Type} → FieldQuery F ι → ι)
    (loc : Fin n → F) (r : ℕ) (v w : Fin n → F) :
    (grsSyndrome loc r v w).countQueries oracle = n * r * 2 := by
  have h : (fun {ι : Type} (_ : FieldQuery F ι) => (1 : ℕ)) = @weight F 1 1 1 := by
    funext ι q
    cases q <;> rfl
  rw [FreeM.countQueries_eq_cost_one, h, cost_grsSyndrome]

end Cslib.Query
