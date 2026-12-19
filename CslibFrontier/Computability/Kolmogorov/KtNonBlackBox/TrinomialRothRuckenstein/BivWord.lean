/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.TrinomialWord

/-!
# Word-level bivariate polynomials and Roth–Ruckenstein operations over `Cslib.TrinomialField`

Executable `encNat` word representations of bivariate polynomials over `Cslib.TrinomialField t`
together with their algebraic interpretation (`fieldOfWord`, `polyOfRowWord`, `polyOfBivWord`)
and word-level Roth–Ruckenstein operations (`stripXWord`, `shiftYWord`, `rrStepWord`,
`rrLevelsWord`, `rrRootsWord`).

## Main definitions

* `Cslib.Kolmogorov.KtNonBlackBox.maxRowLen`: maximum row length of a bivariate coefficient table.
* `Cslib.Kolmogorov.KtNonBlackBox.RowBounded`, `Cslib.Kolmogorov.KtNonBlackBox.BivBounded`:
  word-width invariants (`< 2 ^ (2 * r_tr)`).
* `Cslib.Kolmogorov.KtNonBlackBox.fieldOfWord`, `Cslib.Kolmogorov.KtNonBlackBox.polyOfRowWord`,
  `Cslib.Kolmogorov.KtNonBlackBox.polyOfBivWord`: algebraic lifts to `TrinomialField t`,
  `(TrinomialField t)[X]`, and `(TrinomialField t)[X][Y]`.
* `Cslib.Kolmogorov.KtNonBlackBox.rowIsZeroWord`, `Cslib.Kolmogorov.KtNonBlackBox.bivIsZeroWord`,
  `Cslib.Kolmogorov.KtNonBlackBox.evalZeroPolyWord`, `Cslib.Kolmogorov.KtNonBlackBox.xValWord`,
  `Cslib.Kolmogorov.KtNonBlackBox.stripXWord`: zero checks, `X = 0` specialization, and common
  `X`-power stripping.
* `Cslib.Kolmogorov.KtNonBlackBox.maskRowWord`, `Cslib.Kolmogorov.KtNonBlackBox.addRowWord`,
  `Cslib.Kolmogorov.KtNonBlackBox.scaleRowWord`, `Cslib.Kolmogorov.KtNonBlackBox.shiftYStepWord`,
  `Cslib.Kolmogorov.KtNonBlackBox.shiftYWord`: Horner implementation of `Y ↦ β + X * Y₁`.
* `Cslib.Kolmogorov.KtNonBlackBox.rrStepWord`, `Cslib.Kolmogorov.KtNonBlackBox.rrLevelsWord`,
  `Cslib.Kolmogorov.KtNonBlackBox.rrRootsWord`: breadth-first Roth–Ruckenstein word solver.

## Main results

* `Cslib.Kolmogorov.KtNonBlackBox.le_maxRowLen_of_mem`,
  `Cslib.Kolmogorov.KtNonBlackBox.maxRowLen_le`: row-length upper bound characterization for
  `maxRowLen`.
-/

@[expose] public section

namespace Cslib.Kolmogorov.KtNonBlackBox

open Cslib Cslib.Code.RothRuckenstein

/-- Maximum row length of a list of rows (`0` if empty). -/
def maxRowLen (Q : List (List ℕ)) : ℕ :=
  Q.foldl (fun m row => max m row.length) 0

private theorem maxRowLen_cons (r : List ℕ) (rs : List (List ℕ)) :
    maxRowLen (r :: rs) = max r.length (maxRowLen rs) := by
  simpa only [maxRowLen, List.foldl_cons, Nat.zero_max, Nat.max_zero] using
    (List.foldl_hom (max r.length) (l := rs) (init := 0)
      (fun a row => Nat.max_assoc r.length a row.length))

theorem le_maxRowLen_of_mem {Q : List (List ℕ)} {row : List ℕ} (h : row ∈ Q) :
    row.length ≤ maxRowLen Q := by
  induction Q with
  | nil => exact absurd h List.not_mem_nil
  | cons r rs ih =>
    rw [maxRowLen_cons]
    rcases List.mem_cons.mp h with rfl | hrs
    · exact le_max_left _ _
    · exact (ih hrs).trans (le_max_right _ _)

theorem maxRowLen_le {Q : List (List ℕ)} {W : ℕ} (h : ∀ row ∈ Q, row.length ≤ W) :
    maxRowLen Q ≤ W := by
  induction Q with
  | nil => exact Nat.zero_le W
  | cons r rs ih =>
    rw [maxRowLen_cons]
    exact max_le (h r List.mem_cons_self)
      (ih fun row hrow => h row (List.mem_cons_of_mem _ hrow))

/-- Every word in `row` fits strictly below `2 ^ (2 * r_tr)`. -/
def RowBounded (r_tr : ℕ) (row : List ℕ) : Prop :=
  ∀ v ∈ row, v < 2 ^ (2 * r_tr)

/-- Every row of `Q` satisfies `RowBounded r_tr`. -/
def BivBounded (r_tr : ℕ) (Q : List (List ℕ)) : Prop :=
  ∀ row ∈ Q, RowBounded r_tr row

/-- Field element in `TrinomialField t` represented by masked `v`. -/
noncomputable def fieldOfWord (t v : ℕ) : TrinomialField t :=
  (TrinomialField.equivFin t).symm
    ⟨v &&& (2 ^ (2 * 3 ^ t) - 1),
      Nat.and_two_pow_sub_one_eq_mod v (2 * 3 ^ t) ▸ Nat.mod_lt v (Nat.two_pow_pos _)⟩

/-- Univariate polynomial in `(TrinomialField t)[X]` from word coefficients. -/
noncomputable def polyOfRowWord (t : ℕ) (row : List ℕ) : Polynomial (TrinomialField t) :=
  polyOfCoeffs (row.map (fieldOfWord t))

/-- Bivariate polynomial in `(TrinomialField t)[X][Y]` from word coefficient rows. -/
noncomputable def polyOfBivWord (t : ℕ) (Q : List (List ℕ)) :
    Polynomial (Polynomial (TrinomialField t)) :=
  polyOfCoeffs (Q.map (polyOfRowWord t))

/-- Check whether every masked entry in a row is zero. -/
def rowIsZeroWord (r_tr : ℕ) (row : List ℕ) : Bool :=
  row.all fun v => (v &&& (2 ^ (2 * r_tr) - 1)) == 0

/-- Check whether every masked entry in a bivariate coefficient table is zero. -/
def bivIsZeroWord (r_tr : ℕ) (Q : List (List ℕ)) : Bool :=
  Q.all (rowIsZeroWord r_tr)

/-- Evaluate `Q(0, Y)` by taking the `X^0` entry of each row. -/
def evalZeroPolyWord (Q : List (List ℕ)) : List ℕ :=
  Q.map fun row => row.getD 0 0

/-- Largest common power `X^k` dividing every row of `Q` (`0` if all rows vanish). -/
def xValWord (r_tr : ℕ) (Q : List (List ℕ)) : ℕ :=
  let m := 2 ^ (2 * r_tr) - 1
  let W := maxRowLen Q
  ((List.range W).filter fun i =>
    decide (Q.any fun row => (row.getD i 0 &&& m) != 0)).headD 0

/-- Divide `Q(X, Y)` by `X^(xValWord r_tr Q)` (`[]` if `Q = 0`). -/
def stripXWord (r_tr : ℕ) (Q : List (List ℕ)) : List (List ℕ) :=
  if bivIsZeroWord r_tr Q then []
  else
    let k := xValWord r_tr Q
    Q.map fun row => row.drop k

/-- Mask every element of a row to `2 * r_tr` bits. -/
def maskRowWord (r_tr : ℕ) (row : List ℕ) : List ℕ :=
  row.map fun v => v &&& (2 ^ (2 * r_tr) - 1)

/-- Add two masked polynomial coefficient rows over `TrinomialField`. -/
def addRowWord (r_tr : ℕ) (u v : List ℕ) : List ℕ :=
  let m := 2 ^ (2 * r_tr) - 1
  (List.range (max u.length v.length)).map fun i =>
    gfAddWord (u.getD i 0 &&& m) (v.getD i 0 &&& m)

/-- Multiply a polynomial row by scalar `α : TrinomialField`. -/
def scaleRowWord (r_tr α : ℕ) (row : List ℕ) : List ℕ :=
  row.map fun v => trinomialMul r_tr α v

/-- Horner step for `shiftY`: computes `c(X) + (β + X * Y) * R(X, Y)`. -/
def shiftYStepWord (r_tr β : ℕ) (c : List ℕ) (R : List (List ℕ)) : List (List ℕ) :=
  addRowWord r_tr c (scaleRowWord r_tr β (R.getD 0 [])) ::
    (List.range R.length).map fun j =>
      addRowWord r_tr (scaleRowWord r_tr β (R.getD (j + 1) []))
        (0 :: maskRowWord r_tr (R.getD j []))

/-- Word implementation of `RothRuckenstein.shiftY`. -/
def shiftYWord (r_tr : ℕ) (Q : List (List ℕ)) (β : ℕ) : List (List ℕ) :=
  Q.reverse.foldl (fun R c => shiftYStepWord r_tr β c R) []

/-- Single breadth-first Roth–Ruckenstein expansion step at word level. -/
def rrStepWord (r_tr Qsize : ℕ)
    (L : List (List ℕ × List (List ℕ))) : List (List ℕ × List (List ℕ)) :=
  (List.range (L.length * Qsize)).foldl (fun acc idx =>
    let p := L.getD (idx / Qsize) ([], [])
    let mβ := (idx % Qsize) &&& (2 ^ (2 * r_tr) - 1)
    if evalPolyGFWord r_tr (evalZeroPolyWord p.2) mβ == 0 then
      acc ++ [(p.1 ++ [mβ], stripXWord r_tr (shiftYWord r_tr p.2 mβ))]
    else acc) []

/-- Iterated `k_rs`-step Roth–Ruckenstein frontier over word pairs `(pref, Q_s)`. -/
def rrLevelsWord (r_tr Qsize k_rs : ℕ) (Q : List (List ℕ)) :
    List (List ℕ × List (List ℕ)) :=
  (rrStepWord r_tr Qsize)^[k_rs]
    (if bivIsZeroWord r_tr Q then [] else [([], stripXWord r_tr Q)])

/-- Word-level Roth–Ruckenstein roots extracted at `Y = 0` after `k_rs` steps. -/
def rrRootsWord (r_tr Qsize k_rs : ℕ) (Q : List (List ℕ)) : List (List ℕ) :=
  ((rrLevelsWord r_tr Qsize k_rs Q).filter fun p =>
    rowIsZeroWord r_tr (p.2.getD 0 [])).map Prod.fst

end Cslib.Kolmogorov.KtNonBlackBox
