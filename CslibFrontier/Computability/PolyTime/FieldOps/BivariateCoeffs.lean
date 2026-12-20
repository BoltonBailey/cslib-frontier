/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Data.List.GetD

/-!
# Shared row-major bivariate polynomial decoding from coefficient tables

Provides `Cslib.FieldOps.bivariateOfCoeffs` and its lightweight `[Semiring R]` coefficient and
degree lemmas so polynomial-time `FieldOps` modules (such as bivariate interpolation and
Roth–Ruckenstein root-finding) can share one bivariate coefficient-table decoder without importing
Guruswami–Sudan coding theory.

## Main definitions

* `Cslib.FieldOps.bivariateOfCoeffs`: decodes a row-major `Y`-then-`X` table `List (List α)` into
  `R[X][Y]` via `Polynomial.ofCoeffList` and `toRing : α → R`.

## Main results

* `Cslib.FieldOps.coeff_bivariateOfCoeffs`, `Cslib.FieldOps.coeff_coeff_bivariateOfCoeffs`:
  single-variable and double-coefficient extraction from `bivariateOfCoeffs` over `[Semiring R]`.
* `Cslib.FieldOps.natDegree_bivariateOfCoeffs_le`: `Y`-degree bound `≤ coeffs.length - 1`.
-/

public section

namespace Cslib.FieldOps

open Polynomial
open scoped Polynomial.Bivariate

/-- Bivariate polynomial in `R[X][Y]` decoded from a row-major `Y`-then-`X` list of
coefficient lists (`coeffs[b][a]` is the coefficient of `X ^ a * Y ^ b`). -/
@[expose] noncomputable def bivariateOfCoeffs {α : Type} {R : Type*} [Semiring R]
    (toRing : α → R) (coeffs : List (List α)) : R[X][Y] :=
  ofCoeffList (coeffs.map fun row => ofCoeffList (row.map toRing))

/-- Every `Y`-slice of `bivariateOfCoeffs` decodes via `ofCoeffList`. -/
theorem coeff_bivariateOfCoeffs {α : Type} {R : Type*} [Semiring R] (toRing : α → R)
    (coeffs : List (List α)) (b : ℕ) :
    (bivariateOfCoeffs toRing coeffs).coeff b = ofCoeffList ((coeffs.getD b []).map toRing) := by
  rw [bivariateOfCoeffs, coeff_ofCoeffList]
  simpa only [List.map_nil, ofCoeffList_nil] using
    List.getD_map coeffs [] fun row => ofCoeffList (row.map toRing)

/-- Double `(Y, X)` coefficient lookup in `bivariateOfCoeffs` over `[Semiring R]`, using any
representative `z0 : α` with `toRing z0 = 0` for out-of-range lookups. -/
theorem coeff_coeff_bivariateOfCoeffs {α : Type} {R : Type*} [Semiring R]
    (toRing : α → R) (z0 : α) (h0 : toRing z0 = 0) (coeffs : List (List α)) (a b : ℕ) :
    ((bivariateOfCoeffs toRing coeffs).coeff b).coeff a =
      toRing ((coeffs.getD b []).getD a z0) := by
  rw [coeff_bivariateOfCoeffs, coeff_ofCoeffList, ← h0, List.getD_map]

/-- `Y`-degree bound on `bivariateOfCoeffs`. -/
theorem natDegree_bivariateOfCoeffs_le {α : Type} {R : Type*} [Semiring R] (toRing : α → R)
    (coeffs : List (List α)) :
    (bivariateOfCoeffs toRing coeffs).natDegree ≤ coeffs.length - 1 := by
  simpa only [bivariateOfCoeffs, List.length_map] using
    natDegree_ofCoeffList_le (coeffs.map fun r => ofCoeffList (r.map toRing))

end Cslib.FieldOps
