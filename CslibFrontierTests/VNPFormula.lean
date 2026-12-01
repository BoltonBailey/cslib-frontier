/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module

import CslibFrontier.Computability.Circuit.Arithmetic.VNPFormula.Comb
import CslibFrontier.Computability.Circuit.Arithmetic.VNPFormula.Slice

set_option linter.privateModule false

open Cslib.Circuits Cslib.Circuits.Arithmetic

/-! Ordinary-import degree-two client connecting `progHomog_eq_bilinear` and
`sum_sliceCfg_eq_homog`. -/

/-- For any arithmetic program `p` and wire `w`, applying `sum_sliceCfg_eq_homog` to the bilinear
recurrence `progHomog_eq_bilinear` over the two-leaf interval `[0, 1]` recovers the degree-2
homogeneous component `progHomog p w 2`. -/
example {K : Type*} [CommRing K] {N s : ℕ}
    (p : Program (arithSignature K) N s) (w : Wire N s) :
    letI : Nonempty (Wire N s) := ⟨w⟩
    (∑ c : SliceCfg (Wire N s) 0 1, c.weight (progHomog p) (progBeta p) w) =
      progHomog p w 2 := by
  let : Nonempty (Wire N s) := ⟨w⟩
  exact sum_sliceCfg_eq_homog (K := K) (P := MvPolynomial (Fin N) K)
    (progHomog p) (progBeta p)
    (fun w' {d} hd => by
      simpa only [MvPolynomial.algebraMap_eq] using progHomog_eq_bilinear p w' hd)
    (by omega) w
