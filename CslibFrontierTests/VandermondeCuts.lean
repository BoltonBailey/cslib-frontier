/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeCuts.NoPorts

/-! Vandermonde cut tests: minor tables, the saving of one site, and a caller supplying the no-ports
sources. -/

public section

namespace CslibFrontierTests.VandermondeCuts

open Cslib Cslib.Circuits

-- A minor table vanishes off the middle layer.
example : (!![(1 : ℚ), 2]).minorTable (fun _ => false) = 0 :=
  Matrix.minorTable_of_card_ne _ (by decide)

-- On the middle layer it is the minor of the selected columns.
example : (!![(1 : ℚ), 2]).minorTable ![false, true] = 2 := by
  rw [Matrix.minorTable_eq_det _ ⟨⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩, by simp⟩
    (fun _ => rfl) (by decide)]
  simp only [Matrix.det_unique, Matrix.submatrix_apply, Matrix.of_apply]
  rfl

-- A site paired positively with its supplier saves transport.
example (t : ℝ) : Real.transportCost (supplyDistance (1 / 8) (1 / 2) 1) t ≤
    Real.softplus t - 1 / 8 * (1 / 2) * Real.softplusEntropy t +
      25 * (1 / 8) ^ 2 * 1 ^ 2 * Real.logisticEnvelope t :=
  transportCost_supplyDistance_le t (by norm_num) (by norm_num) le_rfl (by norm_num)

-- The no-ports sources give the cut bound for every list of cuts writing the Vandermonde tables.
example (K : Type) [Field K] (S : NoPortsSources K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in Filter.atTop, Even d → ∀ L : ℕ,
      VandermondeCutRepresentable K d (d ⌈/⌉ 3) (d - d ⌈/⌉ 3) L →
        c * √(d : ℝ) ≤ Real.log (2 * d) ^ (5 / 4 : ℝ) * Real.log (2 * L) :=
  (noPortsCutBound_of_noPortsSources S).2

end CslibFrontierTests.VandermondeCuts
