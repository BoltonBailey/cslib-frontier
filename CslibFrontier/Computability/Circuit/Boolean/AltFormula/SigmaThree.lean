/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Logics.Propositional.SigmaThree

/-!
# Bridging `Σ₃^k` / `Π₃^k` formulas with depth-three alternating formulas

A depth-three alternating formula `Fs : AltFormula n 3` is definitionally a list of `CNF (Fin n)`
(or `DNF (Fin n)`) formulas. This module characterizes `Cslib.Logic.PL.IsSigmaThree` and
`Cslib.Logic.PL.IsPiThree` directly in terms of `AltFormula.bottomFanIn` and `AltFormula.eval`
(`AltFormula.isSigmaThree_iff`, `AltFormula.isPiThree_iff`), and transports lower bounds on
`Cslib.Logic.PL.sigmaThreeSize` and `Cslib.Logic.PL.piThreeSize` directly into gate-count lower
bounds on `AltFormula.size` (`AltFormula.sigmaThreeSize_le_size`, `AltFormula.piThreeSize_le_size`).

## Main results

* `Cslib.Circuits.Boolean.AltFormula.isSigmaThree_iff`,
  `Cslib.Circuits.Boolean.AltFormula.isPiThree_iff`: equivalence between `Σ₃^k` / `Π₃^k` formulas
  and depth-three alternating formulas of bottom fan-in at most `k`.
* `Cslib.Circuits.Boolean.AltFormula.sigmaThreeSize_le_size`,
  `Cslib.Circuits.Boolean.AltFormula.piThreeSize_le_size`: size-metric transport from
  `sigmaThreeSize` / `piThreeSize` (in `ℕ∞`) to `AltFormula.size`.
-/

public section

namespace Cslib.Circuits.Boolean.AltFormula

open Cslib.Logic.PL

variable {n : ℕ}

/-- A depth-three alternating formula `Fs : AltFormula n 3` is a `Σ₃^k` formula for `f` iff its
bottom fan-in is at most `k` and it computes `f` with disjunction at the root. -/
theorem isSigmaThree_iff {k : ℕ} {f : BitString n → Bool} {Fs : AltFormula n 3} :
    IsSigmaThree k f Fs ↔ Fs.bottomFanIn ≤ k ∧ ∀ x, f x = eval .or Fs x := by
  rw [IsSigmaThree, bottomFanIn_three_le_iff]
  rfl

/-- A depth-three alternating formula `Gs : AltFormula n 3` is a `Π₃^k` formula for `f` iff its
bottom fan-in is at most `k` and it computes `f` with conjunction at the root. -/
theorem isPiThree_iff {k : ℕ} {f : BitString n → Bool} {Gs : AltFormula n 3} :
    IsPiThree k f Gs ↔ Gs.bottomFanIn ≤ k ∧ ∀ x, f x = eval .and Gs x := by
  rw [IsPiThree, bottomFanIn_three_le_iff]
  rfl

/-- Every depth-three alternating formula with disjunction at the root and bottom fan-in at most `k`
computing `f` has gate count at least `sigmaThreeSize k f`. -/
theorem sigmaThreeSize_le_size {k : ℕ} {f : BitString n → Bool} (Fs : AltFormula n 3)
    (hb : Fs.bottomFanIn ≤ k) (he : ∀ x, f x = eval .or Fs x) :
    sigmaThreeSize k f ≤ size Fs :=
  (sigmaThreeSize_le_length (isSigmaThree_iff.mpr ⟨hb, he⟩)).trans
    (Nat.cast_le.mpr (length_lt_size Fs).le)

/-- Every depth-three alternating formula with conjunction at the root and bottom fan-in at most `k`
computing `f` has gate count at least `piThreeSize k f`. -/
theorem piThreeSize_le_size {k : ℕ} {f : BitString n → Bool} (Gs : AltFormula n 3)
    (hb : Gs.bottomFanIn ≤ k) (he : ∀ x, f x = eval .and Gs x) :
    piThreeSize k f ≤ size Gs := by
  rw [piThreeSize_eq_sigmaThreeSize_not]
  have hFs := (isPiThree_iff_isSigmaThree_map_negate Gs).mp (isPiThree_iff.mpr ⟨hb, he⟩)
  exact ((sigmaThreeSize_le_length hFs).trans_eq (by simp)).trans
    (Nat.cast_le.mpr (length_lt_size Gs).le)

end Cslib.Circuits.Boolean.AltFormula
