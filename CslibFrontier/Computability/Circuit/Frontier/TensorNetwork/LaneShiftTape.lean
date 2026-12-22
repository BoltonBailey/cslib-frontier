/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkGuessTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRows
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftHistory

/-!
# Translating the rows of a shrinking tape

`rowsPerm` acts on the indices of the whole tape. At each step
`rowsPerm_castAdd` gives the current row translation and
`rowsPerm_natAdd` gives the action on the suffix.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry ShrinkVertexStep

/-- Translate the rows of each stage by extending the terminal lane through
the remaining stages. The permutation is independent of the row contents. -/
def rowsPerm (port suffix : ℕ) :
    (js : List ℕ) → (n : ℕ) → BitString (port + suffix) →
      Equiv.Perm (Fin (guessRows port suffix js n))
  | [], _, _ => Equiv.refl _
  | j :: js, n, s =>
    let first := rowShift n j (laneBits port suffix js) (3 * quarter (2 ^ j))
      (historyLaneEmbed port suffix js s)
    let rest := rowsPerm port suffix js (n * 2 ^ tagBits (2 ^ j)) s
    (finSumFinEquiv.symm.trans (Equiv.sumCongr first rest)).trans finSumFinEquiv

/-- The prefix moves by the row permutation of the first shrinking stage. -/
theorem rowsPerm_castAdd (port suffix j : ℕ) (js : List ℕ) (n : ℕ) (s : BitString (port + suffix))
    (i : Fin (bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j)))) :
    rowsPerm port suffix (j :: js) n s (Fin.castAdd _ i) =
      Fin.castAdd _ (rowShift n j (laneBits port suffix js)
        (3 * quarter (2 ^ j)) (historyLaneEmbed port suffix js s) i) := by
  erw [rowsPerm, Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- The suffix moves independently of the rows of the first stage. -/
theorem rowsPerm_natAdd (port suffix j : ℕ) (js : List ℕ) (n : ℕ) (s : BitString (port + suffix))
    (i : Fin (guessRows port suffix js (n * 2 ^ tagBits (2 ^ j)))) :
    rowsPerm port suffix (j :: js) n s (Fin.natAdd _ i) =
      Fin.natAdd _ (rowsPerm port suffix js (n * 2 ^ tagBits (2 ^ j)) s i) := by
  erw [rowsPerm, Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- Translating twice by the same binary lane restores every row index. -/
theorem rowsPerm_involutive (port suffix : ℕ) (js : List ℕ) (n : ℕ)
    (s : BitString (port + suffix)) : Function.Involutive (rowsPerm port suffix js n s) := by
  induction js generalizing n with
  | nil => exact fun _ => rfl
  | cons j js ih =>
    intro i
    refine Fin.addCases (m := bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j)))
      (n := guessRows port suffix js (n * 2 ^ tagBits (2 ^ j))) ?_ ?_ i
    · intro k
      rw [rowsPerm_castAdd, rowsPerm_castAdd, rowShift_involutive]
    · intro k
      rw [rowsPerm_natAdd, rowsPerm_natAdd, ih]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
