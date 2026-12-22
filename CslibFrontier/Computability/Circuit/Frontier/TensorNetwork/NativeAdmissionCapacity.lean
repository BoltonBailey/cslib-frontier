/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshTableAdmission
public import CslibFrontier.Computability.WordRAM.LayoutColumns
import Mathlib.Tactic.FinCases

/-!
# Word bounds for refresh admission

## Main definitions

* `capacityWords` lists the seven quantities that must fit in a machine word.

## Main results

* `capacity_iff` gives an exact test, including at the largest possible grid index.
* `capacityColumns` computes all seven quantities from the copy count,
  two addresses and the incoming width bound in any subsemiring.
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeTableAdmission

open WordRAM LayoutExpression

/-- The last two entries include the signed rate contribution on the
appropriate side of the energy comparison. The grid index runs through `B`. -/
@[expose] def capacityWords (n edges degree B s C u oldBase rawBase W maxBound : ℕ)
    (rate : ℚ) : Fin 7 → ℕ :=
  let ties := 2 * (n * n)
  let stride := n * edges
  let width := u * s + u * maxBound
  let old := ties * W ^ 2
  let raw := stride * width ^ 2
  ![oldBase + ties, rawBase + stride, B, width, old,
    degree * rate.den * raw + n * (-rate.num).toNat * old,
    n * rate.num.toNat * old + n * rate.den * C]

/-- Checking the maximum grid index avoids requiring the number of
grid choices itself to be representable. -/
theorem capacity_iff {w n edges degree B s C u oldBase rawBase W maxBound : ℕ} {rate : ℚ} :
    Capacity w n edges degree B s C u oldBase rawBase W maxBound rate ↔
      ∀ i, Fits w (capacityWords n edges degree B s C u oldBase rawBase W maxBound rate i) := by
  constructor
  · rintro ⟨a, b, c, d, e, f, g⟩ i
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
    · exact f
    · exact g
  · exact fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩

/-- For fixed table parameters the bounds use only sums and products
of the four varying quantities. -/
theorem capacityColumns {α : Type*} {A : Subsemiring (α → ℕ)}
    (n edges degree B s C maxBound : ℕ) (rate : ℚ)
    {u oldBase rawBase W : α → ℕ} (copies : Word A u)
    (old : Word A oldBase) (raw : Word A rawBase) (limit : Word A W) :
    Columns A fun x => capacityWords n edges degree B s C (u x) (oldBase x) (rawBase x)
      (W x) maxBound rate := by
  have width := (copies.mul (Word.literal s)).add (copies.mul (Word.literal maxBound))
  have previous := (Word.literal (2 * (n * n))).mul (limit.mul limit)
  have fresh := (Word.literal (n * edges)).mul (width.mul width)
  simp only [capacityWords, pow_two]
  repeat' first
    | assumption
    | apply Word.literal
    | apply Columns.constant
    | apply Columns.cons
    | apply Word.add
    | apply Word.mul

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeTableAdmission
