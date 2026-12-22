/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshNetworkFields
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedContraction

/-!
# The prepared word at each end of a refresh tie

At its source, a tie reads an old half-field. At its destination it reads a
segment of a bundled word, with the inverse arrival permutation for incoming
wires. Packaging the width and the bits makes all four cases comparable.
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan

open ShrinkPacking SixPartyLayout

variable {X : Type*} {n : ℕ} (P : BundlePlan X n) (v : X × Fin n) (h : P.Half v)
  (out : BitString (∑ j, P.width v j)) (inc : BitString (∑ j, P.width (P.base.symm v) j))

/-- A tie end at its source reads an old half-field, at its destination a segment of an
external bundle. -/
theorem localEnds_word (t : Fin 2) (j k : Fin n)
    (l : {l : Fin 2 // ![tieSrc (t, j, k), tieDst (t, j, k)] l = v.2}) :
    (⟨_, P.localEnds v h out inc (t, j, k) l⟩ : PreparedWord) =
      if l.val = 0 then (if t = 0 then ⟨_, h.1 k⟩ else ⟨_, h.2 k⟩)
      else if t = 0 then ⟨_, sliceFields (P.width v) out j⟩
      else ⟨_, destinationSegment (P.arrival (P.base.symm v)) (P.width (P.base.symm v))
        inc j⟩ := by
  obtain ⟨l, hl⟩ := l
  fin_cases l <;> fin_cases t
  · change j = v.2 at hl
    subst hl
    rfl
  · change j = v.2 at hl
    subst hl
    simp only [blockWidth, localEnds, Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero,
      ↓reduceDIte, ↓reduceIte, Sigma.mk.injEq, true_and]
    erw [eq_mpr_eq_cast]
    exact cast_heq _ _
  · change k = v.2 at hl
    subst hl
    rfl
  · change k = v.2 at hl
    subst hl
    simp only [blockWidth, localEnds, Fin.isValue, Fin.mk_one, one_ne_zero,
      ↓reduceDIte, ↓reduceIte, Sigma.mk.injEq, Prod.mk.eta, true_and]
    erw [eq_mpr_eq_cast]
    exact cast_heq _ _

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan
