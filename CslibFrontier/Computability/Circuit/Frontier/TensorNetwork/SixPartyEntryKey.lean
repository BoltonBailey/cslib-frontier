/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SliceFieldLists
public import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Numerical keys of six-party selector rows

`decodeEntryKey` splits a row index into its incident supply words and its
single demand word. The lookup theorem `getD_entryKey` identifies the label
at the little-endian key used by a recipe.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

open ShrinkPacking.Recipe

variable {n m : ℕ} (width : Fin n → Supply → ℕ) (target : Demand → ℕ)
  {p : Party} (inc : Fin m ≃ Incident p) (sel : Fin n)

/-- The incident supply slices followed by the party's demand slice. -/
@[expose] def entryKeyWidth : ℕ :=
  (∑ i, width sel (inc i).val) + targetWidth target p

/-- Recover the entry coordinates in the given incident order. -/
def decodeEntryKey (t : Fin (2 ^ entryKeyWidth width target inc sel)) : EntryIndex width target :=
  let w := (Fin.appendEquiv _ _).symm
    ((BitString.equivFin (entryKeyWidth width target inc sel)).symm t)
  ⟨sel, p, Equiv.piCongrLeft (fun e : Incident p => BitString (width sel e.val)) inc
    (sliceFields (fun i => width sel (inc i).val) w.1), w.2⟩

/-- Tabulating any entry label by numerical key gives the original label on lookup. -/
theorem getD_entryKey {α : Type*} (label : EntryIndex width target → α) (fallback : α)
    (src : SourceFields (width sel) p) (o : BitString (targetWidth target p)) :
    (List.ofFn fun i => label (decodeEntryKey width target inc sel i)).getD
      (BitString.lsbValue ((List.ofFn fun i => List.ofFn (src (inc i))).flatten ++
        List.ofFn o)) fallback = label ⟨sel, p, src, o⟩ := by
  let supply := fun e : Incident p => BitString (width sel e.val)
  let key : BitString (entryKeyWidth width target inc sel) :=
    Fin.appendEquiv _ _
      ((sliceFields (fun i => width sel (inc i).val)).symm
        ((Equiv.piCongrLeft supply inc).symm src), o)
  have hkey : List.ofFn key =
      (List.ofFn fun i => List.ofFn (src (inc i))).flatten ++ List.ofFn o := by
    change List.ofFn (Fin.append _ _) = _
    rw [List.ofFn_fin_append, ofFn_sliceFields_symm]
    simp only [Equiv.piCongrLeft_symm_apply]
  rw [← hkey, BitString.lsbValue_ofFn, List.getD_ofFn, decodeEntryKey, Equiv.symm_apply_apply]
  simp only [key, supply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

end Cslib.Circuits.Frontier.SixPartyLayout
