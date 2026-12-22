/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshConversion
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SliceFieldLists
public import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Keys of a refresh port table

For a fixed selector, the key concatenates the incident supply words and
then the demand words at the tie ends. `getD_portKey` proves that looking
up this key in the row built with `decodePortKey` returns the entry for
the original port parameter.
-/

public section

namespace Cslib.RotationMap.RefreshTable

open Circuits.Frontier.PortRefresh Circuits.Frontier.SixPartyLayout
open Circuits.Frontier.ShrinkPacking.Recipe PartyTensor

variable {V D : Type} {K : Type*}
  {G : RotationMap V D} {base : RefreshTie V → ℕ} (S : RefreshTable G base K)
  {v : V} {m n : ℕ}

/-- An endpoint of a dense tie at the chosen port, distinguishing the ends of a loop. -/
abbrev TieEnd (v : V) :=
  (e : RefreshTie V) × {l : Fin 2 // ![tieSrc e, tieDst e] l = v}

/-- Serialize the chosen tie ends in order. Repeated and omitted ends are allowed. -/
@[expose] def demandBits (ties : Fin n → TieEnd v) (o : WireEnds tieSrc tieDst base v) :
    List Bool :=
  (List.ofFn fun q => List.ofFn (o (ties q).1 (ties q).2)).flatten

variable (inc : Fin m ≃ G.PortArcs v) (ties : Fin n ≃ TieEnd v) (sel : Fin S.count)

/-- Width of the concatenated supply and demand key of one selector row. -/
@[expose] def portKeyWidth : ℕ :=
  (∑ k, S.width sel (inc k).val) + ∑ q, base (ties q).1

/-- Decode the little-endian row index by splitting the key and undoing the two orders. -/
def decodePortKey (t : Fin (2 ^ S.portKeyWidth inc ties sel)) : S.PortParameter :=
  let w := (Fin.appendEquiv _ _).symm
    ((BitString.equivFin (S.portKeyWidth inc ties sel)).symm t)
  ⟨sel, v,
    fun e l => Equiv.piCongrLeft (fun s : TieEnd v => BitString (base s.1)) ties
      (sliceFields (fun q => base (ties q).1) w.2) ⟨e, l⟩,
    Equiv.piCongrLeft (fun e : G.PortArcs v => BitString (S.width sel e.val)) inc
      (sliceFields (fun k => S.width sel (inc k).val) w.1)⟩

/-- A row tabulated by the decoder recovers the label at the actual list key. -/
theorem getD_portKey {α : Type*} (label : S.PortParameter → α) (fallback : α)
    (src : (e : G.PortArcs v) → BitString (S.width sel e.val))
    (o : WireEnds tieSrc tieDst base v) :
    (List.ofFn fun i => label (S.decodePortKey inc ties sel i)).getD
      (BitString.lsbValue ((List.ofFn fun k => List.ofFn (src (inc k))).flatten ++
        demandBits ties o)) fallback =
      label ⟨sel, v, o, src⟩ := by
  let supply := fun e : G.PortArcs v => BitString (S.width sel e.val)
  let demand := fun s : TieEnd v => BitString (base s.1)
  let key : BitString (S.portKeyWidth inc ties sel) :=
    Fin.appendEquiv _ _
      ((sliceFields (fun k => S.width sel (inc k).val)).symm
         ((Equiv.piCongrLeft supply inc).symm src),
       (sliceFields (fun q => base (ties q).1)).symm
         ((Equiv.piCongrLeft demand ties).symm fun s => o s.1 s.2))
  have hkey : List.ofFn key = (List.ofFn fun k => List.ofFn (src (inc k))).flatten ++
      demandBits ties o := by
    change List.ofFn (Fin.append _ _) = _
    rw [demandBits, List.ofFn_fin_append, ofFn_sliceFields_symm, ofFn_sliceFields_symm]
    simp only [Equiv.piCongrLeft_symm_apply]
  rw [← hkey, BitString.lsbValue_ofFn, List.getD_ofFn, decodePortKey, Equiv.symm_apply_apply]
  simp only [key, demand, supply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

end Cslib.RotationMap.RefreshTable
