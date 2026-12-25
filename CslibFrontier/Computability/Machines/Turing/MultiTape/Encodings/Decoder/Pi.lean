/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-!
# Total decoding for fixed finite tables

`Turing.MultiTapeTM.Decoder.pi` and `Turing.MultiTapeTM.Decoder.finFn` split a word into its
framed entries with `frames` and decode each fixed index slot with the supplied entry decoder,
defaulting missing frames to `[]` so decoding is total even on malformed words.

## Main definitions

* `Turing.MultiTapeTM.Decoder.pi`: total decoding for `encPi`.
* `Turing.MultiTapeTM.Decoder.finFn`: computable total decoding for `encFinFn`.
-/

public section

namespace Turing.MultiTapeTM.Decoder

/-- Decode a fixed finite table encoded with `encPi` by splitting the word into framed entries
and decoding each index's frame with `D`, defaulting missing frames to `[]`. -/
noncomputable def pi {Index Value : Type} [Fintype Index] {enc : Value ↪ List Bool}
    (D : Decoder enc) : Decoder (encPi (Index := Index) enc) where
  decode w i := D.decode ((frames w).getD (Fintype.equivFin Index i).val [])
  decode_enc f := by
    funext i
    rw [encPi_apply, frames_encList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_ofFn]
    simp only [(Fintype.equivFin Index i).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply,
      Option.map_some, Option.getD_some, D.decode_enc]
  computable := by
    refine (ComputableInPolyTime.pi fun i => D.computableInPolyTime.comp
      ((ComputableInPolyTime.listGetD (encA := encBits) []).comp
        (computableInPolyTime_frames.prod
          (ComputableInPolyTime.const (Fintype.equivFin Index i).val)))).exists_degree

/-- Decode a canonical-order `Fin count` table encoded with `encFinFn count enc` by splitting the
word into framed entries and decoding each index's frame with `D`, defaulting missing frames to
`[]`. -/
def finFn (count : ℕ) {Value : Type} {enc : Value ↪ List Bool} (D : Decoder enc) :
    Decoder (encFinFn count enc) where
  decode w i := D.decode ((frames w).getD i.val [])
  decode_enc f := by
    funext i
    rw [encFinFn_apply, frames_encList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_ofFn]
    simp only [i.isLt, ↓reduceDIte, Option.map_some, Option.getD_some, D.decode_enc]
  computable := by
    refine (ComputableInPolyTime.finFn fun i => D.computableInPolyTime.comp
      ((ComputableInPolyTime.listGetD (encA := encBits) []).comp
        (computableInPolyTime_frames.prod (ComputableInPolyTime.const i.val)))).exists_degree

end Turing.MultiTapeTM.Decoder
