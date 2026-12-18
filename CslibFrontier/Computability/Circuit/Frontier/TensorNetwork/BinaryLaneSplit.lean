/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkBundleFibers
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.ZModSpace

/-!
# Splitting a flat binary lane into the coordinates of a shrinking step

A lane is a bit string, and each wire translates it by XOR with a fixed displacement. A
shrinking step reads the lane in four consecutive segments: a color mask, a slot number, a tag
over `ZMod 2` and the remaining lane. A degree refresh reads only the first segment, as a port
number. This file defines both readings. Read in segments, translating the whole lane on each
base arc is the old dart route `oldDartRoute`, which translates each segment separately.

## Main definitions

* `portSplit`: a lane of `j + r` bits as a number in `Fin (2 ^ j)` and the remaining `r` bits.
* `numberedTranslation`: XOR translation of `j`-bit words, acting on their numbers in
  `Fin (2 ^ j)`.
* `split`: a lane as a color mask, a slot number, a tag in `Fin k → ZMod 2` and the remaining
  lane.

## Main results

* `portSplit_add`: translating a lane translates its number by `numberedTranslation` and its
  remaining bits by XOR.
* `split_add_eq_oldDartRoute`: translating the lane on each base arc is `oldDartRoute` in the
  split coordinates.

## References

* The lane split of the shrinking construction of [OpenAI2026EuclideanSpectrum],
  `compressor-appendix.tex` lines 29–32, and the port index of “Restoring the degree”,
  `compressor.tex` lines 456–460.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open BitString

/-- A lane of `j + r` bits read as the number of its first `j` bits and its last `r` bits. -/
def portSplit (j r : ℕ) : BitString (j + r) ≃ Fin (2 ^ j) × BitString r :=
  (Fin.appendEquiv j r).symm.trans ((equivFin j).prodCongr (Equiv.refl _))

/-- XOR translation by `v` on `j`-bit words, acting on their numbers in `Fin (2 ^ j)`. -/
def numberedTranslation {j : ℕ} (v : BitString j) : Equiv.Perm (Fin (2 ^ j)) :=
  (equivFin j).permCongr (Equiv.addRight v)

/-- Translating a lane by `b` translates its number by the first `j` bits of `b` and its
remaining bits by the last `r` bits of `b`. -/
theorem portSplit_add {j r : ℕ} (a b : BitString (j + r)) :
    portSplit j r (a + b) =
      (numberedTranslation (fstBits b) (portSplit j r a).1, (portSplit j r a).2 + sndBits b) :=
  Prod.ext (congrArg (fun x => equivFin j (x + fstBits b))
    ((equivFin j).symm_apply_apply (fstBits a)).symm) rfl

/-- A lane read in four consecutive segments: a color mask of `c` bits, a slot number in
`Fin (2 ^ j)`, a tag of `k` bits as a vector over `ZMod 2`, and the remaining `r` bits. -/
def split (c j k r : ℕ) : BitString (c + (j + (k + r))) ≃
    BitString c × (Fin (2 ^ j) × ((Fin k → ZMod 2) × BitString r)) :=
  (Fin.appendEquiv c _).symm.trans ((Equiv.refl _).prodCongr
    ((portSplit j _).trans ((Equiv.refl _).prodCongr
      ((Fin.appendEquiv k r).symm.trans ((toZModSpace (Fin k)).toEquiv.prodCongr
        (Equiv.refl _))))))

/-- Translating the lane by `shift a` on the base arc `a` is the old dart route in the split
coordinates. Each segment is translated by the same segment of `shift a`: XOR on the mask and
on the remaining lane, `numberedTranslation` on the slot number and addition on the tag. -/
theorem split_add_eq_oldDartRoute {X : Type*} {c j k r : ℕ}
    (base : Equiv.Perm (X × Fin (2 ^ j)))
    (shift : X × Fin (2 ^ j) → BitString (c + (j + (k + r))))
    (a : X × Fin (2 ^ j)) (g : BitString (c + (j + (k + r)))) :
    (base a, split c j k r (g + shift a)) =
      oldDartRoute base (fun e => fstBits (shift e))
        (fun e => numberedTranslation (fstBits (sndBits (shift e))))
        (fun e => Equiv.addRight (toZModSpace (Fin k) (fstBits (sndBits (sndBits (shift e))))))
        (fun e => Equiv.addRight (sndBits (sndBits (sndBits (shift e)))))
        (a, split c j k r g) :=
  Prod.ext rfl <| Prod.ext rfl <|
    Prod.ext (congrArg Prod.fst (portSplit_add (sndBits g) (sndBits (shift a))) :) <|
      Prod.ext (map_add (toZModSpace (Fin k)) _ _) rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
