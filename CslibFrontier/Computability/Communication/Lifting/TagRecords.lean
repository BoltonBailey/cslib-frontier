/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# Tagged addresses and probes

Each logical coordinate has two groups of four row bits. A reveal gives a tagged bit from each
group; a probe selects one group. The product equivalences express uniform sampling without
using positional tuples for the domain records.

## Main definitions

* `Tag`, `Reveal`, `Probe`, and `RowBit` name the data carried by a reveal, probe, or row address.
* Their product equivalences give the finite uniform distributions used in the moment bounds.
-/

public section

namespace Cslib.Communication.Lifting

/-- A revealed bit and its position within a group of four. -/
structure Tag where
  /-- Position within the group. -/
  position : Fin 4
  /-- Value carried by the reveal. -/
  value : Bool
  deriving DecidableEq, Inhabited

/-- The tag as a product, for independent uniform sampling. -/
@[expose] def Tag.equivProd : Tag ≃ Fin 4 × Bool where
  toFun t := (t.position, t.value)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Tag := Fintype.ofEquiv _ Tag.equivProd.symm

/-- A tagged bit from each of two groups. -/
abbrev Reveal := Bool → Tag

/-- A choice of group and a tagged bit in that group. -/
structure Probe where
  /-- Which of the two groups is read. -/
  group : Bool
  /-- Position and proposed value in that group. -/
  tag : Tag
  deriving DecidableEq, Inhabited

/-- The group and tagged bit as a product, for independent uniform sampling. -/
@[expose] def Probe.equivProd : Probe ≃ Bool × Tag where
  toFun p := (p.group, p.tag)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Probe := Fintype.ofEquiv _ Probe.equivProd.symm

/-- An address in one of the two groups at a logical coordinate. -/
structure RowBit (ι : Type*) where
  /-- Logical coordinate of this bit. -/
  coord : ι
  /-- Group within the logical coordinate. -/
  group : Bool
  /-- Position within the group of four. -/
  position : Fin 4
  deriving DecidableEq

/-- The row address as a product, for relabelling Fourier coordinates. -/
@[expose] def RowBit.equivProd {ι : Type*} : RowBit ι ≃ (ι × Bool) × Fin 4 where
  toFun p := ((p.coord, p.group), p.position)
  invFun
    | ((coord, group), position) => ⟨coord, group, position⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {ι : Type*} [Fintype ι] : Fintype (RowBit ι) :=
  Fintype.ofEquiv _ RowBit.equivProd.symm

end Cslib.Communication.Lifting
