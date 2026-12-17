/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkLaneNumbering
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkSeparateSites
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Fin

/-!
# The loop-free base of the next shrinking level

The numbered routing of a shrinking step (`Geometry.newBase`, from ShrinkLaneNumbering) is a
permutation of numbered base arcs, where a base vertex of the next level is an old base vertex
with a tag (`packedBase` forgets the remaining lane). This file shows that it moves every
numbered base arc to a different base vertex, so the next level has no loops. The real slots
have distinct ends in the packed base by hypothesis, and a padding slot moves only the tag, by a
padding shift without fixed points. The padding shift used later is the cyclic increment of a
numbering of the tags.

## Main definitions

* `cyclicTag`: the cyclic increment of the tags in a numbering by `Fin n`.

## Main results

* `Geometry.newBase_loopless`: the numbered base permutation moves every numbered base arc to a
  different base vertex.
* `cyclicTag_ne`: with at least two tags, the cyclic increment has no fixed point.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

variable {X T L : Type*} {d : ℕ} (G : Geometry X T L d)

variable [AddGroup T] [AddGroup L] [Fintype X] [Fintype T] [Fintype L]
    [DecidableEq X] [DecidableEq T] [DecidableEq L]
    (commutes : ∀ a g t, G.rest a (g + t) = G.rest a g + t)
    (first : Bool) {out : ℕ} [LinearOrder (G.PaddedSlot first out)] (next : Equiv.Perm T)

/-- If the real slots have distinct ends in the packed base and the padding shift `next` has
no fixed point, then the numbered base permutation moves every numbered base arc to a different
base vertex. The lane displacements of the real slots may be nonzero. -/
theorem newBase_loopless (hn : ∀ j, next j ≠ j)
    (realSlots : ∀ a : G.PhysicalSlot first out,
      packedBase (G.slotEnd first true a) ≠ packedBase (G.slotEnd first false a))
    (b : (X × T) × Fin out) : (G.newBase commutes first next b).1 ≠ b.1 := by
  let src := G.relativeSlots (out := out) commutes first true next
  let s := baseCoordinates.symm (b, (0 : L))
  let a := src.symm s
  have hs : packedBase (G.paddedEnd next first true a) = b.1 :=
    congrArg (fun p : Position X T L × Fin out => packedBase p.1) (src.apply_symm_apply s)
  have ht : (G.newBase commutes first next b).1 =
      packedBase (G.paddedEnd next first false a) := rfl
  have sep : ∀ k : G.PaddedSlot first out, packedBase (G.paddedEnd next first true k) ≠
      packedBase (G.paddedEnd next first false k) := by
    rintro (k | ⟨⟨_, j, _⟩, _⟩)
    · exact realSlots k
    · exact fun h => hn j (congrArg Prod.snd h.symm)
  exact fun h => sep a (hs.trans (h.symm.trans ht))

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry

namespace Cslib.Circuits.Frontier.ShrinkPacking

/-- The cyclic increment of the tags, read through a numbering `tags : T ≃ Fin n`. -/
@[expose] def cyclicTag {T : Type*} {n : ℕ} (tags : T ≃ Fin n) : Equiv.Perm T :=
  tags.trans ((finRotate n).trans tags.symm)

/-- With at least two tags, the cyclic increment has no fixed point. -/
theorem cyclicTag_ne {T : Type*} {n : ℕ} (hn : 2 ≤ n) (tags : T ≃ Fin n) (j : T) :
    cyclicTag tags j ≠ j := by
  intro h
  have he : finRotate n (tags j) = tags j := by simpa [cyclicTag] using congrArg tags h
  exact Equiv.Perm.mem_supportFinset_iff.mp
    (by simp [supportFinset_finRotate_of_le hn]) he

end Cslib.Circuits.Frontier.ShrinkPacking
