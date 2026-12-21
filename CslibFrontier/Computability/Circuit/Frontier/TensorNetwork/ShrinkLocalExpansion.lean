/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkTensorContraction

/-!
# Expanding a packed tensor over its local party maps

The packed tensor of a new position (`Geometry.packedTensor`) sums over the half-wires of the
old tensors placed there and multiplies in the local table of the position
(`Geometry.localTable`), which is a product over the motif sites at the position
(`Geometry.LocalSite`) of sums over their private strings. This file reindexes that table: the
parties at each site placed at the position form one index type (`Geometry.LocalMap`), and the
private strings of all those sites form one Pi type (`Geometry.LocalPrivateFields`). Exchanging
the product with the sums then writes the packed tensor as a single sum, over the old half-wires
and the private strings, of the old entries times one party-map entry for each local party map,
read on its supply fields (`Geometry.localMapInput`).

## Main definitions

* `Geometry.LocalMap`: the party maps of the sites placed at a position, one for each party at
  each site.
* `Geometry.LocalPrivateFields`: the private strings of all sites placed at a position.
* `Geometry.localMapInput`: the supply fields that one of these party maps reads.
* `Geometry.foldLocalMaps`: sum products of owner and party factors at one position.

## Main results

* `Geometry.packedTensor_eq_sum_localMaps`: a packed tensor is the sum, over the old half-wires
  and the private strings at its position, of the old entries times the party-map entries.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout Finset

variable {X T L : Type*} {d : ℕ} (G : Geometry X T L d) [AddGroup T] {first : Bool} {out : ℕ}

/-- The party maps of the motif sites placed at a position, one for each party at each site. -/
abbrev LocalMap (first : Bool) (v : Position X T L) :=
  (a : G.LocalSite first v) × {p : Party // site first p = a.val.2}

/-- The private strings of all motif sites placed at a position. -/
abbrev LocalPrivateFields (first : Bool) (width : G.Motif → Supply → ℕ) (v : Position X T L) :=
  (a : G.LocalSite first v) → (e : Private first a.val.2) → BitString (width a.val.1 e.val)

namespace LocalMap

variable {G} {v : Position X T L}

/-- The motif of a local party map. -/
def motif : G.LocalMap first v → G.Motif
  | ⟨⟨(m, _), _⟩, _⟩ => m

/-- The party of a local party map. -/
def party : G.LocalMap first v → Party
  | ⟨_, ⟨p, _⟩⟩ => p

/-- A local party map sits at its position. -/
theorem roleSite_eq (m : G.LocalMap first v) :
    G.roleSite first m.motif (site first m.party) = v := by
  obtain ⟨⟨⟨motif, s⟩, hs⟩, ⟨p, hp⟩⟩ := m
  exact hp.symm ▸ hs

end LocalMap

variable [DecidableEq X] [DecidableEq T] [DecidableEq L]
  (width : G.Motif → Supply → ℕ) (pos : ∀ e : Shared first, 0 < keptCount d out first e)
  (next : Equiv.Perm T) (v : Position X T L)
  (z : (a : G.IncidentSlots (first := first) (out := out) next v) →
    BitString (G.paddedWidth width a.val))

/-- The supply fields of a local party map: its shared strings are read from the slots incident
to the position (`Geometry.localSharedFields`) and its private strings from `privateBits`. -/
def localMapInput (privateBits : G.LocalPrivateFields first width v)
    (m : G.LocalMap first v) : SourceFields (width m.motif) m.party :=
  match m with
  | ⟨a, ⟨p, hp⟩⟩ =>
    readFields first (width a.val.1) p hp (G.localSharedFields width pos next v z a.val.1)
      (privateBits a)

variable [Fintype X] [Fintype T] [Fintype L] {R : Type*} [CommSemiring R]

open scoped Classical in
/-- The local table is a sum over the private strings at the position of a product over the
local party maps. -/
private theorem localTable_eq_sum_localMaps
    (F : (m : G.Motif) → (p : Party) → SourceFields (width m) p → R) :
    G.localTable width pos next F v z =
      ∑ y : G.LocalPrivateFields first width v, ∏ m : G.LocalMap first v,
        F m.motif m.party (G.localMapInput width pos next v z y m) := by
  let term (a : G.LocalSite first v)
      (y : (e : Private first a.val.2) → BitString (width a.val.1 e.val))
      (p : {p : Party // site first p = a.val.2}) :=
    F a.val.1 p.val (readFields first (width a.val.1) p.val p.property
      (G.localSharedFields width pos next v z a.val.1) y)
  calc
    _ = ∏ a : G.LocalSite first v, ∑ y, ∏ p, term a y p := rfl
    _ = ∑ y : G.LocalPrivateFields first width v, ∏ a, ∏ p, term a (y a) p :=
      Fintype.prod_sum (fun a y => ∏ p, term a y p)
    _ = _ := sum_congr rfl fun y _ =>
      (Fintype.prod_sigma (fun m : G.LocalMap first v => term m.1 (y m.1) m.2)).symm

open scoped Classical in
/-- Sum over the half-wire and private assignments at a position, multiplying
one factor per old owner and one per local party map. The readers determine
how physical or numbered tensors and fields are accessed. -/
noncomputable def foldLocalMaps (w : Dart X T L d → ℕ)
    (owner : G.FiberArgs w first v → {u // G.relocate first u = v} → R)
    (party : G.FiberArgs w first v → G.LocalPrivateFields first width v →
      G.LocalMap first v → R) : R :=
  letI := fiberEnumeration (G := G) (w := w) first v
  ∑ a : G.FiberArgs w first v, ∑ y : G.LocalPrivateFields first width v,
    (∏ u, owner a u) * ∏ m, party a y m

open scoped Classical in
/-- A packed tensor is the sum, over the half-wires of the old tensors placed at its position
and over the private strings of the sites there, of the entries of those old tensors times the
entries of the local party maps on their supply fields. -/
theorem packedTensor_eq_sum_localMaps (O : G.BundleOrder) (w : Dart X T L d → ℕ)
    (original : (u : OldPosition X T L d) → G.OldArgs w u → R)
    (F : (m : G.Motif) → (p : Party) → BitString (targetWidth (O.demandAt w m) p) →
      SourceFields (width m) p → R) :
    packedTensor O w width pos next original F v z =
      G.foldLocalMaps (first := first) width v w (fun a u => original u.val (a u))
        (fun a y m => partyMaps O w width F (extendArgs a) m.motif m.party
          (G.localMapInput width pos next v z y m)) := by
  unfold foldLocalMaps
  refine sum_congr rfl fun a _ => ?_
  rw [G.localTable_eq_sum_localMaps width pos next v z, mul_sum]

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
