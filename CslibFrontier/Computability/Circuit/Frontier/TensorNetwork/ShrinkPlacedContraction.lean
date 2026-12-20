/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPaddedRouting

/-!
# Contracting the converted motifs on the regularized shrinking graph

Each motif of a shrinking step is contracted after the six-party conversion, which
absorbs four supply strings at their sites and keeps the other four shared between
sites. On the regularized graph a shared string of width `w` is split into the
balanced pieces carried by its parallel physical slots, and a zero-width padding slot
has one possible value. Grouping every site of every motif at the packed position
where it is placed turns the product of the motif contractions into a tensor network
on the padded slots: one string per slot, and at each position one local table that
sums the private strings of its own sites and reads only its incident slots. The
identity holds for any common layout and any motif widths.

## Main definitions

* `paddedWidth`: the width of a retained slot or of a zero-width padding slot.
* `sharedSlotEquiv`: splitting the shared strings of every motif into slot strings.
* `LocalSite`: the motif sites placed at a position.
* `IncidentSlots`: the retained and padding slots with an end at a given position.
* `localSharedFields`: the shared strings of every motif, read on the slots incident to a
  position.
* `localTable`: the local table of a packed position, read on its incident slots.

## Main results

* `contract_localTable`: the product of the motif contractions equals the network
  of local tables on the padded slots.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout Finset Cslib.ForMathlib.Fin

variable {X T L : Type*} {d : ℕ} (G : Geometry X T L d) {first : Bool} {out : ℕ}

/-- Width of an individual retained slot. Padding has width zero. -/
def paddedWidth (w : G.Motif → Supply → ℕ) : G.PaddedSlot first out → ℕ
  | .inl ⟨e, m, j⟩ => balancedBlockSize (w m e) (keptCount d out first e) j
  | .inr _ => 0

variable (w : G.Motif → Supply → ℕ) (positive : ∀ e : Shared first, 0 < keptCount d out first e)

/-- Split each shared field into the physical parallel slots of its own motif.
The inverse reads those slots in subdivision order. -/
def sharedSlotEquiv :
    ((m : G.Motif) → (e : Shared first) → BitString (w m e)) ≃
      ((a : G.PaddedSlot first out) → BitString (G.paddedWidth w a)) :=
  let pieces (m : G.Motif) (e : Shared first) :=
    sliceAtWidth _ (sum_balancedBlockSize (w m e.val) (positive e))
  { toFun := fun z a => match a with
      | .inl ⟨e, m, j⟩ => pieces m ⟨e, retained j⟩ (z m ⟨e, retained j⟩) j
      | .inr _ => fun j => j.elim0
    invFun := fun bits m e => (pieces m e).symm (fun j => bits (.inl ⟨e.val, m, j⟩))
    left_inv := fun z => by
      funext m e
      obtain ⟨e, he⟩ := e
      exact (pieces m ⟨e, he⟩).symm_apply_apply (z m ⟨e, he⟩)
    right_inv := fun bits => by
      funext a
      obtain ⟨e, m, j⟩ | a := a
      · exact congrFun ((pieces m ⟨e, retained j⟩).apply_symm_apply _) j
      · funext j
        exact j.elim0 }

variable {R : Type*} [CommSemiring R]

/-- One site of one motif after summing its private wire fields. -/
private def siteFactor (first : Bool) (width : Supply → ℕ)
    (F : (p : Party) → SourceFields width p → R)
    (shared : (e : Shared first) → BitString (width e)) (s : Site) : R :=
  ∑ y : (e : Private first s) → BitString (width e.val),
    ∏ p : {p : Party // site first p = s},
      F p.val (readFields first width p.val p.property shared y)

variable [AddGroup T]

/-- The motif sites placed at a position. -/
abbrev LocalSite (first : Bool) (v : Position X T L) :=
  {a : G.Motif × Site // G.roleSite first a.1 a.2 = v}

variable [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T] [DecidableEq L]

/-- Product of the factors assigned to one packed position in a single joint term. -/
private def placedFactor (F : (m : G.Motif) → (p : Party) → SourceFields (w m) p → R)
    (bits : (a : G.PaddedSlot first out) → BitString (G.paddedWidth w a))
    (v : Position X T L) : R :=
  let fields := (G.sharedSlotEquiv w positive).symm bits
  ∏ a : G.LocalSite first v,
    siteFactor first (w a.val.1) (F a.val.1) (fields a.val.1) a.val.2

open scoped Classical in
/-- Contracting on physical padded slots agrees exactly with contracting the six-party
maps on every motif. The private sums and the products are grouped by actual position. -/
private theorem contract_placed (F : (m : G.Motif) → (p : Party) → SourceFields (w m) p → R) :
    (∏ m, contract (w m) (F m)) =
      ∑ bits, ∏ v, G.placedFactor w positive F bits v := by
  simp_rw [contract_eq_absorb first, absorb]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (G.sharedSlotEquiv w positive) _ _ fun z => ?_
  simp only [placedFactor, Equiv.symm_apply_apply]
  rw [Fintype.prod_fiberwise (fun a : G.Motif × Site => G.roleSite first a.1 a.2)
    (fun a => siteFactor first (w a.1) (F a.1) (z a.1) a.2), Fintype.prod_prod_type]
  rfl

/-- A packed vertex factor only reads slot strings incident to that vertex. -/
private theorem placedFactor_congr (next : Equiv.Perm T)
    (F : (m : G.Motif) → (p : Party) → SourceFields (w m) p → R)
    (x y : (a : G.PaddedSlot first out) → BitString (G.paddedWidth w a)) (v : Position X T L)
    (agree : ∀ a, G.paddedEnd next first true a = v ∨ G.paddedEnd next first false a = v →
      x a = y a) : G.placedFactor w positive F x v = G.placedFactor w positive F y v := by
  apply prod_congr rfl
  rintro ⟨⟨m, s⟩, hv⟩ _
  apply sum_congr rfl
  intro privateFields _
  apply prod_congr rfl
  rintro ⟨p, hp⟩ _
  congr 1
  funext e
  unfold readFields
  split
  · rfl
  next he =>
    let edge : Shared first := ⟨e.val, he⟩
    let pieces := sliceAtWidth _ (sum_balancedBlockSize (w m e.val) (positive edge))
    apply congrArg pieces.symm
    funext j
    apply agree
    have atSite : G.roleSite first m (site first p) = v := hp ▸ hv
    rcases e.property with hs | ht
    · exact Or.inl (by simpa only [paddedEnd, slotEnd, ite_true, hs] using atSite)
    · apply Or.inr
      simpa only [paddedEnd, slotEnd, Bool.false_eq_true, ite_false, ht] using atSite

/-- Fields available to a physical vertex, including its zero-width padding. -/
abbrev IncidentSlots (next : Equiv.Perm T) (v : Position X T L) :=
  {a : G.PaddedSlot first out //
    G.paddedEnd next first true a = v ∨ G.paddedEnd next first false a = v}

/-- The shared strings of every motif, reassembled from the strings `localBits` on the slots
incident to `v`. The slots away from `v` are read as zero strings. -/
def localSharedFields (next : Equiv.Perm T) (v : Position X T L)
    (localBits : (a : G.IncidentSlots (first := first) (out := out) next v) →
      BitString (G.paddedWidth w a.val)) :
    (m : G.Motif) → (e : Shared first) → BitString (w m e) :=
  (G.sharedSlotEquiv w positive).symm fun a =>
    if h : G.paddedEnd next first true a = v ∨ G.paddedEnd next first false a = v then
      localBits ⟨a, h⟩ else fun _ => false

/-- Local packed table in the actual incident-string interface. The shared strings of
each motif are read from the incident slots, the absorbed strings of each site placed
at `v` are summed, and the six-party maps placed there are multiplied. -/
def localTable (next : Equiv.Perm T)
    (F : (m : G.Motif) → (p : Party) → SourceFields (w m) p → R) (v : Position X T L)
    (localBits : (a : G.IncidentSlots (first := first) (out := out) next v) →
      BitString (G.paddedWidth w a.val)) : R :=
  ∏ a : G.LocalSite first v,
    ∑ y : (e : Private first a.val.2) → BitString (w a.val.1 e.val),
      ∏ p : {p : Party // site first p = a.val.2},
        F a.val.1 p.val (readFields first (w a.val.1) p.val p.property
          (G.localSharedFields w positive next v localBits a.val.1) y)

open scoped Classical in
/-- The product of six-party contractions is the network on the regularized physical
graph, with one local table per vertex and one shared string per actual slot. -/
theorem contract_localTable (next : Equiv.Perm T)
    (F : (m : G.Motif) → (p : Party) → SourceFields (w m) p → R) :
    (∏ m, contract (w m) (F m)) =
      ∑ bits : (a : G.PaddedSlot first out) → BitString (G.paddedWidth w a),
        ∏ v, G.localTable w positive next F v (fun a => bits a.val) := by
  rw [G.contract_placed w positive F]
  refine sum_congr rfl fun bits _ => prod_congr rfl fun v _ => ?_
  exact G.placedFactor_congr w positive next F _ _ v fun a h => by simp [h]

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
