/-
Copyright (c) 2026 lean-wang contributors, Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Stefan Langerman, GPT 5.5/5.6, Chris Henson
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WangTile.Robinson.Carrier.Borders
import Mathlib.Data.Nat.Count

/-!
# Logical addresses on canonical Robinson carriers

The smallest enclosing frame determines the row and column wires. Counting the free
coordinates assigns integer addresses centered at the frame center. The nearest-border
signals agree with those arithmetic wires, and neighboring carriers obey the address
step equations needed to transport a pointed payload.

## Main definitions

* `point`: the integer address of a crossing, centered at its owner frame.
* `addressedSquareOfHierarchy`: an addressed square from the carrier and corner equations.

## Main results

* `addressedSquareOfHierarchy`: packages the crossing and wire step equations.
* `intervalEdge_pair_iff_horizontalCarrier`: canonical clear edges agree with carrier geometry.

## References

Ported from lean-wang revision `64268a3`,
`ShadedCarrierHierarchy` (lines 196–392),
`ShadedCarrierBorderIntervals` (lines 32–628) and `ShadedCarrierHierarchyAddressing`
(lines 28–511). `AddressedSquare` replaces the source's `SquareAddressing`; the carrier
arithmetic and wire-equation arguments closely follow the source.
-/

public section

namespace Cslib.WangTile.Robinson.Carrier

open Canonical

/-- A row's owner frame carries horizontally through every nonboundary column
inside that frame, including across complete nested frames. -/
@[expose] def isHorizontalCarrier (level x y : Nat) : Bool :=
  match depthAt (level - 1) y with
  | none => false
  | some depth => inFrame depth x && !onFrameBoundary depth x

/-- A column's owner frame carries vertically through every nonboundary row
inside that frame, including across complete nested frames. -/
@[expose] def isVerticalCarrier (level x y : Nat) : Bool :=
  match depthAt (level - 1) x with
  | none => false
  | some depth => inFrame depth y && !onFrameBoundary depth y

/-- Carrier role predicted by the nested frame hierarchy.  The corner marker
is deliberately erased to `.active`; marker placement is a separate centered
coordinate property. -/
@[expose] def carrierRole (level x y : Nat) : RouteRole :=
  match isHorizontalCarrier level x y, isVerticalCarrier level x y with
  | false, false => .inactive
  | true, false => .horizontal
  | false, true => .vertical
  | true, true => .active

@[simp] private theorem carrierRole_isHorizontalCarrier (level x y : Nat) :
    (carrierRole level x y).horizontalCarrier =
      isHorizontalCarrier level x y := by
  unfold carrierRole
  cases isHorizontalCarrier level x y <;> cases isVerticalCarrier level x y <;> rfl

@[simp] private theorem carrierRole_isVerticalCarrier (level x y : Nat) :
    (carrierRole level x y).verticalCarrier =
      isVerticalCarrier level x y := by
  unfold carrierRole
  cases isHorizontalCarrier level x y <;> cases isVerticalCarrier level x y <;> rfl

/-- Coordinates that become logical vertices of their depth's carrier grid. -/
private def isFreeCoordinate (depth coordinate : Nat) : Bool :=
  depthAt depth coordinate == some depth &&
    !onFrameBoundary depth coordinate

/-- Geometric center of the depth-`depth` frame containing a coordinate. -/
private def frameCenter (depth coordinate : Nat) : Nat :=
  coordinate - coordinate % period depth + (2 * scale depth + 1)

/-- Moving one physical cell inside a frame cannot cross its period boundary,
so both cells use the same centered logical origin. -/
private theorem frameCenter_succ_of_inFrame_not_boundary
    {depth coordinate : Nat} (inside : inFrame depth coordinate = true)
    (interior : onFrameBoundary depth coordinate = false) :
    frameCenter depth (coordinate + 1) = frameCenter depth coordinate := by
  have inside' := (inFrame_eq_true_iff _ _).mp inside
  have interior' := (onFrameBoundary_eq_false_iff _ _).mp interior
  have endLt := frameEndResidue_lt_period depth
  have hmod : (coordinate + 1) % period depth = coordinate % period depth + 1 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (one_lt_period depth), Nat.mod_eq_of_lt (by omega)]
  have := Nat.mod_le coordinate (period depth)
  simp only [frameCenter, hmod]
  omega

/-- Logical vertex coordinate centered at the geometric frame center. -/
private def axisCoordinate (depth coordinate : Nat) : Int :=
  (Nat.count (isFreeCoordinate depth ·) coordinate : Int) -
    Nat.count (isFreeCoordinate depth ·) (frameCenter depth coordinate)

private theorem axisCoordinate_eq_zero_of_centerResidue
    {depth coordinate : Nat}
    (center : coordinate % period depth = 2 * scale depth + 1) :
    axisCoordinate depth coordinate = 0 := by
  have hle := Nat.mod_le coordinate (period depth)
  have hfc : frameCenter depth coordinate = coordinate := by
    simp only [frameCenter, center]
    omega
  simp [axisCoordinate, hfc]

/-- Logical source immediately before the next step across a channel gap. -/
private def axisSource (depth coordinate : Nat) : Int :=
  (Nat.count (isFreeCoordinate depth ·) coordinate : Int) - 1 -
    Nat.count (isFreeCoordinate depth ·) (frameCenter depth coordinate)

/-- Forget whether a crossing carries the distinguished corner marker. -/
@[expose] def eraseCorner : RouteRole → RouteRole
  | .corner => .active
  | role => role

/-- Logical crossing address predicted by the row and column owner frames. -/
def point (level x y : Nat) : Int × Int :=
  match depthAt (level - 1) y, depthAt (level - 1) x with
  | some rowDepth, some columnDepth =>
      (axisCoordinate rowDepth x, axisCoordinate columnDepth y)
  | _, _ => (0, 0)

/-- Address held constant along a horizontal channel gap.  Boundary rows have
no crossings, so they may carry the arbitrary zero address. -/
private def horizontalSource (level x y : Nat) : Int × Int :=
  match depthAt (level - 1) y with
  | none => (0, 0)
  | some depth =>
      if onFrameBoundary depth y then (0, 0)
      else (axisSource depth x, axisCoordinate depth y)

/-- Address held constant along a vertical channel gap. -/
private def verticalSource (level x y : Nat) : Int × Int :=
  match depthAt (level - 1) x with
  | none => (0, 0)
  | some depth =>
      if onFrameBoundary depth x then (0, 0)
      else (axisCoordinate depth x, axisSource depth y)

private inductive AddressAxis where
  | horizontal
  | vertical

private def orientedNat : AddressAxis → Nat → Nat → Nat × Nat
  | .horizontal, along, transverse => (along, transverse)
  | .vertical, along, transverse => (transverse, along)

private def orientedInt : AddressAxis → Int → Int → Int × Int
  | .horizontal, along, transverse => (along, transverse)
  | .vertical, along, transverse => (transverse, along)

private def primaryCarrier (axis : AddressAxis) (level along transverse : Nat) : Bool :=
  let p := orientedNat axis along transverse
  match axis with
  | .horizontal => isHorizontalCarrier level p.1 p.2
  | .vertical => isVerticalCarrier level p.1 p.2

private def crossingCarrier (axis : AddressAxis) (level along transverse : Nat) : Bool :=
  let p := orientedNat axis along transverse
  match axis with
  | .horizontal => isVerticalCarrier level p.1 p.2
  | .vertical => isHorizontalCarrier level p.1 p.2

private def pointAt (axis : AddressAxis) (level along transverse : Nat) : Int × Int :=
  let p := orientedNat axis along transverse
  point level p.1 p.2

private def sourceAt (axis : AddressAxis) (level along transverse : Nat) : Int × Int :=
  let p := orientedNat axis along transverse
  match axis with
  | .horizontal => horizontalSource level p.1 p.2
  | .vertical => verticalSource level p.1 p.2

private def roleAt (axis : AddressAxis) (level along transverse : Nat) : RouteRole :=
  let p := orientedNat axis along transverse
  carrierRole level p.1 p.2

private def primaryRole : AddressAxis → RouteRole
  | .horizontal => .horizontal
  | .vertical => .vertical

private def roleIsPrimaryCarrier : AddressAxis → RouteRole → Bool
  | .horizontal => RouteRole.horizontalCarrier
  | .vertical => RouteRole.verticalCarrier

@[simp] private theorem roleAt_isPrimaryCarrier (axis : AddressAxis)
    (level along transverse : Nat) :
    roleIsPrimaryCarrier axis (roleAt axis level along transverse) =
      primaryCarrier axis level along transverse := by
  cases axis <;>
    simp [roleIsPrimaryCarrier, roleAt, primaryCarrier, orientedNat]

@[simp] private theorem eraseCorner_isPrimaryCarrier
    (axis : AddressAxis) (role : RouteRole) :
    roleIsPrimaryCarrier axis (eraseCorner role) =
      roleIsPrimaryCarrier axis role := by
  cases axis <;> cases role <;> rfl

private theorem primaryCarrier_iff_of_owner
    (axis : AddressAxis) {level along transverse depth : Nat}
    (owner : depthAt (level - 1) transverse = some depth) :
    primaryCarrier axis level along transverse = true ↔
      inFrame depth along = true ∧ onFrameBoundary depth along = false := by
  cases axis <;>
    simp [primaryCarrier, orientedNat, isHorizontalCarrier,
      isVerticalCarrier, owner]

private theorem crossingCarrier_iff_of_owner
    (axis : AddressAxis) {level along transverse depth : Nat}
    (owner : depthAt (level - 1) along = some depth) :
    crossingCarrier axis level along transverse = true ↔
      inFrame depth transverse = true ∧
        onFrameBoundary depth transverse = false := by
  cases axis <;>
    simp [crossingCarrier, orientedNat, isHorizontalCarrier,
      isVerticalCarrier, owner]

private theorem alongOwner_eq_of_mutual_carriers
    (axis : AddressAxis) {level along transverse depth : Nat}
    (owner : depthAt (level - 1) transverse = some depth)
    (primary : primaryCarrier axis level along transverse = true)
    (crossing : crossingCarrier axis level along transverse = true) :
    depthAt (level - 1) along = some depth := by
  have alongInFrame := (primaryCarrier_iff_of_owner axis owner).1 primary
  cases alongOwner : depthAt (level - 1) along with
  | none =>
      cases axis <;>
        simp [crossingCarrier, orientedNat, isHorizontalCarrier,
          isVerticalCarrier, alongOwner] at crossing
  | some alongDepth =>
      exact congrArg some (Nat.le_antisymm
        (depthAt_le_of_inFrame alongOwner (depthAt_pos owner) alongInFrame.1)
        (depthAt_le_of_inFrame owner (depthAt_pos alongOwner)
          ((crossingCarrier_iff_of_owner axis alongOwner).1 crossing).1))

private theorem pointAt_eq_of_mutual_carriers
    (axis : AddressAxis) {level along transverse depth : Nat}
    (owner : depthAt (level - 1) transverse = some depth)
    (primary : primaryCarrier axis level along transverse = true)
    (crossing : crossingCarrier axis level along transverse = true) :
    pointAt axis level along transverse =
      orientedInt axis (axisCoordinate depth along)
        (axisCoordinate depth transverse) := by
  have := alongOwner_eq_of_mutual_carriers axis owner primary crossing
  cases axis <;> simp [pointAt, orientedNat, orientedInt, point, owner, this]

private theorem sourceAt_eq_of_transverseInterior
    (axis : AddressAxis) {level along transverse depth : Nat}
    (owner : depthAt (level - 1) transverse = some depth)
    (transverseInterior : onFrameBoundary depth transverse = false) :
    sourceAt axis level along transverse =
      orientedInt axis (axisSource depth along)
        (axisCoordinate depth transverse) := by
  cases axis <;>
    simp [sourceAt, orientedNat, orientedInt, horizontalSource,
      verticalSource, owner, transverseInterior]

private theorem roleAt_eq_of_primary
    (axis : AddressAxis) {level along transverse : Nat}
    (primary : primaryCarrier axis level along transverse = true) :
    roleAt axis level along transverse =
      if crossingCarrier axis level along transverse = true then .active
      else primaryRole axis := by
  cases crossing : crossingCarrier axis level along transverse <;> cases axis <;>
    simp_all [primaryCarrier, roleAt, crossingCarrier, primaryRole, orientedNat, carrierRole]

/-- A crossing at the centers of both owner frames has logical address zero. -/
theorem point_eq_zero_of_centerResidues
    {level x y depth : Nat}
    (rowOwner : depthAt (level - 1) y = some depth)
    (columnOwner : depthAt (level - 1) x = some depth)
    (xCenter : x % period depth = 2 * scale depth + 1)
    (yCenter : y % period depth = 2 * scale depth + 1) :
    point level x y = (0, 0) := by
  simp [point, rowOwner, columnOwner,
    axisCoordinate_eq_zero_of_centerResidue xCenter,
    axisCoordinate_eq_zero_of_centerResidue yCenter]

private def axisSuccessor : AddressAxis → Int × Int → Int × Int
  | .horizontal => fun p => (p.1 + 1, p.2)
  | .vertical => fun p => (p.1, p.2 + 1)

private def axisOutgoing : AddressAxis → RouteRole →
    Int × Int → Int × Int → Int × Int
  | .horizontal => RouteRole.horizontalOutgoing
  | .vertical => RouteRole.verticalOutgoing

private def AxisStepAt (axis : AddressAxis) (level along transverse : Nat)
    (firstRole secondRole : RouteRole) : Prop :=
  let outgoing := axisOutgoing axis firstRole
    (pointAt axis level along transverse)
    (sourceAt axis level along transverse)
  match secondRole with
  | .active | .corner =>
      pointAt axis level (along + 1) transverse = axisSuccessor axis outgoing
  | .horizontal =>
      match axis with
      | .horizontal => sourceAt axis level (along + 1) transverse = outgoing
      | .vertical => False
  | .vertical =>
      match axis with
      | .horizontal => False
      | .vertical => sourceAt axis level (along + 1) transverse = outgoing
  | .inactive => False

@[simp] private theorem axisOutgoing_active (axis : AddressAxis)
    (point source : Int × Int) :
    axisOutgoing axis .active point source = point := by
  cases axis <;> rfl

@[simp] private theorem axisOutgoing_primary (axis : AddressAxis)
    (point source : Int × Int) :
    axisOutgoing axis (primaryRole axis) point source = source := by
  cases axis <;> rfl

@[simp] private theorem axisStepAt_active (axis : AddressAxis)
    (level along transverse : Nat) (firstRole : RouteRole) :
    AxisStepAt axis level along transverse firstRole .active ↔
      pointAt axis level (along + 1) transverse =
        axisSuccessor axis
          (axisOutgoing axis firstRole
            (pointAt axis level along transverse)
            (sourceAt axis level along transverse)) := by
  cases axis <;> rfl

@[simp] private theorem axisStepAt_primary (axis : AddressAxis)
    (level along transverse : Nat) (firstRole : RouteRole) :
    AxisStepAt axis level along transverse firstRole (primaryRole axis) ↔
      sourceAt axis level (along + 1) transverse =
        axisOutgoing axis firstRole
          (pointAt axis level along transverse)
          (sourceAt axis level along transverse) := by
  cases axis <;> rfl

@[simp] private theorem axisSuccessor_oriented (axis : AddressAxis)
    (along transverse : Int) :
    axisSuccessor axis (orientedInt axis along transverse) =
      orientedInt axis (along + 1) transverse := by
  cases axis <;> rfl

private theorem axis_step (axis : AddressAxis) (level along transverse : Nat)
    (firstPrimary : primaryCarrier axis level along transverse = true)
    (secondPrimary : primaryCarrier axis level (along + 1) transverse = true) :
    AxisStepAt axis level along transverse
      (roleAt axis level along transverse)
      (roleAt axis level (along + 1) transverse) := by
  cases owner : depthAt (level - 1) transverse with
  | none =>
      cases axis <;>
        simp [primaryCarrier, orientedNat, isHorizontalCarrier,
          isVerticalCarrier, owner] at firstPrimary
  | some depth =>
      have firstData := (primaryCarrier_iff_of_owner axis owner).1 firstPrimary
      have sameCenter := frameCenter_succ_of_inFrame_not_boundary firstData.1 firstData.2
      rw [roleAt_eq_of_primary axis firstPrimary, roleAt_eq_of_primary axis secondPrimary]
      cases htb : onFrameBoundary depth transverse with
      | true =>
          have nc {a} (hp : primaryCarrier axis level a transverse = true) :
              crossingCarrier axis level a transverse = false :=
            Bool.eq_false_iff.2 fun hc => Bool.false_ne_true ((((crossingCarrier_iff_of_owner axis
              (alongOwner_eq_of_mutual_carriers axis owner hp hc)).1 hc).2).symm.trans htb)
          have hz {a} : sourceAt axis level a transverse = (0, 0) := by
            cases axis <;>
              simp [sourceAt, orientedNat, horizontalSource, verticalSource, owner, htb]
          simp [nc firstPrimary, nc secondPrimary, hz]
      | false =>
          have hout : axisOutgoing axis
                (if crossingCarrier axis level along transverse = true then .active
                  else primaryRole axis)
                (pointAt axis level along transverse) (sourceAt axis level along transverse) =
              orientedInt axis (axisSource depth (along + 1))
                (axisCoordinate depth transverse) := by
            cases hc : crossingCarrier axis level along transverse with
            | false =>
              have hf : isFreeCoordinate depth along = false :=
                Bool.eq_false_iff.2 fun free => Bool.false_ne_true (hc.symm.trans <|
                  (crossingCarrier_iff_of_owner axis (depthAt_eq_some_mono
                    (by simpa [isFreeCoordinate] using free : _ ∧ _).1 (depthAt_le owner))).2
                    ⟨inFrame_eq_true_of_depthAt_eq_some owner, htb⟩)
              simp [sourceAt_eq_of_transverseInterior axis owner htb,
                axisSource, Nat.count_succ, hf, sameCenter]
            | true =>
              have hf : isFreeCoordinate depth along = true := by
                simp [isFreeCoordinate, depthAt_self_of_depthAt_eq_some
                  (alongOwner_eq_of_mutual_carriers axis owner firstPrimary hc), firstData.2]
              simp [pointAt_eq_of_mutual_carriers axis owner firstPrimary hc,
                axisSource, axisCoordinate, Nat.count_succ, hf, sameCenter]
          cases hc2 : crossingCarrier axis level (along + 1) transverse with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, axisStepAt_primary]
            rw [hout, sourceAt_eq_of_transverseInterior axis owner htb]
          | true =>
            simp only [↓reduceIte, axisStepAt_active, hout, axisSuccessor_oriented,
              pointAt_eq_of_mutual_carriers axis owner secondPrimary hc2]
            simp only [axisCoordinate, axisSource]
            congr 1
            omega

/-- Replacing an active hierarchy role by the corner marker preserves the
axis-neutral addressing step. -/
private theorem axis_step_of_erased_roles
    (axis : AddressAxis) (level along transverse : Nat)
    (firstRole secondRole : RouteRole)
    (firstRoleEq : eraseCorner firstRole = roleAt axis level along transverse)
    (secondRoleEq : eraseCorner secondRole =
      roleAt axis level (along + 1) transverse)
    (firstCarrier : roleIsPrimaryCarrier axis firstRole = true)
    (secondCarrier : roleIsPrimaryCarrier axis secondRole = true) :
    AxisStepAt axis level along transverse firstRole secondRole := by
  have firstPrimary : primaryCarrier axis level along transverse = true := by
    rwa [← roleAt_isPrimaryCarrier, ← firstRoleEq, eraseCorner_isPrimaryCarrier]
  have secondPrimary : primaryCarrier axis level (along + 1) transverse = true := by
    rwa [← roleAt_isPrimaryCarrier, ← secondRoleEq, eraseCorner_isPrimaryCarrier]
  have step := axis_step axis level along transverse firstPrimary secondPrimary
  rw [← firstRoleEq, ← secondRoleEq] at step
  cases axis <;> cases firstRole <;> cases secondRole <;>
    simp only [roleIsPrimaryCarrier, RouteRole.horizontalCarrier,
      RouteRole.verticalCarrier] at firstCarrier secondCarrier <;>
    simp only [eraseCorner, AxisStepAt, axisOutgoing, pointAt, sourceAt,
      orientedNat, axisSuccessor] at step ⊢ <;>
    exact step

/-- Turn a concrete square whose roles follow the hierarchy into an addressed
carrier square.  The concrete substitution proof only has to supply role
recognition and centered corner markers. -/
def addressedSquareOfHierarchy
    {S : RoutedScaffold} {n level : Nat}
    (base : Rectangle S.tiles (n + 1) (n + 1))
    (roleEq : ∀ i j,
      eraseCorner (S.role (base.tile i j)) = carrierRole level i.val j.val)
    (cornerZero : ∀ i j, S.role (base.tile i j) = .corner →
      point level i.val j.val = (0, 0)) :
    AddressedSquare S n where
  base := base
  point := fun i j => point level i.val j.val
  horizontalSource := fun i j => horizontalSource level i.val j.val
  verticalSource := fun i j => verticalSource level i.val j.val
  corner_zero := cornerZero
  hstep := by
    intro i j hi leftCarrier rightCarrier
    have step := axis_step_of_erased_roles .horizontal level i.val j.val
      (S.role (base.tile i j))
      (S.role (base.tile ⟨i.val + 1, hi⟩ j))
      (roleEq i j) (roleEq ⟨i.val + 1, hi⟩ j)
      leftCarrier rightCarrier
    cases rightRole : S.role (base.tile ⟨i.val + 1, hi⟩ j) <;>
      simp only [rightRole, RouteRole.horizontalCarrier, Bool.false_eq_true] at rightCarrier <;>
      simpa only [AxisStepAt, axisOutgoing, pointAt,
        sourceAt, orientedNat, axisSuccessor, rightRole, Fin.val_mk] using step
  vstep := by
    intro i j hj lowerCarrier upperCarrier
    have step := axis_step_of_erased_roles .vertical level j.val i.val
      (S.role (base.tile i j))
      (S.role (base.tile i ⟨j.val + 1, hj⟩))
      (roleEq i j) (roleEq i ⟨j.val + 1, hj⟩)
      lowerCarrier upperCarrier
    cases upperRole : S.role (base.tile i ⟨j.val + 1, hj⟩) <;>
      simp only [upperRole, RouteRole.verticalCarrier, Bool.false_eq_true] at upperCarrier <;>
      simpa only [AxisStepAt, axisOutgoing, pointAt,
        sourceAt, orientedNat, axisSuccessor, upperRole, Fin.val_mk] using step

/-- Addressing a square preserves its underlying matching patch. -/
@[simp] theorem addressedSquareOfHierarchy_base
    {S : RoutedScaffold} {n level : Nat}
    (base : Rectangle S.tiles (n + 1) (n + 1))
    (roleEq : ∀ i j,
      eraseCorner (S.role (base.tile i j)) = carrierRole level i.val j.val)
    (cornerZero : ∀ i j, S.role (base.tile i j) = .corner →
      point level i.val j.val = (0, 0)) :
    (addressedSquareOfHierarchy base roleEq cornerZero).base = base := by rfl

/-- Any selected border on a row owned at `depth` falls on residue `0`, `1`, or a boundary
residue of `depth`. -/
private theorem selectedBorder_mod_of_owner
    {level depth pos transverse : Nat} {orient : Bool}
    (owner : depthAt (level - 1) transverse = some depth)
    (hsel : selectedBorder level pos transverse = some orient) :
    if orient then pos % period depth = frameStartResidue depth ∨ pos % period depth = 1
    else pos % period depth = frameEndResidue depth ∨ pos % period depth = 0 := by
  rcases (selectedBorder_eq_some_iff _ _ _ _).1 hsel with outer | ⟨fd, hpos, _, frame⟩
  · obtain ⟨rfl, _, rfl⟩ := (outerBorder_eq_some_iff _ _ _).mp outer
    exact .inr (Nat.mod_eq_of_lt (one_lt_period depth))
  · have hle : depth ≤ fd := depthAt_le_of_inFrame owner hpos (by
      cases orient
      · exact ((frameBorder_eq_some_false_iff _ _ _).1 frame).1
      · exact ((frameBorder_eq_some_true_iff _ _ _).1 frame).1)
    rcases hle.eq_or_lt with rfl | hlt <;> cases orient
    · exact .inl ((frameBorder_eq_some_false_iff _ _ _).1 frame).2
    · exact .inl ((frameBorder_eq_some_true_iff _ _ _).1 frame).2
    · exact .inr (largeClosing_mod_small hlt ((frameBorder_eq_some_false_iff _ _ _).1 frame).2)
    · exact .inr (largeOpening_mod_small hlt ((frameBorder_eq_some_true_iff _ _ _).1 frame).2)

/-- No selected boundary of any enclosing frame enters the strict interior of
the smallest frame owning the transverse coordinate. -/
private theorem selectedBorder_eq_none_of_owner_interior
    {level depth coordinate transverse : Nat}
    (owner : depthAt (level - 1) transverse = some depth)
    (inside : inFrame depth coordinate = true)
    (interior : onFrameBoundary depth coordinate = false) :
    selectedBorder level coordinate transverse = none := by
  cases borderEq : selectedBorder level coordinate transverse with
  | none => rfl
  | some orientation =>
      have := (inFrame_eq_true_iff _ _).mp inside
      have := (onFrameBoundary_eq_false_iff _ _).mp interior
      have := scale_pos depth
      have hmod := selectedBorder_mod_of_owner owner borderEq
      cases orientation <;>
        simp only [frameStartResidue, frameEndResidue, Bool.false_eq_true, ↓reduceIte] at * <;>
        omega

/-- Start of the frame-period block containing `coordinate`. -/
private def frameBase (depth coordinate : Nat) : Nat :=
  period depth * (coordinate / period depth)

private def frameOpening (depth coordinate : Nat) : Nat :=
  frameBase depth coordinate + frameStartResidue depth

private def frameClosing (depth coordinate : Nat) : Nat :=
  frameBase depth coordinate + frameEndResidue depth

private theorem mod_eq_sub_frameBase_of_mem_block
    {depth reference coordinate : Nat}
    (lower : frameBase depth reference ≤ coordinate)
    (upper : coordinate < frameBase depth reference + period depth) :
    coordinate % period depth = coordinate - frameBase depth reference := by
  rw [← Nat.add_sub_of_le lower, Nat.add_mod]
  have hsub : coordinate - frameBase depth reference < period depth := by omega
  simp only [frameBase] at hsub ⊢
  simp [Nat.mod_eq_of_lt hsub]

private theorem between_frameBounds
    {depth coordinate position : Nat}
    (afterOpening : frameOpening depth coordinate < position)
    (beforeClosing : position < frameClosing depth coordinate) :
    inFrame depth position = true ∧ onFrameBoundary depth position = false := by
  simp only [frameOpening, frameClosing] at afterOpening beforeClosing
  have endLt := frameEndResidue_lt_period depth
  have positionMod : position % period depth = position - frameBase depth coordinate :=
    mod_eq_sub_frameBase_of_mem_block (by omega) (by omega)
  simp only [inFrame, onFrameBoundary, positionMod, Bool.and_eq_true, Bool.or_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private theorem selectedBorder_frameOpening
    {level depth coordinate transverse : Nat}
    (owner : depthAt (level - 1) transverse = some depth) :
    selectedBorder level (frameOpening depth coordinate) transverse = some true := by
  have hle := depthAt_le owner
  have hlt := (frameStartResidue_lt_frameEndResidue depth).trans (frameEndResidue_lt_period depth)
  refine (selectedBorder_eq_some_iff _ _ _ _).2 (.inr ⟨depth, depthAt_pos owner, by omega,
    (frameBorder_eq_some_true_iff _ _ _).2 ⟨inFrame_eq_true_of_depthAt_eq_some owner, ?_⟩⟩)
  simp [frameOpening, frameBase, Nat.add_mod, Nat.mod_eq_of_lt hlt]

private theorem selectedBorder_frameClosing
    {level depth coordinate transverse : Nat}
    (owner : depthAt (level - 1) transverse = some depth) :
    selectedBorder level (frameClosing depth coordinate) transverse = some false := by
  have hle := depthAt_le owner
  refine (selectedBorder_eq_some_iff _ _ _ _).2 (.inr ⟨depth, depthAt_pos owner, by omega,
    (frameBorder_eq_some_false_iff _ _ _).2 ⟨inFrame_eq_true_of_depthAt_eq_some owner, ?_⟩⟩)
  simp [frameClosing, frameBase, Nat.add_mod, Nat.mod_eq_of_lt (frameEndResidue_lt_period depth)]

/-- A clear canonical edge lies strictly between a witnessed opening and
closing border when no closing intervenes before the opening and no border
intervenes after the closing. -/
private theorem between_borders_of_intervalEdge_eq_none
    {interior : Nat → Option Bool} {opening closing position length : Nat}
    (clear : Canonical.intervalEdge interior length position = .none)
    (positionClear : interior position = none)
    (openingBorder : interior opening = some true)
    (closingBorder : interior closing = some false)
    (openingBeforeClosing : opening < closing)
    (closingBeforeEnd : closing < length)
    (noClosingBeforeOpening : ∀ candidate, position ≤ candidate →
      candidate < opening → interior candidate ≠ some false)
    (noBorderAfterClosing : ∀ candidate, closing < candidate →
      candidate < position → interior candidate = none) :
    opening < position ∧ position < closing := by
  have edgeData := (Canonical.intervalEdge_eq_none_iff interior length position).1 clear
  constructor
  · rcases Nat.lt_trichotomy position opening with before | rfl | after
    · rw [Canonical.nextInterior_eq_of_no_opposite_before openingBorder
        noClosingBeforeOpening before.le (openingBeforeClosing.trans closingBeforeEnd)] at edgeData
      simp at edgeData
    · exact absurd (positionClear.symm.trans openingBorder) nofun
    · exact after
  · rcases Nat.lt_trichotomy position closing with before | rfl | after
    · exact before
    · exact absurd (positionClear.symm.trans closingBorder) nofun
    · exact (edgeData.2 (Canonical.previousInterior_eq_of_none_between
        closingBorder noBorderAfterClosing after)).elim

private theorem selectedBorder_ne_some_false_before_frameOpening
    {level depth coordinate transverse candidate : Nat}
    (owner : depthAt (level - 1) transverse = some depth)
    (coordinateClear : selectedBorder level coordinate transverse = none)
    (lower : coordinate ≤ candidate)
    (beforeOpening : candidate < frameOpening depth coordinate) :
    selectedBorder level candidate transverse ≠ some false := by
  intro selected
  have hbase : frameBase depth coordinate ≤ coordinate := Nat.mul_div_le coordinate (period depth)
  have hlt := (frameStartResidue_lt_frameEndResidue depth).trans (frameEndResidue_lt_period depth)
  simp only [frameOpening] at beforeOpening
  have hmod := mod_eq_sub_frameBase_of_mem_block (hbase.trans lower) (by omega)
  have hres := selectedBorder_mod_of_owner owner selected
  simp only [Bool.false_eq_true, ↓reduceIte] at hres
  have := frameStartResidue_lt_frameEndResidue depth
  obtain rfl : candidate = coordinate := by omega
  simp [coordinateClear] at selected

private theorem selectedBorder_eq_none_after_frameClosing
    {level depth coordinate transverse candidate : Nat}
    (owner : depthAt (level - 1) transverse = some depth)
    (afterClosing : frameClosing depth coordinate < candidate)
    (beforeCoordinate : candidate < coordinate) :
    selectedBorder level candidate transverse = none := by
  cases selected : selectedBorder level candidate transverse with
  | none => rfl
  | some orientation =>
      have hdiv := Nat.div_add_mod coordinate (period depth)
      have hmodLt := Nat.mod_lt coordinate (lt_trans Nat.zero_lt_one (one_lt_period depth))
      simp only [frameClosing] at afterClosing
      have hmod := mod_eq_sub_frameBase_of_mem_block
        (depth := depth) (reference := coordinate) (coordinate := candidate) (by omega)
        (by dsimp only [frameBase]
            omega)
      have hres := selectedBorder_mod_of_owner owner selected
      have := scale_pos depth
      have := frameStartResidue_lt_frameEndResidue depth
      cases orientation <;>
        simp only [frameEndResidue, Bool.false_eq_true, ↓reduceIte] at * <;> omega

private theorem selectedBorder_ne_some_false_of_no_owner
    {level coordinate transverse : Nat}
    (owner : depthAt (level - 1) transverse = none)
    (coordinate_lt : coordinate < 2 * scale level) :
    selectedBorder level coordinate transverse ≠ some false := by
  intro selected
  rcases (selectedBorder_eq_some_iff _ _ _ _).1 selected with outer | ⟨depth, hpos, hle, hfb⟩
  · simp [outerBorder] at outer
  · obtain ⟨inside, closing⟩ := (frameBorder_eq_some_false_iff _ _ _).1 hfb
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · simp [inFrame_eq_false_of_depthAt_eq_none owner hpos (Nat.le_sub_one_of_lt hlt)] at inside
    · have hmod := closing ▸ Nat.mod_le coordinate (period depth)
      have := scale_pos depth
      simp only [frameEndResidue] at hmod
      omega

private theorem frameClosing_lt_two_mul_scale
    {depth level coordinate : Nat} (hdepth : depth < level)
    (coordinate_lt : coordinate < 2 * scale level) :
    frameClosing depth coordinate < 2 * scale level := by
  have hdvd : period depth ∣ 2 * scale level :=
    dvd_mul_of_dvd_right (period_dvd_scale_of_lt hdepth) 2
  have hq : coordinate / period depth < (2 * scale level) / period depth :=
    (Nat.div_lt_iff_lt_mul (lt_trans Nat.zero_lt_one (one_lt_period depth))).2
      (by rwa [Nat.mul_comm, Nat.mul_div_cancel' hdvd])
  have hnext : period depth * (coordinate / period depth + 1) ≤ 2 * scale level := by
    simpa only [Nat.mul_div_cancel' hdvd] using Nat.mul_le_mul_left (period depth) hq
  have hlt : frameClosing depth coordinate < period depth * (coordinate / period depth + 1) := by
    simpa [frameClosing, frameBase, Nat.mul_add] using
      Nat.add_lt_add_left (frameEndResidue_lt_period depth) (frameBase depth coordinate)
  exact hlt.trans_le hnext

/-- Every arithmetic horizontal carrier cell has clear canonical signal on
both horizontal edges for the actual selected-border sequence. -/
private theorem intervalEdge_pair_of_horizontalCarrier
    {level coordinate transverse : Nat}
    (coordinate_lt : coordinate < 2 * scale level)
    (carrier : isHorizontalCarrier level coordinate transverse = true) :
    Canonical.intervalEdge
          (fun x => selectedBorder level x transverse)
          (2 * scale level) coordinate = .none ∧
      Canonical.intervalEdge
          (fun x => selectedBorder level x transverse)
          (2 * scale level) (coordinate + 1) = .none := by
  cases owner : depthAt (level - 1) transverse with
  | none => simp [isHorizontalCarrier, owner] at carrier
  | some depth =>
      have ⟨hIn, hInt⟩ :
          inFrame depth coordinate = true ∧ onFrameBoundary depth coordinate = false := by
        simpa [isHorizontalCarrier, owner] using carrier
      have := (inFrame_eq_true_iff _ _).mp hIn
      have := (onFrameBoundary_eq_false_iff _ _).mp hInt
      have := Nat.div_add_mod coordinate (period depth)
      have := depthAt_le owner
      have := depthAt_pos owner
      have hopen : frameOpening depth coordinate < coordinate := by
        dsimp only [frameOpening, frameBase]
        omega
      have hclose : coordinate < frameClosing depth coordinate := by
        dsimp only [frameClosing, frameBase]
        omega
      have hce := frameClosing_lt_two_mul_scale (depth := depth) (by omega) coordinate_lt
      have hno (c : Nat) (a : frameOpening depth coordinate < c)
          (b : c < frameClosing depth coordinate) :=
        selectedBorder_eq_none_of_owner_interior owner
          (between_frameBounds a b).1 (between_frameBounds a b).2
      exact ⟨Canonical.intervalEdge_eq_none_of_between_borders
          (selectedBorder_frameOpening owner) (selectedBorder_frameClosing owner)
          hno hopen (by omega) hce,
        Canonical.intervalEdge_eq_none_of_between_borders
          (selectedBorder_frameOpening owner) (selectedBorder_frameClosing owner)
          hno (by omega) (by omega) hce⟩

/-- Conversely, the canonical signal can be clear on both sides of a cell only
inside the smallest frame owning its row. -/
private theorem horizontalCarrier_of_intervalEdge_pair
    {level coordinate transverse : Nat}
    (coordinate_lt : coordinate < 2 * scale level)
    (clear :
      Canonical.intervalEdge
            (fun x => selectedBorder level x transverse)
            (2 * scale level) coordinate = .none ∧
        Canonical.intervalEdge
            (fun x => selectedBorder level x transverse)
            (2 * scale level) (coordinate + 1) = .none) :
    isHorizontalCarrier level coordinate transverse = true := by
  let interior := fun x => selectedBorder level x transverse
  have coordinateClear : interior coordinate = none :=
    Canonical.interior_eq_none_of_adjacent_clear interior coordinate_lt clear.1 clear.2
  cases owner : depthAt (level - 1) transverse with
  | none =>
      obtain ⟨c, _, upper, selected⟩ := Canonical.exists_interior_of_nextInterior_eq_some
        ((Canonical.intervalEdge_eq_none_iff interior (2 * scale level) coordinate).1 clear.1).1
      exact (selectedBorder_ne_some_false_of_no_owner owner
        (by simpa [Nat.add_sub_of_le coordinate_lt.le] using upper) selected).elim
  | some depth =>
      have := depthAt_le owner
      have := depthAt_pos owner
      have bounds := between_borders_of_intervalEdge_eq_none clear.1 coordinateClear
        (selectedBorder_frameOpening owner) (selectedBorder_frameClosing owner)
        (Nat.add_lt_add_left (frameStartResidue_lt_frameEndResidue depth) _)
        (frameClosing_lt_two_mul_scale (depth := depth) (by omega) coordinate_lt)
        (fun _ => selectedBorder_ne_some_false_before_frameOpening owner coordinateClear)
        (fun _ => selectedBorder_eq_none_after_frameClosing owner)
      simpa [isHorizontalCarrier, owner] using between_frameBounds bounds.1 bounds.2

/-- Both canonical signal edges are clear exactly on an arithmetic horizontal carrier. -/
theorem intervalEdge_pair_iff_horizontalCarrier
    {level coordinate transverse : Nat}
    (coordinate_lt : coordinate < side level) :
    (Canonical.intervalEdge
          (fun x => selectedBorder level x transverse)
          (side level) coordinate = .none ∧
      Canonical.intervalEdge
          (fun x => selectedBorder level x transverse)
          (side level) (coordinate + 1) = .none) ↔
      isHorizontalCarrier level coordinate transverse = true := by
  exact ⟨horizontalCarrier_of_intervalEdge_pair coordinate_lt,
    intervalEdge_pair_of_horizontalCarrier coordinate_lt⟩

end Cslib.WangTile.Robinson.Carrier
