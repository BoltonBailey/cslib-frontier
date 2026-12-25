/-
Copyright (c) 2026 lean-wang contributors, Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Stefan Langerman, GPT 5.5/5.6, Chris Henson
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WangTile.Robinson.Shading.Basic
import CslibFrontier.Foundations.Data.Nat.LeastGreatest

/-!
# Outward-facing light boundaries of Robinson boards

A matching shade assignment gives a discrete signed face height inside every uniformly
light oriented red cycle. The local shade rules conserve flow and forbid right turns;
the outer cycle has height one. The resulting minimum principle forces the nearest
selected boundary on each side of a free row or column to face outwards.
The free-line predicates are provided for the subsequent free-grid construction;
this module does not establish the existence of free rows or columns.

## Main definitions

* `IsFreeRow` and `IsFreeColumn`: board lines crossed by no selected
  light boundary.
* `Geometry`: the four outward-facing nearest-boundary conditions.

## Main results

* `CycleShade.geometry`: every uniformly light oriented red board
  in a locally allowed matching shade grid satisfies the full nearest-boundary conditions.

## References

The outward-facing boundary construction is after [JeandelVanier2020], §3.3,
Figure 18 (manuscript pp. 27–28).
Prior formalization: [lean-wang](https://github.com/edemaine/lean-wang/tree/64268a3),
revision `64268a3`, modules `Closed104.OrientedLightHeightWeights`, `OrientedLightHeight`,
`OrientedLightFreeHeight`, `OrientedLightBoundarySearch`, `OrientedLightHorizontalGeometry`,
`OrientedLightVerticalGeometry`, `ShadedObstructionGeometry` and
`ShadedLightBoardFreeLines`. The hypotheses, quarter-coordinate conventions and
nearest-boundary conclusion agree with `OrientedLightGeometry.CycleShade.geometry` there.
-/

public section
namespace Cslib.WangTile.Robinson

/-- No selected light vertical border crosses this strict board row. -/
@[expose] def IsFreeRow (indexGrid : Nat → Nat → Index)
    (shadeGrid : Nat → Nat → ShadeState)
    (west east row : Nat) : Prop :=
  ∀ quarterX, quarterWest west < quarterX → quarterX < quarterEast east →
    selectedVerticalFor
      (componentAt indexGrid quarterX row) (quadrantAt quarterX row)
      (shadeGrid quarterX row) = none

/-- No selected light horizontal border crosses this strict board column. -/
@[expose] def IsFreeColumn (indexGrid : Nat → Nat → Index)
    (shadeGrid : Nat → Nat → ShadeState)
    (south north column : Nat) : Prop :=
  ∀ quarterY, quarterSouth south < quarterY → quarterY < quarterNorth north →
    selectedHorizontalFor
      (componentAt indexGrid column quarterY) (quadrantAt column quarterY)
      (shadeGrid column quarterY) = none

/-- Nearest selected borders around each interior free-line crossing point face
outwards, with every intervening position clear of selected borders. -/
structure Geometry
    (indexGrid : Nat → Nat → Index)
    (shadeGrid : Nat → Nat → ShadeState)
    (west east south north : Nat) : Prop where
  /-- A free row meets a selected horizontal boundary locally or at its nearest
  outward-facing boundary above or below. -/
  verticalBoundary : ∀ {column row : Nat},
    quarterWest west < column → column < quarterEast east →
    quarterSouth south < row → row < quarterNorth north →
    IsFreeRow indexGrid shadeGrid west east row →
    ¬IsFreeColumn indexGrid shadeGrid south north column →
      selectedHorizontalFor
          (componentAt indexGrid column row) (quadrantAt column row)
          (shadeGrid column row) ≠ none ∨
      (∃ boundary, row < boundary ∧ boundary < quarterNorth north ∧
        selectedHorizontalFor
          (componentAt indexGrid column boundary) (quadrantAt column boundary)
          (shadeGrid column boundary) = some .north ∧
        ∀ y, row < y → y < boundary →
          selectedHorizontalFor
            (componentAt indexGrid column y) (quadrantAt column y)
            (shadeGrid column y) = none) ∨
      (∃ boundary, quarterSouth south < boundary ∧ boundary < row ∧
        selectedHorizontalFor
          (componentAt indexGrid column boundary) (quadrantAt column boundary)
          (shadeGrid column boundary) = some .south ∧
        ∀ y, boundary < y → y < row →
          selectedHorizontalFor
            (componentAt indexGrid column y) (quadrantAt column y)
            (shadeGrid column y) = none)
  /-- A free column meets a selected vertical boundary locally or at its nearest
  outward-facing boundary to the right or left. -/
  horizontalBoundary : ∀ {column row : Nat},
    quarterWest west < column → column < quarterEast east →
    quarterSouth south < row → row < quarterNorth north →
    IsFreeColumn indexGrid shadeGrid south north column →
    ¬IsFreeRow indexGrid shadeGrid west east row →
      selectedVerticalFor
          (componentAt indexGrid column row) (quadrantAt column row)
          (shadeGrid column row) ≠ none ∨
      (∃ boundary, column < boundary ∧ boundary < quarterEast east ∧
        selectedVerticalFor
          (componentAt indexGrid boundary row) (quadrantAt boundary row)
          (shadeGrid boundary row) = some .east ∧
        ∀ x, column < x → x < boundary →
          selectedVerticalFor
            (componentAt indexGrid x row) (quadrantAt x row)
            (shadeGrid x row) = none) ∨
      (∃ boundary, quarterWest west < boundary ∧ boundary < column ∧
        selectedVerticalFor
          (componentAt indexGrid boundary row) (quadrantAt boundary row)
          (shadeGrid boundary row) = some .west ∧
        ∀ x, boundary < x → x < column →
          selectedVerticalFor
            (componentAt indexGrid x row) (quadrantAt x row)
          (shadeGrid x row) = none)

/-- Weight of a directed light edge.  `positive` specifies which of the two
directions gives weight `1`. -/
private def edgeWeight (value : Option Shade) (positive : Bool) : Int :=
  if value = some .light then
    if positive then 1 else -1
  else
    0

/-- Horizontal edge immediately to the right of a quarter tile. -/
private def rightWeight (quadrant : Quadrant) (state : ShadeState) : Int :=
  edgeWeight state.east quadrant.yBit

/-- Horizontal edge immediately to the left of a quarter tile. -/
private def leftWeight (quadrant : Quadrant) (state : ShadeState) : Int :=
  edgeWeight state.west quadrant.yBit

/-- Vertical edge immediately above a quarter tile, measured as the height
change from its left face to its right face. -/
private def upWeight (quadrant : Quadrant) (state : ShadeState) : Int :=
  edgeWeight state.north quadrant.xBit

/-- Vertical edge immediately below a quarter tile, measured as the height
change from its left face to its right face. -/
private def downWeight (quadrant : Quadrant) (state : ShadeState) : Int :=
  edgeWeight state.south quadrant.xBit

private theorem neg_one_le_edgeWeight (value : Option Shade)
    (positive : Bool) : (-1 : Int) ≤ edgeWeight value positive := by
  unfold edgeWeight
  split_ifs <;> omega

private def allThick : List Thick :=
  [.a, .b, .c, .d, .e, .f, .g, .h, .i, .j, .k, .l, .m, .n, .o, .p, .q, .r, .s, .t]

private theorem mem_allThick (component : Thick) : component ∈ allThick := by
  cases component <;> simp [allThick]

private def edgeOptions (present : Bool) : List (Option Shade) :=
  if present then [some .light, some .dark] else [none]

private theorem mem_edgeOptions {value : Option Shade} {present : Bool}
    (h : value.isSome = present) : value ∈ edgeOptions present := by
  cases value with
  | none => simp [← h, edgeOptions]
  | some shade => cases shade <;> simp [← h, edgeOptions]

/-- Combined Boolean check of all ten local flow, turn, and selected-boundary properties
at one quarter tile. -/
private def localGeometryOk (component : Thick) (quadrant : Quadrant)
    (state : ShadeState) : Bool :=
  !allowedFor component quadrant state ||
    let r := rightWeight quadrant state
    let l := leftWeight quadrant state
    let u := upWeight quadrant state
    let d := downWeight quadrant state
    (r - l == u - d) &&
    !(r == -1 && u == -1) &&
    (match selectedHorizontalFor component quadrant state with
      | none => r == 0 && l == 0
      | some .south => r == -1 || l == -1
      | some .north => r == 1 || l == 1) &&
    (match selectedVerticalFor component quadrant state with
      | none => u == 0 && d == 0
      | some .west => u == -1 || d == -1
      | some .east => u == 1 || d == 1) &&
    (match state.west, state.east with
      | some .light, some .light => u == 0
      | _, _ => true) &&
    (match state.south, state.north with
      | some .light, some .light => r == 0
      | _, _ => true)

private theorem localGeometryOk_all :
    (allThick.all fun component =>
      Quadrant.all.all fun quadrant =>
        (edgeOptions (hasWest component quadrant)).all fun w =>
          (edgeOptions (hasEast component quadrant)).all fun e =>
            (edgeOptions (hasSouth component quadrant)).all fun s =>
              (edgeOptions (hasNorth component quadrant)).all fun n =>
                localGeometryOk component quadrant ⟨w, e, s, n⟩) = true := by
  decide +kernel

private def rightWeightAt (stateGrid : Nat → Nat → ShadeState) (x y : Nat) : Int :=
  rightWeight (quadrantAt x y) (stateGrid x y)

private def leftWeightAt (stateGrid : Nat → Nat → ShadeState) (x y : Nat) : Int :=
  leftWeight (quadrantAt x y) (stateGrid x y)

private def upWeightAt (stateGrid : Nat → Nat → ShadeState) (x y : Nat) : Int :=
  upWeight (quadrantAt x y) (stateGrid x y)

private def downWeightAt (stateGrid : Nat → Nat → ShadeState) (x y : Nat) : Int :=
  downWeight (quadrantAt x y) (stateGrid x y)

private theorem localGeometry_at {indexGrid : Nat → Nat → Index}
    {stateGrid : Nat → Nat → ShadeState}
    (valid : ValidShadeGrid indexGrid stateGrid) (x y : Nat) :
    (rightWeightAt stateGrid x y - leftWeightAt stateGrid x y =
        upWeightAt stateGrid x y - downWeightAt stateGrid x y) ∧
      ¬ (rightWeightAt stateGrid x y = -1 ∧ upWeightAt stateGrid x y = -1) ∧
      (match selectedHorizontalFor (componentAt indexGrid x y) (quadrantAt x y) (stateGrid x y) with
        | none => rightWeightAt stateGrid x y = 0 ∧ leftWeightAt stateGrid x y = 0
        | some .south => rightWeightAt stateGrid x y = -1 ∨ leftWeightAt stateGrid x y = -1
        | some .north => rightWeightAt stateGrid x y = 1 ∨ leftWeightAt stateGrid x y = 1) ∧
      (match selectedVerticalFor (componentAt indexGrid x y) (quadrantAt x y) (stateGrid x y) with
        | none => upWeightAt stateGrid x y = 0 ∧ downWeightAt stateGrid x y = 0
        | some .west => upWeightAt stateGrid x y = -1 ∨ downWeightAt stateGrid x y = -1
        | some .east => upWeightAt stateGrid x y = 1 ∨ downWeightAt stateGrid x y = 1) ∧
      ((stateGrid x y).west = some .light → (stateGrid x y).east = some .light →
        upWeightAt stateGrid x y = 0) ∧
      ((stateGrid x y).south = some .light → (stateGrid x y).north = some .light →
        rightWeightAt stateGrid x y = 0) := by
  have hallowed : allowedFor (componentAt indexGrid x y) (quadrantAt x y) (stateGrid x y) = true :=
    valid.allowed x y
  rcases hs : stateGrid x y with ⟨w, e, s, n⟩
  rw [hs] at hallowed
  have hrules := allowedFor_iff.mp hallowed
  have hok : localGeometryOk (componentAt indexGrid x y) (quadrantAt x y) ⟨w, e, s, n⟩ = true := by
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp localGeometryOk_all
      (componentAt indexGrid x y) (mem_allThick _)) (quadrantAt x y) (Quadrant.mem_all _)
    have h4 := List.all_eq_true.mp (List.all_eq_true.mp h2 w
      (mem_edgeOptions hrules.west_present)) e (mem_edgeOptions hrules.east_present)
    exact List.all_eq_true.mp (List.all_eq_true.mp h4 s
      (mem_edgeOptions hrules.south_present)) n (mem_edgeOptions hrules.north_present)
  simp only [localGeometryOk, hallowed, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, beq_iff_eq, beq_eq_false_iff_ne] at hok
  obtain ⟨⟨⟨⟨⟨hbal, hturn⟩, hhor⟩, hver⟩, hup⟩, hright⟩ := hok
  refine ⟨by simpa only [rightWeightAt, leftWeightAt, upWeightAt, downWeightAt, hs] using hbal,
    fun ⟨hr, hu⟩ => hturn.elim (· (by simpa only [rightWeightAt, hs] using hr))
      (· (by simpa only [upWeightAt, hs] using hu)), ?_, ?_,
    fun hw he => by
      simpa only [upWeightAt, hs, show w = some .light from hw, show e = some .light from he,
        beq_iff_eq] using hup,
    fun hs' hn => by
      simpa only [rightWeightAt, hs, show s = some .light from hs', show n = some .light from hn,
        beq_iff_eq] using hright⟩
  · rcases hsh : selectedHorizontalFor (componentAt indexGrid x y) (quadrantAt x y) ⟨w, e, s, n⟩
      with _ | _ | _ <;>
      rw [hsh] at hhor <;>
      simpa only [rightWeightAt, leftWeightAt, hs, hsh, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq] using hhor
  · rcases hsv : selectedVerticalFor (componentAt indexGrid x y) (quadrantAt x y) ⟨w, e, s, n⟩
      with _ | _ | _ <;>
      rw [hsv] at hver <;>
      simpa only [upWeightAt, downWeightAt, hs, hsv, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq] using hver

/-- Height of the face above the horizontal edge at `bottom + offset`, on the
vertical scan immediately to the right of `column`. -/
private def faceHeight (stateGrid : Nat → Nat → ShadeState)
    (column bottom : Nat) : Nat → Int
  | 0 => rightWeightAt stateGrid column bottom
  | offset + 1 =>
      faceHeight stateGrid column bottom offset +
        rightWeightAt stateGrid column (bottom + offset + 1)

private theorem ValidShadeGrid.rightWeightAt_eq_leftWeightAt_succ
    {indexGrid : Nat → Nat → Index}
    {stateGrid : Nat → Nat → ShadeState}
    (valid : ValidShadeGrid indexGrid stateGrid) (x y : Nat) :
    rightWeightAt stateGrid x y = leftWeightAt stateGrid (x + 1) y := by
  simp [rightWeightAt, leftWeightAt, rightWeight, leftWeight, valid.hmatch, quadrantAt_yBit]

private theorem ValidShadeGrid.upWeightAt_eq_downWeightAt_succ
    {indexGrid : Nat → Nat → Index}
    {stateGrid : Nat → Nat → ShadeState}
    (valid : ValidShadeGrid indexGrid stateGrid) (x y : Nat) :
    upWeightAt stateGrid x y = downWeightAt stateGrid x (y + 1) := by
  simp [upWeightAt, downWeightAt, upWeight, downWeight, valid.vmatch, quadrantAt_xBit]

variable {indexGrid : Nat → Nat → Index}
  {stateGrid : Nat → Nat → ShadeState}
  {west east south north : Nat}

private theorem CycleShade.south_rightWeightAt
    (shaded : CycleShade stateGrid west east south north .light)
    (cycle : CycleOn indexGrid west east south north)
    (valid : ValidShadeGrid indexGrid stateGrid)
    {x : Nat} (hwest : quarterWest west ≤ x)
    (heast : x < quarterEast east) :
    rightWeightAt stateGrid x (quarterSouth south) = 1 := by
  have light : (stateGrid x (quarterSouth south)).east = some .light :=
    hwest.eq_or_lt.elim (· ▸ shaded.southwest) fun h => (shaded.south_at cycle valid h heast).2
  rw [rightWeightAt, rightWeight, light, quadrantAt_quarterSouth_yBit]
  rfl

private theorem CycleShade.faceHeight_eq_one_of_right_zero
    (shaded : CycleShade stateGrid west east south north .light)
    (cycle : CycleOn indexGrid west east south north)
    (valid : ValidShadeGrid indexGrid stateGrid)
    {column offset : Nat}
    (hwest : quarterWest west ≤ column) (heast : column < quarterEast east)
    (hzero : ∀ y, quarterSouth south < y → y ≤ quarterSouth south + offset →
      rightWeightAt stateGrid column y = 0) :
    faceHeight stateGrid column (quarterSouth south) offset = 1 := by
  induction offset with
  | zero => exact CycleShade.south_rightWeightAt shaded cycle valid hwest heast
  | succ offset ih =>
      rw [faceHeight, ih (fun y lo hi => hzero y lo (by omega)),
        hzero _ (by omega) (by omega), add_zero]

/-- Horizontal variation of face height is the signed vertical edge at the
shared vertex. -/
private theorem CycleShade.faceHeight_sub_left
    (shaded : CycleShade stateGrid west east south north .light)
    (cycle : CycleOn indexGrid west east south north)
    (valid : ValidShadeGrid indexGrid stateGrid)
    {column offset : Nat}
    (hwest : quarterWest west < column)
    (heast : column < quarterEast east) :
    faceHeight stateGrid column (quarterSouth south) offset -
        faceHeight stateGrid (column - 1) (quarterSouth south) offset =
      upWeightAt stateGrid column (quarterSouth south + offset) := by
  induction offset with
  | zero =>
      have hup := (localGeometry_at valid column (quarterSouth south)).2.2.2.2.1
        (shaded.south_at cycle valid hwest heast).1 (shaded.south_at cycle valid hwest heast).2
      simp only [faceHeight, Nat.add_zero, hup,
        CycleShade.south_rightWeightAt shaded cycle valid hwest.le heast,
        CycleShade.south_rightWeightAt shaded cycle valid (x := column - 1) (by omega) (by omega),
        sub_self]
  | succ offset ih =>
      have hhor := valid.rightWeightAt_eq_leftWeightAt_succ
        (column - 1) (quarterSouth south + offset + 1)
      rw [Nat.sub_add_cancel (by omega)] at hhor
      have hloc := (localGeometry_at valid column (quarterSouth south + offset + 1)).1
      have hver := valid.upWeightAt_eq_downWeightAt_succ column (quarterSouth south + offset)
      simp only [faceHeight, ← Nat.add_assoc]
      omega

/-- The counterclockwise outer board and the absence of right turns give a
discrete minimum principle: every strict interior face has positive height. -/
private theorem CycleShade.one_le_faceHeight
    (shaded : CycleShade stateGrid west east south north .light)
    (cycle : CycleOn indexGrid west east south north)
    (valid : ValidShadeGrid indexGrid stateGrid)
    {xOffset yOffset : Nat}
    (heast : quarterWest west + xOffset < quarterEast east)
    (hnorth : quarterSouth south + yOffset < quarterNorth north) :
    (1 : Int) ≤ faceHeight stateGrid
      (quarterWest west + xOffset) (quarterSouth south) yOffset := by
  induction xOffset generalizing yOffset with
  | zero =>
      refine (CycleShade.faceHeight_eq_one_of_right_zero shaded cycle valid le_rfl
        (by simpa only [Nat.add_zero] using heast) fun y lo hi => ?_).ge
      have hw := shaded.west_at cycle valid lo (by omega)
      exact (localGeometry_at valid _ y).2.2.2.2.2 hw.1 hw.2
  | succ xOffset ihx =>
      induction yOffset with
      | zero => exact (CycleShade.south_rightWeightAt shaded cycle valid (by omega) heast).ge
      | succ yOffset ihy =>
          let x := quarterWest west + (xOffset + 1)
          let y := quarterSouth south + (yOffset + 1)
          have hleft := ihx (by omega) hnorth
          have hbelow := ihy (by omega)
          by_contra hlow
          have hdiff := CycleShade.faceHeight_sub_left shaded cycle valid
            (column := x) (offset := yOffset + 1) (by omega) heast
          rw [show x - 1 = quarterWest west + xOffset by omega] at hdiff
          have hcur : faceHeight stateGrid x (quarterSouth south) (yOffset + 1) =
              faceHeight stateGrid x (quarterSouth south) yOffset +
                rightWeightAt stateGrid x y := by rw [faceHeight, Nat.add_assoc]
          have hup_ge : -1 ≤ upWeightAt stateGrid x y :=
            neg_one_le_edgeWeight (stateGrid x y).north (quadrantAt x y).xBit
          have hright_ge : -1 ≤ rightWeightAt stateGrid x y :=
            neg_one_le_edgeWeight (stateGrid x y).east (quadrantAt x y).yBit
          dsimp only [x, y] at *
          exact (localGeometry_at valid (quarterWest west + (xOffset + 1))
            (quarterSouth south + (yOffset + 1))).2.1 ⟨by omega, by omega⟩

/-- Absolute-coordinate form of the positive-height theorem. -/
private theorem CycleShade.one_le_faceHeight_at
    (shaded : CycleShade stateGrid west east south north .light)
    (cycle : CycleOn indexGrid west east south north)
    (valid : ValidShadeGrid indexGrid stateGrid)
    {column row : Nat}
    (hwest : quarterWest west ≤ column) (heast : column < quarterEast east)
    (hsouth : quarterSouth south ≤ row) (hnorth : row < quarterNorth north) :
    (1 : Int) ≤ faceHeight stateGrid column (quarterSouth south) (row - quarterSouth south) := by
  simpa only [Nat.add_sub_of_le hwest] using CycleShade.one_le_faceHeight shaded cycle valid
    (xOffset := column - quarterWest west) (yOffset := row - quarterSouth south)
    (by omega) (by omega)

/-- Every face on a free row has the outer board's height one. -/
private theorem CycleShade.faceHeight_eq_one_of_freeRow
    (shaded : CycleShade stateGrid west east south north .light)
    (cycle : CycleOn indexGrid west east south north)
    (valid : ValidShadeGrid indexGrid stateGrid)
    {column row : Nat}
    (hwest : quarterWest west ≤ column) (heast : column < quarterEast east)
    (hsouth : quarterSouth south ≤ row) (hnorth : row < quarterNorth north)
    (free : IsFreeRow indexGrid stateGrid west east row) :
    faceHeight stateGrid column (quarterSouth south) (row - quarterSouth south) = 1 := by
  induction column, hwest using Nat.le_induction with
  | base =>
      refine CycleShade.faceHeight_eq_one_of_right_zero shaded cycle valid le_rfl heast
        fun y lo hi => ?_
      have hw := shaded.west_at cycle valid lo (by omega)
      exact (localGeometry_at valid _ y).2.2.2.2.2 hw.1 hw.2
  | succ col hwest ih =>
      have hzero := (localGeometry_at valid (col + 1) row).2.2.2.1
      rw [free (col + 1) (by omega) heast] at hzero
      have hdiff := CycleShade.faceHeight_sub_left shaded cycle valid
        (column := col + 1) (offset := row - quarterSouth south) (by omega) heast
      rw [Nat.add_sub_cancel, Nat.add_sub_of_le hsouth, ih (by omega), hzero.1] at hdiff
      omega

/-- A finite run of zero-weight steps leaves an integer potential unchanged. -/
private theorem potential_eq_of_zero_steps
    {potential weight : Nat → Int} {start finish : Nat}
    (startLeFinish : start ≤ finish)
    (step : ∀ position, start < position → position ≤ finish →
      potential position = potential (position - 1) + weight position)
    (zero : ∀ position, start < position → position ≤ finish → weight position = 0) :
    potential finish = potential start := by
  induction finish, startLeFinish using Nat.le_induction with
  | base => rfl
  | succ finish _ ih =>
      rw [step (finish + 1) (by omega) le_rfl, zero (finish + 1) (by omega) le_rfl,
        Nat.add_sub_cancel, add_zero]
      exact ih (fun p lo hi => step p lo (by omega)) (fun p lo hi => zero p lo (by omega))

/-- Combine nearest-boundary search with the common unit-height argument.
The caller supplies one axis's selected directions, local weights, potential,
and the facts that the potential is one on the free line and positive inside
the surrounding board. -/
private theorem boundary_of_unit_height
    {Direction : Type} {selected : Nat → Option Direction}
    {primary secondary potential : Nat → Nat → Int}
    {lower point upper scanCoordinate beforeFinish : Nat}
    {after before rejectedAfter rejectedBefore : Direction}
    (witness : ∃ boundary, lower < boundary ∧ boundary < upper ∧ selected boundary ≠ none)
    (directionsAfter : ∀ direction, direction = after ∨ direction = rejectedAfter)
    (directionsBefore : ∀ direction, direction = before ∨ direction = rejectedBefore)
    (scanPositive : 0 < scanCoordinate)
    (pointInside : lower < point ∧ point < upper)
    (beforeFinishLe : beforeFinish ≤ point)
    (boundaryLeBeforeFinish : ∀ boundary,
      lower < boundary → boundary < point → boundary ≤ beforeFinish)
    (rejectedAfterWeight : ∀ boundary, selected boundary = some rejectedAfter →
      primary scanCoordinate boundary = -1 ∨ secondary scanCoordinate boundary = -1)
    (rejectedBeforeWeight : ∀ boundary, selected boundary = some rejectedBefore →
      primary scanCoordinate boundary = 1 ∨ secondary scanCoordinate boundary = 1)
    (shared : ∀ scan position, primary scan position = secondary (scan + 1) position)
    (pointHeight : ∀ scan, scan = scanCoordinate ∨ scan + 1 = scanCoordinate →
      potential scan point = 1)
    (beforeHeight : ∀ scan, scan = scanCoordinate ∨ scan + 1 = scanCoordinate →
      potential scan beforeFinish = 1)
    (step : ∀ scan position, scan = scanCoordinate ∨ scan + 1 = scanCoordinate →
      lower < position → position < upper →
      potential scan position = potential scan (position - 1) + primary scan position)
    (zeroWeights : ∀ position, selected position = none →
      primary scanCoordinate position = 0 ∧ secondary scanCoordinate position = 0)
    (positive : ∀ scan position, scan = scanCoordinate ∨ scan + 1 = scanCoordinate →
      lower ≤ position → position < upper → 1 ≤ potential scan position) :
    selected point ≠ none ∨
      (∃ boundary, point < boundary ∧ boundary < upper ∧ selected boundary = some after ∧
        ∀ value, point < value → value < boundary → selected value = none) ∨
      (∃ boundary, lower < boundary ∧ boundary < point ∧ selected boundary = some before ∧
        ∀ value, boundary < value → value < point → selected value = none) := by
  by_cases atPoint : selected point ≠ none
  · exact Or.inl atPoint
  have pointClear : selected point = none := not_ne_iff.mp atPoint
  have pickScan {pos : Nat} {w : Int}
      (h : primary scanCoordinate pos = w ∨ secondary scanCoordinate pos = w) :
      ∃ scan, (scan = scanCoordinate ∨ scan + 1 = scanCoordinate) ∧ primary scan pos = w ∧
        ∀ other, selected other = none → primary scan other = 0 := h.elim
    (fun hp => ⟨scanCoordinate, Or.inl rfl, hp, fun _ hz => (zeroWeights _ hz).1⟩)
    (fun hs => have hc : scanCoordinate - 1 + 1 = scanCoordinate := by omega
      ⟨scanCoordinate - 1, Or.inr hc, by rwa [shared, hc],
        fun _ hz => (shared _ _).trans (hc ▸ (zeroWeights _ hz).2)⟩)
  rcases witness with ⟨boundary, hlo, hhi, hsel⟩
  rcases lt_trichotomy point boundary with hlt | rfl | hgt
  · rcases Nat.exists_least_between (P := fun v => selected v ≠ none) hlt hsel with
      ⟨first, hpf, _, hfsel, hbet⟩
    have clear := fun v lo hi => not_ne_iff.mp (hbet v lo hi)
    refine Or.inr (Or.inl ⟨first, hpf, by omega, ?_, clear⟩)
    rcases hval : selected first with _ | d
    · exact (hfsel hval).elim
    rcases directionsAfter d with rfl | rfl
    · rfl
    obtain ⟨scan, hsc, hw, hz⟩ := pickScan (rejectedAfterWeight first hval)
    have := potential_eq_of_zero_steps (potential := potential scan) (weight := primary scan)
      (start := point) (finish := first - 1) (by omega)
      (fun p lo hi => step scan p hsc (by omega) (by omega))
      (fun p lo hi => hz p (clear p lo (by omega)))
    have := step scan first hsc (by omega) (by omega)
    have := positive scan first hsc (by omega) (by omega)
    have := pointHeight scan hsc
    omega
  · exact (hsel pointClear).elim
  · rcases Nat.exists_greatest_between (P := fun v => selected v ≠ none)
        (Nat.le_sub_one_of_lt hgt) hsel with ⟨last, _, _, hlsel, hbet⟩
    have clear := fun v lo hi => not_ne_iff.mp (hbet v lo (Nat.le_sub_one_of_lt hi))
    refine Or.inr (Or.inr ⟨last, by omega, by omega, ?_, clear⟩)
    rcases hval : selected last with _ | d
    · exact (hlsel hval).elim
    rcases directionsBefore d with rfl | rfl
    · rfl
    obtain ⟨scan, hsc, hw, hz⟩ := pickScan (rejectedBeforeWeight last hval)
    have := potential_eq_of_zero_steps (potential := potential scan) (weight := primary scan)
      (start := last) (finish := beforeFinish) (boundaryLeBeforeFinish last (by omega) (by omega))
      (fun p lo hi => step scan p hsc (by omega) (by omega))
      (fun p lo hi => hz p (if heq : p = point then heq ▸ pointClear else clear p lo (by omega)))
    have := step scan last hsc (by omega) (by omega)
    have := positive scan (last - 1) hsc (by omega) (by omega)
    have := beforeHeight scan hsc
    omega

/-- A valid light Robinson board has the outward-facing nearest boundaries
required by the obstruction-signal argument. -/
theorem CycleShade.geometry
    (shaded : CycleShade stateGrid west east south north .light)
    (cycle : CycleOn indexGrid west east south north)
    (valid : ValidShadeGrid indexGrid stateGrid) :
    Geometry indexGrid stateGrid west east south north where
  verticalBoundary := by
    intro column row hwest heast hsouth hnorth free notFree
    simp only [IsFreeColumn, not_forall, exists_prop] at notFree
    have hscan {s : Nat} (hs : s = column ∨ s + 1 = column) :
        quarterWest west ≤ s ∧ s < quarterEast east := by rcases hs with rfl | rfl <;> omega
    have height scan (hs : scan = column ∨ scan + 1 = column) :=
      CycleShade.faceHeight_eq_one_of_freeRow shaded cycle valid
        (hscan hs).1 (hscan hs).2 hsouth.le hnorth free
    have hloc (p) := (localGeometry_at valid column p).2.2.1
    refine boundary_of_unit_height (rejectedAfter := .south) (rejectedBefore := .north)
      (potential := fun s y => faceHeight stateGrid s (quarterSouth south) (y - quarterSouth south))
      notFree (by rintro (_ | _) <;> simp) (by rintro (_ | _) <;> simp) (by omega) ⟨hsouth, hnorth⟩
      le_rfl (fun _ _ => le_of_lt) (fun b hb => by simpa [hb] using hloc b)
      (fun b hb => by simpa [hb] using hloc b) valid.rightWeightAt_eq_leftWeightAt_succ
      height height (fun s p _ hp _ => by
        rw [show p - quarterSouth south = p - 1 - quarterSouth south + 1 by omega, faceHeight,
          show quarterSouth south + (p - 1 - quarterSouth south) + 1 = p by omega])
      (fun p hp => by simpa [hp] using hloc p)
      (fun _ p hs => CycleShade.one_le_faceHeight_at shaded cycle valid
        (hscan hs).1 (hscan hs).2 (row := p))
  horizontalBoundary := by
    intro column row hwest heast hsouth hnorth free notFree
    simp only [IsFreeRow, not_forall, exists_prop] at notFree
    have hscan {s : Nat} (hs : s = row ∨ s + 1 = row) :
        quarterSouth south ≤ s ∧ s < quarterNorth north := by rcases hs with rfl | rfl <;> omega
    have hloc (p) := (localGeometry_at valid p row).2.2.2.1
    have hfree (y) (lo : quarterSouth south < y) (hi : y < quarterNorth north) :
        rightWeightAt stateGrid column y = 0 ∧ leftWeightAt stateGrid column y = 0 := by
      simpa [free y lo hi] using (localGeometry_at valid column y).2.2.1
    refine boundary_of_unit_height (rejectedAfter := .west) (rejectedBefore := .east)
      (primary := fun s x => upWeightAt stateGrid x s)
      (secondary := fun s x => downWeightAt stateGrid x s)
      (potential := fun s x => faceHeight stateGrid x (quarterSouth south) (s - quarterSouth south))
      notFree (by rintro (_ | _) <;> simp) (by rintro (_ | _) <;> simp) (by omega) ⟨hwest, heast⟩
      (Nat.sub_le _ _) (fun _ _ bp => Nat.le_sub_one_of_lt bp)
      (fun b hb => by simpa [hb] using hloc b) (fun b hb => by simpa [hb] using hloc b)
      (fun s x => valid.upWeightAt_eq_downWeightAt_succ x s)
      (fun _ _ => shaded.faceHeight_eq_one_of_right_zero cycle valid hwest.le heast
        fun y lo _ => (hfree y lo (by omega)).1)
      (fun _ _ => shaded.faceHeight_eq_one_of_right_zero cycle valid (by omega) (by omega)
        fun y lo _ => (show rightWeightAt stateGrid (column - 1) y = leftWeightAt stateGrid column y
          by simpa [Nat.sub_add_cancel (show 1 ≤ column by omega)] using
            valid.rightWeightAt_eq_leftWeightAt_succ (column - 1) y).trans
          (hfree y lo (by omega)).2)
      (fun s p hs hp hpe => by
        have hd := CycleShade.faceHeight_sub_left shaded cycle valid
          (offset := s - quarterSouth south) hp hpe
        rw [Nat.add_sub_of_le (hscan hs).1] at hd
        omega)
      (fun p hp => by simpa [hp] using hloc p)
      (fun _ p hs hw he => CycleShade.one_le_faceHeight_at shaded cycle valid
        hw he (hscan hs).1 (hscan hs).2)

end Cslib.WangTile.Robinson
