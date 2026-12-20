/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Layout.GdsRecord
public import CslibFrontier.Languages.Layout.ShapeNets

/-!
# Checked decoding of GDSII elements

A GDSII library is a list of *structures* (cells). A structure holds elements: shapes on layers
(`BOUNDARY`, `PATH`), references to other structures (`SREF`, `AREF`), each placed by a
transformation, and labels (`TEXT`). This file decodes the records of `Cslib.Layout.Gds.read`
into structures with exact integer arithmetic, checking a subset of the record grammar (Calma
GDSII stream 6.0) and failing closed, with an error message, on anything else.

* **Records**: every record must have the data type and data length of its record type
  (`Cslib.Layout.Gds.recordOk`; markers carry no data), records come in the order of the
  grammar, and the fields of an element come in the grammar's order, each at most once, with the
  required ones present.
* **Boundaries** must be rectangles (`Cslib.Layout.Gds.rectOfPolygon_spec`: the rectangle's
  corners are the polygon's vertices).
* **Paths** must have horizontal or vertical segments that do not turn back, an even positive
  width, path type 0, 2 or 4, and end segments long enough for their end type. Their rectangles
  are exactly their outline: the points within the half-width of the adjusted centre line
  (`Cslib.Layout.Gds.mem_pathRects`), or across a straight path's extended segment
  (`Cslib.Layout.Gds.mem_straightRect`).
* **References** must have magnification `1`, an angle that is a multiple of 90 degrees and no
  absolute flags; an `AREF` becomes one reference per array element. The placement is a
  `Cslib.Layout.Trans` (mirror, quarter turns, offset), which hierarchy flattening interprets.
* **Labels** (`TEXT`) are checked like the other elements (fields, one `XY` point, `MAG` and
  `ANGLE` only with `STRANS`) and skipped.

Decoded shapes have positive width and height (`Cslib.Layout.Gds.proper_of_decode`).

## Main definitions

* `Cslib.Layout.Trans`, `Cslib.Layout.Gds.Ref`, `Cslib.Layout.Gds.Cell`,
  `Cslib.Layout.Gds.Library`: placements, references, structures and libraries.
* `Cslib.Layout.Gds.decode`: the decoder.
* `Cslib.Layout.Gds.pathRects`, `Cslib.Layout.Gds.straightRect`: the rectangles of a path.

## Main results

* `Cslib.Layout.Gds.rectOfPolygon_spec`, `Cslib.Layout.Gds.mem_pathRects`,
  `Cslib.Layout.Gds.mem_straightRect`: the rectangles of a boundary and of a path cover
  exactly the element's area.
* `Cslib.Layout.Gds.proper_of_decode`: decoded shapes are not inverted or degenerate.
* `Cslib.Layout.Gds.layerKey_inj`: layer numbers tell layer and data type pairs apart.

## Implementation notes

The section is `@[expose]`: clients evaluate `decode` on concrete streams with
`decide +kernel` in other modules, which needs every definition it calls to unfold there.

The outline of a path is a model: the points within the half-width of the centre line with
adjusted ends (`Cslib.Layout.Gds.adjustEnds`), as for horizontal and vertical segments with
right-angle or straight joins. Paths outside the supported subset are rejected rather than
approximated.
-/

@[expose] public section

namespace Cslib.Layout

/-! ### Rectangles grown around segments -/

namespace Rect

/-- A rectangle grown by `h` on every side. -/
def expand (h : Int) (r : Rect) : Rect := ⟨r.x0 - h, r.y0 - h, r.x1 + h, r.y1 + h⟩

end Rect

/-- The point `p` is within `h` of the point `c` in each coordinate. -/
def Near (h : Int) (p c : Int × Int) : Prop :=
  c.1 - h ≤ p.1 ∧ p.1 ≤ c.1 + h ∧ c.2 - h ≤ p.2 ∧ p.2 ≤ c.2 + h

/-- **Growing a rectangle** by `h ≥ 0` gives the points within `h` of one of its points, for a
rectangle that is not inverted. -/
theorem Rect.mem_expand_iff {r : Rect} (hr : r.x0 ≤ r.x1 ∧ r.y0 ≤ r.y1) {h : Int} (hh : 0 ≤ h)
    (p : Int × Int) : (r.expand h).Mem p ↔ ∃ c, r.Mem c ∧ Near h p c := by
  constructor
  · intro hp
    refine ⟨(max r.x0 (min p.1 r.x1), max r.y0 (min p.2 r.y1)), ?_⟩
    simp only [Rect.Mem, Rect.expand, Near] at hp ⊢
    simp only [Int.min_def, Int.max_def]
    split_ifs <;> omega
  · rintro ⟨c, hc, hn⟩
    simp only [Rect.Mem, Rect.expand, Near] at hc hn ⊢
    omega

/-- The box spanned by two points: for a horizontal or vertical segment, its points
(`Cslib.Layout.mem_segBox_iff`). -/
def segBox (a b : Int × Int) : Rect := ⟨min a.1 b.1, min a.2 b.2, max a.1 b.1, max a.2 b.2⟩

/-- A segment box is not inverted. -/
theorem segBox_wf (a b : Int × Int) : (segBox a b).x0 ≤ (segBox a b).x1 ∧
    (segBox a b).y0 ≤ (segBox a b).y1 := by
  simp only [segBox, Int.min_def, Int.max_def]
  split_ifs <;> omega

/-- `c` lies on the horizontal or vertical segment from `a` to `b`. -/
def OnSeg (a b c : Int × Int) : Prop :=
  (a.2 = b.2 ∧ c.2 = a.2 ∧ min a.1 b.1 ≤ c.1 ∧ c.1 ≤ max a.1 b.1) ∨
    (a.1 = b.1 ∧ c.1 = a.1 ∧ min a.2 b.2 ≤ c.2 ∧ c.2 ≤ max a.2 b.2)

/-- The box of a horizontal or vertical segment is the segment. -/
theorem mem_segBox_iff {a b : Int × Int} (h : a.1 = b.1 ∨ a.2 = b.2) (c : Int × Int) :
    (segBox a b).Mem c ↔ OnSeg a b c := by
  simp only [Rect.Mem, segBox, OnSeg, Int.min_def, Int.max_def]
  split_ifs <;> omega

/-- A transformation of the plane as in a GDSII reference: mirror in the x-axis (if `mirror`),
then `rot` quarter turns counterclockwise, then translate by `off`. -/
structure Trans where
  /-- Mirror in the x-axis first. -/
  mirror : Bool
  /-- Quarter turns counterclockwise (taken modulo 4). -/
  rot : Nat
  /-- The translation, applied last. -/
  off : Int × Int
  deriving DecidableEq, Repr

namespace Gds

/-! ### Structures -/

/-- A reference to the structure `name`, placed by `trans`. -/
structure Ref where
  /-- The name of the referenced structure. -/
  name : List UInt8
  /-- The placement. -/
  trans : Trans
  deriving DecidableEq, Repr

/-- A structure: its name, its shapes (layer and rectangle) and its references. -/
structure Cell where
  /-- The structure name (without padding). -/
  name : List UInt8
  /-- The shapes, in the structure's coordinates. -/
  shapes : List LayerRect
  /-- The references to other structures. -/
  refs : List Ref
  deriving DecidableEq, Repr

/-- A library: the data of its `UNITS` record (two 8-byte reals, kept as bytes) and its
structures in the order of the stream. -/
structure Library where
  /-- The 16 data bytes of the `UNITS` record. -/
  units : List UInt8
  /-- The structures. -/
  cells : List Cell
  deriving DecidableEq, Repr

/-- The layer number of the layer `layer` and data type `datatype`: `layer * 65536 + datatype`.
Pairs with data types below `65536` get distinct numbers (`Cslib.Layout.Gds.layerKey_inj`);
the decoder reads both from non-negative 2-byte integers, which are below `2 ^ 15`
(`Cslib.Layout.Gds.natInt16_lt`). -/
def layerKey (layer datatype : Nat) : Nat := layer * 65536 + datatype

/-- Distinct layer and data type pairs have distinct layer numbers, for data types below
`65536`. -/
theorem layerKey_inj {l l' d d' : Nat} (hd : d < 65536) (hd' : d' < 65536) :
    layerKey l d = layerKey l' d' ↔ l = l' ∧ d = d' := by
  unfold layerKey
  constructor
  · intro h; omega
  · rintro ⟨rfl, rfl⟩; rfl

/-! ### Records of the supported grammar -/

/-- The data type and the data length (`none`: any length, read by the field's reader) of each
supported record type; `none` for an unsupported record type. -/
def recordShape : Nat → Option (Nat × Option Nat)
  | 0x00 => some (2, some 2)
  | 0x01 => some (2, some 24)
  | 0x02 => some (6, none)
  | 0x03 => some (5, some 16)
  | 0x04 => some (0, some 0)
  | 0x05 => some (2, some 24)
  | 0x06 => some (6, none)
  | 0x07 => some (0, some 0)
  | 0x08 | 0x09 | 0x0A | 0x0B | 0x0C | 0x11 => some (0, some 0)
  | 0x0D | 0x0E | 0x16 | 0x21 => some (2, some 2)
  | 0x0F | 0x30 | 0x31 => some (3, some 4)
  | 0x10 => some (3, none)
  | 0x12 | 0x19 => some (6, none)
  | 0x13 => some (2, some 4)
  | 0x17 | 0x1A => some (1, some 2)
  | 0x1B | 0x1C => some (5, some 8)
  | _ => none

/-- A record has the data type and data length of its record type: `HEADER` (2-byte integer),
`BGNLIB` and `BGNSTR` (twelve 2-byte integers), `UNITS` (two 8-byte reals), the markers
`ENDLIB`, `ENDSTR`, `BOUNDARY`, `PATH`, `SREF`, `AREF`, `TEXT`, `ENDEL` (no data), and so on. -/
def recordOk (r : Record) : Bool :=
  match recordShape r.rtype.toNat with
  | some (dt, len) => r.dtype.toNat == dt && len.all (· == r.data.length)
  | none => false

/-! ### Decoding elements -/

/-- The fields of an element read so far. -/
structure ElemFields where
  /-- The record type that opened the element (`BOUNDARY`, `PATH`, `SREF`, `AREF`, `TEXT`). -/
  kind : Nat
  /-- The least position (`Cslib.Layout.Gds.fieldRank`) the next field may have. -/
  next : Nat := 0
  /-- The record types of the fields read. -/
  seen : List Nat := []
  /-- `LAYER`. -/
  layer : Option Nat := none
  /-- `DATATYPE`. -/
  datatype : Option Nat := none
  /-- `WIDTH`. -/
  width : Option Int := none
  /-- `PATHTYPE`. -/
  pathtype : Option Int := none
  /-- `BGNEXTN`. -/
  bgnextn : Option Int := none
  /-- `ENDEXTN`. -/
  endextn : Option Int := none
  /-- `SNAME`. -/
  sname : Option (List UInt8) := none
  /-- `STRANS` (two bytes of flags). -/
  strans : Option (List UInt8) := none
  /-- `MAG` (an 8-byte real, as bytes). -/
  mag : Option (List UInt8) := none
  /-- `ANGLE` (an 8-byte real, as bytes). -/
  angle : Option (List UInt8) := none
  /-- `COLROW`. -/
  colrow : Option (List Int) := none
  /-- `XY`. -/
  xy : Option (List (Int × Int)) := none
  deriving Repr

/-- A name without its trailing zero padding. -/
def stripName (bs : List UInt8) : List UInt8 := (bs.reverse.dropWhile (· == 0)).reverse

/-- The only 2-byte integer of a data field. -/
def oneInt16 (what : String) (data : List UInt8) : Except String Int :=
  match int16s data with
  | some [z] => .ok z
  | _ => .error s!"{what}: expected one 2-byte integer"

/-- The only 4-byte integer of a data field. -/
def oneInt32 (what : String) (data : List UInt8) : Except String Int :=
  match int32s data with
  | some [z] => .ok z
  | _ => .error s!"{what}: expected one 4-byte integer"

/-- A non-negative 2-byte integer. -/
def natInt16 (what : String) (data : List UInt8) : Except String Nat :=
  match oneInt16 what data with
  | .ok z => if 0 ≤ z then .ok z.toNat else .error s!"{what}: negative"
  | .error e => .error e

private theorem int16Of_lt (a b : UInt8) : int16Of a b < 2 ^ 15 := by
  have := a.toNat_lt; have := b.toNat_lt
  unfold int16Of; dsimp only; split <;> omega

private theorem int16s_lt : ∀ {bs : List UInt8} {zs : List Int}, int16s bs = some zs →
    ∀ z ∈ zs, z < 2 ^ 15
  | [], zs, h => by simp only [int16s, Option.some.injEq] at h; subst h; simp
  | a :: b :: rest, zs, h => by
    simp only [int16s] at h
    obtain ⟨zs', h', rfl⟩ := Option.map_eq_some_iff.mp h
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact int16Of_lt a b
    · exact int16s_lt h' z hz
  | [_], _, h => by simp [int16s] at h

/-- A non-negative 2-byte integer is below `2 ^ 15`. -/
theorem natInt16_lt {what : String} {data : List UInt8} {n : Nat}
    (h : natInt16 what data = .ok n) : n < 2 ^ 15 := by
  unfold natInt16 at h
  split at h
  · rename_i z hz
    split_ifs at h with h0
    · simp only [Except.ok.injEq] at h
      subst h
      unfold oneInt16 at hz
      split at hz
      · rename_i z' hzs
        simp only [Except.ok.injEq] at hz
        subst hz
        have := int16s_lt hzs z' (by simp)
        omega
      · cases hz
  · cases h

/-- The position of a field in its element's record order (Calma GDSII stream 6.0, restricted
to the supported fields), for each supported element kind; fields must come in increasing
position, so each at most once. -/
def fieldRank (kind rt : Nat) : Option Nat :=
  match kind with
  | 0x08 => [0x0D, 0x0E, 0x10].idxOf? rt
  | 0x09 => [0x0D, 0x0E, 0x21, 0x0F, 0x30, 0x31, 0x10].idxOf? rt
  | 0x0A => [0x12, 0x1A, 0x1B, 0x1C, 0x10].idxOf? rt
  | 0x0B => [0x12, 0x1A, 0x1B, 0x1C, 0x13, 0x10].idxOf? rt
  | 0x0C => [0x0D, 0x16, 0x17, 0x21, 0x0F, 0x1A, 0x1B, 0x1C, 0x10, 0x19].idxOf? rt
  | _ => none

/-- The fields each element kind must have. -/
def required : Nat → List Nat
  | 0x08 => [0x0D, 0x0E, 0x10]
  | 0x09 => [0x0D, 0x0E, 0x0F, 0x10]
  | 0x0A => [0x12, 0x10]
  | 0x0B => [0x12, 0x13, 0x10]
  | 0x0C => [0x0D, 0x16, 0x10, 0x19]
  | _ => []

/-- Read one field record of an element: it must be a field of the element's kind, after the
fields already read. `TEXT` fields are checked for order and shape (`XY` is one point) but
not kept. -/
def addField (e : ElemFields) (r : Record) : Except String ElemFields := do
  let rt := r.rtype.toNat
  let some k := fieldRank e.kind rt | throw s!"record type {rt} not allowed in element {e.kind}"
  if k < e.next then throw s!"record type {rt} out of order or repeated in element {e.kind}"
  let e := { e with next := k + 1, seen := rt :: e.seen }
  if e.kind == 0x0C then
    if rt == 0x10 && (points r.data).map List.length != some 1 then
      throw "TEXT: XY must be one point"
    return e
  match rt with
  | 0x0D => return { e with layer := some (← natInt16 "LAYER" r.data) }
  | 0x0E => return { e with datatype := some (← natInt16 "DATATYPE" r.data) }
  | 0x0F => return { e with width := some (← oneInt32 "WIDTH" r.data) }
  | 0x21 => return { e with pathtype := some (← oneInt16 "PATHTYPE" r.data) }
  | 0x30 => return { e with bgnextn := some (← oneInt32 "BGNEXTN" r.data) }
  | 0x31 => return { e with endextn := some (← oneInt32 "ENDEXTN" r.data) }
  | 0x12 => return { e with sname := some (stripName r.data) }
  | 0x1A => return { e with strans := some r.data }
  | 0x1B => return { e with mag := some r.data }
  | 0x1C => return { e with angle := some r.data }
  | 0x13 =>
    match int16s r.data with
    | some cr => return { e with colrow := some cr }
    | none => throw "COLROW: expected 2-byte integers"
  | 0x10 =>
    match points r.data with
    | some ps => return { e with xy := some ps }
    | none => throw "XY: expected pairs of 4-byte integers"
  | _ => throw s!"record type {rt} not allowed in an element"

/-! ### Boundaries -/

/-- The rectangle of a closed polygon of five points (the first repeated last) whose edges
alternate between horizontal and vertical and that has positive width and height. -/
def rectOfPolygon : List (Int × Int) → Option Rect
  | [p0, p1, p2, p3, p4] =>
    if p4 = p0 ∧ p0.1 ≠ p2.1 ∧ p0.2 ≠ p2.2 ∧
        ((p1.1 = p2.1 ∧ p1.2 = p0.2 ∧ p3.1 = p0.1 ∧ p3.2 = p2.2) ∨
          (p1.1 = p0.1 ∧ p1.2 = p2.2 ∧ p3.1 = p2.1 ∧ p3.2 = p0.2)) then
      some ⟨min p0.1 p2.1, min p0.2 p2.2, max p0.1 p2.1, max p0.2 p2.2⟩
    else none
  | _ => none

/-- **A boundary rectangle is its polygon**: the rectangle has positive width and height, every
vertex of the polygon is one of its corners, and every corner is a vertex. -/
theorem rectOfPolygon_spec {ps : List (Int × Int)} {r : Rect} (h : rectOfPolygon ps = some r) :
    r.x0 < r.x1 ∧ r.y0 < r.y1 ∧
      (∀ p ∈ ps, (p.1 = r.x0 ∨ p.1 = r.x1) ∧ (p.2 = r.y0 ∨ p.2 = r.y1)) ∧
      ∀ x ∈ [r.x0, r.x1], ∀ y ∈ [r.y0, r.y1], (x, y) ∈ ps := by
  match ps, h with
  | [⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩], h =>
    simp only [rectOfPolygon] at h
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    simp only [Prod.mk.injEq, ne_eq] at hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
      Prod.mk.injEq, Int.min_def, Int.max_def]
    split_ifs <;> omega

/-! ### Paths -/

/-- The unit step from `a` toward `b`, on a horizontal or vertical segment. -/
def unitStep (a b : Int × Int) : Int × Int := (Int.sign (b.1 - a.1), Int.sign (b.2 - a.2))

/-- The point `a` moved by `s` steps `d`. -/
def moveBy (s : Int) (a d : Int × Int) : Int × Int := (a.1 + s * d.1, a.2 + s * d.2)

/-- A segment of a polyline, from `start` to `stop`. -/
structure Seg where
  /-- The first point. -/
  start : Int × Int
  /-- The last point. -/
  stop : Int × Int
  deriving DecidableEq, Repr

/-- The segments of a polyline, as pairs of consecutive points. -/
def segs (ps : List (Int × Int)) : List Seg := List.zipWith Seg.mk ps ps.tail

/-- **The centre line of a path's outline.** For a path of half-width `h` with end extensions
`e0` (start) and `e1` (end), the first point is moved by `h - e0` toward the second and the last
point by `h - e1` toward the one before it. With horizontal and vertical segments, the outline
of the path is the set of points within `h` (in each coordinate) of this centre line: a flush
end (`e = 0`) stops at its end point, an end extended by the half-width (`e = h`, path type 2)
keeps its point, and a right-angle turn gets its corner square. -/
def adjustEnds (h e0 e1 : Int) : List (Int × Int) → List (Int × Int)
  | [a, b] => [moveBy (h - e0) a (unitStep a b), moveBy (h - e1) b (unitStep b a)]
  | a :: b :: rest =>
    let ps := moveBy (h - e0) a (unitStep a b) :: b :: rest
    match ps.reverse with
    | z :: y :: rest' => (moveBy (h - e1) z (unitStep z y) :: y :: rest').reverse
    | _ => ps
  | ps => ps

/-- A segment is horizontal or vertical and not a point. -/
def axisSeg (s : Seg) : Bool := (s.start.1 == s.stop.1) != (s.start.2 == s.stop.2)

/-- Two consecutive segments `a → b → c` turn back on themselves. -/
def reverses (a b c : Int × Int) : Bool :=
  decide ((b.1 - a.1) * (c.1 - b.1) < 0 ∨ (b.2 - a.2) * (c.2 - b.2) < 0)

/-- A segment of the adjusted centre line keeps the direction of its segment (it may shrink to
a point, but not turn around). -/
def keepsDir (s t : Seg) : Bool :=
  decide (0 ≤ (t.stop.1 - t.start.1) * (s.stop.1 - s.start.1) +
      (t.stop.2 - t.start.2) * (s.stop.2 - s.start.2)) &&
    (t.start.1 == t.stop.1 || t.start.2 == t.stop.2)

/-- Two consecutive segments of the polyline turn back on themselves. -/
def turnsBack : List (Int × Int) → Bool
  | a :: b :: c :: rest => reverses a b c || turnsBack (b :: c :: rest)
  | _ => false

/-- The rectangles of a path of half-width `h` with at least two segments through `ps` with end
extensions `e0` and `e1`: the boxes of the segments of the adjusted centre line
(`Cslib.Layout.Gds.adjustEnds`), grown by `h`. Rejected unless every segment is horizontal or
vertical and not a point, no two consecutive segments turn back, and the adjusted centre line
keeps the direction of every segment (so each end segment is long enough for its end type). -/
def pathRects (h e0 e1 : Int) (ps : List (Int × Int)) : Option (List Rect) :=
  let q := adjustEnds h e0 e1 ps
  if decide (0 < h) && 3 ≤ ps.length && (segs ps).all axisSeg &&
      !turnsBack ps &&
      (List.zipWith keepsDir (segs ps) (segs q)).all id &&
      (segs q).all (fun t => t.start.1 == t.stop.1 || t.start.2 == t.stop.2) then
    some ((segs q).map fun t => (segBox t.start t.stop).expand h)
  else none

/-- **The rectangles of a path are its outline**: a point lies in one of them exactly when it is
within `h` (in each coordinate) of a point of a segment of the adjusted centre line. -/
theorem mem_pathRects {h e0 e1 : Int} {ps : List (Int × Int)} {rs : List Rect}
    (hp : pathRects h e0 e1 ps = some rs) (p : Int × Int) :
    (∃ r ∈ rs, r.Mem p) ↔
      ∃ t ∈ segs (adjustEnds h e0 e1 ps), ∃ c, OnSeg t.start t.stop c ∧ Near h p c := by
  unfold pathRects at hp
  dsimp only at hp
  split_ifs at hp with hc
  simp only [Option.some.injEq] at hp
  subst hp
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hpos, -⟩, -⟩, -⟩, -⟩, hax⟩ := hc
  simp only [List.mem_map, exists_exists_and_eq_and]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  rw [Rect.mem_expand_iff (segBox_wf t.start t.stop) (by omega)]
  refine exists_congr fun c => and_congr_left fun _ => ?_
  exact mem_segBox_iff (by simpa using hax t ht) c

/-- A shape with positive width and height. -/
def Proper (s : LayerRect) : Prop := s.box.x0 < s.box.x1 ∧ s.box.y0 < s.box.y1

private theorem proper_expand {h : Int} (hh : 1 ≤ h) (a b : Int × Int) (l : Nat) :
    Proper ⟨l, (segBox a b).expand h⟩ := by
  simp only [Proper, Rect.expand, segBox, Int.min_def, Int.max_def]
  split_ifs <;> omega

/-- The ends of the straight path from `a` to `b` extended by `e0` beyond `a` and `e1` beyond
`b`. -/
def extendSeg (e0 e1 : Int) (a b : Int × Int) : (Int × Int) × (Int × Int) :=
  (moveBy (-e0) a (unitStep a b), moveBy (-e1) b (unitStep b a))

/-- A rectangle grown by `h` across a horizontal (`horiz`) or vertical direction only. -/
def growAcross (h : Int) (horiz : Bool) (r : Rect) : Rect :=
  if horiz then ⟨r.x0, r.y0 - h, r.x1, r.y1 + h⟩ else ⟨r.x0 - h, r.y0, r.x1 + h, r.y1⟩

/-- `p` is across from `c`, within `h`, for a horizontal (`horiz`) or vertical segment: above
or below `c` for a horizontal one, beside it for a vertical one. -/
def Across (h : Int) (horiz : Bool) (p c : Int × Int) : Prop :=
  if horiz then p.1 = c.1 ∧ c.2 - h ≤ p.2 ∧ p.2 ≤ c.2 + h
  else p.2 = c.2 ∧ c.1 - h ≤ p.1 ∧ p.1 ≤ c.1 + h

/-- Growing across gives the points across from a point of the rectangle. -/
theorem mem_growAcross_iff {r : Rect} (hr : r.x0 ≤ r.x1 ∧ r.y0 ≤ r.y1) {h : Int}
    (hh : 0 ≤ h) (horiz : Bool) (p : Int × Int) :
    (growAcross h horiz r).Mem p ↔ ∃ c, r.Mem c ∧ Across h horiz p c := by
  cases horiz
  · simp only [growAcross, Across, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hp
      refine ⟨(max r.x0 (min p.1 r.x1), p.2), ?_⟩
      simp only [Rect.Mem, true_and] at hp ⊢
      simp only [Int.min_def, Int.max_def]
      split_ifs <;> omega
    · rintro ⟨c, hc, hn⟩
      simp only [Rect.Mem] at hc hn ⊢
      omega
  · simp only [growAcross, Across, ↓reduceIte]
    constructor
    · intro hp
      refine ⟨(p.1, max r.y0 (min p.2 r.y1)), ?_⟩
      simp only [Rect.Mem, true_and] at hp ⊢
      simp only [Int.min_def, Int.max_def]
      split_ifs <;> omega
    · rintro ⟨c, hc, hn⟩
      simp only [Rect.Mem] at hc hn ⊢
      omega

/-- The rectangle of a straight path of half-width `h` from `a` to `b`, given its extended
segment from `u` to `v`. -/
def straightRectOf (h : Int) (a b u v : Int × Int) : Option Rect :=
  if decide (0 < h) && axisSeg ⟨a, b⟩ && keepsDir ⟨a, b⟩ ⟨u, v⟩ && u != v &&
      ((a.2 == b.2) && u.2 == v.2 || !(a.2 == b.2) && u.1 == v.1) then
    some (growAcross h (a.2 == b.2) (segBox u v))
  else none

/-- The rectangle of a straight path (one segment) of half-width `h` from `a` to `b` with end
extensions `e0` and `e1`: the extended segment grown by `h` across it. Rejected unless the
segment is horizontal or vertical and not a point, and the extended segment keeps its direction
and is not a point. -/
def straightRect (h e0 e1 : Int) (a b : Int × Int) : Option Rect :=
  straightRectOf h a b (extendSeg e0 e1 a b).1 (extendSeg e0 e1 a b).2

/-- **The rectangle of a straight path is its outline**: the points across the extended
segment from one of its points, within `h`. -/
theorem mem_straightRect {h e0 e1 : Int} {a b : Int × Int} {r : Rect}
    (hp : straightRect h e0 e1 a b = some r) (p : Int × Int) :
    r.Mem p ↔ ∃ c, OnSeg (extendSeg e0 e1 a b).1 (extendSeg e0 e1 a b).2 c ∧
      Across h (a.2 == b.2) p c := by
  unfold straightRect straightRectOf at hp
  split_ifs at hp with hc
  simp only [Option.some.injEq] at hp
  subst hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hpos, -⟩, -⟩, -⟩, hd⟩ := hc
  rw [mem_growAcross_iff (segBox_wf _ _) (by omega)]
  refine exists_congr fun c => and_congr_left fun _ => mem_segBox_iff ?_ c
  rcases hd with ⟨-, h2⟩ | ⟨-, h1⟩
  · exact .inr h2
  · exact .inl h1

/-- The rectangles of a path: one for a straight path, one per segment otherwise. -/
def pathRectsAll (h e0 e1 : Int) (ps : List (Int × Int)) : Option (List Rect) :=
  match ps with
  | [a, b] => (straightRect h e0 e1 a b).map ([·])
  | _ => pathRects h e0 e1 ps

private theorem proper_box {r : Rect} (h : r.x0 < r.x1 ∧ r.y0 < r.y1) (l : Nat) :
    Proper ⟨l, r⟩ := h

private theorem pathRectsAll_proper {h e0 e1 : Int} {ps : List (Int × Int)}
    {rs : List Rect} (hp : pathRectsAll h e0 e1 ps = some rs) (l : Nat) :
    ∀ r ∈ rs, Proper ⟨l, r⟩ := by
  unfold pathRectsAll at hp
  split at hp
  · rename_i a b
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hp
    simp only [List.mem_singleton, forall_eq]
    unfold straightRect at hr
    generalize (extendSeg e0 e1 a b).1 = u at hr
    generalize (extendSeg e0 e1 a b).2 = v at hr
    unfold straightRectOf at hr
    split_ifs at hr with hc
    simp only [Option.some.injEq] at hr
    subst hr
    obtain ⟨a1, a2⟩ := u
    obtain ⟨b1, b2⟩ := v
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Prod.mk.injEq, Bool.or_eq_true,
      beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hpos, -⟩, -⟩, hne⟩, hd⟩ := hc
    apply proper_box
    by_cases hab : a.2 = b.2
    · have h2 : a2 = b2 := by rcases hd with ⟨-, h⟩ | ⟨h, -⟩ <;> [exact h; exact absurd hab h]
      simp only [growAcross, segBox, hab, beq_self_eq_true, ↓reduceIte, Int.min_def,
        Int.max_def]
      split_ifs <;> omega
    · have h1 : a1 = b1 := by rcases hd with ⟨h, -⟩ | ⟨-, h⟩ <;> [exact absurd h hab; exact h]
      simp only [growAcross, segBox, beq_eq_false_iff_ne.2 hab, Bool.false_eq_true, ↓reduceIte,
        Int.min_def, Int.max_def]
      split_ifs <;> omega
  · unfold pathRects at hp
    dsimp only at hp
    split_ifs at hp with hc
    simp only [Option.some.injEq] at hp
    subst hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hpos, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
    simp only [List.mem_map]
    rintro r ⟨t, -, rfl⟩
    exact proper_expand (by omega) t.start t.stop l

/-- An adjusted centre line has as many points as the path. -/
theorem length_adjustEnds (h e0 e1 : Int) (ps : List (Int × Int)) :
    (adjustEnds h e0 e1 ps).length = ps.length := by
  unfold adjustEnds
  split
  · rfl
  · rename_i a b rest _
    dsimp only
    split
    · rename_i z y rest' hr
      have := congrArg List.length hr
      simp only [List.length_reverse, List.length_cons] at this ⊢
      omega
    · rfl
  · rfl

/-! ### References -/

/-- The 8-byte reals accepted as an angle: `0`, `90`, `180`, `270` degrees, as quarter turns. -/
def quarterTurns (bs : List UInt8) : Option Nat :=
  if bs = [0, 0, 0, 0, 0, 0, 0, 0] then some 0
  else if bs = [0x42, 0x5A, 0, 0, 0, 0, 0, 0] then some 1
  else if bs = [0x42, 0xB4, 0, 0, 0, 0, 0, 0] then some 2
  else if bs = [0x43, 0x10, 0xE0, 0, 0, 0, 0, 0] then some 3
  else none

/-- The transformation of a reference at `origin`, from its `STRANS`, `MAG` and `ANGLE`
fields: only the mirror flag may be set, the magnification must be `1` and the angle a multiple
of 90 degrees (`Cslib.Layout.Gds.finishElem` checks that `MAG` and `ANGLE` come with
`STRANS`). -/
def refTrans (e : ElemFields) (origin : Int × Int) : Except String Trans := do
  let mirror ← match e.strans with
    | none => pure false
    | some [0x80, 0] => pure true
    | some [0, 0] => pure false
    | some _ => throw "STRANS: only the mirror flag is supported"
  match e.mag with
  | none => pure ()
  | some m => if m = [0x41, 0x10, 0, 0, 0, 0, 0, 0] then pure () else
      throw "MAG: only magnification 1 is supported"
  let rot ← match e.angle with
    | none => pure 0
    | some a => match quarterTurns a with
      | some k => pure k
      | none => throw "ANGLE: only multiples of 90 degrees are supported"
  pure ⟨mirror, rot, origin⟩

/-! ### Finishing an element -/

/-- The end extensions of a path of half-width `h`: path type 0 (flush), 2 (extended by the
half-width) or 4 (given extensions, by default 0). -/
def pathEnds (h : Int) (e : ElemFields) : Option (Int × Int) :=
  match e.pathtype.getD 0 with
  | 0 => if e.bgnextn.isNone ∧ e.endextn.isNone then some (0, 0) else none
  | 2 => if e.bgnextn.isNone ∧ e.endextn.isNone then some (h, h) else none
  | 4 => some (e.bgnextn.getD 0, e.endextn.getD 0)
  | _ => none

/-- The shapes of a path on layer `l` of width `w` through `ps`. -/
def pathShapes (e : ElemFields) (l : Nat) (w : Int) (ps : List (Int × Int)) :
    Except String (List LayerRect) :=
  if w ≤ 0 ∨ w % 2 ≠ 0 then .error "PATH: width must be positive and even" else
  match pathEnds (w / 2) e with
  | none => .error "PATH: unsupported path type or extensions"
  | some (e0, e1) =>
    match pathRectsAll (w / 2) e0 e1 ps with
    | some rs => .ok (rs.map fun r => ⟨l, r⟩)
    | none => .error
        "PATH: segments must be axis-parallel and not turn back, and end segments long enough"

/-- The shapes of a finished element (none for references and text). -/
def elemShapes (e : ElemFields) : Except String (List LayerRect) :=
  match e.kind with
  | 0x08 =>
    match e.layer, e.datatype, e.xy with
    | some l, some d, some ps =>
      match rectOfPolygon ps with
      | some r => .ok [⟨layerKey l d, r⟩]
      | none => .error "BOUNDARY: not an axis-parallel rectangle"
    | _, _, _ => .error "BOUNDARY: missing LAYER, DATATYPE or XY"
  | 0x09 =>
    match e.layer, e.datatype, e.xy, e.width with
    | some l, some d, some ps, some w => pathShapes e (layerKey l d) w ps
    | _, _, _, _ => .error "PATH: missing LAYER, DATATYPE, XY or WIDTH"
  | _ => .ok []

/-- The references of a finished element (none for shapes and text). -/
def elemRefs (e : ElemFields) : Except String (List Ref) :=
  match e.kind with
  | 0x0A =>
    match e.sname, e.xy with
    | some n, some [o] => (refTrans e o).map fun t => [⟨n, t⟩]
    | _, _ => .error "SREF: missing SNAME or one XY point"
  | 0x0B =>
    match e.sname, e.xy, e.colrow with
    | some n, some [o, pc, pr], some [cols, rows] => do
      if cols ≤ 0 ∨ rows ≤ 0 then throw "AREF: empty array"
      let dc := pc.1 - o.1; let dc' := pc.2 - o.2
      let dr := pr.1 - o.1; let dr' := pr.2 - o.2
      if dc % cols ≠ 0 ∨ dc' % cols ≠ 0 ∨ dr % rows ≠ 0 ∨ dr' % rows ≠ 0 then
        throw "AREF: the array pitch is not an integer"
      let t ← refTrans e o
      pure <| (List.range rows.toNat).flatMap fun j => (List.range cols.toNat).map fun i =>
        (⟨n, { t with off := (o.1 + i * (dc / cols) + j * (dr / rows),
          o.2 + i * (dc' / cols) + j * (dr' / rows)) }⟩ : Ref)
    | _, _, _ => .error "AREF: missing SNAME, COLROW or three XY points"
  | _ => .ok []

/-- The shapes and references of a finished element, once its required fields are there and
`MAG` or `ANGLE` (of a reference or a label) come with `STRANS`. -/
def finishElem (e : ElemFields) : Except String (List LayerRect × List Ref) := do
  if !(required e.kind).all e.seen.contains then
    throw s!"element {e.kind}: a required field is missing"
  if (e.seen.contains 0x1B || e.seen.contains 0x1C) && !e.seen.contains 0x1A then
    throw s!"element {e.kind}: MAG or ANGLE without STRANS"
  let ss ← elemShapes e
  let rs ← elemRefs e
  pure (ss, rs)

private theorem pathShapes_proper {e : ElemFields} {l : Nat} {w : Int} {ps : List (Int × Int)}
    {ss : List LayerRect} (h : pathShapes e l w ps = .ok ss) : ∀ s ∈ ss, Proper s := by
  unfold pathShapes at h
  by_cases hw : w ≤ 0 ∨ w % 2 ≠ 0
  · simp only [hw, ↓reduceIte] at h; cases h
  · simp only [hw, ↓reduceIte] at h
    split at h
    · cases h
    · split at h
      · rename_i rs hrs
        simp only [Except.ok.injEq] at h
        subst h
        simp only [List.mem_map]
        rintro s ⟨r, hr, rfl⟩
        exact pathRectsAll_proper hrs l r hr
      · cases h

private theorem elemShapes_proper {e : ElemFields} {ss : List LayerRect}
    (h : elemShapes e = .ok ss) : ∀ s ∈ ss, Proper s := by
  unfold elemShapes at h
  split at h
  · split at h
    · split at h
      · simp only [Except.ok.injEq] at h
        subst h
        rename_i r hr
        obtain ⟨h1, h2, -⟩ := rectOfPolygon_spec hr
        simpa [Proper] using ⟨h1, h2⟩
      · cases h
    · cases h
  · split at h
    · exact pathShapes_proper h
    · cases h
  · simp only [Except.ok.injEq] at h
    subst h
    simp

private theorem finishElem_proper {e : ElemFields} {ss : List LayerRect} {rs : List Ref}
    (h : finishElem e = .ok (ss, rs)) : ∀ s ∈ ss, Proper s := by
  unfold finishElem at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split_ifs at h
  split at h
  · cases h
  · rename_i ss' hss
    split at h
    · cases h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ elemShapes_proper hss

/-! ### Decoding a library -/

/-- The state of the decoder between records. -/
inductive DecodeState where
  /-- Before `HEADER`. -/
  | start
  /-- After `HEADER`, before `BGNLIB`. -/
  | header
  /-- After `BGNLIB`, before `LIBNAME`. -/
  | bgnlib
  /-- After `LIBNAME`, before `UNITS`. -/
  | libname
  /-- Between structures (the finished structures in reverse order). -/
  | lib (units : List UInt8) (cells : List Cell)
  /-- After `BGNSTR`, before `STRNAME`. -/
  | bgnstr (units : List UInt8) (cells : List Cell)
  /-- Inside a structure, between elements (shapes and references in reverse order). -/
  | str (units : List UInt8) (cells : List Cell) (cur : Cell)
  /-- Inside an element. -/
  | elem (units : List UInt8) (cells : List Cell) (cur : Cell) (e : ElemFields)
  /-- After `ENDLIB`. -/
  | done (l : Library)

/-- The grammar of the stream: where each record may come, and what it does to the state. -/
def grammarStep (st : DecodeState) (r : Record) : Except String DecodeState :=
  match st with
  | .start => if r.rtype.toNat == 0x00 then .ok .header else .error "expected HEADER"
  | .header => if r.rtype.toNat == 0x01 then .ok .bgnlib else .error "expected BGNLIB"
  | .bgnlib => if r.rtype.toNat == 0x02 then .ok .libname else .error "expected LIBNAME"
  | .libname => if r.rtype.toNat == 0x03 then .ok (.lib r.data []) else .error "expected UNITS"
  | .lib u cs =>
    match r.rtype.toNat with
    | 0x05 => .ok (.bgnstr u cs)
    | 0x04 => .ok (.done ⟨u, cs.reverse⟩)
    | _ => .error "expected BGNSTR or ENDLIB"
  | .bgnstr u cs =>
    if r.rtype.toNat == 0x06 then .ok (.str u cs ⟨stripName r.data, [], []⟩)
    else .error "expected STRNAME"
  | .str u cs c =>
    match r.rtype.toNat with
    | 0x07 => .ok (.lib u (⟨c.name, c.shapes.reverse, c.refs.reverse⟩ :: cs))
    | k =>
      if [0x08, 0x09, 0x0A, 0x0B, 0x0C].contains k then .ok (.elem u cs c { kind := k })
      else .error s!"record type {k} not supported in a structure"
  | .elem u cs c e =>
    if r.rtype.toNat == 0x11 then
      match finishElem e with
      | .ok (ss, rs) => .ok (.str u cs ⟨c.name, ss.reverse ++ c.shapes, rs.reverse ++ c.refs⟩)
      | .error m => .error m
    else (addField e r).map (.elem u cs c)
  | .done _ => .error "records after ENDLIB"

/-- One step of the decoder: the record must have the data type and length of its record type
(`Cslib.Layout.Gds.recordOk`) and come where the grammar allows it. -/
def decodeStep (st : DecodeState) (r : Record) : Except String DecodeState :=
  if !recordOk r then .error s!"record type {r.rtype.toNat}: unsupported, or bad data"
  else grammarStep st r

/-- Decode the records of a stream into a library. -/
def decode (rs : List Record) : Except String Library :=
  match rs.foldlM decodeStep .start with
  | .ok (.done l) => .ok l
  | .ok _ => .error "stream ends before ENDLIB"
  | .error m => .error m

/-- Every shape in a decoder state is proper. -/
private def StateProper : DecodeState → Prop
  | .lib _ cs | .bgnstr _ cs => ∀ c ∈ cs, ∀ s ∈ c.shapes, Proper s
  | .str _ cs c | .elem _ cs c _ => (∀ c ∈ cs, ∀ s ∈ c.shapes, Proper s) ∧ ∀ s ∈ c.shapes, Proper s
  | .done l => ∀ c ∈ l.cells, ∀ s ∈ c.shapes, Proper s
  | _ => True

private theorem grammarStep_proper {st st' : DecodeState} {r : Record} (hs : StateProper st)
    (h : grammarStep st r = .ok st') : StateProper st' := by
  cases st with
  | start | header | bgnlib =>
    simp only [grammarStep] at h
    split_ifs at h
    · cases h; trivial
  | libname =>
    simp only [grammarStep] at h
    split_ifs at h
    · cases h; simp [StateProper]
  | lib u cs =>
    simp only [grammarStep] at h
    split at h
    · cases h; exact hs
    · cases h; simpa [StateProper] using hs
    · cases h
  | bgnstr u cs =>
    simp only [grammarStep] at h
    split_ifs at h
    · cases h; exact ⟨hs, by simp⟩
  | str u cs c =>
    simp only [grammarStep] at h
    split at h
    · cases h
      obtain ⟨h1, h2⟩ := hs
      intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · simpa using h2
      · exact h1 c' hc'
    · split_ifs at h
      · cases h; exact hs
  | elem u cs c e =>
    simp only [grammarStep] at h
    split_ifs at h
    · split at h
      · rename_i ss rs' hf
        cases h
        refine ⟨hs.1, fun s hs' => ?_⟩
        rcases List.mem_append.1 hs' with hs' | hs'
        · exact finishElem_proper hf s (List.mem_reverse.1 hs')
        · exact hs.2 s hs'
      · cases h
    · cases ha : addField e r with
      | error m => simp [ha, Except.map] at h
      | ok e' => simp only [ha, Except.map, Except.ok.injEq] at h; subst h; exact hs
  | done l => simp [grammarStep] at h

private theorem decodeStep_proper {st st' : DecodeState} {r : Record} (hs : StateProper st)
    (h : decodeStep st r = .ok st') : StateProper st' := by
  unfold decodeStep at h
  by_cases hr : (!recordOk r) = true
  · simp only [hr, ↓reduceIte] at h; cases h
  · simp only [hr] at h; exact grammarStep_proper hs h

private theorem foldlM_proper :
    ∀ (rs : List Record) (st st' : DecodeState), StateProper st →
      rs.foldlM decodeStep st = .ok st' → StateProper st'
  | [], st, st', hs, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hs
  | r :: rs, st, st', hs, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i st1 h1
      exact foldlM_proper rs st1 st' (decodeStep_proper hs h1) h

/-- **Decoded shapes are proper rectangles**: every shape of a decoded library has positive
width and height (so none is an inverted, empty rectangle). -/
theorem proper_of_decode {rs : List Record} {l : Library} (h : decode rs = .ok l) :
    ∀ c ∈ l.cells, ∀ s ∈ c.shapes, Proper s := by
  unfold decode at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    rename_i l' hf
    exact foldlM_proper rs .start _ trivial hf
  · cases h
  · cases h

/-! ### Examples -/

/-- A path of width 2 with a right-angle turn and flush ends (path type 0): the centre line
starts and stops one unit inside the end points, and each segment box grown by the half-width
covers the corner square. -/
private example :
    pathRects 1 0 0 [(0, 0), (10, 0), (10, 10)] = some [⟨0, -1, 11, 1⟩, ⟨9, -1, 11, 10⟩] := by
  decide +kernel

/-- With ends extended by the half-width (path type 2) a short end segment is fine: the outline
is the set of points within the half-width of the centre line. -/
private example :
    pathRects 5 5 5 [(0, 0), (10, 0), (10, 2)] = some [⟨-5, -5, 15, 5⟩, ⟨5, -5, 15, 7⟩] := by
  decide +kernel

/-- A straight flush path of width 10 and length 4 (shorter than its width) is its rectangle. -/
private example : pathRectsAll 5 0 0 [(0, 0), (4, 0)] = some [⟨0, -5, 4, 5⟩] := by
  decide +kernel

/-- A centre line of two points has both ends moved toward each other, by `h - e0` and
`h - e1`; a non-positive half-width is rejected. -/
private example :
    adjustEnds 1 0 0 [(0, 0), (10, 0)] = [(1, 0), (9, 0)] ∧
      pathRects 0 0 0 [(0, 0), (10, 0), (10, 10)] = none ∧
      pathRectsAll (-1) 0 0 [(0, 0), (4, 0)] = none := by
  decide +kernel

/-- Rejected: flush paths whose end segment is shorter than the half-width (the flush end would
cut through the corner square or the next segment), a path that turns back, and a diagonal
segment. -/
private example :
    pathRects 10 0 0 [(0, 0), (2, 0), (100, 0)] = none ∧
      pathRects 3 0 0 [(0, 0), (1, 0), (2, 0)] = none ∧
      pathRects 5 0 0 [(0, 0), (10, 0), (10, 2)] = none ∧
      pathRects 1 1 1 [(0, 0), (10, 0), (5, 0)] = none ∧
      pathRectsAll 1 1 1 [(0, 0), (10, 10)] = none := by
  decide +kernel

/-- A rectangle given clockwise, and a polygon with a diagonal edge (rejected). -/
private example : rectOfPolygon [(0, 0), (0, 5), (3, 5), (3, 0), (0, 0)] = some ⟨0, 0, 3, 5⟩ ∧
    rectOfPolygon [(0, 0), (3, 1), (3, 5), (0, 5), (0, 0)] = none := by
  decide +kernel

/-- The bytes of a stream with two structures: `A` holds a rectangle `[0, 4] × [0, 2]` on layer
1 and a label; `T` holds an array reference to `A` (two columns 10 apart, turned a quarter turn)
and a path of width 2 with half-width extensions (path type 2). -/
private def exBytes : List UInt8 :=
  [0, 6, 0, 2, 2, 88, 0, 28, 1, 2, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 8, 2, 6, 76, 73, 66, 0, 0, 20, 3, 5, 62, 65,
    137, 55, 75, 198, 167, 240, 57, 68, 184, 47, 160, 155, 90, 84, 0, 28,
    5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 6, 65, 0,
    0, 4, 8, 0, 0, 6, 13, 2, 0, 1, 0, 6, 14, 2, 0, 0,
    0, 44, 16, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4,
    0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0,
    0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 17, 0,
    0, 4, 12, 0, 0, 6, 13, 2, 0, 1, 0, 6, 22, 2, 0, 0,
    0, 12, 16, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0, 6, 25, 6,
    97, 0, 0, 4, 17, 0, 0, 4, 7, 0, 0, 28, 5, 2, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 6, 6, 6, 84, 0, 0, 4, 11, 0,
    0, 6, 18, 6, 65, 0, 0, 6, 26, 1, 0, 0, 0, 12, 28, 5,
    66, 90, 0, 0, 0, 0, 0, 0, 0, 8, 19, 2, 0, 2, 0, 1,
    0, 28, 16, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 4, 17, 0,
    0, 4, 9, 0, 0, 6, 13, 2, 0, 1, 0, 6, 14, 2, 0, 0,
    0, 6, 33, 2, 0, 2, 0, 8, 15, 3, 0, 0, 0, 2, 0, 20,
    16, 3, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0,
    0, 20, 0, 4, 17, 0, 0, 4, 7, 0, 0, 4, 4, 0]

/-- Read and decoded: `A` holds its rectangle (the label is skipped); `T` holds the path's
rectangle and one reference per array element, turned a quarter turn. -/
private example :
    ((read exBytes).bind fun rs => (decode rs).toOption.map (·.cells)) =
      some [⟨[0x41], [⟨layerKey 1 0, ⟨0, 0, 4, 2⟩⟩], []⟩,
        ⟨[0x54], [⟨layerKey 1 0, ⟨-1, 9, 1, 21⟩⟩],
          [⟨[0x41], ⟨false, 1, (0, 0)⟩⟩, ⟨[0x41], ⟨false, 1, (10, 0)⟩⟩]⟩] := by
  decide +kernel

/-- The records of a library with one structure `A` holding one element: `BOUNDARY`, the
given fields, `ENDEL` with the given data. -/
private def exStream (fields : List Record) (endel : List UInt8 := []) : List Record :=
  [⟨0, 2, [2, 0x58]⟩, ⟨1, 2, List.replicate 24 0⟩, ⟨2, 6, [0x4C, 0]⟩, ⟨3, 5, List.replicate 16 0⟩,
    ⟨5, 2, List.replicate 24 0⟩, ⟨6, 6, [0x41, 0]⟩, ⟨8, 0, []⟩] ++ fields ++
    [⟨0x11, 0, endel⟩, ⟨7, 0, []⟩, ⟨4, 0, []⟩]

private def exLayer : Record := ⟨0x0D, 2, [0, 1]⟩
private def exDatatype : Record := ⟨0x0E, 2, [0, 0]⟩
private def exXY : Record := ⟨0x10, 3, encodeInt32s [0, 0, 4, 0, 4, 2, 0, 2, 0, 0]⟩

/-- The grammar checks: the boundary decodes; it is rejected with a wrong data type on `XY`,
with data on `ENDEL`, with its fields out of order or repeated, and with a field missing. -/
private example :
    (decode (exStream [exLayer, exDatatype, exXY])).toOption.isSome = true ∧
      (decode (exStream [exLayer, exDatatype, { exXY with dtype := 0 }])).toOption = none ∧
      (decode (exStream [exLayer, exDatatype, exXY] [0, 0])).toOption = none ∧
      (decode (exStream [exDatatype, exLayer, exXY])).toOption = none ∧
      (decode (exStream [exLayer, exLayer, exDatatype, exXY])).toOption = none ∧
      (decode (exStream [exLayer, exXY])).toOption = none := by
  decide +kernel

/-- The records of a library with one structure `A` holding one label: `TEXT`, the given
fields, `ENDEL`. -/
private def exText (fields : List Record) : List Record :=
  [⟨0, 2, [2, 0x58]⟩, ⟨1, 2, List.replicate 24 0⟩, ⟨2, 6, [0x4C, 0]⟩, ⟨3, 5, List.replicate 16 0⟩,
    ⟨5, 2, List.replicate 24 0⟩, ⟨6, 6, [0x41, 0]⟩, ⟨0x0C, 0, []⟩] ++ fields ++
    [⟨0x11, 0, []⟩, ⟨7, 0, []⟩, ⟨4, 0, []⟩]

private def exTextType : Record := ⟨0x16, 2, [0, 0]⟩
private def exPoint : Record := ⟨0x10, 3, encodeInt32s [1, 1]⟩
private def exString : Record := ⟨0x19, 6, [0x61, 0]⟩
private def exStrans : Record := ⟨0x1A, 1, [0, 0]⟩
private def exMag : Record := ⟨0x1B, 5, [0x41, 0x10, 0, 0, 0, 0, 0, 0]⟩

/-- Labels: one decodes (and leaves no shape), also with `STRANS` and `MAG`; it is rejected with
two points in `XY`, and with `MAG` but no `STRANS`. -/
private example :
    (decode (exText [exLayer, exTextType, exPoint, exString])).toOption.map (·.cells) =
        some [⟨[0x41], [], []⟩] ∧
      (decode (exText [exLayer, exTextType, exStrans, exMag, exPoint, exString])).toOption.isSome
        = true ∧
      (decode (exText [exLayer, exTextType, ⟨0x10, 3, encodeInt32s [1, 1, 2, 2]⟩,
        exString])).toOption = none ∧
      (decode (exText [exLayer, exTextType, exMag, exPoint, exString])).toOption = none := by
  decide +kernel

end Gds

end Cslib.Layout
