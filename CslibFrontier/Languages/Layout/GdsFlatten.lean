/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Layout.GdsDecode
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# GDSII hierarchy flattening

A GDSII structure holds shapes on layers and references to other structures, each placed by a
transformation: a mirror in the x-axis, a rotation and a translation. Flattening a structure
replaces every reference by the transformed shapes of the referenced structure, recursively. This
file flattens the structures decoded by `Cslib.Layout.Gds.decode`, with exact integer
arithmetic.

* **Transformations** (`Cslib.Layout.Trans`): a mirror, a number of quarter turns and an integer
  offset, acting on points (`Cslib.Layout.Trans.point`) and on rectangles
  (`Cslib.Layout.Trans.rect`). The image of a rectangle is exactly the image of its points
  (`Cslib.Layout.Trans.mem_rect_iff`), and composition of transformations is composition of
  the maps (`Cslib.Layout.Trans.rect_comp`).
* **Flattening** (`Cslib.Layout.Gds.flatten`): the structures are processed in the order of the
  library, each computed once from the flattened structures before it; a reference to a
  structure that is not defined earlier is rejected, which also rules out cycles.

The meaning of flattening is the recursive denotation `Cslib.Layout.Gds.denote`: the shapes of
a structure placed by `t` are its own shapes transformed by `t`, followed by the denotations of
its references, placed by `t` composed with the reference's transformation, to a recursion
depth bounded by fuel. Flattening computes it (`Cslib.Layout.Gds.denote_of_flatten`): for every
fuel at least the number of structures, the denotation is the flattened list, so it does not
depend on the bound.

## Main definitions

* `Cslib.Layout.Trans.point`, `Cslib.Layout.Trans.rect`, `Cslib.Layout.Trans.comp`: the action
  of transformations and their composition.
* `Cslib.Layout.Gds.denote`, `Cslib.Layout.Gds.flatten`.

## Main results

* `Cslib.Layout.Trans.mem_rect_iff`: the transformed rectangle is the image of the rectangle.
* `Cslib.Layout.Trans.rect_comp`: transforming by a composition transforms twice.
* `Cslib.Layout.Gds.denote_of_flatten`: flattening computes the denotation.

## Implementation notes

Only what `flatten` and `Cslib.Layout.Trans.shape` run is `@[expose]`: the rectangle maps,
`Cslib.Layout.Trans.rect` and the bottom-up table (`Cslib.Layout.Gds.Flat`,
`Cslib.Layout.Gds.refsFlat`, `Cslib.Layout.Gds.flattenAll`), because clients evaluate them on
concrete layouts with `decide +kernel` in other modules (the cell-netlist extraction checks a
layout end to end this way), and the identity `Cslib.Layout.Trans.id`. The dihedral action `d4`
of the proofs and the point maps are private. `Cslib.Layout.Trans.point`,
`Cslib.Layout.Trans.comp`, `Cslib.Layout.Gds.findCell` and `Cslib.Layout.Gds.denote` are not
exposed; they are used through their equations (`Cslib.Layout.Trans.point_mk`,
`Cslib.Layout.Trans.point_id`, `Cslib.Layout.Gds.findCell_eq`, `Cslib.Layout.Gds.denote_zero`,
`Cslib.Layout.Gds.denote_succ_of_none`, `Cslib.Layout.Gds.denote_succ_of_some`).
-/

public section

namespace Cslib.Layout

/-! ### The dihedral part of a transformation -/

section D4

variable {α : Type} (R M : α → α)

/-- Mirror (if `m`), then `k` quarter turns, for a quarter turn `R` and a mirror `M`. -/
private def d4 (m : Bool) (k : Nat) (x : α) : α := R^[k % 4] (if m then M x else x)

variable {R M}

private theorem iterate_mod_four (hR : ∀ x, R^[4] x = x) (n : Nat) (x : α) :
    R^[n] x = R^[n % 4] x :=
  (Function.IsPeriodicPt.iterate_mod_apply (hR x) n).symm

private theorem mirror_iterate (hMR : ∀ x, M (R x) = R^[3] (M x)) (k : Nat) (x : α) :
    M (R^[k] x) = R^[3 * k] (M x) := by
  rw [Function.iterate_mul]
  exact (Function.Semiconj.iterate_right (f := M) (ga := R) (gb := R^[3]) hMR k) x

/-- Composition in the dihedral group of the square. -/
private theorem d4_d4 (hR : ∀ x, R^[4] x = x) (hM : ∀ x, M (M x) = x)
    (hMR : ∀ x, M (R x) = R^[3] (M x)) (m n : Bool) (k j : Nat) (x : α) :
    d4 R M m k (d4 R M n j x) =
      d4 R M (m ^^ n) ((k + (if m then 3 else 1) * j) % 4) x := by
  have hit : ∀ a b (y : α), a % 4 = b % 4 → R^[a] y = R^[b] y := fun a b y h => by
    rw [iterate_mod_four hR a, h, ← iterate_mod_four hR b]
  simp only [d4, Nat.mod_mod]
  cases m <;> cases n <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_true, ite_false, Nat.one_mul, mirror_iterate hMR, hM] <;>
    rw [← Function.iterate_add_apply] <;> exact hit _ _ _ (by omega)

/-- The dihedral part commutes with translations, transforming the offset. -/
private theorem d4_shift {β : Type} {R' M' : β → β} {sh : β → α → α}
    (hR : ∀ d x, R (sh d x) = sh (R' d) (R x)) (hM : ∀ d x, M (sh d x) = sh (M' d) (M x))
    (m : Bool) (k : Nat) (d : β) (x : α) :
    d4 R M m k (sh d x) = sh (d4 R' M' m k d) (d4 R M m k x) := by
  have hit : ∀ n (d : β) (x : α), R^[n] (sh d x) = sh (R'^[n] d) (R^[n] x) := by
    intro n
    induction n with
    | zero => intro d x; rfl
    | succ n ih => intro d x; simp only [Function.iterate_succ_apply, hR, ih]
  unfold d4
  cases m
  · exact hit _ d x
  · simp only [ite_true, hM, hit]

/-- A relation preserved by the quarter turn and the mirror is preserved by every element. -/
private theorem d4_rel {β : Type} {R' M' : β → β} {P : α → β → Prop}
    (hR : ∀ x y, P (R x) (R' y) ↔ P x y) (hM : ∀ x y, P (M x) (M' y) ↔ P x y)
    (m : Bool) (k : Nat) (x : α) (y : β) :
    P (d4 R M m k x) (d4 R' M' m k y) ↔ P x y := by
  have hit : ∀ n (x : α) (y : β), P (R^[n] x) (R'^[n] y) ↔ P x y := by
    intro n
    induction n with
    | zero => intro x y; rfl
    | succ n ih => intro x y; simp only [Function.iterate_succ_apply, ih, hR]
  unfold d4
  cases m
  · exact hit _ x y
  · simp only [ite_true, hit, hM]

end D4

/-! ### Points and rectangles -/

/-- A point turned a quarter turn counterclockwise about the origin. -/
private def rot90Pt (p : Int × Int) : Int × Int := (-p.2, p.1)

/-- A point mirrored in the x-axis. -/
private def flipPt (p : Int × Int) : Int × Int := (p.1, -p.2)

/-- A point translated by `d`. -/
private def shiftPt (d p : Int × Int) : Int × Int := (p.1 + d.1, p.2 + d.2)

namespace Rect

/-- A rectangle turned a quarter turn counterclockwise about the origin. -/
@[expose] def rot90 (r : Rect) : Rect := ⟨-r.y1, r.x0, -r.y0, r.x1⟩

/-- A rectangle mirrored in the x-axis. -/
@[expose] def flip (r : Rect) : Rect := ⟨r.x0, -r.y1, r.x1, -r.y0⟩

/-- A rectangle translated by `d`. -/
@[expose] def shift (d : Int × Int) (r : Rect) : Rect :=
  ⟨r.x0 + d.1, r.y0 + d.2, r.x1 + d.1, r.y1 + d.2⟩

end Rect

namespace Trans

/-- The identity. -/
@[expose] protected def id : Trans := ⟨false, 0, (0, 0)⟩

/-- The image of a point. -/
def point (t : Trans) (p : Int × Int) : Int × Int :=
  shiftPt t.off (rot90Pt^[t.rot % 4] (if t.mirror then flipPt p else p))

/-- The image of a rectangle: mirror, quarter turns, offset. -/
@[expose] def rect (t : Trans) (r : Rect) : Rect :=
  (Rect.rot90^[t.rot % 4] (if t.mirror then r.flip else r)).shift t.off

/-- **The image of a point**, coordinate by coordinate: the mirror negates `y`, each quarter turn
maps `(x, y)` to `(-y, x)`, and the offset is added. -/
theorem point_mk (t : Trans) (x y : Int) :
    t.point (x, y) =
      let y := if t.mirror then -y else y
      match t.rot % 4 with
      | 0 => (x + t.off.1, y + t.off.2)
      | 1 => (-y + t.off.1, x + t.off.2)
      | 2 => (-x + t.off.1, -y + t.off.2)
      | _ => (y + t.off.1, -x + t.off.2) := by
  obtain h | h | h | h : t.rot % 4 = 0 ∨ t.rot % 4 = 1 ∨ t.rot % 4 = 2 ∨ t.rot % 4 = 3 := by omega
  all_goals
    simp only [point, h, Function.iterate_succ_apply, Function.iterate_zero_apply, rot90Pt,
      flipPt, shiftPt]
    cases t.mirror <;> simp

/-- The identity fixes points. -/
@[simp] theorem point_id (p : Int × Int) : Trans.id.point p = p := by
  simp [Trans.id, point, shiftPt]

private theorem point_eq (t : Trans) (p : Int × Int) :
    t.point p = shiftPt t.off (d4 rot90Pt flipPt t.mirror t.rot p) := rfl

private theorem rect_eq (t : Trans) (r : Rect) :
    t.rect r = (d4 Rect.rot90 Rect.flip t.mirror t.rot r).shift t.off := rfl

/-- The image of a shape on a layer: the layer is kept. -/
@[expose] def shape (t : Trans) (s : LayerRect) : LayerRect := ⟨s.layer, t.rect s.box⟩

/-- `o.comp i` first applies `i`, then `o`. -/
def comp (o i : Trans) : Trans where
  mirror := o.mirror ^^ i.mirror
  rot := (o.rot + (if o.mirror then 3 else 1) * i.rot) % 4
  off := o.point i.off

private theorem rot90_four (r : Rect) : Rect.rot90^[4] r = r := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, Rect.rot90, Int.neg_neg]

private theorem flip_flip (r : Rect) : r.flip.flip = r := by simp [Rect.flip]

private theorem flip_rot90 (r : Rect) : r.rot90.flip = Rect.rot90^[3] r.flip := by
  simp [Function.iterate_succ_apply, Rect.rot90, Rect.flip]

private theorem rot90Pt_four (p : Int × Int) : rot90Pt^[4] p = p := by
  simp [Function.iterate_succ_apply, rot90Pt]

private theorem flipPt_flipPt (p : Int × Int) : flipPt (flipPt p) = p := by simp [flipPt]

private theorem flipPt_rot90Pt (p : Int × Int) : flipPt (rot90Pt p) = rot90Pt^[3] (flipPt p) := by
  simp [Function.iterate_succ_apply, rot90Pt, flipPt]

private theorem rot90_shift (d : Int × Int) (r : Rect) :
    (r.shift d).rot90 = (r.rot90).shift (rot90Pt d) := by
  simp only [Rect.rot90, Rect.shift, rot90Pt, Rect.mk.injEq]
  and_intros <;> first | trivial | omega

private theorem flip_shift (d : Int × Int) (r : Rect) :
    (r.shift d).flip = (r.flip).shift (flipPt d) := by
  simp only [Rect.flip, Rect.shift, flipPt, Rect.mk.injEq]
  and_intros <;> first | trivial | omega

private theorem rot90Pt_shiftPt (d p : Int × Int) :
    rot90Pt (shiftPt d p) = shiftPt (rot90Pt d) (rot90Pt p) := by
  simp only [rot90Pt, shiftPt, Prod.mk.injEq]
  and_intros <;> first | trivial | omega

private theorem flipPt_shiftPt (d p : Int × Int) :
    flipPt (shiftPt d p) = shiftPt (flipPt d) (flipPt p) := by
  simp only [flipPt, shiftPt, Prod.mk.injEq]
  and_intros <;> first | trivial | omega

/-- **Composition**: transforming by `o.comp i` is transforming by `i`, then by `o`. -/
theorem rect_comp (o i : Trans) (r : Rect) : (o.comp i).rect r = o.rect (i.rect r) := by
  simp only [rect_eq, comp]
  rw [d4_shift (fun d x => rot90_shift d x) (fun d x => flip_shift d x),
    d4_d4 rot90_four flip_flip flip_rot90]
  simp only [Rect.shift, point, shiftPt, d4, Rect.mk.injEq]
  omega

/-- Composition on points. -/
theorem point_comp (o i : Trans) (p : Int × Int) : (o.comp i).point p = o.point (i.point p) := by
  simp only [point_eq, comp]
  rw [d4_shift (fun d x => rot90Pt_shiftPt d x) (fun d x => flipPt_shiftPt d x),
    d4_d4 rot90Pt_four flipPt_flipPt flipPt_rot90Pt]
  simp only [shiftPt, d4, Prod.mk.injEq]
  omega

/-- The identity transformation fixes rectangles. -/
theorem rect_id (r : Rect) : Trans.id.rect r = r := by
  simp [Trans.id, rect, Rect.shift]

/-- The identity transformation fixes shapes. -/
theorem shape_id (s : LayerRect) : Trans.id.shape s = s := by
  simp [shape, rect_id]

/-- Composition on shapes. -/
theorem shape_comp (o i : Trans) (s : LayerRect) :
    (o.comp i).shape s = o.shape (i.shape s) := by
  simp [shape, rect_comp]

/-- A point lies in a rectangle exactly when its image lies in the image. -/
theorem mem_rect (t : Trans) (r : Rect) (p : Int × Int) :
    (t.rect r).Mem (t.point p) ↔ r.Mem p := by
  have hR : ∀ (r : Rect) p, r.rot90.Mem (rot90Pt p) ↔ r.Mem p := by
    intro r p; simp only [Rect.Mem, Rect.rot90, rot90Pt]; omega
  have hM : ∀ (r : Rect) p, r.flip.Mem (flipPt p) ↔ r.Mem p := by
    intro r p; simp only [Rect.Mem, Rect.flip, flipPt]; omega
  have hS : ∀ (r : Rect) p, (r.shift t.off).Mem (shiftPt t.off p) ↔ r.Mem p := by
    intro r p; simp only [Rect.Mem, Rect.shift, shiftPt]; omega
  simp only [rect_eq, point_eq]
  rw [hS]
  exact d4_rel (P := fun r p => Rect.Mem r p) hR hM t.mirror t.rot r p

/-- Every point is the image of a point. -/
theorem point_surjective (t : Trans) : Function.Surjective t.point := by
  have hR : Function.Surjective rot90Pt := fun p => ⟨(p.2, -p.1), by simp [rot90Pt]⟩
  have hM : Function.Surjective flipPt := fun p => ⟨(p.1, -p.2), by simp [flipPt]⟩
  have hS : Function.Surjective (shiftPt t.off) :=
    fun p => ⟨(p.1 - t.off.1, p.2 - t.off.2), by simp [shiftPt]⟩
  have hD : Function.Surjective (d4 rot90Pt flipPt t.mirror t.rot) := by
    unfold d4
    cases t.mirror
    · exact hR.iterate _
    · exact (hR.iterate _).comp hM
  exact hS.comp hD

/-- **The image of a rectangle** is the set of images of its points. -/
theorem mem_rect_iff (t : Trans) (r : Rect) (q : Int × Int) :
    (t.rect r).Mem q ↔ ∃ p, r.Mem p ∧ t.point p = q := by
  constructor
  · intro h
    obtain ⟨p, rfl⟩ := t.point_surjective q
    exact ⟨p, (t.mem_rect r p).1 h, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (t.mem_rect r p).2 hp

end Trans

namespace Gds

/-! ### Flattening -/

/-- The structure named `name`: the first one with that name. -/
def findCell (cells : List Cell) (name : List UInt8) : Option Cell :=
  cells.find? (·.name == name)

/-- `findCell` is the first structure with the name. -/
theorem findCell_eq (cells : List Cell) (name : List UInt8) :
    findCell cells name = cells.find? (·.name == name) := by
  rw [findCell]

/-- **The denotation**: the shapes of the structure `name` placed by `t`, with the shapes of the
structures it references, recursively to depth `fuel`. -/
def denote (cells : List Cell) : Nat → List UInt8 → Trans → List LayerRect
  | 0, _, _ => []
  | fuel + 1, name, t =>
    match findCell cells name with
    | none => []
    | some c =>
      c.shapes.map t.shape ++ c.refs.flatMap fun r => denote cells fuel r.name (t.comp r.trans)

/-- Fuel `0` denotes nothing. -/
@[simp] theorem denote_zero (cells : List Cell) (name : List UInt8) (t : Trans) :
    denote cells 0 name t = [] := by
  rw [denote]

/-- A name without a structure denotes nothing. -/
theorem denote_succ_of_none {cells : List Cell} {name : List UInt8}
    (h : findCell cells name = none) (fuel : Nat) (t : Trans) :
    denote cells (fuel + 1) name t = [] := by
  rw [denote, h]

/-- **One level of the denotation**: the structure's own shapes placed by `t`, then the
denotations of its references, placed by `t` composed with each reference's transformation. -/
theorem denote_succ_of_some {cells : List Cell} {name : List UInt8} {c : Cell}
    (h : findCell cells name = some c) (fuel : Nat) (t : Trans) :
    denote cells (fuel + 1) name t =
      c.shapes.map t.shape ++
        c.refs.flatMap fun r => denote cells fuel r.name (t.comp r.trans) := by
  rw [denote, h]

/-- A flattened structure. -/
structure Flat where
  /-- The structure name. -/
  name : List UInt8
  /-- The height of its reference tree (`1` for a structure without references). -/
  height : Nat
  /-- Its shapes and those of the structures it references, in its coordinates. -/
  shapes : List LayerRect

/-- The flattened shapes of references, from the table of flattened structures, with the
largest height. -/
@[expose] def refsFlat (tbl : List Flat) : List Ref → Option (Nat × List LayerRect)
  | [] => some (0, [])
  | r :: rs => do
    let e ← tbl.find? (·.name == r.name)
    let (h, fl) ← refsFlat tbl rs
    pure (max e.height h, e.shapes.map r.trans.shape ++ fl)

/-- Flatten the structures in order, each from the flattened structures before it; a repeated
name or a reference to a structure not defined before is rejected. -/
@[expose] def flattenAll : List Flat → List Cell → Except String (List Flat)
  | tbl, [] => .ok tbl
  | tbl, c :: cs =>
    if tbl.any (·.name == c.name) then .error "repeated structure name" else
    match refsFlat tbl c.refs with
    | none => .error "a reference to a structure not defined before it"
    | some (h, fl) => flattenAll (⟨c.name, h + 1, c.shapes ++ fl⟩ :: tbl) cs

/-- **Flattening**: the shapes of the structure `top` with every reference replaced by the
transformed shapes of the referenced structure. -/
@[expose] def flatten (cells : List Cell) (top : List UInt8) : Except String (List LayerRect) := do
  let tbl ← flattenAll [] cells
  match tbl.find? (·.name == top) with
  | some e => pure e.shapes
  | none => throw "no structure with the top name"

/-! ### Flattening computes the denotation -/

/-- The denotation under a transformation is the transformed denotation. -/
theorem denote_trans (cells : List Cell) :
    ∀ (fuel : Nat) (name : List UInt8) (t : Trans),
      denote cells fuel name t = (denote cells fuel name .id).map t.shape
  | 0, _, _ => rfl
  | fuel + 1, name, t => by
    simp only [denote]
    split
    · rfl
    · simp only [List.map_append, List.map_map, List.map_flatMap]
      congr 1
      · exact List.map_congr_left fun s _ => by simp [Trans.shape_id]
      · refine List.flatMap_congr fun r _ => ?_
        rw [denote_trans cells fuel r.name, denote_trans cells fuel r.name (Trans.id.comp _),
          List.map_map]
        exact List.map_congr_left fun s _ => by simp [Trans.shape_comp, Trans.shape_id]

private theorem find_eq_of_not_mem {pre rest : List Cell} {c : Cell}
    (h : ∀ d ∈ pre, d.name ≠ c.name) :
    findCell (pre ++ c :: rest) c.name = some c := by
  simp only [findCell, List.find?_append]
  rw [List.find?_eq_none.2 (fun d hd => by simpa using h d hd)]
  simp

/-- The invariant of `flattenAll`: every entry is the denotation of its name for every fuel at
least its height, and heights are bounded by the table size. -/
private def Inv (cells : List Cell) (tbl : List Flat) : Prop :=
  ∀ e ∈ tbl, e.height ≤ tbl.length ∧
    ∀ fuel, e.height ≤ fuel → denote cells fuel e.name .id = e.shapes

private theorem refsFlat_spec {cells : List Cell} {tbl : List Flat} (hI : Inv cells tbl) :
    ∀ (refs : List Ref) (h : Nat) (fl : List LayerRect), refsFlat tbl refs = some (h, fl) →
      h ≤ tbl.length ∧ ∀ fuel, h ≤ fuel →
        refs.flatMap (fun r => denote cells fuel r.name (Trans.id.comp r.trans)) = fl
  | [], h, fl, hr => by
    simp only [refsFlat, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp
  | r :: rs, h, fl, hr => by
    simp only [refsFlat, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨e, he, ⟨h', fl'⟩, hrs, hhf⟩ := hr
    simp only [Prod.mk.injEq] at hhf
    obtain ⟨rfl, rfl⟩ := hhf
    have hmem := List.mem_of_find?_eq_some he
    have hname : e.name = r.name := by simpa using List.find?_some he
    obtain ⟨hle, hden⟩ := hI e hmem
    obtain ⟨hle', hden'⟩ := refsFlat_spec hI rs h' fl' hrs
    refine ⟨max_le hle hle', fun fuel hf => ?_⟩
    simp only [List.flatMap_cons]
    rw [hden' fuel (le_trans (le_max_right _ _) hf), denote_trans, ← hname,
      hden fuel (le_trans (le_max_left _ _) hf)]
    congr 1
    exact List.map_congr_left fun s _ => by rw [Trans.shape_comp, Trans.shape_id]

private theorem flattenAll_spec (cells : List Cell) :
    ∀ (pre rest : List Cell) (tbl out : List Flat), pre ++ rest = cells →
      tbl.map (·.name) = (pre.map (·.name)).reverse → Inv cells tbl →
      flattenAll tbl rest = .ok out → Inv cells out ∧ out.length = cells.length
  | pre, [], tbl, out, hc, hn, hI, h => by
    simp only [flattenAll, Except.ok.injEq] at h
    subst h
    refine ⟨hI, ?_⟩
    have := congrArg List.length hn
    simp only [List.length_map, List.length_reverse] at this
    rw [← hc, List.append_nil, this]
  | pre, c :: rest, tbl, out, hc, hn, hI, h => by
    simp only [flattenAll] at h
    split_ifs at h with hdup
    split at h
    · cases h
    · rename_i h' fl hr
      have hnot : ∀ d ∈ pre, d.name ≠ c.name := by
        intro d hd heq
        apply hdup
        have : c.name ∈ tbl.map (·.name) := by rw [hn]; simpa using ⟨d, hd, heq⟩
        obtain ⟨e, he, hec⟩ := List.mem_map.1 this
        exact List.any_eq_true.2 ⟨e, he, by simp [hec]⟩
      obtain ⟨hle, hden⟩ := refsFlat_spec hI c.refs h' fl hr
      refine flattenAll_spec cells (pre ++ [c]) rest _ out (by simpa using hc) (by simp [hn])
        ?_ h
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · refine ⟨by simp; omega, fun fuel hf => ?_⟩
        simp only at hf
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        have hfind : findCell cells c.name = some c := hc ▸ find_eq_of_not_mem hnot
        simp only [denote, hfind]
        rw [hden f (by omega)]
        congr 1
        exact (List.map_congr_left fun s _ => Trans.shape_id s).trans (List.map_id _)
      · obtain ⟨h1, h2⟩ := hI e he
        exact ⟨by simp; omega, h2⟩

/-- **Flattening computes the denotation**: if flattening accepts the structure `top`, then
for every fuel at least the number of structures, the denotation of `top` placed by `t` is
the flattened list transformed by `t`. In particular the denotation does not depend on the
fuel, so no reference path is cut short. -/
theorem denote_of_flatten {cells : List Cell} {top : List UInt8} {shapes : List LayerRect}
    (h : flatten cells top = .ok shapes) {fuel : Nat} (hf : cells.length ≤ fuel) (t : Trans) :
    denote cells fuel top t = shapes.map t.shape := by
  simp only [flatten, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i tbl htbl
    split at h
    · rename_i e he
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hI, hlen⟩ := flattenAll_spec cells [] cells [] tbl rfl rfl (by simp [Inv]) htbl
      have hname : e.name = top := by simpa using List.find?_some he
      obtain ⟨hle, hden⟩ := hI e (List.mem_of_find?_eq_some he)
      rw [denote_trans, ← hname, hden fuel (by omega)]
    · cases h

/-! ### Examples -/

/-- A small library: a structure `A` with one rectangle, and a structure `T` with a mirrored,
quarter-turned reference to `A`. -/
private def exCells : List Cell :=
  [⟨[0x41], [⟨layerKey 1 0, ⟨0, 0, 4, 2⟩⟩], []⟩,
    ⟨[0x54], [], [⟨[0x41], ⟨true, 1, (10, 0)⟩⟩]⟩]

/-- Mirroring `[0, 4] × [0, 2]` gives `[0, 4] × [-2, 0]`; a quarter turn gives `[0, 2] × [0, 4]`;
the offset gives `[10, 12] × [0, 4]`. -/
private example :
    (flatten exCells [0x54]).toOption = some [⟨layerKey 1 0, ⟨10, 0, 12, 4⟩⟩] := by
  decide +kernel

/-- A reference to a structure defined later (or to itself) is rejected. -/
private example : (flatten [⟨[0x54], [], [⟨[0x54], .id⟩]⟩] [0x54]).toOption = none := by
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

/-- Read, decoded and flattened: the path, then the two turned copies of the rectangle. -/
private example :
    ((read exBytes).bind fun rs => (decode rs).toOption.bind fun l =>
        (flatten l.cells [0x54]).toOption) =
      some [⟨layerKey 1 0, ⟨-1, 9, 1, 21⟩⟩, ⟨layerKey 1 0, ⟨-2, 0, 0, 4⟩⟩,
        ⟨layerKey 1 0, ⟨8, 0, 10, 4⟩⟩] := by
  decide +kernel

end Gds

end Cslib.Layout
