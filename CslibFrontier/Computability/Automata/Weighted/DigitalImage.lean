/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Weighted.Transducer
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Computability.WangTile.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Digital images via weighted finite automata and transducers

This module formalizes the quadtree multiresolution digital-image model of Culik and Kari
[CulikKari1997] (Handbook of Formal Languages, Volume 3, Chapter 10, pp. 599–616), building
directly on `Cslib.Automata.Weighted.Rep` (WFAs and length-preserving WFTs) and
`Cslib.BitString.binaryValue` / `binaryWord` (most-significant-bit binary addressing).

## Fit with III.4 picture languages and `Cslib.WangTile`

Two-dimensional picture languages (Handbook III.4) and `Cslib.WangTile.Rectangle` represent finite
pictures as rectangular maps `Fin w → Fin h → α` indexed from the southwest corner `(0, 0)` with
local neighbor constraints. Culik–Kari digital images use dyadic square domains
`Fin (2 ^ k) → Fin (2 ^ k) → F` addressed across all resolutions simultaneously by quadtree words
in `List Quadrant`, with linear/multiscale structure. We adopt the same southwest-origin coordinate
convention `Fin (2 ^ k) → Fin (2 ^ k) → F` for `render`, so every `2 ^ k × 2 ^ k` finite picture
(including projections of `Cslib.WangTile.Rectangle τ (2 ^ k) (2 ^ k)`) is realized exactly at
resolution `k` by the average-preserving WFA `repOfGrid k P`.

## Main definitions

* `Cslib.Automata.Weighted.DigitalImage.Quadrant`: the four sub-quadrants (`sw`, `nw`, `se`, `ne`,
  matching Culik–Kari digits `0, 1, 2, 3`).
* `decodeX`, `decodeY`, `pixelAddress`, `quadtreeEquiv`: bijection between length-`k` quadrant
  words and `Fin (2 ^ k) × Fin (2 ^ k)`.
* `render`: render a multiresolution image `Series F Quadrant` at resolution `2 ^ k × 2 ^ k`.
* `gridSeries`, `repOfGrid`: canonical average-preserving multiresolution completion and finite
  quadtree WFA realizing any `2 ^ k × 2 ^ k` finite picture `P`.
* `Quadrant.flipH`, `Quadrant.flipV`, `Quadrant.transpose`, `Quadrant.rot90CCW`: dihedral square
  symmetries acting on quadrant addresses.
* `rampX`, `rampY`: 2-state average-preserving WFAs for the exact horizontal and vertical linear
  gradients on `[0, 1]²`.
* `shiftLeftX`, `shiftHalfX`: 2-state length-preserving WFTs for 1-pixel cyclic shift (carry
  transducer) and cyclic half-image shift (output-balanced transducer).
* `sierpinskiDA`: 2-state `DA.FinAcc` for the bi-level Sierpiński gasket.

## Main results

* `render_shift`: word prefixing (`Rep.shift u`) corresponds to zooming into the spatial subsquare
  addressed by `u`.
* `sum_render_subsquare`, `sum_render_eq`, `render_eq_of_le`: multiresolution block-sum
  consistency, global integral invariance across resolutions, and coarser-resolution uniqueness for
  average-preserving images.
* `repOfGrid_isAveragePreserving`, `render_repOfGrid_self`, `render_repOfGrid_add`,
  `render_repOfGrid_le`, `render_repOfGrid_unique`: exact average-preserving WFA realization of
  every `2 ^ k × 2 ^ k` finite picture, with piecewise-constant upsampling and block-average
  downsampling.
* `render_flipH`, `render_flipV`, `render_transpose`, `render_rot90CCW`: exact pixel-grid action
  of dihedral symmetries via `Rep.comap`.
* `rampX_isAveragePreserving`, `render_rampX`, `rampY_isAveragePreserving`, `render_rampY`: exact
  multiresolution semantics of the 2-state linear gradient WFAs.
* `render_shiftLeftX`, `shiftHalfX_isOutputBalanced`, `render_shiftHalfX`: exact pixel-grid action
  of the 2-state carry and half-shift WFTs at every resolution.
* `render_sierpinskiDA`: exact bi-level pixel characterization (`x &&& y = 0`) of the Sierpiński
  DFA embedded as a WFA via `Rep.ofDA`.

## References

* [K. Culik II and J. Kari, *Digital Images and Formal Languages*][CulikKari1997],
  Vol. 3, Ch. 10, pp. 599–616.
-/

public section

namespace Cslib.Automata.Weighted.DigitalImage

open Finset Matrix Cslib.BitString

section Quadrant

/-- The four quadrants of a square in Culik–Kari quadtree addressing
(`sw = 0`, `nw = 1`, `se = 2`, `ne = 3`, matching southwest origin `(0, 0)`). -/
inductive Quadrant where
  /-- Bottom-left quadrant (`0`: lower x-half, lower y-half). -/
  | sw
  /-- Top-left quadrant (`1`: lower x-half, upper y-half). -/
  | nw
  /-- Bottom-right quadrant (`2`: upper x-half, lower y-half). -/
  | se
  /-- Top-right quadrant (`3`: upper x-half, upper y-half). -/
  | ne
  deriving DecidableEq, Repr

namespace Quadrant

/-- Horizontal half bit of a quadrant (`false` = west/left, `true` = east/right). -/
@[expose] def xBit : Quadrant → Bool
  | .sw | .nw => false
  | .se | .ne => true

/-- Vertical half bit of a quadrant (`false` = south/bottom, `true` = north/top). -/
@[expose] def yBit : Quadrant → Bool
  | .sw | .se => false
  | .nw | .ne => true

/-- Reconstruct a quadrant from its `(xBit, yBit)` coordinate bits. -/
@[expose] def ofBits : Bool → Bool → Quadrant
  | false, false => .sw
  | false, true => .nw
  | true, false => .se
  | true, true => .ne

@[simp] theorem xBit_ofBits (x y : Bool) : (ofBits x y).xBit = x := by
  cases x <;> cases y <;> rfl

@[simp] theorem yBit_ofBits (x y : Bool) : (ofBits x y).yBit = y := by
  cases x <;> cases y <;> rfl

@[simp] theorem ofBits_xBit_yBit (q : Quadrant) : ofBits q.xBit q.yBit = q := by
  cases q <;> rfl

/-- Equivalence between quadrants and bit pairs `(xBit, yBit)`. -/
@[expose] def equivBoolProd : Quadrant ≃ Bool × Bool where
  toFun q := (q.xBit, q.yBit)
  invFun p := ofBits p.1 p.2
  left_inv q := ofBits_xBit_yBit q
  right_inv p := Prod.ext (xBit_ofBits p.1 p.2) (yBit_ofBits p.1 p.2)

/-- Equivalence between quadrants and Culik–Kari digits `Fin 4`
(`sw ↦ 0, nw ↦ 1, se ↦ 2, ne ↦ 3`). -/
@[expose] def equivFin4 : Quadrant ≃ Fin 4 where
  toFun
    | .sw => 0
    | .nw => 1
    | .se => 2
    | .ne => 3
  invFun
    | ⟨0, _⟩ => .sw
    | ⟨1, _⟩ => .nw
    | ⟨2, _⟩ => .se
    | ⟨3, _⟩ => .ne
  left_inv q := by cases q <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Quadrant := Fintype.ofEquiv (Bool × Bool) equivBoolProd.symm

@[simp] theorem card_quadrant : Fintype.card Quadrant = 4 :=
  (Fintype.card_congr equivFin4).trans (Fintype.card_fin 4)

/-- Expand a sum over `Quadrant` into its four explicit quadrant terms. -/
theorem sum_quadrant {α : Type*} [AddCommMonoid α] (f : Quadrant → α) :
    ∑ q : Quadrant, f q = f .sw + f .nw + f .se + f .ne := by
  rw [Fintype.sum_equiv equivBoolProd _ (fun p => f (ofBits p.1 p.2)) (by simp [equivBoolProd])]
  simp [Fintype.sum_prod_type, ofBits, add_comm, add_left_comm]

/-- Horizontal reflection (`x ↦ 1 - x`) on quadrant symbols. -/
@[expose] def flipH : Equiv.Perm Quadrant where
  toFun q := ofBits (!q.xBit) q.yBit
  invFun q := ofBits (!q.xBit) q.yBit
  left_inv q := by cases q <;> rfl
  right_inv q := by cases q <;> rfl

/-- Vertical reflection (`y ↦ 1 - y`) on quadrant symbols. -/
@[expose] def flipV : Equiv.Perm Quadrant where
  toFun q := ofBits q.xBit (!q.yBit)
  invFun q := ofBits q.xBit (!q.yBit)
  left_inv q := by cases q <;> rfl
  right_inv q := by cases q <;> rfl

/-- Diagonal transposition (`(x, y) ↦ (y, x)`) on quadrant symbols. -/
@[expose] def transpose : Equiv.Perm Quadrant where
  toFun q := ofBits q.yBit q.xBit
  invFun q := ofBits q.yBit q.xBit
  left_inv q := by cases q <;> rfl
  right_inv q := by cases q <;> rfl

/-- Quadrant preimage map for 90° counterclockwise rotation: sends `(x, y)` to `(y, 1 - x)`. -/
@[expose] def rot90CCW : Equiv.Perm Quadrant where
  toFun q := ofBits q.yBit (!q.xBit)
  invFun q := ofBits (!q.yBit) q.xBit
  left_inv q := by cases q <;> rfl
  right_inv q := by cases q <;> rfl

@[simp] theorem flipH_flipH (q : Quadrant) : flipH (flipH q) = q := by cases q <;> rfl
@[simp] theorem xBit_flipH (q : Quadrant) : (flipH q).xBit = !q.xBit := by cases q <;> rfl
@[simp] theorem yBit_flipH (q : Quadrant) : (flipH q).yBit = q.yBit := by cases q <;> rfl
@[simp] theorem xBit_flipV (q : Quadrant) : (flipV q).xBit = q.xBit := by cases q <;> rfl
@[simp] theorem yBit_flipV (q : Quadrant) : (flipV q).yBit = !q.yBit := by cases q <;> rfl
@[simp] theorem xBit_transpose (q : Quadrant) : (transpose q).xBit = q.yBit := by cases q <;> rfl
@[simp] theorem yBit_transpose (q : Quadrant) : (transpose q).yBit = q.xBit := by cases q <;> rfl
@[simp] theorem xBit_rot90CCW (q : Quadrant) : (rot90CCW q).xBit = q.yBit := by cases q <;> rfl
@[simp] theorem yBit_rot90CCW (q : Quadrant) : (rot90CCW q).yBit = !q.xBit := by cases q <;> rfl

end Quadrant

end Quadrant

section Addressing

/-- Horizontal pixel coordinate decoded from a quadtree word (most significant quadrant first). -/
@[expose] def decodeX (w : List Quadrant) : ℕ :=
  binaryValue (w.map Quadrant.xBit)

/-- Vertical pixel coordinate decoded from a quadtree word (most significant quadrant first). -/
@[expose] def decodeY (w : List Quadrant) : ℕ :=
  binaryValue (w.map Quadrant.yBit)

theorem decodeX_lt (w : List Quadrant) : decodeX w < 2 ^ w.length := by
  simpa [decodeX] using binaryValue_lt_two_pow (w.map Quadrant.xBit)

theorem decodeY_lt (w : List Quadrant) : decodeY w < 2 ^ w.length := by
  simpa [decodeY] using binaryValue_lt_two_pow (w.map Quadrant.yBit)

@[simp] theorem decodeX_nil : decodeX [] = 0 := rfl
@[simp] theorem decodeY_nil : decodeY [] = 0 := rfl

theorem decodeX_cons (q : Quadrant) (w : List Quadrant) :
    decodeX (q :: w) = q.xBit.toNat * 2 ^ w.length + decodeX w := by
  simpa [decodeX] using binaryValue_cons q.xBit (w.map Quadrant.xBit)

theorem decodeY_cons (q : Quadrant) (w : List Quadrant) :
    decodeY (q :: w) = q.yBit.toNat * 2 ^ w.length + decodeY w := by
  simpa [decodeY] using binaryValue_cons q.yBit (w.map Quadrant.yBit)

theorem decodeX_append (u v : List Quadrant) :
    decodeX (u ++ v) = decodeX u * 2 ^ v.length + decodeX v := by
  simpa [decodeX] using binaryValue_append (u.map Quadrant.xBit) (v.map Quadrant.xBit)

theorem decodeY_append (u v : List Quadrant) :
    decodeY (u ++ v) = decodeY u * 2 ^ v.length + decodeY v := by
  simpa [decodeY] using binaryValue_append (u.map Quadrant.yBit) (v.map Quadrant.yBit)

theorem decodeX_snoc (w : List Quadrant) (q : Quadrant) :
    decodeX (w ++ [q]) = 2 * decodeX w + q.xBit.toNat := by
  simpa [decodeX] using binaryValue_snoc (w.map Quadrant.xBit) q.xBit

theorem decodeY_snoc (w : List Quadrant) (q : Quadrant) :
    decodeY (w ++ [q]) = 2 * decodeY w + q.yBit.toNat := by
  simpa [decodeY] using binaryValue_snoc (w.map Quadrant.yBit) q.yBit

/-- The length-`k` quadtree word addressing pixel `(x, y)` in a `2 ^ k × 2 ^ k` grid. -/
@[expose] def pixelAddress (k : ℕ) (x y : Fin (2 ^ k)) : List Quadrant :=
  List.zipWith Quadrant.ofBits (binaryWord k x.val) (binaryWord k y.val)

@[simp] theorem length_pixelAddress (k : ℕ) (x y : Fin (2 ^ k)) :
    (pixelAddress k x y).length = k := by
  simp [pixelAddress, length_binaryWord x.isLt, length_binaryWord y.isLt]

theorem map_xBit_pixelAddress (k : ℕ) (x y : Fin (2 ^ k)) :
    (pixelAddress k x y).map Quadrant.xBit = binaryWord k x.val :=
  List.ext_getElem (by simp [length_binaryWord x.isLt]) fun _ _ _ => by simp [pixelAddress]

theorem map_yBit_pixelAddress (k : ℕ) (x y : Fin (2 ^ k)) :
    (pixelAddress k x y).map Quadrant.yBit = binaryWord k y.val :=
  List.ext_getElem (by simp [length_binaryWord y.isLt]) fun _ _ _ => by simp [pixelAddress]

@[simp] theorem decodeX_pixelAddress (k : ℕ) (x y : Fin (2 ^ k)) :
    decodeX (pixelAddress k x y) = x.val := by
  rw [decodeX, map_xBit_pixelAddress, binaryValue_binaryWord]

@[simp] theorem decodeY_pixelAddress (k : ℕ) (x y : Fin (2 ^ k)) :
    decodeY (pixelAddress k x y) = y.val := by
  rw [decodeY, map_yBit_pixelAddress, binaryValue_binaryWord]

theorem pixelAddress_decode (w : List Quadrant) :
    pixelAddress w.length ⟨decodeX w, decodeX_lt w⟩ ⟨decodeY w, decodeY_lt w⟩ = w :=
  List.ext_getElem (by simp) fun _ _ _ => by
    have hx := binaryWord_binaryValue (w.map Quadrant.xBit)
    have hy := binaryWord_binaryValue (w.map Quadrant.yBit)
    simp_all [pixelAddress, decodeX, decodeY]

theorem pixelAddress_eq_of_decode_eq {w : List Quadrant} {k : ℕ} (hk : w.length = k)
    {x y : Fin (2 ^ k)} (hx : decodeX w = x.val) (hy : decodeY w = y.val) :
    w = pixelAddress k x y := by
  subst hk
  simpa [show (⟨decodeX w, decodeX_lt w⟩ : Fin _) = x from Fin.ext hx,
    show (⟨decodeY w, decodeY_lt w⟩ : Fin _) = y from Fin.ext hy] using (pixelAddress_decode w).symm

/-- Coordinate bound for subsquares: if `a < 2 ^ m` and `b < 2 ^ d` then
`a * 2 ^ d + b < 2 ^ (m + d)`. -/
theorem subsquare_coord_lt {m d a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ d) :
    a * 2 ^ d + b < 2 ^ (m + d) := by
  have := Nat.mul_le_mul_right (2 ^ d) ha
  grind [pow_add, Nat.succ_mul]

/-- Concatenating a prefix `u` with a subpixel address yields the exact subsquare pixel address. -/
theorem pixelAddress_append (u : List Quadrant) (k : ℕ) (x y : Fin (2 ^ k)) :
    u ++ pixelAddress k x y =
      pixelAddress (u.length + k)
        ⟨decodeX u * 2 ^ k + x.val, subsquare_coord_lt (decodeX_lt u) x.isLt⟩
        ⟨decodeY u * 2 ^ k + y.val, subsquare_coord_lt (decodeY_lt u) y.isLt⟩ :=
  pixelAddress_eq_of_decode_eq (by simp) (by simp [decodeX_append]) (by simp [decodeY_append])

/-- The quadtree bijection between length-`k` quadrant words and the `2 ^ k × 2 ^ k` pixel grid. -/
@[expose] def quadtreeEquiv (k : ℕ) : (Fin k → Quadrant) ≃ Fin (2 ^ k) × Fin (2 ^ k) where
  toFun u :=
    (⟨decodeX (List.ofFn u), by simpa using decodeX_lt (List.ofFn u)⟩,
     ⟨decodeY (List.ofFn u), by simpa using decodeY_lt (List.ofFn u)⟩)
  invFun xy i := (pixelAddress k xy.1 xy.2)[i.val]'(by simp)
  left_inv u := by
    funext i
    have heq : List.ofFn u =
        pixelAddress k
          ⟨decodeX (List.ofFn u), by simpa using decodeX_lt (List.ofFn u)⟩
          ⟨decodeY (List.ofFn u), by simpa using decodeY_lt (List.ofFn u)⟩ :=
      pixelAddress_eq_of_decode_eq List.length_ofFn rfl rfl
    have hget := congrArg (fun l => l[i.val]?) heq.symm
    have hi : i.val < k := i.isLt
    simp only [List.getElem?_eq_getElem (by simp [hi] : i.val < (pixelAddress k _ _).length),
      List.getElem?_eq_getElem (by simp [hi] : i.val < (List.ofFn u).length),
      Option.some.injEq, List.getElem_ofFn] at hget
    exact hget
  right_inv xy := by
    have hofFn : List.ofFn (fun i : Fin k => (pixelAddress k xy.1 xy.2)[i.val]'(by simp)) =
        pixelAddress k xy.1 xy.2 :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    exact Prod.ext (Fin.ext (by simp [hofFn])) (Fin.ext (by simp [hofFn]))

theorem ofFn_quadtreeEquiv_symm (k : ℕ) (xy : Fin (2 ^ k) × Fin (2 ^ k)) :
    List.ofFn ((quadtreeEquiv k).symm xy) = pixelAddress k xy.1 xy.2 :=
  List.ext_getElem (by simp) fun i _ _ => by simp [quadtreeEquiv]

/-- Complement bound for reflected pixel coordinates: `2 ^ k - 1 - x < 2 ^ k`. -/
theorem decode_sub_lt {k : ℕ} (x : Fin (2 ^ k)) : 2 ^ k - 1 - x.val < 2 ^ k := by
  grind [Nat.two_pow_pos]

end Addressing

section Rendering

variable {F : Type*} [CommRing F]

/-- Render a multiresolution image `f : Series F Quadrant` at resolution `2 ^ k × 2 ^ k`
as a southwest-indexed finite pixel grid `Fin (2 ^ k) → Fin (2 ^ k) → F`. -/
@[expose] def render (f : Series F Quadrant) (k : ℕ) : Fin (2 ^ k) → Fin (2 ^ k) → F :=
  fun x y => f (pixelAddress k x y)

/-- Zooming into subsquare `u` via `Rep.shift u` renders the corresponding `2 ^ k × 2 ^ k`
sub-block of the `2 ^ (u.length + k) × 2 ^ (u.length + k)` image. -/
theorem render_shift {Q : Type*} [Fintype Q] (r : Rep F Quadrant Q) (u : List Quadrant)
    (k : ℕ) (x y : Fin (2 ^ k)) :
    render (r.shift u).series k x y =
      render r.series (u.length + k)
        ⟨decodeX u * 2 ^ k + x.val, subsquare_coord_lt (decodeX_lt u) x.isLt⟩
        ⟨decodeY u * 2 ^ k + y.val, subsquare_coord_lt (decodeY_lt u) y.isLt⟩ := by
  rw [render, Rep.shift_series, pixelAddress_append, render]

/-- **Multiresolution block-sum consistency** ([CulikKari1997]): for an average-preserving
image `f`, summing the `2 ^ d × 2 ^ d` subpixels of `(x, y)` at resolution `j + d` yields
`4 ^ d * render f j x y`. -/
theorem sum_render_subsquare {f : Series F Quadrant} (hf : f.IsAveragePreserving)
    (j d : ℕ) (x y : Fin (2 ^ j)) :
    ∑ dx : Fin (2 ^ d), ∑ dy : Fin (2 ^ d),
        render f (j + d)
          ⟨x.val * 2 ^ d + dx.val, subsquare_coord_lt x.isLt dx.isLt⟩
          ⟨y.val * 2 ^ d + dy.val, subsquare_coord_lt y.isLt dy.isLt⟩ =
      (4 : F) ^ d * render f j x y := by
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv (quadtreeEquiv d).symm _
    (fun u => f (pixelAddress j x y ++ List.ofFn u)) fun p => by
      simp only [render, ofFn_quadtreeEquiv_symm, pixelAddress_append]
      exact congrArg f (pixelAddress_eq_of_decode_eq (by simp) (by simp) (by simp))]
  simpa [render, Quadrant.card_quadrant] using hf.sum_append_ofFn (pixelAddress j x y) d

/-- **Global integral invariance** ([CulikKari1997]): the sum of all `4 ^ k` pixels of an
average-preserving image at resolution `k` equals `4 ^ k * f []`. -/
theorem sum_render_eq {f : Series F Quadrant} (hf : f.IsAveragePreserving) (k : ℕ) :
    ∑ x : Fin (2 ^ k), ∑ y : Fin (2 ^ k), render f k x y = (4 : F) ^ k * f [] := by
  simpa [render, pixelAddress] using sum_render_subsquare hf 0 k ⟨0, by decide⟩ ⟨0, by decide⟩

/-- **Coarser-resolution uniqueness**: over an integral domain with `(2 : K) ≠ 0`, two
average-preserving images that agree at resolution `k` agree at every coarser resolution
`j ≤ k`. -/
theorem render_eq_of_le {K : Type*} [CommRing K] [IsDomain K] [NeZero (2 : K)]
    {f g : Series K Quadrant} (hf : f.IsAveragePreserving) (hg : g.IsAveragePreserving)
    {j k : ℕ} (hjk : j ≤ k) (hk : render f k = render g k) :
    render f j = render g j := by
  have : NeZero (Fintype.card Quadrant : K) :=
    ⟨Quadrant.card_quadrant.symm ▸ (by norm_num : (2 : K) * 2 = ((4 : ℕ) : K)) ▸
      mul_ne_zero (NeZero.ne (2 : K)) (NeZero.ne 2)⟩
  funext x y
  exact hf.eq_of_eq_on_length hg (k := k) (fun u hu => by
    rw [pixelAddress_eq_of_decode_eq hu (x := ⟨decodeX u, hu ▸ decodeX_lt u⟩)
      (y := ⟨decodeY u, hu ▸ decodeY_lt u⟩) rfl rfl]
    exact congrFun (congrFun hk _) _) (by simp [hjk])

private theorem binaryValue_map_not_binaryWord {k : ℕ} (x : Fin (2 ^ k)) :
    binaryValue ((binaryWord k x.val).map (!·)) = 2 ^ k - 1 - x.val := by
  have h (w : List Bool) : binaryValue (w.map (!·)) + binaryValue w + 1 = 2 ^ w.length := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w b ih => cases b <;> grind [binaryValue_snoc, pow_succ]
  have := h (binaryWord k x.val)
  grind [length_binaryWord x.isLt, binaryValue_binaryWord]

/-- Generic helper relating `Rep.comap σ` on rendered grids to coordinate transformations. -/
private theorem render_comap_eq {Q : Type*} [Fintype Q] (r : Rep F Quadrant Q)
    (σ : Quadrant → Quadrant) (k : ℕ) (x y x' y' : Fin (2 ^ k))
    (hx : decodeX ((pixelAddress k x y).map σ) = x'.val)
    (hy : decodeY ((pixelAddress k x y).map σ) = y'.val) :
    render (r.comap σ).series k x y = render r.series k x' y' := by
  rw [render, Rep.comap_series, render, pixelAddress_eq_of_decode_eq (by simp) hx hy]

/-- Horizontal reflection on rendered pixels via `Rep.comap Quadrant.flipH`. -/
theorem render_flipH {Q : Type*} [Fintype Q] (r : Rep F Quadrant Q) (k : ℕ) (x y : Fin (2 ^ k)) :
    render (r.comap Quadrant.flipH).series k x y =
      render r.series k ⟨2 ^ k - 1 - x.val, decode_sub_lt x⟩ y :=
  render_comap_eq r Quadrant.flipH k x y _ y
    (by simp [← binaryValue_map_not_binaryWord x, ← map_xBit_pixelAddress k x y, decodeX,
      Function.comp_def])
    (by simp [decodeY, Function.comp_def, map_yBit_pixelAddress])

/-- Vertical reflection on rendered pixels via `Rep.comap Quadrant.flipV`. -/
theorem render_flipV {Q : Type*} [Fintype Q] (r : Rep F Quadrant Q) (k : ℕ) (x y : Fin (2 ^ k)) :
    render (r.comap Quadrant.flipV).series k x y =
      render r.series k x ⟨2 ^ k - 1 - y.val, decode_sub_lt y⟩ :=
  render_comap_eq r Quadrant.flipV k x y x _
    (by simp [decodeX, Function.comp_def, map_xBit_pixelAddress])
    (by simp [← binaryValue_map_not_binaryWord y, ← map_yBit_pixelAddress k x y, decodeY,
      Function.comp_def])

/-- Transposition on rendered pixels via `Rep.comap Quadrant.transpose`. -/
theorem render_transpose {Q : Type*} [Fintype Q] (r : Rep F Quadrant Q) (k : ℕ)
    (x y : Fin (2 ^ k)) :
    render (r.comap Quadrant.transpose).series k x y = render r.series k y x :=
  render_comap_eq r Quadrant.transpose k x y y x
    (by simp [decodeX, Function.comp_def, map_yBit_pixelAddress])
    (by simp [decodeY, Function.comp_def, map_xBit_pixelAddress])

/-- 90° counterclockwise rotation on rendered pixels via `Rep.comap Quadrant.rot90CCW`:
pixel `(x, y)` in the rotated image samples `(y, 2 ^ k - 1 - x)` of the original image. -/
theorem render_rot90CCW {Q : Type*} [Fintype Q] (r : Rep F Quadrant Q) (k : ℕ)
    (x y : Fin (2 ^ k)) :
    render (r.comap Quadrant.rot90CCW).series k x y =
      render r.series k y ⟨2 ^ k - 1 - x.val, decode_sub_lt x⟩ :=
  render_comap_eq r Quadrant.rot90CCW k x y y _
    (by simp [decodeX, Function.comp_def, map_yBit_pixelAddress])
    (by simp [← binaryValue_map_not_binaryWord x, ← map_xBit_pixelAddress k x y, decodeY,
      Function.comp_def])

end Rendering

section FiniteGridRealization

variable {K : Type*} [Field K]

/-- Nodes of the full depth-`k` quadtree: resolution level `j ≤ k` paired with pixel `(x, y)`. -/
abbrev GridState (k : ℕ) : Type :=
  Σ j : Fin (k + 1), Fin (2 ^ j.val) × Fin (2 ^ j.val)

/-- Root node (depth `0`, pixel `(0, 0)`) of the depth-`k` quadtree. -/
private def rootGridState (k : ℕ) : GridState k :=
  ⟨⟨0, Nat.zero_lt_succ k⟩, (⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩)⟩

/-- Deterministic quadtree transition: descend into child quadrant `q` below depth `k`, and
self-loop at depth-`k` leaves. -/
private def stepGridState {k : ℕ} (s : GridState k) (q : Quadrant) : GridState k :=
  match s with
  | ⟨j, (x, y)⟩ =>
    if hj : j.val < k then
      ⟨⟨j.val + 1, Nat.succ_lt_succ hj⟩,
        (⟨2 * x.val + q.xBit.toNat, by
          have := x.isLt
          rw [pow_succ']
          cases q.xBit <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩,
         ⟨2 * y.val + q.yBit.toNat, by
          have := y.isLt
          rw [pow_succ']
          cases q.yBit <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩)⟩
    else
      ⟨j, (x, y)⟩

/-- Evaluate a `2 ^ k × 2 ^ k` grid on a length-`k` quadrant word (and `0` on other lengths). -/
private def evalGrid (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K) (w : List Quadrant) : K :=
  if h : w.length = k then
    P ⟨decodeX w, h ▸ decodeX_lt w⟩ ⟨decodeY w, h ▸ decodeY_lt w⟩
  else 0

private theorem evalGrid_of_length {k : ℕ} (P : Fin (2 ^ k) → Fin (2 ^ k) → K)
    {w : List Quadrant} (hw : w.length = k) :
    evalGrid k P w = P ⟨decodeX w, hw ▸ decodeX_lt w⟩ ⟨decodeY w, hw ▸ decodeY_lt w⟩ := by
  simp [evalGrid, hw]

/-- Canonical multiresolution completion of a finite `2 ^ k × 2 ^ k` picture `P`: words of length
`≥ k` read their length-`k` prefix (piecewise-constant upsampling), and words of length `< k`
average over their length-`k` extensions (block-average downsampling). -/
def gridSeries (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K) : Series K Quadrant :=
  fun w =>
    if k ≤ w.length then
      evalGrid k P (w.take k)
    else
      ((4 : K) ^ (k - w.length))⁻¹ *
        ∑ v : Fin (k - w.length) → Quadrant, evalGrid k P (w ++ List.ofFn v)

/-- On words of length `≥ k`, `gridSeries k P` evaluates `P` at the length-`k` prefix. -/
theorem gridSeries_of_le_length (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K)
    {w : List Quadrant} (hw : k ≤ w.length) :
    gridSeries k P w =
      P ⟨decodeX (w.take k), by simpa [List.length_take_of_le hw] using decodeX_lt (w.take k)⟩
        ⟨decodeY (w.take k), by simpa [List.length_take_of_le hw] using decodeY_lt (w.take k)⟩ := by
  simp only [gridSeries, hw, ↓reduceIte, evalGrid_of_length P (List.length_take_of_le hw)]

/-- Finite quadtree WFA realizing a `2 ^ k × 2 ^ k` picture `P` at resolution `k`, with
piecewise-constant upsampling and block-average downsampling. -/
def repOfGrid (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K) :
    Rep K Quadrant (GridState k) where
  lam s := if s = rootGridState k then 1 else 0
  mu q := Matrix.of fun s s' => if stepGridState s q = s' then 1 else 0
  gam := fun ⟨j, (x, y)⟩ => gridSeries k P (pixelAddress j.val x y)

private theorem repOfGrid_tail (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K)
    (w : List Quadrant) (s : GridState k) :
    (repOfGrid k P).tail w s = (repOfGrid k P).gam (w.foldl stepGridState s) := by
  induction w generalizing s with
  | nil => rfl
  | cons q w ih =>
    simp only [Rep.tail, Matrix.mulVec, dotProduct, ih]
    simp [repOfGrid]

private theorem foldl_stepGridState_of_le (k : ℕ) (w : List Quadrant) (hw : w.length ≤ k) :
    w.foldl stepGridState (rootGridState k) =
      ⟨⟨w.length, Nat.lt_succ_of_le hw⟩,
        (⟨decodeX w, decodeX_lt w⟩, ⟨decodeY w, decodeY_lt w⟩)⟩ := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w q ih =>
    have hw' : w.length < k := by grind
    rw [List.foldl_append, ih (le_of_lt hw'), List.foldl_cons, List.foldl_nil, stepGridState,
      dite_eq_left_of_eq_true (eq_true hw')]
    refine Sigma.ext (Fin.ext (by simp)) ?_
    simp only [decodeX_snoc, decodeY_snoc]
    have hheq {m n a b : ℕ} (hm : m = n) {ha₁ hb₁ ha₂ hb₂} :
        ((⟨a, ha₁⟩, ⟨b, hb₁⟩) : Fin m × Fin m) ≍ ((⟨a, ha₂⟩, ⟨b, hb₂⟩) : Fin n × Fin n) := by
      cases hm
      rfl
    exact hheq (by simp)

private theorem foldl_stepGridState_leaf {k : ℕ} (s : GridState k) (hs : s.1.val = k)
    (w : List Quadrant) : w.foldl stepGridState s = s := by
  rcases s with ⟨j, x, y⟩
  induction w with
  | nil => rfl
  | cons q w ih => simp [stepGridState, Nat.not_lt.mpr hs.ge, ih]

/-- `repOfGrid k P` realizes `gridSeries k P` on every quadtree word `w`. -/
theorem repOfGrid_series (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K) (w : List Quadrant) :
    (repOfGrid k P).series w = gridSeries k P w := by
  simp only [Rep.series, dotProduct, repOfGrid_tail]
  simp only [repOfGrid, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hk : k ≤ w.length
  · have hlen : (w.take k).length = k := List.length_take_of_le hk
    rw [← List.take_append_drop k w, List.foldl_append,
      foldl_stepGridState_of_le k _ hlen.le, foldl_stepGridState_leaf _ hlen, pixelAddress_decode]
    simp [gridSeries, hk, hlen, List.take_take]
  · rw [foldl_stepGridState_of_le k w (by omega), pixelAddress_decode]

/-- Unified formula for `gridSeries k P u` whenever `u.length ≤ k`. -/
private theorem gridSeries_of_le (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K)
    (u : List Quadrant) (hu : u.length ≤ k) :
    gridSeries k P u =
      ((4 : K) ^ (k - u.length))⁻¹ *
        ∑ v : Fin (k - u.length) → Quadrant, evalGrid k P (u ++ List.ofFn v) := by
  by_cases hk : k ≤ u.length
  · obtain rfl : k = u.length := le_antisymm hk hu
    simp [gridSeries, List.take_of_length_le hu]
  · simp [gridSeries, hk]

/-- On words of length `≤ k`, `gridSeries k P` averages `P` over all length-`k` extensions. -/
theorem gridSeries_of_length_le (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K)
    {w : List Quadrant} (hw : w.length ≤ k) :
    gridSeries k P w =
      ((4 : K) ^ (k - w.length))⁻¹ *
        ∑ v : Fin (k - w.length) → Quadrant,
          P ⟨decodeX (w ++ List.ofFn v),
              by simpa [Nat.add_sub_of_le hw] using decodeX_lt (w ++ List.ofFn v)⟩
            ⟨decodeY (w ++ List.ofFn v),
              by simpa [Nat.add_sub_of_le hw] using decodeY_lt (w ++ List.ofFn v)⟩ := by
  rw [gridSeries_of_le k P w hw]
  exact congrArg _ (Finset.sum_congr rfl fun v _ =>
    evalGrid_of_length P (by simp [Nat.add_sub_of_le hw]))

/-- The canonical multiresolution completion `gridSeries k P` is average-preserving whenever
`(2 : K) ≠ 0`. -/
theorem gridSeries_isAveragePreserving [NeZero (2 : K)]
    (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K) :
    (gridSeries k P).IsAveragePreserving := by
  intro w
  rw [Quadrant.card_quadrant]
  by_cases hk : k ≤ w.length
  · simp only [gridSeries, hk, show ∀ q : Quadrant, k ≤ (w ++ [q]).length by grind,
      ↓reduceIte, List.take_append_of_le_length hk, Finset.sum_const, Finset.card_univ,
      Quadrant.card_quadrant, nsmul_eq_mul]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_not_ge hk)
    have h4 : (4 : K) ≠ 0 :=
      (by norm_num : (2 : K) * 2 = 4) ▸ mul_ne_zero (NeZero.ne (2 : K)) (NeZero.ne 2)
    have hgs (u : List Quadrant) {m : ℕ} (hu : u.length ≤ w.length + d + 1)
        (hm : w.length + d + 1 - u.length = m) :
        gridSeries (w.length + d + 1) P u =
          ((4 : K) ^ m)⁻¹ *
            ∑ v : Fin m → Quadrant, evalGrid (w.length + d + 1) P (u ++ List.ofFn v) :=
      hm ▸ gridSeries_of_le _ P u hu
    rw [Finset.sum_congr rfl fun q _ => hgs (w ++ [q]) (m := d) (by grind) (by simp),
      hgs w (m := d + 1) (by omega) (by omega), ← Finset.mul_sum, ← mul_assoc,
      show ((4 : ℕ) : K) * ((4 : K) ^ (d + 1))⁻¹ = ((4 : K) ^ d)⁻¹ by
        rw [Nat.cast_ofNat, pow_succ', mul_inv, mul_inv_cancel_left₀ h4]]
    congr 1
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (d + 1) => Quadrant).symm _ _ fun v => by
      rw [List.ofFn_succ, List.append_assoc, List.singleton_append]
      rfl).symm

/-- **`repOfGrid k P` is average-preserving** ([CulikKari1997]): every state of the finite
quadtree WFA satisfies the eigenvalue-4 condition `∑ q, mu q *ᵥ gam = 4 • gam`. -/
theorem repOfGrid_isAveragePreserving [NeZero (2 : K)]
    (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K) :
    (repOfGrid k P).IsAveragePreserving := by
  ext ⟨j, x, y⟩
  simp only [repOfGrid, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j.val < k
  · refine (Finset.sum_congr rfl fun q _ => ?_).trans
      (gridSeries_isAveragePreserving k P (pixelAddress j.val x y))
    rw [stepGridState, dite_eq_left_of_eq_true (eq_true hj)]
    exact congrArg (gridSeries k P)
      (pixelAddress_eq_of_decode_eq (by simp)
        (by simp [decodeX_snoc]) (by simp [decodeY_snoc])).symm
  · rw [Finset.sum_congr rfl fun q _ =>
      by rw [stepGridState, dite_eq_right_of_eq_false (eq_false hj)]]
    simp

/-- **Exact finite-picture realization**: `repOfGrid k P` renders identically to `P` at
resolution `k`. -/
theorem render_repOfGrid_self (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K) :
    render (repOfGrid k P).series k = P := by
  funext x y
  simp [render, repOfGrid_series, gridSeries_of_le_length, List.take_of_length_le]

/-- **Piecewise-constant upsampling**: at any finer resolution `k + d`, `repOfGrid k P` replicates
each pixel of `P` across its `2 ^ d × 2 ^ d` sub-block. -/
theorem render_repOfGrid_add (k d : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K)
    (x y : Fin (2 ^ (k + d))) :
    render (repOfGrid k P).series (k + d) x y =
      P ⟨x.val / 2 ^ d,
          by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d), ← pow_add]; exact x.isLt⟩
        ⟨y.val / 2 ^ d,
          by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d), ← pow_add]; exact y.isLt⟩ := by
  rw [render, repOfGrid_series, gridSeries_of_le_length k P (by simp)]
  have hdiv {n : ℕ} (hn : n < 2 ^ (k + d)) :
      binaryValue ((binaryWord (k + d) n).take k) = n / 2 ^ d := by
    have h := (isPrefix_iff_binaryValue (h := (binaryWord (k + d) n).take k)
      (by simp [length_binaryWord hn])).mp (List.take_prefix _ _)
    simp only [length_binaryWord hn, List.length_take, Nat.min_eq_left (Nat.le_add_right k d),
      Nat.add_sub_cancel_left, binaryValue_binaryWord] at h
    exact (Nat.div_eq_of_lt_le h.1 h.2).symm
  congr 1 <;> exact Fin.ext (by
    simp [decodeX, decodeY, List.map_take, map_xBit_pixelAddress, map_yBit_pixelAddress,
      hdiv x.isLt, hdiv y.isLt])

/-- **Block-average downsampling**: at any coarser resolution `j ≤ k`, `repOfGrid k P` yields the
exact arithmetic mean of the corresponding `2 ^ (k - j) × 2 ^ (k - j)` block of `P`. -/
theorem render_repOfGrid_le [NeZero (2 : K)] (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K)
    {j : ℕ} (hjk : j ≤ k) (x y : Fin (2 ^ j)) :
    render (repOfGrid k P).series j x y =
      ((4 : K) ^ (k - j))⁻¹ *
        ∑ dx : Fin (2 ^ (k - j)), ∑ dy : Fin (2 ^ (k - j)),
          P ⟨x.val * 2 ^ (k - j) + dx.val, by
              have := subsquare_coord_lt x.isLt dx.isLt; rwa [Nat.add_sub_of_le hjk] at this⟩
            ⟨y.val * 2 ^ (k - j) + dy.val, by
              have := subsquare_coord_lt y.isLt dy.isLt; rwa [Nat.add_sub_of_le hjk] at this⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  have h4pow : (4 : K) ^ d ≠ 0 := pow_ne_zero d <|
    (by norm_num : (2 : K) * 2 = 4) ▸ mul_ne_zero (NeZero.ne (2 : K)) (NeZero.ne 2)
  have hsum := render_repOfGrid_self (j + d) P ▸
    sum_render_subsquare (repOfGrid_isAveragePreserving (j + d) P).series j d x y
  simp only [Nat.add_sub_cancel_left]
  rw [eq_comm, inv_mul_eq_iff_eq_mul₀ h4pow, ← hsum]
  exact Fintype.sum_equiv (finCongr (by simp : 2 ^ (j + d - j) = 2 ^ d)) _ _ fun _ =>
    Fintype.sum_equiv (finCongr (by simp : 2 ^ (j + d - j) = 2 ^ d)) _ _ fun _ => rfl

/-- **Uniqueness of coarser resolutions**: any average-preserving multiresolution image matching
`P` at resolution `k` agrees with `(repOfGrid k P).series` at every coarser resolution `j ≤ k`. -/
theorem render_repOfGrid_unique [NeZero (2 : K)] (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K)
    {f : Series K Quadrant} (hf : f.IsAveragePreserving) (hfk : render f k = P)
    {j : ℕ} (hjk : j ≤ k) :
    render f j = render (repOfGrid k P).series j :=
  render_eq_of_le hf (repOfGrid_isAveragePreserving k P).series hjk
    (hfk.trans (render_repOfGrid_self k P).symm)

end FiniteGridRealization

section ExamplesAndTransformations

section Ramp

variable {K : Type*} [Field K]

/-- Two-state WFA for the horizontal linear gradient `x` on `[0, 1]²` ([CulikKari1997]).
State `false` represents the constant image `1`; state `true` represents the linear ramp `x`. -/
@[expose] def rampX : Rep K Quadrant Bool where
  lam b := if b then 1 else 0
  mu q := Matrix.of fun b b' =>
    match b, b' with
    | false, false => 1
    | false, true => 0
    | true, false => if q.xBit then (2 : K)⁻¹ else 0
    | true, true => (2 : K)⁻¹
  gam b := if b then (2 : K)⁻¹ else 1

/-- `rampX` is average-preserving over any field of characteristic `≠ 2`. -/
theorem rampX_isAveragePreserving [NeZero (2 : K)] : (rampX (K := K)).IsAveragePreserving := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  ext b
  simp only [Finset.sum_apply, Quadrant.sum_quadrant, rampX, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fintype.sum_bool, Pi.smul_apply, smul_eq_mul, Quadrant.card_quadrant]
  cases b <;> simp [Quadrant.xBit] <;> field_simp <;> ring

/-- Exact pixel-midpoint rendering of `rampX` at every resolution `k`. -/
theorem render_rampX [NeZero (2 : K)] (k : ℕ) (x y : Fin (2 ^ k)) :
    render (rampX (K := K)).series k x y = (2 * (x.val : K) + 1) / (2 : K) ^ (k + 1) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have htail (w : List Quadrant) : (rampX (K := K)).tail w false = 1 ∧
      (rampX (K := K)).tail w true = (2 * (decodeX w : K) + 1) / (2 : K) ^ (w.length + 1) := by
    induction w with
    | nil => simp [Rep.tail, rampX]
    | cons q w ih =>
      simp only [Rep.tail, Matrix.mulVec, dotProduct, Fintype.sum_bool, ih.1, ih.2]
      refine ⟨by simp [rampX], ?_⟩
      simp only [rampX, Matrix.of_apply, mul_one, List.length_cons, decodeX_cons]
      cases q.xBit <;> simp only [Bool.toNat_false, Bool.toNat_true, ↓reduceIte,
        Bool.false_eq_true, zero_mul, one_mul, zero_add, Nat.cast_add, Nat.cast_pow,
        Nat.cast_ofNat] <;> field_simp <;> ring
  simp only [render, Rep.series, dotProduct, Fintype.sum_bool, (htail _).2,
    decodeX_pixelAddress, length_pixelAddress]
  simp [rampX]

/-- Two-state WFA for the vertical linear gradient `y` on `[0, 1]²`, obtained by transposing
`rampX` via `Rep.comap Quadrant.transpose`. -/
@[expose] def rampY : Rep K Quadrant Bool :=
  (rampX (K := K)).comap Quadrant.transpose

/-- `rampY` is average-preserving over any field of characteristic `≠ 2`. -/
theorem rampY_isAveragePreserving [NeZero (2 : K)] : (rampY (K := K)).IsAveragePreserving :=
  rampX_isAveragePreserving.comap_equiv Quadrant.transpose

/-- Exact pixel-midpoint rendering of `rampY` at every resolution `k`. -/
theorem render_rampY [NeZero (2 : K)] (k : ℕ) (x y : Fin (2 ^ k)) :
    render (rampY (K := K)).series k x y = (2 * (y.val : K) + 1) / (2 : K) ^ (k + 1) := by
  rw [rampY, render_transpose, render_rampX]

end Ramp

section Shifts

variable {F : Type*} [CommRing F]

/-- Two-state carry WFT ([CulikKari1997]) shifting a `2 ^ k × 2 ^ k` image cyclically left
by 1 pixel (`(x, y) ↦ ((x + 1) % 2 ^ k, y)`). State `c : Bool` tracks the carry out of the current
bit position. -/
@[expose] def shiftLeftX : Rep F (Quadrant × Quadrant) Bool where
  lam _ := 1
  mu ab := Matrix.of fun cOut cIn =>
    if ab.1.yBit = ab.2.yBit ∧ ab.2.xBit.toNat + cIn.toNat = ab.1.xBit.toNat + 2 * cOut.toNat
    then 1 else 0
  gam c := if c then 1 else 0

private theorem shiftLeftX_tail {u v : List Quadrant} (hlen : u.length = v.length) (cOut : Bool) :
    (shiftLeftX (F := F)).tail (u.zip v) cOut =
      if decodeY u = decodeY v ∧ decodeX v + 1 = decodeX u + cOut.toNat * 2 ^ v.length
      then 1 else 0 := by
  induction u generalizing v cOut with
  | nil => cases v <;> cases cOut <;> simp_all [Rep.tail, shiftLeftX]
  | cons a u ih =>
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen.symm
    have hlen' : u.length = v.length := Nat.succ.inj hlen
    simp only [List.zip_cons_cons, Rep.tail, Matrix.mulVec, dotProduct, Fintype.sum_bool, ih hlen']
    simp only [shiftLeftX, Matrix.of_apply, decodeX_cons, decodeY_cons, hlen', List.length_cons,
      pow_succ']
    have huX : decodeX u < 2 ^ v.length := hlen' ▸ decodeX_lt u
    have hvX : decodeX v < 2 ^ v.length := decodeX_lt v
    have hyiff : a.yBit.toNat * 2 ^ v.length + decodeY u =
        b.yBit.toNat * 2 ^ v.length + decodeY v ↔ a.yBit = b.yBit ∧ decodeY u = decodeY v := by
      cases a.yBit <;> cases b.yBit <;> grind [decodeY_lt]
    simp only [hyiff]
    by_cases hy : a.yBit = b.yBit ∧ decodeY u = decodeY v
    · simp only [hy.1, hy.2, true_and, and_self]
      cases a.xBit <;> cases b.xBit <;> cases cOut <;>
        simp only [Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, zero_add, add_zero,
          mul_zero, mul_one, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte] <;>
        split_ifs <;> first | omega | rfl
    · rcases not_and_or.mp hy with h | h <;> simp [h]

/-- Exact weight of `shiftLeftX` on equal-length quadrant words. -/
theorem shiftLeftX_series {u v : List Quadrant} (hlen : u.length = v.length) :
    (shiftLeftX (F := F)).series (u.zip v) =
      if decodeY u = decodeY v ∧ (decodeX v + 1) % 2 ^ v.length = decodeX u then 1 else 0 := by
  simp only [Rep.series, dotProduct, shiftLeftX_tail hlen, Fintype.sum_bool]
  simp only [shiftLeftX, one_mul, Bool.toNat_false, Bool.toNat_true, zero_mul, add_zero]
  have huX : decodeX u < 2 ^ v.length := hlen ▸ decodeX_lt u
  have hvX : decodeX v < 2 ^ v.length := decodeX_lt v
  have hmod : (decodeX v + 1) % 2 ^ v.length = decodeX u ↔
      decodeX v + 1 = decodeX u ∨ decodeX v + 1 = decodeX u + 2 ^ v.length := by
    rcases lt_or_eq_of_le (Nat.add_one_le_of_lt hvX) with h | h <;>
      grind [Nat.mod_eq_of_lt, Nat.mod_self]
  split_ifs <;> simp_all

/-- **Cyclic 1-pixel horizontal shift** ([CulikKari1997]): at every resolution `k`,
`shiftLeftX` shifts the rendered image left by 1 pixel modulo `2 ^ k`. -/
theorem render_shiftLeftX (f : Series F Quadrant) (k : ℕ) (x y : Fin (2 ^ k)) :
    render ((shiftLeftX (F := F)).applySeries f) k x y =
      render f k ⟨(x.val + 1) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ y := by
  rw [render, render, Rep.applySeries_eq_of_unique _ _
    (u₀ := pixelAddress k ⟨(x.val + 1) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ y) (by simp)
    fun u hu hne => by
      rw [shiftLeftX_series hu, ite_eq_right_iff]
      rintro ⟨hy, hx⟩
      exact absurd (pixelAddress_eq_of_decode_eq (by simpa using hu) (by simpa using hx.symm)
        (by simpa using hy)) hne]
  simp [shiftLeftX_series]

/-- Two-state output-balanced WFT shifting an image horizontally by half a period (`x ↦ x + 1/2`
modulo `1`) by flipping the most-significant horizontal bit and copying all remaining quadrants. -/
@[expose] def shiftHalfX : Rep F (Quadrant × Quadrant) Bool where
  lam s := if s then 0 else 1
  mu ab := Matrix.of fun s s' =>
    if s' = true ∧ ((s = false ∧ ab.2 = Quadrant.flipH ab.1) ∨ (s = true ∧ ab.2 = ab.1))
    then 1 else 0
  gam _ := 1

/-- `shiftHalfX` is output-balanced, so `shiftHalfX.applyRep A` preserves
`Rep.IsAveragePreserving`. -/
theorem shiftHalfX_isOutputBalanced : (shiftHalfX (F := F)).IsOutputBalanced := by
  intro a
  ext s
  simp only [shiftHalfX, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_bool, mul_one,
    Finset.sum_apply, Bool.false_eq_true, false_and, ↓reduceIte, true_and]
  cases s <;> simp [Finset.sum_ite_eq']

private theorem shiftHalfX_tail_true {u v : List Quadrant} (hlen : u.length = v.length) :
    (shiftHalfX (F := F)).tail (u.zip v) true = if u = v then 1 else 0 := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [Rep.tail, shiftHalfX]
  | cons a u ih =>
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen.symm
    simp only [List.zip_cons_cons, Rep.tail, Matrix.mulVec, dotProduct, Fintype.sum_bool,
      ih (Nat.succ.inj hlen)]
    simp only [shiftHalfX, Matrix.of_apply, Bool.false_eq_true, false_and, ↓reduceIte, zero_mul,
      true_and, Bool.true_eq_false, false_or, List.cons.injEq]
    by_cases hab : a = b <;> by_cases huv : u = v <;> simp [hab, huv, eq_comm]

private theorem shiftHalfX_series_cons (a b : Quadrant) {u v : List Quadrant}
    (hlen : u.length = v.length) :
    (shiftHalfX (F := F)).series ((a :: u).zip (b :: v)) =
      if b = Quadrant.flipH a ∧ u = v then 1 else 0 := by
  simp only [Rep.series, List.zip_cons_cons, Rep.tail, dotProduct, Fintype.sum_bool, Matrix.mulVec,
    shiftHalfX_tail_true hlen]
  simp only [shiftHalfX, Matrix.of_apply, one_mul, zero_mul, add_zero, Bool.false_eq_true,
    false_and, ↓reduceIte, zero_add, true_and, or_false]
  split_ifs <;> simp_all

/-- **Cyclic half-period horizontal shift**: at every resolution `k + 1`, `shiftHalfX` shifts
the rendered image horizontally by `2 ^ k` pixels modulo `2 ^ (k + 1)` while preserving
`Rep.IsAveragePreserving`. -/
theorem render_shiftHalfX (f : Series F Quadrant) (k : ℕ) (x y : Fin (2 ^ (k + 1))) :
    render ((shiftHalfX (F := F)).applySeries f) (k + 1) x y =
      render f (k + 1)
        ⟨(x.val + 2 ^ k) % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos (k + 1))⟩ y := by
  obtain ⟨b, v', hveq⟩ := List.exists_cons_of_length_eq_add_one (length_pixelAddress (k + 1) x y)
  have hv'len : v'.length = k := by simpa using (congrArg List.length hveq).symm
  have hbx : x.val = b.xBit.toNat * 2 ^ k + decodeX v' := by
    simpa [hveq, decodeX_cons, hv'len] using (decodeX_pixelAddress (k + 1) x y).symm
  have hv'lt : decodeX v' < 2 ^ k := hv'len ▸ decodeX_lt v'
  have huEq : Quadrant.flipH b :: v' = pixelAddress (k + 1)
      ⟨(x.val + 2 ^ k) % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos (k + 1))⟩ y := by
    refine pixelAddress_eq_of_decode_eq (by simp [hv'len]) ?_
      (by simpa [hveq, decodeY_cons] using decodeY_pixelAddress (k + 1) x y)
    dsimp only
    rw [decodeX_cons, Quadrant.xBit_flipH, hv'len, hbx, pow_succ']
    cases b.xBit
    · simpa [Nat.add_comm] using
        (Nat.mod_eq_of_lt (by omega : decodeX v' + 2 ^ k < 2 * 2 ^ k)).symm
    · simpa [show 2 ^ k + decodeX v' + 2 ^ k = decodeX v' + 2 * 2 ^ k by omega,
        Nat.add_mod_right] using (Nat.mod_eq_of_lt (by omega : decodeX v' < 2 * 2 ^ k)).symm
  rw [render, render, Rep.applySeries_eq_of_unique _ _ (u₀ := Quadrant.flipH b :: v')
    (by simp [hv'len]) fun u hu hne => by
      obtain ⟨a, u', rfl⟩ := List.exists_cons_of_length_eq_add_one (by simpa using hu)
      rw [hveq, shiftHalfX_series_cons _ _ (by simp_all), ite_eq_right_iff]
      exact fun ⟨hab, h⟩ => absurd (by simp [hab, h]) hne,
    hveq, shiftHalfX_series_cons _ _ (by simp [hv'len]), huEq]
  simp

end Shifts

section BiLevelSierpinski

variable {F : Type*} [CommRing F]

/-- Two-state deterministic finite automaton ([CulikKari1997]) recognizing quadtree
addresses with no `Quadrant.ne` symbol: the bi-level Sierpiński gasket. -/
@[expose] def sierpinskiDA : DA.FinAcc Bool Quadrant where
  start := true
  tr s q := s && decide (q ≠ Quadrant.ne)
  accept := {true}

instance : DecidablePred (· ∈ sierpinskiDA.accept) :=
  fun b => inferInstanceAs (Decidable (b = true))

private theorem sierpinskiDA_mtr (s : Bool) (w : List Quadrant) :
    sierpinskiDA.mtr s w = (s && w.all (fun q => decide (q ≠ Quadrant.ne))) := by
  induction w generalizing s with
  | nil => simp [FLTS.mtr]
  | cons q w ih => simpa [FLTS.mtr, sierpinskiDA, Bool.and_assoc] using ih (s && decide (q ≠ .ne))

/-- **Bi-level Sierpiński gasket rendering** ([CulikKari1997]): embedding
`sierpinskiDA` via `Rep.ofDA` assigns `1` to pixel `(x, y)` iff `x &&& y = 0` and `0` otherwise. -/
theorem render_sierpinskiDA (k : ℕ) (x y : Fin (2 ^ k)) :
    render (Rep.ofDA (F := F) sierpinskiDA).series k x y =
      if x.val &&& y.val = 0 then 1 else 0 := by
  rw [render, Rep.ofDA_series]
  change (if sierpinskiDA.mtr true (pixelAddress k x y) = true then 1 else 0) = _
  refine if_congr ?_ rfl rfl
  have hne : ∀ a b : Bool, Quadrant.ofBits a b ≠ .ne ↔ (a && b) = false := by decide
  have hget {n j : ℕ} (hn : n < 2 ^ k) (hj : j < k) :
      (binaryWord k n)[j]'(Nat.lt_of_lt_of_eq hj (length_binaryWord hn).symm) =
        n.testBit (k - 1 - j) := by
    have h1 : (binaryWord k n).reverse[k - 1 - j]'(by grind [length_binaryWord]) =
        n.testBit (k - 1 - j) := by simp [binaryWord_reverse_eq_lowBits hn, lowBits]
    simpa [List.getElem_reverse, length_binaryWord hn,
      show k - 1 - (k - 1 - j) = j by omega] using h1
  rw [sierpinskiDA_mtr, Bool.true_and, List.all_eq_true]
  refine ⟨fun hall => Nat.eq_of_testBit_eq fun i => ?_, fun hand q hq => ?_⟩
  · rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
    by_cases hi : i < k
    · have hlen := length_pixelAddress k x y
      simpa [pixelAddress, hget x.isLt (by omega : k - 1 - i < k),
        hget y.isLt (by omega : k - 1 - i < k),
        show k - 1 - (k - 1 - i) = i by omega, hne, Bool.and_eq_false_iff] using
        hall _ (List.getElem_mem (n := k - 1 - i) (by omega))
    · exact Or.inl (Nat.testBit_lt_two_pow
        (x.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi))))
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have hj' : j < k := by simpa using hj
    have hbit : (x.val.testBit (k - 1 - j) && y.val.testBit (k - 1 - j)) = false := by
      simpa [Nat.testBit_and] using congrArg (·.testBit (k - 1 - j)) hand
    simp [pixelAddress, hget x.isLt hj', hget y.isLt hj', hne, hbit]

end BiLevelSierpinski

/-! ### Non-vacuity, boundary, and III.4 fit witnesses -/

/-- Non-average-preserving WFA witness: the constant-1 transition with zero off-diagonal weights
on `sw` only fails `IsAveragePreserving` (`1 ≠ 4`). -/
private example : ¬ (⟨fun _ => (1 : ℚ),
    fun q => Matrix.of fun (_ _ : Unit) => if q = Quadrant.sw then 1 else 0,
    fun _ => 1⟩ : Rep ℚ Quadrant Unit).IsAveragePreserving := by
  intro h
  have h0 := congrFun h ()
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Quadrant.card_quadrant, Fintype.sum_unique, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at h0
  norm_num at h0

/-- Unreachable-state separation: a WFA can realize an average-preserving series (`0`) without
itself satisfying `Rep.IsAveragePreserving` (because an unreachable state violates the eigenvector
condition). -/
private example :
    let r : Rep ℚ Quadrant Bool :=
      ⟨fun b => if b then 0 else 1,
       fun _ => Matrix.of fun b b' => if b = false ∧ b' = false then 1 else 0,
       fun b => if b then 1 else 0⟩
    r.series.IsAveragePreserving ∧ ¬ r.IsAveragePreserving := by
  intro r
  constructor
  · have hzero : ∀ w, r.series w = 0 := fun w => by
      have ht : ∀ w, r.tail w false = 0 := fun w => by
        induction w with
        | nil => rfl
        | cons _ w ih =>
          rw [Rep.tail]
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, ih]
          simp [r]
      rw [Rep.series]
      simp only [dotProduct, Fintype.sum_bool, ht]
      simp [r]
    intro w
    simp [hzero]
  · intro h
    have h1 := congrFun h true
    simp only [r, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Quadrant.card_quadrant, Bool.true_eq_false, false_and, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, mul_one] at h1
    norm_num at h1

/-- Fit with III.4 / `Cslib.WangTile.Rectangle`: any `2 ^ k × 2 ^ k` Wang-tile rectangle projected
to scalar intensities `π : WangTile → ℚ` is realized at resolution `k` by the average-preserving
WFA `repOfGrid`. -/
private example {τ : List WangTile} {k : ℕ} (R : WangTile.Rectangle τ (2 ^ k) (2 ^ k))
    (π : WangTile → ℚ) :
    (repOfGrid k (fun x y => π (R.tile x y))).IsAveragePreserving ∧
      ∀ x y, render (repOfGrid k (fun x y => π (R.tile x y))).series k x y = π (R.tile x y) :=
  ⟨repOfGrid_isAveragePreserving k _,
    fun x y => congrFun (congrFun (render_repOfGrid_self k _) x) y⟩

/-- Applying the output-balanced `shiftHalfX` WFT to the average-preserving `rampX` WFA yields
an average-preserving WFA realizing the half-shifted gradient. -/
private example :
    ((shiftHalfX (F := ℚ)).applyRep (rampX (K := ℚ))).IsAveragePreserving :=
  rampX_isAveragePreserving.applyRep rfl shiftHalfX_isOutputBalanced

end ExamplesAndTransformations

end Cslib.Automata.Weighted.DigitalImage
