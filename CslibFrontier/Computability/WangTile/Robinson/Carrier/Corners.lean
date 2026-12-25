/-
Copyright (c) 2026 lean-wang contributors, Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Stefan Langerman, GPT 5.5/5.6, Chris Henson
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WangTile.Robinson.Carrier.Addresses

/-!
# Centered corner markers of the Robinson scaffold

The canonical seed patches have exactly the arithmetic hierarchy's carrier roles. Every
all-clear index-zero northeast quarter is the center of a recursive frame: inherited markers
lift a center, new markers introduce a center, and boundary copies cannot carry both axes.
Consequently every corner marker has logical payload address `(0, 0)`.

## Main definitions

* `canonicalAddressing`: a canonical seed patch with compatible wire and crossing addresses.

## References

Ported from [lean-wang](https://github.com/edemaine/lean-wang/tree/64268a3), revision
`64268a3`, `ShadedCarrierConcreteRoles`, `ShadedCarrierSquareGeometry` (lines 57–77),
and `ShadedCarrierCornerAddressing` (the centered-marker induction and corner-zero theorem,
lines 247–420, and the addressed-square construction, lines 424–431). The proofs closely
follow the source, with `AddressedSquare` replacing `SquareAddressing`. This is the backward
seed-removal construction after [Robinson1971], in the corrected scaffold of [Ollinger2008]
as presented in [JeandelVanier2020], §3.3, pp. 26–29. Robinson describes the geometric
construction in §7, pp. 201–205; the Ollinger internal locator is not verified.
-/

public section

namespace Cslib.WangTile.Robinson.Carrier

open Canonical

private theorem previousInterior_congr_of_lt
    {left right : Nat → Option Bool} {position : Nat}
    (equal : ∀ coordinate, coordinate < position → left coordinate = right coordinate) :
    previousInterior left position = previousInterior right position := by
  induction position with
  | zero => rfl
  | succ position ih =>
      rw [previousInterior, previousInterior, equal position (Nat.lt_succ_self _)]
      cases right position
      · exact ih fun _ h => equal _ (Nat.lt_succ_of_lt h)
      · rfl

private theorem nextInterior_congr_of_lt
    {left right : Nat → Option Bool} {length position fuel : Nat}
    (bounded : position + fuel ≤ length)
    (equal : ∀ coordinate, coordinate < length → left coordinate = right coordinate) :
    nextInterior left position fuel = nextInterior right position fuel := by
  induction fuel generalizing position with
  | zero => rfl
  | succ fuel ih =>
      rw [nextInterior, nextInterior, equal position (by omega)]
      cases right position
      · exact ih (by omega)
      · rfl

private theorem intervalEdge_congr_of_lt
    {left right : Nat → Option Bool} {length position : Nat}
    (bounded : position ≤ length)
    (equal : ∀ coordinate, coordinate < length → left coordinate = right coordinate) :
    intervalEdge left length position = intervalEdge right length position := by
  rw [intervalEdge, intervalEdge, nextInterior_congr_of_lt (by omega) equal,
    previousInterior_congr_of_lt fun c hc => equal c (hc.trans_le bounded)]

private theorem horizontalCarrier_canonicalPatch_iff
    (level : ℕ) (i j : Fin (side level)) :
    (scaffold.role ((canonicalPatch level seedNode).tile i j)).horizontalCarrier = true ↔
      isHorizontalCarrier level i j = true := by
  have eq := fun x hx => rowInterior_seed_eq_selectedBorder level x j hx j.isLt
  rw [scaffold_role, canonicalPatch, ShadedSite.horizontalCarrier_iff]
  simpa only [site, intervalEdge_congr_of_lt i.isLt.le eq,
    intervalEdge_congr_of_lt (Nat.succ_le_of_lt i.isLt) eq] using
    intervalEdge_pair_iff_horizontalCarrier (transverse := j) i.isLt

private theorem verticalCarrier_canonicalPatch_iff
    (level : ℕ) (i j : Fin (side level)) :
    (scaffold.role ((canonicalPatch level seedNode).tile i j)).verticalCarrier = true ↔
      isVerticalCarrier level i j = true := by
  have eq := fun y hy => columnInterior_seed_eq_selectedBorder level i y i.isLt hy
  rw [scaffold_role, canonicalPatch, ShadedSite.verticalCarrier_iff]
  simpa only [site, isVerticalCarrier, isHorizontalCarrier, intervalEdge_congr_of_lt j.isLt.le eq,
    intervalEdge_congr_of_lt (Nat.succ_le_of_lt j.isLt) eq] using
    intervalEdge_pair_iff_horizontalCarrier (transverse := i) j.isLt

private theorem canonicalPatch_carrierRole (level : ℕ) (i j : Fin (side level)) :
    eraseCorner (scaffold.role ((canonicalPatch level seedNode).tile i j)) =
      carrierRole level i j := by
  have hh := Bool.eq_iff_iff.mpr (horizontalCarrier_canonicalPatch_iff level i j)
  have hv := Bool.eq_iff_iff.mpr (verticalCarrier_canonicalPatch_iff level i j)
  cases hr : scaffold.role ((canonicalPatch level seedNode).tile i j) <;>
    cases isHorizontalCarrier level i j <;> cases isVerticalCarrier level i j <;>
    simp_all [eraseCorner, carrierRole, RouteRole.horizontalCarrier, RouteRole.verticalCarrier]

private theorem quadrantAt_eq_northeast_iff (x y : ℕ) :
    quadrantAt x y = .northeast ↔ x % 2 = 1 ∧ y % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    simp [quadrantAt, Quadrant.ofBits, hx, hy]

/-- Fine quarter coordinate of an inherited northeast quarter. -/
private def liftCoordinate (coordinate : ℕ) : ℕ := 4 * coordinate - 3

private theorem inFrame_succ_liftCoordinate
    (depth : ℕ) {coordinate : ℕ} (positive : 0 < coordinate) :
    inFrame (depth + 1) (liftCoordinate coordinate) =
      inFrame depth coordinate := by
  rw [inFrame_succ_iff_ceilDivFour, liftCoordinate, ceilDivFour_four_mul_sub_three _ positive]

private theorem liftCoordinate_centerResidue
    {depth coordinate : ℕ} (positive : 0 < coordinate)
    (center : coordinate % period depth = 2 * scale depth + 1) :
    liftCoordinate coordinate % period (depth + 1) =
      2 * scale (depth + 1) + 1 := by
  have hsc : scale (depth + 1) = 4 * scale depth := by simp [scale, pow_succ, Nat.mul_comm]
  have hdiv := Nat.mod_add_div coordinate (period depth)
  have hexpr : liftCoordinate coordinate =
      2 * scale (depth + 1) + 1 + period (depth + 1) * (coordinate / period depth) := by
    rw [period_succ, hsc, Nat.mul_assoc, liftCoordinate]
    omega
  have hlt : 2 * scale (depth + 1) + 1 < period (depth + 1) := by
    have := scale_pos (depth + 1)
    rw [period_eq_four_mul_scale]
    omega
  rw [hexpr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- For coordinates at residue one modulo four, inherited positive-depth
frames shift up by one depth and no new depth-one owner is introduced. -/
private theorem depthAt_liftCoordinate
    (bound coordinate : ℕ) (positive : 0 < coordinate)
    (modOne : coordinate % 4 = 1) :
    depthAt (bound + 1) (liftCoordinate coordinate) =
      (depthAt bound coordinate).map (fun depth => depth + 1) := by
  induction bound with
  | zero =>
      rw [depthAt, depthAt, inFrame_succ_liftCoordinate 0 positive]
      simp [inFrame, period, scale, frameStartResidue, frameEndResidue, modOne]
  | succ bound ih =>
      conv_lhs => rw [depthAt]
      conv_rhs => rw [depthAt]
      rw [ih]
      cases depthAt bound coordinate with
      | some _ => rfl
      | none =>
          rw [inFrame_succ_liftCoordinate (bound + 1) positive]
          cases inFrame (bound + 1) coordinate <;> rfl

private theorem horizontalCarrier_of_liftCoordinate
    {level x y : ℕ} (levelPositive : 0 < level)
    (xPositive : 0 < x) (yPositive : 0 < y)
    (xMod : x % 4 = 1) (yMod : y % 4 = 1)
    (fineCarrier : isHorizontalCarrier (level + 1)
      (liftCoordinate x) (liftCoordinate y) = true) :
    isHorizontalCarrier level x y = true := by
  have rowShift : depthAt level (liftCoordinate y) =
      (depthAt (level - 1) y).map (fun depth => depth + 1) := by
    simpa [Nat.sub_add_cancel levelPositive] using
      depthAt_liftCoordinate (level - 1) y yPositive yMod
  cases owner : depthAt (level - 1) y with
  | none => simp [isHorizontalCarrier, rowShift, owner] at fineCarrier
  | some depth =>
      obtain ⟨hIn, hNotBdy⟩ : inFrame (depth + 1) (liftCoordinate x) = true ∧
          onFrameBoundary (depth + 1) (liftCoordinate x) = false := by
        simpa [isHorizontalCarrier, rowShift, owner] using fineCarrier
      simp only [isHorizontalCarrier, owner, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨(inFrame_succ_liftCoordinate depth xPositive).symm.trans hIn,
        Bool.eq_false_iff.2 fun hb => ?_⟩
      simp only [onFrameBoundary, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with hopen | hclose
      · exact ((onFrameBoundary_eq_false_iff _ _).mp hNotBdy).1
          ((openingBoundary_succ_iff depth _).2
            ⟨by simpa [liftCoordinate, ceilDivFour_four_mul_sub_three _ xPositive] using hopen,
              show (4 * x - 3) % 4 = 1 by omega⟩)
      · have h0 := largeClosing_mod_small (depthAt_pos owner) hclose
        simp [period, xMod] at h0

private theorem depthAt_eq_one_of_center_one
    {bound coordinate : ℕ} (boundPositive : 0 < bound)
    (center : coordinate % period 1 = 2 * scale 1 + 1) :
    depthAt bound coordinate = some 1 :=
  depthAt_eq_some_mono
    (by simp [depthAt, inFrame, center, frameStartResidue, frameEndResidue, scale]) boundPositive

/-- A crossing lies at the common center of one horizontal and vertical
carrier frame. -/
private structure Centered (level x y depth : ℕ) : Prop where
  rowOwner : depthAt (level - 1) y = some depth
  columnOwner : depthAt (level - 1) x = some depth
  xCenter : x % period depth = 2 * scale depth + 1
  yCenter : y % period depth = 2 * scale depth + 1

/-- Every all-clear index-zero crossing in a canonical seed supertile is the
center of one of its recursive carrier frames. -/
private theorem indexZero_crossing_centered :
    ∀ level x y : ℕ,
      x < 4 ^ level → y < 4 ^ level →
      supertileIndexGrid level seedNode x y = 0 →
      isHorizontalCarrier level (2 * x + 1) (2 * y + 1) = true →
      isVerticalCarrier level (2 * x + 1) (2 * y + 1) = true →
      ∃ depth, Centered level (2 * x + 1) (2 * y + 1) depth := by
  intro level x y xBound yBound indexZero horizontal vertical
  induction level generalizing x y with
  | zero => simp [isHorizontalCarrier] at horizontal
  | succ level ih =>
      have levelPos : 0 < level := Nat.pos_of_ne_zero fun h => by
        subst h
        simp [isHorizontalCarrier] at horizontal
      rcases supertileIndexGrid_zero_cases level x y xBound yBound indexZero with
          ⟨xMod, yMod, parentZero, parentXEven, parentYEven⟩ |
          ⟨xMod, yMod, _, parentXOdd, parentYOdd⟩ |
          ⟨xMod, yMod, parentXEven, parentYEven⟩
      · have hfx : 2 * x + 1 = liftCoordinate (2 * (x / 4) + 1) :=
          show 2 * x + 1 = 4 * (2 * (x / 4) + 1) - 3 by omega
        have hfy : 2 * y + 1 = liftCoordinate (2 * (y / 4) + 1) :=
          show 2 * y + 1 = 4 * (2 * (y / 4) + 1) - 3 by omega
        obtain ⟨d, cd⟩ := ih (x / 4) (y / 4)
          (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at xBound))
          (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at yBound)) parentZero
          (horizontalCarrier_of_liftCoordinate levelPos (by omega) (by omega) (by omega) (by omega)
            (hfx ▸ hfy ▸ horizontal))
          (horizontalCarrier_of_liftCoordinate levelPos (by omega) (by omega) (by omega) (by omega)
            (hfx ▸ hfy ▸ vertical))
        exact ⟨d + 1, hfx.symm ▸ hfy.symm ▸ ⟨
          by simpa [Nat.sub_add_cancel levelPos, cd.rowOwner] using
            depthAt_liftCoordinate (level - 1) (2 * (y / 4) + 1) (by omega) (by omega),
          by simpa [Nat.sub_add_cancel levelPos, cd.columnOwner] using
            depthAt_liftCoordinate (level - 1) (2 * (x / 4) + 1) (by omega) (by omega),
          liftCoordinate_centerResidue (by omega) cd.xCenter,
          liftCoordinate_centerResidue (by omega) cd.yCenter⟩⟩
      · have hx : (2 * x + 1) % period 1 = 2 * scale 1 + 1 := show (2 * x + 1) % 16 = 9 by omega
        have hy : (2 * y + 1) % period 1 = 2 * scale 1 + 1 := show (2 * y + 1) % 16 = 9 by omega
        exact ⟨1, depthAt_eq_one_of_center_one levelPos hy,
          depthAt_eq_one_of_center_one levelPos hx, hx, hy⟩
      · have rowOwner : depthAt level (2 * y + 1) = some 1 := depthAt_eq_some_mono
          (by simpa [depthAt, inFrame, period, frameStartResidue, frameEndResidue, scale] using
            show 5 ≤ (2 * y + 1) % 16 ∧ (2 * y + 1) % 16 ≤ 12 by omega) levelPos
        simp [isHorizontalCarrier, rowOwner, onFrameBoundary,
          show (2 * x + 1) % period 1 = frameStartResidue 1 from
            show (2 * x + 1) % 16 = 5 by omega] at horizontal

private theorem corner_point_zero
    (level : ℕ) (i j : Fin (side level))
    (corner : scaffold.role ((canonicalPatch level seedNode).tile i j) = .corner) :
    point level i.val j.val = (0, 0) := by
  have horizontal := (horizontalCarrier_canonicalPatch_iff level i j).mp (corner ▸ rfl)
  have vertical := (verticalCarrier_canonicalPatch_iff level i j).mp (corner ▸ rfl)
  have marker := (ShadedSite.corner_iff (site level seedNode i j)).mp (scaffold_role ▸ corner)
  have parity := (quadrantAt_eq_northeast_iff i.val j.val).mp
    (by simpa only [site] using congrArg QuarterIndex.quadrant marker.2)
  have iEq : 2 * (i.val / 2) + 1 = i.val := by omega
  have jEq : 2 * (j.val / 2) + 1 = j.val := by omega
  obtain ⟨_, ro, co, xc, yc⟩ := indexZero_crossing_centered level (i.val / 2) (j.val / 2)
    (Nat.div_lt_of_lt_mul (by simpa only [side, Nat.mul_comm] using i.isLt))
    (Nat.div_lt_of_lt_mul (by simpa only [side, Nat.mul_comm] using j.isLt))
    (by simpa only [site] using congrArg QuarterIndex.index marker.2)
    (iEq.symm ▸ jEq.symm ▸ horizontal) (iEq.symm ▸ jEq.symm ▸ vertical)
  exact point_eq_zero_of_centerResidues (jEq ▸ ro) (iEq ▸ co) (iEq ▸ xc) (jEq ▸ yc)

private theorem cast_square_tile {τ : List WangTile} {m n : ℕ}
    (R : Rectangle τ m m) (h : m = n) (i j : Fin n) :
    (h ▸ R).tile i j = R.tile (Fin.cast h.symm i) (Fin.cast h.symm j) := by
  subst n
  rfl

/-- A canonical decorated seed square with compatible integer payload addresses.
Every seeded crossing receives the pointed payload's origin. -/
def canonicalAddressing (level : ℕ) :
    AddressedSquare scaffold (side level - 1) :=
  let sideEq : side level = side level - 1 + 1 := by
    have sidePositive : 0 < side level := by simp [side]
    omega
  addressedSquareOfHierarchy (level := level)
    (sideEq ▸ canonicalPatch level seedNode)
    (by
      intro i j
      rw [cast_square_tile]
      exact canonicalPatch_carrierRole level _ _)
    (by
      intro i j hc
      rw [cast_square_tile] at hc
      exact corner_point_zero level _ _ hc)

/-- The addressed canonical square retains the canonical decorated tile at each coordinate. -/
@[simp] theorem canonicalAddressing_base_tile (level : ℕ)
    (i j : Fin (side level - 1 + 1)) :
    (canonicalAddressing level).base.tile i j =
      ShadedSite.tile (site level seedNode i.val j.val) := by
  simp only [canonicalAddressing, addressedSquareOfHierarchy_base, cast_square_tile,
    canonicalPatch, Fin.val_cast]

end Cslib.WangTile.Robinson.Carrier
