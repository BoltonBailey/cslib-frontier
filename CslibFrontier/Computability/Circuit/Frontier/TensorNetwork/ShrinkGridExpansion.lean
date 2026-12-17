/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPhysicalExpansion

/-!
# A fixed six-party grid expands the physical shrinking wire tensor

A shrinking step expands each motif's six-party demand kernel as a sum of contractions of fixed
base tables. A `ShrinkGrid` fixes this data once for all motifs, geometries and old widths: a grid
of base directions, a base shape and its table entries for each direction, and the slope and
additive allowance of the rational energy test that admits payloads. A grid *expands* a bundle
order with given old widths when the old wire tensor equals the sum, over one admitted payload
per motif, of the padded physical contraction in the cheaper layout of the chosen widths
(`BundleOrder.expand_wires`).

The main result fixes all grid data except the table entries before the coefficient ring is
chosen. Any solution of the grid's integral base equations in a commutative ring gives a grid over
that ring that expands every bundle order at all old widths.

## Main definitions

* `AdmittedPayload`: a payload vector whose physical widths pass the energy test, with its
  physical widths `AdmittedPayload.width`.
* `ShrinkGrid`: the fixed grid, shapes, table entries, slope and allowance.
* `ShrinkGrid.Expands`, `ShrinkGrid.ExpandsAll`: the grid expands the old wire tensor of one
  bundle order at given widths, or of every bundle order at all widths.
* `ShrinkGrid.withScalars`, `ShrinkGrid.Solves`: the grid with other table entries, and the
  statement that those entries solve the integral base equations.

## Main results

* `ShrinkGrid.exists_portable`: for any bound `H > 31 / 16`, a grid with slope below `H` such
  that every solution of its base equations in a commutative ring gives a grid that expands every
  bundle order at all widths.

## References

* [OpenAI2026EuclideanSpectrum], Theorem “Conversion of a fixed motif” and “The energy
  estimate for one shrinking step”, `build/compressor.tex` lines 36–54 and 377–392 at
  `3344da59991ed94f9ba711217b29c1d760badfa6`.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open Geometry SixPartyLayout PortRefresh Finset

/-- A payload vector in the public rectangle whose physical widths `u * n + v e` pass the rational
energy test with slope `rate` and allowance `A` against the old demand widths. -/
abbrev AdmittedPayload (old : Demand → ℕ) (rate : ℚ) (A u n bound : ℕ) :=
  {v : PayloadVector u bound // admitsWidths rate A old (fun e => u * n + (v e).val)}

/-- Physical width of each supply wire of an admitted payload, including its `u * n` selector
bits. -/
def AdmittedPayload.width {old rate A u n bound} (v : AdmittedPayload old rate A u n bound)
    (e : Supply) := u * n + (v.val e).val

/-- A grid of base directions with a base shape and its table entries over `K` for each
direction, and the slope and allowance of the payload energy test. -/
structure ShrinkGrid (K : Type*) where
  /-- Resolution of the public direction grid. -/
  resolution : ℕ
  /-- Common base power and selector width. -/
  power : ℕ
  /-- Base table dimensions for each direction. -/
  shape : (Demand → Fin (resolution + 1)) → BaseShape
  /-- Scalar entries of all fixed base tables. -/
  scalar (z : Demand → Fin (resolution + 1)) :
    EntryIndex (shape z).width (fun e => power * (z e).val) → K
  /-- Rational slope for admitting payloads. -/
  rate : ℚ
  /-- Additive allowance for one occurrence. -/
  allowance : ℕ

namespace ShrinkGrid

variable {K : Type*} [CommSemiring K] (S : ShrinkGrid K)
    {X T L : Type*} [AddGroup T] {d : ℕ} {G : Geometry X T L d}

open scoped Classical in
/-- The grid expands the old wire tensor of the bundle order `O` at old widths `w`. Each motif
has its grid direction, whose copies cover its demand widths. For all old wire fields `src` and
`dst`, every `out` with positive slot counts and every permutation `next`, the product of the old
wire ties is the sum, over one admitted payload per motif, of the padded physical contraction of
the grid tables in the cheaper layout of the payload widths. The directions do not depend on the
fields. -/
def Expands [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T] [DecidableEq L]
    (O : G.BundleOrder) (w : Dart X T L d → ℕ) : Prop :=
  let old := O.demandAt w
  let u (m : G.Motif) := gridCopies (old m) S.resolution S.power
  ∃ z : G.Motif → Demand → Fin (S.resolution + 1),
    (∀ m e, (z m e).val = gridDirection (old m) S.resolution S.power e) ∧
    (∀ m p, targetWidth (old m) p ≤ ∑ _ : Fin (u m),
        targetWidth (fun e => S.power * (z m e).val) p) ∧
    let I (m : G.Motif) := AdmittedPayload (old m) S.rate S.allowance (u m) S.power
      (S.shape (z m)).bound
    ∀ src dst out (next : Equiv.Perm T)
      (pos : ∀ e, 0 < slotCount (2 ^ (2 * d + 1) * d) d out e),
      (∏ e, tie (R := K) (src e) (G.move.symm_apply_apply e ▸ dst (G.move e))) =
        ∑ k : (m : G.Motif) → I m,
          let widths (m : G.Motif) := (k m).width
          let first := cheaperLayout widths
          let h : ∀ e : Shared first, 0 < keptCount d out first e := fun e => by
            simpa [keptCount, e.property] using pos e.val
          let F (m : G.Motif) := packedLocalMap (s := S.power) (S.shape (z m)).width
            (fun e => S.power * (z m e).val) (fun e => ((k m).val e).val) (S.scalar (z m))
            (targetSlices (u := u m) (old m) _ (O.fieldsAt w src dst m))
          ∑ bits : (a : G.PaddedSlot first out) → BitString (G.paddedWidth widths a),
            ∏ v, G.localTable widths h next F v (fun a => bits a.val)

/-- The same grid with the table entries `a` over another ring. -/
def withScalars {R : Type*} (a : (z : Demand → Fin (S.resolution + 1)) →
    EntryIndex (S.shape z).width (fun e => S.power * (z e).val) → R) : ShrinkGrid R :=
  ⟨S.resolution, S.power, S.shape, a, S.rate, S.allowance⟩

/-- The table entries `a` satisfy every integral base equation of the grid. -/
def Solves {R : Type*} [CommRing R] (a : (z : Demand → Fin (S.resolution + 1)) →
    EntryIndex (S.shape z).width (fun e => S.power * (z e).val) → R) : Prop :=
  ∀ z x, MvPolynomial.eval₂ (Int.castRingHom R) (a z)
    ((S.shape z).equation (fun e => S.power * (z e).val) x) = 0

/-- The grid expands every bundle order of every geometry over types in `Type`, at all old
widths. -/
def ExpandsAll : Prop :=
  ∀ {X T L : Type} [AddGroup T] [Fintype X] [Fintype T] [Fintype L]
    [DecidableEq X] [DecidableEq T] [DecidableEq L] {d : ℕ} {G : Geometry X T L d}
    (O : G.BundleOrder) (w : Dart X T L d → ℕ), S.Expands O w

/-- For every `H > 31 / 16` there is a grid over the field `K` with positive resolution and power,
slope below `H`, at most `2 ^ power` summands in each base shape, and table entries solving its
base equations. Its resolution, power, shapes, slope and allowance
serve every coefficient ring: any solution `a` of the same equations in a commutative ring `R`
gives a grid `S.withScalars a` that expands every bundle order at all old widths. Here `H` is the
paper's `H′`. -/
theorem exists_portable (K : Type) [Field K] {H : ℝ} (hH : 31 / 16 < H) :
    ∃ S : ShrinkGrid K, 0 < S.resolution ∧ 0 < S.power ∧ (S.rate : ℝ) < H ∧
      (∀ z, (S.shape z).count ≤ 2 ^ S.power) ∧ S.Solves S.scalar ∧
      ∀ (R : Type*) [CommRing R] (a : (z : Demand → Fin (S.resolution + 1)) →
        EntryIndex (S.shape z).width (fun e => S.power * (z e).val) → R),
        S.Solves a → (S.withScalars a).ExpandsAll := by
  obtain ⟨B, n, shape, rate, A, hB, hn, -, hR, base, convertAll⟩ :=
    exists_uniform_grouped_conversion K hH
  choose scalar hscalar using fun z => (base z).2
  let S : ShrinkGrid K := ⟨B, n, shape, scalar, rate, A⟩
  refine ⟨S, hB, hn, hR, fun z => (base z).1, hscalar, ?_⟩
  intro R _ coeff solve X T L _ _ _ _ _ _ _ d G O w
  let old := O.demandAt w
  let u (m : G.Motif) := gridCopies (old m) B n
  choose z hz fits convert using fun m : G.Motif => convertAll (old m)
  refine ⟨z, hz, ?_, ?_⟩
  · intro m p
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    cases p <;> first | exact fits m .ab | exact fits m .cd | exact Nat.zero_le _
  dsimp only
  intro src dst out next pos
  let I (m : G.Motif) := AdmittedPayload (old m) rate A (u m) n (shape (z m)).bound
  let table (m : G.Motif) (v : PayloadVector (u m) (shape (z m)).bound) :=
    packedLocalMap (s := n) (shape (z m)).width (fun e => n * (z m e).val)
      (fun e => (v e).val) (coeff (z m))
      (targetSlices (u := u m) (old m) _ (O.fieldsAt w src dst m))
  apply O.expand_wires w out next pos src dst I (fun _ k => k.width) (fun m k => table m k.val)
  intro m
  rw [convert m R (coeff (z m)) (solve (z m)) _ (fun _ => true)]
  simp_rw [← contract_eq_absorb]
  exact sum_subtype _ (fun _ => by simp [u]) (fun v => contract _ (table m v))

end ShrinkGrid

end Cslib.Circuits.Frontier.ShrinkPacking
