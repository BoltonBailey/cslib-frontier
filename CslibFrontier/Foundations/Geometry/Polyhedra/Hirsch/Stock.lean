/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Sizing

/-!
# Concrete coin stock, histories, refinement tickets, and foil supply

Builds the concrete finite probability space and indexing types instantiating the abstract
visibility, fresh-pin, and foil interfaces of [OpenAI2026Hirsch] for any valid `u : Dials`.
Defines stage histories `Dials.History`, refinement tickets `Dials.Ticket` (with phases and active
directions), the combined pin-and-foil coin cell type `Dials.Cell`, its `Stamp` and `Coins`, and
the concrete stage raw pin families (`Valid.atom`, `Valid.fresh`) and foil families (`Valid.foil`).

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Dials.History`: recursive record of scale-color and dyadic-bin
  choices across `k` stages.
* `Cslib.Polyhedra.Hirsch.Layer.Dials.Ticket`, `Cslib.Polyhedra.Hirsch.Layer.Dials.ticket`,
  `Cslib.Polyhedra.Hirsch.Layer.Dials.phase`, `Cslib.Polyhedra.Hirsch.Layer.Dials.east`,
  `Cslib.Polyhedra.Hirsch.Layer.Dials.side`: refinement tickets indexing the `2 * u.h` half-steps
  and their active board directions.
* `Cslib.Polyhedra.Hirsch.Layer.Dials.Cell`, `Cslib.Polyhedra.Hirsch.Layer.Dials.stamp`,
  `Cslib.Polyhedra.Hirsch.Layer.Dials.bias`, `Cslib.Polyhedra.Hirsch.Layer.Dials.Valid.coin`:
  combined pin-and-barrier coin space, its `Stamp`, bias function, and `Coins` instance.
* `Cslib.Polyhedra.Hirsch.Layer.Dials.Valid.atom`,
  `Cslib.Polyhedra.Hirsch.Layer.Dials.Valid.fresh`,
  `Cslib.Polyhedra.Hirsch.Layer.Dials.Valid.foil`: concrete stage-`k` raw pin bits, fresh pin
  bits, and foil barrier families.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Dials.card_history`: computes `Fintype.card (u.History k)` as
  `(2 ^ u.h * (u.J + 1)) ^ k`.
* `Cslib.Polyhedra.Hirsch.Layer.Dials.phase_lt`: every ticket phase is strictly below `2 * u.h`.
* `Cslib.Polyhedra.Hirsch.Layer.Dials.Valid.tagged`,
  `Cslib.Polyhedra.Hirsch.Layer.Dials.Valid.fresh_tag`: verifies `Stamp.Tagged` for `Valid.atom`
  and `Stamp.Fresh` for `Valid.fresh`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Stock` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Dials

variable (u : Dials)

open Classical in
/-- Recursive history of scale-color and dyadic-bin selections over `k` refinement stages. -/
def History : ℕ → Type
  | 0 => Unit
  | k + 1 => (History k × u.Scale) × u.Bin

open Classical in
instance histories (k : ℕ) : Fintype (u.History k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (Fintype ((u.History k × u.Scale) × u.Bin))

open Classical in
/-- Cardinality of stage-`k` histories equals `(2 ^ u.h * (u.J + 1)) ^ k`. -/
theorem card_history (k : ℕ) : Fintype.card (u.History k) = (2 ^ u.h * (u.J + 1)) ^ k := by
  induction k with
  | zero =>
    change Fintype.card Unit = 1
    exact Fintype.card_unique
  | succ k ih =>
    change Fintype.card ((u.History k × u.Scale) × u.Bin) = _
    simp [ih, Scale, Bin, pow_succ, mul_assoc]

open Classical in
/-- Ticket identifying one scale-selection (`none`) or bin-selection (`some bin`) refinement step
at some stage `k < u.h`. -/
abbrev Ticket := Σ k : Fin u.h, (u.History k × u.Scale) × Option u.Bin

open Classical in
/-- Constructs a `u.Ticket` at stage `k < u.h` from prior history `prev`, scale color `c`, and
optional bin `bin`. -/
def ticket {k : ℕ} (hk : k < u.h) (prev : u.History k) (c : u.Scale)
    (bin : Option u.Bin) : u.Ticket :=
  ⟨⟨k, hk⟩, (prev, c), bin⟩

open Classical in
/-- Linear phase index `2 * k` (scale step) or `2 * k + 1` (bin step) of a refinement ticket. -/
def phase : u.Ticket → ℕ
  | ⟨k, _, bin⟩ => 2 * k.val + if bin.isSome then 1 else 0

open Classical in
/-- Every refinement ticket has phase strictly less than `2 * u.h`. -/
theorem phase_lt (a : u.Ticket) : u.phase a < 2 * u.h := by
  rcases a with ⟨k, _, bin⟩
  have := k.isLt
  simp only [phase]
  split <;> omega

open Classical in
/-- Active board direction at stage `k` determined recursively from a history `c : u.History k`. -/
def east : ∀ k, u.History k → Bool
  | 0, _ => true
  | k + 1, ((prev, _), b) => !(u.dir (east k prev) b)

open Classical in
/-- Active board direction associated with a refinement ticket's stage history. -/
def side : u.Ticket → Bool
  | ⟨k, (prev, _), _⟩ => u.east k prev

open Classical in
/-- Concrete coin-bit type indexing stage-`k` pin bits (`inl i`) and foil barrier bits
(`inr (j, s)`). -/
abbrev Cell (I : Type*) := Fin (u.h + 1) × (I ⊕ (Fin u.J × Finset I))

variable {I : Type*} [Fintype I]

open Classical in
/-- `Stamp` on `u.Cell I` recording stage age `b.1`, singleton or cut key support, and pin flag. -/
def stamp : Stamp (u.Cell I) I where
  age b := b.1
  keys b := b.2.elim (fun i => {i}) Prod.snd
  pin b := b.2.isLeft

open Classical in
/-- Coin bias on `u.Cell I`: `u.p` at stage `0`, `u.z` for fresh pins, and the exponential foil
bias for barrier cells. -/
def bias (b : u.Cell I) : ℝ :=
  match b.2 with
  | .inl _ => if b.1.val = 0 then u.p else u.z
  | .inr (j, s) => Real.exp ((-4 * u.L / price u.t j) * u.rate (b.1.val - 1) ^ s.card)

variable {u} (v : u.Valid)

open Classical in
/-- Concrete `Coins (u.Cell I)` product law induced by `u.bias` for valid `u : Dials`. -/
def Valid.coin : Coins (u.Cell I) where
  bias := u.bias
  pos := by
    rintro ⟨k, i | ⟨j, s⟩⟩
    · simp only [bias]
      split <;> first | exact v.initial | exact v.thin
    · exact Real.exp_pos _
  le_one := by
    rintro ⟨k, i | ⟨j, s⟩⟩
    · simp only [bias]
      split <;> first | exact v.initial_le.trans v.target | exact v.thin_le
    apply Real.exp_le_one_iff.mpr
    apply mul_nonpos_of_nonpos_of_nonneg _ (pow_nonneg (v.rate_pos _).le _)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [v.lambda]) (by
      linarith [price_low v.tpos j.val, v.tpos])

namespace Valid

open Classical in
/-- Stage-`k` raw pin family assigning singleton pin cell `(k, .inl i)` to each key `i`. -/
def atom (k : Fin (u.h + 1)) : (v.coin (I := I)).Raw I where
  bits i := {(k,.inl i)}
  rate := if k.val = 0 then u.p else u.z
  pos := by split <;> first | exact v.initial | exact v.thin
  weight i := by simp [Coins.weight, coin, bias]
  unique i j h := by simp [h]

open Classical in
omit [Fintype I] in
/-- The stage-`k` raw pin family `v.atom k` is tagged by `u.stamp` at age `k`. -/
theorem tagged (k : Fin (u.h + 1)) : u.stamp.Tagged (v.atom (I := I) k) k.val := by
  intro i b hb
  obtain rfl := Finset.mem_singleton.mp hb
  exact ⟨rfl, le_rfl, rfl⟩

open Classical in
/-- Fresh raw pin family `v.atom ⟨k + 1, _⟩` introduced at the transition from stage `k`. -/
def fresh {k : ℕ} (hk : k < u.h) := v.atom (I := I) ⟨k + 1, by omega⟩

open Classical in
omit [Fintype I] in
/-- The fresh pin family `v.fresh hk` satisfies `u.stamp.Fresh` at stage `k`. -/
theorem fresh_tag {k : ℕ} (hk : k < u.h) : u.stamp.Fresh (v.fresh (I := I) hk) k :=
  ⟨v.tagged _, fun _ _ hb => by rw [Finset.mem_singleton.mp hb]; rfl⟩

open Classical in
/-- Concrete `Foil` barrier family at stage `k + 1` and dyadic bucket `j` using barrier cells
`(k + 1, .inr (j, s))`. -/
def foil {k : ℕ} (hk : k < u.h) {r : ℝ} (he : r = u.rate k) (j : Fin u.J) :
    Foil (v.coin (I := I)) u.stamp (k + 1) r u.L (price u.t j) where
  index s := (⟨k + 1, by omega⟩,.inr (j, s))
  age _ := rfl
  keys _ := rfl
  barrier _ := by simp [stamp]
  bias _ := by simp [coin, bias, he]
  positive := by linarith [price_low v.tpos j.val, v.tpos]
  nonneg := v.lambda

end Valid
end Cslib.Polyhedra.Hirsch.Layer.Dials
