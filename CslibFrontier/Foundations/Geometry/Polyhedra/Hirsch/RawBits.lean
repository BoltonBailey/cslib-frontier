/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Resampling

/-!
# Raw coin-bit assignments and site-local resampling

Assigns pairwise disjoint finite sets of coin coordinates (`Coins.Raw`) of uniform probability
weight `rate` to keys `I`, inducing a `Pins` process (`Raw.pins`) on `coin.law`. Defines the set
of coordinates belonging to a site (`Raw.inSite`) and site-local resampling (`Raw.after`), proving
that keys outside the resampled site are fixed (`Raw.fixed`) and characterizing joint post-resample
probabilities (`Raw.joint_after`) in [OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Coins.Raw`: assignment of pairwise disjoint equal-weight bit sets
  to keys `I`.
* `Cslib.Polyhedra.Hirsch.Layer.Coins.Raw.bitsOf`, `Cslib.Polyhedra.Hirsch.Layer.Coins.Raw.inSite`:
  union of bits owned by a key set and set of all bits owned by keys at a given site.
* `Cslib.Polyhedra.Hirsch.Layer.Coins.Raw.successes`,
  `Cslib.Polyhedra.Hirsch.Layer.Coins.Raw.pins`: random set of keys whose bits all succeed and the
  resulting `Pins` process on `coin.law`.
* `Cslib.Polyhedra.Hirsch.Layer.Coins.Raw.after`: Boolean table obtained by resampling all raw bits
  assigned to a single site.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Coins.weight_pos`,
  `Cslib.Polyhedra.Hirsch.Layer.Coins.weight_union`,
  `Cslib.Polyhedra.Hirsch.Layer.Coins.weight_many`: positivity and positive-correlation inequalities
  for coin weights over unions.
* `Cslib.Polyhedra.Hirsch.Layer.Coins.Raw.cost`, `Cslib.Polyhedra.Hirsch.Layer.Coins.Raw.all`,
  `Cslib.Polyhedra.Hirsch.Layer.Coins.Raw.mem`, `Cslib.Polyhedra.Hirsch.Layer.Coins.Raw.reads`:
  exact power-law weight, characterization, and coordinate support of raw pin successes.
* `Cslib.Polyhedra.Hirsch.Layer.Coins.Raw.fixed`,
  `Cslib.Polyhedra.Hirsch.Layer.Coins.Raw.joint_after`: preservation of off-site successes and
  joint probability factorization after resampling a site.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.RawBits` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Coins

open Table

variable {Bit I Z : Type*} [DecidableEq Bit] (coin : Coins Bit)

open Classical in
omit [DecidableEq Bit] in
/-- The product weight `coin.weight s` is strictly positive for every finite bit set `s`. -/
theorem weight_pos (s : Finset Bit) : 0 < coin.weight s := Finset.prod_pos (fun b _ => coin.pos b)

open Classical in
omit [DecidableEq Bit] in
/-- The product weight `coin.weight s` is at most `1`. -/
private theorem weight_le (s : Finset Bit) : coin.weight s ≤ 1 :=
  Finset.prod_le_one₀ (fun b _ => (coin.pos b).le) (fun b _ => coin.le_one b)

open Classical in
/-- Positive correlation: the product of weights of `s` and `t` is at most the weight of
`s ∪ t`. -/
theorem weight_union (s t : Finset Bit) : coin.weight s * coin.weight t ≤ coin.weight (s ∪ t) := by
  have he : coin.weight (s ∪ t) * coin.weight (s ∩ t) = coin.weight s * coin.weight t :=
    Finset.prod_union_inter
  rw [← he]
  exact mul_le_of_le_one_right (coin.weight_pos _).le (coin.weight_le _)

open Classical in
/-- Finite positive correlation: the product of weights over a family is at most the weight of
their union. -/
theorem weight_many (s : Finset I) (f : I → Finset Bit) :
    ∏ i ∈ s, coin.weight (f i) ≤ coin.weight (s.biUnion f) := by
  induction s using Finset.induction_on with
  | empty => simp [weight]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.biUnion_insert]
    exact (mul_le_mul_of_nonneg_left ih (coin.weight_pos _).le).trans (coin.weight_union ..)

open Classical in
/-- An assignment of pairwise disjoint equal-weight sets of coin bits to keys `I`. -/
structure Raw (I : Type*) where
  /-- Coin coordinates whose simultaneous `true` outcome activates key `i`. -/
  bits : I → Finset Bit
  /-- Common activation probability of every key's bit set. -/
  rate : ℝ
  /-- The common activation rate is strictly positive. -/
  pos : 0 < rate
  /-- Every key's bit set has coin weight equal to `rate`. -/
  weight : ∀ i, coin.weight (bits i) = rate
  /-- Distinct keys use pairwise disjoint sets of coin coordinates. -/
  unique : ∀ i j, i ≠ j → Disjoint (bits i) (bits j)

namespace Raw

variable {coin} (raw : coin.Raw I)

open Classical in
/-- Union of the raw coin coordinates assigned to keys in `s`. -/
def bitsOf (s : Finset I) := s.biUnion raw.bits

open Classical in
/-- By disjointness, the coin weight of `raw.bitsOf s` equals `raw.rate ^ s.card`. -/
theorem cost (s : Finset I) : coin.weight (raw.bitsOf s) = raw.rate ^ s.card := by
  unfold Coins.weight bitsOf
  rw [Finset.prod_biUnion (fun i _ j _ hn => raw.unique i j hn)]
  change (∏ i ∈ s, coin.weight (raw.bits i)) = _
  simp [raw.weight]

open Classical in
/-- Set of all coin coordinates belonging to keys placed at `site`. -/
def inSite (place : I → Z) (site : Z) : Set Bit := {b | ∃ i, place i = site ∧ b ∈ raw.bits i}

open Classical in
omit [DecidableEq Bit] in
/-- A coordinate belonging to `raw.bits i` lies in `raw.inSite place site` iff `place i = site`. -/
private theorem belongs {place : I → Z} {site : Z} {i : I} {b : Bit} (hb : b ∈ raw.bits i) :
    b ∈ raw.inSite place site ↔ place i = site := by
  refine ⟨?_, fun h => ⟨i, h, hb⟩⟩
  rintro ⟨j, hj, hm⟩
  by_contra hn
  exact Finset.disjoint_left.mp (raw.unique i j (fun he => hn (he ▸ hj))) hb hm

variable [Fintype Bit] [Fintype I]

open Classical in
/-- Set of all keys `i` whose assigned coin bits are all `true` in `x`. -/
def successes (x : Table Bit) := Finset.univ.filter (fun i => All (raw.bits i) x)

open Classical in
omit [Fintype Bit] in
/-- A key set `s` succeeds in `x` iff every bit in `raw.bitsOf s` is `true` in `x`. -/
theorem all (s : Finset I) (x : Table Bit) : s ⊆ raw.successes x ↔ All (raw.bitsOf s) x := by
  simp only [successes, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [All, bitsOf, Finset.mem_biUnion]
  aesop

open Classical in
/-- The `Pins` process on `coin.law` determined by `raw.successes` and `raw.rate`. -/
def pins : Pins coin.law I where
  rate := raw.rate
  pos := raw.pos
  success := raw.successes
  prob s := by rw [coin.law.eq_prob (raw.all s), coin.all_prob, raw.cost]

open Classical in
/-- A key `i` succeeds in `raw.pins` at `x` iff all bits in `raw.bits i` are `true` in `x`. -/
@[simp] theorem mem (i : I) (x : Table Bit) : i ∈ raw.pins.success x ↔ All (raw.bits i) x := by
  simp [pins, successes]

open Classical in
/-- The event `s ⊆ raw.pins.success x` reads only the coordinates in `raw.bitsOf s`. -/
theorem reads (s : Finset I) : Reads (↑(raw.bitsOf s)) (fun x => s ⊆ raw.pins.success x) := by
  intro x y he
  exact (propext (raw.all s x)).trans ((reads_all _ _ _ he).trans (propext (raw.all s y)).symm)

open Classical in
/-- If all keys in `s` lie at `site`, the event `s ⊆ raw.pins.success x` reads only
`raw.inSite place site`. -/
private theorem reads_site {place : I → Z} {site : Z} {s : Finset I} (hs
    : ∀ i ∈ s, place i = site) :
    Reads (raw.inSite place site) (fun x => s ⊆ raw.pins.success x) := by
  apply (raw.reads s).mono
  intro b hb
  obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.mp hb
  exact ⟨i, hs i hi, hm⟩

open Classical in
/-- If no key in `s` lies at `site`, the event `s ⊆ raw.pins.success x` reads only the complement
of `raw.inSite place site`. -/
private theorem reads_away {place : I → Z} {site : Z} {s : Finset I} (hs
    : ∀ i ∈ s, place i ≠ site) :
    Reads (raw.inSite place site)ᶜ (fun x => s ⊆ raw.pins.success x) := by
  apply (raw.reads s).mono
  intro b hb
  obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.mp hb
  exact fun hh => hs _ hi ((raw.belongs hm).mp hh)

variable (place : I → Z) (site : Z)

open Classical in
/-- Boolean table obtained from `x.1` by replacing all coordinates in `raw.inSite place site`
with those of `x.2`. -/
def after (x : Table Bit × Table Bit) := Table.replace (raw.inSite place site) x.1 x.2

open Classical in
/-- Resampling the bits at `site` leaves raw pin success unchanged for every key outside `site`. -/
theorem fixed (x : Table Bit × Table Bit) {g : I} (hg : place g ≠ site) :
    g ∈ raw.pins.success x.1 ↔ g ∈ raw.pins.success (raw.after place site x) := by
  have hh := (raw.reads_away (s := {g}) (place := place) (site := site) (by simp [hg])).keep x.1 x.2
  simpa only [Finset.singleton_subset_iff, after] using iff_of_eq hh.symm

open Classical in
/-- Joint probability that `event` holds after resampling `site` and `s` succeeds beforehand
equals the conditional probability of `event` given the off-site keys times `raw.pins.weight s`. -/
theorem joint_after (s : Finset I) (event : Table Bit → Prop) :
    coin.two.prob (fun x => event (raw.after place site x) ∧ s ⊆ raw.pins.success x.1) =
      raw.pins.given event (s.filter (fun g => place g ≠ site)) * raw.pins.weight s := by
  let inside := s.filter fun g => place g = site
  let outside := s.filter fun g => place g ≠ site
  have he : outside ∪ inside = s := by ext; simp [inside, outside]; tauto
  have hd : Disjoint outside inside := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  let E := fun x => event x ∧ outside ⊆ raw.pins.success x
  have eqn : ∀ x, (event (raw.after place site x) ∧ s ⊆ raw.pins.success x.1) ↔
      (E (raw.after place site x) ∧ inside ⊆ raw.pins.success x.1) := by
    intro x
    have ho :=
      (raw.reads_away (s := outside) (fun _ hg => (Finset.mem_filter.mp hg).2)).keep x.1 x.2
    unfold E after
    rw [ho, ← he, Finset.union_subset_iff, and_assoc]
  have hin := raw.reads_site (s := inside) (place := place) (site := site)
    (fun _ hg => (Finset.mem_filter.mp hg).2)
  rw [coin.two.eq_prob eqn]
  change coin.two.prob (fun x => E (Table.replace _ x.1 x.2) ∧ _) = _
  rw [coin.resample_both _ hin, raw.pins.prob]
  change raw.pins.joint event outside * raw.pins.weight inside =
    raw.pins.given event outside * raw.pins.weight s
  rw [← he, raw.pins.weight_union hd, Pins.given, ← mul_assoc,
    div_mul_cancel₀ _ (raw.pins.positive _).ne']

end Raw
end Cslib.Polyhedra.Hirsch.Layer.Coins
