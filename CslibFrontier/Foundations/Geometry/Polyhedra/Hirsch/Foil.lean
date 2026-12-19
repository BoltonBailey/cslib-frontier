/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Fresh

/-!
# Foil barrier coins and dyadic mass bucketing

Defines the family of non-pin barrier coins `Cslib.Polyhedra.Hirsch.Layer.Foil` indexed by finite
key sets in [OpenAI2026Hirsch], together with dyadic price buckets
`Cslib.Polyhedra.Hirsch.Layer.price` and `Cslib.Polyhedra.Hirsch.Layer.bucket`. For a cut family
`B`, the joint barrier weight is `exp ((-4 * L / b) * pins.mass B)`, giving a lower weight bound
for small mass (`Foil.low`), an exponential suppression bound for heavy mass (`Foil.high`), and
rank-based independence from lower-rank covers (`Foil.independent`).

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Foil`: non-pin barrier coins indexed by `Finset I` at age `k` with
  exponentially weighted bias `exp ((-4 * L / b) * rate ^ s.card)`.
* `Cslib.Polyhedra.Hirsch.Layer.Foil.bits`: image of a cut family `B` under `f.index`.
* `Cslib.Polyhedra.Hirsch.Layer.price`: dyadic bucket threshold `t / 4 * 2 ^ j`.
* `Cslib.Polyhedra.Hirsch.Layer.bucket`: assigns a mass `m` to the unique dyadic bin `j : Fin J`
  with `price t j ≤ m < 2 * price t j`, or `none` if none applies.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Foil.low`, `Cslib.Polyhedra.Hirsch.Layer.Foil.high`: lower bound
  `exp (-8 * L)` on barrier weight when `pins.mass B ≤ 2 * b`, and upper bound `exp (-L)` on
  `All (f.bits B)` when `b / 4 ≤ pins.mass B`.
* `Cslib.Polyhedra.Hirsch.Layer.Foil.visible`, `Cslib.Polyhedra.Hirsch.Layer.Foil.independent`:
  barrier bits for lower-rank cuts in `w.home width i` lie in `scope`, and `All (f.bits B)` is
  independent of covers from vertices strictly outranked by every cut in `B`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.support`: every cut in the `flat D.limit` ledger book
  at `i` is nonempty and consists of keys in `area` of strictly smaller rank than `i`.
* `Cslib.Polyhedra.Hirsch.Layer.price_low`, `Cslib.Polyhedra.Hirsch.Layer.bucket_high`,
  `Cslib.Polyhedra.Hirsch.Layer.bucket_low`: basic properties of dyadic `price` and `bucket`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Foil` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

variable {I Bit : Type*} [Fintype Bit] [DecidableEq Bit] [Fintype I] {coin : Coins Bit}
  {n : ℕ} {w : Board I n} {tag : Stamp Bit I} {k width : ℕ} {L b : ℝ}

open Classical in
/-- Non-pin barrier coin family indexed by `Finset I` at stage `k`, calibrated to rate `rate`,
exponent `L`, and mass scale `b`. -/
structure Foil (coin : Coins Bit) (tag : Stamp Bit I) (k : ℕ) (rate L b : ℝ) where
  /-- Map assigning a dedicated barrier coin bit to each finite key set `s`. -/
  index : Finset I → Bit
  /-- Every foil barrier bit has stage age `k`. -/
  age : ∀ s, tag.age (index s) = k
  /-- The stamped key support of `index s` is `s`. -/
  keys : ∀ s, tag.keys (index s) = s
  /-- Every foil coin bit is marked as a non-pin barrier bit. -/
  barrier : ∀ s, ¬tag.pin (index s)
  /-- Bias of `index s` equals `exp ((-4 * L / b) * rate ^ s.card)`. -/
  bias : ∀ s, coin.bias (index s) = Real.exp ((-4 * L / b) * rate ^ s.card)
  /-- Positivity of the mass calibration parameter `b`. -/
  positive : 0 < b
  /-- Nonnegativity of the barrier exponent parameter `L`. -/
  nonneg : 0 ≤ L

namespace Foil

variable {pins : Pins coin.law I} (f : Foil coin tag k pins.rate L b)
  (B : Finset (Finset I))

open Classical in
/-- Finite set of foil barrier bits assigned to the cuts in `B`. -/
def bits := B.image f.index

open Classical in
omit [Fintype I] in
/-- Exact coin weight `exp ((-4 * L / b) * pins.mass B)` of the barrier bits `f.bits B`. -/
private theorem weight : coin.weight (f.bits B) = Real.exp ((-4 * L / b) * pins.mass B) := by
  unfold Coins.weight bits
  rw [Finset.prod_image (fun s _ t _ he =>
    (f.keys s).symm.trans ((congrArg tag.keys he).trans (f.keys t)))]
  unfold Pins.mass Pins.weight
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_congr rfl fun s _ => f.bias s

open Classical in
omit [Fintype I] in
/-- When `pins.mass B ≤ 2 * b`, the barrier weight `coin.weight (f.bits B)` is at least
`exp (-8 * L)`. -/
theorem low (h : pins.mass B ≤ 2 * b) : Real.exp (-8 * L) ≤ coin.weight (f.bits B) := by
  rw [f.weight, Real.exp_le_exp, div_mul_eq_mul_div, le_div_iff₀ f.positive]
  nlinarith only [mul_le_mul_of_nonneg_left h f.nonneg]

open Classical in
omit [Fintype I] in
/-- When `b / 4 ≤ pins.mass B`, all barrier bits in `f.bits B` fire simultaneously with probability
at most `exp (-L)`. -/
theorem high (h : b / 4 ≤ pins.mass B) : coin.law.prob (Coins.All (f.bits B)) ≤ Real.exp (-L) := by
  rw [coin.all_prob, f.weight, Real.exp_le_exp, div_mul_eq_mul_div, div_le_iff₀ f.positive]
  nlinarith only [mul_le_mul_of_nonneg_left h f.nonneg]

open Classical in
omit [Fintype I] in
/-- If every cut in `B` is nonempty and lies in `w.home width i` with keys of rank strictly below
`w.rank i`, then every bit in `f.bits B` is a non-pin bit in `tag.scope w k width i`. -/
theorem visible (i : I)
    (hh : ∀ s ∈ B, s.Nonempty ∧ ∀ j ∈ s, w.place j ∈ w.home width i ∧ w.rank j < w.rank i) :
    ∀ c ∈ f.bits B, ¬tag.pin c ∧ c ∈ tag.scope w k width i := by
  intro c hc
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hn, hh⟩ := hh s hs
  simp only [Stamp.scope, Board.zone, Set.mem_ofPred_eq, f.age, f.keys, le_refl, true_and]
  exact ⟨f.barrier _, ⟨hn, fun j hj => (hh j hj).1⟩, fun j hj => (hh j hj).2.le⟩

open Classical in
/-- If every cut in `B` is nonempty and strictly outranks `j`, then `All (f.bits B)` is
independent of `q.Cover area d R (rule.watch hide s) j`. -/
theorem independent {raw : coin.Raw I} {rule : Coins.Rules raw} (hr : tag.Visible w rule k width)
    (hide s : Finset I) (q : w.Round) (area : Set ℕ) (d : Bool) (R : ℕ) (j : I)
    (hh : ∀ t ∈ B, t.Nonempty ∧ ∀ g ∈ t, w.rank j < w.rank g) :
    coin.law.Independent (Coins.All (f.bits B)) (q.Cover area d R (rule.watch hide s) j) := by
  apply coin.independent (s := (↑(f.bits B))ᶜ)
  · rw [compl_compl]
    exact Coins.reads_all _
  apply Board.Round.reads_cover
  intro g _ hg
  apply (hr.watch hide s g).mono
  intro c hc hc'
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hc'
  obtain ⟨⟨u, hu⟩, hlt⟩ := hh t ht
  have := hc.2.2 u ((f.keys _).symm ▸ hu)
  exact (hlt _ hu).not_ge (this.trans hg.le)

end Foil

namespace Board.Ledger

variable {Ω : Type*} [Fintype Ω] {p : Law Ω} {pins : Pins p I}
  {K : ℕ} {gamma alpha : ℝ} {gate : Trial.Gates pins w.place K gamma alpha}
  {r : w.Round} {area : Set ℕ} {d : Bool} {D : Depths K} {i : I}

open Classical in
/-- Every cut in the `flat D.limit` ledger book at `i` is nonempty and consists of keys in `area`
with rank strictly smaller than `w.rank i`. -/
theorem support (hi : w.place i ∈ area) {s : Finset I}
    (hs : s ∈ book gate area d D r i (flat D.limit)) :
    s.Nonempty ∧ ∀ j ∈ s, w.place j ∈ area ∧ w.rank j < w.rank i := by
  let c := core area d D r hi base
  have hc := cut hi base hs
  have h := c.refines _ hc.1
  exact ⟨h.nonempty c.inhabited, fun _ hj =>
    ⟨Round.keys_inside h hc.2 hj, c.falls.older h hc.2 _ hj⟩⟩

end Board.Ledger

open Classical in
/-- Lower endpoint `t / 4 * 2 ^ j` of the `j`-th dyadic mass bucket. -/
def price (t : ℝ) (j : ℕ) := t / 4 * 2 ^ j

open Classical in
/-- Every dyadic bucket threshold `price t j` is at least `t / 4` when `0 < t`. -/
theorem price_low {t : ℝ} (ht : 0 < t) (j : ℕ) : t / 4 ≤ price t j :=
  le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

open Classical in
/-- Any mass `m` in `[t / 4, price t J)` lies in `[price t j, 2 * price t j)` for some `j`. -/
private theorem buckets {t m : ℝ} {J : ℕ} (hl : t / 4 ≤ m) (hh : m < price t J) :
    ∃ j : Fin J, price t j ≤ m ∧ m < 2 * price t j := by
  induction J with
  | zero =>
    simp [price] at hh
    linarith
  | succ J ih =>
    by_cases he : m < price t J
    · obtain ⟨j, hj⟩ := ih he
      exact ⟨j.castSucc, hj⟩
    · refine ⟨Fin.last J, le_of_not_gt he, ?_⟩
      simpa [price, pow_succ', mul_left_comm] using hh

open Classical in
/-- Assigns `m` to a bin `some j` with `price t j ≤ m < 2 * price t j`, or `none` if none
exists. -/
def bucket (t : ℝ) (J : ℕ) (m : ℝ) : Option (Fin J) :=
  if h : ∃ j : Fin J, price t j ≤ m ∧ m < 2 * price t j then some h.choose else none

open Classical in
/-- A value assigned to `some j` by `bucket t J` satisfies `price t j ≤ m < 2 * price t j`. -/
theorem bucket_high {t m : ℝ} {J : ℕ} {j : Fin J} (h : bucket t J m = some j) :
    price t j ≤ m ∧ m < 2 * price t j := by
  unfold bucket at h
  split at h
  · rename_i hh
    exact Option.some.inj h ▸ hh.choose_spec
  · contradiction

open Classical in
/-- Any mass `m < price t J` mapped to `none` by `bucket t J` satisfies `m < t / 4`. -/
theorem bucket_low {t m : ℝ} {J : ℕ} (hh : m < price t J) (h : bucket t J m = none) : m < t / 4 :=
    by
  by_contra! he
  simp [bucket, buckets he hh] at h

end Cslib.Polyhedra.Hirsch.Layer
