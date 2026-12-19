/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Merge

/-!
# Coin-bit stamping, visibility invariants, and screened capping

Introduces coin-bit metadata `Cslib.Polyhedra.Hirsch.Layer.Stamp` (recording stage age, key
support, and pin status) together with the visibility scope
`Cslib.Polyhedra.Hirsch.Layer.Stamp.scope` and invariant
`Cslib.Polyhedra.Hirsch.Layer.Stamp.Visible` in [OpenAI2026Hirsch]. Tracks forced/hidden watched
selectors `Cslib.Polyhedra.Hirsch.Layer.Coins.Rules.watch`, uniform covering caps
`Cslib.Polyhedra.Hirsch.Layer.Stamp.Capped`, conditional probability bounds on `Stamp.bad`, and
preservation of visibility under screening.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Coins.Rules.watch`: keys passing `rule` after forcing `s` and
  removing `hide`.
* `Cslib.Polyhedra.Hirsch.Layer.Stamp`, `Cslib.Polyhedra.Hirsch.Layer.Stamp.scope`: coin-bit
  metadata and the set of bits visible at vertex `i` up to stage `k` and block width `width`.
* `Cslib.Polyhedra.Hirsch.Layer.Stamp.Tagged`, `Cslib.Polyhedra.Hirsch.Layer.Stamp.Visible`:
  tagging invariant for raw pin bits and visibility invariant for a rule's pins, barriers, and
  `ok` predicates.
* `Cslib.Polyhedra.Hirsch.Layer.Stamp.hidden`, `Cslib.Polyhedra.Hirsch.Layer.Stamp.bad`,
  `Cslib.Polyhedra.Hirsch.Layer.Stamp.Capped`: same-place hiding set, bad covering event at a
  vertex, and uniform `Caps` across all `s ⊆ hide`.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Coins.Raw.force_keep`,
  `Cslib.Polyhedra.Hirsch.Layer.Coins.Raw.force_empty`,
  `Cslib.Polyhedra.Hirsch.Layer.Coins.Rules.watch_pin`: preservation of unforced bits and inclusion
  of watched keys in `raw.pins.success`.
* `Cslib.Polyhedra.Hirsch.Layer.Stamp.scope_mono`,
  `Cslib.Polyhedra.Hirsch.Layer.Stamp.Visible.pass`,
  `Cslib.Polyhedra.Hirsch.Layer.Stamp.Visible.watch`,
  `Cslib.Polyhedra.Hirsch.Layer.Stamp.Visible.enlarge`: monotonicity of `scope`, locality of `pass`
  and `watch`, and preservation of `Visible` under block coarsening.
* `Cslib.Polyhedra.Hirsch.Layer.Stamp.Visible.capped`,
  `Cslib.Polyhedra.Hirsch.Layer.Stamp.Capped.merge`,
  `Cslib.Polyhedra.Hirsch.Layer.Stamp.Capped.given`: deriving `Capped` from `Visible`, coarsening
  caps by a factor `a`, and bounding the conditional probability of `bad`.
* `Cslib.Polyhedra.Hirsch.Layer.Stamp.Visible.screen`,
  `Cslib.Polyhedra.Hirsch.Layer.Stamp.available`: screening by `bad` preserves `Visible`, and
  `¬bad` guarantees a test trip whose screened passing vertices share the starting place.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Visibility` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

variable {I Bit : Type*} [Fintype Bit] [DecidableEq Bit] [Fintype I] {coin : Coins Bit}
  {raw fresh : coin.Raw I} (rule : Coins.Rules raw)

namespace Coins

open Classical in
omit [Fintype Bit] [Fintype I] in
/-- Forcing the bits of `s` leaves every coin bit outside `raw.bitsOf s` unchanged. -/
theorem Raw.force_keep {s : Finset I} {x : Table Bit} {b : Bit} (hb : b ∉ raw.bitsOf s) :
    raw.force s x b = x b := by simp [force, Table.replace, hb]

open Classical in
omit [Fintype Bit] [Fintype I] in
/-- Forcing the empty key set leaves a coin table unchanged. -/
theorem Raw.force_empty (raw : coin.Raw I) (x : Table Bit) : raw.force ∅ x = x := by
  ext
  simp [force, bitsOf, Table.replace]

open Classical in
omit [Fintype Bit] [Fintype I] in
/-- Forcing `s` preserves agreement of two coin tables on any subset `S` of bits. -/
private theorem Raw.force_reads (raw : coin.Raw I) (s : Finset I) {S : Set Bit} {x y : Table Bit}
    (h : Set.EqOn x y S) :
    Set.EqOn (raw.force s x) (raw.force s y) S := by
  intro b hb
  simp only [force, Table.replace, h hb]

open Classical in
/-- For any key `i ∉ s`, forcing `s` does not affect whether `i` succeeds in `raw.pins`. -/
private theorem Raw.force_pin (raw : coin.Raw I) {s : Finset I} {i : I} (hi : i ∉ s) (x
    : Table Bit) :
    i ∈ raw.pins.success (raw.force s x) ↔ i ∈ raw.pins.success x := by
  simp only [mem]
  apply iff_of_eq
  apply reads_all
  intro b hb
  apply force_keep
  rintro h
  obtain ⟨j, hj, hb'⟩ := Finset.mem_biUnion.mp h
  exact Finset.disjoint_left.mp (raw.unique i j (fun he => hi (he.symm ▸ hj))) hb hb'

open Classical in
/-- Keys passing `rule` after forcing `s` in `raw`, with all keys in `hide` removed. -/
def Rules.watch (hide s : Finset I) (x : Table Bit) := rule.pass (raw.force s x) \ hide

open Classical in
/-- Whenever `s ⊆ hide`, every watched key in `rule.watch hide s x` succeeds in `raw.pins`. -/
theorem Rules.watch_pin {hide s : Finset I} (hs : s ⊆ hide) (x : Table Bit) :
    rule.watch hide s x ⊆ raw.pins.success x := by
  intro g hg
  obtain ⟨hg, hn⟩ := Finset.mem_sdiff.mp hg
  exact (raw.force_pin (fun h => hn (hs h)) x).mp ((rule.mem ..).mp hg).1

end Coins

open Classical in
/-- Metadata attached to coin bits recording stage age, supporting keys, and pin status. -/
structure Stamp (Bit I : Type*) where
  /-- Stage index at which a coin bit is introduced. -/
  age : Bit → ℕ
  /-- Finite set of keys associated with a coin bit. -/
  keys : Bit → Finset I
  /-- Predicate distinguishing raw pin bits from barrier bits. -/
  pin : Bit → Prop

namespace Stamp

variable (tag : Stamp Bit I) {n : ℕ} (w : Board I n) {k width : ℕ}

open Classical in
/-- Set of coin bits of age at most `k` whose key support lies in `w.home width i` and consists
entirely of keys of rank at most `w.rank i`. -/
def scope (k width : ℕ) (i : I) : Set Bit :=
  {b | tag.age b ≤ k ∧ b ∈ w.zone tag.keys (w.home width i) ∧ ∀ j ∈ tag.keys b, w.rank j ≤ w.rank i}

open Classical in
omit [Fintype Bit] [DecidableEq Bit] [Fintype I] in
/-- Visibility scopes are monotone in stage age, home block inclusion, and vertex rank. -/
theorem scope_mono {i j : I} {k' width' : ℕ} (hk : k ≤ k') (hh : w.home width i ⊆ w.home width' j)
    (hr : w.rank i ≤ w.rank j) : tag.scope w k width i ⊆ tag.scope w k' width' j :=
  fun _ h => ⟨h.1.trans hk, w.zone_mono _ hh h.2.1, fun g hg => (h.2.2 g hg).trans hr⟩

open Classical in
/-- Every raw bit of key `i` is stamped as a pin bit of age at most `k` with singleton support
`{i}`. -/
def Tagged (raw : coin.Raw I) (k : ℕ) :=
  ∀ i b, b ∈ raw.bits i → tag.pin b ∧ tag.age b ≤ k ∧ tag.keys b = {i}

open Classical in
/-- Visibility invariant asserting that `rule`'s pins are tagged at age `k` and its barriers and
`ok` checks at each vertex `i` read only `tag.scope w k width i`. -/
structure Visible (rule : Coins.Rules raw) (k width : ℕ) : Prop where
  /-- All raw pin bits are tagged at age at most `k`. -/
  pins : tag.Tagged raw k
  /-- Every barrier bit of `i` is a non-pin bit inside `tag.scope w k width i`. -/
  bars : ∀ i b, b ∈ rule.barriers i → ¬tag.pin b ∧ b ∈ tag.scope w k width i
  /-- Each predicate `rule.ok i` depends only on coin bits in `tag.scope w k width i`. -/
  ok : ∀ i, Table.Reads (tag.scope w k width i) (rule.ok i)

variable {tag w rule}

open Classical in
omit [Fintype Bit] [DecidableEq Bit] [Fintype I] in
/-- Every raw bit of `i` lies in `tag.scope w k width i`. -/
private theorem Tagged.scope (ht : tag.Tagged raw k) (i : I)
    : ↑(raw.bits i) ⊆ tag.scope w k width i := by
  intro b hb
  obtain ⟨_, hk, he⟩ := ht i b hb
  refine ⟨hk, ?_, ?_⟩
  · simp [Board.zone, he, Board.home, Board.piece]
  · simp [he]

open Classical in
omit [Fintype Bit] [DecidableEq Bit] [Fintype I] in
/-- If any raw bit of `j` belongs to `tag.scope w k width i`, then all raw bits of `j` do. -/
private theorem Tagged.whole (ht : tag.Tagged raw k) (i : I) :
    ∀ j b, b ∈ raw.bits j → b ∈ tag.scope w k width i → ↑(raw.bits j) ⊆ tag.scope w k width i := by
  intro j b hb hs c hc
  obtain ⟨_, _, he⟩ := ht _ _ hb
  obtain ⟨_, hk, hc⟩ := ht _ _ hc
  exact ⟨hk, by simpa only [Board.zone, Set.mem_ofPred_eq, he, hc] using hs.2⟩

namespace Visible

variable (h : tag.Visible w rule k width)

open Classical in
include h in
/-- Under `Visible`, membership `i ∈ rule.pass x` depends only on `tag.scope w k width i`. -/
theorem pass (i : I) : Table.Reads (tag.scope w k width i) (fun x => i ∈ rule.pass x) := by
  intro x y he
  have hp := (Coins.reads_all (raw.bits i)).mono (h.pins.scope i) x y he
  have hb := (Coins.reads_all (rule.barriers i)).mono (fun b hb => (h.bars i b hb).2) x y he
  simp only [Coins.Rules.mem, Coins.Raw.mem, hp, hb, h.ok i x y he]

open Classical in
include h in
/-- Under `Visible`, membership `i ∈ rule.watch hide s x` reads only `tag.scope w k width i`. -/
theorem watch (hide s : Finset I) (i : I) : Table.Reads (tag.scope w k width i)
    (fun x => i ∈ rule.watch hide s x) := by
  intro x y he
  simp only [Coins.Rules.watch, Finset.mem_sdiff, h.pass i _ _ (raw.force_reads s he)]

open Classical in
include h in
omit [Fintype Bit] [DecidableEq Bit] [Fintype I] in
/-- Coarsening the block width from `width` to `width * a` preserves `Visible`. -/
theorem enlarge (a : ℕ) : tag.Visible w rule k (width * a) := by
  have sub := fun i => tag.scope_mono w (k := k) le_rfl (w.home_sub width a i) le_rfl
  exact ⟨h.pins, fun i b hb => ⟨(h.bars i b hb).1, sub i (h.bars i b hb).2⟩,
    fun i => (h.ok i).mono (sub i)⟩

open Classical in
include h in
/-- Under `Visible`, the home-block covering event at `i` reads only `tag.scope w k width i`. -/
private theorem cover (hide s : Finset I) (r : w.Round) (d : Bool) (R : ℕ) (i : I) :
    Table.Reads (tag.scope w k width i) (r.Cover (w.home width i) d R (rule.watch hide s) i) := by
  apply Board.Round.reads_cover
  intro j hj hr
  exact (h.watch hide s j).mono (tag.scope_mono w le_rfl (w.home_eq hj).subset hr.le)

end Visible

open Classical in
/-- All keys located at the same board place as `g`. -/
def hidden (w : Board I n) (g : I) := Finset.univ.filter fun i => w.place i = w.place g

open Classical in
/-- Bad event at `g`: the watched selector hiding `g`'s place covers the `d`-test from `g` on
`w.home width g` with budget `flat R`. -/
def bad (rule : Coins.Rules raw) (r : w.Round) (d : Bool) (width R : ℕ) (g : I) :=
  r.Cover (w.home width g) d R (rule.watch (hidden w g) ∅) g

open Classical in
/-- Uniform `Caps` of bound `t` on `width`-blocks for every watched selector `rule.watch hide s`
with `s ⊆ hide`. -/
def Capped (tag : Stamp Bit I) (rule : Coins.Rules raw) (r : w.Round) (d : Bool) (width R : ℕ)
    (t : ℝ) :=
  ∀ hide s, s ⊆ hide → Board.Round.Caps coin tag.keys r d R (rule.watch hide s) width t

variable {r : w.Round} {d : Bool} {R K : ℕ} {t : ℝ}

open Classical in
/-- Upgrades uniform per-vertex covering bounds for a `Visible` rule into `tag.Capped`. -/
theorem Visible.capped (h : tag.Visible w rule k width) (ht : 0 ≤ t)
    (hh : ∀ hide s, s ⊆ hide → ∀ i,
      coin.law.prob (r.Cover (w.home width i) d R (rule.watch hide s) i) ≤ t) :
    tag.Capped rule r d width R t := by
  intro hide s hs j
  refine ⟨ht, fun i hi => (h.watch hide s i).mono ?_, fun i hi => ?_⟩
  · rw [← w.home_eq hi]
    exact fun _ hb => hb.2.1
  · rw [← w.home_eq hi]
    exact hh hide s hs i

open Classical in
/-- Merges `a > 0` adjacent `width`-blocks in `Capped`, multiplying the bound `t` by `a`. -/
theorem Capped.merge (h : tag.Capped rule r d width R t) {a : ℕ} (ha : 0 < a) :
    tag.Capped rule r d (width * a) R (a * t) := fun hide s hs => (h hide s hs).merge ha

open Classical in
/-- Under `Capped`, the conditional probability of `bad` at `g` given success of any key set `s`
at the same place as `g` is at most `t`. -/
theorem Capped.given (h : tag.Capped rule r d width R t) (g : I) (s : Finset I)
    (hs : ∀ i ∈ s, w.place i = w.place g) : raw.pins.given (bad rule r d width R g) s ≤ t := by
  rw [← raw.forced]
  have sub : s ⊆ hidden w g := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs i hi⟩
  have hh := (h _ s sub (w.place g / width)).bound g rfl
  simp only [bad, Board.Round.Cover, Coins.Rules.watch, Coins.Raw.force_empty]
  exact hh

open Classical in
/-- Screening a `Visible` rule against `bad` preserves `Visible` at the same age and width. -/
theorem Visible.screen (h : tag.Visible w rule k width) (thr : Thresholds K) :
    tag.Visible w (rule.screen thr (bad rule r d width R)) k width := by
  refine ⟨h.pins, h.bars, fun i => ?_⟩
  have he := h.cover (hidden w i) ∅ r d R i
  exact fun x y hh =>
    congrArg₂ And (h.ok i x y hh) (raw.reads_screen he (h.pins.whole i) thr x y hh)

open Classical in
/-- When `bad` fails at `g`, there is a test trip from `g` in `w.home width g` whose passing
vertices under the screened rule all share `g`'s board place. -/
theorem available (rule : Coins.Rules raw) (thr : Thresholds K) {x : Table Bit} {g : I}
    (hn : ¬bad rule r d width R g x) :
    ∃ l ∈ r.test (w.home width g) d (Board.flat R) g,
      ∀ j ∈ l, j ∈ (rule.screen thr (bad rule r d width R)).pass x → w.place j = w.place g := by
  obtain ⟨l, hl, hm⟩ := Trial.missed hn
  refine ⟨l, hl, fun j hj hh => ?_⟩
  by_contra he
  apply hm
  refine ⟨j, hj, ?_⟩
  simpa [Coins.Rules.watch, Coins.Raw.force_empty, hidden, he] using rule.screen_pass thr _ x hh

end Stamp
end Cslib.Polyhedra.Hirsch.Layer
