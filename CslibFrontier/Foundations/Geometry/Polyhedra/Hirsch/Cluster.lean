/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Direction

/-!
# Area ordering, locality of covers, and joining covering caps

Establishes the subadditivity of covering-probability caps across ordered disjoint areas in
[OpenAI2026Hirsch]. Defines the directional area order
`Cslib.Polyhedra.Hirsch.Layer.Board.Round.Precedes` and the local probability-cap structure
`Cslib.Polyhedra.Hirsch.Layer.Board.Round.Cap`, proving via coin independence that caps on
`Precedes`-ordered areas reading disjoint coin sets combine additively in
`Cslib.Polyhedra.Hirsch.Layer.Board.Round.Cap.join`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Precedes`: strict directional ordering between two
  sets of board places.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Cap`: bundle asserting that selection inside `area`
  reads coin bits in `S` and covers `d`-tests with probability at most `U`.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Precedes.disjoint`: `Precedes`-ordered areas are
  disjoint.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.reads_cover`: a `d`-cover event at `i` reads only
  coin bits in `S` whenever lower-rank membership in `area` reads `S`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Cap.join`: joins caps on `Precedes`-ordered areas
  with disjoint coin supports `S` and `T` into a cap on `A ∪ B` with bound `U + V`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Cluster` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

namespace Coins

variable {Bit I : Type*} [Fintype Bit] [DecidableEq Bit] [Finite I] (coin : Coins Bit)

open Classical in
/-- If a selector `pick` reads `S` and each event `ev i` reads `Sᶜ` with probability at most `U`,
then the event that `pick` selects some `i` satisfying `ev i` has probability at most `U`. -/
private theorem selected {S : Set Bit} {pick : Table Bit → Option I} (hp : Table.Reads S pick)
    (ev : I → Table Bit → Prop) {U : ℝ} (hu : 0 ≤ U)
    (hh : ∀ i, Table.Reads Sᶜ (ev i) ∧ coin.law.prob (ev i) ≤ U) :
    coin.law.prob (fun x => ∃ i, pick x = some i ∧ ev i x) ≤ U := by
  let := Fintype.ofFinite I
  let chosen i x := pick x = some i
  have mass : ∑ i, coin.law.prob (chosen i) ≤ 1 := by
    simpa [coin.law.certain fun _ => trivial] using
      coin.law.multiplicity Finset.univ chosen (fun _ => True) (M := 1) (fun x =>
        Finset.card_le_one.mpr fun _ hi _ hj => by simp_all [chosen]) (by simp)
  exact (coin.law.union _).trans <| (Finset.sum_le_sum fun i _ =>
    (coin.independent ((compl_compl S).symm ▸ (fun _ _ hx =>
      congrArg (· = some i) (hp _ _ hx) : Table.Reads S (chosen i))) (hh i).1).symm ▸
      mul_le_mul_of_nonneg_left (hh i).2 (coin.law.positive _)).trans <| by
    simpa [← Finset.sum_mul] using mul_le_of_le_one_left hu mass

end Coins

namespace Board.Round

variable {I : Type*} {n : ℕ} {w : Board I n} {r : w.Round} {d : Bool} {area A B : Set ℕ}
  {i j : I} {b : Budget} {l : List I}

open Classical in
/-- Restricts a layer budget `b` to layers whose board place lies in `area`. -/
private def portion (area : Set ℕ) (b : Budget) : Budget := fun x => if x / 3 ∈ area then b x else 0

open Classical in
/-- A trip inside `area` uses only the `portion area b` of its budget `b`. -/
private theorem Trip.portion (ht : r.Trip area i j b l) : r.Trip area i j (portion area b) l := by
  induction ht with
  | nil => exact .nil
  | @go i j k d b a path hi hm ha ht ih =>
    exact .go hi hm (fun x => by grind [Pi.add_apply, Round.portion, atLayer, place, ha x]) ih

open Classical in
/-- Concatenates trips inside disjoint areas `A` and `B` into a trip in `A ∪ B` with the same
budget `b`. -/
private theorem Trip.join {k : I} {path : List I} (ht : r.Trip A i j b l) (hu : r.Trip B j k b path)
    (hd : Disjoint A B) : r.Trip (A ∪ B) i k b (l ++ path) :=
  ((ht.portion.widen Set.subset_union_left).append
    (hu.portion.widen Set.subset_union_right)).more fun x => by
      grind [Pi.add_apply, Round.portion, Set.disjoint_left.mp hd]

open Classical in
/-- A trip starting inside `area` and ending outside `area` on a `(!d)`-shore exits from an
adjacent place in `area` along direction `d`. -/
private theorem Trip.exits (ht : r.Trip area i j b l) (hi : w.place i ∈ area)
    (hj : w.place j ∉ area) (hs : w.Shore (!d) j) :
    ∃ x ∈ area, if d then x + 1 = w.place j else w.place j + 1 = x := by
  induction ht with
  | nil => exact (hj hi).elim
  | @go i j k e b a path h hm ha ht ih =>
    by_cases hh : w.place j ∈ area
    · exact ih hh hj hs
    obtain rfl : j = k := by cases ht <;> simp_all
    rcases hm with ⟨hl, rfl | jump⟩
    · exact ⟨w.place i, hi, by
        have ⟨_, _⟩ := And.intro (w.east i hl) (w.west i hl)
        have ne : w.place (w.step i e) ≠ w.place i := fun he => hj (he.symm ▸ hi)
        cases d <;> cases e <;> simp [place, Shore] at hs ne ⊢ <;> omega⟩
    · exact (hh <| by simpa [place, (r.localJump _ _ _ jump).2.1] using hi).elim

open Classical in
/-- Strict directional ordering between place sets `A` and `B`: every `x ∈ A` lies strictly
before every `y ∈ B` in direction `d`. -/
def Precedes (d : Bool) (A B : Set ℕ) := ∀ x ∈ A, ∀ y ∈ B, if d then x < y else y < x

open Classical in
/-- Place sets ordered by `Precedes d A B` are disjoint. -/
theorem Precedes.disjoint (h : Precedes d A B) : Disjoint A B :=
  Set.disjoint_left.mpr fun x hx hy => by have := h x hx x hy; split at this <;> omega

open Classical in
/-- A `d`-endpoint of a trip inside `B` remains a `d`-endpoint in `A ∪ B` when `A` precedes `B`
in direction `d`. -/
private theorem Precedes.ends (h : Precedes d A B) (hi : w.place i ∈ B)
    (ht : r.Trip B i j b l) (he : Ends w B d j) : Ends w (A ∪ B) d j := by
  rcases he with ⟨hj, hn⟩ | ⟨hj, hs⟩
  · exact .inl ⟨.inr hj, hn⟩
  obtain ⟨x, hx, he⟩ := ht.exits hi hj hs
  exact .inr ⟨fun hh => hh.elim (fun hA => by grind [h _ hA x hx]) hj, hs⟩

open Classical in
/-- Filters a key finset `s` to keys whose board place lies in `area`. -/
private def restrict (w : Board I n) (area : Set ℕ) (s : Finset I)
    := s.filter fun g => w.place g ∈ area

open Classical in
/-- Hitting a trip inside `area` depends only on the keys of `s` located in `area`. -/
private theorem Trip.hit (ht : r.Trip area i j b l) (s : Finset I) :
    Trial.Hit (restrict w area s) l ↔ Trial.Hit s l :=
  ⟨fun h => h.mono (Finset.filter_subset ..), fun ⟨g, hg, hm⟩ =>
    ⟨g, hg, Finset.mem_filter.mpr ⟨hm, (ht.member hg).1⟩⟩⟩

variable {Bit : Type*} [Fintype Bit] [DecidableEq Bit] [Finite I] {coin : Coins Bit}
  {a : Table Bit → Finset I} {R : ℕ}

open Classical in
omit [Fintype Bit] [DecidableEq Bit] [Finite I] in
/-- The covering event `r.Cover area d R a i` reads `S` whenever selection membership reads `S`
for every vertex in `area` of rank strictly below `w.rank i`. -/
theorem reads_cover {S : Set Bit}
    (read : ∀ g, w.place g ∈ area → w.rank g < w.rank i → Table.Reads S (fun x => g ∈ a x)) :
    Table.Reads S (r.Cover area d R a i) := fun x y h => propext <|
  forall₂_congr fun _ ⟨_, _, ht⟩ => exists_congr fun g =>
    and_congr_right fun hg => iff_of_eq (read g (ht.member hg).1 (ht.member hg).2 x y h)

open Classical in
/-- Local covering-probability cap `U` on `area` for a selector `a` whose membership inside
`area` depends only on coin bits in `S`. -/
structure Cap (coin : Coins Bit) (r : w.Round) (d : Bool) (R : ℕ) (a : Table Bit → Finset I)
    (area : Set ℕ) (S : Set Bit) (U : ℝ) : Prop where
  /-- Nonnegativity of the covering-probability cap `U`. -/
  nonneg : 0 ≤ U
  /-- Selection membership for every vertex in `area` reads only coin bits in `S`. -/
  reads : ∀ i, w.place i ∈ area → Table.Reads S (fun x => i ∈ a x)
  /-- Every vertex in `area` has `d`-covering probability at most `U`. -/
  bound : ∀ i, w.place i ∈ area → coin.law.prob (r.Cover area d R a i) ≤ U

open Classical in
/-- Combines caps on `Precedes d A B`-ordered areas reading disjoint coin sets `S` and `T` into
a cap on `A ∪ B` reading `S ∪ T` with bound `U + V`. -/
theorem Cap.join {S T : Set Bit} {U V : ℝ} (ha : Cap coin r d R a A S U)
    (hb : Cap coin r d R a B T V)
    (h : Precedes d A B) (hd : Disjoint S T) : Cap coin r d R a (A ∪ B) (S ∪ T) (U + V) := by
  refine ⟨add_nonneg ha.nonneg hb.nonneg, fun i hi =>
    hi.elim (fun h => (ha.reads i h).mono Set.subset_union_left)
      (fun h => (hb.reads i h).mono Set.subset_union_right), fun i hi => hi.elim (fun hi => ?_)
      fun hi => (coin.law.mono fun _ hc _ ⟨j, he, ht⟩ =>
        hc _ ⟨j, h.ends hi ht he, ht.widen Set.subset_union_right⟩).trans <|
        (hb.bound i hi).trans (le_add_of_nonneg_left ha.nonneg)⟩
  let missed s j := ∃ l, Ends w A d j ∧ r.Trip A i j (flat R) l ∧ ¬Trial.Hit s l
  let pick s := if hh : ∃ j, missed s j then some hh.choose else none
  have hh := coin.selected (pick := fun x => pick (restrict w A (a x))) (fun x y he =>
      congrArg pick <| Finset.ext fun g => by
        simpa [restrict] using fun hg => iff_of_eq (ha.reads g hg x y he))
    (fun j x => w.place j ∈ B ∧ r.Cover B d R a j x) hb.nonneg fun j =>
      ⟨fun _ _ he => congrArg (And _)
        (reads_cover (fun g hg _ => hb.reads g hg) _ _ (he.mono hd.subset_compl_left)),
      if hj : w.place j ∈ B then (coin.law.mono fun _ hh => hh.2).trans (hb.bound j hj)
      else by simpa [hj, Law.prob] using hb.nonneg⟩
  refine (coin.law.mono fun x hc => Classical.or_iff_not_imp_left.mpr fun hc' => ?_).trans
    ((coin.law.either _ _).trans (add_le_add (ha.bound i hi) hh))
  have ex : ∃ j, missed (restrict w A (a x)) j := (Trial.missed hc').elim
    fun _ ⟨⟨j, he, ht⟩, hm⟩ => ⟨j, _, he, ht, fun h => hm ((ht.hit _).mp h)⟩
  obtain ⟨l, he, ht, hm⟩ := ex.choose_spec
  have hn : ¬Trial.Hit (a x) l := fun hh => hm ((ht.hit _).mpr hh)
  have hj : w.place ex.choose ∈ B := by_contra fun h' => hn <| hc _ ⟨_,
    he.imp (fun h => ⟨.inl h.1, h.2⟩) (fun h => ⟨fun hh => hh.elim h.1 h', h.2⟩),
    ht.widen Set.subset_union_left⟩
  exact ⟨ex.choose, by simp [pick, ex], hj, fun _ ⟨k, hk, hu⟩ =>
    let ⟨g, hg, hga⟩ := hc _ ⟨k, h.ends hj hu hk, ht.join hu h.disjoint⟩
    ⟨g, (List.mem_append.mp hg).resolve_left (fun h => hn ⟨g, h, hga⟩), hga⟩⟩

end Board.Round
end Cslib.Polyhedra.Hirsch.Layer
