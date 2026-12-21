/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Bitwise
import Batteries.Data.Nat.Bitwise.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Bit projections and highest differing positions

Natural numbers represent bit strings, with an explicit width for bounded-word comparisons.
Projections retain selected positions in list order; finite-set sketches sort those positions
by significance. Prefix boundaries replace the low bits with fixed masks. The module also keeps
seven facts about single bits: `Nat.testBit_eq_false_of_lt_two_pow` (bits at or above the width
of a bounded word vanish), `Nat.shiftRight_and_one` (a right shift masked with `1` reads one bit,
as Word-RAM bit tests compute it), `Bool.toNat_and_toNat` and `Bool.toNat_or_toNat` (the word
conjunction and disjunction of two bits are the bits of their conjunction and disjunction),
`Bool.toNat_xor_one` (a bit complemented with `1` is the bit of its negation),
`Bool.toNat_xor_toNat_xor_one` (the complemented exclusive or of two bits is the bit of their
equality) and `Bool.toNat_inj` (`Bool.toNat` is injective).

## Main definitions

* `differingBits`, `highestDiff`: differing positions below a given width and their maximum.
* `projectBits`, `sketch`: list and finite-set bit projections.
* `lowerBoundary`, `upperBoundary`: words with a shared high prefix and fixed low-bit masks.

## Main results

* `highestDiff_spec`: distinct bounded words differ at their highest differing position.
* `projectBits_lt`: a selected highest differing position preserves strict order.
* `projectBits_ofFn_eq_sum`: the positional numeric value of a projection.
* `boundary_prefix`: both boundaries preserve the high prefix.
* `highestDiff_eq_log2_xor`: the highest differing bit is the highest set bit of exclusive or.
* `highestDiff_le_of_xor_le`: comparing exclusive-or values suffices to compare divergences.

## References

See [FredmanWillard1993] for the use of significant-bit projections in fusion trees.

See [FredmanWillard1993] for longest-prefix selection in fusion nodes.
-/

@[expose] public section

namespace Cslib.BitString

open scoped BigOperators

/-- The positions below `w` where the binary representations of `x` and `y` differ. -/
def differingBits (w x y : ℕ) : Finset ℕ :=
  (Finset.range w).filter fun i => x.testBit i ≠ y.testBit i

/-- The highest differing position below `w`, or zero when there are no differing positions. -/
def highestDiff (w x y : ℕ) : ℕ :=
  (differingBits w x y).sup id

/-- All bits at or above the word width of a bounded natural number vanish. -/
theorem _root_.Nat.testBit_eq_false_of_lt_two_pow {w x i : ℕ} (hx : x < 2 ^ w) (hi : w ≤ i) :
    x.testBit i = false :=
  Nat.testBit_eq_false_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide) hi))

/-- Masking a right shift by `c` with `1` reads bit `c`, as a number. -/
theorem _root_.Nat.shiftRight_and_one (x c : ℕ) : (x >>> c) &&& 1 = (x.testBit c).toNat := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]

/-- The word conjunction of two bits is the bit of their conjunction. -/
theorem _root_.Bool.toNat_and_toNat (a b : Bool) : a.toNat &&& b.toNat = (a && b).toNat := by
  cases a <;> cases b <;> rfl

/-- The word disjunction of two bits is the bit of their disjunction. -/
theorem _root_.Bool.toNat_or_toNat (a b : Bool) : a.toNat ||| b.toNat = (a || b).toNat := by
  cases a <;> cases b <;> rfl

/-- A bit complemented with `1` is the bit of its negation. -/
theorem _root_.Bool.toNat_xor_one (a : Bool) : a.toNat ^^^ 1 = (!a).toNat := by
  cases a <;> rfl

/-- The word exclusive or of two bits, complemented with `1`, is the bit of their equality. -/
theorem _root_.Bool.toNat_xor_toNat_xor_one (a b : Bool) :
    (a.toNat ^^^ b.toNat) ^^^ 1 = (decide (a = b)).toNat := by
  cases a <;> cases b <;> decide

/-- `Bool.toNat` is injective. -/
theorem _root_.Bool.toNat_inj {a b : Bool} : a.toNat = b.toNat ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem mem_differingBits_of_ne {w x y i : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (h : x.testBit i ≠ y.testBit i) : i ∈ differingBits w x y :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr <| by_contra fun _ =>
    h (by grind [Nat.testBit_eq_false_of_lt_two_pow hx, Nat.testBit_eq_false_of_lt_two_pow hy]), h⟩

/-- The highest differing bit is below the word width and really differs. -/
theorem highestDiff_mem {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (hne : x ≠ y) : highestDiff w x y ∈ differingBits w x y := by
  simpa [highestDiff] using Finset.sup_mem_of_nonempty (f := id) (by_contra fun h => hne <|
    Nat.eq_of_testBit_eq fun i => by_contra fun hb => h ⟨i, mem_differingBits_of_ne hx hy hb⟩)

/-- Two bounded words agree at every position above their highest differing bit. -/
theorem testBit_eq_of_highestDiff_lt {w x y i : ℕ} (hx : x < 2 ^ w)
    (hy : y < 2 ^ w) (hi : highestDiff w x y < i) : x.testBit i = y.testBit i :=
  by_contra fun h => hi.not_ge (Finset.le_sup (f := id) (mem_differingBits_of_ne hx hy h))

/-- Unequal bounded words differ at `highestDiff` and share all more significant bits. -/
theorem highestDiff_spec {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (hne : x ≠ y) :
    highestDiff w x y < w ∧
      x.testBit (highestDiff w x y) ≠ y.testBit (highestDiff w x y) ∧
      ∀ i, highestDiff w x y < i → x.testBit i = y.testBit i := by
  have h := Finset.mem_filter.mp (highestDiff_mem hx hy hne)
  exact ⟨Finset.mem_range.mp h.1, h.2, fun _ => testBit_eq_of_highestDiff_lt hx hy⟩

/-- For distinct bounded words, deleting their lowest `cut` bits leaves the same prefix exactly
when `cut` lies above their highest differing position. -/
theorem highestDiff_lt_iff_shiftRight_eq {w x y cut : ℕ} (hx : x < 2 ^ w)
    (hy : y < 2 ^ w) (hne : x ≠ y) :
    highestDiff w x y < cut ↔ x >>> cut = y >>> cut :=
  ⟨fun _ => Nat.eq_of_testBit_eq fun _ => by grind [testBit_eq_of_highestDiff_lt hx hy],
    fun heq => by_contra fun _ => (highestDiff_spec hx hy hne).2.1 <| by
      grind [congrArg (·.testBit (highestDiff w x y - cut)) heq]⟩

/-- The prefix above the highest differing bit is shared. -/
theorem shiftRight_highestDiff_add_one_eq {w x y : ℕ} (hx : x < 2 ^ w)
    (hy : y < 2 ^ w) (hne : x ≠ y) :
    x >>> (highestDiff w x y + 1) = y >>> (highestDiff w x y + 1) :=
  (highestDiff_lt_iff_shiftRight_eq hx hy hne).mp (Nat.lt_succ_self _)

/-- The prefix including the highest differing bit is not shared. -/
theorem shiftRight_highestDiff_ne {w x y : ℕ} (hx : x < 2 ^ w)
    (hy : y < 2 ^ w) (hne : x ≠ y) :
    x >>> highestDiff w x y ≠ y >>> highestDiff w x y :=
  mt (highestDiff_lt_iff_shiftRight_eq hx hy hne).mpr (Nat.lt_irrefl _)

/-- At the highest differing bit, the smaller word has zero and the larger word has one. -/
theorem highestDiff_bits_of_lt {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (hxy : x < y) :
    x.testBit (highestDiff w x y) = false ∧ y.testBit (highestDiff w x y) = true := by
  obtain ⟨_, hdiff, habove⟩ := highestDiff_spec hx hy hxy.ne
  have : x.testBit (highestDiff w x y) = false := by_contra fun h =>
    hxy.not_gt (Nat.lt_of_testBit _ (by grind) (by grind) fun _ hi => (habove _ hi).symm)
  grind

/-- Pack the indicated bits, least significant position first. Repeated or unordered positions
are allowed; order preservation additionally requires the list to be strictly increasing. -/
def projectBits : List ℕ → ℕ → ℕ
  | [], _ => 0
  | i :: positions, x => Nat.bit (x.testBit i) (projectBits positions x)

/-- Agreement at all selected positions implies equal projections. -/
theorem projectBits_eq {positions : List ℕ} {x y : ℕ}
    (h : ∀ i ∈ positions, x.testBit i = y.testBit i) :
    projectBits positions x = projectBits positions y := by
  induction positions with
  | nil => rfl
  | cons _ _ ih => exact congrArg₂ Nat.bit (h _ (.head _)) (ih fun _ hj => h _ (.tail _ hj))

/-- Bit `i` of the packed projection is the input bit at the `i`-th selected position. -/
theorem testBit_projectBits (positions : List ℕ) (x i : ℕ) (hi : i < positions.length) :
    (projectBits positions x).testBit i = x.testBit positions[i] := by
  induction positions generalizing i with
  | nil => simp at hi
  | cons _ _ ih => cases i <;> grind [projectBits, Nat.testBit_bit_zero, Nat.testBit_bit_succ]

/-- A selected highest differing bit makes the projection strictly ordered. -/
theorem projectBits_lt {positions : List ℕ} {x y b : ℕ}
    (hsorted : positions.Pairwise (· < ·)) (hb : b ∈ positions)
    (hx : x.testBit b = false) (hy : y.testBit b = true)
    (habove : ∀ i, b < i → x.testBit i = y.testBit i) :
    projectBits positions x < projectBits positions y := by
  induction hsorted with
  | nil => simp at hb
  | cons hi _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · simp [projectBits, hx, hy, projectBits_eq fun _ hj => habove _ (hi _ hj), Nat.bit_val]
    · exact Nat.bit_lt_bit _ _ (ih hb)

/-- Every projection fits in the number of bits selected by its position list. -/
theorem projectBits_lt_two_pow (positions : List ℕ) (x : ℕ) :
    projectBits positions x < 2 ^ positions.length := by
  induction positions with
  | nil => simp [projectBits]
  | cons _ _ ih => grind [projectBits, Nat.bit_val, pow_succ]

/-- The perfect sketch packs the bits in a finite set in increasing significance order. -/
def sketch (positions : Finset ℕ) (x : ℕ) : ℕ :=
  projectBits (positions.sort (· ≤ ·)) x

/-- A perfect sketch is a word with one bit per selected position. -/
theorem sketch_lt_two_pow (positions : Finset ℕ) (x : ℕ) :
    sketch positions x < 2 ^ positions.card := by
  simpa [sketch] using projectBits_lt_two_pow (positions.sort (· ≤ ·)) x

/-- Retaining the highest differing bit suffices to preserve an ordered pair of bounded words. -/
theorem sketch_lt_of_highestDiff_mem {w x y : ℕ} {positions : Finset ℕ}
    (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hxy : x < y)
    (hmem : highestDiff w x y ∈ positions) : sketch positions x < sketch positions y := by
  obtain ⟨hxb, hyb⟩ := highestDiff_bits_of_lt hx hy hxy
  exact projectBits_lt positions.sortedLT_sort.pairwise
    ((Finset.mem_sort _).mpr hmem) hxb hyb (fun _ => testBit_eq_of_highestDiff_lt hx hy)

/-- Deleting a fixed number of low bits preserves weak order. -/
theorem _root_.Nat.shiftRight_le_shiftRight {x y : ℕ} (h : x ≤ y) (cut : ℕ) :
    x >>> cut ≤ y >>> cut := by
  simpa only [Nat.shiftRight_eq_div_pow] using Nat.div_le_div_right (c := 2 ^ cut) h

/-- A prefix shared by the endpoints of an interval is shared by every word between them. -/
theorem _root_.Nat.shiftRight_eq_of_between {x y z cut : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hprefix : x >>> cut = z >>> cut) : y >>> cut = x >>> cut := by
  grind [Nat.shiftRight_le_shiftRight hxy cut, Nat.shiftRight_le_shiftRight hyz cut]

/-- Equal prefixes imply agreement at all positions retained by the prefix. -/
theorem _root_.Nat.testBit_eq_of_shiftRight_eq {x y cut : ℕ} (h : x >>> cut = y >>> cut)
    {b : ℕ} (hb : cut ≤ b) : x.testBit b = y.testBit b := by
  simpa [Nat.testBit_shiftRight, Nat.add_sub_of_le hb] using congrArg (·.testBit (b - cut)) h

/-- A differing bit with agreement everywhere above it is the highest differing bit. -/
theorem highestDiff_eq_of_testBit {w x y p : ℕ} (hp : p < w)
    (hdiff : x.testBit p ≠ y.testBit p)
    (habove : ∀ b, p < b → x.testBit b = y.testBit b) : highestDiff w x y = p :=
  Nat.le_antisymm
    (Finset.sup_le fun b hb => not_lt.mp fun hlt => (Finset.mem_filter.mp hb).2 (habove b hlt))
    (Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, hdiff⟩))

/-- Keep the prefix above `p`, set bit `p` to zero, and set every lower bit to one. -/
def lowerBoundary (q p : ℕ) : ℕ := ((q >>> (p + 1)) <<< (p + 1)) ||| (2 ^ p - 1)

/-- Keep the prefix above `p`, set bit `p` to one, and set every lower bit to zero. -/
def upperBoundary (q p : ℕ) : ℕ := ((q >>> (p + 1)) <<< (p + 1)) ||| 2 ^ p

/-- The lower boundary agrees with the query above `p` and has the indicated low-bit mask. -/
@[local grind =]
theorem testBit_lowerBoundary (q p b : ℕ) :
    (lowerBoundary q p).testBit b =
      if p < b then q.testBit b else decide (b < p) := by
  grind [lowerBoundary, Nat.testBit_two_pow_sub_one]

/-- The upper boundary agrees with the query above `p` and has only bit `p` set below it. -/
@[local grind =]
theorem testBit_upperBoundary (q p b : ℕ) :
    (upperBoundary q p).testBit b =
      if p < b then q.testBit b else decide (b = p) := by
  grind [upperBoundary]

/-- Both correction boundaries keep the query's full prefix above `p`. -/
theorem boundary_prefix (q p : ℕ) :
    lowerBoundary q p >>> (p + 1) = q >>> (p + 1) ∧
      upperBoundary q p >>> (p + 1) = q >>> (p + 1) :=
  ⟨Nat.eq_of_testBit_eq fun _ => by grind, Nat.eq_of_testBit_eq fun _ => by grind⟩

/-- Pointwise implication between selected bits implies weak order of the packed sketches. -/
theorem projectBits_le {positions : List ℕ} {x y : ℕ}
    (h : ∀ b ∈ positions, x.testBit b = true → y.testBit b = true) :
    projectBits positions x ≤ projectBits positions y := by
  induction positions with
  | nil => exact le_rfl
  | cons b _ ih => grind [projectBits, Nat.bit_val, h b List.mem_cons_self,
      ih fun _ hi => h _ (List.mem_cons_of_mem b hi)]

/-- Different prefixes compare in the same direction as the full words. -/
theorem _root_.Nat.lt_iff_shiftRight_lt_of_ne {x y cut : ℕ} (hne : x >>> cut ≠ y >>> cut) :
    x < y ↔ x >>> cut < y >>> cut :=
  ⟨fun h => lt_of_le_of_ne (Nat.shiftRight_le_shiftRight h.le cut) hne,
    fun h => lt_of_not_ge fun hle => h.not_ge (Nat.shiftRight_le_shiftRight hle cut)⟩

/-- Within a prefix block whose bit `p` is zero, the lower correction boundary has a sketch
at least as large as every word in that block. -/
theorem sketch_le_lowerBoundary {positions : Finset ℕ} {x q p : ℕ}
    (hprefix : x >>> (p + 1) = q >>> (p + 1)) (hbit : x.testBit p = false) :
    sketch positions x ≤ sketch positions (lowerBoundary q p) :=
  projectBits_le fun _ _ _ => by grind [Nat.testBit_eq_of_shiftRight_eq hprefix]

/-- Within a prefix block whose bit `p` is one, the upper correction boundary has a sketch
at most as large as every word in that block. -/
theorem upperBoundary_le_sketch {positions : Finset ℕ} {x q p : ℕ}
    (hprefix : x >>> (p + 1) = q >>> (p + 1)) (hbit : x.testBit p = true) :
    sketch positions (upperBoundary q p) ≤ sketch positions x :=
  projectBits_le fun _ _ _ => by grind [Nat.testBit_eq_of_shiftRight_eq hprefix]

/-- A projection's bits have their usual positional numeric value. -/
theorem projectBits_ofFn_eq_sum {r : ℕ} (b : Fin r → ℕ) (x : ℕ) :
    projectBits (List.ofFn b) x = ∑ i, (x.testBit (b i)).toNat * 2 ^ i.val := by
  induction r with
  | zero => simp [projectBits]
  | succ _ ih =>
    simp [List.ofFn_succ, projectBits, ih, Fin.sum_univ_succ, Nat.bit_val, pow_succ,
      ← mul_assoc, ← Finset.sum_mul]
    ring

end Cslib.BitString

end

public section

namespace Cslib.BitString

/-- The most significant set bit of exclusive or is the highest differing bit. Distinct
inputs ensure that this index identifies an actual set bit. -/
theorem highestDiff_eq_log2_xor {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (hne : x ≠ y) : highestDiff w x y = (x ^^^ y).log2 := by
  have hz : x ^^^ y ≠ 0 := mt Nat.xor_eq_zero_iff.mp hne
  exact highestDiff_eq_of_testBit ((Nat.log2_lt hz).mpr (Nat.xor_lt_two_pow hx hy))
    (by grind [Nat.testBit_log2 hz]) fun _ hi => by
      grind [Nat.testBit_eq_false_of_lt_two_pow (Nat.lt_log2_self (n := x ^^^ y)) hi]

/-- Smaller exclusive-or values have no higher differing position. This includes ties in the
highest differing position while retaining a concrete one-comparison selection rule. -/
theorem highestDiff_le_of_xor_le {w q x y : ℕ} (hq : q < 2 ^ w)
    (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hqx : q ≠ x) (hqy : q ≠ y)
    (h : q ^^^ x ≤ q ^^^ y) : highestDiff w q x ≤ highestDiff w q y := by
  rw [highestDiff_eq_log2_xor hq hx hqx, highestDiff_eq_log2_xor hq hy hqy]
  exact Nat.le_of_lt_succ
    ((Nat.log2_lt (mt Nat.xor_eq_zero_iff.mp hqx)).mpr (h.trans_lt Nat.lt_log2_self))

end Cslib.BitString
