/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.Choose.Lower
import CslibFrontier.Foundations.Data.Nat.Choose.Two
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring

/-!
# Induced matchings for packing logarithmic blocks in CLIQUE

This is an original variant of the matching step in [Sheshadri, Lemma 18][Sheshadri2026Sunflowers].
It uses words of length `k` over `2 * k` symbols. A matching fixes a pair of distinct symbols
per coordinate. Orienting each pair gives two words differing everywhere. Two different
orientations give an equal coordinate on crossing, so no crossed pair belongs to any matching.

Each position also carries one of `2 ^ k ≤ 2 * l` colours, a `k`-bit string. A matching adds a
mask of its own to the numeral `BitString.indexBits i` of each orientation `i` on either side, so
the endpoints on one side of a matching have distinct colours.
A clique then pays for colours rather than positions, which keeps it of size `O(l)`.
This replaces the random colouring of [Nunley, §13][Nunley2026] by an explicit one.

## Main definitions

* `Position k` is a word on either side together with its colour in `BitString k`. A `Matching k`
  has a pair of letters for every coordinate and a colour mask for each side.
* `left` and `right` give the endpoints of the edges retained for each block.

## Main results

* `edge_injective` and `crossed` give edge-disjoint induced matchings.
* `left_colors` and `right_colors` show that each side of a matching is rainbow.
* `density` shows that their union covers at least a quarter of all possible edges.
* `parameters` supplies the vertex and block counts when the block length is a fixed
  positive multiple of the bit length of the number of edges. Both sides use the same
  number of groups. A polynomial bound covers the constraints and their possible assignments.

## References

* [Sheshadri, Lemma 18][Sheshadri2026Sunflowers], arXiv:2608.07611v2, §11.
  The original construction uses Hamming distance and greedy extraction.
* [Nunley, §13][Nunley2026], Hexagon 2612.04373v1: colouring the positions to keep the clique
  small.
-/

public section

namespace Cslib.Circuits.Boolean.Signed.CliqueMatchings

open Filter Fintype

/-- Two distinct letters in increasing order. -/
private abbrev Letters (q : ℕ) := {p : Fin q × Fin q // p.1 < p.2}

private def letter {q : ℕ} (p : Letters q) (b : Bool) : Fin q :=
  if b then p.val.2 else p.val.1

private theorem opposite {q : ℕ} (p : Letters q) (b : Bool) :
    letter p b ≠ letter p (!b) := by
  cases b
  · exact p.property.ne
  · exact p.property.ne'

private def orient {q : ℕ} (p : Letters q × Bool) :
    ↥(Finset.univ : Finset (Fin q)).offDiag :=
  ⟨(letter p.1 p.2, letter p.1 (!p.2)), Finset.mem_offDiag.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _, opposite _ _⟩⟩

private theorem orient_injective (q : ℕ) : Function.Injective (orient (q := q)) := by
  rintro ⟨⟨⟨x, y⟩, h⟩, b⟩ ⟨⟨⟨u, v⟩, h'⟩, c⟩ he
  change x < y at h
  change u < v at h'
  cases b <;> cases c <;> simp [orient, letter] at he ⊢ <;> grind

private theorem letters_card (q : ℕ) : 2 * card (Letters q) = q * (q - 1) := by
  change 2 * card {p : Fin q × Fin q // p.1 < p.2} = _
  rw [Fintype.card_subtype, Fin.card_lt_pairs_eq_choose_two, Nat.two_mul_choose_two]

/-- A point on either side of the bipartite graph. -/
abbrev Point (k : ℕ) := Fin k → Fin (2 * k)

/-- Each matching fixes an unordered pair of letters for every coordinate. -/
abbrev Index (k : ℕ) := Fin k → {p : Fin (2 * k) × Fin (2 * k) // p.1 < p.2}

/-- A position on either side: a word together with a colour. -/
structure Position (k : ℕ) where
  /-- The word. -/
  word : Point k
  /-- The colour, which a clique pays for. -/
  color : BitString k
  deriving Fintype

/-- A matching: letter pairs together with a colour mask for each side. -/
structure Matching (k : ℕ) where
  /-- The pair of letters at each coordinate. -/
  letters : Index k
  /-- The colour mask of the left endpoints. -/
  leftShift : BitString k
  /-- The colour mask of the right endpoints. -/
  rightShift : BitString k
  deriving Fintype

/-- The number of words. -/
private theorem point_card (k : ℕ) : card (Point k) = (2 * k) ^ k := by
  simp [Point]

private theorem position_card (k : ℕ) :
    card (Position k) = card (Point k) * card (BitString k) := by
  rw [← card_prod]
  exact card_congr ⟨fun ⟨w, x⟩ => (w, x), fun ⟨w, x⟩ => ⟨w, x⟩, fun _ => rfl, fun _ => rfl⟩

private theorem matching_card (k : ℕ) :
    card (Matching k) = card (Index k) * (card (BitString k) * card (BitString k)) := by
  rw [← card_prod, ← card_prod]
  exact card_congr ⟨fun ⟨j, x, y⟩ => (j, x, y), fun ⟨j, x, y⟩ => ⟨j, x, y⟩, fun _ => rfl,
    fun _ => rfl⟩

private theorem index_card (k : ℕ) :
    2 ^ k * card (Index k) = (2 * k) ^ k * (2 * k - 1) ^ k := by
  rw [show card (Index k) = card (Letters (2 * k)) ^ k by simp [Index],
    ← mul_pow, letters_card, mul_pow]

private theorem half_density (k : ℕ) :
    (2 * k) ^ k ≤ 2 * (2 * k - 1) ^ k := by
  cases k with
  | zero => decide
  | succ j =>
    have h := Nat.mul_le_mul_left 2 (Nat.succ_pow_sub_pow_le (2 * (j + 1) - 1) j)
    rw [show 2 * (j + 1) - 1 + 1 = 2 * (j + 1) by omega, ← Nat.mul_assoc,
      Nat.mul_comm (2 * (j + 1)), ← pow_succ] at h
    omega

/-- At least a quarter of all possible edges survive truncation to `l` orientations. -/
theorem density {l : ℕ} (hl : 0 < l) :
    card (Position (Nat.clog 2 l)) ^ 2 ≤ 4 * l * card (Matching (Nat.clog 2 l)) := by
  let k := Nat.clog 2 l
  have hpow : 2 ^ k ≤ 2 * l := Nat.pow_clog_le_mul Nat.one_lt_two hl.ne'
  have words : card (Point k) ^ 2 ≤ 4 * l * card (Index k) := by
    rw [point_card, sq]
    calc
      (2 * k) ^ k * (2 * k) ^ k ≤ (2 * k) ^ k * (2 * (2 * k - 1) ^ k) :=
        Nat.mul_le_mul_left _ (half_density k)
      _ = 2 * (2 ^ k * card (Index k)) := by
        rw [index_card]
        ring
      _ ≤ 2 * (2 * l * card (Index k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
      _ = 4 * l * card (Index k) := by ring
  rw [position_card, matching_card]
  calc
    (card (Point k) * card (BitString k)) ^ 2 =
        card (Point k) ^ 2 * (card (BitString k) * card (BitString k)) := by
      ring
    _ ≤ 4 * l * card (Index k) * (card (BitString k) * card (BitString k)) :=
      Nat.mul_le_mul_right _ words
    _ = 4 * l * (card (Index k) * (card (BitString k) * card (BitString k))) := by ring

section Endpoints

variable {l : ℕ}

/-- The left endpoint orients each letter pair by the numeral of `i`, and its colour is that
numeral plus the left mask. -/
def left (j : Matching (Nat.clog 2 l)) (i : Fin l) : Position (Nat.clog 2 l) :=
  ⟨fun t => letter (j.letters t) (BitString.indexBits i t), j.leftShift + BitString.indexBits i⟩

/-- The right endpoint uses the opposite orientation, and its colour is the numeral of `i` plus
the right mask. -/
def right (j : Matching (Nat.clog 2 l)) (i : Fin l) : Position (Nat.clog 2 l) :=
  ⟨fun t => letter (j.letters t) (!(BitString.indexBits i t)),
    j.rightShift + BitString.indexBits i⟩

/-- Each ordered pair of endpoints occurs at most once across all matchings. -/
theorem edge_injective :
    Function.Injective (fun p : Matching (Nat.clog 2 l) × Fin l =>
      (left p.1 p.2, right p.1 p.2)) := by
  rintro ⟨⟨j, x, y⟩, i⟩ ⟨⟨j', x', y'⟩, i'⟩ h
  simp only [left, right, Prod.mk.injEq, Position.mk.injEq] at h
  obtain ⟨⟨hx, cx⟩, hy, cy⟩ := h
  have he (t : Fin (Nat.clog 2 l)) :
      (j t, BitString.indexBits i t) = (j' t, BitString.indexBits i' t) :=
    orient_injective _ (Subtype.ext (Prod.ext (congrFun hx t) (congrFun hy t)))
  obtain rfl : j = j' := funext fun t => (Prod.mk.inj (he t)).1
  obtain rfl : i = i' := BitString.indexBits_injective (funext fun t => (Prod.mk.inj (he t)).2)
  rw [add_right_cancel cx, add_right_cancel cy]

/-- Crossing distinct orientations forces equality of the letters somewhere.
This excludes the crossed edge even from every other matching. -/
theorem crossed (j : Matching (Nat.clog 2 l)) {i i' : Fin l} (h : i ≠ i')
    (j' : Matching (Nat.clog 2 l)) (a : Fin l) :
    (left j i, right j i') ≠ (left j' a, right j' a) := by
  intro he
  obtain ⟨hx, hy⟩ := Prod.mk.inj he
  apply h
  apply BitString.indexBits_injective
  funext t
  have hne : (left j i).word t ≠ (right j i').word t := by
    rw [hx, hy]
    exact opposite _ _
  simp only [left, right] at hne
  cases h₁ : BitString.indexBits i t <;> cases h₂ : BitString.indexBits i' t <;>
    simp [h₁, h₂] at hne ⊢

/-- The left endpoints of a matching have distinct colours. -/
theorem left_colors (j : Matching (Nat.clog 2 l)) :
    Function.Injective (Position.color ∘ left j) :=
  fun _ _ h => BitString.indexBits_injective (add_left_cancel h)

/-- The right endpoints of a matching have distinct colours. -/
theorem right_colors (j : Matching (Nat.clog 2 l)) :
    Function.Injective (Position.color ∘ right j) :=
  fun _ _ h => BitString.indexBits_injective (add_left_cancel h)

end Endpoints

/-- Every fixed power of the number of positions eventually lies at most `2 ^ l`. -/
private theorem eventually_position_card_pow_le (a : ℕ) :
    ∀ᶠ l : ℕ in atTop, card (Position (Nat.clog 2 l)) ^ a ≤ 2 ^ l := by
  filter_upwards [Nat.eventually_mul_pow_clog_le (2 * a) 2 Nat.one_lt_two,
    eventually_gt_atTop (2 ^ 2 : ℕ)] with l hpow hl
  let k := Nat.clog 2 l
  have hk : 3 ≤ k := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hl
  have hcard : card (Position k) ≤ 2 ^ (2 * k ^ 2) := by
    rw [position_card, point_card, BitString.card]
    calc
      (2 * k) ^ k * 2 ^ k ≤ (2 ^ k) ^ k * 2 ^ (k ^ 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.two_mul_lt_two_pow hk).le _)
          (Nat.pow_le_pow_right Nat.two_pos (Nat.le_self_pow two_ne_zero k))
      _ = 2 ^ (2 * k ^ 2) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
  calc
    card (Position k) ^ a ≤ (2 ^ (2 * k ^ 2)) ^ a := Nat.pow_le_pow_left hcard a
    _ = 2 ^ (2 * a * k ^ 2) := by
      rw [← pow_mul]
      congr 1
      ring
    _ ≤ 2 ^ l := Nat.pow_le_pow_right Nat.one_lt_two.le hpow

/-- For logarithmic block lengths, a fixed power of the number of positions fits. -/
private theorem side_fits {m d r : ℕ} (hm : 3 ≤ m) (hd : 0 < d)
    (l : ℕ) (he : l = d * (Nat.log 2 (m.choose 2) + 1))
    (hside : card (Position (Nat.clog 2 l)) ^ (2 * r * d) ≤ 2 ^ l) :
    card (Position (Nat.clog 2 l)) ^ r ≤ m := by
  have hn : m.choose 2 ≠ 0 := (Nat.choose_pos (by omega : 2 ≤ m)).ne'
  have hpow : 2 ^ (Nat.log 2 (m.choose 2) + 1) ≤ m ^ 2 := by
    rw [pow_succ, Nat.mul_comm]
    exact (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn)).trans
      (ForMathlib.Nat.two_mul_choose_two_le m)
  apply (Nat.pow_le_pow_iff_left (by omega : 2 * d ≠ 0)).mp
  calc
    (card (Position (Nat.clog 2 l)) ^ r) ^ (2 * d)
        = card (Position (Nat.clog 2 l)) ^ (2 * r * d) := by
          rw [← pow_mul]
          congr 1
          ring
    _ ≤ 2 ^ l := hside
    _ = (2 ^ (Nat.log 2 (m.choose 2) + 1)) ^ d := by rw [he, Nat.pow_mul']
    _ ≤ (m ^ 2) ^ d := Nat.pow_le_pow_left hpow d
    _ = m ^ (2 * d) := (pow_mul _ _ _).symm

private theorem side_bounds {l : ℕ} (hl : 1 < l) :
    l < card (Position (Nat.clog 2 l)) ∧ card (BitString (Nat.clog 2 l)) ≤ 2 * l ∧
    card (Matching (Nat.clog 2 l)) ≤ card (Position (Nat.clog 2 l)) ^ 2 := by
  have hk := Nat.clog_pos (by decide : 1 < 2) hl
  refine ⟨?_, BitString.card ▸ Nat.pow_clog_le_mul Nat.one_lt_two (by omega), ?_⟩
  · have hp : l ≤ card (Point (Nat.clog 2 l)) := by
      rw [point_card]
      exact (Nat.le_pow_clog (by decide : 1 < 2) l).trans (Nat.pow_le_pow_left (by omega) _)
    have hc : 2 ≤ card (BitString (Nat.clog 2 l)) := by
      rw [BitString.card]
      exact Nat.le_self_pow hk.ne' 2
    rw [position_card, Nat.mul_comm]
    exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul hc hp)
  · have h := card_le_of_injective _ (edge_injective (l := l))
    rw [card_prod (Matching _) (Fin l), card_prod (Position _) (Position _), card_fin] at h
    rw [sq]
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < l)).trans h

private theorem control_bounds {m S J E l C e : ℕ}
    (hS : 64 ≤ S) (hfit : S ^ (e + 4) ≤ m) (hJ : J ≤ S ^ 2) (hl : l < S) (hE : E ≤ 2 * l)
    (hC : C ≤ S) :
    12 * S ≤ m ∧ J * ((l + 1) ^ e * C + 2 * E + 1) ≤ m / 4 := by
  have h1 : S ≤ S ^ (e + 1) := Nat.le_self_pow (Nat.succ_ne_zero e) S
  have h3 : 64 * S ^ (e + 3) ≤ m := by
    calc
      64 * S ^ (e + 3) ≤ S * S ^ (e + 3) := Nat.mul_le_mul_right _ hS
      _ = S ^ (e + 4) := (pow_succ' _ _).symm
      _ ≤ m := hfit
  have h2 : S ≤ S ^ (e + 3) := Nat.le_self_pow (by omega) S
  have hp : (l + 1) ^ e * C ≤ S ^ (e + 1) := by
    calc
      _ ≤ S ^ e * S := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_of_lt hl) _) hC
      _ = S ^ (e + 1) := (pow_succ _ _).symm
  refine ⟨by omega, ?_⟩
  calc
    _ ≤ S ^ 2 * (5 * S ^ (e + 1)) := Nat.mul_le_mul hJ (by omega)
    _ = 5 * S ^ (e + 3) := by ring
    _ ≤ m / 4 := by omega

private theorem group_count {m S : ℕ} (hS : 0 < S) (hm : 12 * S ≤ m) :
    ∃ a : ℕ, 0 < a ∧ 3 * a * S ≤ m / 4 ∧ m ≤ 24 * a * S := by
  let a := m / (12 * S)
  have ha : 0 < a := Nat.div_pos hm (by omega)
  refine ⟨a, ha, ?_, ?_⟩
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    calc
      3 * a * S * 4 = a * (12 * S) := by ring
      _ ≤ m := Nat.div_mul_le_self _ _
  · calc
      m ≤ 12 * S * (a + 1) := (Nat.lt_mul_div_succ m (by omega : 0 < 12 * S)).le
      _ ≤ 12 * S * (2 * a) := Nat.mul_le_mul_left _ (by omega)
      _ = 24 * a * S := by ring

private theorem block_count {m S J a l d : ℕ} (hm : m ≤ 24 * a * S)
    (hl : l = d * (Nat.log 2 (m.choose 2) + 1)) (hden : S ^ 2 ≤ 4 * l * J) :
    m.choose 2 ≤ 2304 * d * (Nat.log 2 (m.choose 2) + 1) * (a * a * J) := by
  calc
    m.choose 2 ≤ m ^ 2 := Nat.choose_le_pow m 2
    _ ≤ (24 * a * S) ^ 2 := Nat.pow_le_pow_left hm _
    _ = (24 * a) ^ 2 * S ^ 2 := mul_pow _ _ _
    _ ≤ (24 * a) ^ 2 * (4 * l * J) := Nat.mul_le_mul_left _ hden
    _ = 2304 * d * (Nat.log 2 (m.choose 2) + 1) * (a * a * J) := by
      rw [hl]
      ring

/-- At every sufficiently large vertex count, half the vertices suffice for the
groups and for one control panel per matching, with parts up to `(l + 1) ^ e` over an
alphabet of size `C`, and there are at least order `N / log N` blocks. The colours,
which a clique pays for, number at most `2 * l`. -/
theorem parameters (d e C : ℕ) (hd : 0 < d) :
    ∃ K : ℕ, ∀ᶠ m : ℕ in atTop,
      let N := m.choose 2
      let l := d * (Nat.log 2 N + 1)
      let D := card (Position (Nat.clog 2 l))
      let E := card (BitString (Nat.clog 2 l))
      let J := card (Matching (Nat.clog 2 l))
      ∃ a : ℕ, 1 < l ∧ 0 < a ∧ E ≤ 2 * l ∧
        3 * a * D + J * ((l + 1) ^ e * C + 2 * E + 1) ≤ m / 2 ∧
        N ≤ K * (Nat.log 2 N + 1) * (a * a * J) := by
  refine ⟨2304 * d, ?_⟩
  obtain ⟨L, hL⟩ := eventually_atTop.mp (eventually_position_card_pow_le (2 * (e + 4) * d))
  let t := 64 + C + L
  apply eventually_atTop.mpr
  refine ⟨3 + 2 ^ t, ?_⟩
  intro m hm
  let N := m.choose 2
  let l := d * (Nat.log 2 N + 1)
  let S := card (Position (Nat.clog 2 l))
  have hm' : 3 ≤ m := (Nat.le_add_right _ _).trans hm
  have ht : t ≤ Nat.log 2 N :=
    Nat.le_log_of_pow_le (by decide) ((show 2 ^ t ≤ m by omega).trans
      (ForMathlib.Nat.le_choose_of_pos_of_lt (by decide : 0 < 2) hm'))
  have hlt : t < l := lt_of_lt_of_le (Nat.lt_succ_of_le ht) (Nat.le_mul_of_pos_left _ hd)
  have h64 : 64 + C ≤ l := (Nat.le_add_right _ _).trans hlt.le
  have hl : 1 < l := by omega
  have hlarge : L ≤ l := (Nat.le_add_left _ _).trans hlt.le
  obtain ⟨hSl, hE, hJ⟩ := side_bounds hl
  have hS : 64 ≤ S := by omega
  have hC : C ≤ S := by omega
  have hfit := side_fits hm' hd l rfl (hL l hlarge)
  obtain ⟨hsize, hCtrl⟩ := control_bounds hS hfit hJ hSl hE hC
  obtain ⟨a, ha, hdata, hgroups⟩ := group_count (by omega : 0 < S) hsize
  refine ⟨a, hl, ha, hE, ?_, block_count hgroups (d := d) rfl (density (Nat.zero_lt_of_lt hl))⟩
  exact (Nat.add_le_add hdata hCtrl).trans (by omega)

end Cslib.Circuits.Boolean.Signed.CliqueMatchings
