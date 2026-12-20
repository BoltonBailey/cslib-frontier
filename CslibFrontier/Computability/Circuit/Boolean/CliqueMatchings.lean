/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.Choose.Lower
import CslibFrontier.Foundations.Data.Nat.Choose.Two
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Induced matchings for packing logarithmic blocks in HALF-CLIQUE

This is an original variant of the matching step in [Sheshadri, Lemma 18][Sheshadri2026Sunflowers].
It uses words of length `k` over `2 * k` symbols. A matching fixes a pair of distinct symbols
per coordinate. Orienting each pair gives two words differing everywhere. Two different
orientations give an equal coordinate on crossing, so no crossed pair belongs to any matching.

## Main definitions

* `Point k` is the type of words on either side. Each `Index k` specifies a matching.
* `left` and `right` give the endpoints of the edges retained for each block.

## Main results

* `edge_injective` and `crossed` give edge-disjoint induced matchings.
* `density` shows that their union covers at least a quarter of all possible edges.
* `parameters` supplies the vertex and block counts when the block length is a fixed
  positive multiple of the bit length of the number of edges. Both sides use the same
  number of groups. A cubic bound covers the constraints and their possible assignments.

## References

* [Sheshadri, Lemma 18][Sheshadri2026Sunflowers], arXiv:2608.07611v2, §11.
  The original construction uses Hamming distance and greedy extraction.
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

/-- The side length of the matching construction. -/
private theorem point_card (k : ℕ) : card (Point k) = (2 * k) ^ k := by
  simp [Point]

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
    card (Point (Nat.clog 2 l)) ^ 2 ≤ 4 * l * card (Index (Nat.clog 2 l)) := by
  let k := Nat.clog 2 l
  have hpow : 2 ^ k ≤ 2 * l := Nat.pow_clog_le_mul Nat.one_lt_two hl.ne'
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

private noncomputable def code (l : ℕ) : Fin l ↪ (Fin (Nat.clog 2 l) → Bool) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simpa using Nat.le_pow_clog (by decide : 1 < 2) l))

section Endpoints

variable {l : ℕ}

/-- The left word uses the orientation assigned to flag `i`. -/
noncomputable def left (j : Index (Nat.clog 2 l)) (i : Fin l) : Point (Nat.clog 2 l) :=
  fun t => letter (j t) (code l i t)

/-- The right word uses the opposite orientation. -/
noncomputable def right (j : Index (Nat.clog 2 l)) (i : Fin l) : Point (Nat.clog 2 l) :=
  fun t => letter (j t) (!(code l i t))

/-- Each ordered pair of endpoints occurs at most once across all matchings. -/
theorem edge_injective :
    Function.Injective (fun p : Index (Nat.clog 2 l) × Fin l =>
      (left p.1 p.2, right p.1 p.2)) := by
  rintro ⟨j, i⟩ ⟨j', i'⟩ h
  obtain ⟨hx, hy⟩ := Prod.mk.inj h
  have he (t : Fin (Nat.clog 2 l)) : (j t, code l i t) = (j' t, code l i' t) :=
    orient_injective _ (Subtype.ext (Prod.ext (congrFun hx t) (congrFun hy t)))
  exact Prod.ext (funext fun t => (Prod.mk.inj (he t)).1)
    ((code l).injective (funext fun t => (Prod.mk.inj (he t)).2))

/-- Crossing distinct orientations forces equality of the letters somewhere.
This excludes the crossed edge even from every other matching. -/
theorem crossed (j : Index (Nat.clog 2 l)) {i i' : Fin l} (h : i ≠ i')
    (j' : Index (Nat.clog 2 l)) (a : Fin l) :
    (left j i, right j i') ≠ (left j' a, right j' a) := by
  intro he
  obtain ⟨hx, hy⟩ := Prod.mk.inj he
  apply h
  apply (code l).injective
  funext t
  have hne : left j i t ≠ right j i' t := by
    rw [hx, hy]
    exact opposite _ _
  unfold left right at hne
  cases h₁ : code l i t <;> cases h₂ : code l i' t <;> simp [h₁, h₂] at hne ⊢

end Endpoints

/-- Every fixed power of the side length eventually lies at most `2 ^ l`. -/
private theorem eventually_point_card_pow_le (a : ℕ) :
    ∀ᶠ l : ℕ in atTop, card (Point (Nat.clog 2 l)) ^ a ≤ 2 ^ l := by
  filter_upwards [Nat.eventually_mul_pow_clog_le a 2 Nat.one_lt_two,
    eventually_gt_atTop (2 ^ 2 : ℕ)] with l hpow hl
  let k := Nat.clog 2 l
  have hk : 3 ≤ k := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hl
  rw [point_card]
  calc
    ((2 * k) ^ k) ^ a ≤ ((2 ^ k) ^ k) ^ a :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.two_mul_lt_two_pow hk).le _) _
    _ = 2 ^ (a * k ^ 2) := by
      rw [← pow_mul, ← pow_mul, sq]
      congr 1
      ac_rfl
    _ ≤ 2 ^ l := Nat.pow_le_pow_right Nat.one_lt_two.le hpow

/-- For logarithmic block lengths, even the seventh power of the side length fits. -/
private theorem side_fits {m d : ℕ} (hm : 3 ≤ m) (hd : 0 < d)
    (l : ℕ) (he : l = d * (Nat.log 2 (m.choose 2) + 1))
    (hside : card (Point (Nat.clog 2 l)) ^ (14 * d) ≤ 2 ^ l) :
    card (Point (Nat.clog 2 l)) ^ 7 ≤ m := by
  have hn : m.choose 2 ≠ 0 := (Nat.choose_pos (by omega : 2 ≤ m)).ne'
  have hpow : 2 ^ (Nat.log 2 (m.choose 2) + 1) ≤ m ^ 2 := by
    rw [pow_succ, Nat.mul_comm]
    exact (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn)).trans
      (ForMathlib.Nat.two_mul_choose_two_le m)
  apply (Nat.pow_le_pow_iff_left (by omega : 2 * d ≠ 0)).mp
  calc
    (card (Point (Nat.clog 2 l)) ^ 7) ^ (2 * d)
        = card (Point (Nat.clog 2 l)) ^ (14 * d) := by
          rw [← pow_mul, ← Nat.mul_assoc 7 2 d]
    _ ≤ 2 ^ l := hside
    _ = (2 ^ (Nat.log 2 (m.choose 2) + 1)) ^ d := by rw [he, Nat.pow_mul']
    _ ≤ (m ^ 2) ^ d := Nat.pow_le_pow_left hpow d
    _ = m ^ (2 * d) := (pow_mul _ _ _).symm

private theorem side_bounds {l : ℕ} (hl : 1 < l) :
    l ≤ card (Point (Nat.clog 2 l)) ∧
    card (Index (Nat.clog 2 l)) ≤ card (Point (Nat.clog 2 l)) ^ 2 := by
  constructor
  · have hk := Nat.clog_pos (by decide : 1 < 2) hl
    rw [point_card]
    exact (Nat.le_pow_clog (by decide : 1 < 2) l).trans (Nat.pow_le_pow_left (by omega) _)
  · have h := card_le_of_injective _ (edge_injective (l := l))
    rw [card_prod, card_prod, card_fin] at h
    rw [sq]
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < l)).trans h

private theorem control_bounds {m M J l C : ℕ}
    (hM : 64 ≤ M) (hfit : M ^ 7 ≤ m) (hJ : J ≤ M ^ 2) (hl : l ≤ M) (hC : C ≤ M) :
    12 * M ≤ m ∧
    2 * l + (l + 1) ^ 3 * C + 2 * M + 1 ≤ m / 2 ∧
    J * ((l + 1) ^ 3 * C + 2 * M + 1) ≤ m / 4 := by
  have h1 : M ≤ M ^ 4 := Nat.le_self_pow (by decide) _
  have h2 : M ^ 4 ≤ M ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : 64 * M ^ 6 ≤ m := by
    calc
      64 * M ^ 6 ≤ M * M ^ 6 := Nat.mul_le_mul_right _ hM
      _ = M ^ 7 := (pow_succ' _ 6).symm
      _ ≤ m := hfit
  have hp : (l + 1) ^ 3 * C ≤ 8 * M ^ 4 := by
    calc
      _ ≤ (2 * M) ^ 3 * M := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hC
      _ = 8 * M ^ 4 := by ring
  refine ⟨by omega, by omega, ?_⟩
  calc
    _ ≤ M ^ 2 * (11 * M ^ 4) := Nat.mul_le_mul hJ (by omega)
    _ = 11 * M ^ 6 := by ring
    _ ≤ m / 4 := by omega

private theorem group_count {m M : ℕ} (hM : 0 < M) (hm : 12 * M ≤ m) :
    ∃ a : ℕ, 0 < a ∧ 3 * a * M ≤ m / 4 ∧ m ≤ 24 * a * M := by
  let a := m / (12 * M)
  have ha : 0 < a := Nat.div_pos hm (by omega)
  refine ⟨a, ha, ?_, ?_⟩
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    calc
      3 * a * M * 4 = a * (12 * M) := by ring
      _ ≤ m := Nat.div_mul_le_self _ _
  · calc
      m ≤ 12 * M * (a + 1) := (Nat.lt_mul_div_succ m (by omega : 0 < 12 * M)).le
      _ ≤ 12 * M * (2 * a) := Nat.mul_le_mul_left _ (by omega)
      _ = 24 * a * M := by ring

private theorem block_count {m M J a l d : ℕ} (hm : m ≤ 24 * a * M)
    (hl : l = d * (Nat.log 2 (m.choose 2) + 1)) (hden : M ^ 2 ≤ 4 * l * J) :
    m.choose 2 ≤ 2304 * d * (Nat.log 2 (m.choose 2) + 1) * (a * a * J) := by
  calc
    m.choose 2 ≤ m ^ 2 := by
      have := ForMathlib.Nat.two_mul_choose_two_le m
      omega
    _ ≤ (24 * a * M) ^ 2 := Nat.pow_le_pow_left hm _
    _ = (24 * a) ^ 2 * M ^ 2 := mul_pow _ _ _
    _ ≤ (24 * a) ^ 2 * (4 * l * J) := Nat.mul_le_mul_left _ hden
    _ = 2304 * d * (Nat.log 2 (m.choose 2) + 1) * (a * a * J) := by
      rw [hl]
      ring

/-- At every sufficiently large vertex count, the graph has space for both the
clique threshold and the vertex budget, with at least order `N / log N` blocks. -/
theorem parameters (d C : ℕ) (hd : 0 < d) :
    ∃ K : ℕ, ∀ᶠ m : ℕ in atTop,
      let N := m.choose 2
      let l := d * (Nat.log 2 N + 1)
      let M := card (Point (Nat.clog 2 l))
      let J := card (Index (Nat.clog 2 l))
      ∃ a : ℕ, 1 < l ∧ 0 < a ∧
        2 * l + (l + 1) ^ 3 * C + 2 * M + 1 ≤ m / 2 ∧
        3 * a * M + J * ((l + 1) ^ 3 * C + 2 * M + 1) ≤ m / 2 ∧
        N ≤ K * (Nat.log 2 N + 1) * (a * a * J) := by
  refine ⟨2304 * d, ?_⟩
  obtain ⟨L, hL⟩ := eventually_atTop.mp (eventually_point_card_pow_le (14 * d))
  let t := 64 + C + L
  apply eventually_atTop.mpr
  refine ⟨3 + 2 ^ t, ?_⟩
  intro m hm
  let N := m.choose 2
  let l := d * (Nat.log 2 N + 1)
  let M := card (Point (Nat.clog 2 l))
  have hm' : 3 ≤ m := (Nat.le_add_right _ _).trans hm
  have ht : t ≤ Nat.log 2 N :=
    Nat.le_log_of_pow_le (by decide) ((show 2 ^ t ≤ m by omega).trans
      (ForMathlib.Nat.le_choose_of_pos_of_lt (by decide : 0 < 2) hm'))
  have hlt : t < l := lt_of_lt_of_le (Nat.lt_succ_of_le ht) (Nat.le_mul_of_pos_left _ hd)
  have h64 : 64 + C ≤ l := (Nat.le_add_right _ _).trans hlt.le
  have hl : 1 < l := by omega
  have hlarge : L ≤ l := (Nat.le_add_left _ _).trans hlt.le
  obtain ⟨hMl, hJ⟩ := side_bounds hl
  have hM : 64 ≤ M := by omega
  have hC : C ≤ M := by omega
  have hfit := side_fits hm' hd l rfl (hL l hlarge)
  obtain ⟨hsize, hT, hCtrl⟩ := control_bounds hM hfit hJ hMl hC
  obtain ⟨a, ha, hdata, hgroups⟩ := group_count (by omega : 0 < M) hsize
  refine ⟨a, hl, ha, hT, ?_, block_count hgroups (d := d) rfl (density (Nat.zero_lt_of_lt hl))⟩
  exact (Nat.add_le_add hdata hCtrl).trans (by omega)

end Cslib.Circuits.Boolean.Signed.CliqueMatchings
