/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith

/-!
# Missing sums after bounded-degree deletions

## Main results

* `Cslib.matching_sumset_cube` bounds the number `d` of missing sums after deleting
  a partial matching from `A × B` in any finite abelian group. If the two sizes
  add to more than the group order, then `d ^ 3 ≤ 24576 * min #A #B`.
* `Cslib.haar_degree_cube` allows arbitrary maximum degree `r` on both sides.
  With the same strict size inequality, either `d ≤ 2 * r` or
  `d ^ 3 ≤ 3145728 * r ^ 2 * min #A #B`. No exponent restriction is needed.
* `Cslib.haar_degree_bound` gives a logarithmic estimate when a fixed positive
  integer `q` annihilates the group. For labels `D` whose pairs use each row
  and column at most `r` times, we prove
  `#D ≤ 16 * q * r * (Nat.log 2 (2 * min #A #B) + 2)` under the same size condition.
  Take for `D` the sums missing after deleting any relation of maximum degree `r`.
* `Cslib.haar_represented_degree_cube` includes equality in the size condition
  when `D ⊆ A + B`. Thus it counts the sums lost through deletion. With `d = #D`,
  either `d ≤ 2 * r` or `d ^ 3 ≤ 3221225472 * r ^ 2 * min #A #B`.
* `Cslib.haar_represented_degree_bound` extends the logarithmic estimate to equality
  when `D ⊆ A + B` and also gives the bound
  `#D ≤ 128 * q * r * (Nat.log 2 (2 * min #A #B / r) + 2)`.
  This version saves a logarithmic factor when the smaller side is comparable
  to the deletion degree.
* `Cslib.haar_stability` proves stability below the size threshold for
  bounded exponent. After removing few labels, a maximum independent set
  contains all but a bounded number of the selected vertices. The labels need
  not be represented. The vertex bound depends only on the exponent and deficit.

These are original results. Lev's Theorem 3 [Lev2000] and Grynkiewicz–Wang's
Theorem 3.2 [GrynkiewiczWang2026] give square-root estimates for matchings.
Duan–Ouyang–Wang [DuanOuyangWang2026, Theorem 1.1(i)] give a cube-root bound
in prime order, allowing bounded degrees and equality in the size condition.
The first three results here use strict excess. At equality,
taking both sets to be the same index-two subgroup can leave half the group uncovered.

## Stability below half

Choose a coset carrying most labels by minimizing a binary scale. In each pair
of opposite blocks pick a least-represented label z. For the smaller slice X,
an increase of its indicator from y to y + (t - z) is covered by a common
boundary (both y and z - y unselected) or a representation of t. Greedily
adjoin shifts of small representation count until the subgroup is large.

After i steps, average the indicator f, the boundary b and the accumulated
errors w along the chosen cyclic directions. A one-sided version of the
product isoperimetric argument gives f(1-f) ≤ q ((R + i/R)b + w) pointwise.
The common boundary therefore costs only order R for R² steps. The errors pay
linearly, but their total is small by the choice of the shifts. Periodicity
forces the average of f(1-f) to be large relative to the density of X. Bound
the minority in each block by its deficit times R and round to the larger side.

## Matching estimate

Call missing sums labels. All pairs carrying these labels form a matching.
Lev's rectangle argument implies the nonzero ordered differences of labels
are distinct. As in the prime-order approach of Duan–Ouyang–Wang, Section 2,
we study shifts that move few points out of the first set. At least half the
labels have few representations, so their differences give quadratically many
such shifts.

The new step handles subgroups. Group shifts into nested balls by how many
points they move out. Every three successive layers contain a translate of
the differences unless a gap occurs. A gap makes the ball invariant under
all the differences. Its stabilizer then contains the differences and consists
of shifts moving out at most a sixty-fourth of the first set.

Pass to two cosets of this stabilizer whose slices still have combined size
greater than the subgroup order. Averaging the loss over the subgroup makes
the first slice small or nearly full. In the latter case the matching makes
the other slice small. Thus the smaller side drops by a factor of at least 16
while at least half the labels survive, enough for induction with exponent three.

## Bounded-degree cube-root estimate

The matching argument uses distinct differences. To dispense with this, apply
the light and heavy difference method of [DuanOuyangWang2026, Section 2] to the
half of the labels with few representations. A shift shared by many pairs of
labels has very small loss on average, by counting pairs of edges at a column.
Either there are many distinct shifts or a single label has many neighbours
at this finer scale. Pack the former shifts or the differences of the latter
neighbours into successive layers. A gap at either scale gives a subgroup.
In the finer case we may retain only a quarter of the labels, so we arrange
for the smaller side to shrink by a factor of at least 64. This replaces the
prime-order growth step and permits induction inside arbitrary subgroups.

## Critical size

At equality the paired coset slices can all have sizes summing to the subgroup
order. Choose nonempty slices using a representation of one label. Some other
labels may have no representation in these slices. They lie in a single coset
of the period group of the first slice. This group has order at most the size
of the smaller slice, and at most half the ambient subgroup order.

Before slicing, minimize the order of a subgroup carrying a violating set of
labels, measuring their cubed count against the minimum of the first side
size and 32768 times the subgroup order. Passing to the period group at least
halves this minimum since the smaller slice has size at most a 65536th of
the original first side. Minimality therefore forces at least an eighth of
the labels to remain represented. Their cubed count still violates the bound
on the smaller slice, giving the induction step.

## Logarithmic estimate

Choose a label `z` with fewest representations. The sum over labels `x` of the
losses of the shifts `x - z` is at most twice the total representation count.
The proof uses no distinct-differences hypothesis. Instead it inducts on a
binary size bound. Restriction to cosets bounds how many labels can lie in
a small coset. The induction keeps the original sets fixed. Lift each smaller
coset back to the original group before applying the induction hypothesis.
This allows fresh slices at every stage. The minimizing label may have zero
representations locally, since only an upper bound on its count is needed.

Repeatedly adjoin a cheapest shift outside the subgroup,
charging each increase of its cost to all labels still outside. The exponent
bound controls the loss of arbitrary multiples of each generator. Too many
labels would therefore give a subgroup of small-loss shifts larger than either
the proper-subgroup bound or the bound from counting shifts.

To start the doubling argument at order `r`, take a set `S` of at least `r`
labels whose differences have small loss. Starting with the trivial subgroup
`H`, track the size of `H + S`. If a sum of two differences escapes
`H + (S - S)`, adjoining it doubles the tracked size since the new translate
is disjoint. Otherwise all differences stabilize `H + (S - S)`, giving a
subgroup of order at least `#S`. Loss control rules out too many doublings.
This gives the initial subgroup needed to replace the smaller side size in
the logarithm by its ratio to the degree bound.

## References

* [V. F. Lev, *Restricted Set Addition in Groups, II. A Generalization of the Erdős–Heilbronn
  Conjecture*, Electron. J. Combin. 7 (2000), R4][Lev2000]
* [D. J. Grynkiewicz and R. Wang, *Pollard's theorem in general abelian groups*,
  arXiv:2601.17922 (2026)][GrynkiewiczWang2026]
* [B. Duan, M. Ouyang, and Z. Wang, *Restricted Sumsets with Bounded-Degree Relations Near the
  Critical Line*, preprint (2026)][DuanOuyangWang2026]
-/

open Finset
open scoped Pointwise

namespace Cslib.MissingSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

-- Pairs with sums in D use each row at most once. Swap A and B for columns.
private def Rows (A B D : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ B, a + b ∈ D → a + c ∈ D → b = c

private def reps (A B : Finset G) (z : G) := #{x ∈ A | z - x ∈ B}

private def loss (A : Finset G) (g : G) := #{x ∈ A | x + g ∉ A}

private def Deg (A B D : Finset G) (r : ℕ) : Prop :=
  ∀ a ∈ A, #{b ∈ B | a + b ∈ D} ≤ r

private theorem holes_bound (A B : Finset G) (i : G) :
    #{y ∈ Bᶜ | i - y ∉ A} + #A + #B ≤ Fintype.card G + reps A B i := by
  have hle : #{a ∈ A | i - a ∉ B} ≤ #{y ∈ Bᶜ | i - y ∈ A} := by
    refine card_le_card_of_injOn (fun a => i - a) ?_ (fun _ _ _ _ e => sub_right_inj.mp e)
    intro a ha
    obtain ⟨ha, hb⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_compl.mpr hb, by rwa [sub_sub_cancel]⟩
  have h₁ := card_filter_add_card_filter_not (s := A) (fun a => i - a ∈ B)
  have h₂ := card_filter_add_card_filter_not (s := Bᶜ) (fun y => i - y ∈ A)
  rw [card_compl] at h₂
  have := card_le_univ B
  unfold reps
  omega

private theorem holes_lt (A B : Finset G) (h : Fintype.card G < #A + #B) (i : G) :
    #{y ∈ Bᶜ | i - y ∉ A} < reps A B i := by
  have := holes_bound A B i
  omega

-- Lev (2000), proof of Theorem 3, p. 8. A rectangle would inject the representations
-- of each diagonal label into the holes of the opposite label.
omit [DecidableEq G] in
private theorem sidon (A B D : Finset G) (h : Fintype.card G < #A + #B)
    (hab : Rows A B D) (hba : Rows B A D) {i j k l : G} (hi : i ∈ D) (hj : j ∈ D)
    (hk : k ∈ D) (hl : l ∈ D) (hne : i ≠ j) (he : i - j = k - l) : i = k := by
  classical
  have step {x y z w : G} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
      (hxy : x ≠ y) (hxz : x ≠ z) (eq : x + w = z + y) : reps A B x < reps A B w := by
    refine lt_of_le_of_lt ?_ (holes_lt A B h w)
    refine card_le_card_of_injOn (fun a => y - a) ?_ (fun _ _ _ _ e => sub_right_inj.mp e)
    intro a ha
    obtain ⟨ha, hb⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_compl.mpr fun hc => hxy (sub_left_inj.mp
      (hab a ha _ hb _ hc (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel]))), ?_⟩
    intro hc
    have e : x - a + (w - (y - a)) = z := by
      rw [sub_sub_eq_add_sub, ← add_sub_assoc, sub_add_eq_add_sub, ← add_assoc,
        add_sub_cancel_right, eq, add_sub_cancel_right]
    have heq := hba _ hb a ha _ hc (by rwa [sub_add_cancel]) (by rwa [e])
    rw [← heq, sub_add_cancel] at e
    exact hxz e
  by_contra hik
  have eq := sub_eq_sub_iff_add_eq_add.mp he
  have hlj : l ≠ j := fun hlj => hik (sub_left_inj.mp (by rwa [hlj] at he))
  have hlk : l ≠ k := fun hlk => hne (sub_eq_zero.mp (by rw [he, hlk, sub_self]))
  exact lt_asymm (step hi hj hk hne hik eq) (step hl hj hk hlj hlk (by rwa [add_comm l]))

-- A shift loses only representations on the departing rows or holes at the other label.
private theorem loss_split (A B : Finset G) (h : Fintype.card G ≤ #A + #B) (z t : G) :
    loss A t ≤ reps {a ∈ A | a + t ∉ A} B z + reps A B (z + t) := by
  let L := {a ∈ A | a + t ∉ A}
  have h₂ : #{a ∈ L | z - a ∉ B} ≤ #{y ∈ Bᶜ | z + t - y ∉ A} := by
    refine card_le_card_of_injOn (fun a => z - a) ?_ (fun _ _ _ _ e => sub_right_inj.mp e)
    intro a ha
    obtain ⟨ha, hy⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_compl.mpr hy, by
      rw [sub_sub_eq_add_sub, add_comm z t, add_right_comm, add_sub_cancel_right, add_comm]
      exact (mem_filter.mp ha).2⟩
  have := holes_bound A B (z + t)
  have := card_filter_add_card_filter_not (s := L) (fun a => z - a ∈ B)
  change #L ≤ #{a ∈ L | z - a ∈ B} + reps A B (z + t)
  omega

private theorem shift_loss (A B : Finset G) (h : Fintype.card G ≤ #A + #B) (i j : G) :
    loss A (i - j) ≤ reps A B i + reps A B j := by
  have hs := loss_split A B h j (i - j)
  rw [add_sub_cancel, add_comm] at hs
  exact hs.trans (Nat.add_le_add_left (card_le_card (filter_subset_filter _ (filter_subset _ _))) _)

omit [Fintype G] in
private theorem rows_iff_degree {A B S : Finset G} : Rows A B S ↔ Deg A B S 1 := by
  constructor
  · intro h a ha
    refine card_le_one.mpr fun b hb c hc => ?_
    exact h a ha b (mem_filter.mp hb).1 c (mem_filter.mp hc).1
      (mem_filter.mp hb).2 (mem_filter.mp hc).2
  · intro h a ha b hb c hc h₁ h₂
    exact card_le_one.mp (h a ha) _ (mem_filter.mpr ⟨hb, h₁⟩) _ (mem_filter.mpr ⟨hc, h₂⟩)

omit [Fintype G] in
private theorem row_count (A B D : Finset G) (r : ℕ) (hab : Deg A B D r)
    (a : G) (ha : a ∈ A) : #{z ∈ D | z - a ∈ B} ≤ r := by
  refine le_trans ?_ (hab a ha)
  refine card_le_card_of_injOn (fun z => z - a) ?_ (fun _ _ _ _ e => sub_left_inj.mp e)
  intro z hz
  exact mem_filter.mpr ⟨(mem_filter.mp hz).2, by rw [add_sub_cancel]; exact (mem_filter.mp hz).1⟩

omit [Fintype G] in
private theorem total_reps (A B D : Finset G) (r : ℕ) (hab : Deg A B D r) :
    ∑ z ∈ D, reps A B z ≤ r * #A := by
  simp only [reps, card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun a ha => by rw [← card_filter]; exact row_count A B D r hab a ha

private theorem many_small_shifts (A B D : Finset G) (r : ℕ) (hr : 0 < r) (ha : 0 < #A)
    (h : Fintype.card G ≤ #A + #B) (hab : Deg A B D r) :
    ∃ S ⊆ D, #D ≤ 2 * #S ∧ ∀ i ∈ S, ∀ j ∈ S, #D * loss A (i - j) ≤ 4 * (r * #A) := by
  have ht := total_reps A B D r hab
  let S := {z ∈ D | #D * reps A B z ≤ 2 * (r * #A)}
  refine ⟨S, filter_subset _ _, ?_, ?_⟩
  · have hs := (D \ S).card_nsmul_le_sum (fun z => #D * reps A B z) (2 * (r * #A)) (by
      intro z hz
      obtain ⟨hz, hn⟩ := mem_sdiff.mp hz
      exact le_of_not_ge fun he => hn (mem_filter.mpr ⟨hz, he⟩))
    rw [smul_eq_mul, ← mul_assoc, ← mul_sum] at hs
    have hb := hs.trans (Nat.mul_le_mul_left _ ((sum_le_sum_of_subset sdiff_subset).trans ht))
    have := card_sdiff_add_card_eq_card (show S ⊆ D from filter_subset _ _)
    have := Nat.le_of_mul_le_mul_right hb (Nat.mul_pos hr ha)
    omega
  · intro i hi j hj
    have he := Nat.mul_le_mul_left #D (shift_loss A B h i j)
    rw [mul_add] at he
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega

omit [Fintype G] in
private theorem loss_add (A : Finset G) (g k : G) :
    loss A (g + k) ≤ loss A g + loss A k := by
  let L := {x ∈ A | x + (g + k) ∉ A}
  have h : #{x ∈ L | x + g ∈ A} ≤ loss A k := by
    refine card_le_card_of_injOn (· + g) (fun x hx => ?_) (add_left_injective g).injOn
    obtain ⟨hy, ha⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ha, by rw [add_assoc]; exact (mem_filter.mp hy).2⟩
  have h' : #{x ∈ L | x + g ∉ A} ≤ loss A g :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  change #L ≤ _
  finset_card

private theorem loss_total (A : Finset G) :
    ∑ g, loss A g = #A * (Fintype.card G - #A) := by
  have h (x : G) : (∑ g : G, if x + g ∉ A then 1 else 0 : ℕ) = Fintype.card G - #A := by
    refine (Equiv.sum_comp (Equiv.addLeft x) (fun y => if y ∉ A then (1 : ℕ) else 0)).trans ?_
    rw [← sum_filter, filter_notMem_eq_sdiff, sum_const, card_sdiff_of_subset (subset_univ A),
      card_univ, smul_eq_mul, mul_one]
  have e (g : G) : loss A g = ∑ x ∈ A, if x + g ∉ A then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, loss]
  simp only [e]
  rw [sum_comm]
  exact sum_const_nat fun x _ => h x

private theorem small_side (X : Finset G) (m c : ℕ) (hl : ∀ g, 2 * c * loss X g ≤ m) :
    c * min #X (Fintype.card G - #X) ≤ m := by
  have hs := sum_le_sum (s := univ) fun g _ => hl g
  rw [← mul_sum, loss_total, sum_const, card_univ, smul_eq_mul] at hs
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := G))
  refine le_trans ?_ hs
  have he := Nat.add_sub_of_le (card_le_univ X)
  generalize Fintype.card G - #X = b at *
  have h₁ := Nat.mul_le_mul_left b (min_le_left #X b)
  have h₂ := Nat.mul_le_mul_left #X (min_le_right #X b)
  rw [← he]
  nlinarith only [Nat.mul_le_mul_left c h₁, Nat.mul_le_mul_left c h₂]

omit [Fintype G] in
private theorem few_shifts [Finite G] (A U : Finset G) (ha : 0 < #A)
    (hu : ∀ g ∈ U, 2 * loss A g ≤ #A) : #U ≤ 2 * #A := by
  let _ := Fintype.ofFinite G
  have h := sum_le_sum (s := U) fun g hg => hu g hg
  rw [← mul_sum, sum_const, smul_eq_mul] at h
  have hb := sum_le_sum (s := univ \ U) fun g _ =>
    (show loss A g ≤ #A from card_filter_le _ _)
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ U), card_univ] at hb
  have ht := sum_sdiff (subset_univ U) (f := loss A)
  rw [loss_total] at ht
  apply Nat.le_of_mul_le_mul_right _ ha
  rw [Nat.sub_mul] at hb
  rw [Nat.mul_sub] at ht
  have := Nat.mul_le_mul_right #A (card_le_univ U)
  rw [mul_comm (Fintype.card G) #A] at this hb
  rw [mul_assoc]
  omega

private def ball (A : Finset G) (d i : ℕ) : Finset G :=
  {x : G | d * loss A x ≤ i * (4 * #A)}

-- Translate all nonzero differences into the annulus using a shift in its middle layer.
private theorem grow (A S : Finset G) (d i : ℕ)
    (hs : ∀ x ∈ S, ∀ y ∈ S, d * loss A (x - y) ≤ 4 * #A)
    (h : ∃ g ∈ ball A d (i + 2), g ∉ ball A d (i + 1)) :
    #(ball A d i) + #(S.offDiag.image (fun p => p.1 - p.2)) ≤ #(ball A d (i + 3)) := by
  obtain ⟨g, hg, hn⟩ := h
  simp only [ball, mem_filter, mem_univ, true_and, add_mul] at hg hn
  have hsub : ball A d i ⊆ ball A d (i + 3) := by
    simp only [ball, subset_iff, mem_filter, mem_univ, true_and, add_mul]
    omega
  refine le_trans ?_ (le_of_eq ((add_comm _ _).trans (card_sdiff_add_card_eq_card hsub)))
  refine Nat.add_le_add_left (card_le_card_of_injOn (g + ·) ?_ (add_right_injective g).injOn) _
  rintro _ hx
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hx
  obtain ⟨hx, hy, _⟩ := mem_offDiag.mp hxy
  have f := Nat.mul_le_mul_left d (loss_add A g (x - y))
  have b := Nat.mul_le_mul_left d (loss_add A (g + (x - y)) (y - x))
  rw [mul_add] at f
  rw [add_assoc, sub_add_sub_cancel, sub_self, add_zero, mul_add] at b
  have := hs x hx y hy
  have := hs y hy x hx
  simp only [mem_coe, mem_sdiff, ball, mem_filter, mem_univ, true_and, add_mul]
  omega

private theorem periods_of_gap (A S : Finset G) (d i : ℕ)
    (hs : ∀ x ∈ S, ∀ y ∈ S, d * loss A (x - y) ≤ 4 * #A)
    (h : ball A d (i + 2) ⊆ ball A d (i + 1)) :
    ∀ x ∈ S, ∀ y ∈ S, x - y ∈ AddAction.stabilizer G (ball A d (i + 1)) := by
  have step (x) (hx : x ∈ S) (y) (hy : y ∈ S) (g) (hg : g ∈ ball A d (i + 1)) :
      g + (x - y) ∈ ball A d (i + 1) := by
    apply h
    have f := Nat.mul_le_mul_left d (loss_add A g (x - y))
    rw [mul_add] at f
    have := hs x hx y hy
    simp only [ball, mem_filter, mem_univ, true_and, add_mul] at hg ⊢
    omega
  intro x hx y hy
  refine AddAction.mem_stabilizer_finset'.mpr fun g hg => ?_
  change x - y + g ∈ _
  rw [add_comm (x - y) g]
  exact step x hx y hy g hg

-- Until a gap appears, each three successive layers pack another copy of the differences.
private theorem find_gap (A S : Finset G) (d n : ℕ)
    (hs : ∀ x ∈ S, ∀ y ∈ S, d * loss A (x - y) ≤ 4 * #A)
    (hbig : 2 * #A < n * #(S.offDiag.image (fun p => p.1 - p.2)))
    (ha : 0 < #A) (hd : 768 * n ≤ d) :
    ∃ i, i + 1 ≤ 3 * n ∧ ball A d (i + 2) ⊆ ball A d (i + 1) := by
  by_contra! hn
  have hsteps (k : ℕ) (hk : k ≤ n) :
      k * #(S.offDiag.image (fun p => p.1 - p.2)) ≤ #(ball A d (3 * k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := grow A S d (3 * k) hs (not_subset.mp (hn _ (by omega)))
      rw [Nat.succ_mul, Nat.mul_succ]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans h
  refine hbig.not_ge ((hsteps n le_rfl).trans (few_shifts A _ ha ?_))
  intro g hg
  have he := (mem_filter.mp hg).2
  have hp : n ≠ 0 := by intro e; simp [e] at hbig
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
  have hl := Nat.mul_le_mul_right #A hd
  rw [mul_left_comm d]
  nlinarith only [he, hl]

private theorem many_differences (A B D S : Finset G)
    (h : Fintype.card G < #A + #B) (hab : Rows A B D) (hba : Rows B A D)
    (hs : S ⊆ D) (hl : #D ≤ 2 * #S) (hd : 4 ≤ #D) :
    #D * #D ≤ 8 * #(S.offDiag.image (fun p => p.1 - p.2)) := by
  have hi : Set.InjOn (fun p : G × G => p.1 - p.2) ↑S.offDiag := by
    rintro ⟨i, j⟩ hp ⟨k, l⟩ hq he
    obtain ⟨hi, hj, hne⟩ := mem_offDiag.mp hp
    obtain ⟨hk, hl', _⟩ := mem_offDiag.mp hq
    have e : i = k := sidon A B D h hab hba (hs hi) (hs hj) (hs hk) (hs hl') hne he
    change i - j = k - l at he
    subst k
    exact Prod.ext rfl (sub_right_inj.mp he)
  rw [card_image_of_injOn hi, offDiag_card]
  have h₁ := Nat.mul_le_mul hl hl
  have h₂ := Nat.mul_le_mul_right #S (show 2 ≤ #S by omega)
  have hsub := Nat.sub_add_cancel (show #S ≤ #S * #S by omega)
  nlinarith only [h₁, h₂, hsub]

section
variable (H : AddSubgroup G) [Fintype H]

private def slice (A : Finset G) (x : G) : Finset H := {u : H | x + (u : G) ∈ A}

private theorem sum_slice (A : Finset G) :
    ∑ x : G, #(slice H A x) = Fintype.card H * #A := by
  have eq (x : G) : #(slice H A x) = ∑ u : H, if x + (u : G) ∈ A then 1 else 0 := by
    simp [slice]
  simp only [eq]
  rw [sum_comm]
  have h (u : H) : (∑ x : G, if x + (u : G) ∈ A then 1 else 0 : ℕ) = #A :=
    (Equiv.sum_comp (Equiv.addRight (u : G)) (fun x => if x ∈ A then (1 : ℕ) else 0)).trans
      (by simp)
  simp [h]

private theorem sum_pair (A B : Finset G) (s : G) :
    ∑ x : G, (#(slice H A x) + #(slice H B (s - x))) = Fintype.card H * (#A + #B) := by
  have hb : ∑ x : G, #(slice H B (s - x)) = Fintype.card H * #B :=
    (Equiv.sum_comp (Equiv.subLeft s) (fun x => #(slice H B x))).trans (sum_slice H B)
  rw [sum_add_distrib, sum_slice, hb, mul_add]

omit [Fintype G] in
private theorem slice_card_le (A : Finset G) (x : G) : #(slice H A x) ≤ #A :=
  card_le_card_of_injOn (fun u : H => x + (u : G)) (fun _ hu => (mem_filter.mp hu).2)
    (fun _ _ _ _ e => Subtype.ext (add_left_cancel e))

omit [Fintype G] in
private theorem slice_degree (A B S : Finset G) {r : ℕ} (h : Deg A B S r) (x y : G) :
    Deg (slice H A x) (slice H B y) (slice H S (x + y)) r := by
  intro u hu
  refine le_trans ?_ (h (x + (u : G)) (mem_filter.mp hu).2)
  refine card_le_card_of_injOn (fun v : H => y + (v : G)) ?_
    (fun _ _ _ _ he => Subtype.ext (add_left_cancel he))
  intro v hv
  obtain ⟨hv, hs⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨(mem_filter.mp hv).2, ?_⟩
  rw [add_add_add_comm]
  exact (mem_filter.mp hs).2

end

omit [Fintype G] in
private theorem slice_card (H : AddSubgroup G) [Fintype H] (S : Finset G) (s : G)
    (hd : ∀ i ∈ S, i - s ∈ H) : #(slice H S s) = #S := by
  refine card_bij' (fun u _ => s + (u : G)) (fun i hi => ⟨i - s, hd i hi⟩)
    (fun _ hu => (mem_filter.mp hu).2) ?_ ?_ ?_
  · exact fun _ hi => mem_filter.mpr ⟨mem_univ _, by simpa using hi⟩
  · exact fun u _ => Subtype.ext (add_sub_cancel_left s (u : G))
  · exact fun i _ => add_sub_cancel _ _

-- A paired slice retains strict excess when present. At equality a representation
-- of the chosen label ensures that both selected slices can be taken nonempty.
private theorem good_slices (A B S : Finset G) (r e : ℕ)
    (h : Fintype.card G + e ≤ #A + #B) (hab : Deg A B S r) (hba : Deg B A S r)
    (H : AddSubgroup G) [Fintype H] (s : G) (hd : ∀ i ∈ S, i - s ∈ H)
    (he : e ≤ 1) (hp : e = 0 → ∃ a ∈ A, ∃ b ∈ B, a + b = s) :
    ∃ x : G, Fintype.card H + e ≤ #(slice H A x) + #(slice H B (s - x)) ∧
      0 < #(slice H A x) ∧ 0 < #(slice H B (s - x)) ∧
      Deg (slice H A x) (slice H B (s - x)) (slice H S s) r ∧
      Deg (slice H B (s - x)) (slice H A x) (slice H S s) r ∧ #(slice H S s) = #S := by
  have hex : ∃ x : G, Fintype.card H + e ≤ #(slice H A x) + #(slice H B (s - x)) ∧
      0 < #(slice H A x) ∧ 0 < #(slice H B (s - x)) := by
    by_cases ht : ∃ x : G, Fintype.card H < #(slice H A x) + #(slice H B (s - x))
    · obtain ⟨x, hx⟩ := ht
      have := card_le_univ (slice H A x)
      have := card_le_univ (slice H B (s - x))
      exact ⟨x, by omega, by omega, by omega⟩
    push Not at ht
    have hsum := sum_pair H A B s
    have hc : (∑ _ : G, Fintype.card H) = Fintype.card H * Fintype.card G := by
      rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    have hle := sum_le_sum (s := univ) fun x _ => ht x
    rw [hsum, hc] at hle
    have heq : e = 0 := by
      have := Nat.le_of_mul_le_mul_left hle Fintype.card_pos
      omega
    obtain ⟨a, ha, b, hb', rfl⟩ := hp heq
    refine ⟨a, ?_, card_pos.mpr ⟨0, by simpa [slice]⟩, card_pos.mpr ⟨0, by simpa [slice]⟩⟩
    rw [heq, add_zero]
    by_contra! hh
    have hu := sum_lt_sum (s := univ) (fun x _ => ht x) ⟨a, mem_univ _, hh⟩
    rw [hsum, hc] at hu
    exact hu.not_ge (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨x, hx, ha, hb⟩ := hex
  have h₁ := slice_degree H A B S hab x (s - x)
  have h₂ := slice_degree H B A S hba (s - x) x
  rw [add_sub_cancel] at h₁
  rw [sub_add_cancel] at h₂
  exact ⟨x, hx, ha, hb, h₁, h₂, slice_card H S s hd⟩

omit [Fintype G] in
private theorem deg_subset {A B S D : Finset G} {r : ℕ} (hab : Deg A B D r) (hs : S ⊆ D) :
    Deg A B S r := fun a ha =>
  (card_le_card (show {b ∈ B | a + b ∈ S} ⊆ {b ∈ B | a + b ∈ D} from
    fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, hs (mem_filter.mp hx).2⟩)).trans (hab a ha)

-- At least half the labels miss each column. Count these misses by label.
private theorem columns_bound (X Y T : Finset G) (r : ℕ) (h : Deg Y X T r)
    (ht : 2 * r ≤ #T) (hp : 0 < #T) : #Y ≤ 2 * (Fintype.card G - #X) := by
  have hh := sum_le_sum (s := T) fun z _ => holes_bound Y X z
  have hl := total_reps Y X T r h
  have hn := Nat.mul_le_mul_right #Y ht
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at hh
  have he := Nat.add_sub_of_le (card_le_univ X)
  apply Nat.le_of_mul_le_mul_left _ hp
  nlinarith only [hh, hl, hn, congrArg (#T * ·) he,
    Nat.zero_le (∑ z ∈ T, #{y ∈ Xᶜ | z - y ∉ Y})]

private theorem restrict_coset (A B S : Finset G) (r k e : ℕ)
    (h : Fintype.card G + e ≤ #A + #B) (hab : Deg A B S r) (hba : Deg B A S r)
    (hs : 2 * r ≤ #S) (hp : 0 < #S)
    (H : AddSubgroup G) [Fintype H]
    (hd : ∀ i ∈ S, ∀ j ∈ S, i - j ∈ H) (hl : ∀ g ∈ H, 64 * k * loss A g ≤ #A)
    (he : e ≤ 1) (hp' : e = 0 → S ⊆ A + B) :
    ∃ (X Y T : Finset H) (s : G), Fintype.card H + e ≤ #X + #Y ∧ 0 < #X ∧ 0 < #Y ∧
      Deg X Y T r ∧ Deg Y X T r ∧ T = slice H S s ∧
      #T = #S ∧ 16 * k * min #X #Y ≤ #A := by
  obtain ⟨s, hs'⟩ := card_pos.mp hp
  obtain ⟨x, hx, ha, hb, h₁, h₂, hT⟩ :=
    good_slices A B S r e h hab hba
      H s (fun i hi => hd i hi s hs') he (fun h₀ => mem_add.mp (hp' h₀ hs'))
  refine ⟨_, _, _, s, hx, ha, hb, h₁, h₂, rfl, hT, ?_⟩
  have hcol := columns_bound _ _ _ r h₂ (hT.symm ▸ hs) (hT.symm ▸ hp)
  have hb := small_side (slice H A x) #A (32 * k) fun g => by
    rw [← mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (hl g g.property)
    refine card_le_card_of_injOn (fun u : H => x + (u : G)) ?_
      (fun _ _ _ _ he => Subtype.ext (add_left_cancel he))
    intro u hu
    obtain ⟨hx', hn⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(mem_filter.mp hx').2, fun hm =>
      hn (mem_filter.mpr ⟨mem_univ _, (add_assoc x (u : G) (g : G) ▸ hm)⟩)⟩
  simp only [mul_assoc, mul_min] at hb ⊢
  have := Nat.mul_le_mul_left k hcol
  rw [mul_left_comm k] at this
  omega

-- Find a gap early enough to control the loss on the stabilizer.
omit [Fintype G] in
private theorem pack [Finite G] (A S : Finset G) (k w v : ℕ)
    (ha : 0 < #A) (hk : 0 < k) (hv : 0 < v) (hw : 8 * v ≤ w)
    (hs : ∀ i ∈ S, ∀ j ∈ S, w * loss A (i - j) ≤ 4 * #A * v)
    (hbig : 3072 * k * #A * v < #(S.offDiag.image (fun p => p.1 - p.2)) * w) :
    ∃ H : AddSubgroup G, (∀ i ∈ S, ∀ j ∈ S, i - j ∈ H) ∧
      ∀ g ∈ H, 64 * k * loss A g ≤ #A := by
  let _ := Fintype.ofFinite G
  let U := S.offDiag.image (fun p => p.1 - p.2)
  have hu : 0 < #U := Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt hbig)
  let d := w / v
  have hd : 8 ≤ d := (Nat.le_div_iff_mul_le hv).mpr hw
  have hshift (x) (hx : x ∈ S) (y) (hy : y ∈ S) : d * loss A (x - y) ≤ 4 * #A := by
    apply Nat.le_of_mul_le_mul_right _ hv
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self w v)).trans (hs x hx y hy)
  have hub : #U ≤ 2 * #A := by
    refine few_shifts A U ha ?_
    intro g hg
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.mp hg
    obtain ⟨hx, hy, _⟩ := mem_offDiag.mp hp
    have := (Nat.mul_le_mul_right _ hd).trans (hshift x hx y hy)
    change 2 * loss A (x - y) ≤ _
    omega
  let n := 2 * #A / #U + 1
  have hn : 2 * #A < n * #U := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self _)
  have hn' : n * #U ≤ 4 * #A := by
    unfold n
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self (2 * #A) #U
    omega
  have hc : 768 * k * n ≤ d := by
    apply (Nat.le_div_iff_mul_le hv).mpr
    apply Nat.le_of_mul_le_mul_left _ hu
    refine le_trans ?_ hbig.le
    nlinarith only [Nat.mul_le_mul_left (768 * k * v) hn']
  have hc' : 768 * n ≤ d := by
    nlinarith only [hc, Nat.mul_le_mul_right n hk]
  obtain ⟨i, hi, hg⟩ := find_gap A S d n hshift hn ha hc'
  refine ⟨_, periods_of_gap A S d i hshift hg, ?_⟩
  intro g hmem
  have hz : (0 : G) ∈ ball A d (i + 1) :=
    mem_filter.mpr ⟨mem_univ _, by simp [loss, filter_notMem_eq_sdiff]⟩
  have hx : g + 0 ∈ ball A d (i + 1) := AddAction.mem_stabilizer_finset'.mp hmem hz
  rw [add_zero] at hx
  have hb := (mem_filter.mp hx).2
  have hi' : 256 * k * (i + 1) ≤ d := by
    nlinarith only [hc, Nat.mul_le_mul_left k hi]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
  nlinarith only [Nat.mul_le_mul_left #A hi', Nat.mul_le_mul_left (64 * k) hb]

private def rho (S : Finset G) (t : G) := #{x ∈ S | x + t ∈ S}

omit [Fintype G] in
private theorem loss_neg (A : Finset G) (t : G) : loss A (-t) = loss A t := by
  have h : rho A t = rho A (-t) := by
    refine card_equiv (Equiv.addRight t) fun x => ?_
    simp [and_comm]
  have hc (u : G) : rho A u + loss A u = #A :=
    card_filter_add_card_filter_not (s := A) (fun x => x + u ∈ A)
  have := hc t
  have := hc (-t)
  omega

private theorem rho_sum (S : Finset G) (f : G → ℕ) :
    ∑ t, rho S t * f t = ∑ x ∈ S, ∑ y ∈ S, f (y - x) := by
  have he (t : G) : rho S t * f t = ∑ x ∈ S, if x + t ∈ S then f t else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, rho]
  simp only [he]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have := Equiv.sum_comp (Equiv.addLeft x) (fun y => if y ∈ S then f (y - x) else 0)
  simpa [← sum_filter] using this

-- Above the cutoff, light differences cost at most 4r per distinct difference.
-- Heavy differences are charged against the weighted loss estimate.
private theorem far_pairs (A S : Finset G) (r : ℕ) (ha : 0 < #A) (hr : 0 < r)
    (hh : (∑ t : G, if 4 * r ≤ rho S t then rho S t * loss A t else 0) ≤ 2 * r ^ 2 * #A)
    (hd : 16 * r * #(S.offDiag.image (fun p => p.1 - p.2)) < #S * #S) :
    2 * (∑ x ∈ S, #{y ∈ S | ¬ #S ^ 2 * loss A (y - x) ≤ 16 * (r ^ 2 * #A)}) ≤ #S ^ 2 := by
  let U := S.offDiag.image (fun p => p.1 - p.2)
  let W := 16 * (r ^ 2 * #A)
  let f (t : G) := if ¬ #S ^ 2 * loss A t ≤ W then 1 else 0
  have point (t : G) : W * (rho S t * f t) ≤
      #S ^ 2 * (if 4 * r ≤ rho S t then rho S t * loss A t else 0) +
      (if t ∈ U then W * (4 * r) else 0) := by
    unfold f
    split
    next h =>
      rw [mul_one]
      by_cases he : 4 * r ≤ rho S t
      · rw [ite_eq_left he]
        refine le_trans ?_ (Nat.le_add_right _ _)
        rw [mul_left_comm (#S ^ 2), mul_comm W]
        exact Nat.mul_le_mul_left _ (not_le.mp h).le
      rw [ite_eq_right he, mul_zero, zero_add]
      by_cases hp : rho S t = 0
      · simp [hp]
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < rho S t by omega)
      obtain ⟨hx, hy⟩ := mem_filter.mp hx
      have hn : t ≠ 0 := by rintro rfl; simp [loss, filter_notMem_eq_sdiff] at h
      have hu : t ∈ U := mem_image.mpr ⟨(x + t, x),
        mem_offDiag.mpr ⟨hy, hx, by simpa⟩, add_sub_cancel_left x t⟩
      rw [ite_eq_left hu]
      exact Nat.mul_le_mul_left _ (not_le.mp he).le
    next => simp
  have h := sum_le_sum (s := univ) fun t _ => point t
  rw [← mul_sum, rho_sum, sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_filter,
    filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul] at h
  have he (x : G) : (∑ y ∈ S, f (y - x)) = #{y ∈ S | ¬ #S ^ 2 * loss A (y - x) ≤ W} := by
    simp only [f, card_filter]
  simp only [he] at h
  change 16 * r * #U < #S * #S at hd
  rw [← sum_filter] at hh
  have hw : 0 < W := Nat.mul_pos (by decide) (Nat.mul_pos (pow_pos hr _) ha)
  apply Nat.le_of_mul_le_mul_left _ hw
  unfold W at *
  have haux : 2 * r ^ 2 * #A ≤ 4 * r ^ 2 * #A := by rw [mul_assoc, mul_assoc]; omega
  nlinarith only [h, Nat.mul_le_mul_left (#S ^ 2) (hh.trans haux),
    Nat.mul_le_mul_left (r ^ 2 * #A) hd.le]

private theorem choose_shifts (A S : Finset G) (r : ℕ) (ha : 0 < #A) (hr : 0 < r)
    (hs : 2 ≤ #S)
    (hh : (∑ t : G, if 4 * r ≤ rho S t then rho S t * loss A t else 0) ≤ 2 * r ^ 2 * #A) :
    #S * #S ≤ 16 * r * #(S.offDiag.image (fun p => p.1 - p.2)) ∨
      ∃ T ⊆ S, #S ≤ 2 * #T ∧ ∀ i ∈ T, ∀ j ∈ T, #S ^ 2 * loss A (i - j) ≤ 32 * (r ^ 2 * #A) := by
  refine or_iff_not_imp_left.mpr fun hd => ?_
  let P (x y : G) := #S ^ 2 * loss A (y - x) ≤ 16 * (r ^ 2 * #A)
  let bad (x : G) := #{y ∈ S | ¬ P x y}
  have hp : 0 < #S := by omega
  obtain ⟨x, _, hm⟩ := S.exists_min_image bad (card_pos.mp hp)
  have h := (Nat.mul_le_mul_left 2 (S.card_nsmul_le_sum bad _ hm)).trans
    (far_pairs A S r ha hr hh (not_le.mp hd))
  rw [smul_eq_mul, mul_left_comm, sq] at h
  have hb := Nat.le_of_mul_le_mul_left h hp
  refine ⟨S.filter (P x), filter_subset _ _, ?_, ?_⟩
  · have := card_filter_add_card_filter_not (s := S) (P x)
    unfold bad at hb
    omega
  intro i hi j hj
  have ht := Nat.mul_le_mul_left (#S ^ 2) (loss_add A (i - x) (x - j))
  rw [sub_add_sub_cancel, ← neg_sub j x, loss_neg, mul_add] at ht
  have h₁ := (mem_filter.mp hi).2
  have h₂ := (mem_filter.mp hj).2
  unfold P at h₁ h₂
  omega

-- Sum over the shifted labels by injecting them into S.
omit [Fintype G] in
private theorem sum_shifted (A B S : Finset G) (r : ℕ) (hab : Deg A B S r) (t : G) :
    ∑ z ∈ S with z + t ∈ S, reps A B (z + t) ≤ r * #A := by
  rw [← sum_image (f := reps A B) (add_left_injective t).injOn]
  refine (sum_le_sum_of_subset ?_).trans (total_reps A B S r hab)
  exact image_subset_iff.mpr fun z hz => (mem_filter.mp hz).2

omit [Fintype G] in
private theorem rep_split (A B : Finset G) (z t : G) :
    reps A B (z + t) ≤ reps {a ∈ A | a + -t ∉ A} B (z + t) +
      reps {a ∈ A | a + t ∈ A} B z := by
  unfold reps
  have hh := card_filter_add_card_filter_not (s := {a ∈ A | z + t - a ∈ B})
    (fun a => a + -t ∉ A)
  refine le_trans (le_of_eq hh.symm) (Nat.add_le_add ?_ ?_)
  · exact card_le_card (fun _ ha => by simpa [mem_filter, and_right_comm] using ha)
  refine card_le_card_of_injOn (fun a => a + -t) ?_
    (fun _ _ _ _ e => add_right_cancel e)
  intro a ha
  obtain ⟨ha, ht⟩ := mem_filter.mp ha
  obtain ⟨ha, hb⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨not_not.mp ht, by simpa using ha⟩, by
    rwa [sub_add_eq_sub_sub, sub_neg_eq_add, sub_add_eq_add_sub]⟩

-- The two boundary contributions cost at most r per lost row each.
private theorem heavy_one (A B S : Finset G) (r : ℕ) (h : Fintype.card G ≤ #A + #B)
    (hab : Deg A B S r) (t : G) (ht : 4 * r ≤ rho S t) :
    rho S t * loss A t ≤ 2 * ∑ z ∈ S with z + t ∈ S, reps {a ∈ A | a + t ∈ A} B z := by
  let L := {a ∈ A | a + t ∉ A}
  let R := {a ∈ A | a + -t ∉ A}
  let U := {z ∈ S | z + t ∈ S}
  have hl : ∑ z ∈ U, reps L B z ≤ r * loss A t :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans
      (total_reps L B S r fun a ha => hab a (mem_filter.mp ha).1)
  have hr : ∑ z ∈ U, reps R B (z + t) ≤ r * loss A t := by
    rw [← loss_neg A t]
    exact sum_shifted R B S r (fun a ha => hab a (mem_filter.mp ha).1) t
  have hh := sum_le_sum (s := U) fun z _ =>
    (loss_split A B h z t).trans (Nat.add_le_add_left (rep_split A B z t) _)
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib] at hh
  have := Nat.mul_le_mul_right (loss A t) ht
  rw [mul_assoc] at this
  unfold U L R at *
  unfold rho at *
  omega

-- A representation of z at row a can extend to at most r other rows in its column.
private theorem column_pairs (A B S : Finset G) (r : ℕ) (hba : Deg B A S r) (z : G) :
    ∑ t : G, (if z + t ∈ S then reps {a ∈ A | a + t ∈ A} B z else 0) ≤
      r * reps A B z := by
  rw [← sum_filter]
  simp only [reps, filter_filter, card_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun a ha => ?_
  by_cases hb : z - a ∈ B
  · simp only [hb, and_true, ite_true, mul_one, ← card_filter]
    refine le_trans ?_ (hba _ hb)
    refine card_le_card_of_injOn (a + ·) ?_ (add_right_injective a).injOn
    intro t ht
    obtain ⟨ht, hm⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hm, by rw [← add_assoc, sub_add_cancel]; exact (mem_filter.mp ht).2⟩
  · simp [hb]

-- Duan–Ouyang–Wang, Lemma 2.4, over an arbitrary finite abelian group.
private theorem heavy_total (A B S : Finset G) (r : ℕ) (h : Fintype.card G ≤ #A + #B)
    (hab : Deg A B S r) (hba : Deg B A S r) :
    (∑ t : G, if 4 * r ≤ rho S t then rho S t * loss A t else 0) ≤ 2 * r ^ 2 * #A := by
  have h₁ (t : G) :
      (if 4 * r ≤ rho S t then rho S t * loss A t else 0) ≤
        2 * ∑ z ∈ S, (if z + t ∈ S then reps {a ∈ A | a + t ∈ A} B z else 0) := by
    rw [← sum_filter]
    split
    · exact heavy_one A B S r h hab t (by assumption)
    · exact Nat.zero_le _
  refine (sum_le_sum (s := univ) fun t _ => h₁ t).trans ?_
  rw [← mul_sum, sum_comm, mul_assoc, sq, mul_assoc]
  refine Nat.mul_le_mul_left 2 ?_
  refine (sum_le_sum fun z _ => column_pairs A B S r hba z).trans ?_
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (total_reps A B S r hab)

-- Fix a row. Each label either meets the degree cap or uses a missing column.
private theorem labels_le (A B D : Finset G) (r : ℕ)
    (h : Fintype.card G ≤ #A + #B) (hab : Deg A B D r) (ha : 0 < #A) :
    #D ≤ r + #A := by
  obtain ⟨a, ha⟩ := card_pos.mp ha
  have hb : #{z ∈ D | z - a ∉ B} ≤ #Bᶜ :=
    card_le_card_of_injOn (fun z => z - a) (fun _ hz => mem_compl.mpr (mem_filter.mp hz).2)
      (fun _ _ _ _ e => sub_left_inj.mp e)
  have := row_count A B D r hab a ha
  finset_card

omit [Fintype G] in
private theorem difference_size (T : Finset G) (h : 2 ≤ #T) :
    #T ≤ 2 * #(T.offDiag.image (fun p => p.1 - p.2)) := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #T by omega)
  have he : #(T.erase x) ≤ #(T.offDiag.image (fun p => p.1 - p.2)) := by
    refine card_le_card_of_injOn (fun y => y - x) ?_ (fun _ _ _ _ e => sub_left_inj.mp e)
    intro y hy
    obtain ⟨hne, hy⟩ := mem_erase.mp hy
    exact mem_image.mpr ⟨(y, x), mem_offDiag.mpr ⟨hy, hx, hne⟩, rfl⟩
  finset_card

-- The cheap shifts have scale d/r in the light case and s²/(8r²) in the heavy case.
private theorem bounded_pack (A B D S : Finset G) (r k : ℕ) (hk : 0 < k) (ha : 0 < #A)
    (h : Fintype.card G ≤ #A + #B) (hab : Deg A B S r) (hba : Deg B A S r)
    (hr : 0 < r) (hd : 16 * r < #D) (hc : #D ≤ 2 * #S)
    (hl : ∀ i ∈ S, ∀ j ∈ S, #D * loss A (i - j) ≤ 4 * (r * #A))
    (hbig : 786432 * k * r ^ 2 * #A < #D ^ 3) :
    ∃ (T : Finset G) (H : AddSubgroup G), T ⊆ S ∧ #S ≤ 2 * #T ∧
      (∀ i ∈ T, ∀ j ∈ T, i - j ∈ H) ∧ ∀ g ∈ H, 64 * k * loss A g ≤ #A := by
  rcases choose_shifts A S r ha hr (by omega) (heavy_total A B S r h hab hba) with hu | ht
  · refine ⟨S, ?_⟩
    have hmul : 3072 * k * #A * r < #(S.offDiag.image (fun p => p.1 - p.2)) * #D := by
      refine Nat.lt_of_mul_lt_mul_left (a := r) ?_
      nlinarith only [Nat.mul_le_mul_right #D hu, Nat.mul_le_mul_right #D
        (Nat.pow_le_pow_left hc 2), hbig, Nat.zero_le (k * r ^ 2 * #A)]
    obtain ⟨H, hg, hp⟩ := pack A S k #D r ha hk hr (by omega)
      (fun i hi j hj => by nlinarith only [hl i hi j hj]) hmul
    exact ⟨H, Subset.rfl, by omega, hg, hp⟩
  obtain ⟨T, hT, ht, hcost⟩ := ht
  have hU := difference_size T (by omega)
  have hw : 8 * (8 * r ^ 2) ≤ #S ^ 2 := by
    nlinarith only [Nat.pow_le_pow_left (show 8 * r ≤ #S by omega) 2]
  have hmul : 3072 * k * #A * (8 * r ^ 2) <
      #(T.offDiag.image (fun p => p.1 - p.2)) * #S ^ 2 := by
    nlinarith only [Nat.mul_le_mul_right (#S ^ 2) (ht.trans (Nat.mul_le_mul_left 2 hU)),
      Nat.pow_le_pow_left hc 3, hbig]
  obtain ⟨H, hg, hp⟩ := pack A T k (#S ^ 2) (8 * r ^ 2) ha hk
    (Nat.mul_pos (by decide) (pow_pos hr _)) hw (fun i hi j hj => by
      nlinarith only [hcost i hi j hj]) hmul
  exact ⟨T, H, hT, ht, hg, hp⟩

private theorem many_labels (r a t : ℕ) (ht : t ≤ 16 * a)
    (hb : 4096 * r ^ 2 * a < t ^ 3) : 16 * r < t := by
  by_contra! he
  nlinarith only [hb, Nat.mul_le_mul (Nat.pow_le_pow_left he 2) ht]

-- The matching case retains a better constant from distinct differences.
private theorem compress (A B D : Finset G) (r C : ℕ)
    (h : Fintype.card G < #A + #B) (hab : Deg A B D r) (hba : Deg B A D r)
    (hc : (r = 1 ∧ C = 24576) ∨ C = 3145728 * r ^ 2)
    (hd : 2 * r < #D) (hbig : C * #A < #D ^ 3) :
    ∃ (T : Finset G) (H : AddSubgroup G) (k : ℕ), T ⊆ D ∧ 2 * r < #T ∧
      0 < k ∧ #D ^ 3 ≤ 16 * k * #T ^ 3 ∧
      (∀ i ∈ T, ∀ j ∈ T, i - j ∈ H) ∧ ∀ g ∈ H, 64 * k * loss A g ≤ #A := by
  have ha : 0 < #A := by have := card_le_univ B; omega
  have hr : 0 < r := by
    have ht := total_reps A B D r hab
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < #D by omega)
    have := (holes_lt A B h z).trans_le ((single_le_sum (f := reps A B)
      (fun _ _ => Nat.zero_le _) hz).trans ht)
    exact Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt this)
  obtain ⟨S, hs, hl, hshift⟩ := many_small_shifts A B D r hr ha h.le hab
  have hlarge := many_labels r #A #D (by have := labels_le A B D r h.le hab ha; omega)
    (by
      refine lt_of_le_of_lt (Nat.mul_le_mul_right #A ?_) hbig
      rcases hc with ⟨rfl, rfl⟩ | rfl
      · decide
      · omega)
  rcases hc with ⟨rfl, rfl⟩ | rfl
  · have hu := many_differences A B D S h (rows_iff_degree.mpr hab)
      (rows_iff_degree.mpr hba) hs hl (by omega)
    obtain ⟨H, hg, hp⟩ := pack A S 1 #D 1 ha (by decide) (by decide) (by omega)
      (fun i hi j hj => by simpa using hshift i hi j hj)
      (by nlinarith only [hbig, Nat.mul_le_mul_right #D hu])
    refine ⟨S, H, 1, hs, by omega, by decide, ?_, hg, hp⟩
    nlinarith only [Nat.pow_le_pow_left hl 3, Nat.zero_le (#S ^ 3)]
  obtain ⟨T, H, ht, hm, hg, hp⟩ :=
    bounded_pack A B D S r 4 (by decide) ha h.le (deg_subset hab hs) (deg_subset hba hs)
      hr hlarge hl hshift hbig
  refine ⟨T, H, 4, ht.trans hs, by omega, by decide, ?_, hg, hp⟩
  simpa only [mul_pow, show (4 : ℕ) ^ 3 = 16 * 4 by decide] using
    Nat.pow_le_pow_left (show #D ≤ 4 * #T by omega) 3

-- Recurse on the smaller side. The ambient group may change at every step.
private theorem bound (n r C : ℕ) (hc : (r = 1 ∧ C = 24576) ∨ C = 3145728 * r ^ 2)
    (A B D : Finset G) (h : Fintype.card G < #A + #B) (hab : Deg A B D r) (hba : Deg B A D r)
    (ha : #A ≤ n) (hd : 2 * r < #D) : #D ^ 3 ≤ C * #A := by
  classical
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_contra! hbig
    obtain ⟨S, H, k, hsub, hs, hk, hpow, hg, hl⟩ := compress A B D r C h hab hba hc hd hbig
    let _ := Fintype.ofFinite H
    obtain ⟨X, Y, T, _, hxy, _, _, hr, ht', _, ht, hm⟩ :=
      restrict_coset A B S r k 1 h (deg_subset hab hsub) (deg_subset hba hsub)
        hs.le (by omega) H hg hl le_rfl (by simp)
    have hpos : 0 < #A := by have := card_le_univ B; omega
    have hm' : 16 * min #X #Y ≤ #A :=
      (Nat.mul_le_mul_right _ (show 16 ≤ 16 * k by omega)).trans hm
    have small : #T ^ 3 ≤ C * min #X #Y := by
      rcases le_total #X #Y with he | he
      · rw [min_eq_left he]
        exact ih #X (by omega) X Y T hxy hr ht' le_rfl (by omega)
      · rw [min_eq_right he]
        exact ih #Y (by omega) Y X T (by omega) ht' hr le_rfl (by omega)
    rw [ht] at small
    apply hbig.not_ge
    refine hpow.trans ((Nat.mul_le_mul_left _ small).trans ?_)
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hm

private theorem cube (r C : ℕ) (hc : (r = 1 ∧ C = 24576) ∨ C = 3145728 * r ^ 2)
    (A B D : Finset G) (h : Fintype.card G < #A + #B) (hab : Deg A B D r)
    (hba : Deg B A D r) (hd : 2 * r < #D) : #D ^ 3 ≤ C * min #A #B := by
  rw [mul_min]
  exact le_min (bound #A r C hc A B D h hab hba le_rfl hd)
    (bound #B r C hc B A D (by omega) hba hab le_rfl hd)

omit [Fintype G] [DecidableEq G] in
private theorem double_card [Finite G] {H K : AddSubgroup G} (hK : H < K) :
    2 * Nat.card H ≤ Nat.card K := by
  have h := AddSubgroup.card_lt_of_lt hK
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h)
    (Nat.dvd_sub (AddSubgroup.card_dvd_of_le hK.le) (dvd_refl _))
  omega

-- Adjoining a generator adds at most q shifts to each path.
omit [Fintype G] in
private theorem extend_loss [Finite G] (A : Finset G) (q : ℕ) (hq : 0 < q)
    (he : ∀ x : G, q • x = 0) (H : AddSubgroup G) (x : G)
    (b : ℕ) (hb : ∀ g ∈ H, loss A g ≤ b) :
    ∀ g ∈ H ⊔ AddSubgroup.zmultiples x, loss A g ≤ b + q * loss A x := by
  intro g hg
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hg
  rw [← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff] at hz
  obtain ⟨n, rfl⟩ := hz
  rw [nsmul_eq_mod_nsmul n (he x)]
  refine (loss_add A _ _).trans (add_le_add (hb y hy) ?_)
  have bound (m : ℕ) : loss A (m • x) ≤ m * loss A x := by
    induction m with
    | zero => simp [loss, filter_notMem_eq_sdiff]
    | succ m ih =>
      rw [succ_nsmul, Nat.succ_mul]
      exact (loss_add _ _ _).trans (Nat.add_le_add_right ih _)
  exact (bound _).trans (Nat.mul_le_mul_right _ (Nat.mod_lt n hq).le)

-- Enlarge a subgroup by all translates indexed by a light set of labels.
open scoped Classical in
private noncomputable def spread (H : AddSubgroup G) (S : Finset G) : Finset G :=
  univ.filter fun x => ∃ s ∈ S, x - s ∈ H

omit [DecidableEq G] in
private theorem mem_spread {H : AddSubgroup G} {S : Finset G} {x : G} :
    x ∈ spread H S ↔ ∃ s ∈ S, x - s ∈ H := by simp [spread]

private theorem spread_step (H : AddSubgroup G) (S : Finset G) (x : G)
    (hx : x ∉ spread H (S - S)) :
    2 * #(spread H S) ≤ #(spread (H ⊔ AddSubgroup.zmultiples x) S) := by
  let K := H ⊔ AddSubgroup.zmultiples x
  have hsub : H ≤ K := le_sup_left
  have h : spread H S ⊆ spread K S := by
    intro y hy
    obtain ⟨s, hs, hys⟩ := mem_spread.mp hy
    exact mem_spread.mpr ⟨s, hs, hsub hys⟩
  rw [two_mul, ← card_sdiff_add_card_eq_card h]
  refine Nat.add_le_add_right (card_le_card_of_injOn (x + ·) ?_ (add_right_injective x).injOn) _
  intro y hy
  obtain ⟨s, hs, hys⟩ := mem_spread.mp hy
  refine mem_sdiff.mpr ⟨mem_spread.mpr ⟨s, hs, ?_⟩, ?_⟩
  · rw [add_sub_assoc]
    exact K.add_mem ((show AddSubgroup.zmultiples x ≤ K from le_sup_right)
      (AddSubgroup.mem_zmultiples x)) (hsub hys)
  · intro hm
    obtain ⟨t, ht, hxt⟩ := mem_spread.mp hm
    apply hx
    refine mem_spread.mpr ⟨t - s, sub_mem_sub ht hs, ?_⟩
    convert H.sub_mem hxt hys using 1
    dsimp only
    rw [add_sub_assoc, add_sub_assoc, sub_sub_sub_cancel_left, sub_eq_add_neg x, neg_sub]

-- If the sums of two light differences do not escape, all light differences
-- stabilize the enlarged set. Otherwise one more generator doubles its size.
private theorem seed_group (A S : Finset G) (q k r B : ℕ) (hq : 0 < q) (he : ∀ x : G, q • x = 0)
    (hr : 0 < r) (hs : r ≤ #S) (ha : 0 < #A)
    (hl : ∀ x ∈ S - S, loss A x ≤ B)
    (hb : 16 * (k * (q * (2 * B)) + B) ≤ #A)
    (hk : Fintype.card G < 2 ^ (k + 1) * r ∨ 2 * #A < 2 ^ k * r) :
    ∃ K : AddSubgroup G, r ≤ Nat.card K ∧ ∀ g ∈ K, 16 * loss A g ≤ #A := by
  classical
  obtain ⟨s, hs'⟩ := card_pos.mp (hr.trans_le hs)
  have hzero : (0 : G) ∈ S - S := sub_self s ▸ sub_mem_sub hs' hs'
  by_contra hn
  have aux (i : ℕ) (hi : i ≤ k + 1) :
      ∃ H : AddSubgroup G, 2 ^ i * r ≤ #(spread H S) ∧
        ∀ g ∈ H, loss A g ≤ i * (q * (2 * B)) := by
    induction i with
    | zero =>
      refine ⟨⊥, ?_, fun g hg => by simp [AddSubgroup.mem_bot.mp hg, loss, filter_notMem_eq_sdiff]⟩
      rw [pow_zero, one_mul]
      exact hs.trans (card_le_card fun x hx => mem_spread.mpr ⟨x, hx, by simp⟩)
    | succ i ih =>
      obtain ⟨H, hh, hH⟩ := ih (by omega)
      let T := spread H (S - S)
      have hex : ∃ u ∈ S - S, ∃ v ∈ S - S, u + v ∉ T := by
        by_contra! h
        let K := AddAction.stabilizer G T
        have hsub (u : G) (hu : u ∈ S - S) : u ∈ K := by
          refine AddAction.mem_stabilizer_finset'.mpr fun y hy => ?_
          obtain ⟨v, hv, hv'⟩ := mem_spread.mp hy
          obtain ⟨w, hw, hw'⟩ := mem_spread.mp (h u hu v hv)
          refine mem_spread.mpr ⟨w, hw, ?_⟩
          change u + y - w ∈ H
          rw [← sub_add_cancel y v, add_left_comm, add_sub_assoc]
          exact H.add_mem hv' hw'
        apply hn
        refine ⟨K, ?_, fun g hg => ?_⟩
        · let _ := Fintype.ofFinite K
          have hcard : #S ≤ #(K : Set G).toFinset :=
            card_le_card_of_injOn (· - s) (fun _ hx =>
              Set.mem_toFinset.mpr (hsub _ (sub_mem_sub hx hs'))) sub_left_injective.injOn
          simpa [Nat.card_eq_fintype_card] using hs.trans hcard
        · have hg' : g + 0 ∈ T := AddAction.mem_stabilizer_finset'.mp hg
            (mem_spread.mpr ⟨0, hzero, by simp⟩)
          rw [add_zero] at hg'
          obtain ⟨u, hu, hu'⟩ := mem_spread.mp hg'
          have := (loss_add A (g - u) u).trans (add_le_add (hH _ hu') (hl u hu))
          rw [sub_add_cancel] at this
          have := Nat.mul_le_mul_right (q * (2 * B)) (show i ≤ k by omega)
          omega
      obtain ⟨u, hu, v, hv, hn'⟩ := hex
      have hx' := (loss_add A u v).trans (add_le_add (hl _ hu) (hl _ hv))
      refine ⟨H ⊔ AddSubgroup.zmultiples (u + v), ?_, ?_⟩
      · rw [pow_succ', mul_assoc]
        exact (Nat.mul_le_mul_left 2 hh).trans (spread_step H S _ hn')
      · rw [Nat.succ_mul]
        exact fun g hg => (extend_loss A q hq he H _ _ hH g hg) |>.trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left q (by omega)) _)
  rcases hk with hk | hk
  · obtain ⟨H, hh, _⟩ := aux (k + 1) le_rfl
    exact hk.not_ge (hh.trans (card_le_univ _))
  obtain ⟨H, hh, hH⟩ := aux k (by omega)
  let U := (spread H S).image (· - s)
  have hc : #U = #(spread H S) := card_image_of_injective _ sub_left_injective
  apply hk.not_ge
  rw [← hc] at hh
  refine hh.trans (few_shifts A U ha ?_)
  intro g hg
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hg
  obtain ⟨y, hy, hy'⟩ := mem_spread.mp hx
  have := (loss_add A (x - y) (y - s)).trans
    (add_le_add (hH _ hy') (hl _ (sub_mem_sub hy hs')))
  rw [sub_add_sub_cancel] at this
  omega

-- The factor p sets the initial scale. A singleton costs nothing. For p = r
-- we use the light labels to obtain a subgroup of order at least r.
private theorem start_rank (A B D : Finset G) (q r k p c : ℕ) (hq : 0 < q)
    (he : ∀ x : G, q • x = 0) (h : Fintype.card G ≤ #A + #B) (hr : 0 < r) (ha : 0 < #A)
    (hab : Deg A B D r) (hc : (p = 1 ∧ c = 16) ∨ (p = r ∧ c = 128))
    (hbig : c * q * r * (k + 1) < #D)
    (hk : Fintype.card G < 2 ^ (k + 1) * p ∨ 2 * #A < 2 ^ k * p) :
    ∃ (K : AddSubgroup G) (e : ℕ), p ≤ Nat.card K ∧ (∀ g ∈ K, loss A g ≤ e) ∧
      16 * #A + 8 * c * e ≤ c * #A := by
  classical
  rcases hc with ⟨rfl, rfl⟩ | ⟨hpr, rfl⟩
  · refine ⟨⊥, 0, by simp, ?_, by omega⟩
    intro g hg
    simp [AddSubgroup.mem_bot.mp hg, loss, filter_notMem_eq_sdiff]
  subst p
  obtain ⟨S, _, hs, hl⟩ := many_small_shifts A B D r hr ha h hab
  let b := 4 * (r * #A) / #D
  have hd : 0 < #D := by omega
  have hsize : r ≤ #S := by
    rw [Nat.mul_succ, mul_assoc 128 q r] at hbig
    have := Nat.mul_le_mul_right r hq
    omega
  have hcost : ∀ x ∈ S - S, loss A x ≤ b := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hx
    exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hl _ hu _ hv)
  have hb : 16 * (k * (q * (2 * b)) + b) ≤ #A := by
    have h₁ : 128 * q * r * (k + 1) * b ≤ 4 * (r * #A) :=
      (Nat.mul_le_mul_right b hbig.le).trans (Nat.mul_div_le _ _)
    apply Nat.le_of_mul_le_mul_left _ hr
    nlinarith only [h₁, Nat.mul_le_mul_right (r * b) hq, Nat.zero_le (r * b)]
  obtain ⟨K, hh, hK⟩ := seed_group A S q k r b hq he hr hsize ha hcost hb hk
  exact ⟨K, #A / 16, hh, fun g hg => by have := hK g hg; omega, by omega⟩

-- Raising the cutoff charges every label outside the current coset.
open scoped Classical in
private theorem raise_floor {ι : Type*} (D U : Finset ι) (hu : U ⊆ D)
    (w : ι → ℕ) (t v n : ℕ) (ht : t ≤ v) (hn : n ≤ #U) (hv : ∀ x ∈ U, v ≤ w x) :
    (∑ x ∈ D, min t (w x)) + n * v ≤ (∑ x ∈ D, min v (w x)) + n * t := by
  have h := sum_le_sum (s := D) fun x _ =>
    (show min t (w x) + (if x ∈ U then v - t else 0) ≤ min v (w x) from by
      split
      · have := hv x (by assumption)
        omega
      · omega)
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_of_subset hu, sum_const, smul_eq_mul] at h
  have hh := Nat.mul_le_mul_right (v - t) hn
  rw [Nat.mul_sub] at hh
  omega

-- Each doubling spends one unit of rank. The cutoff tracks costs already
-- charged to labels outside the subgroup. The caller chooses the weights and
-- an invariant on the number of steps, subgroup and accumulated cost.
open scoped Classical in
omit [Fintype G] [DecidableEq G] in
private theorem grow_rank [Finite G] (D : Finset G) (z : G) (c k p : ℕ) (J : AddSubgroup G)
    (w : G → ℕ) (P : ℕ → AddSubgroup G → ℕ → Prop)
    (hJ : p ≤ Nat.card J) (hzero : P 0 J 0)
    (hskip : ∀ i < k, ∀ H b, P i H b → P (i + 1) H b)
    (hadd : ∀ i < k, ∀ H b, P i H b → ∀ x ∈ D, x - z ∉ H →
      P (i + 1) (H ⊔ AddSubgroup.zmultiples (x - z)) (b + w x))
    (hout : ∀ i < k, ∀ H : AddSubgroup G, Nat.card H < 2 ^ (i + 1) * p →
      c * (k - i) < #{x ∈ D | x - z ∉ H}) :
    ∃ (H : AddSubgroup G) (b : ℕ), 2 ^ k * p ≤ Nat.card H ∧ c * b ≤ (∑ x ∈ D, w x) ∧ P k H b := by
  classical
  have aux (i : ℕ) (hi : i ≤ k) :
      ∃ (H : AddSubgroup G) (b t : ℕ), 2 ^ i * p ≤ Nat.card H ∧
        P i H b ∧
        c * b + c * (k - i) * t ≤ ∑ x ∈ D, min t (w x) ∧
        (∀ x ∈ D, x - z ∉ H → t ≤ w x) := by
    induction i with
    | zero =>
      exact ⟨J, 0, 0, by simpa, hzero, by simp, fun _ _ _ => Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨H, b, t, hh, hb, hw, ht⟩ := ih (by omega)
      have hstep : c * (k - i) = c * (k - (i + 1)) + c := by
        rw [show k - i = k - (i + 1) + 1 by omega, Nat.mul_succ]
      by_cases h : 2 ^ (i + 1) * p ≤ Nat.card H
      · refine ⟨H, b, t, h, hskip i hi H b hb, ?_, ht⟩
        rw [hstep, add_mul] at hw
        omega
      let U := {x ∈ D | x - z ∉ H}
      have hu : c * (k - i) < #U := hout i hi H (by omega)
      obtain ⟨x, hx, hv⟩ := U.exists_min_image w (card_pos.mp (by omega))
      obtain ⟨hd, hn⟩ := mem_filter.mp hx
      have hcost := raise_floor D U (filter_subset _ _) w t (w x) _
        (ht x hd hn) hu.le hv
      let K := H ⊔ AddSubgroup.zmultiples (x - z)
      have hsub : H < K := lt_of_le_not_ge le_sup_left fun h =>
        hn (h ((show AddSubgroup.zmultiples (x - z) ≤ K from le_sup_right)
          (AddSubgroup.mem_zmultiples _)))
      refine ⟨K, b + w x, w x, ?_, hadd i hi H b hb x hd hn, ?_, ?_⟩
      · rw [pow_succ', mul_assoc]
        exact (Nat.mul_le_mul_left 2 hh).trans (double_card hsub)
      · rw [hstep, add_mul, add_mul] at hcost
        rw [hstep, add_mul] at hw
        rw [mul_add]
        omega
      · exact fun y hy hny => hv y (mem_filter.mpr ⟨hy, fun e => hny (hsub.le e)⟩)
  obtain ⟨H, b, t, hh, hb, hw, _⟩ := aux k le_rfl
  exact ⟨H, b, hh, ((Nat.le_add_right _ _).trans hw).trans
    (sum_le_sum fun _ _ => min_le_right _ _), hb⟩

-- A subgroup moving few points cannot be the whole group when A is the smaller
-- side and even one label has at most half as many representations as rows.
private theorem period_size (A B : Finset G) (z : G) (H : AddSubgroup G)
    (ha : 0 < #A) (hab : #A ≤ #B) (hz : 2 * reps A B z ≤ #A)
    (hl : ∀ g ∈ H, 8 * loss A g ≤ #A) :
    2 * Nat.card H ≤ Fintype.card G ∧ Nat.card H ≤ 2 * #A := by
  classical
  constructor
  · have hne : H ≠ ⊤ := by
      rintro rfl
      have := holes_bound A B z
      have := small_side A #A 4 (fun g => hl g (by simp))
      omega
    have hd := double_card (lt_top_iff_ne_top.mpr hne)
    rwa [AddSubgroup.card_top, Nat.card_eq_fintype_card (α := G)] at hd
  · let _ := Fintype.ofFinite H
    have hu := few_shifts A (H : Set G).toFinset ha fun g hg => by
      have := hl g (Set.mem_toFinset.mp hg)
      omega
    simpa [Nat.card_eq_fintype_card] using hu

omit [Fintype G] in
private theorem light_center (A B D : Finset G) (r : ℕ) (hD : 0 < #D) (hd : 2 * r ≤ #D)
    (ht : ∑ z ∈ D, reps A B z ≤ r * #A) :
    ∃ z ∈ D, 2 * reps A B z ≤ #A ∧ #D * reps A B z ≤ r * #A := by
  obtain ⟨z, hz, hm⟩ := D.exists_min_image (reps A B) (card_pos.mp hD)
  have hmin := (D.card_nsmul_le_sum (reps A B) _ hm).trans ht
  rw [smul_eq_mul] at hmin
  refine ⟨z, hz, ?_, hmin⟩
  apply Nat.le_of_mul_le_mul_left _ hD
  linarith only [hmin, Nat.mul_le_mul_right #A hd]

-- Either a small coset captures too many labels, or the greedy procedure
-- produces a large proper subgroup.
open scoped Classical in
private theorem force_large (A B D : Finset G) (q r k p c : ℕ) (hq : 0 < q)
    (he : ∀ x : G, q • x = 0) (h : Fintype.card G ≤ #A + #B) (hr : 0 < r) (hA : 0 < #A)
    (ha : #A ≤ #B) (hab : Deg A B D r) (hc : (p = 1 ∧ c = 16) ∨ (p = r ∧ c = 128))
    (hk : Fintype.card G < 2 ^ (k + 1) * p ∨ 2 * #A < 2 ^ k * p)
    (hbig : c * q * r * (k + 1) < #D)
    (hsparse : ∀ i < k, ∀ H : AddSubgroup G, Nat.card H < 2 ^ (i + 1) * p →
      ∀ z, #{x ∈ D | x - z ∈ H} ≤ c * q * r * (i + 1)) :
    False := by
  classical
  have hd : 2 * r ≤ #D := by
    rw [Nat.mul_succ] at hbig
    have hq' := Nat.mul_le_mul_right r hq
    rw [mul_assoc c q r] at hbig
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have ht := total_reps A B D r hab
  obtain ⟨z, _, hhalf, hmin⟩ := light_center A B D r (by omega) hd ht
  have htotal : (∑ x ∈ D, q * loss A (x - z)) ≤ q * (2 * (r * #A)) := by
    rw [← mul_sum]
    refine Nat.mul_le_mul_left q ?_
    have hu := sum_le_sum (s := D) fun x _ => shift_loss A B h x z
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hu
    omega
  obtain ⟨J, e, hJ, heJ, hec⟩ := start_rank A B D q r k p c hq he h hr hA hab hc hbig hk
  obtain ⟨H, b, hs, hb, hl⟩ := grow_rank D z (c * q * r) k p J (fun x => q * loss A (x - z))
      (fun _ H b => ∀ g ∈ H, loss A g ≤ e + b) hJ (by simpa) (fun _ _ _ _ h => h)
      (fun _ _ H _ h _ _ _ => by
        rw [← add_assoc]
        exact extend_loss A q hq he H _ _ h) (by
    intro i hi H hh
    have := hsparse i hi H hh z
    have := card_filter_add_card_filter_not (s := D) (fun x => x - z ∈ H)
    rw [show k + 1 = i + 1 + (k - i) by omega, mul_add] at hbig
    omega)
  obtain ⟨h₁, h₂⟩ := period_size A B z H hA ha hhalf fun g hg => by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (show 0 < c by omega) hq) hr)
    nlinarith only [Nat.mul_le_mul_left (c * q * r) (hl g hg), hb, htotal,
      Nat.mul_le_mul_left (q * r) hec]
  rw [pow_succ', mul_assoc] at hk
  omega

-- If T is carried by a coset of H, each family of labels in the slice
-- lifts to a family of original labels carried by a coset of the same size.
omit [Fintype G] in
private theorem lift_coset (H : AddSubgroup G) [Fintype H] (T : Finset G) (s : G)
    (U : Finset H) (hu : U ⊆ slice H T s) (K : AddSubgroup H)
    (hd : ∀ i ∈ U, ∀ j ∈ U, i - j ∈ K) :
    ∃ (J : AddSubgroup G) (W : Finset G), J ≤ H ∧ Nat.card J = Nat.card K ∧
      W ⊆ T ∧ #W = #U ∧ ∀ i ∈ W, ∀ j ∈ W, i - j ∈ J := by
  let f (u : H) := s + (u : G)
  refine ⟨K.map H.subtype, U.image f, AddSubgroup.map_subtype_le K, ?_, ?_, ?_, ?_⟩
  · exact (Nat.card_congr (K.equivMapOfInjective H.subtype H.subtype_injective).toEquiv).symm
  · exact image_subset_iff.mpr fun _ hx => (mem_filter.mp (hu hx)).2
  · exact card_image_of_injective _ (fun _ _ h => Subtype.ext (add_left_cancel h))
  intro i hi j hj
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
  exact AddSubgroup.mem_map.mpr ⟨x - y, hd x hx y hy, by simp [f]⟩

-- Induct in the original group. A label need not be represented in the
-- current slices. Lifting smaller cosets first lets us choose fresh slices.
private theorem log_bound (k q r p c : ℕ) (hq : 0 < q) (A B D : Finset G)
    (he : ∀ x : G, q • x = 0) (h : Fintype.card G ≤ #A + #B)
    (hab : Deg A B D r) (hba : Deg B A D r) (hw : D ⊆ A + B)
    (hc : (p = 1 ∧ c = 16) ∨ (p = r ∧ c = 128))
    (H : AddSubgroup G) (hd : ∀ i ∈ D, ∀ j ∈ D, i - j ∈ H)
    (hk : Nat.card H < 2 ^ (k + 1) * p ∨ 2 * min #A #B < 2 ^ k * p) :
    #D ≤ c * q * r * (k + 1) := by
  classical
  induction k using Nat.strong_induction_on generalizing D H with
  | ind k ih =>
    by_contra! hbig
    let _ := Fintype.ofFinite H
    obtain ⟨s, hs⟩ := card_pos.mp (show 0 < #D by omega)
    obtain ⟨a, ha, b, hb, heq⟩ := mem_add.mp (hw hs)
    have hr : 0 < r := (card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, heq.symm ▸ hs⟩⟩).trans_le (hab a ha)
    obtain ⟨x, hxy, hx, hy, h₁, h₂, ht⟩ :=
      good_slices A B D r 0 h hab hba H s (fun i hi => hd i hi s hs) (by decide)
        (fun _ => mem_add.mp (hw hs))
    have hsparse (i : ℕ) (hi : i < k) (K : AddSubgroup H) (hh : Nat.card K < 2 ^ (i + 1) * p)
        (z : H) : #{u ∈ slice H D s | u - z ∈ K} ≤ c * q * r * (i + 1) := by
      obtain ⟨J, W, _, hj, hu, hc, hd'⟩ :=
        lift_coset H D s _ (filter_subset (fun u => u - z ∈ K) _)
          K (fun u hu v hv => by
            simpa using K.sub_mem (mem_filter.mp hu).2 (mem_filter.mp hv).2)
      rw [← hc]
      exact ih i hi W (deg_subset hab hu) (deg_subset hba hu) (hu.trans hw) J hd'
        (Or.inl (hj.trans_lt hh))
    have := slice_card_le H A x
    have := slice_card_le H B (s - x)
    have hex : ∀ y : H, q • y = 0 := fun y => Subtype.ext (he y.val)
    rw [Nat.card_eq_fintype_card] at hk
    rw [← ht] at hbig
    rcases le_total #(slice H A x) #(slice H B (s - x)) with hl | hl
    · exact force_large _ _ _ q r k p c hq hex hxy hr hx hl h₁ hc (by omega) hbig hsparse
    · exact force_large _ _ _ q r k p c hq hex (by omega) hr hy hl h₂ hc (by omega) hbig hsparse

-- Labels absent from a critical slice lie in one coset of its period group.
omit [DecidableEq G] in
private theorem period_coset (X Y U : Finset G) (h : Fintype.card G ≤ #X + #Y)
    (hx : 0 < #X) (hy : 0 < #Y) (hne : U.Nonempty)
    (hu : ∀ i ∈ U, ∀ a ∈ X, i - a ∉ Y) :
    ∃ K : AddSubgroup G, (∀ i ∈ U, ∀ j ∈ U, i - j ∈ K) ∧
      Nat.card K ≤ min #X #Y ∧ 2 * Nat.card K ≤ Fintype.card G := by
  classical
  let K := AddAction.stabilizer G X
  have exact_cover (i : G) (hi : i ∈ U) : #{b ∈ Yᶜ | i - b ∉ X} = 0 ∧
      #X + #Y = Fintype.card G := by
    have ht := holes_bound X Y i
    have hz : reps X Y i = 0 := card_eq_zero.mpr
      (filter_eq_empty_iff.mpr (hu i hi))
    omega
  refine ⟨K, ?_, ?_⟩
  · intro i hi j hj
    refine AddAction.mem_stabilizer_finset'.mpr fun a ha => ?_
    change i - j + a ∈ X
    rw [sub_add_eq_add_sub, ← sub_sub_eq_add_sub]
    exact not_not.mp (filter_eq_empty_iff.mp (card_eq_zero.mp (exact_cover i hi).1)
      (mem_compl.mpr (hu j hj a ha)))
  obtain ⟨i, hi⟩ := hne
  obtain ⟨x, hx⟩ := card_pos.mp hx
  obtain ⟨y, hy⟩ := card_pos.mp hy
  let _ := Fintype.ofFinite K
  have hX : #(K : Set G).toFinset ≤ #X :=
    card_le_card_of_injOn (· + x) (fun _ hg =>
      AddAction.mem_stabilizer_finset'.mp (Set.mem_toFinset.mp hg) hx) (add_left_injective x).injOn
  have hY : #(K : Set G).toFinset ≤ #Xᶜ := by
    refine card_le_card_of_injOn (· + (i - y)) ?_ (add_left_injective _).injOn
    intro g hg
    refine mem_compl.mpr fun hg' => hu i hi (i - y) ?_ (by rwa [sub_sub_cancel])
    exact (AddAction.mem_stabilizer_finset.mp (Set.mem_toFinset.mp hg) _).mp hg'
  rw [card_compl] at hY
  have hk : Nat.card K = #(K : Set G).toFinset := by simp [Nat.card_eq_fintype_card]
  have := (exact_cover i hi).2
  omega

-- Select a smallest subgroup on which the label count still violates the
-- local estimate. The cap on the subgroup order is essential at the first step.
omit [Fintype G] [DecidableEq G] in
private theorem concentrate (A S : Finset G) (r : ℕ) (L : AddSubgroup G)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i - j ∈ L)
    (hm : 50331648 * r ^ 2 * #A < #S ^ 3) :
    ∃ (H : AddSubgroup G) (T : Finset G), H ≤ L ∧ T ⊆ S ∧
      (∀ i ∈ T, ∀ j ∈ T, i - j ∈ H) ∧
      50331648 * r ^ 2 * min #A (32768 * Nat.card H) < #T ^ 3 ∧
      ∀ J : AddSubgroup G, J ≤ H → Nat.card J < Nat.card H → ∀ W ⊆ T,
        (∀ i ∈ W, ∀ j ∈ W, i - j ∈ J) →
        #W ^ 3 ≤ 50331648 * r ^ 2 * min #A (32768 * Nat.card J) := by
  classical
  let P (n : ℕ) := ∃ (H : AddSubgroup G) (T : Finset G), Nat.card H = n ∧ H ≤ L ∧ T ⊆ S ∧
    (∀ i ∈ T, ∀ j ∈ T, i - j ∈ H) ∧
    50331648 * r ^ 2 * min #A (32768 * Nat.card H) < #T ^ 3
  have hp : ∃ n, P n := ⟨_, L, S, rfl, le_rfl, Subset.rfl, hd,
    (Nat.mul_le_mul_left _ (min_le_left _ _)).trans_lt hm⟩
  obtain ⟨H, T, hn, hL, ht, hd', hb⟩ := Nat.find_spec hp
  refine ⟨H, T, hL, ht, hd', hb, ?_⟩
  intro J hj hlt W hw hg
  by_contra! hbig
  rw [hn] at hlt
  exact Nat.find_min hp hlt ⟨J, W, rfl, hj.trans hL, hw.trans ht, hg, hbig⟩

-- A critical slice can have genuinely absent labels. Minimality bounds their
-- count since their period group reduces the capped order by at least half.
omit [Fintype G] in
private theorem retain (H : AddSubgroup G) [Fintype H] (A T : Finset G) (s : G)
    (X Y : Finset H) (r : ℕ) (h : Fintype.card H ≤ #X + #Y)
    (hx : 0 < #X) (hy : 0 < #Y) (ht : #(slice H T s) = #T)
    (hm : 65536 * min #X #Y ≤ #A)
    (hb : 50331648 * r ^ 2 * min #A (32768 * Nat.card H) < #T ^ 3)
    (hmin : ∀ J : AddSubgroup G, J ≤ H → Nat.card J < Nat.card H → ∀ W ⊆ T,
      (∀ i ∈ W, ∀ j ∈ W, i - j ∈ J) →
      #W ^ 3 ≤ 50331648 * r ^ 2 * min #A (32768 * Nat.card J)) :
    #T ≤ 8 * #(slice H T s ∩ (X + Y)) := by
  classical
  let U := slice H T s \ (X + Y)
  have hc : #U + #(slice H T s ∩ (X + Y)) = #T :=
    (card_sdiff_add_card_inter _ _).trans ht
  by_contra! hn
  obtain ⟨K, hk, hk₁, hk₂⟩ := period_coset X Y U h hx hy (card_pos.mp (by omega)) (by
    intro i hi a ha hei
    exact (mem_sdiff.mp hi).2 (mem_add.mpr ⟨a, ha, i - a, hei, add_sub_cancel _ _⟩))
  obtain ⟨J, W, hj, he, hw, hw', hg⟩ := lift_coset H T s U sdiff_subset K hk
  rw [← Nat.card_eq_fintype_card] at hk₂
  have hv := hmin J hj (by have := Nat.card_pos (α := H); omega) W hw hg
  rw [hw', he] at hv
  have hh := Nat.mul_le_mul_left (50331648 * r ^ 2)
    (show 2 * min #A (32768 * Nat.card K) ≤ min #A (32768 * Nat.card H) by omega)
  rw [mul_left_comm] at hh
  have hu := Nat.pow_le_pow_left (show 7 * #T ≤ 8 * #U by omega) 3
  rw [mul_pow, mul_pow] at hu
  omega

-- First find a subgroup of small-loss shifts. Then minimize within it.
private theorem critical_step (A B D : Finset G) (r : ℕ)
    (h : Fintype.card G ≤ #A + #B) (hab : Deg A B D r) (hba : Deg B A D r)
    (hw : D ⊆ A + B) (hd : 2 * r < #D) (hb : 3221225472 * r ^ 2 * #A < #D ^ 3) :
    ∃ (H : AddSubgroup G) (X Y V : Finset H), Nat.card H ≤ #X + #Y ∧
      Deg X Y V r ∧ Deg Y X V r ∧ V ⊆ X + Y ∧ min #X #Y < #A ∧
      2 * r < #V ∧ 3221225472 * r ^ 2 * min #X #Y < #V ^ 3 := by
  classical
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < #D by omega)
  obtain ⟨a, ha, b, hy, he⟩ := mem_add.mp (hw hz)
  have hr : 0 < r := (card_pos.mpr ⟨b, mem_filter.mpr ⟨hy, he.symm ▸ hz⟩⟩).trans_le (hab a ha)
  have hp := card_pos.mpr ⟨a, ha⟩
  have hle := labels_le A B D r h hab hp
  have hlarge := many_labels r #A #D (by omega) (by
    simp only [mul_assoc] at hb ⊢
    omega)
  obtain ⟨S, hs, hc, hl⟩ := many_small_shifts A B D r hr hp h hab
  obtain ⟨P, L, hP, hsize, hg, hL⟩ :=
    bounded_pack A B D S r 4096 (by decide) hp h (deg_subset hab hs) (deg_subset hba hs)
      hr hlarge hc hl hb
  have hmass : 50331648 * r ^ 2 * #A < #P ^ 3 := by
    have := Nat.pow_le_pow_left (show #D ≤ 4 * #P by omega) 3
    rw [mul_pow] at this
    simp only [mul_assoc] at hb ⊢
    omega
  obtain ⟨H, T, hj, ht, hdiff, hbad, hmin⟩ := concentrate A P r L hg hmass
  let _ := Fintype.ofFinite H
  have hpos : 0 < #T := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at hbad
  have htH : #T ≤ Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    rw [← slice_card H T w (fun i hi => hdiff i hi w hw)]
    exact card_le_univ _
  have hmany := many_labels r (min #A (32768 * Nat.card H)) #T
    (by have := card_le_card (ht.trans (hP.trans hs)); omega) (by
      simp only [mul_assoc] at hbad ⊢
      omega)
  have hsub := ht.trans (hP.trans hs)
  obtain ⟨X, Y, R, s, hxy, hx, hy, h₁, h₂, rfl, hcard, hm⟩ :=
    restrict_coset A B T r 4096 0 h (deg_subset hab hsub) (deg_subset hba hsub)
      (by omega) hpos H hdiff (fun g h => hL g (hj h)) (by decide) (fun _ => hsub.trans hw)
  let V := slice H T s ∩ (X + Y)
  have hv : #T ≤ 8 * #V := retain H A T s X Y r hxy hx hy hcard hm hbad hmin
  refine ⟨H, X, Y, V, by rwa [Nat.card_eq_fintype_card], deg_subset h₁ inter_subset_left,
    deg_subset h₂ inter_subset_left, inter_subset_right, by omega, by omega, ?_⟩
  have hbound : 32768 * min #X #Y ≤ min #A (32768 * Nat.card H) := by
    rw [Nat.card_eq_fintype_card]
    have := card_le_univ X
    omega
  have hpow := Nat.pow_le_pow_left hv 3
  rw [mul_pow] at hpow
  nlinarith only [hpow, hbad, Nat.mul_le_mul_left (50331648 * r ^ 2) hbound]

private theorem critical_bound (n r : ℕ) (A B D : Finset G)
    (h : Fintype.card G ≤ #A + #B) (hab : Deg A B D r) (hba : Deg B A D r)
    (hw : D ⊆ A + B) (hd : 2 * r < #D) (hn : min #A #B ≤ n) :
    #D ^ 3 ≤ 3221225472 * r ^ 2 * min #A #B := by
  classical
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_contra! hb
    have step : ∃ (H : AddSubgroup G) (X Y V : Finset H), Nat.card H ≤ #X + #Y ∧
        Deg X Y V r ∧ Deg Y X V r ∧ V ⊆ X + Y ∧ min #X #Y < min #A #B ∧
        2 * r < #V ∧ 3221225472 * r ^ 2 * min #X #Y < #V ^ 3 := by
      rcases le_total #A #B with ha | ha
      · rw [min_eq_left ha] at hb ⊢
        exact critical_step A B D r h hab hba hw hd hb
      · rw [min_eq_right ha] at hb ⊢
        rw [add_comm A B] at hw
        exact critical_step B A D r (by omega) hba hab hw hd hb
    obtain ⟨H, X, Y, V, hxy, hr, hc, hv, hm, hl, hu⟩ := step
    let _ := Fintype.ofFinite H
    rw [Nat.card_eq_fintype_card] at hxy
    exact hu.not_ge (ih _ (hm.trans_le hn) X Y V hxy hr hc hv hl le_rfl)

section

variable {V : Type*} [AddCommGroup V]

private def avg (q : ℕ) (s : V) (f : V → ℚ) (x : V) :=
  (∑ i ∈ range q, f (x + i • s)) / (q : ℚ)

-- Positive increments along the two arcs control oscillation from the base point.
private theorem orbit_osc (q : ℕ) (u v : ℕ → ℚ) (hu : u q = u 0)
    (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u (i + 1) - u i ≤ v i) (j : ℕ) (hj : j < q) :
    (u j - u 0) ^ 2 ≤ (∑ i ∈ range q, v i) ^ 2 := by
  have arc (k n : ℕ) : u (k + n) - u k ≤ ∑ i ∈ range n, v (k + i) := by
    have h := sum_le_sum (s := range n) fun i _ => hd (k + i)
    simpa only [add_assoc, sum_range_sub (fun i => u (k + i)), add_zero] using h
  have hp := arc 0 j
  simp only [zero_add] at hp
  have hn := arc j (q - j)
  rw [Nat.add_sub_of_le hj.le, hu] at hn
  have he := sum_range_add v j (q - j)
  rw [Nat.add_sub_of_le hj.le] at he
  have := sum_nonneg (s := range j) fun i _ => hv i
  have := sum_nonneg (s := range (q - j)) fun i _ => hv (j + i)
  apply sq_le_sq' <;> linarith

private theorem increment_bound (a b e w c c' : ℚ) (hb : 0 ≤ b) (he : 0 ≤ e) (hw : 0 ≤ w)
    (hc : 0 ≤ c) (hc' : c ≤ c') (hstep : c ^ 2 + 1 ≤ c' ^ 2)
    (ha : a ≤ 1 / 4) (h : a ≤ c * b + w + (b + e) ^ 2) : a ≤ c' * b + (w + e) := by
  have h1 : 1 ≤ c' := le_of_sq_le_sq (by nlinarith) (hc.trans hc')
  have hp := mul_le_mul_of_nonneg_right hc' hb
  have hn := mul_nonneg hc hb
  by_cases hle : a ≤ c * b + w
  · linarith
  have hs : a ^ 2 ≤ (c * b + w) ^ 2 + (b + e) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right
      (show a + (c * b + w) ≤ 1 by linarith) (sub_nonneg.mpr (le_of_not_ge hle)), h]
  apply le_of_sq_le_sq _ (by linarith)
  nlinarith only [hs, mul_le_mul_of_nonneg_right hstep (sq_nonneg b),
    mul_le_mul_of_nonneg_right hp hw, mul_nonneg hw he,
    mul_le_mul_of_nonneg_right h1 (mul_nonneg hb he)]

-- Averaging raises the potential by the variance on the orbit. Bound this
-- variance by the square of the total positive increments, then use the
-- scalar inequality to update the coefficient of the common boundary.
private theorem avg_step (q : ℕ) (s : V) (f b e w : V → ℚ) (c c' : ℚ) (hq : 0 < q)
    (hs : q • s = 0) (hc : 0 ≤ c) (hc' : c ≤ c') (hstep : c ^ 2 + 1 ≤ c' ^ 2)
    (hb : ∀ x, 0 ≤ b x) (he : ∀ x, 0 ≤ e x)
    (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, f x * (1 - f x) ≤ (q : ℚ) * (c * b x + w x))
    (hd : ∀ x, f (x + s) - f x ≤ b x + e x) (x : V) :
    avg q s f x * (1 - avg q s f x) ≤
      (q : ℚ) * (c' * avg q s b x + (avg q s w x + avg q s e x)) := by
  let S (v : V → ℚ) := ∑ i ∈ range q, v (x + i • s)
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hu : avg q s f x * (q : ℚ) = S f := div_mul_cancel₀ _ hq'.ne'
  have hv (j : ℕ) (hj : j ∈ range q) :
      f (x + j • s) * (1 - 2 * f x) + f x ^ 2 ≤
        (q : ℚ) * (c * b (x + j • s) + w (x + j • s)) + (S b + S e) ^ 2 := by
    have h := orbit_osc q (fun i => f (x + i • s))
      (fun i => b (x + i • s) + e (x + i • s)) (by simp [hs])
      (fun i => add_nonneg (hb _) (he _)) (fun i => by
        simpa only [succ_nsmul, ← add_assoc] using hd (x + i • s)) j (mem_range.mp hj)
    rw [sum_add_distrib, zero_smul, add_zero] at h
    unfold S
    nlinarith only [hp (x + j • s), h]
  have h := sum_le_sum hv
  rw [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul, sum_add_distrib,
    ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h
  change S f * _ + _ ≤ (q : ℚ) * (c * S b + S w) + _ at h
  rw [← hu] at h
  have hscale (a : ℚ) (u v : V → ℚ) :
      (q : ℚ) * (a * avg q s b x + (avg q s u x + avg q s v x)) = a * S b + (S u + S v) := by
    unfold avg S
    simp only [mul_add, mul_left_comm (q : ℚ) a, mul_div_cancel₀ _ hq'.ne']
  rw [hscale]
  refine increment_bound _ _ _ _ c c' (sum_nonneg fun _ _ => hb _)
    (sum_nonneg fun _ _ => he _) (sum_nonneg fun _ _ => hw _) hc hc' hstep ?_ ?_
  · nlinarith [sq_nonneg (2 * avg q s f x - 1)]
  · apply le_of_mul_le_mul_left _ hq'
    nlinarith only [h, mul_nonneg hq'.le (sq_nonneg (avg q s f x - f x))]

private theorem avg_total [Fintype V] (q : ℕ) (s : V) (f : V → ℚ) (hq : 0 < q) :
    ∑ x, avg q s f x = ∑ x, f x := by
  have h (i : ℕ) : ∑ x, f (x + i • s) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight (i • s)) f
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  simp only [h, sum_const, card_range, nsmul_eq_mul]
  rw [mul_comm _ (∑ x, f x), mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hq.ne'), mul_one]

private theorem avg_period (q : ℕ) (s : V) (f : V → ℚ) (hs : q • s = 0)
    (H : AddSubgroup V) (hp : ∀ g ∈ H, ∀ x, f (x + g) = f x) :
    ∀ g ∈ H ⊔ AddSubgroup.zmultiples s, ∀ x, avg q s f (x + g) = avg q s f x := by
  have h : Function.Periodic (avg q s f) s := by
    intro x
    have eq := sum_range_sub (fun i => f (x + i • s)) q
    rw [sum_sub_distrib, hs, zero_smul, sub_self] at eq
    simp only [succ_nsmul, ← add_assoc, add_right_comm x _ s] at eq
    exact congrArg (· / (q : ℚ)) (sub_eq_zero.mp eq)
  intro g hg
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hg
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  intro x
  rw [← add_assoc, h.zsmul n]
  simp only [avg, add_right_comm x y, hp y hy]

private theorem avg_drop (q : ℕ) (s t : V) (f b e : V → ℚ)
    (hd : ∀ x, f (x + t) - f x ≤ b x + e x) (x : V) :
    avg q s f (x + t) - avg q s f x ≤ avg q s b x + avg q s e x := by
  unfold avg
  rw [← sub_div, ← add_div, ← sum_sub_distrib, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  rw [add_right_comm x t]
  exact hd _

end

omit [Fintype G] [DecidableEq G] in
private theorem avg_pos (q : ℕ) (s : G) {f : G → ℚ} (h : ∀ x, 0 ≤ f x) (x : G) :
    0 ≤ avg q s f x :=
  div_nonneg (sum_nonneg fun _ _ => h _) (Nat.cast_nonneg _)

-- f is the smoothed indicator. The common boundary b has one budget,
-- while w accumulates errors from the chosen directions only.
private def Smooth (A B : Finset G) (z : G) (q d : ℕ) (c : ℚ) (H : AddSubgroup G)
    (n : ℕ) : Prop :=
  ∃ f b w : G → ℚ, (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ b x) ∧ (∀ x, 0 ≤ w x) ∧
    (∑ x, f x) = #A ∧ (∑ x, b x) ≤ (d : ℚ) + reps A B z ∧ (∑ x, w x) = n ∧
    (∀ g ∈ H, ∀ x, f (x + g) = f x) ∧
    (∀ x, f x * (1 - f x) ≤ (q : ℚ) * (c * b x + w x)) ∧
    ∀ t : G, ∃ e : G → ℚ, (∀ x, 0 ≤ e x) ∧ (∑ x, e x) = reps A B t ∧
      ∀ x, f (x + (t - z)) - f x ≤ b x + e x

private theorem smooth_start (A B : Finset G) (z : G) (q d : ℕ) (c : ℚ) (hc : 0 ≤ c)
    (h : Fintype.card G ≤ #A + #B + d) : Smooth A B z q d c ⊥ 0 := by
  let I (S : Finset G) (x : G) : ℚ := if x ∈ S then 1 else 0
  have pos (S : Finset G) (x : G) : 0 ≤ I S x := by
    unfold I
    split <;> simp
  have total (S : Finset G) (e : G ≃ G) : ∑ x, I S (e x) = (#S : ℚ) := by
    rw [Equiv.sum_comp e (I S)]
    simp [I]
  let U := {y ∈ Bᶜ | z - y ∉ A}
  refine ⟨I A, fun x => I U (z - x), fun _ => 0, pos A, fun _ => pos U _, fun _ => le_rfl,
    total A (Equiv.refl _), ?_, by simp, by simp, ?_, ?_⟩
  · have : #U ≤ d + reps A B z := by
      unfold U
      have := holes_bound A B z
      omega
    exact (total U (Equiv.subLeft z)).le.trans (by exact_mod_cast this)
  · intro x
    have := mul_nonneg (Nat.cast_nonneg (α := ℚ) q) (mul_nonneg hc (pos U (z - x)))
    have hz : I A x * (1 - I A x) = 0 := by
      unfold I
      split <;> simp
    simpa only [hz, add_zero] using this
  · intro t
    refine ⟨fun x => I {y ∈ A | t - y ∈ B} (x + (t - z)), fun _ => pos _ _,
      total _ (Equiv.addRight _), ?_⟩
    intro x
    have he : t - (x + (t - z)) = z - x := by
      rw [add_comm x, ← sub_sub, sub_sub_cancel]
    simp only [I, U, mem_filter, mem_compl, he, sub_sub_cancel]
    split_ifs <;> grind

private theorem smooth_grow {A B : Finset G} {z : G} {q d n : ℕ} {c c' : ℚ} {H : AddSubgroup G}
    (h : Smooth A B z q d c H n) (hq : 0 < q) (t : G) (hs : q • (t - z) = 0)
    (hc : 0 ≤ c) (hc' : c ≤ c') (hstep : c ^ 2 + 1 ≤ c' ^ 2) :
    Smooth A B z q d c' (H ⊔ AddSubgroup.zmultiples (t - z)) (n + reps A B t) := by
  obtain ⟨f, b, w, hf, hb, hw, ha, hu, hn, hi, hp, hd⟩ := h
  obtain ⟨e, he, ht, hd'⟩ := hd t
  let M := avg q (t - z)
  refine ⟨M f, M b, fun x => M w x + M e x, avg_pos _ _ hf, avg_pos _ _ hb,
    fun x => add_nonneg (avg_pos _ _ hw x) (avg_pos _ _ he x), ?_, ?_, ?_,
    avg_period _ _ _ hs _ hi, avg_step q _ f b e w c c' hq hs hc hc' hstep hb he hw hp hd', ?_⟩
  · exact (avg_total _ _ _ hq).trans ha
  · exact (avg_total _ _ _ hq).le.trans hu
  · simp only [M, sum_add_distrib, avg_total _ _ _ hq, hn, ht, Nat.cast_add]
  · intro u
    obtain ⟨v, hv, hv', hdv⟩ := hd u
    exact ⟨M v, avg_pos _ _ hv, (avg_total _ _ _ hq).trans hv', avg_drop _ _ _ _ _ _ hdv⟩

private theorem smooth_mono {A B : Finset G} {z : G} {q d n : ℕ} {c c' : ℚ} {H : AddSubgroup G}
    (h : Smooth A B z q d c H n) (hc : c ≤ c') : Smooth A B z q d c' H n := by
  obtain ⟨f, b, w, hf, hb, hw, ha, hu, hn, hi, hp, hd⟩ := h
  exact ⟨f, b, w, hf, hb, hw, ha, hu, hn, hi, fun x =>
    (hp x).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_right hc (hb x)) _) (Nat.cast_nonneg _)), hd⟩

-- Every value repeats on its entire coset. Thus f ≤ 2/3, and summing
-- f(1-f) recovers at least one third of the original mass.
private theorem smooth_end {A B : Finset G} {z : G} {q d n R : ℕ} {H : AddSubgroup G}
    (h : Smooth A B z q d (2 * R) H n) (hh : 3 * #A ≤ 2 * Nat.card H) :
    #A ≤ 3 * q * (2 * R * (d + reps A B z) + n) := by
  classical
  obtain ⟨f, b, w, hf, _, _, ha, hu, hn, hi, hp, _⟩ := h
  let _ := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card] at hh
  have bound (x : G) : 3 * f x ≤ 2 := by
    have hx := sum_le_sum_of_subset_of_nonneg
      (subset_univ ((univ : Finset H).image (fun y : H => x + (y : G)))) (f := f)
      (fun y _ _ => hf y)
    rw [sum_image (fun _ _ _ _ e => Subtype.ext (add_left_cancel e)),
      sum_congr rfl (fun (y : H) _ => hi y y.property x), sum_const, card_univ,
      nsmul_eq_mul, ha] at hx
    have hh' : 3 * (#A : ℚ) ≤ 2 * Fintype.card H := by exact_mod_cast hh
    apply le_of_mul_le_mul_left _ (show (0 : ℚ) < Fintype.card H by
      exact_mod_cast Fintype.card_pos)
    rw [mul_left_comm, mul_comm _ (2 : ℚ)]
    exact (mul_le_mul_of_nonneg_left hx (by decide : (0 : ℚ) ≤ 3)).trans hh'
  have ht := sum_le_sum (s := univ) fun x _ =>
    show f x ≤ 3 * (q : ℚ) * (2 * R * b x + w x) by
      nlinarith only [hp x, mul_le_mul_of_nonneg_right (bound x) (hf x)]
  rw [ha, ← mul_sum, sum_add_distrib, ← mul_sum, hn] at ht
  have h' := ht.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left hu
      (show (0 : ℚ) ≤ 2 * R by positivity)) _) (by positivity))
  exact_mod_cast h'

-- Avoid irrational coefficients by taking the affine bound R + i/R.
open scoped Classical in
private theorem smooth_rank (A B D : Finset G) (z : G) (q d k R c : ℕ)
    (hq : 0 < q) (he : ∀ x : G, q • x = 0) (h : Fintype.card G ≤ #A + #B + d)
    (hR : 0 < R) (hk : k ≤ R ^ 2)
    (hout : ∀ i < k, ∀ H : AddSubgroup G, Nat.card H < 2 ^ (i + 1) →
      c * (k - i) < #{x ∈ D | x - z ∉ H}) :
    ∃ (H : AddSubgroup G) (n : ℕ), 2 ^ k ≤ Nat.card H ∧ c * n ≤ ∑ x ∈ D, reps A B x ∧
      Smooth A B z q d (2 * R) H n ∧ ((∑ x ∈ D, reps A B x) = 0 → n = 0) := by
  let v (i : ℕ) := (R : ℚ) + (i : ℚ) / R
  have hr : (0 : ℚ) < R := by exact_mod_cast hR
  have hv (i : ℕ) : (R : ℚ) ≤ v i := le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hr.le)
  have hm (i : ℕ) : v (i + 1) = v i + 1 / R := by
    simp [v, add_div, add_assoc]
  have hs (i : ℕ) : v i ≤ v (i + 1) := by
    rw [hm]
    exact le_add_of_nonneg_right (div_nonneg zero_le_one hr.le)
  have hinc (i : ℕ) : v i ^ 2 + 1 ≤ v (i + 1) ^ 2 := by
    rw [hm]
    have ht := mul_le_mul_of_nonneg_right (hv i) (div_nonneg zero_le_one hr.le)
    rw [mul_div_cancel₀ _ hr.ne'] at ht
    nlinarith only [ht, sq_nonneg (1 / (R : ℚ))]
  obtain ⟨H, n, hh, hn, hu⟩ := grow_rank D z c k 1 ⊥ (reps A B)
    (fun i H n => Smooth A B z q d (v i) H n ∧ ((∑ x ∈ D, reps A B x) = 0 → n = 0))
    (by simp) ⟨smooth_start _ _ _ _ _ _ (hr.le.trans (hv 0)) h, fun _ => rfl⟩
    (fun i _ _ _ h => ⟨smooth_mono h.1 (hs i), h.2⟩)
    (fun i _ _ _ h t ht _ =>
      ⟨smooth_grow h.1 hq t (he _) (hr.le.trans (hv i)) (hs i) (hinc i), fun h0 => by
        have := single_le_sum (f := reps A B) (fun _ _ => Nat.zero_le _) ht
        have := h.2 h0
        omega⟩)
    (fun i hi H hH => hout i hi H (by simpa using hH))
  refine ⟨H, n, by simpa using hh, hn, smooth_mono hu.1 ?_, hu.2⟩
  have ht : (k : ℚ) / R ≤ R := (div_le_iff₀ hr).mpr (by
    rw [← sq]
    exact_mod_cast hk)
  unfold v
  linarith

open scoped Classical in
/-- With bounded average degree and sufficiently many labels outside each small
coset, the smaller side is controlled by the deficit. Labels need not occur. -/
private theorem dispersed_deficit (A B D : Finset G) (q r k d R : ℕ) (hR : k ≤ R ^ 2) (hq : 0 < q)
    (he : ∀ x : G, q • x = 0) (h : Fintype.card G ≤ #A + #B + d)
    (hD : 0 < #D) (ha : #A ≤ #B)
    (ht : ∑ z ∈ D, reps A B z ≤ r * #A)
    (hk : Fintype.card G < 2 ^ (k + 1) ∨ 2 * #A < 2 ^ k)
    (hd : 2 * r ≤ #D)
    (hout : ∀ i < k, ∀ H : AddSubgroup G, Nat.card H < 2 ^ (i + 1) →
      ∀ z ∈ D, 32 * q * r * (k - i) < #{x ∈ D | x - z ∉ H}) :
    #A ≤ 16 * q * R * d := by
  classical
  by_contra! hbig
  obtain ⟨z, hz, hhalf, hmin⟩ := light_center A B D r hD hd ht
  have hholes := holes_bound A B z
  have hk' : 0 < k := by
    by_contra! hn
    simp only [show k = 0 by omega, pow_zero, zero_add, pow_one] at hk
    omega
  -- Cap the scale so the least represented label costs at most #A / (32q)
  -- even after charging it once per unit of the boundary coefficient.
  let u := min k R
  have hu' : k ≤ u ^ 2 := by
    rw [show u = min k R from rfl, min_pow]
    exact le_min (Nat.le_self_pow (by decide) _) hR
  have hu : 0 < u := (Nat.pow_pos_iff.mp (hk'.trans_le hu')).resolve_right (by decide)
  have hsize := (hout 0 hk' ⊥ (by simp) z hz).trans_le (card_filter_le _ _)
  rw [Nat.sub_zero] at hsize
  obtain ⟨H, n, hh, hn, hs, hzero⟩ := smooth_rank A B D z q d k u (32 * q * r) hq he h hu hu'
    (fun i hi H hH => hout i hi H hH z hz)
  have hcard : 3 * #A ≤ 2 * Nat.card H := by
    rcases hk with hk | hk
    · rw [pow_succ'] at hk
      by_cases heq : H = ⊤
      · rw [heq, AddSubgroup.card_top, Nat.card_eq_fintype_card]
        omega
      have := double_card (lt_top_iff_ne_top.mpr heq)
      rw [AddSubgroup.card_top, Nat.card_eq_fintype_card (α := G)] at this
      omega
    · omega
  have hz' : 32 * q * u * reps A B z ≤ #A := by
    apply Nat.le_of_mul_le_mul_left _ hD
    have hu'' : 32 * q * r * u ≤ #D :=
      (Nat.mul_le_mul_left (32 * q * r) (min_le_left k R)).trans hsize.le
    linarith only [Nat.mul_le_mul_right #A hu'', Nat.mul_le_mul_left (32 * q * u) hmin]
  have hn' : 32 * q * n ≤ #A := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [hzero (by simpa only [zero_mul, Nat.le_zero] using ht), mul_zero]
      exact Nat.zero_le _
    apply Nat.le_of_mul_le_mul_left _ hr
    linarith only [hn.trans ht]
  have hd' : 16 * q * u * d < #A :=
    (Nat.mul_le_mul_right d (Nat.mul_le_mul_left (16 * q) (min_le_right k R))).trans_lt hbig
  nlinarith only [smooth_end hs hcard, hz', hn', hd']

-- Every paired block has nonnegative deficit. Reapply the estimate at any
-- smaller scale allowed by the actual minority size in the block.
open scoped Classical in
private theorem block_sizes (X Y D : Finset G) (q r j : ℕ) (hq : 0 < q)
    (he : ∀ x : G, q • x = 0) (hle : #X ≤ #Y) (hdeg : Deg X Y D r)
    (hk : Fintype.card G < 2 ^ (j + 1) ∨ 2 * #X < 2 ^ j) (hD : 0 < #D) (hd : 2 * r ≤ #D)
    (hout : ∀ i < j, ∀ K : AddSubgroup G, Nat.card K < 2 ^ (i + 1) →
      ∀ z ∈ D, 32 * q * r * (j - i) < #{x ∈ D | x - z ∉ K}) :
    #X + #Y ≤ Fintype.card G ∧ ∀ R : ℕ, j ≤ R ^ 2 ∨ 2 * #X < 2 ^ (R ^ 2) →
      #X ≤ 16 * q * R * (Fintype.card G - (#X + #Y)) := by
  let e := Fintype.card G - (#X + #Y)
  have bound (R : ℕ) (hR : j ≤ R ^ 2 ∨ 2 * #X < 2 ^ (R ^ 2)) :
      #X ≤ 16 * q * R * e := by
    let i := min j (R ^ 2)
    have hi : i ≤ j := min_le_left _ _
    have hki : Fintype.card G < 2 ^ (i + 1) ∨ 2 * #X < 2 ^ i := by
      unfold i
      by_cases h : j ≤ R ^ 2
      · rwa [min_eq_left h]
      · rw [min_eq_right (le_of_not_ge h)]
        exact Or.inr (hR.resolve_left h)
    refine dispersed_deficit X Y D q r i e R (min_le_right _ _) hq he
      (by unfold e; omega) hD hle (total_reps _ _ _ _ hdeg) hki hd ?_
    intro u hu K hK z hz
    exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hi u)).trans_lt
      (hout u (hu.trans_le hi) K hK z hz)
  refine ⟨?_, bound⟩
  by_contra! hn
  have := card_le_univ Y
  have hu := bound j (Or.inl (Nat.le_self_pow (by decide) _))
  rw [show e = 0 from Nat.sub_eq_zero_of_le hn.le, mul_zero] at hu
  omega

-- Minimize the scale after charging for each discarded label.
omit [Fintype G] [DecidableEq G] in
private theorem carrier (D : Finset G) (k c : ℕ) :
    ∃ (j : ℕ) (H : AddSubgroup G) (T : Finset G), j ≤ k ∧ T ⊆ D ∧
      #D + c * j ≤ #T + c * k ∧ (j = k ∨ Nat.card H < 2 ^ (j + 1)) ∧
      (∀ x ∈ T, ∀ y ∈ T, x - y ∈ H) ∧
      ∀ i < j, ∀ K : AddSubgroup G, Nat.card K < 2 ^ (i + 1) →
        ∀ U ⊆ T, (∀ x ∈ U, ∀ y ∈ U, x - y ∈ K) → #U + c * (j - i) < #T := by
  classical
  let P (i : ℕ) := ∃ (K : AddSubgroup G) (U : Finset G), U ⊆ D ∧
    #D + c * i ≤ #U + c * k ∧ (i = k ∨ Nat.card K < 2 ^ (i + 1)) ∧
    ∀ x ∈ U, ∀ y ∈ U, x - y ∈ K
  have hk' : P k := ⟨⊤, D, Subset.rfl, le_rfl, Or.inl rfl, by simp⟩
  have h : ∃ i, P i := ⟨k, hk'⟩
  obtain ⟨H, T, hs, ht, hj, hd⟩ := Nat.find_spec h
  refine ⟨_, H, T, Nat.find_min' h hk', hs, ht, hj, hd, ?_⟩
  intro i hi K hk U hu he
  by_contra! hn
  apply Nat.find_min h hi
  refine ⟨K, U, hu.trans hs, ?_, Or.inr hk, he⟩
  rw [Nat.mul_sub] at hn
  have := Nat.mul_le_mul_left c hi.le
  omega

omit [Fintype G] in
private theorem slice_shift (H : AddSubgroup G) [Fintype H] (A : Finset G) {x y : G}
    (h : x - y ∈ H) : #(slice H A x) = #(slice H A y) := by
  let e := Equiv.addLeft (⟨x - y, h⟩ : H)
  exact card_equiv e (by
    intro u
    simp only [slice, mem_filter, mem_univ, true_and, e, Equiv.coe_addLeft,
      AddSubgroup.coe_add, ← add_assoc, add_sub_cancel])

-- The global deficit pays for each individual coset pair, since the
-- deficit is constant on a coset and the other pairs have no surplus.
private theorem block_deficit (A B : Finset G) (H : AddSubgroup G) [Fintype H] (s : G) (d : ℕ)
    (h : Fintype.card G ≤ #A + #B + d)
    (hl : ∀ x, #(slice H A x) + #(slice H B (s - x)) ≤ Fintype.card H) (x : G) :
    Fintype.card H ≤ #(slice H A x) + #(slice H B (s - x)) + d := by
  let f (y : G) := #(slice H A y) + #(slice H B (s - y))
  let g (y : G) := Fintype.card H - f y
  have hsum : (∑ y, g y) + Fintype.card H * (#A + #B) = Fintype.card H * Fintype.card G := by
    have hf : ∑ y, f y = Fintype.card H * (#A + #B) := by
      unfold f
      exact sum_pair H A B s
    rw [← hf, ← sum_add_distrib, sum_congr rfl (fun y _ => Nat.sub_add_cancel (hl y)),
      sum_const, card_univ, smul_eq_mul, mul_comm]
  let t (u : H) := x + u.val
  have ht : Function.Injective t := fun _ _ he => Subtype.ext (add_left_cancel he)
  have ge (u : H) : g (t u) = g x := by
    have hh : t u - x ∈ H := by simp [t]
    have hh' : s - t u - (s - x) ∈ H := by simpa using H.neg_mem hh
    unfold g f
    rw [slice_shift H A hh, slice_shift H B hh']
  have hg := sum_le_sum_of_subset (subset_univ (univ.image t)) (f := g)
  rw [sum_image ht.injOn, sum_congr rfl (fun u _ => ge u), sum_const, card_univ, smul_eq_mul] at hg
  have := Nat.mul_le_mul_left (Fintype.card H) h
  rw [mul_add] at this
  have : g x ≤ d := Nat.le_of_mul_le_mul_left (by omega) (Fintype.card_pos (α := H))
  exact Nat.sub_le_iff_le_add'.mp this

-- Bootstrap a scale depending on the minority size down to one depending
-- only on the deficit.
private theorem shrink (a c d j l : ℕ) (hl : 2 * c * (l + 1) * d < 2 ^ (l ^ 2))
    (hb : ∀ i : ℕ, j ≤ i ^ 2 ∨ 2 * a < 2 ^ (i ^ 2) → a ≤ c * i * d) : a ≤ c * l * d := by
  have hpow (i : ℕ) (hi : l ≤ i) : 2 * c * (i + 1) * d < 2 ^ (i ^ 2) := by
    induction i, hi using Nat.le_induction with
    | base => exact hl
    | succ i _ ih =>
      refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show i ^ 2 + 1 ≤ (i + 1) ^ 2 by nlinarith))
      rw [pow_succ]
      linarith only [ih, Nat.zero_le (c * i * d)]
  have hp : ∃ i, a ≤ c * i * d := ⟨j, hb j (Or.inl (Nat.le_self_pow (by decide) _))⟩
  have ha := Nat.find_spec hp
  by_cases hs : Nat.find hp ≤ l
  · exact ha.trans (Nat.mul_le_mul_right d (Nat.mul_le_mul_left _ hs))
  have hsmall := hpow (Nat.find hp - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hp), mul_assoc 2 c, mul_assoc 2] at hsmall
  exact (Nat.find_min hp (by omega : Nat.find hp - 1 < Nat.find hp)
    (hb _ (Or.inr (by omega)))).elim

-- Select the majority side of every paired coset in its entirety.
private theorem round_cut (A B : Finset G) (H : AddSubgroup G) [Fintype H] (s : G) (c d : ℕ)
    (h : Fintype.card G ≤ #A + #B + d)
    (hl : ∀ x, min #(slice H A x) #(slice H B (s - x)) +
      c * (#(slice H A x) + #(slice H B (s - x))) ≤ c * Fintype.card H) :
    ∃ P Q : Finset G, #(A \ P) + #(B \ Q) ≤ c * d ∧
      ∀ a b, a + b - s ∈ H → (a ∈ P ↔ b ∉ Q) := by
  classical
  let P := univ.filter fun x => #(slice H B (s - x)) ≤ #(slice H A x)
  let Q := univ.filter fun y => s - y ∉ P
  have hp {x y : G} (he : x - y ∈ H) : x ∈ P ↔ y ∈ P := by
    have hh : (s - x) - (s - y) ∈ H := by simpa using H.neg_mem he
    simp only [P, mem_filter, mem_univ, true_and, slice_shift H A he, slice_shift H B hh]
  refine ⟨P, Q, ?_, fun a b he => ?_⟩
  · have pair (x : G) :
        #(slice H (A \ P) x) + #(slice H (B \ Q) (s - x)) +
        c * (#(slice H A x) + #(slice H B (s - x))) ≤ c * Fintype.card H := by
      have h₁ (u : H) : x + u.val ∈ P ↔ x ∈ P := hp (by simp)
      have h₂ (u : H) : s - x + u.val ∈ Q ↔ x ∉ P := by
        simp only [Q, mem_filter, mem_univ, true_and]
        exact not_congr (hp (by
          rw [← sub_sub, sub_sub_cancel, sub_right_comm, sub_self, zero_sub]
          exact H.neg_mem u.property))
      have hx : x ∈ P ↔ #(slice H B (s - x)) ≤ #(slice H A x) := by simp [P]
      have hu := hl x
      by_cases hx' : x ∈ P
      · rw [min_eq_right (hx.mp hx')] at hu
        simpa [slice, h₁, h₂, hx'] using hu
      · rw [min_eq_left (le_of_not_ge (mt hx.mpr hx'))] at hu
        simpa [slice, h₁, h₂, hx'] using hu
    have ht := sum_le_sum (s := univ) fun x _ => pair x
    rw [sum_add_distrib, ← mul_sum, sum_pair, sum_pair, sum_const, card_univ, smul_eq_mul] at ht
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := H))
    nlinarith only [ht, Nat.mul_le_mul_left (c * Fintype.card H) h]
  · simp only [Q, mem_filter, mem_univ, true_and, not_not]
    exact hp (by rwa [sub_sub_eq_add_sub])

end Cslib.MissingSums

namespace Cslib

open MissingSums in
/-- Stability for the bipartite graph on two copies of a finite abelian group
with edges `a + b ∈ D`. Suppose `q` annihilates the group. Select `A` and `B` of
combined size at least the group order minus `d`, inducing maximum degree at most
`r`. Choose a binary scale `k` for the group order or twice the smaller side,
and a scale `l` with `32 * q * (l + 1) * d < 2 ^ (l ^ 2)`. For fixed `q` one can
take `l` of order the square root of the logarithm of `2 + d`.

Given at least `32 * q * r * k + 2 * r` labels, discard at most `32 * q * r * k`.
For the remaining labels `T`, there is an independent set `P, Q` missing at most
`16 * q * l * d` selected vertices. It takes exactly one endpoint of every
remaining edge. Whenever `0 < r` or `D.Nonempty`, `T` is nonempty, so each
remaining label's perfect matching makes `(P, Q)` a maximum independent set; for
`D = ∅` the graph is edgeless and `(univ, univ)` is already maximum. -/
public theorem haar_stability {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B D : Finset G) (q r k l d : ℕ) (hq : 0 < q)
    (he : ∀ x : G, q • x = 0) (h : Fintype.card G ≤ #A + #B + d)
    (hab : ∀ a ∈ A, #{b ∈ B | a + b ∈ D} ≤ r)
    (hba : ∀ b ∈ B, #{a ∈ A | b + a ∈ D} ≤ r)
    (hk : Fintype.card G < 2 ^ (k + 1) ∨ 2 * min #A #B < 2 ^ k)
    (hl : 32 * q * (l + 1) * d < 2 ^ (l ^ 2))
    (hd : 32 * q * r * k + 2 * r ≤ #D) :
    ∃ T P Q : Finset G, T ⊆ D ∧ 2 * r ≤ #T ∧ #D ≤ #T + 32 * q * r * k ∧
      #(A \ P) + #(B \ Q) ≤ 16 * q * l * d ∧ ∀ a b, a + b ∈ T → (a ∈ P ↔ b ∉ Q) := by
  obtain ⟨j, H, T, hj, ht, hc, hk', hd', hsp⟩ := carrier D k (32 * q * r)
  have ht' : 2 * r ≤ #T := by omega
  rcases T.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · exact ⟨∅, univ, univ, ht, ht', by omega,
      by simp only [sdiff_eq_empty_iff_subset.mpr (subset_univ _), card_empty, add_zero,
        Nat.zero_le], by simp⟩
  classical
  let _ := Fintype.ofFinite H
  have hcard := slice_card H T s fun t h => hd' _ h _ hs
  have hout (i) (hi : i < j) (K : AddSubgroup H) (hK : Nat.card K < 2 ^ (i + 1))
      (z : H) (_hz : z ∈ slice H T s) :
      32 * q * r * (j - i) < #{x ∈ slice H T s | x - z ∉ K} := by
    obtain ⟨J, W, _, hJ, hu, hw, hw'⟩ :=
      lift_coset H T s _ (filter_subset (fun u => u - z ∈ K) _) K (fun u hu v hv => by
        simpa using K.sub_mem (mem_filter.mp hu).2 (mem_filter.mp hv).2)
    have := hsp i hi J (hJ.trans_lt hK) W hu hw'
    have := card_filter_add_card_filter_not (s := slice H T s) fun x => x - z ∈ K
    omega
  let N := Fintype.card H
  let C := 16 * q
  let Good (a b : ℕ) := a + b ≤ N ∧
    ∀ i : ℕ, j ≤ i ^ 2 ∨ 2 * a < 2 ^ (i ^ 2) → a ≤ C * i * (N - (a + b))
  have small (X Y : Finset H) (hle : #X ≤ #Y) (hdeg : Deg X Y (slice H T s) r)
      (hm : #X ≤ min #A #B) :
      Good #X #Y := by
    refine block_sizes X Y _ q r j hq (fun x => Subtype.ext (he x.val)) hle hdeg ?_
      (hcard.symm ▸ card_pos.mpr ⟨s, hs⟩) (by omega) hout
    have := Fintype.card_subtype_le (fun x => x ∈ H)
    rw [Nat.card_eq_fintype_card] at hk'
    rcases hk' with rfl | hlt
    · change Fintype.card H ≤ Fintype.card G at this
      omega
    · exact Or.inl hlt
  have pairs (x : G) : Good (min #(slice H A x) #(slice H B (s - x)))
      (max #(slice H A x) #(slice H B (s - x))) := by
    have := slice_card_le H A x
    have := slice_card_le H B (s - x)
    rcases le_total #(slice H A x) #(slice H B (s - x)) with hx | hx
    · rw [min_eq_left hx, max_eq_right hx]
      exact small _ _ hx (by
        simpa using slice_degree H A B T (deg_subset hab ht) x (s - x)) (by omega)
    · rw [min_eq_right hx, max_eq_left hx]
      exact small _ _ hx (by
        simpa using slice_degree H B A T (deg_subset hba ht) (s - x) x) (by omega)
  have bound (x : G) := (pairs x).1
  simp only [min_add_max, N] at bound
  obtain ⟨P, Q, hPQ, hp⟩ := round_cut A B H s (C * l) d h (by
    intro x
    have hx := (pairs x).2
    simp only [min_add_max, N] at hx
    have hd' := block_deficit A B H s d h bound x
    have ht' := shrink _ C _ j l (lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add'.mpr hd'))
      (by rwa [← mul_assoc 2])) hx
    rw [Nat.mul_sub] at ht'
    have := Nat.mul_le_mul_left (C * l) (bound x)
    omega)
  exact ⟨T, P, Q, ht, ht', by omega, hPQ, fun a b h => hp a b (hd' _ h _ hs)⟩

/-- When the side sizes sum to more than the group order, the cube of the number of
sums missing after deleting a matching is at most 24576 times the smaller side size. -/
public theorem matching_sumset_cube {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (R : Finset (G × G)) (h : Fintype.card G < #A + #B)
    (hr : Set.InjOn Prod.fst (R : Set (G × G))) (hc : Set.InjOn Prod.snd (R : Set (G × G))) :
    (Fintype.card G - #(((A ×ˢ B) \ R).image fun p => p.1 + p.2)) ^ 3 ≤
      24576 * min #A #B := by
  let D := (((A ×ˢ B) \ R).image fun p => p.1 + p.2)ᶜ
  have edge (x y : G) (hx : x ∈ A) (hy : y ∈ B) (hs : x + y ∈ D) : (x, y) ∈ R := by
    by_contra he
    exact mem_compl.mp hs (mem_image.mpr ⟨(x, y),
      mem_sdiff.mpr ⟨mem_product.mpr ⟨hx, hy⟩, he⟩, rfl⟩)
  have hab : MissingSums.Rows A B D := fun a ha b hb c hc' h₁ h₂ =>
    congrArg Prod.snd (hr (edge a b ha hb h₁) (edge a c ha hc' h₂) rfl)
  have hba : MissingSums.Rows B A D := fun b hb a ha c hc' h₁ h₂ =>
    congrArg Prod.fst (hc (edge a b ha hb (add_comm b a ▸ h₁))
      (edge c b hc' hb (add_comm b c ▸ h₂)) rfl)
  rw [← card_compl]
  by_cases hd : 2 * 1 < #D
  · exact MissingSums.cube 1 24576 (Or.inl ⟨rfl, rfl⟩) A B D h
      (MissingSums.rows_iff_degree.mp hab) (MissingSums.rows_iff_degree.mp hba) hd
  have := card_le_univ A
  have := card_le_univ B
  have hu : #D ^ 3 ≤ 8 := Nat.pow_le_pow_left (show #D ≤ 2 by omega) 3
  change #D ^ 3 ≤ _
  omega

/-- For sets whose sizes sum to more than the group order, suppose each row and
column contains at most `r` pairs with sum in `D`. Then either there are at most
`2 * r` such labels or their count cubed is at most `3145728 * r ^ 2` times the
smaller side size. In particular this applies to the sums missing after deleting
any relation of maximum degree at most `r` on both sides. -/
public theorem haar_degree_cube {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B D : Finset G) (r : ℕ) (h : Fintype.card G < #A + #B)
    (hab : ∀ a ∈ A, #{b ∈ B | a + b ∈ D} ≤ r)
    (hba : ∀ b ∈ B, #{a ∈ A | b + a ∈ D} ≤ r) :
    #D ≤ 2 * r ∨ #D ^ 3 ≤ 3145728 * r ^ 2 * min #A #B :=
  or_iff_not_imp_left.mpr fun hd =>
    MissingSums.cube r _ (Or.inr rfl) A B D h hab hba (not_le.mp hd)

/-- The logarithmic estimate also holds at half the vertices, provided every
label occurs on at least one induced edge. This includes all sums lost after
a deletion of maximum degree at most `r` on both sides. The second bound
uses the ratio of the smaller side size to the degree cap inside the logarithm. -/
public theorem haar_represented_degree_bound {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B D : Finset G) (q r : ℕ) (hq : 0 < q) (he : ∀ x : G, q • x = 0)
    (h : Fintype.card G ≤ #A + #B) (hw : D ⊆ A + B)
    (hab : ∀ a ∈ A, #{b ∈ B | a + b ∈ D} ≤ r)
    (hba : ∀ b ∈ B, #{a ∈ A | b + a ∈ D} ≤ r) :
    #D ≤ min (16 * q * r * (Nat.log 2 (2 * min #A #B) + 2))
      (128 * q * r * (Nat.log 2 (2 * min #A #B / r) + 2)) := by
  have h₁ := MissingSums.log_bound (Nat.log 2 (2 * min #A #B) + 1) q r 1 16 hq A B D he h hab hba
      hw (Or.inl ⟨rfl, rfl⟩) ⊤ (by simp)
      (Or.inr (by rw [mul_one]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _))
  refine le_min h₁ ?_
  by_cases hr : 0 < r
  · exact MissingSums.log_bound (Nat.log 2 (2 * min #A #B / r) + 1) q r r 128 hq A B D he h hab
      hba hw (Or.inr ⟨rfl, rfl⟩) ⊤ (by simp)
      (Or.inr ((Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)))
  simpa only [show r = 0 by omega, mul_zero, zero_mul] using h₁

/-- In the bipartite graph on two copies of a finite abelian group with edges
`a + b ∈ D`, suppose more than half the vertices induce maximum degree at most `r`.
If `q > 0` annihilates the group, its original degree is at most logarithmic in
the smaller selected side for fixed `q` and `r`. Negating the first copy gives
the equivalent Haar graph convention `b - a ∈ D`. -/
public theorem haar_degree_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B D : Finset G) (q r : ℕ) (hq : 0 < q) (he : ∀ x : G, q • x = 0)
    (h : Fintype.card G < #A + #B)
    (hab : ∀ a ∈ A, #{b ∈ B | a + b ∈ D} ≤ r)
    (hba : ∀ b ∈ B, #{a ∈ A | b + a ∈ D} ≤ r) :
    #D ≤ 16 * q * r * (Nat.log 2 (2 * min #A #B) + 2) :=
  (haar_represented_degree_bound A B D q r hq he h.le (by
    intro z _
    have hp := (Nat.zero_le _).trans_lt (MissingSums.holes_lt A B h z)
    obtain ⟨a, ha⟩ := card_pos.mp hp
    obtain ⟨ha, hb⟩ := mem_filter.mp ha
    exact mem_add.mpr ⟨a, ha, z - a, hb, add_sub_cancel _ _⟩) hab hba).trans (min_le_left _ _)

/-- Let `D` consist of labels represented as sums from `A × B`. Suppose that
pairs with labels in `D` have degree at most `r` on both sides. The cube-root
bound on the number of such labels persists at the critical size threshold.
For deletions one takes the difference between the original and surviving
sumsets. Unrepresented labels must be excluded at equality. -/
public theorem haar_represented_degree_cube {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B D : Finset G) (r : ℕ) (h : Fintype.card G ≤ #A + #B)
    (hw : D ⊆ A + B) (hab : ∀ a ∈ A, #{b ∈ B | a + b ∈ D} ≤ r)
    (hba : ∀ b ∈ B, #{a ∈ A | b + a ∈ D} ≤ r) :
    #D ≤ 2 * r ∨ #D ^ 3 ≤ 3221225472 * r ^ 2 * min #A #B :=
  or_iff_not_imp_left.mpr fun hd =>
    MissingSums.critical_bound _ r A B D h hab hba hw (not_le.mp hd) le_rfl

end Cslib
