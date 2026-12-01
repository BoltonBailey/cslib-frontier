/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.ListUpdate.MoveToFront
public import CslibFrontier.DataStructure.Online.Randomized
public import Mathlib.Data.Fintype.Pi
import Cslib.Probability.PMF
import CslibFrontier.DataStructure.ListUpdate.LowerBound
import CslibFrontier.Foundations.Data.BitString.Flip

/-!
# The `BIT` algorithm is `7/4`-competitive for list update

This file formalizes the randomized **`BIT`** list-update algorithm of
[Reingold, Westbrook, and Sleator, *Randomized Competitive Algorithms for the List Update
Problem*][ReingoldWestbrookSleator1994] (see also [Borodin and El-Yaniv, *Online Computation and
Competitive Analysis*, Chapter 1][BorodinElYaniv1998]) in the list-update model of
`CslibFrontier.DataStructure.ListUpdate.Basic` and the oblivious-adversary randomized framework of
`CslibFrontier.DataStructure.Online.Randomized`.

## Algorithm

Each item `x : α` carries a single bit `b x : Bool`, initialized uniformly and independently at
random over `α → Bool` before the request sequence begins (`bit`). On request `r`, `BIT` flips
`b r` to `!b r`; if the new bit is `true` (equivalently `b r = false` before the step), it moves
`r` to the front of the list (`moveToFront r l`), and otherwise leaves the list unchanged
(`bitStep`, `bitDet`). In both branches the single-step cost in `ListUpdate.problem α` equals the
1-based position `l.idxOf r + 1` (`stepCost_bitStep`), matching the Sleator–Tarjan access cost.

## Proof outline

Define the weighted inversion potential
`bitPotential m b L = ∑ p ∈ inversionSet m L, bitWeight (b p.2)`,
where `bitWeight false = 1` and `bitWeight true = 2` (the number of accesses to `p.2` needed to
move `p.2` to the front and destroy the inversion).

1. **Online step:** On request `r`, if `b r = false`, moving `r` to the front destroys all
   inversions `(x, r)` (each of weight `1`) and creates new inversions `(r, y)` only for `y`
   preceding `r` in the offline list `L` (each of weight `bitWeight (b y)`, with `y ≠ r`). If
   `b r = true`, the list is unchanged and every inversion `(x, r)` drops in weight from `2` to
   `1`. Combining both cases yields a pointwise bound whose excess term depends only on `b r` and
   `{b y | L.idxOf y < L.idxOf r}`.
2. **Uniformity invariant and exact summing:** Flipping `b r` is an involution on `α → Bool`, so
   the current bit vector remains uniformly distributed at every step against an oblivious
   adversary. Pairing each bit vector with its flips at `r` and `y` (`y ≠ r`) gives exact natural-
   number sums: the excess term averages to `(3 / 4) * L.idxOf r`, and each offline inversion in
   `s₀ → s'` averages to `3 / 2`.
3. **Telescoping:** Summing across the whole schedule gives the exact split bound
   `E[BIT] + (3 / 4) * |reqs| ≤ (7 / 4) * accessCost + (3 / 2) * exchangeCost +`
   `(3 / 2) * inversions m₀ s₀` (`expectedCost_bit_add_le`), hence `(7 / 4, 0)`-competitiveness
   from a common initial arrangement (`bit_isCompetitive`) and
   `(7 / 4, (3 / 4) * n * (n - 1))`-competitiveness across arbitrary initial arrangements
   (`bit_isCompetitiveAnyInit`).
4. **Separation from deterministic strategies:** By `ListUpdate.exists_ratio_violation_of_lt`, no
   deterministic strategy is `(7 / 4, b)`-competitive for any additive constant `b` once
   `Fintype.card α ≥ 8` (`not_det_isCompetitive_seven_fourths`).

The primary journal text of [ReingoldWestbrookSleator1994] was not inspected firsthand; no internal
theorem or section numbers are claimed.

## Main definitions

* `Cslib.DataStructure.ListUpdate.BitMem`: controller memory `(list, bits)` of `BIT`.
* `Cslib.DataStructure.ListUpdate.bitStep`: single-step bit flip and conditional move-to-front
  transition.
* `Cslib.DataStructure.ListUpdate.bitDet`: deterministic `BIT` strategy for a fixed initial bit
  vector.
* `Cslib.DataStructure.ListUpdate.bit`: the randomized `BIT` strategy as a `RandStrategy`.

## Main results

* `stepCost_bitStep`: `BIT` pays exactly the 1-based position of the requested item.
* `expectedCost_bit_eq_sum`: expected cost of `BIT` as the uniform average over `α → Bool`.
* `expectedCost_bit_add_le`: the Reingold–Westbrook–Sleator amortized bound split into
  `accessCost`, `exchangeCost`, and initial inversions.
* `bit_isCompetitive`, `bit_isCompetitiveAnyInit`: `BIT` is `(7 / 4, 0)`-competitive from a common
  initial arrangement and `(7 / 4, 3/4 * n * (n - 1))`-competitive from arbitrary arrangements.
* `not_det_isCompetitive_of_lt_rat`, `not_det_isCompetitive_seven_fourths`: strict separation from
  all deterministic strategies for `n ≥ 8`.

## References

* [N. Reingold, J. Westbrook, and D. D. Sleator, *Randomized Competitive Algorithms for the List
  Update Problem*][ReingoldWestbrookSleator1994]
* [A. Borodin and R. El-Yaniv, *Online Computation and Competitive Analysis*][BorodinElYaniv1998]
-/

open scoped ENNReal

public section

namespace Cslib.DataStructure.ListUpdate

open Cslib.DataStructure.Online Cslib.Probability.PMF

variable {α : Type}

/-- Controller memory for the `BIT` list-update strategy: the current list arrangement together
with one parity bit per item. -/
structure BitMem (α : Type) where
  /-- Current list arrangement. -/
  list : List α
  /-- Current parity bit per item (`false` means the next access moves the item to the front). -/
  bits : α → Bool

variable [DecidableEq α]

/-- Single step of `BIT` on request `r`: flip `m.bits r`, and move `r` to the front iff the new bit
is `true` (i.e. `m.bits r = false`). -/
@[expose]
def bitStep (m : BitMem α) (r : α) : BitMem α :=
  ⟨if m.bits r then m.list else moveToFront r m.list, Function.update m.bits r (!m.bits r)⟩

/-- `bitStep` preserves `IsArrangement`. -/
theorem isArrangement_bitStep {m : BitMem α} (hm : IsArrangement m.list) (r : α) :
    IsArrangement (bitStep m r).list := by
  simp only [bitStep]
  split_ifs
  · exact hm
  · exact isArrangement_moveToFront hm r

/-- Deterministic `BIT` strategy parameterized by an initial bit vector `initBits : α → Bool`. -/
abbrev bitDet (α : Type) [Fintype α] [DecidableEq α] (initBits : α → Bool) :
    DetStrategy (problem α) where
  Mem := BitMem α
  ValidMem m := IsArrangement m.list
  project m := m.list
  init s₀ := ⟨s₀, initBits⟩
  step := bitStep
  valid_init h := ⟨h, rfl⟩
  valid_step r h := ⟨isArrangement_bitStep h r, h, isArrangement_bitStep h r⟩

variable [Fintype α]

/-- The randomized `BIT` strategy: draw initial bits uniformly at random from `α → Bool`, then run
`bitDet α`. -/
noncomputable def bit (α : Type) [Fintype α] [DecidableEq α] : RandStrategy (problem α) :=
  (uniformOfFintype (α → Bool)).map (bitDet α)

/-- In both branches, `BIT` pays exactly the 1-based position of the requested item. -/
theorem stepCost_bitStep {m : BitMem α} (hm : IsArrangement m.list) (r : α) :
    stepCost m.list r (bitStep m r).list = m.list.idxOf r + 1 := by
  simp only [bitStep]
  split_ifs
  · rw [stepCost, inversions_self, Nat.zero_add]
  · exact stepCost_moveToFront hm r

/-- Expected cost of `bit α` equals the uniform average of `(bitDet α b).cost` over all
`b : α → Bool`. -/
theorem expectedCost_bit_eq_sum (s₀ : List α) (reqs : List α) :
    RandStrategy.expectedCost (bit α) s₀ reqs =
      (∑ b : α → Bool, ((bitDet α b).cost s₀ reqs : ℝ≥0∞)) /
        (Fintype.card (α → Bool) : ℝ≥0∞) := by
  rw [bit, RandStrategy.expectedCost_map, tsum_fintype]
  simp only [uniformOfFintype_apply, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-! ### Exact pairing sums over `α → Bool` -/

/-- Inversion weight of an item's bit: `1` if the next access moves it to front (`false`), `2` if
two accesses are needed (`true`). -/
private def bitWeight (bit : Bool) : Nat :=
  if bit then 2 else 1

/-- Weighted inversion potential between `BIT`'s state `(m, b)` and offline arrangement `L`. -/
private def bitPotential (m : List α) (b : α → Bool) (L : List α) : Nat :=
  ∑ p ∈ inversionSet m L, bitWeight (b p.2)

/-- Potential increase budget for new inversions `(r, y)` created when `b r = false`. -/
private def newInvWeight (L : List α) (r : α) (b : α → Bool) : Nat :=
  if b r then 0 else ∑ y ∈ Finset.univ.filter fun y => L.idxOf y < L.idxOf r, bitWeight (b y)

/-- `bitDet`'s `runMem` depends only on the starting memory, not on the `initBits` parameter. -/
private theorem bitDet_runMem_eq (b₁ b₂ : α → Bool) (m : BitMem α) (reqs : List α) :
    (bitDet α b₁).runMem m reqs = (bitDet α b₂).runMem m reqs := by
  induction reqs generalizing m with
  | nil => rfl
  | cons r rs ih => exact ih (bitStep m r)

/-- `bitDet`'s `costFrom` depends only on the starting memory, not on the `initBits` parameter. -/
theorem bitDet_costFrom_eq (b₁ b₂ : α → Bool) (m : BitMem α) (reqs : List α) :
    (bitDet α b₁).costFrom m reqs = (bitDet α b₂).costFrom m reqs := by
  induction reqs generalizing m with
  | nil => rfl
  | cons r rs ih => exact congrArg (_ + ·) (ih (bitStep m r))

/-- Summing any function of a single bit over `α → Bool`:
`2 * ∑ b, g (b x) = (g false + g true) * N`. -/
private theorem two_mul_sum_bit_single (x : α) (g : Bool → Nat) :
    2 * ∑ b : α → Bool, g (b x) = (g false + g true) * Fintype.card (α → Bool) := by
  have h := Cslib.BitString.sum_update_false_add_update_true x (fun b : α → Bool => g (b x))
  simp only [Function.update_self, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  rw [Nat.two_mul, Nat.mul_comm]
  exact h.symm

/-- Summing any function of two distinct bits over `α → Bool` via coordinate pairing. -/
theorem four_mul_sum_bit_pair {x y : α} (hxy : x ≠ y) (g : Bool → Bool → Nat) :
    4 * ∑ b : α → Bool, g (b x) (b y) =
      (g false false + g false true + g true false + g true true) * Fintype.card (α → Bool) := by
  have hx := Cslib.BitString.sum_update_false_add_update_true x
    (fun b : α → Bool => g (b x) (b y))
  have hy (vx : Bool) := Cslib.BitString.sum_update_false_add_update_true y
    (fun b : α → Bool => g vx (b y))
  simp only [Function.update_self, Function.update_of_ne hxy.symm, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at hx hy
  have h0 := hy false
  have h1 := hy true
  have hcomm :
      (g false false + g false true + g true false + g true true) * Fintype.card (α → Bool) =
        Fintype.card (α → Bool) * g false false + Fintype.card (α → Bool) * g false true +
          Fintype.card (α → Bool) * g true false + Fintype.card (α → Bool) * g true true := by
    ring
  omega

private theorem four_mul_sum_newInvWeight {L : List α} (hL : IsArrangement L) (r : α) :
    4 * ∑ b : α → Bool, newInvWeight L r b = 3 * L.idxOf r * Fintype.card (α → Bool) := by
  let S := Finset.univ.filter fun y : α => L.idxOf y < L.idxOf r
  have hrew : ∑ b : α → Bool, newInvWeight L r b =
      ∑ y ∈ S, ∑ b : α → Bool, (if b r then 0 else bitWeight (b y)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [newInvWeight, S]
    split_ifs <;> simp
  rw [hrew, Finset.mul_sum]
  calc
    ∑ y ∈ S, 4 * ∑ b : α → Bool, (if b r then 0 else bitWeight (b y))
      = ∑ _y ∈ S, 3 * Fintype.card (α → Bool) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hry : r ≠ y := by
            intro h
            have hlt := (Finset.mem_filter.1 hy).2
            rw [h] at hlt
            omega
          have h := four_mul_sum_bit_pair hry (fun br by_ => if br then 0 else bitWeight by_)
          simpa only [bitWeight, Bool.false_eq_true, ↓reduceIte] using h
    _ = 3 * L.idxOf r * Fintype.card (α → Bool) := by
          rw [Finset.sum_const, smul_eq_mul, card_filter_idxOf_lt hL r]
          ring

private theorem four_mul_sum_bitPotential_const (l l' : List α) :
    4 * ∑ b : α → Bool, bitPotential l b l' =
      6 * inversions l l' * Fintype.card (α → Bool) := by
  unfold bitPotential
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    ∑ p ∈ inversionSet l l', 4 * ∑ b : α → Bool, bitWeight (b p.2)
      = ∑ _p ∈ inversionSet l l', 6 * Fintype.card (α → Bool) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have h2 := two_mul_sum_bit_single p.2 bitWeight
          rw [show bitWeight false + bitWeight true = 3 from rfl] at h2
          omega
    _ = 6 * inversions l l' * Fintype.card (α → Bool) := by
          rw [Finset.sum_const, smul_eq_mul, inversions]
          ring

/-! ### Pointwise potential inequalities -/

private theorem sum_union_le_add {β : Type*} [DecidableEq β] (s t : Finset β) (f : β → Nat) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

/-- Offline rearrangement triangle inequality for the weighted inversion potential. -/
private theorem bitPotential_triangle (m : List α) (b : α → Bool) {s₀ : List α}
    (hs₀ : IsArrangement s₀) (s' : List α) :
    bitPotential m b s' ≤ bitPotential m b s₀ + bitPotential s₀ b s' := by
  have hsub : inversionSet m s' ⊆ inversionSet m s₀ ∪ inversionSet s₀ s' := by
    rintro ⟨x, y⟩ h
    rw [Finset.mem_union, mem_inversionSet, mem_inversionSet]
    rw [mem_inversionSet] at h
    have hne : s₀.idxOf x ≠ s₀.idxOf y := fun he => (by grind : x ≠ y) (hs₀.idxOf_inj.1 he)
    omega
  exact (Finset.sum_le_sum_of_subset hsub).trans (sum_union_le_add _ _ _)

/-- Disjoint sum split of `bitPotential m b L` into inversions avoiding `r` and
inversions `(x, r)`. -/
private theorem sum_filter_ne_add_crossBefore_le (m : List α) (b : α → Bool) (L : List α) (r : α) :
    (∑ p ∈ (inversionSet m L).filter fun p => p.1 ≠ r ∧ p.2 ≠ r, bitWeight (b p.2)) +
        (crossBefore m L r).card * bitWeight (b r) ≤
      bitPotential m b L := by
  let A := (inversionSet m L).filter fun p => p.1 ≠ r ∧ p.2 ≠ r
  let B := (crossBefore m L r).map (Function.Embedding.sectL α r)
  have hdisj : Disjoint A B :=
    Finset.disjoint_left.2 fun _ hp₁ hp₂ => by
      obtain ⟨_, -, rfl⟩ := Finset.mem_map.1 hp₂
      exact (Finset.mem_filter.1 hp₁).2.2 rfl
  have hsub : A ∪ B ⊆ inversionSet m L :=
    Finset.union_subset (Finset.filter_subset _ _)
      (Finset.forall_mem_map.2 fun x hx => mem_inversionSet.2 (mem_crossBefore.1 hx))
  have hsumB : ∑ p ∈ B, bitWeight (b p.2) = (crossBefore m L r).card * bitWeight (b r) := by
    simp only [B, Finset.sum_map, Function.Embedding.sectL_apply, Finset.sum_const, smul_eq_mul]
  calc
    (∑ p ∈ A, bitWeight (b p.2)) + (crossBefore m L r).card * bitWeight (b r)
      = ∑ p ∈ A ∪ B, bitWeight (b p.2) := by rw [Finset.sum_union hdisj, hsumB]
    _ ≤ bitPotential m b L := Finset.sum_le_sum_of_subset hsub

/-- Pointwise online step inequality for `BIT` against a fixed offline arrangement `L`. -/
private theorem stepCost_add_bitPotential_le {m L : List α} (hm : IsArrangement m)
    (hL : IsArrangement L) (b : α → Bool) (r : α) :
    stepCost m r (bitStep ⟨m, b⟩ r).list +
        bitPotential (bitStep ⟨m, b⟩ r).list (bitStep ⟨m, b⟩ r).bits L ≤
      (L.idxOf r + 1) + newInvWeight L r b + bitPotential m b L := by
  have hcost := stepCost_bitStep (m := ⟨m, b⟩) hm r
  have hidx := idxOf_le_card_crossBefore_add hm hL r
  rw [hcost]
  cases hbr : b r with
  | false =>
    -- `r` moves to front; inversions `(x, r)` (weight 1) are destroyed and new `(r, y)` created.
    have hstep : bitStep ⟨m, b⟩ r = ⟨moveToFront r m, Function.update b r (!b r)⟩ := by
      simp only [bitStep, hbr, Bool.false_eq_true, ↓reduceIte]
    rw [hstep]
    simp only [newInvWeight, hbr, Bool.false_eq_true, ↓reduceIte]
    let S := (Finset.univ.filter fun y : α => L.idxOf y < L.idxOf r).map
      (Function.Embedding.sectR r α)
    let T := (inversionSet m L).filter fun p => p.1 ≠ r ∧ p.2 ≠ r
    have hsub : inversionSet (moveToFront r m) L ⊆ S ∪ T := by
      rintro ⟨x, y⟩ h
      rw [mem_inversionSet] at h
      rw [Finset.mem_union, Finset.mem_filter, mem_inversionSet]
      by_cases hxr : x = r
      · subst hxr
        exact Or.inl (Finset.mem_map.2
          ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2⟩, rfl⟩)
      · by_cases hyr : y = r
        · subst hyr
          rw [idxOf_moveToFront_self] at h
          omega
        · exact Or.inr ⟨⟨(idxOf_moveToFront_lt_iff hxr hyr m).1 h.1, h.2⟩, hxr, hyr⟩
    have hpot : bitPotential (moveToFront r m) (Function.update b r (!b r)) L ≤
        (∑ p ∈ S, bitWeight (Function.update b r (!b r) p.2)) +
          ∑ p ∈ T, bitWeight (Function.update b r (!b r) p.2) :=
      (Finset.sum_le_sum_of_subset hsub).trans (sum_union_le_add _ _ _)
    have hS : ∑ p ∈ S, bitWeight (Function.update b r (!b r) p.2) =
        ∑ y ∈ Finset.univ.filter fun y => L.idxOf y < L.idxOf r, bitWeight (b y) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyr : y ≠ r := by
        intro h
        have hlt := (Finset.mem_filter.1 hy).2
        rw [h] at hlt
        omega
      simp only [Function.Embedding.sectR_apply, Function.update_of_ne hyr]
    have hT : ∑ p ∈ T, bitWeight (Function.update b r (!b r) p.2) = ∑ p ∈ T, bitWeight (b p.2) :=
      Finset.sum_congr rfl fun p hp => by
        rw [Function.update_of_ne (Finset.mem_filter.1 hp).2.2]
    have hsplit : (∑ p ∈ T, bitWeight (b p.2)) + (crossBefore m L r).card ≤ bitPotential m b L := by
      have h := sum_filter_ne_add_crossBefore_le m b L r
      rw [hbr] at h
      simpa only [show bitWeight false = 1 from rfl, Nat.mul_one] using h
    rw [hS, hT, hbr] at hpot
    omega
  | true =>
    -- `r` stays; `inversionSet m L` is unchanged and each `(x, r)` drops in weight from 2 to 1.
    have hstep : bitStep ⟨m, b⟩ r = ⟨m, Function.update b r (!b r)⟩ := by
      simp only [bitStep, hbr, ↓reduceIte]
    rw [hstep]
    simp only [newInvWeight, hbr, ↓reduceIte, Nat.add_zero]
    have hdrop : bitPotential m (Function.update b r (!b r)) L + (crossBefore m L r).card =
        bitPotential m b L := by
      have hcard : ((inversionSet m L).filter fun p => p.2 = r).card =
          (crossBefore m L r).card := by
        rw [← Finset.card_map (Function.Embedding.sectL α r)]
        congr 1
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, mem_inversionSet, Finset.mem_map,
          Function.Embedding.sectL_apply, mem_crossBefore, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨h1, h2⟩, rfl⟩
          exact ⟨x, ⟨h1, h2⟩, rfl, rfl⟩
        · rintro ⟨x', ⟨h1, h2⟩, rfl, rfl⟩
          exact ⟨⟨h1, h2⟩, rfl⟩
      rw [← hcard, bitPotential, bitPotential]
      calc
        (∑ p ∈ inversionSet m L, bitWeight (Function.update b r (!b r) p.2)) +
            ((inversionSet m L).filter fun p => p.2 = r).card
          = ∑ p ∈ inversionSet m L,
              (bitWeight (Function.update b r (!b r) p.2) + if p.2 = r then 1 else 0) := by
              rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.card_filter]
              rfl
        _ = ∑ p ∈ inversionSet m L, bitWeight (b p.2) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              by_cases hp : p.2 = r
              · rw [hp, Function.update_self, hbr]
                simp [bitWeight]
              · simp [hp]
    rw [hbr] at hdrop
    omega

/-! ### Telescoping bound and competitiveness -/

/-- Telescoping natural-number bound for `BIT` over an arbitrary bit-indexed family of starting
arrangements `m₀ : (α → Bool) → List α`. -/
private theorem four_mul_sum_bit_family_le {s₀ : List α} (hs₀ : IsArrangement s₀)
    {reqs : List α} {states : List (List α)} (hv : (problem α).ValidSchedule s₀ reqs states)
    (m₀ : (α → Bool) → List α) (hm₀ : ∀ b, IsArrangement (m₀ b)) :
    4 * (∑ b : α → Bool,
          ((bitDet α b).costFrom ⟨m₀ b, b⟩ reqs +
            bitPotential ((bitDet α b).runMem ⟨m₀ b, b⟩ reqs).list
              ((bitDet α b).runMem ⟨m₀ b, b⟩ reqs).bits
              ((problem α).finalState s₀ states))) +
        3 * reqs.length * Fintype.card (α → Bool) ≤
      (7 * accessCost reqs states + 6 * exchangeCost s₀ reqs states) * Fintype.card (α → Bool) +
        4 * ∑ b : α → Bool, bitPotential (m₀ b) b s₀ := by
  induction hv using Problem.ValidSchedule.induction (P := problem α) generalizing m₀ with
  | nil s₀ =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, accessCost, exchangeCost,
      Nat.zero_add]
    exact le_of_eq (congrArg (4 * ·) (Finset.sum_congr rfl fun _ _ => Nat.zero_add _))
  | cons s₀ r rs s' ss hvalid _ ih =>
    -- Reindex the next-step arrangement family by the new bit vector `b' = update b r (!b r)`.
    let m₁ : (α → Bool) → List α :=
      fun b' => (bitStep ⟨m₀ (Function.update b' r (!b' r)), Function.update b' r (!b' r)⟩ r).list
    have hm₁ : ∀ b', IsArrangement (m₁ b') :=
      fun b' => isArrangement_bitStep (hm₀ (Function.update b' r (!b' r))) r
    have hih := ih hvalid.2 m₁ hm₁
    -- Pull `hih`'s sums back along the single-coordinate flip involution.
    have hpull_tail :
        ∑ b' : α → Bool,
          ((bitDet α b').costFrom ⟨m₁ b', b'⟩ rs +
            bitPotential ((bitDet α b').runMem ⟨m₁ b', b'⟩ rs).list
              ((bitDet α b').runMem ⟨m₁ b', b'⟩ rs).bits
              ((problem α).finalState s' ss)) =
        ∑ b : α → Bool,
          ((bitDet α b).costFrom (bitStep ⟨m₀ b, b⟩ r) rs +
            bitPotential ((bitDet α b).runMem (bitStep ⟨m₀ b, b⟩ r) rs).list
              ((bitDet α b).runMem (bitStep ⟨m₀ b, b⟩ r) rs).bits
              ((problem α).finalState s' ss)) := by
      rw [← Cslib.BitString.sum_update_not r]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hmem : (⟨m₁ (Function.update b r (!b r)), Function.update b r (!b r)⟩ : BitMem α) =
          bitStep ⟨m₀ b, b⟩ r := by
        simp only [m₁, Function.update_self, Bool.not_not, Function.update_idem,
          Function.update_eq_self, bitStep]
      rw [hmem, bitDet_costFrom_eq (Function.update b r (!b r)) b,
        bitDet_runMem_eq (Function.update b r (!b r)) b]
    have hpull_pot :
        ∑ b' : α → Bool, bitPotential (m₁ b') b' s' =
        ∑ b : α → Bool, bitPotential (bitStep ⟨m₀ b, b⟩ r).list (bitStep ⟨m₀ b, b⟩ r).bits s' := by
      rw [← Cslib.BitString.sum_update_not r]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [m₁, Function.update_self, Bool.not_not, Function.update_idem,
        Function.update_eq_self, bitStep]
    rw [hpull_tail, hpull_pot] at hih
    -- Sum the pointwise step + offline-triangle inequality over all `b : α → Bool`.
    have hpt : ∀ b : α → Bool,
        stepCost (m₀ b) r (bitStep ⟨m₀ b, b⟩ r).list +
          bitPotential (bitStep ⟨m₀ b, b⟩ r).list (bitStep ⟨m₀ b, b⟩ r).bits s' ≤
        (s'.idxOf r + 1) + newInvWeight s' r b + bitPotential (m₀ b) b s₀ +
          bitPotential s₀ b s' := fun b => by
      have h1 := stepCost_add_bitPotential_le (hm₀ b) hvalid.2 b r
      have h2 := bitPotential_triangle (m₀ b) b hs₀ s'
      omega
    have hsum :
        (∑ b : α → Bool, stepCost (m₀ b) r (bitStep ⟨m₀ b, b⟩ r).list) +
          (∑ b : α → Bool,
            bitPotential (bitStep ⟨m₀ b, b⟩ r).list (bitStep ⟨m₀ b, b⟩ r).bits s') ≤
        (s'.idxOf r + 1) * Fintype.card (α → Bool) +
          (∑ b : α → Bool, newInvWeight s' r b) +
          (∑ b : α → Bool, bitPotential (m₀ b) b s₀) +
          (∑ b : α → Bool, bitPotential s₀ b s') := by
      have h := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hpt b
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
      have hmul_idx :
          Fintype.card (α → Bool) * s'.idxOf r + Fintype.card (α → Bool) * 1 =
            (s'.idxOf r + 1) * Fintype.card (α → Bool) := by
        ring
      omega
    have hnew := four_mul_sum_newInvWeight hvalid.2 r
    have hoff := four_mul_sum_bitPotential_const s₀ s'
    have hcons :
        ∑ b : α → Bool,
          ((bitDet α b).costFrom ⟨m₀ b, b⟩ (r :: rs) +
            bitPotential ((bitDet α b).runMem ⟨m₀ b, b⟩ (r :: rs)).list
              ((bitDet α b).runMem ⟨m₀ b, b⟩ (r :: rs)).bits
              ((problem α).finalState s₀ (s' :: ss))) =
        (∑ b : α → Bool, stepCost (m₀ b) r (bitStep ⟨m₀ b, b⟩ r).list) +
          ∑ b : α → Bool,
            ((bitDet α b).costFrom (bitStep ⟨m₀ b, b⟩ r) rs +
              bitPotential ((bitDet α b).runMem (bitStep ⟨m₀ b, b⟩ r) rs).list
                ((bitDet α b).runMem (bitStep ⟨m₀ b, b⟩ r) rs).bits
                ((problem α).finalState s' ss)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => Nat.add_assoc _ _ _
    rw [hcons]
    simp only [List.length_cons, accessCost, exchangeCost]
    have hlin :
        4 * ((s'.idxOf r + 1) * Fintype.card (α → Bool)) +
            3 * s'.idxOf r * Fintype.card (α → Bool) + 3 * Fintype.card (α → Bool) =
          7 * (s'.idxOf r + 1) * Fintype.card (α → Bool) := by
      ring
    have hlen :
        3 * (rs.length + 1) * Fintype.card (α → Bool) =
          3 * rs.length * Fintype.card (α → Bool) + 3 * Fintype.card (α → Bool) := by
      ring
    have hrhs :
        (7 * (s'.idxOf r + 1 + accessCost rs ss) +
            6 * (inversions s₀ s' + exchangeCost s' rs ss)) * Fintype.card (α → Bool) =
          7 * (s'.idxOf r + 1) * Fintype.card (α → Bool) +
            6 * inversions s₀ s' * Fintype.card (α → Bool) +
            (7 * accessCost rs ss + 6 * exchangeCost s' rs ss) * Fintype.card (α → Bool) := by
      ring
    omega

private theorem four_mul_sum_bitDet_cost_add_length_le {m₀ s₀ : List α} (hm₀ : IsArrangement m₀)
    (hs₀ : IsArrangement s₀) {reqs : List α} {states : List (List α)}
    (hv : (problem α).ValidSchedule s₀ reqs states) :
    4 * (∑ b : α → Bool, (bitDet α b).cost m₀ reqs) +
        3 * reqs.length * Fintype.card (α → Bool) ≤
      (7 * accessCost reqs states + 6 * exchangeCost s₀ reqs states +
        6 * inversions m₀ s₀) * Fintype.card (α → Bool) := by
  have h := four_mul_sum_bit_family_le hs₀ hv (fun _ => m₀) (fun _ => hm₀)
  have hinit := four_mul_sum_bitPotential_const m₀ s₀
  have hcost :
      ∑ b : α → Bool, (bitDet α b).cost m₀ reqs ≤
        ∑ b : α → Bool,
          ((bitDet α b).costFrom ⟨m₀, b⟩ reqs +
            bitPotential ((bitDet α b).runMem ⟨m₀, b⟩ reqs).list
              ((bitDet α b).runMem ⟨m₀, b⟩ reqs).bits
              ((problem α).finalState s₀ states)) := by
    refine Finset.sum_le_sum fun b _ => ?_
    rw [(bitDet α b).cost_eq_costFrom hm₀]
    exact Nat.le_add_right _ _
  have hmul :
      (7 * accessCost reqs states + 6 * exchangeCost s₀ reqs states + 6 * inversions m₀ s₀) *
          Fintype.card (α → Bool) =
        (7 * accessCost reqs states + 6 * exchangeCost s₀ reqs states) * Fintype.card (α → Bool) +
          6 * inversions m₀ s₀ * Fintype.card (α → Bool) := by
    ring
  omega

/-- Scaling identity dividing `k * x * |α → Bool|` by `d * |α → Bool|` in `ℝ≥0∞`. -/
theorem nat_mul_card_bits_div (k x : ℕ) (d : ℝ≥0∞) :
    ((k * x * Fintype.card (α → Bool) : ℕ) : ℝ≥0∞) /
        (d * (Fintype.card (α → Bool) : ℝ≥0∞)) =
      ((k : ℝ≥0∞) / d) * (x : ℝ≥0∞) := by
  have hN0 : (Fintype.card (α → Bool) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := α → Bool)).ne'
  have hNt : (Fintype.card (α → Bool) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_right _ _ hN0 hNt, ENNReal.mul_div_right_comm]

private theorem six_div_four_ennreal : (6 : ℝ≥0∞) / 4 = 3 / 2 := by
  rw [show (6 : ℝ≥0∞) = 3 * 2 by norm_num, show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
  exact ENNReal.mul_div_mul_right 3 2 (by norm_num) (by norm_num)

/-- **Expected-cost `BIT` bound** ([ReingoldWestbrookSleator1994]): for every valid offline
schedule `states` serving `reqs` from `s₀`, `BIT` started from `m₀` satisfies
`E[BIT] + (3 / 4) * |reqs| ≤ (7 / 4) * accessCost + (3 / 2) * exchangeCost +`
`(3 / 2) * inversions m₀ s₀`. -/
theorem expectedCost_bit_add_le {m₀ s₀ : List α} (hm₀ : IsArrangement m₀)
    (hs₀ : IsArrangement s₀) {reqs : List α} {states : List (List α)}
    (hv : (problem α).ValidSchedule s₀ reqs states) :
    RandStrategy.expectedCost (bit α) m₀ reqs + (3 : ℝ≥0∞) / 4 * reqs.length ≤
      (7 : ℝ≥0∞) / 4 * accessCost reqs states + (3 : ℝ≥0∞) / 2 * exchangeCost s₀ reqs states +
        (3 : ℝ≥0∞) / 2 * inversions m₀ s₀ := by
  have h40 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have h4t : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hnat := four_mul_sum_bitDet_cost_add_length_le hm₀ hs₀ hv
  have hcast :
      ((4 * (∑ b : α → Bool, (bitDet α b).cost m₀ reqs) +
          3 * reqs.length * Fintype.card (α → Bool) : ℕ) : ℝ≥0∞) ≤
        (((7 * accessCost reqs states + 6 * exchangeCost s₀ reqs states +
          6 * inversions m₀ s₀) * Fintype.card (α → Bool) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hnat
  have hdiv := ENNReal.div_le_div_right hcast (4 * (Fintype.card (α → Bool) : ℝ≥0∞))
  rw [Nat.cast_add, ENNReal.add_div, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum,
    ENNReal.mul_div_mul_left _ _ h40 h4t, ← expectedCost_bit_eq_sum,
    nat_mul_card_bits_div (α := α) 3 reqs.length 4] at hdiv
  simp only [Nat.cast_ofNat] at hdiv
  have hrhs :
      (((7 * accessCost reqs states + 6 * exchangeCost s₀ reqs states +
          6 * inversions m₀ s₀) * Fintype.card (α → Bool) : ℕ) : ℝ≥0∞) /
          (4 * (Fintype.card (α → Bool) : ℝ≥0∞)) =
        (7 : ℝ≥0∞) / 4 * accessCost reqs states + (3 : ℝ≥0∞) / 2 * exchangeCost s₀ reqs states +
          (3 : ℝ≥0∞) / 2 * inversions m₀ s₀ := by
    rw [Nat.add_mul, Nat.add_mul, Nat.cast_add, Nat.cast_add, ENNReal.add_div, ENNReal.add_div,
      nat_mul_card_bits_div (α := α) 7 _ 4, nat_mul_card_bits_div (α := α) 6 _ 4,
      nat_mul_card_bits_div (α := α) 6 _ 4]
    simp only [Nat.cast_ofNat, six_div_four_ennreal]
  rwa [hrhs] at hdiv

/-- `BIT` is `(7 / 4, 0)`-competitive against an oblivious adversary from a common initial
arrangement ([ReingoldWestbrookSleator1994]). -/
theorem bit_isCompetitive : RandStrategy.IsCompetitive (bit α) (7 / 4) 0 := by
  intro s₀ hs₀ reqs states hv
  have h := expectedCost_bit_add_le hs₀ hs₀ hv
  rw [inversions_self, Nat.cast_zero, mul_zero, add_zero] at h
  have h32 : (3 : ℝ≥0∞) / 2 ≤ 7 / 4 := by
    rw [← six_div_four_ennreal]
    exact ENNReal.div_le_div_right (by norm_num) 4
  calc
    RandStrategy.expectedCost (bit α) s₀ reqs
      ≤ RandStrategy.expectedCost (bit α) s₀ reqs + (3 : ℝ≥0∞) / 4 * reqs.length :=
        le_self_add
    _ ≤ (7 : ℝ≥0∞) / 4 * accessCost reqs states + (3 : ℝ≥0∞) / 2 * exchangeCost s₀ reqs states := h
    _ ≤ (7 : ℝ≥0∞) / 4 * accessCost reqs states + (7 : ℝ≥0∞) / 4 * exchangeCost s₀ reqs states := by
        gcongr
    _ = (7 : ℝ≥0∞) / 4 * (problem α).scheduleCost s₀ reqs states + 0 := by
        rw [scheduleCost_eq_accessCost_add_exchangeCost, Nat.cast_add, mul_add, add_zero]

/-- `BIT` is `(7 / 4, (3 / 4) * n * (n - 1))`-competitive across arbitrary initial arrangements,
where `n = Fintype.card α`. -/
theorem bit_isCompetitiveAnyInit :
    RandStrategy.IsCompetitiveAnyInit (bit α) (7 / 4)
      ((3 : ℝ≥0∞) / 4 * (Fintype.card α * (Fintype.card α - 1) : ℕ)) := by
  intro m₀ s₀ reqs states hm₀ hs₀ hv
  have h := expectedCost_bit_add_le hm₀ hs₀ hv
  have h32 : (3 : ℝ≥0∞) / 2 ≤ 7 / 4 := by
    rw [← six_div_four_ennreal]
    exact ENNReal.div_le_div_right (by norm_num) 4
  have hinv : (3 : ℝ≥0∞) / 2 * inversions m₀ s₀ ≤
      (3 : ℝ≥0∞) / 4 * (Fintype.card α * (Fintype.card α - 1) : ℕ) := by
    have h2 : ((2 * inversions m₀ s₀ : ℕ) : ℝ≥0∞) ≤
        ((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ≥0∞) := by
      exact_mod_cast two_mul_inversions_le m₀ s₀
    have hmul : (3 : ℝ≥0∞) / 4 * ((2 * inversions m₀ s₀ : ℕ) : ℝ≥0∞) ≤
        (3 : ℝ≥0∞) / 4 * ((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ≥0∞) := by
      gcongr
    have hlhs : (3 : ℝ≥0∞) / 4 * ((2 * inversions m₀ s₀ : ℕ) : ℝ≥0∞) =
        (3 : ℝ≥0∞) / 2 * inversions m₀ s₀ := by
      have h34 : (3 : ℝ≥0∞) / 4 * 2 = 3 / 2 := by
        rw [← six_div_four_ennreal, show (6 : ℝ≥0∞) = 3 * 2 by norm_num, ENNReal.mul_div_right_comm]
      rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, h34]
    rwa [hlhs] at hmul
  calc
    RandStrategy.expectedCost (bit α) m₀ reqs
      ≤ RandStrategy.expectedCost (bit α) m₀ reqs + (3 : ℝ≥0∞) / 4 * reqs.length :=
        le_self_add
    _ ≤ (7 : ℝ≥0∞) / 4 * accessCost reqs states + (3 : ℝ≥0∞) / 2 * exchangeCost s₀ reqs states +
          (3 : ℝ≥0∞) / 2 * inversions m₀ s₀ := h
    _ ≤ (7 : ℝ≥0∞) / 4 * accessCost reqs states + (7 : ℝ≥0∞) / 4 * exchangeCost s₀ reqs states +
          (3 : ℝ≥0∞) / 4 * (Fintype.card α * (Fintype.card α - 1) : ℕ) := by
        gcongr
    _ = (7 : ℝ≥0∞) / 4 * (problem α).scheduleCost s₀ reqs states +
          (3 : ℝ≥0∞) / 4 * (Fintype.card α * (Fintype.card α - 1) : ℕ) := by
        rw [scheduleCost_eq_accessCost_add_exchangeCost, Nat.cast_add, mul_add]

/-! ### Separation from deterministic strategies -/

/-- No deterministic list-update strategy (viewed as a point-mass `RandStrategy`) achieves a
rational competitive ratio `p / q < 2n / (n + 1)` with any additive constant `b`. -/
theorem not_det_isCompetitive_of_lt_rat (A : DetStrategy (problem α)) {p q : Nat}
    (hq : q ≠ 0) (hpq : p * (Fintype.card α + 1) < 2 * Fintype.card α * q) (b : Nat) :
    ¬ RandStrategy.IsCompetitive (PMF.pure A) ((p : ℝ≥0∞) / q) b := by
  intro h
  set s₀ : List α := (Finset.univ : Finset α).toList
  obtain ⟨reqs, states, hv, hlt⟩ :=
    exists_ratio_violation_of_lt A (isArrangement_univ_toList (α := α)) hpq (q * b)
  have hle := h s₀ (isArrangement_univ_toList (α := α)) reqs states hv
  rw [RandStrategy.expectedCost_pure] at hle
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq
  have hqt : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  have hmul : (q : ℝ≥0∞) * (A.cost s₀ reqs : ℝ≥0∞) ≤
      (q : ℝ≥0∞) * ((p : ℝ≥0∞) / q * ((problem α).scheduleCost s₀ reqs states : ℝ≥0∞) + b) := by
    gcongr
  rw [mul_add, ← mul_assoc, ENNReal.mul_div_cancel hq0 hqt] at hmul
  have hnat : q * A.cost s₀ reqs ≤
      p * (problem α).scheduleCost s₀ reqs states + q * b := by
    exact_mod_cast hmul
  dsimp only [s₀] at hnat
  omega

/-- For `Fintype.card α ≥ 8`, no deterministic strategy is `(7 / 4, b)`-competitive for any additive
constant `b`, whereas `bit α` is `(7 / 4, 0)`-competitive (`bit_isCompetitive`). -/
theorem not_det_isCompetitive_seven_fourths (A : DetStrategy (problem α))
    (hα : 8 ≤ Fintype.card α) (b : Nat) :
    ¬ RandStrategy.IsCompetitive (PMF.pure A) (7 / 4) b :=
  not_det_isCompetitive_of_lt_rat A (p := 7) (q := 4) (by decide) (by omega) b

end Cslib.DataStructure.ListUpdate
