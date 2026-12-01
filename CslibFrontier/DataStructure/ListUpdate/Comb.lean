/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.ListUpdate.Bit
public import CslibFrontier.DataStructure.ListUpdate.Timestamp
import Cslib.Probability.PMF
import CslibFrontier.Foundations.Data.BitString.Flip

/-!
# The `COMB` algorithm is `8/5`-competitive for list update

This file formalizes the randomized **`COMB`** list-update algorithm of
[Albers, von Stengel, and Werchner, *A Combined BIT and TIMESTAMP Algorithm for the List Update
Problem*][AlbersVonStengelWerchner1995] (see also [Borodin and El-Yaniv, *Online Computation and
Competitive Analysis*, Chapter 1][BorodinElYaniv1998]) in `ListUpdate.problem α` and
`Online.RandStrategy`.

## Algorithm

Before the request sequence begins, `COMB` draws an index uniformly from `Fin 5`: with probability
`4 / 5` it runs `BIT` (`CslibFrontier.DataStructure.ListUpdate.bit`), and with probability `1 / 5`
it runs `Timestamp(0)` (`CslibFrontier.DataStructure.ListUpdate.timestamp0`).

## Proof outline

The proof combines `BIT` and `Timestamp(0)` on every initially ordered pair
`(x, y) ∈ orderedPairs m₀` through the shared 6-state automaton `PairPhase`
(`xx`, `yx`, `xxy`, `yyx`, `xy`, `yy`) from `CslibFrontier.DataStructure.ListUpdate.Timestamp`:

1. **Exact 4-bit law of `BIT` on pairs (`BitPairRel`):** On any pair `(x, y)` initially ordered
   `x` before `y`, the relative order of `x` and `y` in `bitDet` is an exact Boolean function
   `PairPhase.bitInv ph (b x) (b y)` of the current phase `ph` and the current bits `(b x, b y)`
   (`BitPairRel.step`). Averaging over all `2^n` bit vectors via `four_mul_sum_bit_pair` gives the
   exact 4-sum partial cost `PairPhase.bitCost`.
2. **Simultaneous 12-state pairwise potential (`combPairPotential`):** For every `(ph, optInv)` in
   `PairPhase × Bool`, the integer potential `(0, 8), (1, 5), (3, 3), (3, 3), (5, 1), (8, 0)`
   satisfies `bitCost + tsCost + ΔΦ ≤ 8 * pairOffCost` on all 60 single-step transitions (including
   offline swaps on requests outside `{x, y}`).
3. **Telescoping and competitiveness:** Summing over `orderedPairs m₀` and dividing by `5 * 2^n`
   yields `E[COMB] + (3 / 5) * |reqs| ≤ (8 / 5) * scheduleCost + (8 / 5) * inversions m₀ s₀`
   (`expectedCost_comb_add_le`), establishing `(8 / 5, 0)`-competitiveness from a common initial
   arrangement (`comb_isCompetitive`) and `(8 / 5, (4 / 5) * n * (n - 1))`-competitiveness across
   arbitrary initial arrangements (`comb_isCompetitiveAnyInit`).
4. **Separation from deterministic strategies:** By `not_det_isCompetitive_of_lt_rat`, no
   deterministic strategy is `(8 / 5, b)`-competitive for any additive constant `b` once
   `Fintype.card α ≥ 5` (`not_det_isCompetitive_eight_fifths`).

The primary journal text of [AlbersVonStengelWerchner1995] was not inspected firsthand; no internal
theorem or section numbers are claimed.

## Main definitions

* `Cslib.DataStructure.ListUpdate.comb`: the randomized `COMB` strategy (`4/5 * BIT + 1/5 * TS(0)`).

## Main results

* `expectedCost_comb_eq`: `E[COMB] = (4 / 5) * E[BIT] + (1 / 5) * cost(TS(0))`.
* `expectedCost_comb_add_le`: exact amortized cost inequality for `COMB` from arbitrary initial
  arrangements.
* `comb_isCompetitive`, `comb_isCompetitiveAnyInit`: `COMB` is `(8 / 5, 0)`-competitive from a
  common initial arrangement and `(8 / 5, (4 / 5) * n * (n - 1))`-competitive from arbitrary
  arrangements.
* `not_det_isCompetitive_eight_fifths`: strict separation from all deterministic strategies for
  `n ≥ 5`.

## References

* [S. Albers, B. von Stengel, and R. Werchner, *A Combined BIT and TIMESTAMP Algorithm for the List
  Update Problem*][AlbersVonStengelWerchner1995]
* [A. Borodin and R. El-Yaniv, *Online Computation and Competitive Analysis*][BorodinElYaniv1998]
-/

open scoped ENNReal

public section

namespace Cslib.DataStructure.ListUpdate

open Cslib.DataStructure.Online Cslib.Probability.PMF

variable {α : Type} [DecidableEq α]

/-- The randomized `COMB` strategy ([AlbersVonStengelWerchner1995]): with probability `4 / 5` run
`bit α`, and with probability `1 / 5` run `timestamp0 α`. -/
noncomputable def comb (α : Type) [Fintype α] [DecidableEq α] : RandStrategy (problem α) :=
  (uniformOfFintype (Fin 5)).bind fun i =>
    if i.val < 4 then bit α else PMF.pure (timestamp0 α)

/-- Expected cost of `comb α` is `(4 / 5) * E[BIT] + (1 / 5) * cost(TS(0))`. -/
theorem expectedCost_comb_eq [Fintype α] (s₀ : List α) (reqs : List α) :
    RandStrategy.expectedCost (comb α) s₀ reqs =
      (4 : ℝ≥0∞) / 5 * RandStrategy.expectedCost (bit α) s₀ reqs +
        (1 : ℝ≥0∞) / 5 * ((timestamp0 α).cost s₀ reqs : ℝ≥0∞) := by
  rw [comb, RandStrategy.expectedCost_bind, tsum_fintype]
  simp only [uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_five,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
    show (4 : Fin 5).val = 4 from rfl, show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide,
    show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide,
    show ¬ (4 : Nat) < 4 by decide, ↓reduceIte, RandStrategy.expectedCost_pure, div_eq_mul_inv]
  ring

/-! ### Exact 4-bit pairwise law of `BIT` -/

/-- Exact Boolean function giving whether `y` precedes `x` in `BIT`'s list at pairwise phase `ph`,
as a function of the current bits `(b x, b y)`. -/
private def PairPhase.bitInv : PairPhase → Bool → Bool → Bool
  | .xx,  _,  _   => false
  | .yx,  bx, by_ => !bx && by_
  | .xxy, _,  by_ => by_
  | .yyx, bx, _   => !bx
  | .xy,  bx, by_ => !bx || by_
  | .yy,  _,  _   => true

/-- 4-sum partial-cost contribution of `BIT` on `{x, y}` on request `r` (equals `4 * E[cost]`). -/
private def PairPhase.bitCost (x y r : α) (ph : PairPhase) : Nat :=
  (if r = x then
    match ph with
    | .xx => 0 | .yx => 1 | .xxy => 2 | .yyx => 2 | .xy => 3 | .yy => 4
  else 0) +
  (if r = y then
    match ph with
    | .xx => 4 | .yx => 3 | .xxy => 2 | .yyx => 2 | .xy => 1 | .yy => 0
  else 0)

/-- Pairwise invariant linking a `BIT` memory state `m` to the phase `ph` on `(x, y)`. -/
private def BitPairRel (x y : α) (m : BitMem α) (ph : PairPhase) : Prop :=
  m.list.idxOf y < m.list.idxOf x ↔ ph.bitInv (m.bits x) (m.bits y) = true

private theorem BitPairRel.init {m₀ : List α} {x y : α} (hord : m₀.idxOf x < m₀.idxOf y)
    (b : α → Bool) : BitPairRel x y ⟨m₀, b⟩ .xx := by
  simp only [BitPairRel, PairPhase.bitInv, Bool.false_eq_true, iff_false]
  omega

private theorem bitInv_stepFst_true (ph : PairPhase) (by_ : Bool) :
    ph.stepFst.bitInv true by_ = false := by
  cases ph <;> cases by_ <;> rfl

private theorem bitInv_stepFst_false (ph : PairPhase) (by_ : Bool) :
    ph.stepFst.bitInv false by_ = ph.bitInv true by_ := by
  cases ph <;> cases by_ <;> rfl

private theorem bitInv_stepSnd_true (ph : PairPhase) (bx : Bool) :
    ph.stepSnd.bitInv bx true = true := by
  cases ph <;> cases bx <;> rfl

private theorem bitInv_stepSnd_false (ph : PairPhase) (bx : Bool) :
    ph.stepSnd.bitInv bx false = ph.bitInv bx true := by
  cases ph <;> cases bx <;> rfl

/-- `PairPhase.step` tracks `bitStep` on every pair of distinct items. -/
private theorem BitPairRel.step {x y : α} (hxy : x ≠ y) {m : BitMem α}
    (hm : IsArrangement m.list) {ph : PairPhase} (hrel : BitPairRel x y m ph) (r : α) :
    BitPairRel x y (bitStep m r) (ph.step x y r) := by
  simp only [BitPairRel, bitStep, PairPhase.step]
  by_cases hrx : r = x
  · subst hrx
    simp only [↓reduceIte, Function.update_self, Function.update_of_ne hxy.symm]
    cases hbx : m.bits r with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, idxOf_moveToFront_self,
        Nat.not_lt_zero, bitInv_stepFst_true]
    | true =>
      simp only [↓reduceIte, Bool.not_true, bitInv_stepFst_false]
      simpa only [BitPairRel, hbx] using hrel
  · by_cases hry : r = y
    · subst hry
      simp only [hrx, ↓reduceIte, Function.update_of_ne hxy, Function.update_self]
      cases hby : m.bits r with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, idxOf_moveToFront_self,
          bitInv_stepSnd_true, iff_true]
        have hne : (moveToFront r m.list).idxOf x ≠ (moveToFront r m.list).idxOf r :=
          fun h => hxy ((isArrangement_moveToFront hm r).idxOf_inj.1 h)
        rw [idxOf_moveToFront_self] at hne
        omega
      | true =>
        simp only [↓reduceIte, Bool.not_true, bitInv_stepSnd_false]
        simpa only [BitPairRel, hby] using hrel
    · simp only [hrx, hry, ↓reduceIte, Function.update_of_ne (Ne.symm hrx),
        Function.update_of_ne (Ne.symm hry)]
      split_ifs
      · exact hrel
      · rw [idxOf_moveToFront_lt_iff (Ne.symm hry) (Ne.symm hrx)]
        exact hrel

private theorem four_mul_sum_bit_idxOf [Fintype α] {m₀ : List α} (hm₀ : IsArrangement m₀)
    (l : (α → Bool) → List α) (hl : ∀ b, IsArrangement (l b)) (ph : α × α → PairPhase)
    (hrel : ∀ b, ∀ p ∈ orderedPairs m₀, BitPairRel p.1 p.2 ⟨l b, b⟩ (ph p)) (r : α) :
    4 * ∑ b : α → Bool, (l b).idxOf r =
      (∑ p ∈ orderedPairs m₀, (ph p).bitCost p.1 p.2 r) * Fintype.card (α → Bool) := by
  have hrew : ∑ b : α → Bool, (l b).idxOf r =
      ∑ p ∈ orderedPairs m₀, ∑ b : α → Bool,
        ((if r = p.1 ∧ (l b).idxOf p.2 < (l b).idxOf p.1 then 1 else 0) +
          (if r = p.2 ∧ (l b).idxOf p.1 < (l b).idxOf p.2 then 1 else 0)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => (sum_orderedPairs_idxOf hm₀ (hl b) r).symm
  rw [hrew, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hne : p.1 ≠ p.2 := ne_of_mem_orderedPairs hp
  have hcongr :
      ∑ b : α → Bool,
        ((if r = p.1 ∧ (l b).idxOf p.2 < (l b).idxOf p.1 then 1 else 0) +
          (if r = p.2 ∧ (l b).idxOf p.1 < (l b).idxOf p.2 then 1 else 0)) =
      ∑ b : α → Bool,
        ((if r = p.1 ∧ (ph p).bitInv (b p.1) (b p.2) = true then 1 else 0) +
          (if r = p.2 ∧ (ph p).bitInv (b p.1) (b p.2) = false then 1 else 0)) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 := hrel b p hp
    simp only [BitPairRel] at h1
    have h2 : (l b).idxOf p.1 < (l b).idxOf p.2 ↔ (ph p).bitInv (b p.1) (b p.2) = false := by
      have hneq : (l b).idxOf p.1 ≠ (l b).idxOf p.2 := fun h => hne ((hl b).idxOf_inj.1 h)
      cases hbi : (ph p).bitInv (b p.1) (b p.2)
      · simp only [hbi, Bool.false_eq_true, iff_false] at h1
        simp only [iff_true]
        omega
      · simp only [hbi, iff_true] at h1
        simp only [Bool.true_eq_false, iff_false]
        omega
    simp only [h1, h2]
  rw [hcongr]
  have h4 := four_mul_sum_bit_pair hne (fun bx by_ =>
    (if r = p.1 ∧ (ph p).bitInv bx by_ = true then 1 else 0) +
      (if r = p.2 ∧ (ph p).bitInv bx by_ = false then 1 else 0))
  rw [h4]
  congr 1
  generalize ph p = q
  by_cases h1 : r = p.1
  · subst h1
    simp only [↓reduceIte, true_and, hne, false_and, Nat.add_zero, PairPhase.bitCost]
    cases q <;> decide
  · by_cases h2 : r = p.2
    · subst h2
      simp only [h1, ↓reduceIte, false_and, Nat.zero_add, true_and, PairPhase.bitCost]
      cases q <;> decide
    · simp only [h1, h2, ↓reduceIte, false_and, Nat.add_zero, PairPhase.bitCost]

/-! ### 12-state pairwise potential for `COMB` -/

/-- Pairwise potential for `COMB` (`8/5`-competitiveness), indexed by `PairPhase` and whether
`y` precedes `x` in the offline list (`optInv = true`). -/
private def combPairPotential (ph : PairPhase) (optInv : Bool) : Nat :=
  match ph, optInv with
  | .xx,  false => 0
  | .xx,  true  => 8
  | .yx,  false => 1
  | .yx,  true  => 5
  | .xxy, false => 3
  | .xxy, true  => 3
  | .yyx, false => 3
  | .yyx, true  => 3
  | .xy,  false => 5
  | .xy,  true  => 1
  | .yy,  false => 8
  | .yy,  true  => 0

private theorem combPairPotential_step_le {x y : α} (hxy : x ≠ y) {s s' : List α}
    (hs : IsArrangement s) (hs' : IsArrangement s') (ph : PairPhase) (r : α) :
    ph.bitCost x y r + ph.tsCost x y r +
        combPairPotential (ph.step x y r) (decide (s'.idxOf y < s'.idxOf x)) ≤
      8 * pairOffCost x y s r s' + combPairPotential ph (decide (s.idxOf y < s.idxOf x)) :=
  pairPhase_step_le_of_cases hxy hs hs' (c := 8) (pot := combPairPotential)
    (algCost := fun ph r => ph.bitCost x y r + ph.tsCost x y r)
    (fun ph o o' => by
      simp only [PairPhase.bitCost, PairPhase.tsCost, ↓reduceIte, hxy, false_and, Nat.add_zero,
        true_and]
      cases ph <;> cases o <;> cases o' <;> decide)
    (fun ph o o' => by
      simp only [PairPhase.bitCost, PairPhase.tsCost, hxy.symm, ↓reduceIte, false_and, Nat.zero_add,
        true_and]
      cases ph <;> cases o <;> cases o' <;> decide)
    (fun r hrx hry ph o o' => by
      simp only [PairPhase.bitCost, PairPhase.tsCost, hrx, hry, false_and, ↓reduceIte, Nat.add_zero]
      cases ph <;> cases o <;> cases o' <;> decide)
    ph r

/-! ### Telescoping bound and `8/5`-competitiveness -/

variable [Fintype α]

private theorem five_mul_comb_family_le {m₀ s₀ : List α} (hm₀ : IsArrangement m₀)
    (hs₀ : IsArrangement s₀) {reqs : List α} {states : List (List α)}
    (hv : (problem α).ValidSchedule s₀ reqs states) (l : (α → Bool) → List α)
    (hl : ∀ b, IsArrangement (l b)) (tm : TimestampMem α) (htm : IsArrangement tm.list)
    (hinv : TimestampInv tm) (ph : α × α → PairPhase)
    (hbit : ∀ b, ∀ p ∈ orderedPairs m₀, BitPairRel p.1 p.2 ⟨l b, b⟩ (ph p))
    (hts : ∀ p ∈ orderedPairs m₀, TimestampPairRel p.1 p.2 tm (ph p)) :
    4 * (∑ b : α → Bool, (bitDet α b).costFrom ⟨l b, b⟩ reqs) +
        (timestamp0 α).costFrom tm reqs * Fintype.card (α → Bool) +
        (∑ p ∈ orderedPairs m₀,
          combPairPotential ((ph p).run p.1 p.2 reqs)
            (decide (((problem α).finalState s₀ states).idxOf p.2 <
              ((problem α).finalState s₀ states).idxOf p.1))) * Fintype.card (α → Bool) +
        3 * reqs.length * Fintype.card (α → Bool) ≤
      (8 * (problem α).scheduleCost s₀ reqs states +
        ∑ p ∈ orderedPairs m₀,
          combPairPotential (ph p) (decide (s₀.idxOf p.2 < s₀.idxOf p.1))) *
        Fintype.card (α → Bool) := by
  induction hv using Problem.ValidSchedule.induction (P := problem α) generalizing l tm ph with
  | nil s₀ =>
    exact le_of_eq (by
      change 4 * (∑ _b : α → Bool, 0) + 0 * Fintype.card (α → Bool) +
          (∑ p ∈ orderedPairs m₀,
            combPairPotential (ph p) (decide (s₀.idxOf p.2 < s₀.idxOf p.1))) *
            Fintype.card (α → Bool) +
          3 * 0 * Fintype.card (α → Bool) =
        (8 * 0 + ∑ p ∈ orderedPairs m₀,
          combPairPotential (ph p) (decide (s₀.idxOf p.2 < s₀.idxOf p.1))) *
          Fintype.card (α → Bool)
      simp only [Finset.sum_const_zero, Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.add_zero])
  | cons s₀ r rs s' ss hvalid _ ih =>
    let l₁ : (α → Bool) → List α :=
      fun b' => (bitStep ⟨l (Function.update b' r (!b' r)), Function.update b' r (!b' r)⟩ r).list
    let ph' : α × α → PairPhase := fun p => (ph p).step p.1 p.2 r
    have hl₁ : ∀ b', IsArrangement (l₁ b') :=
      fun b' => isArrangement_bitStep (hl (Function.update b' r (!b' r))) r
    have hbit' : ∀ b', ∀ p ∈ orderedPairs m₀, BitPairRel p.1 p.2 ⟨l₁ b', b'⟩ (ph' p) := by
      intro b' p hp
      have hmem : (⟨l₁ b', b'⟩ : BitMem α) =
          bitStep ⟨l (Function.update b' r (!b' r)), Function.update b' r (!b' r)⟩ r := by
        simp only [l₁, bitStep, Function.update_self, Bool.not_not, Function.update_idem,
          Function.update_eq_self]
      rw [hmem]
      exact (hbit (Function.update b' r (!b' r)) p hp).step (ne_of_mem_orderedPairs hp)
        (hl (Function.update b' r (!b' r))) r
    have hts' : ∀ p ∈ orderedPairs m₀, TimestampPairRel p.1 p.2 (timestampStep tm r) (ph' p) :=
      fun p hp => (hts p hp).step (ne_of_mem_orderedPairs hp) htm hinv r
    have hih := ih hvalid.2 l₁ hl₁ (timestampStep tm r) (isArrangement_timestampStep htm r)
      (hinv.step htm r) ph' hbit' hts'
    -- Reindex the `BIT` tail cost sum back along the single-coordinate flip involution.
    have hpull :
        ∑ b' : α → Bool, (bitDet α b').costFrom ⟨l₁ b', b'⟩ rs =
        ∑ b : α → Bool, (bitDet α b).costFrom (bitStep ⟨l b, b⟩ r) rs := by
      rw [← Cslib.BitString.sum_update_not r]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hmem : (⟨l₁ (Function.update b r (!b r)), Function.update b r (!b r)⟩ : BitMem α) =
          bitStep ⟨l b, b⟩ r := by
        simp only [l₁, Function.update_self, Bool.not_not, Function.update_idem,
          Function.update_eq_self, bitStep]
      rw [hmem, bitDet_costFrom_eq (Function.update b r (!b r)) b]
    rw [hpull] at hih
    -- Sum the 12-state pairwise step inequality over all `p ∈ orderedPairs m₀`.
    have hpair := sum_orderedPairs_pairStep_le hm₀ hs₀ hvalid.2 ph r
      (fun p => (ph p).bitCost p.1 p.2 r + (ph p).tsCost p.1 p.2 r) combPairPotential 8 fun p hp =>
        combPairPotential_step_le (ne_of_mem_orderedPairs hp) hs₀ hvalid.2 (ph p) r
    rw [Finset.sum_add_distrib, sum_orderedPairs_tsCost hm₀ htm ph hts r] at hpair
    have hpairN := Nat.mul_le_mul_right (Fintype.card (α → Bool)) hpair
    have hbit4 := four_mul_sum_bit_idxOf hm₀ l hl ph hbit r
    have hbit_step :
        ∑ b : α → Bool, (bitDet α b).costFrom ⟨l b, b⟩ (r :: rs) =
          (∑ b : α → Bool, (l b).idxOf r) + Fintype.card (α → Bool) +
            ∑ b : α → Bool, (bitDet α b).costFrom (bitStep ⟨l b, b⟩ r) rs := by
      have h1 : ∀ b : α → Bool,
          (bitDet α b).costFrom ⟨l b, b⟩ (r :: rs) =
            (l b).idxOf r + 1 + (bitDet α b).costFrom (bitStep ⟨l b, b⟩ r) rs := fun b => by
        change stepCost (l b) r (bitStep ⟨l b, b⟩ r).list + _ = _
        rw [stepCost_bitStep (m := ⟨l b, b⟩) (hl b) r]
        rfl
      simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Nat.mul_one]
    have hts_step :
        (timestamp0 α).costFrom tm (r :: rs) =
          tm.list.idxOf r + 1 + (timestamp0 α).costFrom (timestampStep tm r) rs := by
      change stepCost tm.list r (timestampStep tm r).list + _ = _
      rw [stepCost_timestampStep htm r]
      rfl
    rw [hbit_step, hts_step]
    change _ + _ +
        (∑ p ∈ orderedPairs m₀,
          combPairPotential ((ph' p).run p.1 p.2 rs)
            (decide (((problem α).finalState s' ss).idxOf p.2 <
              ((problem α).finalState s' ss).idxOf p.1))) * Fintype.card (α → Bool) +
        3 * (rs.length + 1) * Fintype.card (α → Bool) ≤
      (8 * (inversions s₀ s' + (s'.idxOf r + 1) + (problem α).scheduleCost s' rs ss) +
        ∑ p ∈ orderedPairs m₀,
          combPairPotential (ph p) (decide (s₀.idxOf p.2 < s₀.idxOf p.1))) *
        Fintype.card (α → Bool)
    have hmul_lhs :
        ((∑ p ∈ orderedPairs m₀, (ph p).bitCost p.1 p.2 r) + tm.list.idxOf r +
            ∑ p ∈ orderedPairs m₀,
              combPairPotential (ph' p) (decide (s'.idxOf p.2 < s'.idxOf p.1))) *
          Fintype.card (α → Bool) =
        4 * (∑ b : α → Bool, (l b).idxOf r) + tm.list.idxOf r * Fintype.card (α → Bool) +
          (∑ p ∈ orderedPairs m₀,
            combPairPotential (ph' p) (decide (s'.idxOf p.2 < s'.idxOf p.1))) *
          Fintype.card (α → Bool) := by
      rw [Nat.add_mul, Nat.add_mul, ← hbit4]
    rw [hmul_lhs] at hpairN
    have hrhs_expand :
        (8 * (inversions s₀ s' + (s'.idxOf r + 1) + (problem α).scheduleCost s' rs ss) +
            ∑ p ∈ orderedPairs m₀,
              combPairPotential (ph p) (decide (s₀.idxOf p.2 < s₀.idxOf p.1))) *
          Fintype.card (α → Bool) =
        (8 * (inversions s₀ s' + s'.idxOf r) +
            ∑ p ∈ orderedPairs m₀,
              combPairPotential (ph p) (decide (s₀.idxOf p.2 < s₀.idxOf p.1))) *
          Fintype.card (α → Bool) +
        8 * Fintype.card (α → Bool) +
        8 * (problem α).scheduleCost s' rs ss * Fintype.card (α → Bool) := by
      ring
    have hih_rhs :
        (8 * (problem α).scheduleCost s' rs ss +
            ∑ p ∈ orderedPairs m₀,
              combPairPotential (ph' p) (decide (s'.idxOf p.2 < s'.idxOf p.1))) *
          Fintype.card (α → Bool) =
        8 * (problem α).scheduleCost s' rs ss * Fintype.card (α → Bool) +
          (∑ p ∈ orderedPairs m₀,
            combPairPotential (ph' p) (decide (s'.idxOf p.2 < s'.idxOf p.1))) *
          Fintype.card (α → Bool) := by
      ring
    have hlen :
        3 * (rs.length + 1) * Fintype.card (α → Bool) =
          3 * rs.length * Fintype.card (α → Bool) + 3 * Fintype.card (α → Bool) := by
      ring
    have hts_mul :
        (tm.list.idxOf r + 1 + (timestamp0 α).costFrom (timestampStep tm r) rs) *
          Fintype.card (α → Bool) =
        tm.list.idxOf r * Fintype.card (α → Bool) + Fintype.card (α → Bool) +
          (timestamp0 α).costFrom (timestampStep tm r) rs * Fintype.card (α → Bool) := by
      ring
    omega

private theorem five_mul_comb_cost_add_length_le {m₀ s₀ : List α} (hm₀ : IsArrangement m₀)
    (hs₀ : IsArrangement s₀) {reqs : List α} {states : List (List α)}
    (hv : (problem α).ValidSchedule s₀ reqs states) :
    4 * (∑ b : α → Bool, (bitDet α b).cost m₀ reqs) +
        (timestamp0 α).cost m₀ reqs * Fintype.card (α → Bool) +
        3 * reqs.length * Fintype.card (α → Bool) ≤
      (8 * (problem α).scheduleCost s₀ reqs states + 8 * inversions m₀ s₀) *
        Fintype.card (α → Bool) := by
  have hinv : TimestampInv (α := α) ⟨m₀, []⟩ :=
    fun k _ _ _ hv => by simp only [List.take_nil, List.count_nil] at hv; omega
  have hbit : ∀ b, ∀ p ∈ orderedPairs m₀, BitPairRel p.1 p.2 ⟨m₀, b⟩ .xx :=
    fun b p hp => BitPairRel.init (Finset.mem_filter.1 hp).2 b
  have hts : ∀ p ∈ orderedPairs m₀, TimestampPairRel p.1 p.2 ⟨m₀, []⟩ .xx :=
    fun p hp => TimestampPairRel.init (Finset.mem_filter.1 hp).2
  have h := five_mul_comb_family_le hm₀ hs₀ hv (fun _ => m₀) (fun _ => hm₀) ⟨m₀, []⟩ hm₀ hinv
    (fun _ => .xx) hbit hts
  have hinit := sum_orderedPairs_init_pot m₀ s₀ (combPairPotential .xx) rfl
  change _ = 8 * inversions m₀ s₀ at hinit
  have hcost_bit :
      ∑ b : α → Bool, (bitDet α b).cost m₀ reqs =
        ∑ b : α → Bool, (bitDet α b).costFrom ⟨m₀, b⟩ reqs :=
    Finset.sum_congr rfl fun b _ => (bitDet α b).cost_eq_costFrom hm₀ reqs
  rw [hcost_bit, (timestamp0 α).cost_eq_costFrom hm₀]
  change 4 * (∑ b : α → Bool, (bitDet α b).costFrom ⟨m₀, b⟩ reqs) +
      (timestamp0 α).costFrom ⟨m₀, []⟩ reqs * Fintype.card (α → Bool) + _ ≤ _
  rw [hinit] at h
  omega

/-- **Expected-cost `COMB` bound** ([AlbersVonStengelWerchner1995]): for every valid offline
schedule `states` serving `reqs` from `s₀`, `COMB` started from `m₀` satisfies
`E[COMB] + (3 / 5) * |reqs| ≤ (8 / 5) * scheduleCost + (8 / 5) * inversions m₀ s₀`. -/
theorem expectedCost_comb_add_le {m₀ s₀ : List α} (hm₀ : IsArrangement m₀)
    (hs₀ : IsArrangement s₀) {reqs : List α} {states : List (List α)}
    (hv : (problem α).ValidSchedule s₀ reqs states) :
    RandStrategy.expectedCost (comb α) m₀ reqs + (3 : ℝ≥0∞) / 5 * reqs.length ≤
      (8 : ℝ≥0∞) / 5 * (problem α).scheduleCost s₀ reqs states +
        (8 : ℝ≥0∞) / 5 * inversions m₀ s₀ := by
  have hnat := five_mul_comb_cost_add_length_le hm₀ hs₀ hv
  have hcast :
      ((4 * (∑ b : α → Bool, (bitDet α b).cost m₀ reqs) +
          (timestamp0 α).cost m₀ reqs * Fintype.card (α → Bool) +
          3 * reqs.length * Fintype.card (α → Bool) : ℕ) : ℝ≥0∞) ≤
        (((8 * (problem α).scheduleCost s₀ reqs states + 8 * inversions m₀ s₀) *
          Fintype.card (α → Bool) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hnat
  have hdiv := ENNReal.div_le_div_right hcast (5 * (Fintype.card (α → Bool) : ℝ≥0∞))
  have hlhs :
      ((4 * (∑ b : α → Bool, (bitDet α b).cost m₀ reqs) +
          (timestamp0 α).cost m₀ reqs * Fintype.card (α → Bool) +
          3 * reqs.length * Fintype.card (α → Bool) : ℕ) : ℝ≥0∞) /
          (5 * (Fintype.card (α → Bool) : ℝ≥0∞)) =
        RandStrategy.expectedCost (comb α) m₀ reqs + (3 : ℝ≥0∞) / 5 * reqs.length := by
    rw [Nat.cast_add, Nat.cast_add, ENNReal.add_div, ENNReal.add_div,
      expectedCost_comb_eq, expectedCost_bit_eq_sum]
    have hterm1 :
        ((4 * (∑ b : α → Bool, (bitDet α b).cost m₀ reqs) : ℕ) : ℝ≥0∞) /
            (5 * (Fintype.card (α → Bool) : ℝ≥0∞)) =
          (4 : ℝ≥0∞) / 5 *
            ((∑ b : α → Bool, ((bitDet α b).cost m₀ reqs : ℝ≥0∞)) /
              (Fintype.card (α → Bool) : ℝ≥0∞)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, div_eq_mul_inv, div_eq_mul_inv,
        div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      ring
    have hterm2 :
        (((timestamp0 α).cost m₀ reqs * Fintype.card (α → Bool) : ℕ) : ℝ≥0∞) /
            (5 * (Fintype.card (α → Bool) : ℝ≥0∞)) =
          (1 : ℝ≥0∞) / 5 * ((timestamp0 α).cost m₀ reqs : ℝ≥0∞) := by
      simpa only [Nat.one_mul, Nat.cast_one] using
        nat_mul_card_bits_div (α := α) 1 ((timestamp0 α).cost m₀ reqs) 5
    rw [hterm1, hterm2, nat_mul_card_bits_div (α := α) 3 reqs.length 5, Nat.cast_ofNat]
  have hrhs :
      (((8 * (problem α).scheduleCost s₀ reqs states + 8 * inversions m₀ s₀) *
          Fintype.card (α → Bool) : ℕ) : ℝ≥0∞) /
          (5 * (Fintype.card (α → Bool) : ℝ≥0∞)) =
        (8 : ℝ≥0∞) / 5 * (problem α).scheduleCost s₀ reqs states +
          (8 : ℝ≥0∞) / 5 * inversions m₀ s₀ := by
    rw [Nat.add_mul, Nat.cast_add, ENNReal.add_div,
      nat_mul_card_bits_div (α := α) 8 _ 5, nat_mul_card_bits_div (α := α) 8 _ 5]
    simp only [Nat.cast_ofNat]
  rwa [hlhs, hrhs] at hdiv

/-- `COMB` is `(8 / 5, 0)`-competitive against an oblivious adversary from a common initial
arrangement ([AlbersVonStengelWerchner1995]). -/
theorem comb_isCompetitive : RandStrategy.IsCompetitive (comb α) (8 / 5) 0 := by
  intro s₀ hs₀ reqs states hv
  have h := expectedCost_comb_add_le hs₀ hs₀ hv
  rw [inversions_self, Nat.cast_zero, mul_zero, add_zero] at h
  exact le_self_add.trans (by simpa only [add_zero] using h)

/-- `COMB` is `(8 / 5, (4 / 5) * n * (n - 1))`-competitive across arbitrary initial arrangements,
where `n = Fintype.card α`. -/
theorem comb_isCompetitiveAnyInit :
    RandStrategy.IsCompetitiveAnyInit (comb α) (8 / 5)
      ((4 : ℝ≥0∞) / 5 * (Fintype.card α * (Fintype.card α - 1) : ℕ)) := by
  intro m₀ s₀ reqs states hm₀ hs₀ hv
  have h := expectedCost_comb_add_le hm₀ hs₀ hv
  have hinv : (8 : ℝ≥0∞) / 5 * inversions m₀ s₀ ≤
      (4 : ℝ≥0∞) / 5 * (Fintype.card α * (Fintype.card α - 1) : ℕ) := by
    have h2 : ((2 * inversions m₀ s₀ : ℕ) : ℝ≥0∞) ≤
        ((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ≥0∞) := by
      exact_mod_cast two_mul_inversions_le m₀ s₀
    have hmul : (4 : ℝ≥0∞) / 5 * ((2 * inversions m₀ s₀ : ℕ) : ℝ≥0∞) ≤
        (4 : ℝ≥0∞) / 5 * ((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ≥0∞) := by
      gcongr
    have hlhs : (4 : ℝ≥0∞) / 5 * ((2 * inversions m₀ s₀ : ℕ) : ℝ≥0∞) =
        (8 : ℝ≥0∞) / 5 * inversions m₀ s₀ := by
      have h45 : (4 : ℝ≥0∞) / 5 * 2 = 8 / 5 := by
        rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ENNReal.mul_div_right_comm]
      rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, h45]
    rwa [hlhs] at hmul
  calc
    RandStrategy.expectedCost (comb α) m₀ reqs
      ≤ RandStrategy.expectedCost (comb α) m₀ reqs + (3 : ℝ≥0∞) / 5 * reqs.length := le_self_add
    _ ≤ (8 : ℝ≥0∞) / 5 * (problem α).scheduleCost s₀ reqs states +
          (8 : ℝ≥0∞) / 5 * inversions m₀ s₀ := h
    _ ≤ (8 : ℝ≥0∞) / 5 * (problem α).scheduleCost s₀ reqs states +
          (4 : ℝ≥0∞) / 5 * (Fintype.card α * (Fintype.card α - 1) : ℕ) := by gcongr

/-- For `Fintype.card α ≥ 5`, no deterministic strategy is `(8 / 5, b)`-competitive for any
additive constant `b`, whereas `comb α` is `(8 / 5, 0)`-competitive (`comb_isCompetitive`). -/
theorem not_det_isCompetitive_eight_fifths (A : DetStrategy (problem α))
    (hα : 5 ≤ Fintype.card α) (b : Nat) :
    ¬ RandStrategy.IsCompetitive (PMF.pure A) (8 / 5) b :=
  not_det_isCompetitive_of_lt_rat A (p := 8) (q := 5) (by decide) (by omega) b

end Cslib.DataStructure.ListUpdate
