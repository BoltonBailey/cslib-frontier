/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
public import CslibFrontier.DataStructure.SplayTree.Geometry.History
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotAccounting
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotGridStep

/-!
# Linear bounds for pattern-avoiding weakly visible grids and Greedy BST

This module connects list-level permutation pattern avoidance (`ContainsListPattern` /
`AvoidsListPattern`) to `PermutationPattern.ContainsPermutation` on `initialGrid X`, closes the
multiscale profile recurrence via `rightwardGridStep_of_avoidsPermutation`, and establishes:

1. `weaklyVisible_linear`: linear bounds `G.card ≤ C * n` for weakly visible grids on
   pattern-avoiding access sequences with `X.length = n` and additive initial accounting.
2. `exists_positiveRowCostFrom_le_mul_length_of_avoidsPermutation`: uniform `O_s(n)` bounds for
   ordinary Geometric Greedy on pattern-avoiding sequences of length `n` (allowing repeated keys),
   from any initial history represented below row `1` (generalizing empty and initial-BST states).

Adapted from [Zhou2026DynamicallySuboptimal]:
https://github.com/orbitingflea/dynamically-suboptimal/blob/cec89367d5137bf8334b522171bdb377db2ac8cf/DynamicallySuboptimal/Abstract.lean
(definitions at lines 24–66 and 160–230, theorems at lines 359–364 and 375–383).

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.containsPermutation_initialGrid_iff`,
  `Cslib.DataStructure.SplayTree.Geometry.avoidsPermutation_initialGrid_iff`: equivalence between
  grid and list pattern avoidance.
* `exists_card_le_mul_length_of_mul_profile_budget_of_length_eq`:
  weakly visible linear bound under a multiplicative width-one profile budget.
* `Cslib.DataStructure.SplayTree.Geometry.weaklyVisible_linear`: weakly visible grid linear bound.
* `exists_positiveRowCostFrom_le_mul_length_of_avoidsPermutation`:
  ordinary Geometric Greedy linear bound.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.PermutationPattern

/-! ### List-level pattern containment and avoidance -/

/-- Grid pattern containment on `initialGrid X` coincides with list pattern containment on `X`. -/
theorem containsPermutation_initialGrid_iff {s n : ℕ} (π : Equiv.Perm (Fin s))
    (X : List (Fin n)) :
    ContainsPermutation π (initialGrid X) ↔ ContainsListPattern π X := by
  constructor
  · rintro ⟨r, c, hr, hc, hmem⟩
    refine ⟨fun i => (r i - 1).toNat, c, fun i j hij => ?_, hc, fun i => ?_⟩
    · obtain ⟨_, _, ha⟩ := mem_initialGrid_iff.mp (hmem i)
      obtain ⟨_, _, hb⟩ := mem_initialGrid_iff.mp (hmem j)
      have := hr hij
      have := congrArg Prod.snd ha
      have := congrArg Prod.snd hb
      dsimp only
      omega
    · obtain ⟨idx, hidx, he⟩ := mem_initialGrid_iff.mp (hmem i)
      have := congrArg Prod.snd he
      simpa only [show (r i - 1).toNat = idx by omega, List.getElem?_eq_getElem hidx] using
        congrArg some (congrArg Prod.fst he : c (π i) = X[idx]'hidx).symm
  · rintro ⟨time, key, htime, hkey, hmem⟩
    refine ⟨fun i => ((time i + 1 : ℕ) : ℤ), key,
      fun i j hij => Int.ofNat_lt.mpr (Nat.succ_lt_succ (htime hij)), hkey, fun i => ?_⟩
    obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp (hmem i)
    exact mem_initialGrid_iff.mpr ⟨time i, hi, Prod.ext hval.symm rfl⟩

/-- Grid pattern avoidance on `initialGrid X` coincides with list pattern avoidance on `X`. -/
theorem avoidsPermutation_initialGrid_iff {s n : ℕ} (π : Equiv.Perm (Fin s)) (X : List (Fin n)) :
    AvoidsPermutation π (initialGrid X) ↔ AvoidsListPattern π X :=
  (containsPermutation_initialGrid_iff π X).not

/-! ### Weakly visible grid linear bounds -/

/-- A pattern-avoiding weakly visible grid with initial accounting `N ≤ B * (X.length + F 1)`
has a linear point bound with constant depending only on `(s, B)`. Requests in `X` may repeat. -/
theorem exists_card_le_mul_length_of_mul_profile_budget_of_length_eq (s B : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ) (X : List (Fin n)) (G : History n),
      X.length = n → WeaklyVisible X G → AvoidsPermutation π (initialGrid X) →
      G.card ≤ B * (X.length + twoDirectionProfile X 1 G) →
      G.card ≤ C * X.length :=
  exists_card_le_mul_length_of_rightward_grid_step s B (gridStepConstant s) (s * 7 - 1)
    fun _ hlen hweak havoid => rightwardGridStep_of_avoidsPermutation hweak hlen _ havoid

/-- Every weakly visible grid `G` on a pattern-avoiding access list `X` of length `n` with
`G.card ≤ b * (X.length + (strictlyVisible X G).card)` has size at most `C * n`. -/
theorem weaklyVisible_linear (s b : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ) (X : List (Fin n)) (G : History n),
      X.length = n → AvoidsPermutation π (initialGrid X) → WeaklyVisible X G →
      G.card ≤ b * (X.length + (strictlyVisible X G).card) → G.card ≤ C * n := by
  obtain ⟨C, hC⟩ :=
    exists_card_le_mul_length_of_mul_profile_budget_of_length_eq s (2 * b + 1)
  refine ⟨C, fun π n X G hlen havoid hv hG => ?_⟩
  have hu := card_representatives_le_length_add_twoDirectionProfile_one X G
  have h1 := hG.trans
    (Nat.mul_le_mul_left b (show _ ≤ 2 * (X.length + twoDirectionProfile X 1 G) by omega))
  rw [← Nat.mul_assoc, Nat.mul_comm b 2] at h1
  simpa only [hlen] using
    hC π n X G hlen hv havoid (h1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))

/-! ### Ordinary Greedy positive-row grid and pattern-avoiding linear bound -/

private theorem prior_mem_accumulatedHistoryFrom {n : ℕ}
    {P : History n} {h : HeightState n} {t : ℕ} {X : List (Fin n)} {p : Point n}
    (hp : p ∈ accumulatedHistoryFrom P h t X) (hlt : p.2 < (t : ℤ)) : p ∈ P :=
  ((mem_historyFromTrace P t (runFrom h t X).trace p).mp hp).resolve_right
    fun ⟨_, _, _, hrow⟩ => by omega

private theorem greedy_previous_date_le_of_record {n : ℕ}
    {P : History n} {h : HeightState n} {t : ℕ} {a x z : Fin n} {X : List (Fin n)}
    (rep : Represents P h) (below : HistoryBelow P t) (hrecord : recordVisible h a x)
    (hz : keyBetween a x z) (hzx : z ≠ x) :
    let G := (accumulatedHistoryFrom P h t (a :: X)).filter fun p => 0 < p.2
    colHeightBelow G z (t : ℤ) ≤ colHeightBelow G x (t : ℤ) ∧
      (0 < colHeightBelow G x (t : ℤ) →
        colHeightBelow G z (t : ℤ) < colHeightBelow G x (t : ℤ)) := by
  let G := (accumulatedHistoryFrom P h t (a :: X)).filter fun p => 0 < p.2
  obtain ⟨u, huP, hu⟩ := rep.2 x hrecord.2.1
  have hcol {y : Fin n} {r : ℤ} (hr : r ∈ colRowsBelow G y (t : ℤ)) : (y, r) ∈ P :=
    prior_mem_accumulatedHistoryFrom (Finset.mem_filter.mp (mem_colRowsBelow.mp hr).1).1
      (mem_colRowsBelow.mp hr).2
  have hxdate : colHeightBelow G x (t : ℤ) = max 0 u := le_antisymm
    ((Finset.fold_max_le _).mpr ⟨le_max_left _ _, fun r hr =>
      (WithBot.coe_le_coe.mp (hu ▸ rep.1 (x, r) (hcol hr))).trans (le_max_right _ _)⟩)
    (max_le (colHeightBelow_nonneg _ _ _) (if hup : 0 < u then
      le_colHeightBelow_of_mem
        (Finset.mem_filter.mpr ⟨subset_accumulatedHistoryFrom P h t (a :: X) huP, hup⟩)
        (below _ huP)
      else (le_of_not_gt hup).trans (colHeightBelow_nonneg _ _ _)))
  have hzprev : ∀ r ∈ colRowsBelow G z (t : ℤ), r < u := fun r hr =>
    WithBot.coe_lt_coe.mp (hu ▸ (rep.1 (z, r) (hcol hr)).trans_lt (hrecord.2.2 z hz hzx))
  dsimp only
  rw [hxdate, colHeightBelow]
  refine ⟨(Finset.fold_max_le _).mpr
      ⟨le_max_left _ _, fun r hr => (hzprev r hr).le.trans (le_max_right _ _)⟩,
    fun hpos => ?_⟩
  rw [max_eq_right (by omega)] at hpos ⊢
  exact (Finset.fold_max_lt _).mpr ⟨hpos, hzprev⟩

private theorem greedy_previous_date_le_of_mem_accumulatedHistoryFrom {n : ℕ}
    {P : History n} {h : HeightState n} {t : ℕ} {X : List (Fin n)}
    {k : ℕ} {x z : Fin n} (rep : Represents P h) (below : HistoryBelow P t)
    (hk : k < X.length) (hx : (x, ((t + k : ℕ) : ℤ)) ∈ accumulatedHistoryFrom P h t X)
    (hne : x ≠ X[k]) (hz : keyBetween X[k] x z) (hzx : z ≠ x) :
    let G := (accumulatedHistoryFrom P h t X).filter fun p => 0 < p.2
    colHeightBelow G z ((t + k : ℕ) : ℤ) ≤ colHeightBelow G x ((t + k : ℕ) : ℤ) ∧
      (0 < colHeightBelow G x ((t + k : ℕ) : ℤ) →
        colHeightBelow G z ((t + k : ℕ) : ℤ) < colHeightBelow G x ((t + k : ℕ) : ℤ)) := by
  induction X generalizing P h t k with
  | nil => simp at hk
  | cons a X ih =>
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero] at hx hne hz ⊢
      have ht := (mem_addRow.mp (prior_mem_accumulatedHistoryFrom
        (accumulatedHistoryFrom_cons .. ▸ hx) (by omega))).resolve_left fun hxP =>
        lt_irrefl _ (below _ hxP)
      exact greedy_previous_date_le_of_record rep below
        ((mem_touchSet.mp ht.1).resolve_left hne) hz hzx
    | succ k =>
      rw [accumulatedHistoryFrom_cons, show t + k.succ = t + 1 + k by omega] at hx ⊢
      exact ih (rep.addRow_updateHeights (rep.freshAt below))
        (addRow_historyBelow_succ below) (Nat.lt_of_succ_lt_succ hk) hx hne hz

/-- Uniform linear bound on `positiveRowCostFrom` for pattern-avoiding access lists of length `n`
(allowing repeated keys) and any initial history represented below row `1`. -/
theorem exists_positiveRowCostFrom_le_mul_length_of_avoidsPermutation (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ) (initial : History n) (heights : HeightState n),
      Represents initial heights → HistoryBelow initial 1 → ∀ (X : List (Fin n)),
      X.length = n → AvoidsPermutation π (initialGrid X) →
        positiveRowCostFrom heights X ≤ C * X.length := by
  obtain ⟨C, hC⟩ := exists_card_le_mul_length_of_mul_profile_budget_of_length_eq s 3
  refine ⟨C, fun π n initial heights rep below X hlen havoid => ?_⟩
  let G := (accumulatedHistoryFrom initial heights 1 X).filter fun p => 0 < p.2
  have hrec {p : Point n} (hp : p ∈ G) :
      ∃ (k : ℕ) (hk : k < X.length), p.2 = ((k + 1 : ℕ) : ℤ) ∧
        (p.1 ≠ X[k]'hk → WeakPreviousRecord G (X[k]'hk) p.1 p.2 ∧
          (0 < colHeightBelow G p.1 p.2 → StrictPreviousRecord G (X[k]'hk) p.1 p.2)) := by
    obtain ⟨hmem, hpos⟩ := Finset.mem_filter.mp hp
    have hlt := accumulatedHistoryFrom_historyBelow X below p hmem
    have hk : (p.2 - 1).toNat < X.length := by omega
    have hrow : p.2 = (((p.2 - 1).toNat + 1 : ℕ) : ℤ) := by omega
    refine ⟨(p.2 - 1).toNat, hk, hrow, fun hneq => ?_⟩
    have hdate {z : Fin n} (hz : keyBetween (X[(p.2 - 1).toNat]'hk) p.1 z) (hzx : z ≠ p.1) := by
      simpa only [G, Nat.add_comm 1 _, ← hrow] using
        greedy_previous_date_le_of_mem_accumulatedHistoryFrom (k := (p.2 - 1).toNat) rep below hk
          (by simpa only [Nat.add_comm 1 _, ← hrow] using hmem) hneq hz hzx
    exact ⟨fun z hz => if hzx : z = p.1 then hzx ▸ le_rfl else (hdate hz hzx).1,
      fun hposc => ⟨hneq, hposc, fun z hz hzx => (hdate hz hzx).2 hposc⟩⟩
  have hgrid : G.card ≤ 2 * X.length + (strictlyVisible X G).card :=
    card_grid_le_twice_length_add_representatives
      (fun p hp => (Finset.mem_filter.mp hp).2) hlen.ge fun p hp hp0 hpos => by
        obtain ⟨k, hk, hrow, hdom⟩ := hrec hp
        exact ⟨k, hk, hrow,
          (hdom fun h => hp0 (mem_initialGrid_iff.mpr ⟨k, hk, Prod.ext h hrow⟩)).2 hpos⟩
  have hweak : WeaklyVisible X G := fun _ hp => by
    obtain ⟨k, hk, hrow, hdom⟩ := hrec hp
    exact ⟨k, hk, hrow, fun h => (hdom h).1⟩
  have hrep := card_representatives_le_length_add_twoDirectionProfile_one X G
  simpa only [G, card_positive_accumulatedHistoryFrom_one (heights := heights) X below] using
    hC π n X G hlen hweak havoid (by omega)

end Cslib.DataStructure.SplayTree.Geometry
