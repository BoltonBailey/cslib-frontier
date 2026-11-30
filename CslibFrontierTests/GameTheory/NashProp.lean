/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.GameTheory.Graphical.NashProp
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# `NashProp` tests: tree exactness and cyclic strict-superset witness

Ordinary `module` client of `CslibFrontier.GameTheory.Graphical.NashProp` exercising:

1. **4-cycle `C₄` strict-superset counterexample** ([Kearns2007], §7.3.3, p. 169): a binary
   graphical game on `SimpleGraph.cycleGraph 4` (`0` matches `1`, `1` matches `2`, `2` matches `3`,
   `3` opposes `0`) over the pure strategy grid `binaryTauGridFinset 1` (`{pure false, pure true}`)
   at `ε = 0`. Exhibits a nonempty post-fixed point `T* ≤ nashPropStep T*` (`T* ≤ nashPropFixpoint`
   by `le_nashPropFixpoint_of_le_step`) so `nashPropFixpoint` retains surviving entries on every
   directed edge of `C₄`, while the game has **no** pure (`binaryTauGridFinset 1`) Nash equilibrium
   at all — demonstrating that on loopy graphs `NashProp` Phase 1 computes a strict superset of
   equilibria.
2. **Entry-count formula on `C₄`**: verifies `nashPropTotalEntries = 2 * 4 * (1 + 1)² = 32` and
   stabilization `nashPropStep_nashPropFixpoint`.
3. **Tree exactness on `P₃` (`0 — 1 — 2`)**: verifies on a tree coordination game that valid pairs
   `(false, false)` survive in both directions of `nashPropFixpoint`, whereas mismatched pairs
   `(true, false)` are eliminated by `nashPropFixpoint_and_symm_iff_exists_isApproxNash` (since no
   pure Nash equilibrium assigns `true` to `0` and `false` to `1`).
-/

@[expose] public section

namespace CslibFrontierTests.GameTheory.NashProp

open Finset Function Cslib.GameTheory Cslib.GameTheory.GraphicalGame

/-! ### 1. Cyclic strict-superset counterexample on `C₄` -/

abbrev cycle4 : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4

instance : DecidableRel cycle4.Adj := by
  intro i j; unfold cycle4; infer_instance

theorem cycle4_adj_01 : cycle4.Adj 0 1 := by decide
theorem cycle4_adj_12 : cycle4.Adj 1 2 := by decide
theorem cycle4_adj_23 : cycle4.Adj 2 3 := by decide
theorem cycle4_adj_30 : cycle4.Adj 3 0 := by decide
private theorem cycle4_not_adj_02 : ¬ cycle4.Adj 0 2 := by decide
private theorem cycle4_not_adj_13 : ¬ cycle4.Adj 1 3 := by decide
private theorem cycle4_not_adj_20 : ¬ cycle4.Adj 2 0 := by decide
private theorem cycle4_not_adj_31 : ¬ cycle4.Adj 3 1 := by decide

/-- Directed mismatch cycle on `C₄`: `0` matches `1`, `1` matches `2`, `2` matches `3`, `3` opposes
`0`. Every vertex depends only on its closed neighborhood in `C₄`, and there is no pure Nash
equilibrium (`a₀ = a₁ = a₂ = a₃ ≠ a₀`). -/
abbrev cycle4MismatchGame : GraphicalGame (Fin 4) (fun _ => Bool) where
  graph := cycle4
  localPayoff i u :=
    match i with
    | 0 => if u ⟨0, Or.inl rfl⟩ == u ⟨1, Or.inr cycle4_adj_01⟩ then 1 else 0
    | 1 => if u ⟨1, Or.inl rfl⟩ == u ⟨2, Or.inr cycle4_adj_12⟩ then 1 else 0
    | 2 => if u ⟨2, Or.inl rfl⟩ == u ⟨3, Or.inr cycle4_adj_23⟩ then 1 else 0
    | 3 => if u ⟨3, Or.inl rfl⟩ != u ⟨0, Or.inr cycle4_adj_30⟩ then 1 else 0

/-- Pure strategy `false` as an element of `binaryTauGridFinset 1`. -/
noncomputable def pureFalseGrid : {x // x ∈ binaryTauGridFinset 1} :=
  ⟨binaryTauGridPoint 1 1, (mem_binaryTauGridFinset_iff le_rfl).mpr
    ⟨isMixedStrategy_iff.mpr ⟨fun b => by cases b <;> norm_num [binaryTauGridPoint],
      by simp only [Fintype.sum_bool, binaryTauGridPoint, ↓reduceIte, Bool.false_eq_true]
         norm_num⟩,
      1, le_rfl, by norm_num [binaryTauGridPoint]⟩⟩

/-- Pure strategy `true` as an element of `binaryTauGridFinset 1`. -/
noncomputable def pureTrueGrid : {x // x ∈ binaryTauGridFinset 1} :=
  ⟨binaryTauGridPoint 1 0, (mem_binaryTauGridFinset_iff le_rfl).mpr
    ⟨isMixedStrategy_iff.mpr ⟨fun b => by cases b <;> norm_num [binaryTauGridPoint],
      by simp only [Fintype.sum_bool, binaryTauGridPoint, ↓reduceIte, Bool.false_eq_true]
         norm_num⟩,
      0, Nat.zero_le 1, by norm_num [binaryTauGridPoint]⟩⟩

private theorem grid1_cases (x : {x // x ∈ binaryTauGridFinset 1}) :
    x = pureFalseGrid ∨ x = pureTrueGrid := by
  have hx := (mem_binaryTauGridFinset_iff le_rfl).mp x.property
  obtain ⟨hmix, k, hk, hkf⟩ := hx
  have hsum : x.val true + x.val false = 1 := by simpa only [Fintype.sum_bool] using hmix.sum_eq_one
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · right
    apply Subtype.ext
    funext b
    cases b
    · simpa [pureTrueGrid, binaryTauGridPoint] using hkf
    · simp only [pureTrueGrid, binaryTauGridPoint, ↓reduceIte, Nat.cast_zero, zero_div, sub_zero]
      simp only [Nat.cast_zero, zero_div] at hkf
      linarith
  · left
    apply Subtype.ext
    funext b
    cases b
    · simpa [pureFalseGrid, binaryTauGridPoint] using hkf
    · simp only [pureFalseGrid, binaryTauGridPoint, ↓reduceIte, Nat.cast_one, div_one, sub_self]
      simp only [Nat.cast_one, div_one] at hkf
      linarith

/-- Nonempty post-fixed point table `T*` on `C₄`: forward edges enforce the matching/mismatching
constraint, while backward edges are constantly `true`. -/
private noncomputable def cycle4WitnessTable :
    NashPropTable cycle4MismatchGame (fun _ => binaryTauGridFinset 1) :=
  fun v w xw xv =>
    match v, w.val with
    | 0, 1 => decide (xv.val false = xw.val false)
    | 1, 2 => decide (xv.val false = xw.val false)
    | 2, 3 => decide (xv.val false = xw.val false)
    | 3, 0 => decide (xv.val false ≠ xw.val false)
    | _, _ => true

private theorem pureFalseGrid_false : pureFalseGrid.val false = 1 := by
  simp [pureFalseGrid, binaryTauGridPoint]

private theorem pureTrueGrid_false : pureTrueGrid.val false = 0 := by
  simp [pureTrueGrid, binaryTauGridPoint]

private def cycle4Next : (v : Fin 4) → cycle4.neighborSet v
  | 0 => ⟨1, cycle4_adj_01⟩
  | 1 => ⟨2, cycle4_adj_12⟩
  | 2 => ⟨3, cycle4_adj_23⟩
  | 3 => ⟨0, cycle4_adj_30⟩

private theorem cycle4_eval_pair {v : Fin 4} {j₁ j₂ : cycle4.neighborSet v} (hne : j₁ ≠ j₂)
    (huniv : (Finset.univ : Finset (cycle4.neighborSet v)) = {j₁, j₂})
    (a : Bool) (nbr : cycle4.neighborSet v → Bool → ℝ)
    (hsum₂ : nbr j₂ true + nbr j₂ false = 1) (f : Bool → ℝ)
    (hpay : ∀ u : cycle4.neighborSet v → Bool,
      cycle4MismatchGame.localNeighborPayoff v a u = f (u j₁)) :
    cycle4MismatchGame.localDeviationPayoff v a nbr =
      nbr j₁ false * f false + nbr j₁ true * f true := by
  rw [localDeviationPayoff_def]
  let e : (cycle4.neighborSet v → Bool) ≃ Bool × Bool :=
    { toFun := fun u => (u j₁, u j₂)
      invFun := fun p j => if j = j₁ then p.1 else p.2
      left_inv := fun u => funext fun j => by
        have hj : j ∈ ({j₁, j₂} : Finset _) := huniv ▸ Finset.mem_univ j
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · simp
        · simp [hne.symm]
      right_inv := fun ⟨_, _⟩ => by simp [hne.symm] }
  have hsum := Fintype.sum_equiv e
    (fun u => (∏ j : cycle4.neighborSet v, nbr j (u j)) *
      cycle4MismatchGame.localNeighborPayoff v a u)
    (fun p => (nbr j₁ p.1 * nbr j₂ p.2) * f p.1)
    fun u => by
      rw [hpay u, huniv, Finset.prod_pair hne]
      rfl
  rw [hsum, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  linear_combination (nbr j₁ true * f true + nbr j₁ false * f false) * hsum₂

private theorem cycle4_localPayoff_eval (v : Fin 4) (a : Bool)
    (nbr : cycle4.neighborSet v → Bool → ℝ)
    (hnbr : ∀ j, nbr j = pureFalseGrid.val ∨ nbr j = pureTrueGrid.val) :
    cycle4MismatchGame.localDeviationPayoff v a nbr =
      match v with
      | 0 => if a then 1 - nbr (cycle4Next 0) false else nbr (cycle4Next 0) false
      | 1 => if a then 1 - nbr (cycle4Next 1) false else nbr (cycle4Next 1) false
      | 2 => if a then 1 - nbr (cycle4Next 2) false else nbr (cycle4Next 2) false
      | 3 => if a then nbr (cycle4Next 3) false else 1 - nbr (cycle4Next 3) false := by
  have hsum_one (j : cycle4.neighborSet v) : nbr j true + nbr j false = 1 := by
    rcases hnbr j with h | h <;> rw [h] <;>
      simp [pureFalseGrid, pureTrueGrid, binaryTauGridPoint]
  match v with
  | 0 =>
    have h := cycle4_eval_pair (j₁ := ⟨1, cycle4_adj_01⟩) (j₂ := ⟨3, cycle4_adj_30.symm⟩)
      (by decide)
      (by ext ⟨j, hj⟩; match j with
          | 0 => exact absurd hj cycle4.irrefl
          | 1 => simp
          | 2 => exact absurd hj cycle4_not_adj_02
          | 3 => simp)
      a nbr (hsum_one _) (fun b => if a == b then 1 else 0)
      (fun u => by
        rw [localNeighborPayoff_def]
        dsimp only [cycle4MismatchGame]
        cases a <;> cases hu : u ⟨1, cycle4_adj_01⟩ <;> simp [hu])
    rw [h]
    have h1 := hsum_one ⟨1, cycle4_adj_01⟩
    cases a
    · simp [cycle4Next]
    · simp [cycle4Next]; linarith
  | 1 =>
    have h := cycle4_eval_pair (j₁ := ⟨2, cycle4_adj_12⟩) (j₂ := ⟨0, cycle4_adj_01.symm⟩)
      (by decide)
      (by ext ⟨j, hj⟩; match j with
          | 0 => simp
          | 1 => exact absurd hj cycle4.irrefl
          | 2 => simp
          | 3 => exact absurd hj cycle4_not_adj_13)
      a nbr (hsum_one _) (fun b => if a == b then 1 else 0)
      (fun u => by
        rw [localNeighborPayoff_def]
        dsimp only [cycle4MismatchGame]
        cases a <;> cases hu : u ⟨2, cycle4_adj_12⟩ <;> simp [hu])
    rw [h]
    have h1 := hsum_one ⟨2, cycle4_adj_12⟩
    cases a
    · simp [cycle4Next]
    · simp [cycle4Next]; linarith
  | 2 =>
    have h := cycle4_eval_pair (j₁ := ⟨3, cycle4_adj_23⟩) (j₂ := ⟨1, cycle4_adj_12.symm⟩)
      (by decide)
      (by ext ⟨j, hj⟩; match j with
          | 0 => exact absurd hj cycle4_not_adj_20
          | 1 => simp
          | 2 => exact absurd hj cycle4.irrefl
          | 3 => simp)
      a nbr (hsum_one _) (fun b => if a == b then 1 else 0)
      (fun u => by
        rw [localNeighborPayoff_def]
        dsimp only [cycle4MismatchGame]
        cases a <;> cases hu : u ⟨3, cycle4_adj_23⟩ <;> simp [hu])
    rw [h]
    have h1 := hsum_one ⟨3, cycle4_adj_23⟩
    cases a
    · simp [cycle4Next]
    · simp [cycle4Next]; linarith
  | 3 =>
    have h := cycle4_eval_pair (j₁ := ⟨0, cycle4_adj_30⟩) (j₂ := ⟨2, cycle4_adj_23.symm⟩)
      (by decide)
      (by ext ⟨j, hj⟩; match j with
          | 0 => simp
          | 1 => exact absurd hj cycle4_not_adj_31
          | 2 => simp
          | 3 => exact absurd hj cycle4.irrefl)
      a nbr (hsum_one _) (fun b => if a != b then 1 else 0)
      (fun u => by
        rw [localNeighborPayoff_def]
        dsimp only [cycle4MismatchGame]
        cases a <;> cases hu : u ⟨0, cycle4_adj_30⟩ <;> simp [hu])
    rw [h]
    have h1 := hsum_one ⟨0, cycle4_adj_30⟩
    cases a
    · simp [cycle4Next]; linarith
    · simp [cycle4Next]

/-- `cycle4MismatchGame` has **no** pure (`binaryTauGridFinset 1`) Nash equilibrium. -/
theorem cycle4MismatchGame_no_grid1_nash :
    ¬ ∃ q : Fin 4 → Bool → ℝ,
      (∀ i, q i ∈ binaryTauGridFinset 1) ∧ cycle4MismatchGame.IsApproxNash 0 q := by
  rintro ⟨q, hq_allow, hq_nash⟩
  have hloc := cycle4MismatchGame.isApproxNash_iff_local.mp hq_nash
  have hq_cases (i : Fin 4) : q i = pureFalseGrid.val ∨ q i = pureTrueGrid.val := by
    rcases grid1_cases ⟨q i, hq_allow i⟩ with h | h
    · left; exact congrArg Subtype.val h
    · right; exact congrArg Subtype.val h
  have h0f := cycle4_localPayoff_eval 0 false (fun j => q j.val) (fun j => hq_cases j.val)
  have h0t := cycle4_localPayoff_eval 0 true (fun j => q j.val) (fun j => hq_cases j.val)
  have h1f := cycle4_localPayoff_eval 1 false (fun j => q j.val) (fun j => hq_cases j.val)
  have h1t := cycle4_localPayoff_eval 1 true (fun j => q j.val) (fun j => hq_cases j.val)
  have h2f := cycle4_localPayoff_eval 2 false (fun j => q j.val) (fun j => hq_cases j.val)
  have h2t := cycle4_localPayoff_eval 2 true (fun j => q j.val) (fun j => hq_cases j.val)
  have h3f := cycle4_localPayoff_eval 3 false (fun j => q j.val) (fun j => hq_cases j.val)
  have h3t := cycle4_localPayoff_eval 3 true (fun j => q j.val) (fun j => hq_cases j.val)
  have hbr0f := (hloc 0).2 false; have hbr0t := (hloc 0).2 true
  have hbr1f := (hloc 1).2 false; have hbr1t := (hloc 1).2 true
  have hbr2f := (hloc 2).2 false; have hbr2t := (hloc 2).2 true
  have hbr3f := (hloc 3).2 false; have hbr3t := (hloc 3).2 true
  simp only [Fintype.sum_bool, add_zero, h0f, h0t, h1f, h1t, h2f, h2t, h3f, h3t, cycle4Next,
    Bool.false_eq_true, ↓reduceIte] at hbr0f hbr0t hbr1f hbr1t hbr2f hbr2t hbr3f hbr3t
  rcases hq_cases 0 with h0 | h0 <;> rcases hq_cases 1 with h1 | h1 <;>
    rcases hq_cases 2 with h2 | h2 <;> rcases hq_cases 3 with h3 | h3
  all_goals
    simp only [h0, h1, h2, h3, pureFalseGrid, pureTrueGrid, binaryTauGridPoint,
      Bool.false_eq_true, ↓reduceIte] at hbr0f hbr0t hbr1f hbr1t hbr2f hbr2t hbr3f hbr3t
    linarith

private noncomputable def flipGrid1 (x : {x // x ∈ binaryTauGridFinset 1}) :
    {x // x ∈ binaryTauGridFinset 1} :=
  open Classical in
  if x.val false = 1 then pureTrueGrid else pureFalseGrid

private theorem cycle4_witness_br (v : Fin 4) (w : cycle4.neighborSet v)
    (xw xv : {x // x ∈ binaryTauGridFinset 1})
    (h : cycle4WitnessTable v w xw xv = true)
    (u : OtherNeighbors cycle4 v w.val → {x // x ∈ binaryTauGridFinset 1})
    (hu : ∀ c : OtherNeighbors cycle4 v w.val,
      (v = 0 ∧ w.val = 1 → u c = flipGrid1 xv) ∧
      (v = 0 ∧ w.val = 3 → u c = xv) ∧
      (v = 1 ∧ w.val = 2 → u c = xv) ∧
      (v = 1 ∧ w.val = 0 → u c = xv) ∧
      (v = 2 ∧ w.val = 3 → u c = xv) ∧
      (v = 2 ∧ w.val = 1 → u c = xv) ∧
      (v = 3 ∧ w.val = 0 → u c = xv) ∧
      (v = 3 ∧ w.val = 2 → u c = flipGrid1 xv)) :
    cycle4MismatchGame.IsApproxBestResponse 0 v xv.val
      (assembleOtherNeighbors (S := fun _ => Bool) w xw.val fun c => (u c).val) := by
  refine ⟨((mem_binaryTauGridFinset_iff le_rfl).mp xv.property).1, fun a => ?_⟩
  have hnbr_cases : ∀ j : cycle4.neighborSet v,
      assembleOtherNeighbors (S := fun _ => Bool) w xw.val (fun c => (u c).val) j =
          pureFalseGrid.val ∨
        assembleOtherNeighbors (S := fun _ => Bool) w xw.val (fun c => (u c).val) j =
          pureTrueGrid.val := by
    intro j
    unfold assembleOtherNeighbors
    split_ifs
    · rcases grid1_cases xw with h1 | h1 <;> [left; right] <;>
        simpa only [eq_rec_constant] using congrArg Subtype.val h1
    · rcases grid1_cases (u _) with h1 | h1 <;> [left; right] <;> exact congrArg Subtype.val h1
  have hevf := cycle4_localPayoff_eval v false
    (assembleOtherNeighbors (S := fun _ => Bool) w xw.val fun c => (u c).val) hnbr_cases
  have hevt := cycle4_localPayoff_eval v true
    (assembleOtherNeighbors (S := fun _ => Bool) w xw.val fun c => (u c).val) hnbr_cases
  cases a
  all_goals
    simp only [Fintype.sum_bool, add_zero, hevf, hevt]
    rcases w with ⟨w, hw⟩
    match v, w with
    | 0, 1 =>
      rcases grid1_cases xw with rfl | rfl <;> rcases grid1_cases xv with rfl | rfl <;>
        simp [cycle4WitnessTable, assembleOtherNeighbors, cycle4Next, pureFalseGrid, pureTrueGrid,
          binaryTauGridPoint] at h ⊢
    | 0, 3 =>
      have hu1 : u ⟨1, cycle4_adj_01, show (1 : Fin 4) ≠ 3 by decide⟩ = xv :=
        (hu _).2.1 ⟨rfl, rfl⟩
      rcases grid1_cases xv with rfl | rfl <;>
        simp [assembleOtherNeighbors, cycle4Next, hu1, pureFalseGrid, pureTrueGrid,
          binaryTauGridPoint]
    | 1, 2 =>
      rcases grid1_cases xw with rfl | rfl <;> rcases grid1_cases xv with rfl | rfl <;>
        simp [cycle4WitnessTable, assembleOtherNeighbors, cycle4Next, pureFalseGrid, pureTrueGrid,
          binaryTauGridPoint] at h ⊢
    | 1, 0 =>
      have hu2 : u ⟨2, cycle4_adj_12, show (2 : Fin 4) ≠ 0 by decide⟩ = xv :=
        (hu _).2.2.2.1 ⟨rfl, rfl⟩
      rcases grid1_cases xv with rfl | rfl <;>
        simp [assembleOtherNeighbors, cycle4Next, hu2, pureFalseGrid, pureTrueGrid,
          binaryTauGridPoint]
    | 2, 3 =>
      rcases grid1_cases xw with rfl | rfl <;> rcases grid1_cases xv with rfl | rfl <;>
        simp [cycle4WitnessTable, assembleOtherNeighbors, cycle4Next, pureFalseGrid, pureTrueGrid,
          binaryTauGridPoint] at h ⊢
    | 2, 1 =>
      have hu3 : u ⟨3, cycle4_adj_23, show (3 : Fin 4) ≠ 1 by decide⟩ = xv :=
        (hu _).2.2.2.2.2.1 ⟨rfl, rfl⟩
      rcases grid1_cases xv with rfl | rfl <;>
        simp [assembleOtherNeighbors, cycle4Next, hu3, pureFalseGrid, pureTrueGrid,
          binaryTauGridPoint]
    | 3, 0 =>
      rcases grid1_cases xw with rfl | rfl <;> rcases grid1_cases xv with rfl | rfl <;>
        simp [cycle4WitnessTable, assembleOtherNeighbors, cycle4Next, pureFalseGrid, pureTrueGrid,
          binaryTauGridPoint] at h ⊢
    | 3, 2 =>
      have hu0 : u ⟨0, cycle4_adj_30, show (0 : Fin 4) ≠ 2 by decide⟩ = flipGrid1 xv :=
        (hu _).2.2.2.2.2.2.2 ⟨rfl, rfl⟩
      rcases grid1_cases xv with rfl | rfl <;>
        simp [assembleOtherNeighbors, cycle4Next, hu0, flipGrid1, pureFalseGrid, pureTrueGrid,
          binaryTauGridPoint]
    | 0, 0 => exact absurd hw cycle4.irrefl
    | 0, 2 => exact absurd hw cycle4_not_adj_02
    | 1, 1 => exact absurd hw cycle4.irrefl
    | 1, 3 => exact absurd hw cycle4_not_adj_13
    | 2, 0 => exact absurd hw cycle4_not_adj_20
    | 2, 2 => exact absurd hw cycle4.irrefl
    | 3, 1 => exact absurd hw cycle4_not_adj_31
    | 3, 3 => exact absurd hw cycle4.irrefl

private noncomputable def cycle4WitnessChoice (v w : Fin 4)
    (xv : {x // x ∈ binaryTauGridFinset 1}) : {x // x ∈ binaryTauGridFinset 1} :=
  match v, w with
  | 0, 1 => flipGrid1 xv
  | 0, 3 => xv
  | 1, 2 => xv
  | 1, 0 => xv
  | 2, 3 => xv
  | 2, 1 => xv
  | 3, 0 => xv
  | 3, 2 => flipGrid1 xv
  | _, _ => pureFalseGrid

private theorem cycle4WitnessTable_step_ok (v w c : Fin 4) (hw : cycle4.Adj v w)
    (hc_adj : cycle4.Adj v c) (hc_ne : c ≠ w) (xv : {x // x ∈ binaryTauGridFinset 1}) :
    cycle4WitnessTable c ⟨v, hc_adj.symm⟩ xv (cycle4WitnessChoice v w xv) = true := by
  match v, w, c with
  | 0, 1, 3 =>
    rcases grid1_cases xv with rfl | rfl <;>
      simp [cycle4WitnessTable, cycle4WitnessChoice, flipGrid1, pureFalseGrid_false,
        pureTrueGrid_false]
  | 0, 3, 1 => simp [cycle4WitnessTable]
  | 1, 2, 0 =>
    rcases grid1_cases xv with rfl | rfl <;> simp [cycle4WitnessTable, cycle4WitnessChoice]
  | 1, 0, 2 => simp [cycle4WitnessTable]
  | 2, 3, 1 =>
    rcases grid1_cases xv with rfl | rfl <;> simp [cycle4WitnessTable, cycle4WitnessChoice]
  | 2, 1, 3 => simp [cycle4WitnessTable]
  | 3, 0, 2 =>
    rcases grid1_cases xv with rfl | rfl <;> simp [cycle4WitnessTable, cycle4WitnessChoice]
  | 3, 2, 0 => simp [cycle4WitnessTable]
  | 0, 0, _ => exact absurd hw cycle4.irrefl
  | 0, 2, _ => exact absurd hw cycle4_not_adj_02
  | 1, 1, _ => exact absurd hw cycle4.irrefl
  | 1, 3, _ => exact absurd hw cycle4_not_adj_13
  | 2, 0, _ => exact absurd hw cycle4_not_adj_20
  | 2, 2, _ => exact absurd hw cycle4.irrefl
  | 3, 1, _ => exact absurd hw cycle4_not_adj_31
  | 3, 3, _ => exact absurd hw cycle4.irrefl
  | 0, 1, 0 => exact absurd hc_adj cycle4.irrefl
  | 0, 1, 1 => exact absurd rfl hc_ne
  | 0, 1, 2 => exact absurd hc_adj cycle4_not_adj_02
  | 0, 3, 0 => exact absurd hc_adj cycle4.irrefl
  | 0, 3, 2 => exact absurd hc_adj cycle4_not_adj_02
  | 0, 3, 3 => exact absurd rfl hc_ne
  | 1, 2, 1 => exact absurd hc_adj cycle4.irrefl
  | 1, 2, 2 => exact absurd rfl hc_ne
  | 1, 2, 3 => exact absurd hc_adj cycle4_not_adj_13
  | 1, 0, 0 => exact absurd rfl hc_ne
  | 1, 0, 1 => exact absurd hc_adj cycle4.irrefl
  | 1, 0, 3 => exact absurd hc_adj cycle4_not_adj_13
  | 2, 3, 0 => exact absurd hc_adj cycle4_not_adj_20
  | 2, 3, 2 => exact absurd hc_adj cycle4.irrefl
  | 2, 3, 3 => exact absurd rfl hc_ne
  | 2, 1, 0 => exact absurd hc_adj cycle4_not_adj_20
  | 2, 1, 1 => exact absurd rfl hc_ne
  | 2, 1, 2 => exact absurd hc_adj cycle4.irrefl
  | 3, 0, 0 => exact absurd rfl hc_ne
  | 3, 0, 1 => exact absurd hc_adj cycle4_not_adj_31
  | 3, 0, 3 => exact absurd hc_adj cycle4.irrefl
  | 3, 2, 1 => exact absurd hc_adj cycle4_not_adj_31
  | 3, 2, 2 => exact absurd rfl hc_ne
  | 3, 2, 3 => exact absurd hc_adj cycle4.irrefl

/-- `cycle4WitnessTable` is a post-fixed point of `nashPropStep`, so `nashPropFixpoint` retains
strictly positive entries on `C₄` despite the absence of any grid-1 Nash equilibrium. -/
theorem cycle4MismatchGame_nashProp_strict_superset :
    nashPropFixpoint cycle4MismatchGame (fun _ => binaryTauGridFinset 1) 0
        0 ⟨1, cycle4_adj_01⟩ pureFalseGrid pureFalseGrid = true ∧
    ¬ ∃ q : Fin 4 → Bool → ℝ,
      (∀ i, q i ∈ binaryTauGridFinset 1) ∧ cycle4MismatchGame.IsApproxNash 0 q := by
  refine ⟨?_, cycle4MismatchGame_no_grid1_nash⟩
  have hpost : cycle4WitnessTable ≤
      nashPropStep cycle4MismatchGame (fun _ => binaryTauGridFinset 1) 0 cycle4WitnessTable := by
    intro v ⟨w, hw⟩ xw xv
    cases h : cycle4WitnessTable v ⟨w, hw⟩ xw xv
    · exact Bool.false_le _
    · suffices htrue : nashPropStep cycle4MismatchGame (fun _ => binaryTauGridFinset 1) 0
          cycle4WitnessTable v ⟨w, hw⟩ xw xv = true by rw [htrue]
      rw [nashPropStep_eq_true_iff]
      let u : OtherNeighbors cycle4 v w → {x // x ∈ binaryTauGridFinset 1} :=
        fun _ => cycle4WitnessChoice v w xv
      refine ⟨u, fun ⟨c, hc_adj, hc_ne⟩ => cycle4WitnessTable_step_ok v w c hw hc_adj hc_ne xv,
        cycle4_witness_br v ⟨w, hw⟩ xw xv h u fun _ => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨rfl, rfl⟩ <;> rfl⟩
  have hle := le_nashPropFixpoint_of_le_step cycle4MismatchGame
    (fun _ => binaryTauGridFinset 1) 0 hpost
  have hpt := hle 0 ⟨1, cycle4_adj_01⟩ pureFalseGrid pureFalseGrid
  have hw : cycle4WitnessTable 0 ⟨1, cycle4_adj_01⟩ pureFalseGrid pureFalseGrid = true := by
    simp [cycle4WitnessTable]
  rw [hw] at hpt
  cases hres : nashPropFixpoint cycle4MismatchGame (fun _ => binaryTauGridFinset 1) 0
      0 ⟨1, cycle4_adj_01⟩ pureFalseGrid pureFalseGrid
  · rw [hres] at hpt; exact Bool.noConfusion (Bool.le_iff_imp.mp hpt rfl)
  · rfl

/-- Exact directed-edge entry count on `C₄` at `m = 1`: `2 * 4 * 2² = 32`. -/
theorem cycle4MismatchGame_totalEntries :
    nashPropTotalEntries cycle4MismatchGame (fun _ => binaryTauGridFinset 1) = 32 := by
  rw [nashPropTotalEntries_binaryTauGridFinset cycle4MismatchGame le_rfl]
  have hedges : cycle4.edgeFinset.card = 4 := by decide
  rw [hedges]
  norm_num

/-! ### 2. Tree exactness on `P₃` (`0 — 1 — 2`) -/

def p3Parent : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 1

theorem p3Parent_lt : ∀ i : Fin 3, i ≠ 0 → p3Parent i < i := by
  intro i hi; fin_cases i <;> simp [p3Parent] at hi ⊢

abbrev p3Graph : SimpleGraph (Fin 3) := SimpleGraph.parentTree p3Parent

instance : DecidableRel p3Graph.Adj := fun i j =>
  decidable_of_iff ((i ≠ 0 ∧ p3Parent i = j) ∨ (j ≠ 0 ∧ p3Parent j = i))
    (SimpleGraph.parentTree_adj p3Parent_lt).symm

theorem p3_isTree : p3Graph.IsTree := SimpleGraph.parentTree_isTree p3Parent_lt
theorem p3_adj_01 : p3Graph.Adj 0 1 := by decide
theorem p3_adj_10 : p3Graph.Adj 1 0 := by decide
theorem p3_adj_12 : p3Graph.Adj 1 2 := by decide
theorem p3_adj_21 : p3Graph.Adj 2 1 := by decide
private theorem p3_not_adj_02 : ¬ p3Graph.Adj 0 2 := by decide
private theorem p3_not_adj_20 : ¬ p3Graph.Adj 2 0 := by decide

/-- Coordination game on `P₃`: each player earns `1` per agreeing neighbor. -/
abbrev p3CoordGame : GraphicalGame (Fin 3) (fun _ => Bool) where
  graph := p3Graph
  localPayoff i u :=
    match i with
    | 0 => if u ⟨0, Or.inl rfl⟩ == u ⟨1, Or.inr p3_adj_01⟩ then 1 else 0
    | 1 =>
      (if u ⟨1, Or.inl rfl⟩ == u ⟨0, Or.inr p3_adj_10⟩ then 1 else 0) +
      (if u ⟨1, Or.inl rfl⟩ == u ⟨2, Or.inr p3_adj_12⟩ then 1 else 0)
    | 2 => if u ⟨2, Or.inl rfl⟩ == u ⟨1, Or.inr p3_adj_21⟩ then 1 else 0

private theorem p3CoordGame_dev_false (i : Fin 3) (b : Bool) :
    p3CoordGame.localDeviationPayoff i b (fun _ => pureFalseGrid.val) =
      match i with
      | 0 => if b then 0 else 1
      | 1 => if b then 0 else 2
      | 2 => if b then 0 else 1 := by
  rw [localDeviationPayoff_def]
  match i with
  | 0 =>
    let e : (p3Graph.neighborSet 0 → Bool) ≃ Bool :=
      { toFun := fun u => u ⟨1, p3_adj_01⟩
        invFun := fun b _ => b
        left_inv := fun u => funext fun ⟨j, hj⟩ => by
          match j with
          | 0 => exact absurd hj p3Graph.irrefl
          | 1 => rfl
          | 2 => exact absurd hj p3_not_adj_02
        right_inv := fun _ => rfl }
    have huniv : (Finset.univ : Finset (p3Graph.neighborSet 0)) = {⟨1, p3_adj_01⟩} := by
      ext ⟨j, hj⟩
      match j with
      | 0 => exact absurd hj p3Graph.irrefl
      | 1 => simp
      | 2 => exact absurd hj p3_not_adj_02
    have hsum := Fintype.sum_equiv e
      (fun u => (∏ j : p3Graph.neighborSet 0, pureFalseGrid.val (u j)) *
        p3CoordGame.localNeighborPayoff 0 b u)
      (fun x => pureFalseGrid.val x * (if b == x then 1 else 0))
      fun u => by
        rw [huniv, Finset.prod_singleton, localNeighborPayoff_def]
        dsimp only [e, p3CoordGame]
        cases b <;> cases hu : u ⟨1, p3_adj_01⟩ <;> simp [hu]
    rw [hsum, Fintype.sum_bool]
    cases b <;> simp [pureFalseGrid, binaryTauGridPoint]
  | 1 =>
    let e : (p3Graph.neighborSet 1 → Bool) ≃ Bool × Bool :=
      { toFun := fun u => (u ⟨0, p3_adj_10⟩, u ⟨2, p3_adj_12⟩)
        invFun := fun p j => if j.val = 0 then p.1 else p.2
        left_inv := fun u => funext fun ⟨j, hj⟩ => by
          match j with
          | 0 => rfl
          | 1 => exact absurd hj p3Graph.irrefl
          | 2 => rfl
        right_inv := fun _ => rfl }
    have huniv : (Finset.univ : Finset (p3Graph.neighborSet 1)) =
        {⟨0, p3_adj_10⟩, ⟨2, p3_adj_12⟩} := by
      ext ⟨j, hj⟩
      match j with
      | 0 => simp
      | 1 => exact absurd hj p3Graph.irrefl
      | 2 => simp
    have hsum := Fintype.sum_equiv e
      (fun u => (∏ j : p3Graph.neighborSet 1, pureFalseGrid.val (u j)) *
        p3CoordGame.localNeighborPayoff 1 b u)
      (fun p => (pureFalseGrid.val p.1 * pureFalseGrid.val p.2) *
        ((if b == p.1 then 1 else 0) + (if b == p.2 then 1 else 0)))
      fun u => by
        rw [huniv, Finset.prod_pair (by decide), localNeighborPayoff_def]
        dsimp only [e, p3CoordGame]
        cases b <;> cases h0 : u ⟨0, p3_adj_10⟩ <;> cases h2 : u ⟨2, p3_adj_12⟩ <;> simp [h0, h2]
    rw [hsum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    cases b
    · simp [pureFalseGrid, binaryTauGridPoint]; norm_num
    · simp [pureFalseGrid, binaryTauGridPoint]
  | 2 =>
    let e : (p3Graph.neighborSet 2 → Bool) ≃ Bool :=
      { toFun := fun u => u ⟨1, p3_adj_21⟩
        invFun := fun b _ => b
        left_inv := fun u => funext fun ⟨j, hj⟩ => by
          match j with
          | 0 => exact absurd hj p3_not_adj_20
          | 1 => rfl
          | 2 => exact absurd hj p3Graph.irrefl
        right_inv := fun _ => rfl }
    have huniv : (Finset.univ : Finset (p3Graph.neighborSet 2)) = {⟨1, p3_adj_21⟩} := by
      ext ⟨j, hj⟩
      match j with
      | 0 => exact absurd hj p3_not_adj_20
      | 1 => simp
      | 2 => exact absurd hj p3Graph.irrefl
    have hsum := Fintype.sum_equiv e
      (fun u => (∏ j : p3Graph.neighborSet 2, pureFalseGrid.val (u j)) *
        p3CoordGame.localNeighborPayoff 2 b u)
      (fun x => pureFalseGrid.val x * (if b == x then 1 else 0))
      fun u => by
        rw [huniv, Finset.prod_singleton, localNeighborPayoff_def]
        dsimp only [e, p3CoordGame]
        cases b <;> cases hu : u ⟨1, p3_adj_21⟩ <;> simp [hu]
    rw [hsum, Fintype.sum_bool]
    cases b <;> simp [pureFalseGrid, binaryTauGridPoint]

/-- On the tree `P₃`, `(false, false)` survives bidirectionally in `nashPropFixpoint`, whereas the
mismatched pair `(true, false)` is refuted (cannot survive in both directions). -/
theorem p3CoordGame_nashProp_exact :
    (nashPropFixpoint p3CoordGame (fun _ => binaryTauGridFinset 1) 0
        1 ⟨0, p3_adj_10⟩ pureFalseGrid pureFalseGrid = true ∧
      nashPropFixpoint p3CoordGame (fun _ => binaryTauGridFinset 1) 0
        0 ⟨1, p3_adj_01⟩ pureFalseGrid pureFalseGrid = true) ∧
    ¬ (nashPropFixpoint p3CoordGame (fun _ => binaryTauGridFinset 1) 0
        1 ⟨0, p3_adj_10⟩ pureTrueGrid pureFalseGrid = true ∧
      nashPropFixpoint p3CoordGame (fun _ => binaryTauGridFinset 1) 0
        0 ⟨1, p3_adj_01⟩ pureFalseGrid pureTrueGrid = true) := by
  rw [nashPropFixpoint_and_symm_iff_exists_isApproxNash p3_isTree p3_adj_10,
    nashPropFixpoint_and_symm_iff_exists_isApproxNash p3_isTree p3_adj_10]
  constructor
  · refine ⟨fun _ => pureFalseGrid.val, fun _ => pureFalseGrid.property, ?_, rfl, rfl⟩
    rw [p3CoordGame.isApproxNash_iff_local]
    intro i
    refine ⟨((mem_binaryTauGridFinset_iff le_rfl).mp pureFalseGrid.property).1, fun a => ?_⟩
    simp only [Fintype.sum_bool, add_zero, p3CoordGame_dev_false]
    simp only [pureFalseGrid, binaryTauGridPoint]
    match i with
    | 0 => cases a <;> norm_num
    | 1 => cases a <;> norm_num
    | 2 => cases a <;> norm_num
  · rintro ⟨q, _, hq_nash, hq0, hq1⟩
    have hbr0 := (p3CoordGame.isApproxNash_iff_local.mp hq_nash 0).2 false
    have hdev (b : Bool) : p3CoordGame.localDeviationPayoff 0 b (fun j => q j.val) =
        if b then 0 else 1 := by
      rw [localDeviationPayoff_def]
      let e : (p3Graph.neighborSet 0 → Bool) ≃ Bool :=
        { toFun := fun u => u ⟨1, p3_adj_01⟩
          invFun := fun b _ => b
          left_inv := fun u => funext fun ⟨j, hj⟩ => by
            match j with
            | 0 => exact absurd hj p3Graph.irrefl
            | 1 => rfl
            | 2 => exact absurd hj p3_not_adj_02
          right_inv := fun _ => rfl }
      have huniv : (Finset.univ : Finset (p3Graph.neighborSet 0)) = {⟨1, p3_adj_01⟩} := by
        ext ⟨j, hj⟩
        match j with
        | 0 => exact absurd hj p3Graph.irrefl
        | 1 => simp
        | 2 => exact absurd hj p3_not_adj_02
      have hsum := Fintype.sum_equiv e
        (fun u => (∏ j : p3Graph.neighborSet 0, q j.val (u j)) *
          p3CoordGame.localNeighborPayoff 0 b u)
        (fun x => q 1 x * (if b == x then 1 else 0))
        fun u => by
          rw [huniv, Finset.prod_singleton, localNeighborPayoff_def]
          dsimp only [e, p3CoordGame]
          cases b <;> cases hu : u ⟨1, p3_adj_01⟩ <;> simp [hu]
      rw [hsum, Fintype.sum_bool, hq1]
      cases b <;> simp [pureFalseGrid, binaryTauGridPoint]
    simp only [Fintype.sum_bool, add_zero, hdev, hq0, pureTrueGrid, binaryTauGridPoint] at hbr0
    norm_num at hbr0

end CslibFrontierTests.GameTheory.NashProp
