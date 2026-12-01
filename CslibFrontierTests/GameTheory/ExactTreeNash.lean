/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.GameTheory.Graphical.ExactTreeNash
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact rectangular-union `TreeNash` (`ExactTreeNash`) tests

Ordinary `module` client of `CslibFrontier.GameTheory.Graphical.ExactTreeNash` exercising:

1. **Asymmetric 2-player matching pennies on `K₂`**: unique strictly mixed Nash equilibrium
   `(p₀ = 1 / 3, p₁ = 2 / 3)` (no pure Nash equilibria). Verifies `exactTreeNash_isMixedNash`,
   `exactTreeNash_rational`, `exactTreeNashTable_length_le`, `exactTreeNashRootTable_length_le`,
   membership of `1 / 3` in `exactTreeNashRootTable`, and non-membership of `0` and `1`
   (ruling out trivial full-interval tables).
2. **3-vertex star `K₁,₂` (`1 — 0 — 2`, root `0` with 2 upstream leaves)**: exercises the `k = 2`
   multiaffine hypercube box (`4` corners) and `ExactTreeNash` with rational payoff matrix.
3. **3-vertex path coordination game (`0 — 1 — 2`) with multiple Nash equilibria**: verifies via
   `isMixedNash_iff_exactTreeNash` that all-`false`, all-`true`, and the symmetric interior mixed
   equilibrium `(1 / 2, 1 / 2, 1 / 2)` are simultaneously represented by `exactTreeNashRootTable`
   and `exactTreeNashTable`.
-/

@[expose] public section

namespace CslibFrontierTests.GameTheory.ExactTreeNash

open Finset Function Cslib.GameTheory Cslib.GameTheory.GraphicalGame

/-! ### 1. Asymmetric 2-player matching pennies on `K₂` -/

def tree2Parent : Fin 2 → Fin 2
  | 0 => 0
  | 1 => 0

theorem tree2Parent_lt : ∀ i : Fin 2, i ≠ 0 → tree2Parent i < i := by
  intro i hi
  fin_cases i <;> simp [tree2Parent] at hi ⊢

abbrev tree2Graph : SimpleGraph (Fin 2) := SimpleGraph.parentTree tree2Parent

instance : DecidableRel tree2Graph.Adj := fun i j =>
  decidable_of_iff ((i ≠ 0 ∧ tree2Parent i = j) ∨ (j ≠ 0 ∧ tree2Parent j = i))
    (SimpleGraph.parentTree_adj tree2Parent_lt).symm

theorem tree2_isTree : tree2Graph.IsTree :=
  SimpleGraph.parentTree_isTree tree2Parent_lt

theorem tree2_adj_01 : tree2Graph.Adj 0 1 := by decide
theorem tree2_adj_10 : tree2Graph.Adj 1 0 := by decide

/-- Asymmetric matching pennies on `K₂` with unique mixed Nash equilibrium
`p₀ false = 1 / 3`, `p₁ false = 2 / 3`. -/
abbrev asymMPGame : GraphicalGame (Fin 2) (fun _ => Bool) where
  graph := tree2Graph
  localPayoff i u :=
    match i with
    | 0 =>
      match u ⟨0, Or.inl rfl⟩, u ⟨1, Or.inr tree2_adj_01⟩ with
      | false, false => 1
      | true, true => 2
      | _, _ => 0
    | 1 =>
      match u ⟨0, Or.inr tree2_adj_10⟩, u ⟨1, Or.inl rfl⟩ with
      | false, true => 2
      | true, false => 1
      | _, _ => 0

private theorem asymMP_dev0 (p : Fin 2 → Bool → ℝ) (a : Bool) :
    asymMPGame.localDeviationPayoff 0 a (fun j => p j.val) =
      if a then 2 * p 1 true else p 1 false := by
  rw [localDeviationPayoff_def]
  let e : (asymMPGame.graph.neighborSet 0 → Bool) ≃ Bool :=
    { toFun := fun u => u ⟨1, tree2_adj_01⟩
      invFun := fun b _ => b
      left_inv := fun u => funext fun ⟨j, hj⟩ => by
        match j with
        | 0 => exact absurd hj tree2Graph.irrefl
        | 1 => rfl
      right_inv := fun _ => rfl }
  have huniv : (Finset.univ : Finset (asymMPGame.graph.neighborSet 0)) = {⟨1, tree2_adj_01⟩} := by
    ext ⟨j, hj⟩
    match j with
    | 0 => exact absurd hj tree2Graph.irrefl
    | 1 => simp
  have hsum := Fintype.sum_equiv e
    (fun u => (∏ j : asymMPGame.graph.neighborSet 0, p j.val (u j)) *
      asymMPGame.localNeighborPayoff 0 a u)
    (fun b => p 1 b * (match a, b with | false, false => 1 | true, true => 2 | _, _ => 0))
    fun u => by
      rw [huniv, Finset.prod_singleton, localNeighborPayoff_def]
      dsimp only [e, asymMPGame]
      cases a <;> cases hu : u ⟨1, tree2_adj_01⟩ <;> simp [hu]
  rw [hsum, Fintype.sum_bool]
  cases a
  · simp
  · simp; ring

private theorem asymMP_dev1 (p : Fin 2 → Bool → ℝ) (a : Bool) :
    asymMPGame.localDeviationPayoff 1 a (fun j => p j.val) =
      if a then 2 * p 0 false else p 0 true := by
  rw [localDeviationPayoff_def]
  let e : (asymMPGame.graph.neighborSet 1 → Bool) ≃ Bool :=
    { toFun := fun u => u ⟨0, tree2_adj_10⟩
      invFun := fun b _ => b
      left_inv := fun u => funext fun ⟨j, hj⟩ => by
        match j with
        | 0 => rfl
        | 1 => exact absurd hj tree2Graph.irrefl
      right_inv := fun _ => rfl }
  have huniv : (Finset.univ : Finset (asymMPGame.graph.neighborSet 1)) = {⟨0, tree2_adj_10⟩} := by
    ext ⟨j, hj⟩
    match j with
    | 0 => simp
    | 1 => exact absurd hj tree2Graph.irrefl
  have hsum := Fintype.sum_equiv e
    (fun u => (∏ j : asymMPGame.graph.neighborSet 1, p j.val (u j)) *
      asymMPGame.localNeighborPayoff 1 a u)
    (fun b => p 0 b * (match b, a with | false, true => 2 | true, false => 1 | _, _ => 0))
    fun u => by
      rw [huniv, Finset.prod_singleton, localNeighborPayoff_def]
      dsimp only [e, asymMPGame]
      cases a <;> cases hu : u ⟨0, tree2_adj_10⟩ <;> simp [hu]
  rw [hsum, Fintype.sum_bool]
  cases a
  · simp
  · simp; ring

theorem asymMPGame_unique_eq {p : Fin 2 → Bool → ℝ} (hp : asymMPGame.toCostGame.IsMixedNash p) :
    p 0 = boolMixed (1 / 3) ∧ p 1 = boolMixed (2 / 3) := by
  have h0 : p 0 = boolMixed (p 0 false) := eq_boolMixed_of_isMixedStrategy (hp.1 0)
  have h1 : p 1 = boolMixed (p 1 false) := eq_boolMixed_of_isMixedStrategy (hp.1 1)
  have h00 := isMixedStrategy_boolMixed_iff.mp (h0 ▸ hp.1 0)
  have h10 := isMixedStrategy_boolMixed_iff.mp (h1 ▸ hp.1 1)
  have hloc := asymMPGame.isMixedNash_toCostGame_iff_local.mp hp
  have hbr0f := (hloc 0).2 false
  have hbr0t := (hloc 0).2 true
  have hbr1f := (hloc 1).2 false
  have hbr1t := (hloc 1).2 true
  simp only [add_zero, Fintype.sum_bool, asymMP_dev0, asymMP_dev1,
    Bool.false_eq_true, ↓reduceIte] at hbr0f hbr0t hbr1f hbr1t
  have hp0_sum : p 0 true = 1 - p 0 false := by rw [h0]; rfl
  have hp1_sum : p 1 true = 1 - p 1 false := by rw [h1]; rfl
  rw [hp0_sum, hp1_sum] at hbr0f hbr0t hbr1f hbr1t
  have hp0_eq : p 0 false = 1 / 3 := by nlinarith
  have hp1_eq : p 1 false = 2 / 3 := by nlinarith
  exact ⟨by rw [h0, hp0_eq], by rw [h1, hp1_eq]⟩

theorem asymMPGame_exactTreeNash_isMixedNash :
    asymMPGame.toCostGame.IsMixedNash (asymMPGame.exactTreeNash tree2_isTree 0) :=
  asymMPGame.exactTreeNash_isMixedNash tree2_isTree 0

theorem asymMPGame_exactTreeNash_coords :
    asymMPGame.exactTreeNash tree2_isTree 0 0 = boolMixed (1 / 3) ∧
      asymMPGame.exactTreeNash tree2_isTree 0 1 = boolMixed (2 / 3) :=
  asymMPGame_unique_eq asymMPGame_exactTreeNash_isMixedNash

theorem asymMPGame_rootTable_mem_one_third :
    ∃ I ∈ asymMPGame.exactTreeNashRootTable tree2_isTree 0, I.mem (1 / 3) := by
  have h := (asymMPGame.isMixedNash_iff_exactTreeNash tree2_isTree 0 _).mp
    asymMPGame_exactTreeNash_isMixedNash
  simpa [asymMPGame_exactTreeNash_coords.1] using h.2.1

theorem asymMPGame_rootTable_not_mem_zero :
    ¬ ∃ I ∈ asymMPGame.exactTreeNashRootTable tree2_isTree 0, I.mem 0 := by
  intro h
  have hroot := (asymMPGame.mem_exactTreeNashRootTable_iff_rootPassTable tree2_isTree 0 0).mp h
  obtain ⟨q, hq0, _, hq_approx⟩ := rootPassTable_iff_exists_isApproxNash.mp hroot
  have hq_nash : asymMPGame.toCostGame.IsMixedNash q :=
    asymMPGame.isApproxNash_zero_iff.mp hq_approx
  have h13 := (asymMPGame_unique_eq hq_nash).1
  have hval := congrFun (hq0.symm.trans h13) false
  norm_num at hval

theorem asymMPGame_rootTable_not_mem_one :
    ¬ ∃ I ∈ asymMPGame.exactTreeNashRootTable tree2_isTree 0, I.mem 1 := by
  intro h
  have hroot := (asymMPGame.mem_exactTreeNashRootTable_iff_rootPassTable tree2_isTree 0 1).mp h
  obtain ⟨q, hq0, _, hq_approx⟩ := rootPassTable_iff_exists_isApproxNash.mp hroot
  have hq_nash : asymMPGame.toCostGame.IsMixedNash q :=
    asymMPGame.isApproxNash_zero_iff.mp hq_approx
  have h13 := (asymMPGame_unique_eq hq_nash).1
  have hval := congrFun (hq0.symm.trans h13) false
  norm_num at hval

theorem asymMPGame_table_bounds :
    (asymMPGame.exactTreeNashTable tree2_isTree 0 1).length ≤ 8 ^ 2 ∧
      (asymMPGame.exactTreeNashRootTable tree2_isTree 0).length ≤ 8 ^ 2 :=
  ⟨asymMPGame.exactTreeNashTable_length_le tree2_isTree 0 1,
   asymMPGame.exactTreeNashRootTable_length_le tree2_isTree 0⟩

theorem asymMPGame_rational :
    ∀ i b, asymMPGame.exactTreeNash tree2_isTree 0 i b ∈ Set.range ((↑) : ℚ → ℝ) :=
  asymMPGame.exactTreeNash_rational tree2_isTree 0 fun i u => by
    match i with
    | 0 =>
      dsimp only [asymMPGame]
      cases u ⟨0, Or.inl rfl⟩ <;> cases u ⟨1, Or.inr tree2_adj_01⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨2, by norm_num⟩
    | 1 =>
      dsimp only [asymMPGame]
      cases u ⟨0, Or.inr tree2_adj_10⟩ <;> cases u ⟨1, Or.inl rfl⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩

/-! ### 2. 3-vertex star `K₁,₂` (`1 — 0 — 2`, `k = 2` upstream leaves) -/

def star3Parent : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 0

theorem star3Parent_lt : ∀ i : Fin 3, i ≠ 0 → star3Parent i < i := by
  intro i hi
  fin_cases i <;> simp [star3Parent] at hi ⊢

abbrev star3Graph : SimpleGraph (Fin 3) := SimpleGraph.parentTree star3Parent

instance : DecidableRel star3Graph.Adj := fun i j =>
  decidable_of_iff ((i ≠ 0 ∧ star3Parent i = j) ∨ (j ≠ 0 ∧ star3Parent j = i))
    (SimpleGraph.parentTree_adj star3Parent_lt).symm

theorem star3_isTree : star3Graph.IsTree :=
  SimpleGraph.parentTree_isTree star3Parent_lt

theorem star3_adj_01 : star3Graph.Adj 0 1 := by decide
theorem star3_adj_02 : star3Graph.Adj 0 2 := by decide
theorem star3_adj_10 : star3Graph.Adj 1 0 := by decide
theorem star3_adj_20 : star3Graph.Adj 2 0 := by decide

/-- 3-player star game where root `0` receives payoff depending on the XOR of both leaves `1`
and `2`, exercising the `k = 2` multiaffine hypercube box (`4` corners). -/
abbrev star3Game : GraphicalGame (Fin 3) (fun _ => Bool) where
  graph := star3Graph
  localPayoff i u :=
    match i with
    | 0 =>
      if u ⟨0, Or.inl rfl⟩ == (u ⟨1, Or.inr star3_adj_01⟩ ^^ u ⟨2, Or.inr star3_adj_02⟩) then 1
      else 0
    | 1 => if u ⟨1, Or.inl rfl⟩ != u ⟨0, Or.inr star3_adj_10⟩ then 1 else 0
    | 2 => if u ⟨2, Or.inl rfl⟩ == u ⟨0, Or.inr star3_adj_20⟩ then 1 else 0

theorem star3Game_exactTreeNash_isMixedNash :
    star3Game.toCostGame.IsMixedNash (star3Game.exactTreeNash star3_isTree 0) :=
  star3Game.exactTreeNash_isMixedNash star3_isTree 0

theorem star3Game_exactTreeNash_rational :
    ∀ i b, star3Game.exactTreeNash star3_isTree 0 i b ∈ Set.range ((↑) : ℚ → ℝ) :=
  star3Game.exactTreeNash_rational star3_isTree 0 fun i u => by
    have h01 (b : Bool) : (if b then (1 : ℝ) else 0) ∈ Set.range ((↑) : ℚ → ℝ) := by
      cases b
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
    match i with
    | 0 => exact h01 _
    | 1 => exact h01 _
    | 2 => exact h01 _

theorem star3Game_table_bounds :
    (star3Game.exactTreeNashTable star3_isTree 0 1).length ≤ 8 ^ 3 ∧
      (star3Game.exactTreeNashTable star3_isTree 0 2).length ≤ 8 ^ 3 ∧
      (star3Game.exactTreeNashRootTable star3_isTree 0).length ≤ 8 ^ 3 :=
  ⟨star3Game.exactTreeNashTable_length_le star3_isTree 0 1,
   star3Game.exactTreeNashTable_length_le star3_isTree 0 2,
   star3Game.exactTreeNashRootTable_length_le star3_isTree 0⟩

/-! ### 3. 3-vertex path coordination game: representation of all Nash equilibria -/

def path3Parent : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 1

theorem path3Parent_lt : ∀ i : Fin 3, i ≠ 0 → path3Parent i < i := by
  intro i hi
  fin_cases i <;> simp [path3Parent] at hi ⊢

abbrev path3Graph : SimpleGraph (Fin 3) := SimpleGraph.parentTree path3Parent

instance : DecidableRel path3Graph.Adj := fun i j =>
  decidable_of_iff ((i ≠ 0 ∧ path3Parent i = j) ∨ (j ≠ 0 ∧ path3Parent j = i))
    (SimpleGraph.parentTree_adj path3Parent_lt).symm

theorem path3_isTree : path3Graph.IsTree :=
  SimpleGraph.parentTree_isTree path3Parent_lt

theorem path3_adj_01 : path3Graph.Adj 0 1 := by decide
theorem path3_adj_10 : path3Graph.Adj 1 0 := by decide
theorem path3_adj_12 : path3Graph.Adj 1 2 := by decide
theorem path3_adj_21 : path3Graph.Adj 2 1 := by decide
private theorem path3_not_adj_02 : ¬ path3Graph.Adj 0 2 := by decide
private theorem path3_not_adj_20 : ¬ path3Graph.Adj 2 0 := by decide

/-- Coordination game on `P₃` (`0 — 1 — 2`): each player earns `1` per agreeing neighbor.
All three profiles `(false, false, false)`, `(true, true, true)`, and `(1/2, 1/2, 1/2)` are mixed
Nash equilibria, so all three must be represented in `exactTreeNashRootTable` and
`exactTreeNashTable`. -/
abbrev path3CoordGame : GraphicalGame (Fin 3) (fun _ => Bool) where
  graph := path3Graph
  localPayoff i u :=
    match i with
    | 0 => if u ⟨0, Or.inl rfl⟩ == u ⟨1, Or.inr path3_adj_01⟩ then 1 else 0
    | 1 =>
      (if u ⟨1, Or.inl rfl⟩ == u ⟨0, Or.inr path3_adj_10⟩ then 1 else 0) +
      (if u ⟨1, Or.inl rfl⟩ == u ⟨2, Or.inr path3_adj_12⟩ then 1 else 0)
    | 2 => if u ⟨2, Or.inl rfl⟩ == u ⟨1, Or.inr path3_adj_21⟩ then 1 else 0

private theorem path3CoordGame_dev (c : ℝ) (i : Fin 3) (a : Bool) :
    path3CoordGame.localDeviationPayoff i a (fun _ => boolMixed c) =
      match i with
      | 0 => if a then 1 - c else c
      | 1 => 2 * (if a then 1 - c else c)
      | 2 => if a then 1 - c else c := by
  rw [localDeviationPayoff_def]
  match i with
  | 0 =>
    let e : (path3CoordGame.graph.neighborSet 0 → Bool) ≃ Bool :=
      { toFun := fun u => u ⟨1, path3_adj_01⟩
        invFun := fun b _ => b
        left_inv := fun u => funext fun ⟨j, hj⟩ => by
          match j with
          | 0 => exact absurd hj path3Graph.irrefl
          | 1 => rfl
          | 2 => exact absurd hj path3_not_adj_02
        right_inv := fun _ => rfl }
    have huniv : (Finset.univ : Finset (path3CoordGame.graph.neighborSet 0)) =
        {⟨1, path3_adj_01⟩} := by
      ext ⟨j, hj⟩
      match j with
      | 0 => exact absurd hj path3Graph.irrefl
      | 1 => simp
      | 2 => exact absurd hj path3_not_adj_02
    have hsum := Fintype.sum_equiv e
      (fun u => (∏ j : path3CoordGame.graph.neighborSet 0, boolMixed c (u j)) *
        path3CoordGame.localNeighborPayoff 0 a u)
      (fun b => boolMixed c b * (if a == b then 1 else 0))
      fun u => by
        rw [huniv, Finset.prod_singleton, localNeighborPayoff_def]
        dsimp only [e, path3CoordGame]
        cases a <;> cases hu : u ⟨1, path3_adj_01⟩ <;> simp [hu]
    rw [hsum, Fintype.sum_bool]
    cases a <;> simp [boolMixed]
  | 1 =>
    let e : (path3CoordGame.graph.neighborSet 1 → Bool) ≃ Bool × Bool :=
      { toFun := fun u => (u ⟨0, path3_adj_10⟩, u ⟨2, path3_adj_12⟩)
        invFun := fun p j => if j.val = 0 then p.1 else p.2
        left_inv := fun u => funext fun ⟨j, hj⟩ => by
          match j with
          | 0 => rfl
          | 1 => exact absurd hj path3Graph.irrefl
          | 2 => rfl
        right_inv := fun _ => rfl }
    have huniv : (Finset.univ : Finset (path3CoordGame.graph.neighborSet 1)) =
        {⟨0, path3_adj_10⟩, ⟨2, path3_adj_12⟩} := by
      ext ⟨j, hj⟩
      match j with
      | 0 => simp
      | 1 => exact absurd hj path3Graph.irrefl
      | 2 => simp
    have hsum := Fintype.sum_equiv e
      (fun u => (∏ j : path3CoordGame.graph.neighborSet 1, boolMixed c (u j)) *
        path3CoordGame.localNeighborPayoff 1 a u)
      (fun p => (boolMixed c p.1 * boolMixed c p.2) *
        ((if a == p.1 then 1 else 0) + (if a == p.2 then 1 else 0)))
      fun u => by
        rw [huniv, Finset.prod_pair (by decide), localNeighborPayoff_def]
        dsimp only [e, path3CoordGame]
        cases a <;> cases h0 : u ⟨0, path3_adj_10⟩ <;> cases h2 : u ⟨2, path3_adj_12⟩ <;>
          simp [h0, h2]
    rw [hsum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    cases a <;> simp [boolMixed] <;> ring
  | 2 =>
    let e : (path3CoordGame.graph.neighborSet 2 → Bool) ≃ Bool :=
      { toFun := fun u => u ⟨1, path3_adj_21⟩
        invFun := fun b _ => b
        left_inv := fun u => funext fun ⟨j, hj⟩ => by
          match j with
          | 0 => exact absurd hj path3_not_adj_20
          | 1 => rfl
          | 2 => exact absurd hj path3Graph.irrefl
        right_inv := fun _ => rfl }
    have huniv : (Finset.univ : Finset (path3CoordGame.graph.neighborSet 2)) =
        {⟨1, path3_adj_21⟩} := by
      ext ⟨j, hj⟩
      match j with
      | 0 => exact absurd hj path3_not_adj_20
      | 1 => simp
      | 2 => exact absurd hj path3Graph.irrefl
    have hsum := Fintype.sum_equiv e
      (fun u => (∏ j : path3CoordGame.graph.neighborSet 2, boolMixed c (u j)) *
        path3CoordGame.localNeighborPayoff 2 a u)
      (fun b => boolMixed c b * (if a == b then 1 else 0))
      fun u => by
        rw [huniv, Finset.prod_singleton, localNeighborPayoff_def]
        dsimp only [e, path3CoordGame]
        cases a <;> cases hu : u ⟨1, path3_adj_21⟩ <;> simp [hu]
    rw [hsum, Fintype.sum_bool]
    cases a <;> simp [boolMixed]

private theorem path3CoordGame_const_isMixedNash (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hcase : c = 0 ∨ c = 1 ∨ c = 1 / 2) :
    path3CoordGame.toCostGame.IsMixedNash (fun _ => boolMixed c) := by
  rw [path3CoordGame.isMixedNash_toCostGame_iff_local]
  intro i
  refine ⟨isMixedStrategy_boolMixed_iff.mpr ⟨hc0, hc1⟩, fun a => ?_⟩
  simp only [add_zero, Fintype.sum_bool, path3CoordGame_dev, boolMixed_true, boolMixed_false]
  match i with
  | 0 => cases a <;> rcases hcase with rfl | rfl | rfl <;> norm_num
  | 1 => cases a <;> rcases hcase with rfl | rfl | rfl <;> norm_num
  | 2 => cases a <;> rcases hcase with rfl | rfl | rfl <;> norm_num

/-- All three coordination equilibria (`0`, `1 / 2`, `1`) are represented in
`exactTreeNashRootTable` and `exactTreeNashTable`. -/
theorem path3CoordGame_all_three_represented :
    (∃ I ∈ path3CoordGame.exactTreeNashRootTable path3_isTree 0, I.mem 0) ∧
    (∃ I ∈ path3CoordGame.exactTreeNashRootTable path3_isTree 0, I.mem (1 / 2)) ∧
    (∃ I ∈ path3CoordGame.exactTreeNashRootTable path3_isTree 0, I.mem 1) ∧
    (∃ R ∈ path3CoordGame.exactTreeNashTable path3_isTree 0 1, R.mem (1 / 2) (1 / 2)) := by
  have h0 := (path3CoordGame.isMixedNash_iff_exactTreeNash path3_isTree 0 _).mp
    (path3CoordGame_const_isMixedNash 0 le_rfl zero_le_one (Or.inl rfl))
  have hhalf := (path3CoordGame.isMixedNash_iff_exactTreeNash path3_isTree 0 _).mp
    (path3CoordGame_const_isMixedNash (1 / 2) (by norm_num) (by norm_num) (Or.inr (Or.inr rfl)))
  have h1 := (path3CoordGame.isMixedNash_iff_exactTreeNash path3_isTree 0 _).mp
    (path3CoordGame_const_isMixedNash 1 zero_le_one le_rfl (Or.inr (Or.inl rfl)))
  refine ⟨by simpa using h0.2.1, by simpa using hhalf.2.1, by simpa using h1.2.1, ?_⟩
  simpa [path3Parent] using hhalf.2.2.1 1 (by decide)

end CslibFrontierTests.GameTheory.ExactTreeNash
