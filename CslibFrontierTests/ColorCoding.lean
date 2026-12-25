/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Parameterized.Clique
import CslibFrontier.Computability.Complexity.Parameterized.ColorCoding.Derandomized
import CslibFrontier.Computability.Complexity.Parameterized.ColorCoding.Randomized
import CslibFrontier.Foundations.Combinatorics.ColoringCount

set_option linter.privateModule false

/-!
# Tests: color coding and k-Path

Concrete instances of `LongPath` and `ColorfulPath` on the path `0 - 1 - 2 - 3`: the color-coding
decider accepts a colorful coloring and rejects a coloring with repeated colors, both evaluated by
`decide`; edge cases `k = 0`, `k` above the number of vertices, and colors at least `k`; randomized
color coding (`ColorCoding.anyMaskOfCard`, `ColorCoding.singleTrial`, `ColorCoding.randDecider`,
`LongPath_solvesWithErrorInExpTime_rp`) across the `module` boundary; the resource
consequences: an exponent at least `1`, and `FPT` for a larger parameter; and the deterministic
decider `longPathBool` on yes- and no-instances.
-/

namespace CslibFrontierTests.ColorCoding

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- The path `0 - 1 - 2 - 3`. -/
private def P4 : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3)]⟩

/-! ### k-Path -/

private theorem P4_isVertexPath : P4.IsVertexPath [0, 1, 2, 3] :=
  ⟨by decide, by decide, by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
      ← Graph.adjBool_eq_true_iff]
    decide⟩

example : (⟨P4, 4⟩ : LongPathInstance) ∈ LongPath :=
  ⟨[0, 1, 2, 3], P4_isVertexPath, rfl⟩

-- `0 - 2` is not an edge.
example : ¬P4.IsVertexPath [0, 2] := fun ⟨_, _, h⟩ => by
  rw [List.isChain_pair, ← Graph.adjBool_eq_true_iff] at h
  exact absurd h (by decide)

example : (⟨P4, 0⟩ : LongPathInstance) ∈ LongPath := mem_LongPath_zero P4

example : (⟨P4, 5⟩ : LongPathInstance) ∉ LongPath := not_mem_LongPath_of_lt (by decide)

/-! ### Colorful paths, decided by the dynamic programming -/

-- A colorful coloring: the whole path is a colorful path on four vertices.
example : colorfulPathBool ⟨P4, [0, 1, 2, 3], 4⟩ = true := by decide

example : (⟨P4, [0, 1, 2, 3], 4⟩ : ColorfulPathInstance) ∈ ColorfulPath :=
  (colorfulPathBool_eq_true_iff _).1 (by decide)

-- Two alternating colors: no colorful path on four vertices, but one on two.
example : (⟨P4, [0, 1, 0, 1], 4⟩ : ColorfulPathInstance) ∉ ColorfulPath := fun h => by
  have := (colorfulPathBool_eq_true_iff _).2 h
  revert this
  decide

example : (⟨P4, [0, 1, 0, 1], 2⟩ : ColorfulPathInstance) ∈ ColorfulPath :=
  (colorfulPathBool_eq_true_iff _).1 (by decide)

-- `1 - 2 - 3` is colorful with colors `{0, 1, 2}`, although `0` and `3` share a color.
example : (⟨P4, [0, 1, 2, 0], 3⟩ : ColorfulPathInstance) ∈ ColorfulPath :=
  (colorfulPathBool_eq_true_iff _).1 (by decide)

-- A vertex off the path may have a color at least `k`: `0 - 1 - 2` is a solution for `k = 3`.
example : (⟨P4, [0, 1, 2, 7], 3⟩ : ColorfulPathInstance) ∈ ColorfulPath :=
  (colorfulPathBool_eq_true_iff _).1 (by decide)

-- Colors must be less than `k`: four distinct colors that are not `{0, 1, 2, 3}` are rejected.
example : (⟨P4, [1, 2, 3, 4], 4⟩ : ColorfulPathInstance) ∉ ColorfulPath := fun h => by
  have := (colorfulPathBool_eq_true_iff _).2 h
  revert this
  decide

-- `k = 0` is accepted by the empty path; `k` above the number of vertices is rejected.
example : (⟨P4, [], 0⟩ : ColorfulPathInstance) ∈ ColorfulPath :=
  (colorfulPathBool_eq_true_iff _).1 (by decide)

example : (⟨P4, [0, 1, 2, 3, 4], 5⟩ : ColorfulPathInstance) ∉ ColorfulPath := fun h => by
  have := (colorfulPathBool_eq_true_iff _).2 h
  revert this
  decide

-- The table entries are the endpoints of colorful paths with the given color set: with colors
-- `[0, 1, 2, 3]`, color set `{0, 1} = 3` is reached at `0` and `1`, and `{0, 2} = 5` nowhere.
example : (ColorCoding.table P4 (colorOf P4 [0, 1, 2, 3]) 16).getD 3 [] = [0, 1] := by decide
example : (ColorCoding.table P4 (colorOf P4 [0, 1, 2, 3]) 16).getD 5 [] = [] := by decide

example : ColorCoding.Reaches P4 (colorOf P4 [0, 1, 2, 3]) 15 3 :=
  (ColorCoding.mem_table_getD (by decide : 15 < 16)).1 (by decide)

/-! ### Resource consequences -/

-- The exponent can be taken at least `1`.
example : ∃ δ : ℝ, 1 ≤ δ ∧ DecidableInExpTime ColorfulPath
    encColorfulPathInstance ColorfulPathInstance.length δ :=
  let ⟨δ, h⟩ := ColorfulPath_decidableInExpTime
  ⟨max δ 1, le_max_right _ _, h.mono (le_max_left _ _)⟩

-- Fixed-parameter tractable also for a larger parameter: `k` plus the number of listed colors.
example : ColorfulPath ∈
    FPT encColorfulPathInstance fun x => x.length + x.colors.length :=
  FPT_subset_FPT_of_le_comp (h := id) (fun _ => Nat.le_add_right _ _) ColorfulPath_mem_FPT

/-! ### Clique and Independent Set -/

-- `Clique` and `IndependentSet` stand or fall together in `FPT`.
example (h : IndependentSet ∈ FPT encIndependentSetInstance (·.m)) :
    Clique ∈ FPT encCliqueInstance (·.m) :=
  Clique_mem_FPT_iff.2 h

-- Compositional `fun_prop` clients using the `enc_structure`-generated rules and
-- `Cslib.Complexity.ColorCoding` scope.
example : ComputableInPolyTime (fun x : ColorfulPathInstance => x.length)
    encColorfulPathInstance encNat := by
  fun_prop

example : ComputableInPolyTime
    (fun x : ColorfulPathInstance × ℕ => (⟨x.1.graph, x.1.colors, x.2⟩ : ColorfulPathInstance))
    (encProd encColorfulPathInstance encNat) encColorfulPathInstance := by
  fun_prop

open scoped Cslib.Complexity.ColorCoding in
example : ComputableInPolyTime
    (fun x : ColorCoding.StepInput =>
      (⟨⟨x.input.graph, x.input.colors, x.input.numSets⟩, x.table, x.mask⟩ :
        ColorCoding.StepInput))
    ColorCoding.encStepInput ColorCoding.encStepInput := by
  fun_prop

open scoped Cslib.Complexity.ColorCoding in
example : ComputableInPolyTime
    (fun x : ColorfulPathInstance × ℕ =>
      ColorCoding.table x.1.graph (colorOf x.1.graph x.1.colors) x.2)
    (encProd encColorfulPathInstance encUnary) ColorCoding.encTable := by
  have ht : ComputableInPolyTime
      (fun x : ColorfulPathInstance × ℕ =>
        (⟨x.1.graph, x.1.colors, x.2⟩ : ColorCoding.TableInput))
      (encProd encColorfulPathInstance encUnary) ColorCoding.encTableInput := by
    fun_prop
  change ComputableInPolyTime
    (fun x : ColorfulPathInstance × ℕ =>
      (fun y : ColorCoding.TableInput =>
        ColorCoding.table y.graph (colorOf y.graph y.colors) y.numSets)
        ⟨x.1.graph, x.1.colors, x.2⟩)
    _ _
  exact ColorCoding.computableInPolyTime_table.comp ht

/-! ### Randomized color coding -/

/-- A single edge `0 - 1`. -/
private def P2 : Graph := ⟨[0, 1], [(0, 1)]⟩

/-- Two isolated vertices `0` and `1` with no edges. -/
private def E2 : Graph := ⟨[0, 1], []⟩

/-- The edge `0 - 1` with a duplicate declared vertex in `vertices`. -/
private def P2dup : Graph := ⟨[0, 0, 1], [(0, 1)]⟩

-- Exact colorful-coloring count on `Fin 4` with a 3-element set and `K = 4` vs `K = 2`.
example :
    (Finset.univ.filter fun χ : Fin 4 → Fin 4 =>
      Set.InjOn χ ({0, 1, 2} : Finset (Fin 4))).card = 96 := by
  rw [Cslib.card_filter_injOn_colorings]
  decide

example :
    (Finset.univ.filter fun χ : Fin 4 → Fin 2 =>
      Set.InjOn χ ({0, 1, 2} : Finset (Fin 4))).card = 0 := by
  rw [Cslib.card_filter_injOn_colorings]
  decide

-- Multi-color DP accepts `k = 3` using colors `{1, 2, 3}` (color `3 ≥ k`),
-- unlike `colorfulPathBool`.
example : ColorCoding.anyMaskOfCard P4 [1, 2, 3, 0] 3 16 = true := by decide

-- Boundary `k = 0`: `anyMaskOfCard` rejects (no nonempty mask has 0 set bits), while `randDecider`
-- accepts deterministically with 0 random bits.
example : ColorCoding.anyMaskOfCard P4 [] 0 4 = false := by decide
example : ColorCoding.randCoinLength ⟨P4, 0⟩ = 0 := by decide
example : ColorCoding.randDecider (⟨P4, 0⟩, []) = true := by decide

-- Boundary `k = 1`: deterministic with 0 coins; accepts nonempty graph and rejects empty graph.
example : ColorCoding.randCoinLength ⟨P4, 1⟩ = 0 := by decide
example : ColorCoding.randDecider (⟨P4, 1⟩, []) = true := by decide
example : ColorCoding.randDecider (⟨⟨[], []⟩, 1⟩, []) = false := by decide

-- Boundary `k > |V(G)|`: 0 coins and rejected outright even on nonempty random strings.
example : ColorCoding.randCoinLength ⟨P4, 5⟩ = 0 := by decide
example : ColorCoding.randDecider (⟨P4, 5⟩, [true, false]) = false := by decide

-- Single-trial evaluation on `P2` (`k = 2`, 1 bit per vertex): distinct bits accept, equal reject.
example : ColorCoding.singleTrial ⟨P2, 2⟩ 4 [false, true] = true := by decide
example : ColorCoding.singleTrial ⟨P2, 2⟩ 4 [false, false] = false := by decide

-- Duplicate declared vertex (`P2dup`): vertex `0` reads its first slot (bit 0) and vertex `1` reads
-- bit 2, so `[false, false, true]` colors `0 ↦ 0, 1 ↦ 1` (accepted) while `[false, true, false]`
-- colors `0 ↦ 0, 1 ↦ 0` (rejected).
example : ColorCoding.singleTrial ⟨P2dup, 2⟩ 4 [false, false, true] = true := by decide
example : ColorCoding.singleTrial ⟨P2dup, 2⟩ 4 [false, true, false] = false := by decide

-- Amplified `randDecider` accepts `P2` when the first trial is colorful and rejects edgeless `E2`.
example : ColorCoding.randCoinLength ⟨P2, 2⟩ = 32 := by decide
example : ColorCoding.randDecider (⟨P2, 2⟩, [false, true]) = true := by decide
example : ColorCoding.randDecider (⟨E2, 2⟩, [false, true]) = false := by decide

-- Non-vacuity of both yes-instance and no-instance error bounds on concrete `LongPath` instances.
example :
    (acceptCount (fun q => !ColorCoding.randDecider q) ⟨P4, 4⟩
        (ColorCoding.randCoinLength ⟨P4, 4⟩) : ℝ) ≤
      Real.exp (-1) * (2 : ℝ) ^ ColorCoding.randCoinLength ⟨P4, 4⟩ :=
  ColorCoding.acceptCount_not_randDecider_le ⟨[0, 1, 2, 3], P4_isVertexPath, rfl⟩

example (w : List Bool) : ColorCoding.randDecider (⟨P4, 5⟩, w) = false :=
  ColorCoding.randDecider_eq_false_of_not_mem (not_mem_LongPath_of_lt (by decide)) w

-- Arbitrary one-sided error threshold and compilation to a closed fair-coin PTM across the module
-- boundary.
example : ∃ δ : ℝ, SolvesWithErrorInExpTime (PromiseProblem.ofSet LongPath) encLongPath
    (ErrorModel.oneSidedRP (1 / 100) (by norm_num) (by norm_num)) LongPathInstance.target δ :=
  let ⟨δ, h⟩ := LongPath_solvesWithErrorInExpTime_rp
  ⟨δ, (solvesWithErrorInExpTime_oneSidedRP_iff (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1 h⟩

example : ∃ (δ : ℝ) (e c : ℕ) (clock : LongPathInstance → ℕ) (k : ℕ) (State : Type)
    (_ : Finite State) (machine : Turing.MultiTapePTM k Bool State),
    (∀ a, (clock a : ℝ) ≤ c * (2 ^ (δ * a.target) * ((encLongPath a).length + 1) ^ e) + c) ∧
    (∀ a ∈ LongPath,
      1 - (1 / 2 : ℝ) ≤ ((ProbComp.eval (machine.runClosed (clock a) (encLongPath a)))
        [true]).toReal) ∧
    (∀ a ∉ LongPath,
      ((ProbComp.eval (machine.runClosed (clock a) (encLongPath a))) [true]).toReal ≤ 0) := by
  obtain ⟨δ, e, h⟩ := LongPath_solvesWithErrorInExpTime_rp
  obtain ⟨c, clock, k, State, hfin, M, hclk, -, hyes, hno⟩ :=
    exists_ptm_of_solvesWithErrorInTimeO (fun _ => by positivity) h
  exact ⟨δ, e, c, clock, k, State, hfin, M, hclk,
    fun a ha => (hyes a ha).1, fun a ha => hno a ha⟩

/-! ### Deterministic color coding -/

/-- The star with center `0` and leaves `1`, `2`, `3`. -/
private def K13 : Graph := ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)]⟩

example : longPathBool ⟨P4, 4⟩ = true :=
  (longPathBool_eq_true_iff _).2 ⟨[0, 1, 2, 3], P4_isVertexPath, rfl⟩

example : longPathBool ⟨P4, 0⟩ = true := (longPathBool_eq_true_iff _).2 (mem_LongPath_zero P4)

example : longPathBool ⟨P4, 5⟩ = false :=
  Bool.eq_false_iff.2 fun h =>
    not_mem_LongPath_of_lt (by decide) ((longPathBool_eq_true_iff _).1 h)

-- The star has four vertices but no path through all of them.
example : longPathBool ⟨K13, 4⟩ = false := Bool.eq_false_iff.2 fun h => by
  obtain ⟨p, ⟨hnd, hV, hch⟩, hlen⟩ := (longPathBool_eq_true_iff _).1 h
  obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.1 hlen
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
    ← Graph.adjBool_eq_true_iff] at hch
  exact (by decide : ∀ a ∈ K13.vertices, ∀ b ∈ K13.vertices, ∀ c ∈ K13.vertices,
      ∀ d ∈ K13.vertices, [a, b, c, d].Nodup → ¬(K13.adjBool a b = true ∧
        K13.adjBool b c = true ∧ K13.adjBool c d = true))
    a (hV a (by simp)) b (hV b (by simp)) c (hV c (by simp)) d (hV d (by simp)) hnd hch

-- Any perfect hash family suffices: the identity coloring alone is one for two positions.
example : (⟨P2, 2⟩ : LongPathInstance) ∈ LongPath :=
  (mem_LongPath_iff_of_isPerfectHashFamily (P := {id})
    fun _ _ => ⟨id, Finset.mem_singleton_self _, Function.injective_id.injOn⟩).2
    ⟨id, Finset.mem_singleton_self _, (colorfulPathBool_eq_true_iff _).1 (by decide)⟩

example : ∃ δ : ℝ, 1 ≤ δ ∧ DecidableInExpTime LongPath encLongPath LongPathInstance.target δ :=
  let ⟨δ, h⟩ := LongPath_decidableInExpTime
  ⟨max δ 1, le_max_right _ _, h.mono (le_max_left _ _)⟩

example : LongPath ∈ FPT encLongPath (·.target) := LongPath_mem_FPT

end CslibFrontierTests.ColorCoding
