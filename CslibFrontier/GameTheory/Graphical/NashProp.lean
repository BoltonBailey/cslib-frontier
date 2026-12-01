/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Graphical.TreeNash
public import Mathlib.Order.PiLex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `NashProp`: local constraint propagation for arbitrary graphical games

This module formalizes the local table-refutation phase of **`NashProp`** ([Kearns2007], §7.3.3,
pp. 168–169, originating in Ortiz and Kearns 2003), generalizing the discretized downstream pass of
`ApproximateTreeNash` (`CslibFrontier.GameTheory.Graphical.TreeNash`) from trees to arbitrary
finite undirected graphical games.

## Algorithm and semantics

Given a finite graphical game `M : GraphicalGame ι S`, finite allowed strategy grids
`allowed : ∀ i, Finset (S i → ℝ)` (such as the binary `τ = 1 / m` grid `binaryTauGridFinset m`),
and additive best-response tolerance `ε : ℝ`, `NashProp` maintains a Boolean table
`T : NashPropTable M allowed` on every directed edge `(v, w)` (`w : M.graph.neighborSet v`):

* **Initialization (`nashPropInit`):** every entry `T v w xw xv` is initialized to `true`
  (`1` in [Kearns2007], §7.3.3, p. 169).
* **Local propagation step (`nashPropStep`):** at each directed edge `(v, w)`, vertex `v` treats
  `w` as the downstream neighbor and
  `OtherNeighbors M.graph v w.1 = {u // M.graph.Adj v u ∧ u ≠ w.1}`
  as the upstream neighbors, setting `(nashPropStep M allowed ε T) v w xw xv = true` iff there
  exists a witness assignment `u` on `OtherNeighbors M.graph v w.1` such that every incoming table
  entry `T c.1 ⟨v, _⟩ xv (u c)` holds and `xv` is locally an `ε`-best response for `v` to `(xw, u)`.
* **Monotone convergence in polynomially many rounds:** `nashPropStep` is monotone, so iterates
  `nashPropIter M allowed ε k` starting from `nashPropInit` are antitone (entries only flip
  `true → false`), reaching the greatest fixed point `nashPropFixpoint M allowed ε` in at most
  `nashPropTotalEntries M allowed` rounds — equal to `2 * #M.graph.edgeFinset * (m + 1) ^ 2` on
  `binaryTauGridFinset m` (`nashPropTotalEntries_binaryTauGridFinset`).
* **Superset soundness and tree exactness:** every `ε`-Nash equilibrium lying in `allowed`
  survives in `nashPropFixpoint` on every edge (`IsApproxNash.mem_nashPropFixpoint`), and on
  degree-`d` `[0, 1]`-payoff binary games every exact Nash equilibrium has a `τ`-grid rounding
  within `L₁` distance `1 / m` surviving in `nashPropFixpoint`
  (`exists_mem_nashPropFixpoint_of_isMixedNash`). When `M.graph` is a tree (`hT : M.graph.IsTree`),
  the bidirectional `NashProp` fixed point is *exact*: `T(v → w)(xw, xv) ∧ T(w → v)(xv, xw)` holds
  if and only if `(xw, xv)` extends to a global `ε`-Nash equilibrium in `allowed`
  (`nashPropFixpoint_and_symm_iff_exists_isApproxNash`). On cyclic graphs such as `C₄`, however,
  `nashPropFixpoint` can be a strict superset of equilibria (verified by a checked `C₄` witness in
  `CslibFrontierTests.GameTheory.NashProp`).

## Main definitions

* `Cslib.GameTheory.GraphicalGame.binaryTauGridFinset`: finite `Finset` form of `binaryTauGrid m`
  with exact cardinality `m + 1`.
* `Cslib.GameTheory.GraphicalGame.NashPropTable`: directed-edge Boolean tables over `allowed`.
* `Cslib.GameTheory.GraphicalGame.nashPropInit`,
  `Cslib.GameTheory.GraphicalGame.nashPropStep`,
  `Cslib.GameTheory.GraphicalGame.nashPropIter`,
  `Cslib.GameTheory.GraphicalGame.nashPropFixpoint`: Phase 1 constraint propagation of `NashProp`.
* `Cslib.GameTheory.GraphicalGame.nashPropTotalEntries`: total number of directed-edge table
  entries bounding the number of propagation rounds.

## Main results

* `Cslib.GameTheory.GraphicalGame.nashPropStep_monotone`,
  `Cslib.GameTheory.GraphicalGame.nashPropIter_antitone`: entries only move from `true` to `false`.
* `Cslib.GameTheory.GraphicalGame.nashPropIter_stabilizes`,
  `Cslib.GameTheory.GraphicalGame.nashPropStep_nashPropFixpoint`,
  `Cslib.GameTheory.GraphicalGame.le_nashPropFixpoint_of_le_step`: stabilization to the greatest
  fixed point within `nashPropTotalEntries M allowed` rounds (`2 * |E| * (m + 1) ^ 2` on the binary
  `τ`-grid).
* `Cslib.GameTheory.GraphicalGame.IsApproxNash.mem_nashPropFixpoint`,
  `Cslib.GameTheory.GraphicalGame.exists_mem_nashPropFixpoint_of_isMixedNash`: superset soundness
  for grid `ε`-Nash equilibria and `τ`-grid roundings of exact Nash equilibria.
* `Cslib.GameTheory.GraphicalGame.nashPropFixpoint_imp_treePassTable`,
  `Cslib.GameTheory.GraphicalGame.nashPropFixpoint_and_symm_iff_exists_isApproxNash`: exactness
  of `NashProp` Phase 1 on trees.

## References

* [M. Kearns, *Graphical Games*, Chapter 7, §7.3.3, pp. 168–169][Kearns2007] (citing L. Ortiz and
  M. Kearns, *Nash Propagation for Loopy Graphical Games*, NIPS 2003)
-/

public section

open Finset Function Set

namespace Cslib.GameTheory

namespace GraphicalGame

/-! ### Finite `τ`-grid `Finset` for binary games -/

/-- Explicit strategy function for grid point `k / m` on `Bool`. -/
@[expose] noncomputable def binaryTauGridPoint (m k : ℕ) : Bool → ℝ :=
  fun b => if b then 1 - (k : ℝ) / (m : ℝ) else (k : ℝ) / (m : ℝ)

/-- Finite `Finset` of binary mixed strategies on the `τ = 1 / m` grid (`{0, 1/m, …, 1}`)
([Kearns2007], §§7.3.1, 7.3.3, pp. 167–169). -/
noncomputable def binaryTauGridFinset (m : ℕ) : Finset (Bool → ℝ) :=
  open Classical in
  (Finset.range (m + 1)).image (binaryTauGridPoint m)

theorem mem_binaryTauGridFinset_iff {m : ℕ} (hm : 1 ≤ m) {x : Bool → ℝ} :
    x ∈ binaryTauGridFinset m ↔ x ∈ binaryTauGrid m := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  unfold binaryTauGridFinset
  simp only [Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff, binaryTauGrid, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hdiv : (k : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hk)
    refine ⟨isMixedStrategy_iff.mpr ⟨fun b => ?_, by simp [binaryTauGridPoint]⟩, k, hk, rfl⟩
    cases b
    · simp only [binaryTauGridPoint, Bool.false_eq_true, ↓reduceIte]; positivity
    · simp only [binaryTauGridPoint, ↓reduceIte]; linarith
  · rintro ⟨hx, k, hk, hxf⟩
    refine ⟨k, hk, ?_⟩
    funext b
    have hsum : x true + x false = 1 := by simpa only [Fintype.sum_bool] using hx.sum_eq_one
    cases b
    · simpa [binaryTauGridPoint] using hxf.symm
    · simp only [binaryTauGridPoint, ↓reduceIte]; linarith

theorem card_binaryTauGridFinset {m : ℕ} (hm : 1 ≤ m) :
    (binaryTauGridFinset m).card = m + 1 := by
  classical
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold binaryTauGridFinset
  rw [Finset.card_image_of_injective _ fun k₁ k₂ h => ?_, Finset.card_range]
  have hf := congrFun h false
  simp only [binaryTauGridPoint, Bool.false_eq_true, ↓reduceIte] at hf
  have hcast : (k₁ : ℝ) = (k₂ : ℝ) := (div_left_inj₀ hm_ne).mp hf
  exact Nat.cast_injective hcast

/-! ### `NashProp` directed-edge tables and local constraint propagation -/

section NashProp

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]

/-- Neighbors of `v` in `G` other than a designated neighbor `w` (the "upstream" roles when `v`
updates its table toward `w` in `NashProp`, [Kearns2007], §7.3.3, p. 169). -/
abbrev OtherNeighbors (G : SimpleGraph ι) (v w : ι) : Type _ :=
  {u : ι // G.Adj v u ∧ u ≠ w}

/-- Assemble a neighbor mixed-strategy profile at `v` from strategy `xw` at neighbor `w` and
strategies `u` on `OtherNeighbors G v w`. -/
@[expose] def assembleOtherNeighbors {G : SimpleGraph ι} {v : ι} (w : G.neighborSet v)
    (xw : S w.val → ℝ) (u : ∀ c : OtherNeighbors G v w.val, S c.val → ℝ) :
    ∀ j : G.neighborSet v, S j.val → ℝ :=
  fun j =>
    if hj : j.val = w.val then hj ▸ xw
    else u ⟨j.val, j.property, hj⟩

omit [Fintype ι] [∀ i, Fintype (S i)] in
@[simp] theorem assembleOtherNeighbors_restrict {G : SimpleGraph ι} {v : ι} (w : G.neighborSet v)
    (p : ∀ i, S i → ℝ) :
    assembleOtherNeighbors w (p w.val) (fun c => p c.val) =
      fun j : G.neighborSet v => p j.val := by
  funext ⟨j, hj⟩
  unfold assembleOtherNeighbors
  by_cases hjw : j = w.val
  · cases hjw; simp
  · simp [hjw]

/-- Directed-edge Boolean tables maintained by `NashProp` over finite allowed grids `allowed`
([Kearns2007], §7.3.3, pp. 168–169). -/
abbrev NashPropTable (M : GraphicalGame ι S) (allowed : ∀ i, Finset (S i → ℝ)) : Type _ :=
  ∀ (v : ι) (w : M.graph.neighborSet v),
    {x // x ∈ allowed w.val} → {x // x ∈ allowed v} → Bool

/-- Initial all-`true` (`1`) `NashProp` table ([Kearns2007], §7.3.3, p. 169). -/
@[expose] def nashPropInit (M : GraphicalGame ι S) (allowed : ∀ i, Finset (S i → ℝ)) :
    NashPropTable M allowed :=
  fun _ _ _ _ => true

/-- One synchronous round of **`NashProp`** local constraint propagation ([Kearns2007], §7.3.3,
pp. 168–169): at each directed edge `(v, w)`, marks `(xw, xv)` consistent iff there exist grid
strategies `u` for the other neighbors of `v` supported by incoming neighbor tables such that `xv`
is locally an `ε`-best response to `(xw, u)`. -/
noncomputable def nashPropStep (M : GraphicalGame ι S) (allowed : ∀ i, Finset (S i → ℝ)) (ε : ℝ)
    (T : NashPropTable M allowed) : NashPropTable M allowed :=
  open Classical in
  fun v w xw xv =>
    decide <|
      ∃ u : ∀ c : OtherNeighbors M.graph v w.val, {x // x ∈ allowed c.val},
        (∀ c : OtherNeighbors M.graph v w.val,
          T c.val ⟨v, c.property.1.symm⟩ xv (u c) = true) ∧
        M.IsApproxBestResponse ε v xv.val
          (assembleOtherNeighbors w xw.val fun c => (u c).val)

theorem nashPropStep_eq_true_iff (M : GraphicalGame ι S) (allowed : ∀ i, Finset (S i → ℝ))
    (ε : ℝ) (T : NashPropTable M allowed) (v : ι) (w : M.graph.neighborSet v)
    (xw : {x // x ∈ allowed w.val}) (xv : {x // x ∈ allowed v}) :
    nashPropStep M allowed ε T v w xw xv = true ↔
      ∃ u : ∀ c : OtherNeighbors M.graph v w.val, {x // x ∈ allowed c.val},
        (∀ c : OtherNeighbors M.graph v w.val,
          T c.val ⟨v, c.property.1.symm⟩ xv (u c) = true) ∧
        M.IsApproxBestResponse ε v xv.val
          (assembleOtherNeighbors w xw.val fun c => (u c).val) := by
  classical
  unfold nashPropStep
  simp only [decide_eq_true_eq]

/-- **Monotonicity of `nashPropStep`**: enlarging incoming tables never removes a valid entry. -/
theorem nashPropStep_monotone (M : GraphicalGame ι S) (allowed : ∀ i, Finset (S i → ℝ)) (ε : ℝ) :
    Monotone (nashPropStep M allowed ε) := by
  intro T₁ T₂ hle v w xw xv
  cases h : nashPropStep M allowed ε T₁ v w xw xv
  · exact Bool.false_le _
  · obtain ⟨u, hu, hbr⟩ := (nashPropStep_eq_true_iff M allowed ε T₁ v w xw xv).mp h
    have h₂ : nashPropStep M allowed ε T₂ v w xw xv = true :=
      (nashPropStep_eq_true_iff M allowed ε T₂ v w xw xv).mpr
        ⟨u, fun c => by
          have hle_c := hle c.val ⟨v, c.property.1.symm⟩ xv (u c)
          rw [hu c] at hle_c
          cases h2 : T₂ c.val ⟨v, c.property.1.symm⟩ xv (u c)
          · rw [h2] at hle_c; exact Bool.noConfusion (Bool.le_iff_imp.mp hle_c rfl)
          · rfl, hbr⟩
    rw [h₂]

/-- `k`-th synchronous iteration of `NashProp` starting from all-`true` (`nashPropInit`). -/
noncomputable def nashPropIter (M : GraphicalGame ι S) (allowed : ∀ i, Finset (S i → ℝ)) (ε : ℝ) :
    ℕ → NashPropTable M allowed
  | 0 => nashPropInit M allowed
  | k + 1 => nashPropStep M allowed ε (nashPropIter M allowed ε k)

@[simp] theorem nashPropIter_zero (M : GraphicalGame ι S) (allowed : ∀ i, Finset (S i → ℝ))
    (ε : ℝ) : nashPropIter M allowed ε 0 = nashPropInit M allowed := by
  rw [nashPropIter]

@[simp] theorem nashPropIter_succ (M : GraphicalGame ι S) (allowed : ∀ i, Finset (S i → ℝ))
    (ε : ℝ) (k : ℕ) :
    nashPropIter M allowed ε (k + 1) = nashPropStep M allowed ε (nashPropIter M allowed ε k) := by
  rw [nashPropIter]

/-- **Antitonicity of `NashProp` iterations** ([Kearns2007], §7.3.3, p. 169): table entries only
change from `true` (`1`) to `false` (`0`), never back. -/
theorem nashPropIter_antitone (M : GraphicalGame ι S) (allowed : ∀ i, Finset (S i → ℝ)) (ε : ℝ) :
    Antitone (nashPropIter M allowed ε) := by
  refine antitone_nat_of_succ_le fun k => ?_
  induction k with
  | zero =>
    intro v w xw xv
    exact Bool.le_true _
  | succ k ih =>
    exact nashPropStep_monotone M allowed ε ih

/-! ### Exact entry count and polynomial-round stabilization -/

/-- Total number of directed-edge table entries across all edges of `M.graph`. -/
noncomputable def nashPropTotalEntries (M : GraphicalGame ι S)
    (allowed : ∀ i, Finset (S i → ℝ)) : ℕ :=
  open Classical in
  ∑ v : ι, ∑ w : M.graph.neighborSet v, (allowed w.val).card * (allowed v).card

omit [DecidableEq ι] in
/-- Exact directed-edge entry count on the binary `τ = 1 / m` grid:
`2 * |E(G)| * (m + 1) ^ 2`. -/
theorem nashPropTotalEntries_binaryTauGridFinset (M : GraphicalGame ι (fun _ => Bool))
    {m : ℕ} (hm : 1 ≤ m) [Fintype M.graph.edgeSet] :
    nashPropTotalEntries M (fun _ => binaryTauGridFinset m) =
      2 * M.graph.edgeFinset.card * (m + 1) ^ 2 := by
  classical
  unfold nashPropTotalEntries
  have hcard := card_binaryTauGridFinset hm
  have hdeg (v : ι) :
      (∑ _w : M.graph.neighborSet v,
          (binaryTauGridFinset m).card * (binaryTauGridFinset m).card) =
        M.graph.degree v * (m + 1) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard, sq,
      M.graph.card_neighborSet_eq_degree v]
  have h1 : (∑ v : ι, ∑ _w : M.graph.neighborSet v,
      (binaryTauGridFinset m).card * (binaryTauGridFinset m).card) =
      2 * M.graph.edgeFinset.card * (m + 1) ^ 2 := by
    rw [Finset.sum_congr rfl fun v _ => hdeg v, ← Finset.sum_mul,
      M.graph.sum_degrees_eq_twice_card_edges]
    convert rfl
  convert h1 using 2

/-- Number of currently active (`true`) entries in a `NashProp` table. -/
private noncomputable def nashPropActiveCount {M : GraphicalGame ι S}
    {allowed : ∀ i, Finset (S i → ℝ)} (T : NashPropTable M allowed) : ℕ :=
  open Classical in
  ∑ v : ι, ∑ w : M.graph.neighborSet v,
    ∑ xw : {x // x ∈ allowed w.val}, ∑ xv : {x // x ∈ allowed v},
      if T v w xw xv = true then 1 else 0

omit [DecidableEq ι] [∀ i, Fintype (S i)] in
private theorem nashPropActiveCount_init (M : GraphicalGame ι S)
    (allowed : ∀ i, Finset (S i → ℝ)) :
    nashPropActiveCount (nashPropInit M allowed) = nashPropTotalEntries M allowed := by
  classical
  unfold nashPropActiveCount nashPropInit nashPropTotalEntries
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one]

omit [DecidableEq ι] [∀ i, Fintype (S i)] in
private theorem nashPropActiveCount_lt_of_lt {M : GraphicalGame ι S}
    {allowed : ∀ i, Finset (S i → ℝ)} {T₁ T₂ : NashPropTable M allowed}
    (hle : T₁ ≤ T₂) (hne : T₁ ≠ T₂) :
    nashPropActiveCount T₁ < nashPropActiveCount T₂ := by
  classical
  have hex : ∃ (v : ι) (w : M.graph.neighborSet v) (xw : {x // x ∈ allowed w.val})
      (xv : {x // x ∈ allowed v}), T₁ v w xw xv = false ∧ T₂ v w xw xv = true := by
    by_contra hall
    push Not at hall
    apply hne
    funext v w xw xv
    have hle_pt := hle v w xw xv
    cases h1 : T₁ v w xw xv <;> cases h2 : T₂ v w xw xv
    · rfl
    · exact absurd h2 (hall v w xw xv h1)
    · rw [h1, h2] at hle_pt; exact Bool.noConfusion (Bool.le_iff_imp.mp hle_pt rfl)
    · rfl
  obtain ⟨v₀, w₀, xw₀, xv₀, h1₀, h2₀⟩ := hex
  have hpt : ∀ (v : ι) (w : M.graph.neighborSet v) (xw : {x // x ∈ allowed w.val})
      (xv : {x // x ∈ allowed v}),
      (if T₁ v w xw xv = true then 1 else 0) ≤
        (if T₂ v w xw xv = true then 1 else 0) := by
    intro v w xw xv
    have hle_pt := hle v w xw xv
    cases h1 : T₁ v w xw xv <;> cases h2 : T₂ v w xw xv
    · simp
    · simp
    · rw [h1, h2] at hle_pt; exact Bool.noConfusion (Bool.le_iff_imp.mp hle_pt rfl)
    · simp
  unfold nashPropActiveCount
  refine Finset.sum_lt_sum (fun v _ => Finset.sum_le_sum fun w _ =>
    Finset.sum_le_sum fun xw _ => Finset.sum_le_sum fun xv _ => hpt v w xw xv)
    ⟨v₀, Finset.mem_univ v₀, Finset.sum_lt_sum
      (fun w _ => Finset.sum_le_sum fun xw _ => Finset.sum_le_sum fun xv _ => hpt v₀ w xw xv)
      ⟨w₀, Finset.mem_univ _, Finset.sum_lt_sum
        (fun xw _ => Finset.sum_le_sum fun xv _ => hpt v₀ w₀ xw xv)
        ⟨xw₀, Finset.mem_univ _, Finset.sum_lt_sum
          (fun xv _ => hpt v₀ w₀ xw₀ xv)
          ⟨xv₀, Finset.mem_univ _, by simp [h1₀, h2₀]⟩⟩⟩⟩

/-- **Polynomial-round stabilization of `NashProp`** ([Kearns2007], §7.3.3, p. 169): starting from
all-`true`, `nashPropIter` reaches a fixed point within `nashPropTotalEntries M allowed` rounds,
after which all subsequent iterates are constant. -/
theorem nashPropIter_stabilizes (M : GraphicalGame ι S) (allowed : ∀ i, Finset (S i → ℝ)) (ε : ℝ) :
    ∀ k ≥ nashPropTotalEntries M allowed,
      nashPropIter M allowed ε k = nashPropIter M allowed ε (nashPropTotalEntries M allowed) := by
  set K := nashPropTotalEntries M allowed
  have hex : ∃ m ≤ K, nashPropIter M allowed ε (m + 1) = nashPropIter M allowed ε m := by
    by_contra hall
    push Not at hall
    have hdrop : ∀ j ≤ K + 1, nashPropActiveCount (nashPropIter M allowed ε j) + j ≤ K := by
      intro j
      induction j with
      | zero =>
        intro _
        simp [nashPropActiveCount_init, K]
      | succ j ih =>
        intro hj
        have hlt : nashPropActiveCount (nashPropIter M allowed ε (j + 1)) <
            nashPropActiveCount (nashPropIter M allowed ε j) :=
          nashPropActiveCount_lt_of_lt
            (nashPropIter_antitone M allowed ε (Nat.le_succ j)) (hall j (by omega))
        have hprev := ih (by omega)
        omega
    have hcontra := hdrop (K + 1) le_rfl
    omega
  obtain ⟨m, hmK, hfix⟩ := hex
  have hconst : ∀ j ≥ m, nashPropIter M allowed ε j = nashPropIter M allowed ε m := by
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, nashPropIter_succ, ih (Nat.le_add_right m d)]
      exact hfix
  intro k hk
  rw [hconst k (hmK.trans hk), hconst K hmK]

/-- The converged Phase-1 **`NashProp`** table (`nashPropIter` at `nashPropTotalEntries`). -/
noncomputable def nashPropFixpoint (M : GraphicalGame ι S) (allowed : ∀ i, Finset (S i → ℝ))
    (ε : ℝ) : NashPropTable M allowed :=
  nashPropIter M allowed ε (nashPropTotalEntries M allowed)

/-- `nashPropFixpoint` is a fixed point of `nashPropStep`. -/
theorem nashPropStep_nashPropFixpoint (M : GraphicalGame ι S) (allowed : ∀ i, Finset (S i → ℝ))
    (ε : ℝ) :
    nashPropStep M allowed ε (nashPropFixpoint M allowed ε) = nashPropFixpoint M allowed ε := by
  unfold nashPropFixpoint
  rw [← nashPropIter_succ]
  exact nashPropIter_stabilizes M allowed ε (nashPropTotalEntries M allowed + 1) (Nat.le_succ _)

/-- `nashPropFixpoint` is the **greatest** post-fixed point of `nashPropStep`: every table `T`
with `T ≤ nashPropStep M allowed ε T` is contained in `nashPropFixpoint`. -/
theorem le_nashPropFixpoint_of_le_step (M : GraphicalGame ι S) (allowed : ∀ i, Finset (S i → ℝ))
    (ε : ℝ) {T : NashPropTable M allowed} (hT : T ≤ nashPropStep M allowed ε T) :
    T ≤ nashPropFixpoint M allowed ε := by
  have hiter : ∀ k, T ≤ nashPropIter M allowed ε k := by
    intro k
    induction k with
    | zero => intro v w xw xv; exact Bool.le_true _
    | succ k ih => exact hT.trans (nashPropStep_monotone M allowed ε ih)
  exact hiter (nashPropTotalEntries M allowed)

/-! ### Superset soundness for `ε`-Nash equilibria -/

/-- **Superset soundness of `NashProp`** ([Kearns2007], §7.3.3, p. 169): every `ε`-Nash equilibrium
`q` with `∀ i, q i ∈ allowed i` survives in `nashPropFixpoint` on every directed edge `(v, w)`. -/
theorem IsApproxNash.mem_nashPropFixpoint {M : GraphicalGame ι S}
    {allowed : ∀ i, Finset (S i → ℝ)} {ε : ℝ} {q : ∀ i, S i → ℝ}
    (hq_allow : ∀ i, q i ∈ allowed i) (hq_nash : M.IsApproxNash ε q)
    (v : ι) (w : M.graph.neighborSet v) :
    nashPropFixpoint M allowed ε v w ⟨q w.val, hq_allow w.val⟩ ⟨q v, hq_allow v⟩ = true := by
  have hloc := M.isApproxNash_iff_local.mp hq_nash
  have hiter : ∀ k (v : ι) (w : M.graph.neighborSet v),
      nashPropIter M allowed ε k v w ⟨q w.val, hq_allow w.val⟩ ⟨q v, hq_allow v⟩ = true := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro v w
      rw [nashPropIter_succ, nashPropStep_eq_true_iff]
      refine ⟨fun c => ⟨q c.val, hq_allow c.val⟩, fun c => ih c.val ⟨v, c.property.1.symm⟩, ?_⟩
      simpa only [assembleOtherNeighbors_restrict] using hloc v
  exact hiter (nashPropTotalEntries M allowed) v w

/-- **Approximation completeness of `NashProp`** ([Kearns2007], Lemma 7.4 & §7.3.3, pp. 167–169):
for any degree-`d`, `[0, 1]`-payoff binary graphical game `M`, any `ε > 0`, resolution
`m = max 1 ⌈(d : ℝ) / ε⌉₊`, and any exact mixed Nash equilibrium `p` of `M.toCostGame`, the
`L₁`-nearest `τ`-grid strategy `q` is an `ε`-Nash equilibrium within `L₁` distance `1 / m` of `p`
that survives in `nashPropFixpoint` on every edge. -/
theorem exists_mem_nashPropFixpoint_of_isMixedNash (M : GraphicalGame ι (fun _ => Bool))
    [DecidableRel M.graph.Adj] {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hpay : ∀ (i : ι) (u : ClosedNeighborhood M.graph i → Bool),
      0 ≤ M.localPayoff i u ∧ M.localPayoff i u ≤ 1)
    (hdeg : ∀ i, M.graph.degree i ≤ d)
    {p : ι → Bool → ℝ} (hp : M.toCostGame.IsMixedNash p) :
    let m := max 1 ⌈(d : ℝ) / ε⌉₊
    ∃ q : ι → Bool → ℝ,
      ∃ hq_allow : ∀ i, q i ∈ binaryTauGridFinset m,
        M.IsApproxNash ε q ∧
        (∀ i, ∑ b : Bool, |p i b - q i b| ≤ 1 / (m : ℝ)) ∧
        ∀ (v : ι) (w : M.graph.neighborSet v),
          nashPropFixpoint M (fun _ => binaryTauGridFinset m) ε v w
            ⟨q w.val, hq_allow w.val⟩ ⟨q v, hq_allow v⟩ = true := by
  intro m
  have hm1 : 1 ≤ m := le_max_left 1 _
  have hdτ_le : (d : ℝ) * (1 / (m : ℝ)) ≤ ε := by
    rw [mul_one_div, div_le_iff₀ (Nat.cast_pos.mpr hm1)]
    have hceil : (d : ℝ) / ε ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    linarith [(div_le_iff₀ hε).mp hceil]
  let q : ι → Bool → ℝ := fun i => nearestGridStrategy m (p i)
  have hq_allow : ∀ i, q i ∈ binaryTauGridFinset m := fun i =>
    (mem_binaryTauGridFinset_iff hm1).mpr (nearestGridStrategy_mem_binaryTauGrid hm1 (p i))
  have hq_approx : M.IsApproxNash ε q :=
    IsApproxNash.mono M (M.isApproxNash_nearestGridStrategy hm1 hpay hdeg hp) hdτ_le
  exact ⟨q, hq_allow, hq_approx, fun i => l1_nearestGridStrategy_le hm1 (hp.1 i),
    fun v w => hq_approx.mem_nashPropFixpoint hq_allow v w⟩

/-! ### Exactness of `NashProp` on trees -/

/-- On a tree `hT : M.graph.IsTree` rooted at `r`, every surviving `NashProp` entry oriented
downstream (`v → hT.parent r v`) satisfies the `TreeNash` downstream table `treePassTable`. -/
theorem nashPropFixpoint_imp_treePassTable {M : GraphicalGame ι S} (hT : M.graph.IsTree) (r : ι)
    {allowed : ∀ i, Finset (S i → ℝ)} {ε : ℝ} {v : ι} (hv : v ≠ r)
    (xw : {x // x ∈ allowed (hT.parent r v)}) (xv : {x // x ∈ allowed v})
    (hmem : nashPropFixpoint M allowed ε v ⟨hT.parent r v, hT.adj_parent r hv⟩ xw xv = true) :
    M.treePassTable hT r (fun i => (allowed i : Set (S i → ℝ))) ε v xw.val xv.val := by
  let rank (z : ι) := Fintype.card ι - (hT.pathTo r z).length
  induction v using (_root_.measure rank).wf.induction with
  | h v ih =>
    rw [← nashPropStep_nashPropFixpoint, nashPropStep_eq_true_iff] at hmem
    obtain ⟨u, hu, hbr⟩ := hmem
    rw [treePassTable_iff_exists_witness hv]
    let uUp : ∀ c : UpstreamNeighbors hT r v, S c.val → ℝ := fun c =>
      (u ⟨c.val, (upstream_neighbor_iff hT r hv).mpr c.property⟩).val
    refine ⟨uUp, xw.property, xv.property, fun c => ?_, ?_⟩
    · rcases c with ⟨c, hc_ne, hc_par⟩
      have hcu : M.graph.Adj v c ∧ c ≠ hT.parent r v :=
        (upstream_neighbor_iff hT r hv).mpr ⟨hc_ne, hc_par⟩
      have htab_c := hu ⟨c, hcu⟩
      have hih := ih c (UpstreamNeighbors.card_sub_length_pathTo_lt (hT := hT) (r := r) (v := v)
        ⟨c, hc_ne, hc_par⟩) hc_ne
      dsimp only [UpstreamNeighbors.parent_eq]
      subst hc_par
      exact hih xv (u ⟨c, hcu⟩) htab_c
    · classical
      have hnbr_eq :
          assembleOtherNeighbors ⟨hT.parent r v, hT.adj_parent r hv⟩ xw.val (fun c => (u c).val) =
            assembleNeighbors hT r hv xw.val uUp := by
        let p : ∀ k, S k → ℝ := fun k =>
          if hk : k = hT.parent r v then hk ▸ xw.val
          else if hcu : M.graph.Adj v k ∧ k ≠ hT.parent r v then (u ⟨k, hcu⟩).val
          else fun _ => 0
        have hp_par : p (hT.parent r v) = xw.val := by simp [p]
        have hp_up : (fun c : UpstreamNeighbors hT r v => p c.val) = uUp := by
          funext c
          have hcu := (upstream_neighbor_iff hT r hv).mpr c.property
          dsimp only [p, uUp]
          split_ifs with h1
          · exact absurd h1 hcu.2
          · rfl
        have hp_oth : (fun c : OtherNeighbors M.graph v (hT.parent r v) => p c.val) =
            fun c => (u c).val := by
          funext c
          dsimp only [p]
          split_ifs with h1 h2
          · exact absurd h1 c.property.2
          · rfl
          · exact absurd c.property h2
        rw [← hp_par, ← hp_up, ← hp_oth, assembleNeighbors_restrict,
          assembleOtherNeighbors_restrict]
      rwa [← hnbr_eq]

private theorem exists_subtreeEquilibrium_of_nashProp {M : GraphicalGame ι S} (hT : M.graph.IsTree)
    {allowed : ∀ i, Finset (S i → ℝ)} {ε : ℝ} {v w : ι} (hadj : M.graph.Adj v w)
    (xw : {x // x ∈ allowed w}) (xv : {x // x ∈ allowed v})
    (hvw : nashPropFixpoint M allowed ε v ⟨w, hadj⟩ xw xv = true) :
    ∃ q : ∀ i, S i → ℝ,
      q w = xw.val ∧ q v = xv.val ∧
      (∀ z ∈ hT.treeSide v w, q z ∈ allowed z) ∧
      (∀ z ∈ hT.treeSide v w, M.IsApproxBestResponse ε z (q z) fun j => q j.val) := by
  have hne : v ≠ w := hadj.ne
  have hpar : hT.parent w v = w :=
    ((hT.adj_iff_parent w).mp hadj).resolve_right (fun h => h.1 rfl) |>.2
  have hhelper : ∀ (p : ι) (hp : p = w) (hadj' : M.graph.Adj v p) (xp : {x // x ∈ allowed p}),
      hT.parent w v = p →
      nashPropFixpoint M allowed ε v ⟨p, hadj'⟩ xp xv = true →
      ∃ q : ∀ i, S i → ℝ,
        q p = xp.val ∧ q v = xv.val ∧
        (∀ z ∈ hT.treeSide v p, q z ∈ allowed z) ∧
        (∀ z ∈ hT.treeSide v p, M.IsApproxBestResponse ε z (q z) fun j => q j.val) := by
    intro p _ hadj' xp hpeq hmem
    subst hpeq
    have htab := nashPropFixpoint_imp_treePassTable hT w hne xp xv hmem
    exact ((treePassTable_iff_exists_subtreeEquilibrium hne).mp htab).2
  exact hhelper w rfl hadj xw hpar hvw

/-- **Bidirectional exactness of `NashProp` on trees**: when `M.graph` is a tree, a pair `(xw, xv)`
on an edge `hadj : M.graph.Adj v w` survives in `nashPropFixpoint` in *both* directions
`(v → w)` and `(w → v)` if and only if `(xw, xv)` extends to a global `ε`-Nash equilibrium in
`allowed`. -/
theorem nashPropFixpoint_and_symm_iff_exists_isApproxNash {M : GraphicalGame ι S}
    (hT : M.graph.IsTree) {allowed : ∀ i, Finset (S i → ℝ)} {ε : ℝ}
    {v w : ι} (hadj : M.graph.Adj v w)
    (xw : {x // x ∈ allowed w}) (xv : {x // x ∈ allowed v}) :
    (nashPropFixpoint M allowed ε v ⟨w, hadj⟩ xw xv = true ∧
      nashPropFixpoint M allowed ε w ⟨v, hadj.symm⟩ xv xw = true) ↔
      ∃ q : ∀ i, S i → ℝ, (∀ i, q i ∈ allowed i) ∧ M.IsApproxNash ε q ∧
        q w = xw.val ∧ q v = xv.val := by
  constructor
  · rintro ⟨hvw, hwv⟩
    obtain ⟨qv, hqv_w, hqv_v, hqv_allow, hqv_br⟩ :=
      exists_subtreeEquilibrium_of_nashProp hT hadj xw xv hvw
    obtain ⟨qw, hqw_v, hqw_w, hqw_allow, hqw_br⟩ :=
      exists_subtreeEquilibrium_of_nashProp hT hadj.symm xv xw hwv
    classical
    let q : ∀ i, S i → ℝ := fun i =>
      if i ∈ hT.treeSide v w then qv i else qw i
    have hv_side : v ∈ hT.treeSide v w := hT.self_mem_treeSide_of_adj hadj
    have hw_not_side : w ∉ hT.treeSide v w := hT.not_mem_treeSide_other hadj
    have hcompl : hT.treeSide w v = (hT.treeSide v w)ᶜ := hT.treeSide_compl_of_adj hadj
    refine ⟨q, fun i => ?_, M.isApproxNash_iff_local.mpr fun z => ?_, ?_, ?_⟩
    · by_cases hi : i ∈ hT.treeSide v w
      · simp only [q, hi, ↓reduceIte]; exact hqv_allow i hi
      · simp only [q, hi, ↓reduceIte]
        exact hqw_allow i (by rw [hcompl]; exact hi)
    · by_cases hz : z ∈ hT.treeSide v w
      · have hnbr : (fun j : M.graph.neighborSet z => q j.val) =
            (fun j : M.graph.neighborSet z => qv j.val) := by
          funext ⟨j, hj⟩
          by_cases hj_side : j ∈ hT.treeSide v w
          · simp only [q, hj_side, ↓reduceIte]
          · obtain ⟨_, rfl⟩ := hT.eq_of_mem_treeSide_of_adj_notMem hadj hz hj_side hj
            simp only [q, hj_side, ↓reduceIte, hqw_w, hqv_w]
        simpa only [q, hz, ↓reduceIte, hnbr] using hqv_br z hz
      · have hz' : z ∈ hT.treeSide w v := by rw [hcompl]; exact hz
        have hnbr : (fun j : M.graph.neighborSet z => q j.val) =
            (fun j : M.graph.neighborSet z => qw j.val) := by
          funext ⟨j, hj⟩
          by_cases hj_side : j ∈ hT.treeSide v w
          · have hj_not : j ∉ hT.treeSide w v := by rw [hcompl]; exact not_not.mpr hj_side
            obtain ⟨_, rfl⟩ := hT.eq_of_mem_treeSide_of_adj_notMem hadj.symm hz' hj_not hj
            simp only [q, hj_side, ↓reduceIte, hqv_v, hqw_v]
          · simp only [q, hj_side, ↓reduceIte]
        simpa only [q, hz, ↓reduceIte, hnbr] using hqw_br z hz'
    · simp only [q, hw_not_side, ↓reduceIte, hqw_w]
    · simp only [q, hv_side, ↓reduceIte, hqv_v]
  · rintro ⟨q, hq_allow, hq_nash, hqw, hqv⟩
    have h1 := hq_nash.mem_nashPropFixpoint hq_allow v ⟨w, hadj⟩
    have h2 := hq_nash.mem_nashPropFixpoint hq_allow w ⟨v, hadj.symm⟩
    have hxw_eq : (⟨q w, hq_allow w⟩ : {x // x ∈ allowed w}) = xw := Subtype.ext hqw
    have hxv_eq : (⟨q v, hq_allow v⟩ : {x // x ∈ allowed v}) = xv := Subtype.ext hqv
    rw [hxw_eq, hxv_eq] at h1 h2
    exact ⟨h1, h2⟩

end NashProp

end GraphicalGame

end Cslib.GameTheory
