/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.Basic
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.MarkovChain
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.Determinacy
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.PermAttractor
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.PermEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Soundness and Completeness of Trap-Augmented LP-Free Permutation Evaluation

This module proves soundness and completeness of the LP-free permutation-order method for arbitrary
(possibly non-stopping) Simple Stochastic Games by augmenting monotonicity
(`SimpleStochasticGame.IsMonotonePerm`) with the combinatorial trap-exclusion predicate
(`SimpleStochasticGame.NoMinZeroTrap`), and derives Gimbert–Horn's plain monotonicity equivalence
on stopping SSGs (`SimpleStochasticGame.lpFree_exact_iff_stopping`).

## Main definitions and results

* `SimpleStochasticGame.IsMonotonePerm`, `SimpleStochasticGame.NoMinZeroTrapFor`,
  `SimpleStochasticGame.NoMinZeroTrap`.
* `SimpleStochasticGame.lpFree_sound_of_attrWitness`,
  `SimpleStochasticGame.lpFree_trapAugmented_sound`.
* `SimpleStochasticGame.lpFree_trapAugmented_complete`,
  `SimpleStochasticGame.lpFree_trapAugmented_sound_and_complete`.
* `SimpleStochasticGame.noMinZeroTrap_of_stopping`,
  `SimpleStochasticGame.lpFree_exact_iff_stopping`.
* `SimpleStochasticGame.exists_perm_complete_for_attrWitness`: strategy-parametric completeness
  simultaneously across every attractor witness `(σ, ord)`.

## Implementation notes

* Completeness is decomposed along its natural mathematical steps: level-set reachability under
  an optimal strategy pair (`levelReach_all_of_pos`), nested MAX-attractor upper and lower
  containment (`maxAttr_val_ge`, `permAttr_contains_above_level`), layer constancy captured by the
  `Prop`-valued structure `LayerValConstant` (`gameValue_layerValConstant`), strict rank escape
  (`avg_escape_of_lex_perm`), and reduced-system uniqueness (`evalPerm_eq_of_layerValConstant`).
* Inline `show` rewrites and positional conjunction projection chains are eliminated via
  `LayerValConstant` and `IsAttrWitness` named projections.

## References

* A. Condon, *The Complexity of Stochastic Games*, Information and Computation 96(2),
  pp. 203–224, 1992.
* H. Gimbert and F. Horn, *Solving Simple Stochastic Games with Few Random Vertices*,
  Logical Methods in Computer Science 5(2:9), 2009.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset Matrix
open scoped BigOperators Matrix

namespace SimpleStochasticGame

/-! ## Monotonicity, trap exclusion, and soundness -/

/-- Monotonicity of `evalPerm G π` along the permutation order `π`. -/
@[expose] def IsMonotonePerm (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) : Prop :=
  ∀ i j : Fin G.r, i ≤ j →
    G.evalPerm π (G.randomVertex (π i)) ≤ G.evalPerm π (G.randomVertex (π j))

/-- Trap-exclusion predicate for an arbitrary attractor MAX strategy `σ`. -/
@[expose] def NoMinZeroTrapFor (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (σ : Fin G.n → Fin G.n) : Prop :=
  ∀ S : Finset (Fin G.n), S.Nonempty →
    (∀ u ∈ S, G.vtype u ≠ .sink1 ∧ 0 < G.evalPerm π u) →
    ¬(∀ u ∈ S, match G.vtype u with
      | .sink0 | .sink1 => False
      | .max => σ u ∈ S
      | .min => ∃ w ∈ G.adj u, w ∈ S
      | .avg => G.avgLeft u ∈ S ∧ G.avgRight u ∈ S)

/-- Combinatorial trap-exclusion condition for general (non-stopping) SSGs: under fixed MAX
strategy `permMaxStrategy G π`, there is no nonempty subset `S ⊆ {u ≠ sink1 | evalPerm G π u > 0}`
closed under `permMaxStrategy G π`, all `avg` edges, and at least one `min` edge per `min`
vertex in `S`. -/
@[expose] def NoMinZeroTrap (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) : Prop :=
  G.NoMinZeroTrapFor π (G.permMaxStrategy π)

private theorem evalPerm_mono_of_rank {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    (hmono : G.IsMonotonePerm π) {u w : Fin G.n} (h : G.permRank π u ≤ G.permRank π w) :
    G.evalPerm π u ≤ G.evalPerm π w := by
  by_cases hu0 : G.permRank π u = 0
  · rw [show G.evalPerm π u = 0 by simp [evalPerm, hu0]]
    exact (G.evalPerm_mem_Icc π w).1
  · by_cases hwlt : G.permRank π w - 1 < G.r
    · have hult : G.permRank π u - 1 < G.r := by omega
      have hmo := hmono ⟨G.permRank π u - 1, hult⟩ ⟨G.permRank π w - 1, hwlt⟩
        (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
      simp only [G.evalPerm_randomVertex] at hmo
      simpa [evalPerm, hu0, show G.permRank π w ≠ 0 by omega, hult, hwlt] using hmo
    · rw [show G.evalPerm π w = 1 by simp [evalPerm, show G.permRank π w ≠ 0 by omega, hwlt]]
      exact (G.evalPerm_mem_Icc π u).2

/-- **Strategy-parametric soundness of trap-augmented LP-free characterization**: for any
attractor witness `(σ, ord)` of a monotone permutation `π`, `NoMinZeroTrapFor G π σ` guarantees
that `evalPerm G π` is the exact game value. -/
theorem lpFree_sound_of_attrWitness {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    {σ : Fin G.n → Fin G.n} {ord : Fin G.n → ℕ} (hw : G.IsAttrWitness π σ ord)
    (hmono : G.IsMonotonePerm π) (hnotrap : G.NoMinZeroTrapFor π σ) :
    G.IsGameValue (G.evalPerm π) := by
  let ρ := G.permMinStrategy π
  let v := G.evalPerm π
  have hveq : v = G.chainVal σ ρ := G.evalPerm_eq_chainVal_of_attrWitness hw
  refine ⟨σ, ρ,
    { isMax := hw.isMax, isMin := G.permMinStrategy_isMin π, le_min := ?_, max_le := ?_ }⟩
  · -- Lower bound: `∀ ρ', v ≤ chainVal σ ρ'` (uses `hmono` and `hnotrap`).
    intro ρ' hρ'
    by_contra hnot
    let z := G.chainVal σ ρ'
    obtain ⟨M, hMpos, hSne, hleM⟩ := exists_argmax_diff_pos hnot
    let S : Finset (Fin G.n) := Finset.univ.filter fun u => v u - z u = M
    refine hnotrap S hSne (fun u huS => ?_) (fun u huS => ?_)
    · have hdiff := (Finset.mem_filter.mp huS).2
      exact ⟨fun ht1 => by
        linarith [show v u = 1 from hveq ▸ G.chainVal_sink1 σ ρ ht1, G.chainVal_sink1 σ ρ' ht1],
        by linarith [(G.chainVal_mem_Icc σ ρ' u).1]⟩
    · have hdiff := (mem_filter.mp huS).2
      have hvu := G.chainVal_evalStep σ ρ u
      have hzu := G.chainVal_evalStep σ ρ' u
      rw [← hveq] at hvu
      cases ht : G.vtype u <;> simp only [evalStep, ht] at hvu hzu
      · linarith [(G.chainVal_mem_Icc σ ρ' u).1]
      · linarith
      · exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
      · exact ⟨ρ' u, hρ' u ht, mem_filter.mpr ⟨mem_univ _,
          by linarith [hleM (ρ' u),
            evalPerm_mono_of_rank hmono (G.permRank_le_adj_of_min π ht (hρ' u ht))]⟩⟩
      · exact ⟨mem_filter.mpr ⟨mem_univ _,
            by linarith [hleM (G.avgLeft u), hleM (G.avgRight u)]⟩,
          mem_filter.mpr ⟨mem_univ _,
            by linarith [hleM (G.avgLeft u), hleM (G.avgRight u)]⟩⟩
  · -- Upper bound: `∀ σ', chainVal σ' ρ ≤ v` (uses only `hmono`).
    intro σ' hσ'
    refine G.chainVal_le_of_argmax_step_le (fun u => (G.evalPerm_mem_Icc π u).1)
      (fun u ht1 => (congrFun hveq u).trans (G.chainVal_sink1 σ ρ ht1)) fun _ _ _ u _ => ?_
    have hvu := G.chainVal_evalStep σ ρ u
    rw [← hveq] at hvu
    cases ht : G.vtype u with
    | max =>
      simp only [evalStep, ht]
      exact evalPerm_mono_of_rank hmono (G.permRank_adj_le_of_max π ht (hσ' u ht))
    | _ =>
      simp only [evalStep, ht] at hvu ⊢
      exact hvu.ge

/-- **Soundness of trap-augmented LP-free characterization** (general non-stopping SSGs). -/
theorem lpFree_trapAugmented_sound {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    (hmono : G.IsMonotonePerm π) (hnotrap : G.NoMinZeroTrap π) :
    G.IsGameValue (G.evalPerm π) :=
  G.lpFree_sound_of_attrWitness (G.permMaxStrategy_isAttrWitness π) hmono hnotrap

/-! ## Level-set reachability and completeness -/

section CompletenessHelpers

private theorem exists_monotone_perm {r : ℕ} {α : Type*} [LinearOrder α] (f : Fin r → α) :
    ∃ π : Equiv.Perm (Fin r), Monotone (f ∘ π) := by
  induction r with
  | zero => exact ⟨Equiv.refl _, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image univ f univ_nonempty
    let sw := Equiv.swap (Fin.last k) m
    obtain ⟨π₀, hπ₀⟩ := ih fun i : Fin k => f (sw i.castSucc)
    let π₁ : Equiv.Perm (Fin (k + 1)) :=
      { toFun := Fin.lastCases (Fin.last k) (fun i => (π₀ i).castSucc)
        invFun := Fin.lastCases (Fin.last k) (fun i => (π₀.symm i).castSucc)
        left_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i
        right_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i }
    refine ⟨π₁.trans sw, fun a b => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b <;>
      intro hab
    · exact le_rfl
    · exact absurd hab (not_le.mpr j.isLt)
    · simpa [π₁, sw] using hm _ (mem_univ _)
    · simpa [π₁] using hπ₀ (Fin.le_iff_val_le_val.mpr (by simpa using hab))

private theorem noMinZeroTrapFor_of_avgEscape {G : SimpleStochasticGame}
    {π : Equiv.Perm (Fin G.r)} {σ : Fin G.n → Fin G.n} {ord : Fin G.n → ℕ}
    (hw : G.IsAttrWitness π σ ord)
    (havg_esc : ∀ i : Fin G.r, 0 < G.evalPerm π (G.randomVertex (π i)) →
      i.val + 1 < G.permRank π (G.avgLeft (G.randomVertex (π i))) ∨
      i.val + 1 < G.permRank π (G.avgRight (G.randomVertex (π i)))) :
    G.NoMinZeroTrapFor π σ := by
  intro S hSne hSpos hSclosed
  obtain ⟨u₁, hu₁S, hmax_rk⟩ := Finset.exists_max_image S (G.permRank π) hSne
  have hrk_pos : 0 < G.permRank π u₁ := by
    by_contra h0
    have hpos := (hSpos u₁ hu₁S).2
    simp [evalPerm, show G.permRank π u₁ = 0 by omega] at hpos
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hrk_pos.ne'
  obtain ⟨u, hu_top, hmin_ord⟩ := Finset.exists_min_image
    (S.filter fun u => G.permRank π u = k + 1) ord ⟨u₁, mem_filter.mpr ⟨hu₁S, hk_eq⟩⟩
  obtain ⟨huS, hu_rk⟩ := mem_filter.mp hu_top
  have hcl := hSclosed u huS
  cases htu : G.vtype u with
  | sink0 => simp only [htu] at hcl
  | sink1 => exact (hSpos u huS).1 htu
  | max =>
    simp only [htu] at hcl
    obtain ⟨hrk', hlt⟩ := hw.max_step u htu (by omega)
    have := hmin_ord (σ u) (mem_filter.mpr ⟨hcl, by omega⟩)
    omega
  | min =>
    simp only [htu] at hcl
    obtain ⟨w, hw_adj, hwS⟩ := hcl
    have := G.permRank_le_adj_of_min π htu hw_adj
    have := hmax_rk w hwS
    have := hw.min_step u htu (by omega) w hw_adj (by omega)
    have := hmin_ord w (mem_filter.mpr ⟨hwS, by omega⟩)
    omega
  | avg =>
    simp only [htu] at hcl
    obtain ⟨j, hj⟩ := G.exists_randomVertex_eq htu
    have hrki := G.permRank_randomVertex π (π.symm j)
    have hesc := havg_esc (π.symm j) (by simpa [hj] using (hSpos u huS).2)
    simp only [Equiv.apply_symm_apply, hj] at hrki hesc
    rcases hesc with hl | hr <;> [have := hmax_rk _ hcl.1; have := hmax_rk _ hcl.2] <;> omega

open Classical in
private noncomputable def levelAbove (G : SimpleStochasticGame) (v : Fin G.n → ℚ) (c : ℚ) :
    Finset (Fin G.n) :=
  Finset.univ.filter fun u => c < v u ∨ G.vtype u = .sink1

open Classical in
private noncomputable def levelReachStep (G : SimpleStochasticGame) (v : Fin G.n → ℚ)
    (σ : Fin G.n → Fin G.n) (c : ℚ) (S : Finset (Fin G.n)) : Finset (Fin G.n) :=
  Finset.univ.filter fun u =>
    u ∈ S ∨
    (v u = c ∧ match G.vtype u with
      | .sink0 => False
      | .sink1 => True
      | .max => σ u ∈ S
      | .min => ∀ w ∈ G.adj u, w ∈ S
      | .avg => G.avgLeft u ∈ S ∨ G.avgRight u ∈ S)

open Classical in
private noncomputable def levelDist (G : SimpleStochasticGame) (v : Fin G.n → ℚ)
    (σ : Fin G.n → Fin G.n) (u : Fin G.n) : ℕ :=
  if h : ∃ t, u ∈ (G.levelReachStep v σ (v u))^[t] (G.levelAbove v (v u)) then
    Nat.find h
  else
    G.n + 1

private theorem levelReachStep_inc (G : SimpleStochasticGame) (v : Fin G.n → ℚ)
    (σ : Fin G.n → Fin G.n) (c : ℚ) (S : Finset (Fin G.n)) :
    S ⊆ G.levelReachStep v σ c S := by
  intro u hu
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl hu⟩

private theorem levelReachStep_fixed (G : SimpleStochasticGame) (v : Fin G.n → ℚ)
    (σ : Fin G.n → Fin G.n) (c : ℚ) :
    G.levelReachStep v σ c ((G.levelReachStep v σ c)^[G.n] (G.levelAbove v c)) =
      (G.levelReachStep v σ c)^[G.n] (G.levelAbove v c) := by
  simpa [Fintype.card_fin] using
    iterate_fixed_of_card (G.levelReachStep_inc v σ c) (G.levelAbove v c)

private theorem levelReach_all_of_pos {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    {σ ρ : Fin G.n → Fin G.n} (hsad : G.IsSaddlePair v σ ρ) {c : ℚ} (hc : 0 < c)
    {u : Fin G.n} (hvu : v u = c) :
    u ∈ (G.levelReachStep v σ c)^[G.n] (G.levelAbove v c) := by
  classical
  have hveq : v = G.chainVal σ ρ :=
    funext fun w => le_antisymm (hsad.le_min ρ hsad.isMin w) (hsad.max_le σ hsad.isMax w)
  subst hveq
  have hbell := G.isGameValue_bellmanOp ⟨σ, ρ, hsad⟩
  set R := (G.levelReachStep (G.chainVal σ ρ) σ c)^[G.n] (G.levelAbove (G.chainVal σ ρ) c)
  let S := Finset.univ.filter fun w => G.chainVal σ ρ w = c ∧ w ∉ R
  by_contra hu_nR
  have hbase : ∀ z, c < G.chainVal σ ρ z ∨ G.vtype z = .sink1 → z ∈ R := fun z hz =>
    iterate_mono_subset (G.levelReachStep_inc (G.chainVal σ ρ) σ c)
      (G.levelAbove (G.chainVal σ ρ) c) G.n (mem_filter.mpr ⟨mem_univ z, hz⟩)
  have hnstep : ∀ w ∈ S, ¬match G.vtype w with
      | .sink0 => False | .sink1 => True | .max => σ w ∈ R
      | .min => ∀ z ∈ G.adj w, z ∈ R | .avg => G.avgLeft w ∈ R ∨ G.avgRight w ∈ R :=
    fun w hw h => (mem_filter.mp hw).2.2 <| by
      rw [← show G.levelReachStep (G.chainVal σ ρ) σ c R = R from G.levelReachStep_fixed ..]
      exact mem_filter.mpr ⟨mem_univ w, Or.inr ⟨(mem_filter.mp hw).2.1, h⟩⟩
  have hle : ∀ z, z ∉ R → G.chainVal σ ρ z ≤ c := fun z hz =>
    not_lt.mp fun h => hz (hbase z (Or.inl h))
  have hmin_esc : ∀ w ∈ S, G.vtype w = .min → ∃ z ∈ G.adj w, z ∈ S := fun w hwS htw => by
    obtain ⟨z, hz_adj, hz_nR⟩ := by simpa [htw] using hnstep w hwS
    have hb := congrFun hbell w
    simp only [bellmanOp, htw] at hb
    exact ⟨z, hz_adj, mem_filter.mpr ⟨mem_univ z, le_antisymm (hle z hz_nR)
      ((mem_filter.mp hwS).2.1 ▸ hb ▸
        Finset.inf'_le (G.chainVal σ ρ) (List.mem_toFinset.mpr hz_adj)), hz_nR⟩⟩
  let ρ' : Fin G.n → Fin G.n := fun w =>
    if h : w ∈ S ∧ G.vtype w = .min then Classical.choose (hmin_esc w h.1 h.2) else ρ w
  have hρ' : G.IsMinStrategy ρ' := fun w htw => by
    dsimp only [ρ']
    split_ifs with h
    · exact (Classical.choose_spec (hmin_esc w h.1 h.2)).1
    · exact hsad.isMin w htw
  have hclosed : ∀ w ∈ S, match G.vtype w with
      | .sink0 | .sink1 => True | .max => σ w ∈ S
      | .min => ρ' w ∈ S | .avg => G.avgLeft w ∈ S ∧ G.avgRight w ∈ S := fun w hwS => by
    obtain ⟨hvw, _⟩ := (mem_filter.mp hwS).2
    have hna := hnstep w hwS
    have hev := G.chainVal_evalStep σ ρ w
    cases htw : G.vtype w with
    | sink0 | sink1 => trivial
    | max =>
      simp only [evalStep, htw] at hev hna
      exact mem_filter.mpr ⟨mem_univ _, by linarith, hna⟩
    | min =>
      rw [show ρ' w = Classical.choose (hmin_esc w hwS htw) by simp [ρ', hwS, htw]]
      exact (Classical.choose_spec (hmin_esc w hwS htw)).2
    | avg =>
      simp only [evalStep, htw, not_or] at hev hna
      exact ⟨mem_filter.mpr ⟨mem_univ _, by linarith [hle _ hna.1, hle _ hna.2], hna.1⟩,
        mem_filter.mpr ⟨mem_univ _, by linarith [hle _ hna.1, hle _ hna.2], hna.2⟩⟩
  have hz0 := G.chainVal_eq_zero_of_notMem σ ρ' (G.chainVal_eq_zero_of_closed_avoid_sink1
    (fun w hw ht1 => (mem_filter.mp hw).2.2 (hbase w (Or.inr ht1))) hclosed
    u (mem_filter.mpr ⟨mem_univ u, hvu, hu_nR⟩))
  linarith [hsad.le_min ρ' hρ' u]

private theorem maxAttr_val_ge {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    (hbell : G.bellmanOp v = v) (T : Finset (Fin G.n)) (c : ℚ) (hc : ∀ w ∈ T, c ≤ v w) :
    ∀ u ∈ G.maxAttr T, c ≤ v u := by
  suffices ∀ t, ∀ u ∈ (G.maxAttrStep)^[t] T, c ≤ v u from this G.n
  intro t
  induction t with
  | zero => exact hc
  | succ t ih =>
    intro u hu
    rw [Function.iterate_succ_apply', mem_maxAttrStep_iff] at hu
    rcases hu with h | h
    · exact ih u h
    · have hb := congrFun hbell u
      cases htu : G.vtype u with
      | sink0 | sink1 | avg => simp only [htu] at h
      | max =>
        simp only [bellmanOp, htu] at h hb
        obtain ⟨w, hw_adj, hw_t⟩ := h
        exact (ih w hw_t).trans (hb ▸ Finset.le_sup' v (List.mem_toFinset.mpr hw_adj))
      | min =>
        simp only [bellmanOp, htu] at h hb
        exact hb ▸ Finset.le_inf' _ _ fun w hw => ih w (h w (List.mem_toFinset.mp hw))

private theorem permAttr_contains_above_level {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    {σ ρ : Fin G.n → Fin G.n} (hsad : G.IsSaddlePair v σ ρ)
    (π : Equiv.Perm (Fin G.r)) (k : ℕ) (c : ℚ) (d : ℕ) (hc : 0 < c)
    (havg_in : ∀ i : Fin G.r, (c < v (G.randomVertex (π i)) ∨
      (v (G.randomVertex (π i)) = c ∧ G.levelDist v σ (G.randomVertex (π i)) < d)) → k ≤ i.val) :
    ∀ u : Fin G.n,
      (c < v u ∨ ∃ t < d, u ∈ (G.levelReachStep v σ c)^[t] (G.levelAbove v c)) →
      u ∈ G.permAttr π k := by
  classical
  have hstep_level : ∀ (c' : ℚ) (d' : ℕ), 0 < c' →
      (∀ w, c' < v w → w ∈ G.permAttr π k) →
      (∀ i : Fin G.r, v (G.randomVertex (π i)) = c' →
        G.levelDist v σ (G.randomVertex (π i)) < d' → k ≤ i.val) →
      ∀ t < d', ∀ u, u ∈ (G.levelReachStep v σ c')^[t] (G.levelAbove v c') →
        u ∈ G.permAttr π k := by
    intro c' d' _ habove havg_lvl t
    induction t with
    | zero =>
      exact fun _ u hu => (mem_filter.mp hu).2.elim (habove u) fun ht1 =>
        G.subset_maxAttr _ ((G.mem_permTarget_iff π k u).mpr (Or.inl ht1))
    | succ t ih =>
      intro ht_lt u hu_orig
      have hu :=
        Function.iterate_succ_apply' (G.levelReachStep v σ c') t (G.levelAbove v c') ▸ hu_orig
      rcases (mem_filter.mp hu).2 with hprev | ⟨hvu, hstep⟩
      · exact ih (by omega) u hprev
      · cases htu : G.vtype u with
        | sink0 => simp only [htu] at hstep
        | sink1 => exact G.subset_maxAttr _ ((G.mem_permTarget_iff π k u).mpr (Or.inl htu))
        | max =>
          simp only [htu] at hstep
          rw [permAttr, ← G.maxAttr_fixed, mem_maxAttrStep_iff]
          exact Or.inr <| by
            simpa [permAttr, htu] using ⟨σ u, hsad.isMax u htu, ih (by omega) (σ u) hstep⟩
        | min =>
          simp only [htu] at hstep
          rw [permAttr, ← G.maxAttr_fixed, mem_maxAttrStep_iff]
          exact Or.inr (by simpa [permAttr, htu] using fun w hw => ih (by omega) w (hstep w hw))
        | avg =>
          obtain ⟨j, hj⟩ := G.exists_randomVertex_eq htu
          have hu_eq : G.randomVertex (π (π.symm j)) = u := by simp [hj]
          have hld_le : G.levelDist v σ u ≤ t + 1 := by
            rw [levelDist, dite_eq_left ⟨t + 1, hvu ▸ hu_orig⟩]
            exact Nat.find_min' ⟨t + 1, hvu ▸ hu_orig⟩ (hvu ▸ hu_orig)
          exact G.subset_maxAttr _ ((G.mem_permTarget_iff π k u).mpr
            (Or.inr ⟨π.symm j, havg_lvl (π.symm j) (hu_eq ▸ hvu) (hu_eq ▸ by omega), hu_eq⟩))
  have habove_c : ∀ u, c < v u → u ∈ G.permAttr π k := fun u => by
    induction hcard : (univ.filter fun w => v u < v w).card using Nat.strong_induction_on
      generalizing u with
    | ind m ih =>
      intro hcu
      refine hstep_level (v u) (G.n + 1) (by linarith) (fun w hvw => ?_)
        (fun i hi _ => havg_in i (Or.inl (by linarith))) G.n (Nat.lt_succ_self G.n) u
        (G.levelReach_all_of_pos hsad (by linarith) rfl)
      exact ih _ (hcard ▸ Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset fun x hx =>
          mem_filter.mpr ⟨mem_univ x, lt_trans hvw (mem_filter.mp hx).2⟩).mpr
          ⟨w, mem_filter.mpr ⟨mem_univ w, hvw⟩, by simp⟩)) w rfl (lt_trans hcu hvw)
  rintro u (hgt | ⟨t, ht, hwt⟩)
  · exact habove_c u hgt
  · exact hstep_level c d hc habove_c
      (fun i hi hli => havg_in i (Or.inr ⟨hi, hli⟩)) t ht u hwt

/-- Constancy of a valuation `v` across all rank layers of permutation `π`. -/
private structure LayerValConstant (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (v : Fin G.n → ℚ) (u : Fin G.n) : Prop where
  rank_zero : G.permRank π u = 0 → v u = 0
  rank_top : G.permRank π u = G.r + 1 → v u = 1
  rank_mid : ∀ i : Fin G.r, G.permRank π u = i.val + 1 → v u = v (G.randomVertex (π i))

private theorem gameValue_layerValConstant {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    {σ ρ : Fin G.n → Fin G.n} (hsad : G.IsSaddlePair v σ ρ)
    {π : Equiv.Perm (Fin G.r)}
    (hπ_v : ∀ {i j : Fin G.r}, i ≤ j → v (G.randomVertex (π i)) ≤ v (G.randomVertex (π j)))
    (u : Fin G.n) :
    G.LayerValConstant π v u := by
  have hveq : v = G.chainVal σ ρ :=
    funext fun w => le_antisymm (hsad.le_min ρ hsad.isMin w) (hsad.max_le σ hsad.isMax w)
  have hbell := G.isGameValue_bellmanOp ⟨σ, ρ, hsad⟩
  have hmem := G.isGameValue_mem_Icc ⟨σ, ρ, hsad⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    by_contra hne
    have hpos : 0 < v u := lt_of_le_of_ne (hmem u).1 (Ne.symm hne)
    have hgt := (G.lt_permRank_iff_mem_permAttr π u (Nat.zero_le G.r)).mpr
      (G.permAttr_contains_above_level hsad π 0 (v u / 2) 0 (by linarith)
        (fun _ _ => Nat.zero_le _) u (Or.inl (by linarith)))
    omega
  · intro htop
    have hu_in := (G.lt_permRank_iff_mem_permAttr π u le_rfl).mp (by omega)
    have hge := maxAttr_val_ge hbell (G.permTarget π G.r) 1 (fun w hw => by
      rcases (mem_permTarget_iff G π G.r w).mp hw with ht1 | ⟨j, hj, _⟩
      · rw [hveq, G.chainVal_sink1 σ ρ ht1]
      · omega) u hu_in
    linarith [(hmem u).2]
  · intro i hrk
    have hu_in := (G.lt_permRank_iff_mem_permAttr π u (Nat.le_of_lt i.isLt)).mp (by omega)
    have hge' := maxAttr_val_ge hbell (G.permTarget π i.val) (v (G.randomVertex (π i)))
      (fun w hw => by
        rcases (mem_permTarget_iff G π i.val w).mp hw with ht1 | ⟨j, hj, rfl⟩
        · simpa [hveq, G.chainVal_sink1 σ ρ ht1] using (hmem _).2
        · exact hπ_v (Fin.le_iff_val_le_val.mpr hj)) u hu_in
    have hle' : v u ≤ v (G.randomVertex (π i)) := by_contra fun hgt => by
      push Not at hgt
      have := (G.lt_permRank_iff_mem_permAttr π u (Nat.succ_le_of_lt i.isLt)).mpr <|
        G.permAttr_contains_above_level hsad π (i.val + 1)
          ((v (G.randomVertex (π i)) + v u) / 2) 0
          (by linarith [(hmem (G.randomVertex (π i))).1])
          (fun j hj => by
            rcases hj with hlt | ⟨_, h0⟩
            · by_contra hle_j
              linarith [hπ_v (Fin.le_iff_val_le_val.mpr (show j.val ≤ i.val by omega))]
            · omega) u (Or.inl (by linarith))
      omega
    exact le_antisymm hle' hge'

private theorem avg_escape_of_lex_perm {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    {σ ρ : Fin G.n → Fin G.n} (hsad : G.IsSaddlePair v σ ρ)
    {π : Equiv.Perm (Fin G.r)}
    (hπ_v : ∀ {i j : Fin G.r}, i ≤ j → v (G.randomVertex (π i)) ≤ v (G.randomVertex (π j)))
    (hπ_tie : ∀ {i j : Fin G.r}, i ≤ j →
      v (G.randomVertex (π i)) = v (G.randomVertex (π j)) →
      G.levelDist v σ (G.randomVertex (π j)) ≤ G.levelDist v σ (G.randomVertex (π i)))
    (i : Fin G.r) (hpos : 0 < v (G.randomVertex (π i))) :
    i.val + 1 < G.permRank π (G.avgLeft (G.randomVertex (π i))) ∨
      i.val + 1 < G.permRank π (G.avgRight (G.randomVertex (π i))) := by
  classical
  let u := G.randomVertex (π i)
  let c := v u
  have hex : ∃ s, u ∈ (G.levelReachStep v σ c)^[s] (G.levelAbove v c) :=
    ⟨G.n, G.levelReach_all_of_pos hsad hpos rfl⟩
  have hld : G.levelDist v σ u = Nat.find hex := by rw [levelDist, dite_eq_left hex]
  cases ht : Nat.find hex with
  | zero =>
    have : u ∈ G.levelAbove v c := by simpa [ht] using Nat.find_spec hex
    simp [levelAbove, u, c, G.vtype_randomVertex (π i)] at this
  | succ t =>
    have hu_step : u ∈ G.levelReachStep v σ c
        ((G.levelReachStep v σ c)^[t] (G.levelAbove v c)) := by
      simpa [ht, Function.iterate_succ_apply'] using Nat.find_spec hex
    have hstep' := ((mem_filter.mp hu_step).2).resolve_left (Nat.find_min hex (by omega))
    simp only [u, G.vtype_randomVertex (π i)] at hstep'
    have havg_cond : ∀ j : Fin G.r, (c < v (G.randomVertex (π j)) ∨
        (v (G.randomVertex (π j)) = c ∧ G.levelDist v σ (G.randomVertex (π j)) <
          G.levelDist v σ u)) → i.val + 1 ≤ j.val := fun j hj => by
      by_contra hle
      have hj_le : j ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
      rcases hj with hgt | ⟨heq, hlt⟩
      · linarith [hπ_v hj_le]
      · have := hπ_tie hj_le heq
        dsimp only [u] at hlt
        omega
    have hwin : ∀ w, w ∈ (G.levelReachStep v σ c)^[t] (G.levelAbove v c) →
        i.val + 1 < G.permRank π w := fun w hwt =>
      (G.lt_permRank_iff_mem_permAttr π w (Nat.succ_le_of_lt i.isLt)).mpr <|
        G.permAttr_contains_above_level hsad π (i.val + 1) c (G.levelDist v σ u) hpos havg_cond w
          (Or.inr ⟨t, by omega, hwt⟩)
    exact hstep'.2.elim (fun hl => Or.inl (hwin _ hl)) (fun hr => Or.inr (hwin _ hr))

private theorem mem_permReach1_of_avg_escape {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    {π : Equiv.Perm (Fin G.r)}
    (hπ_v : ∀ {i j : Fin G.r}, i ≤ j → v (G.randomVertex (π i)) ≤ v (G.randomVertex (π j)))
    (havg_escape : ∀ i : Fin G.r, 0 < v (G.randomVertex (π i)) →
      i.val + 1 < G.permRank π (G.avgLeft (G.randomVertex (π i))) ∨
      i.val + 1 < G.permRank π (G.avgRight (G.randomVertex (π i)))) :
    ∀ i : Fin G.r, 0 < v (G.randomVertex (π i)) → i ∈ G.permReach1 π := by
  suffices ∀ d, ∀ i : Fin G.r, G.r - i.val ≤ d → 0 < v (G.randomVertex (π i)) →
      i ∈ G.permReach1 π from fun i => this G.r i (Nat.sub_le _ _)
  intro d
  induction d with
  | zero => intro i hi; omega
  | succ d ih =>
    intro i hi hpos
    let u := G.randomVertex (π i)
    have hfrom : ∀ w : Fin G.n, (w = G.avgLeft u ∨ w = G.avgRight u) →
        i.val + 1 < G.permRank π w → i ∈ G.permReach1 π := fun w hw hrk => by
      rw [← G.permReachStep_permReach1, mem_permReachStep_iff]
      by_cases htop : G.permRank π w = G.r + 1
      · refine Or.inr (Or.inl ?_)
        dsimp only [permRhs]
        rcases hw with rfl | rfl <;> rw [ite_eq_left htop] <;> split_ifs <;> norm_num
      · have hlt : G.permRank π w - 1 < G.r := by
          have := G.permRank_le π w
          omega
        let j : Fin G.r := ⟨G.permRank π w - 1, hlt⟩
        have hj_pos : 0 < v (G.randomVertex (π j)) := by
          linarith [hπ_v (Fin.le_iff_val_le_val.mpr (show i.val ≤ j.val by dsimp [j]; omega))]
        refine Or.inr (Or.inr ⟨j, ?_, ih j (by dsimp [j]; omega) hj_pos⟩)
        simp only [permMatrix, Matrix.of_apply]
        have hjeq : G.permRank π w = j.val + 1 := by
          dsimp only [j]
          omega
        rcases hw with rfl | rfl <;> rw [ite_eq_left hjeq] <;> split_ifs <;> norm_num
    exact (havg_escape i hpos).elim (hfrom _ (Or.inl rfl)) (hfrom _ (Or.inr rfl))

private theorem evalPerm_eq_of_layerValConstant {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    {π : Equiv.Perm (Fin G.r)} (hbell : G.bellmanOp v = v) (hv_nn : ∀ u, 0 ≤ v u)
    (hv_layer : ∀ u, G.LayerValConstant π v u)
    (hpos_reach : ∀ i : Fin G.r, 0 < v (G.randomVertex (π i)) → i ∈ G.permReach1 π) :
    G.evalPerm π = v := by
  have hsys := G.permActiveMatrix_isHalfAvgAbsorbing π
  have hA := hsys.absorbing
  have hv_zero_out : ∀ j : Fin G.r, j ∉ G.permReach1 π → v (G.randomVertex (π j)) = 0 :=
    fun j hj => by_contra fun hne =>
      hj (hpos_reach j (lt_of_le_of_ne (hv_nn _) (Ne.symm hne)))
  have hvu_w : ∀ w : Fin G.n,
      (∑ j : Fin G.r, (if G.permRank π w = j.val + 1 then (1 : ℚ) else 0) *
        v (G.randomVertex (π j))) +
      (if G.permRank π w = G.r + 1 then (1 : ℚ) else 0) = v w := fun w => by
    by_cases h0 : G.permRank π w = 0
    · simp [h0, (hv_layer w).rank_zero h0]
    · by_cases hlt : G.permRank π w - 1 < G.r
      · let j₀ : Fin G.r := ⟨G.permRank π w - 1, hlt⟩
        have hmid : G.permRank π w = j₀.val + 1 :=
          (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)).symm
        rw [Finset.sum_eq_single_of_mem j₀ (mem_univ _) fun j _ hj => by
          rw [ite_eq_right (fun h => hj (Fin.ext (by omega))), zero_mul],
          ite_eq_left hmid, one_mul, ite_eq_right (by omega), add_zero]
        exact ((hv_layer w).rank_mid j₀ hmid).symm
      · have htop : G.permRank π w = G.r + 1 := le_antisymm (G.permRank_le π w) (by omega)
        simp [htop, show ∀ j : Fin G.r, G.r ≠ j.val from fun j => Nat.ne_of_gt j.isLt,
          (hv_layer w).rank_top htop]
  have hmul_v : halfAvgMMatrixQ (G.permActiveMatrix π) *ᵥ (fun i => v (G.randomVertex (π i))) =
      fun i => (G.permActiveRhs π i : ℚ) := funext fun i => by
    rw [halfAvgMMatrixQ_mulVec_apply]
    by_cases hi : i ∈ G.permReach1 π
    · have hsum_eq : ∑ j, (G.permActiveMatrix π i j : ℚ) * v (G.randomVertex (π j)) =
          ∑ j, (G.permMatrix π i j : ℚ) * v (G.randomVertex (π j)) :=
        Finset.sum_congr rfl fun j _ => by
          by_cases hj : j ∈ G.permReach1 π <;> simp [permActiveMatrix, hi, hj, hv_zero_out j]
      have hbu := congrFun hbell (G.randomVertex (π i))
      simp only [bellmanOp, G.vtype_randomVertex (π i)] at hbu
      have hexp := G.sum_permMatrix_add_rhs_eq π i fun j => v (G.randomVertex (π j))
      rw [hvu_w, hvu_w] at hexp
      simp only [permActiveRhs, hi, ↓reduceIte, hsum_eq]
      linarith
    · simp [hv_zero_out i hi, permActiveMatrix, permActiveRhs, hi]
  have hmul_b : halfAvgMMatrixQ (G.permActiveMatrix π) *ᵥ G.permRandVal π =
      fun i => (G.permActiveRhs π i : ℚ) :=
    (mmatrix_bareiss_nopivot_bound hA hsys.rhs_nonneg hsys.rowSum_add_rhs_le).mulVec_sol
  have hrand_eq : G.permRandVal π = fun i => v (G.randomVertex (π i)) := by
    have h := congrArg ((halfAvgMMatrixQ (G.permActiveMatrix π))⁻¹ *ᵥ ·) (hmul_b.trans hmul_v.symm)
    simpa [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_ne_zero_rat)] using h
  funext u
  dsimp only [evalPerm]
  split_ifs with h0 hlt
  · exact ((hv_layer u).rank_zero h0).symm
  · rw [hrand_eq]
    exact ((hv_layer u).rank_mid ⟨G.permRank π u - 1, hlt⟩
      (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)).symm).symm
  · have := G.permRank_le π u
    exact ((hv_layer u).rank_top (by omega)).symm

private theorem lpFree_trapAugmented_complete_aux (G : SimpleStochasticGame) :
    ∃ π : Equiv.Perm (Fin G.r),
      G.IsMonotonePerm π ∧ G.NoMinZeroTrap π ∧ G.IsGameValue (G.evalPerm π) ∧
      ∀ i : Fin G.r, 0 < G.evalPerm π (G.randomVertex (π i)) →
        i.val + 1 < G.permRank π (G.avgLeft (G.randomVertex (π i))) ∨
        i.val + 1 < G.permRank π (G.avgRight (G.randomVertex (π i))) := by
  obtain ⟨v, σ, ρ, hsad⟩ := G.exists_gameValue
  have hbell := G.isGameValue_bellmanOp ⟨σ, ρ, hsad⟩
  have hmem := G.isGameValue_mem_Icc ⟨σ, ρ, hsad⟩
  -- Sort random vertices lexicographically by `(v, -levelDist)`.
  obtain ⟨π, hπ_mono⟩ := exists_monotone_perm fun j : Fin G.r =>
    toLex (v (G.randomVertex j), -(G.levelDist v σ (G.randomVertex j) : ℤ))
  have hπ_v : ∀ {i j : Fin G.r}, i ≤ j →
      v (G.randomVertex (π i)) ≤ v (G.randomVertex (π j)) := fun hij =>
    (Prod.Lex.le_iff.mp (hπ_mono hij)).elim le_of_lt fun h => le_of_eq h.1
  have hπ_tie : ∀ {i j : Fin G.r}, i ≤ j →
      v (G.randomVertex (π i)) = v (G.randomVertex (π j)) →
      G.levelDist v σ (G.randomVertex (π j)) ≤ G.levelDist v σ (G.randomVertex (π i)) :=
    fun hij heq => (Prod.Lex.le_iff.mp (hπ_mono hij)).elim (fun hlt => absurd heq (ne_of_lt hlt))
      fun h => by
        have h2 := h.2
        dsimp only [Function.comp_apply, ofLex_toLex] at h2
        omega
  have havg_escape := G.avg_escape_of_lex_perm hsad hπ_v hπ_tie
  have heval_eq : G.evalPerm π = v := G.evalPerm_eq_of_layerValConstant hbell
    (fun u => (hmem u).1) (G.gameValue_layerValConstant hsad hπ_v)
    (G.mem_permReach1_of_avg_escape hπ_v havg_escape)
  have havg_esc_eval := heval_eq ▸ havg_escape
  exact ⟨π, fun _ _ hij => heval_eq.symm ▸ hπ_v hij,
    noMinZeroTrapFor_of_avgEscape (G.permMaxStrategy_isAttrWitness π) havg_esc_eval,
    heval_eq ▸ ⟨σ, ρ, hsad⟩, havg_esc_eval⟩

end CompletenessHelpers

/-! ## Completeness, stopping specialization, and strategy-parametric theorem -/

/-- **Completeness of trap-augmented LP-free characterization**: every finite SSG (stopping or
non-stopping) admits a permutation `π` of its random vertices satisfying both `IsMonotonePerm G π`
and `NoMinZeroTrap G π`, with `IsGameValue G (evalPerm G π)`. -/
theorem lpFree_trapAugmented_complete (G : SimpleStochasticGame) :
    ∃ π : Equiv.Perm (Fin G.r),
      G.IsMonotonePerm π ∧ G.NoMinZeroTrap π ∧ G.IsGameValue (G.evalPerm π) := by
  obtain ⟨π, hm, hn, hv, _⟩ := G.lpFree_trapAugmented_complete_aux
  exact ⟨π, hm, hn, hv⟩

/-- **Trap-augmented LP-free exact characterization for general (non-stopping) SSGs**:
monotonicity plus `NoMinZeroTrap` is both sound and complete for computing the exact game value
without linear programming. -/
theorem lpFree_trapAugmented_sound_and_complete (G : SimpleStochasticGame) :
    (∀ π : Equiv.Perm (Fin G.r),
      G.IsMonotonePerm π → G.NoMinZeroTrap π → G.IsGameValue (G.evalPerm π)) ∧
    (∃ π : Equiv.Perm (Fin G.r),
      G.IsMonotonePerm π ∧ G.NoMinZeroTrap π ∧ G.IsGameValue (G.evalPerm π)) :=
  ⟨fun _ hmono hnotrap => G.lpFree_trapAugmented_sound hmono hnotrap,
    G.lpFree_trapAugmented_complete⟩

/-- On a stopping SSG, every permutation satisfies `NoMinZeroTrap` automatically. -/
theorem noMinZeroTrap_of_stopping {G : SimpleStochasticGame} (hstop : G.IsStopping)
    (π : Equiv.Perm (Fin G.r)) : G.NoMinZeroTrap π := by
  intro S hSne hSpos hSclosed
  classical
  have hmin_ex : ∀ u ∈ S, G.vtype u = .min → ∃ w ∈ G.adj u, w ∈ S := fun u huS htu => by
    simpa [htu] using hSclosed u huS
  let ρ' : Fin G.n → Fin G.n := fun u =>
    if h : u ∈ S ∧ G.vtype u = .min then Classical.choose (hmin_ex u h.1 h.2)
    else (G.adj u).head (G.adj_ne_nil u)
  have hρ' : G.IsMinStrategy ρ' := fun u _ => by
    dsimp only [ρ']
    split_ifs with h
    · exact (Classical.choose_spec (hmin_ex u h.1 h.2)).1
    · exact List.head_mem (G.adj_ne_nil u)
  refine hstop (G.permMaxStrategy π) ρ' (G.permMaxStrategy_isMax π) hρ' S
    { nonempty := hSne
      sink_free := fun u huS => ⟨fun ht0 => by simpa [ht0] using hSclosed u huS, (hSpos u huS).1⟩
      closed := fun u huS => ?_ }
  have hcl := hSclosed u huS
  cases htu : G.vtype u with
  | sink0 | sink1 => simp only [htu] at hcl
  | max | avg => simpa [htu] using hcl
  | min =>
    dsimp only [ρ']
    rw [dite_eq_left ⟨huS, htu⟩]
    exact (Classical.choose_spec (hmin_ex u huS htu)).2

/-- **Exact LP-free characterization on stopping SSGs** (Gimbert–Horn): on any stopping SSG,
a valuation `v : Fin G.n → ℚ` is the unique game value (equivalently, the unique Bellman fixed
point) if and only if `v = evalPerm G π` for some monotone permutation `π` (with no trap check
required). -/
theorem lpFree_exact_iff_stopping {G : SimpleStochasticGame} (hstop : G.IsStopping)
    (v : Fin G.n → ℚ) :
    (G.IsGameValue v ↔ G.bellmanOp v = v) ∧
    (G.IsGameValue v ↔ ∃ π : Equiv.Perm (Fin G.r), G.IsMonotonePerm π ∧ G.evalPerm π = v) := by
  refine ⟨⟨G.isGameValue_bellmanOp, fun hbell => ?_⟩,
    ⟨fun hv => ?_, fun ⟨π, hmono, h⟩ => h ▸ G.lpFree_trapAugmented_sound hmono
      (G.noMinZeroTrap_of_stopping hstop π)⟩⟩
  · obtain ⟨vstar, hvstar⟩ := G.exists_gameValue
    rwa [G.stopping_unique_value hstop hbell (G.isGameValue_bellmanOp hvstar)]
  · obtain ⟨π, hmono, _, hvπ⟩ := G.lpFree_trapAugmented_complete
    exact ⟨π, hmono, G.gameValue_unique hvπ hv⟩

/-- **Strategy-parametric completeness**: every finite SSG admits a monotone permutation `π`
whose valuation `evalPerm G π` is the exact game value and satisfies `NoMinZeroTrapFor G π σ`
simultaneously for every attractor witness `(σ, ord)` of `π`. -/
theorem exists_perm_complete_for_attrWitness (G : SimpleStochasticGame) :
    ∃ π : Equiv.Perm (Fin G.r),
      G.IsMonotonePerm π ∧ G.IsGameValue (G.evalPerm π) ∧
      ∀ σ ord, G.IsAttrWitness π σ ord → G.NoMinZeroTrapFor π σ := by
  obtain ⟨π, hmono, _, hval, havg_esc⟩ := G.lpFree_trapAugmented_complete_aux
  exact ⟨π, hmono, hval, fun _ _ hw => noMinZeroTrapFor_of_avgEscape hw havg_esc⟩

end SimpleStochasticGame

end Cslib.Algorithms.WordRAM.StochasticGame
