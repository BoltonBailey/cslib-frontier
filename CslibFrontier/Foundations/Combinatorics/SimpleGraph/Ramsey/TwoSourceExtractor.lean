/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Basic
public import CslibFrontier.Probability.Extractor.TwoSource
public import Mathlib.Combinatorics.SimpleGraph.Clique
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Ramsey Graphs from Two-Source Extractors

This module establishes the standard reduction from Boolean two-source extractors to bipartite and
undirected Ramsey graphs:

## Main definitions

* `SimpleGraph.ramseyGraphOfExt`: undirected simple graph
  induced by a symmetric Boolean function `ext : V → V → Bool`.

## Main results

* `SimpleGraph.ramsey_bipartite_of_twoSourceExtractor`: a
  `(k₁, k₂, ε)` two-source extractor with `ε < 1 / 2` avoids monochromatic rectangles of sizes
  at least `2 ^ k₁` by `2 ^ k₂`.
* `SimpleGraph.ramseyGraph_of_symm_twoSourceExtractor`: a
  symmetric `(k, k, ε)` two-source extractor produces a `K`-Ramsey graph
  (`CliqueFree K ∧ IndepSetFree K`) whenever `2 ^ k ≤ K` and `ε + 1 / K < 1 / 2`.
* `SimpleGraph.card_lt_ramseyNumber_of_symm_twoSourceExtractor`:
  diagonal Ramsey number lower bound `Fintype.card V < SimpleGraph.ramseyNumber K K` induced by a
  symmetric two-source extractor.
-/

public section

namespace SimpleGraph

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-- A constant Boolean distribution is at statistical distance `1 / 2` from uniform on `Bool`. -/
private theorem dist_pure_bool_uniform (b : Bool) :
    dist (PMF.pure b) (PMF.uniformOfFintype Bool) = 1 / 2 := by
  rw [PMF.dist_pure_left, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- Any `(k₁, k₂, ε)` two-source extractor with `ε < 1 / 2` has no monochromatic rectangle `A × B`
of sizes `2 ^ k₁ ≤ A.card` and `2 ^ k₂ ≤ B.card`. -/
theorem ramsey_bipartite_of_twoSourceExtractor {X Y : Type*} [Finite X] [Finite Y]
    {ext : X → Y → Bool} {k₁ k₂ ε : ℝ} (hε : ε < 1 / 2)
    (hext : IsTwoSourceExtractor ext k₁ k₂ ε)
    (A : Finset X) (B : Finset Y)
    (hA : (2 : ℝ) ^ k₁ ≤ (A.card : ℝ)) (hB : (2 : ℝ) ^ k₂ ≤ (B.card : ℝ)) (b : Bool) :
    ¬ ∀ x ∈ A, ∀ y ∈ B, ext x y = b := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  intro hmono
  have hA_ne : A.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hA))
  have hB_ne : B.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hB))
  let pA : PMF X := PMF.uniformOfFinset A hA_ne
  let pB : PMF Y := PMF.uniformOfFinset B hB_ne
  have hpA_ent : k₁ ≤ minEntropy pA := by
    rw [minEntropy_uniformOfFinset]
    exact (Real.le_logb_iff_rpow_le (by norm_num) (Nat.cast_pos.mpr hA_ne.card_pos)).mpr hA
  have hpB_ent : k₂ ≤ minEntropy pB := by
    rw [minEntropy_uniformOfFinset]
    exact (Real.le_logb_iff_rpow_le (by norm_num) (Nat.cast_pos.mpr hB_ne.card_pos)).mpr hB
  have hdist := hext pA pB hpA_ent hpB_ent
  have hconst : (pA.bind fun x => pB.map fun y => ext x y) = PMF.pure b := by
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure b) fun x hx => ?_).trans
      (PMF.bind_const _ _)
    refine (map_congr_on_support _ _ (fun _ => b) fun y hy => ?_).trans (PMF.map_const _ _)
    rw [mem_support_uniformOfFinset_iff] at hx hy
    exact hmono x hx y hy
  rw [hconst, dist_pure_bool_uniform] at hdist
  linarith

/-- Undirected `SimpleGraph` induced by a symmetric Boolean function `ext : V → V → Bool`:
distinct vertices `x ≠ y` are adjacent iff `ext x y = true`. -/
@[expose] def ramseyGraphOfExt {V : Type*} (ext : V → V → Bool)
    (hsymm : ∀ x y, ext x y = ext y x) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ext x y = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [hsymm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Any symmetric `(k, k, ε)` two-source extractor `ext : V → V → Bool` yields a `K`-Ramsey graph
(`CliqueFree K ∧ IndepSetFree K`) on `V` whenever `2 ^ k ≤ K` and `ε + 1 / K < 1 / 2`. -/
theorem ramseyGraph_of_symm_twoSourceExtractor {V : Type*} [Finite V]
    {ext : V → V → Bool} (hsymm : ∀ x y, ext x y = ext y x)
    {k ε : ℝ} {K : ℕ} (hK_ge : (2 : ℝ) ^ k ≤ (K : ℝ))
    (hε : ε + 1 / (K : ℝ) < 1 / 2)
    (hext : IsTwoSourceExtractor ext k k ε) :
    (ramseyGraphOfExt ext hsymm).CliqueFree K ∧ (ramseyGraphOfExt ext hsymm).IndepSetFree K := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hK_pos : 0 < K := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hK_ge)
  have hmono_false : ∀ (s : Finset V) (b : Bool), s.card = K →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ext x y = b) → False := by
    intro s b hcard hpair
    have hs_ne : s.Nonempty := Finset.card_pos.mp (hcard ▸ hK_pos)
    let pS : PMF V := PMF.uniformOfFinset s hs_ne
    have hpS_ent : k ≤ minEntropy pS := by
      rw [minEntropy_uniformOfFinset, hcard]
      exact (Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hK_pos)).mpr hK_ge
    have hdist := hext pS pS hpS_ent hpS_ent
    let Pout : PMF Bool := pS.bind fun x => pS.map fun y => ext x y
    have hnotb_le : (Pout (!b)).toReal ≤ 1 / (K : ℝ) := by
      have hcard_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
      have hPout_eq : (Pout (!b)).toReal =
          ∑ x ∈ s, ∑ y ∈ s,
            if ext x y = !b then ((K : ℝ)⁻¹ * (K : ℝ)⁻¹) else 0 := by
        dsimp only [Pout]
        rw [PMF.bind_apply_toReal]
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · refine Finset.sum_congr rfl fun x hx => ?_
          rw [PMF.map_apply_toReal, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ s)]
          · refine Finset.sum_congr rfl fun y hy => ?_
            have hpSx : (pS x).toReal = (K : ℝ)⁻¹ := by
              simp [pS, PMF.uniformOfFinset_apply, hx, hcard]
            have hpSy : (pS y).toReal = (K : ℝ)⁻¹ := by
              simp [pS, PMF.uniformOfFinset_apply, hy, hcard]
            by_cases he : ext x y = (!b)
            · simp [he, hpSx, hpSy]
            · simp [he, Ne.symm he]
          · intro y _ hy
            have hpSy0 : (pS y).toReal = 0 := by simp [pS, PMF.uniformOfFinset_apply, hy]
            simp [hpSy0]
        · intro x _ hx
          simp [pS, PMF.uniformOfFinset_apply, hx]
      rw [hPout_eq]
      calc ∑ x ∈ s, ∑ y ∈ s, (if ext x y = !b then (K : ℝ)⁻¹ * (K : ℝ)⁻¹ else 0)
          ≤ ∑ x ∈ s, ((K : ℝ)⁻¹ * (K : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [Finset.sum_eq_single x]
            · split_ifs
              · exact le_rfl
              · positivity
            · intro y hy hne
              have hval : ext x y = b := hpair x hx y hy (Ne.symm hne)
              have hnot : ext x y ≠ !b := by rw [hval]; cases b <;> decide
              simp [hnot]
            · intro h; exact (h hx).elim
        _ = (K : ℝ) * ((K : ℝ)⁻¹ * (K : ℝ)⁻¹) := by
            simp [Finset.sum_const, nsmul_eq_mul, hcard]
        _ = 1 / (K : ℝ) := by field_simp
    have hdist_lb : 1 / 2 - (Pout (!b)).toReal ≤ dist Pout (PMF.uniformOfFintype Bool) := by
      rw [PMF.dist_uniformOfFintype_bool]
      have hsum : (Pout true).toReal + (Pout false).toReal = 1 := by
        simpa [Fintype.sum_bool] using sum_toReal Pout
      cases b <;> simp only [Bool.not_true, Bool.not_false] <;>
        cases abs_cases ((Pout true).toReal - 1 / 2) <;> linarith
    linarith
  constructor
  · intro s hs
    exact hmono_false s true hs.card_eq fun x hx y hy hne => (hs.isClique hx hy hne).2
  · intro s hs
    refine hmono_false s false hs.card_eq fun x hx y hy hne => ?_
    have hnot : ¬ (x ≠ y ∧ ext x y = true) := hs.isIndepSet hx hy hne
    cases hval : ext x y
    · rfl
    · exact (hnot ⟨hne, hval⟩).elim

/-- Diagonal Ramsey number lower bound `Fintype.card V < SimpleGraph.ramseyNumber K K` derived
from a symmetric two-source extractor. -/
theorem card_lt_ramseyNumber_of_symm_twoSourceExtractor {V : Type*} [Fintype V]
    {ext : V → V → Bool} (hsymm : ∀ x y, ext x y = ext y x)
    {k ε : ℝ} {K : ℕ} (hK_ge : (2 : ℝ) ^ k ≤ (K : ℝ))
    (hε : ε + 1 / (K : ℝ) < 1 / 2)
    (hext : IsTwoSourceExtractor ext k k ε) :
    Fintype.card V < SimpleGraph.ramseyNumber K K :=
  SimpleGraph.card_lt_ramseyNumber_iff.mpr
    ⟨ramseyGraphOfExt ext hsymm,
      ramseyGraph_of_symm_twoSourceExtractor hsymm hK_ge hε hext⟩

end SimpleGraph
