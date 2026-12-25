/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Density
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
import CslibFrontier.Foundations.Combinatorics.SmallSubsets

/-!
# Nested vertex-subsampling and exterior-edge layer expectation

This module defines `layerExpect`, which threads an arbitrary approximator state `a : α` through
`d` nested layers of Bernoulli(`q`) vertex subsampling `U_d ⊆ ... ⊆ U_0` and Bernoulli(`p`)
exterior-edge sampling `G_step ⊆ cliqueEdges U \ cliqueEdges U'`, and proves its exact algebraic
laws and marginal identities for the bottom-up constant-depth circuit approximation of `k`-clique
[Rossman2008].

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.layerExpect`: `d`-layer nested vertex-subsampling and
  exterior-edge expectation threading an arbitrary state transition `step`.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.layerExpect_const`, `layerExpect_add`,
  `layerExpect_mul_const`, `layerExpect_le`, `layerExpect_abs_sub_le`: linearity, monotonicity,
  and triangle inequality for `layerExpect`.
* `Cslib.Circuits.Boolean.RossmanClique.layerExpect_unplanted`: integrating interior edges
  `G_in ⊆ cliqueEdges U_d` collapses the `d`-layer expectation to a single `bernExpect` on
  `cliqueEdges U`.
* `Cslib.Circuits.Boolean.RossmanClique.layerExpect_planted`: integrating `G_in` and summing over
  `k`-subsets `X ⊆ U_d` scales the ambient sum on `U` by `(q ^ k) ^ d`.
* `Cslib.Circuits.Boolean.RossmanClique.layerExpect_vertexOnly`: functions depending solely on
  `U_d` average under `bernExpect U (q ^ d)`.

## Implementation notes

`layerExpect` is parameterized by an arbitrary state type `α` and transition function `step` so
that all marginal identities hold independently of the circuit approximation state representation.
Factorizing edge expectations over `(cliqueEdges U \ cliqueEdges U') ∪ cliqueEdges U'` via
`bernExpect_cliqueEdges_sdiff_union` is shared with the one-step unplanted collapse in
`Approximation.MultiStep`.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset

section LayerExpect

variable {n : ℕ} {α : Type*}
  (step : Finset (Fin n) → Finset (Fin n) → Finset (Edge n) → Finset (Edge n) → α → α)

/-- `d`-layer nested vertex-subsampling and exterior-edge expectation threading an arbitrary
approximator state `a : α` through `step U U' G_ext G_step a`. -/
@[expose] def layerExpect :
    ℕ → ℝ → ℝ → Finset (Fin n) → Finset (Edge n) → α →
      (Finset (Fin n) → Finset (Edge n) → α → ℝ) → ℝ
  | 0, _, _, U, G_ext, a, f => f U G_ext a
  | d + 1, p, q, U, G_ext, a, f =>
    bernExpect U q fun U' =>
      bernExpect (cliqueEdges U \ cliqueEdges U') p fun G_step =>
        layerExpect d p q U' (G_ext ∪ G_step) (step U U' G_ext G_step a) f

theorem layerExpect_const (d : ℕ) (p q c : ℝ) (U : Finset (Fin n)) (G_ext : Finset (Edge n))
    (a : α) :
    layerExpect step d p q U G_ext a (fun _ _ _ => c) = c := by
  induction d generalizing U G_ext a with
  | zero => rfl
  | succ d ih =>
    simp only [layerExpect, ih, bernExpect_const]

theorem layerExpect_add (d : ℕ) (p q : ℝ) (U : Finset (Fin n)) (G_ext : Finset (Edge n)) (a : α)
    (f g : Finset (Fin n) → Finset (Edge n) → α → ℝ) :
    layerExpect step d p q U G_ext a (fun U' G' a' => f U' G' a' + g U' G' a') =
      layerExpect step d p q U G_ext a f + layerExpect step d p q U G_ext a g := by
  induction d generalizing U G_ext a with
  | zero => rfl
  | succ d ih =>
    simp only [layerExpect, ih, bernExpect_add]

theorem layerExpect_mul_const (d : ℕ) (p q c : ℝ) (U : Finset (Fin n)) (G_ext : Finset (Edge n))
    (a : α) (f : Finset (Fin n) → Finset (Edge n) → α → ℝ) :
    layerExpect step d p q U G_ext a (fun U' G' a' => c * f U' G' a') =
      c * layerExpect step d p q U G_ext a f := by
  induction d generalizing U G_ext a with
  | zero => rfl
  | succ d ih =>
    simp only [layerExpect, ih, bernExpect_mul_const]

theorem layerExpect_le (d : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {a : α}
    {f g : Finset (Fin n) → Finset (Edge n) → α → ℝ}
    (h : ∀ U' G' a', f U' G' a' ≤ g U' G' a') :
    layerExpect step d p q U G_ext a f ≤ layerExpect step d p q U G_ext a g := by
  induction d generalizing U G_ext a with
  | zero => exact h U G_ext a
  | succ d ih =>
    exact bernExpect_le_bernExpect hq0 hq1 fun _ _ => bernExpect_le_bernExpect hp0 hp1 fun _ _ => ih

theorem layerExpect_abs_sub_le (d : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (U : Finset (Fin n)) (G_ext : Finset (Edge n)) (a : α)
    (f g : Finset (Fin n) → Finset (Edge n) → α → ℝ) :
    |layerExpect step d p q U G_ext a f - layerExpect step d p q U G_ext a g| ≤
      layerExpect step d p q U G_ext a (fun U' G' a' => |f U' G' a' - g U' G' a'|) := by
  have hside : ∀ u v : Finset (Fin n) → Finset (Edge n) → α → ℝ,
      (∀ U' G' a', u U' G' a' ≤ v U' G' a' + |f U' G' a' - g U' G' a'|) →
      layerExpect step d p q U G_ext a u - layerExpect step d p q U G_ext a v ≤
        layerExpect step d p q U G_ext a (fun U' G' a' => |f U' G' a' - g U' G' a'|) :=
    fun u v h => by
    have h1 := layerExpect_le step d hp0 hp1 hq0 hq1 (U := U) (G_ext := G_ext) (a := a) h
    rw [layerExpect_add] at h1
    linarith
  exact abs_le.mpr
    ⟨by linarith [hside g f fun U' G' a' => by linarith [neg_abs_le (f U' G' a' - g U' G' a')]],
      hside f g fun U' G' a' => by linarith [le_abs_self (f U' G' a' - g U' G' a')]⟩

/-- Factorizing `bernExpect` over the disjoint partition
`(cliqueEdges U \ cliqueEdges U') ∪ cliqueEdges U'`. -/
theorem bernExpect_cliqueEdges_sdiff_union {U U' : Finset (Fin n)} (hU' : U' ⊆ U)
    (p : ℝ) (f : Finset (Edge n) → ℝ) :
    bernExpect (cliqueEdges U \ cliqueEdges U') p (fun G_step =>
      bernExpect (cliqueEdges U') p (fun G_in => f (G_step ∪ G_in))) =
      bernExpect (cliqueEdges U) p f := by
  conv_rhs => rw [← sdiff_union_of_subset (cliqueEdges_mono hU')]
  exact (bernExpect_union_of_disjoint disjoint_sdiff_self_left p f).symm

/-- Exact unplanted marginal identity: integrating `G_in ⊆ cliqueEdges U_d` recovers
`bernExpect (cliqueEdges U) p` on `G_ext ∪ G_in`. -/
theorem layerExpect_unplanted (d : ℕ) (p q : ℝ) (U : Finset (Fin n)) (G_ext : Finset (Edge n))
    (a : α) (g : Finset (Edge n) → ℝ) :
    layerExpect step d p q U G_ext a
        (fun U' G' _ => bernExpect (cliqueEdges U') p fun G_in => g (G' ∪ G_in)) =
      bernExpect (cliqueEdges U) p fun G_in => g (G_ext ∪ G_in) := by
  induction d generalizing U G_ext a with
  | zero => rfl
  | succ d ih =>
    simp only [layerExpect, ih]
    rw [bernExpect_congr fun U' hU' =>
      (bernExpect_congr fun G_step _ => bernExpect_congr fun G_in _ => by rw [union_assoc]).trans
        (bernExpect_cliqueEdges_sdiff_union hU' p fun G => g (G_ext ∪ G)), bernExpect_const]

/-- Exact planted marginal identity: integrating `G_in` and summing over `X ∈ U_d.powersetCard k`
scales the ambient sum on `U` by `(q ^ k) ^ d`. -/
theorem layerExpect_planted (d k : ℕ) (p q : ℝ) (U : Finset (Fin n)) (G_ext : Finset (Edge n))
    (a : α) (h : Finset (Edge n) → Finset (Fin n) → ℝ) :
    layerExpect step d p q U G_ext a (fun U' G' _ =>
        bernExpect (cliqueEdges U') p fun G_in =>
          ∑ X ∈ U'.powersetCard k, h (G' ∪ G_in) X) =
      (q ^ k) ^ d * bernExpect (cliqueEdges U) p (fun G_in =>
        ∑ X ∈ U.powersetCard k, h (G_ext ∪ G_in) X) := by
  induction d generalizing U G_ext a with
  | zero => simp [layerExpect]
  | succ d ih =>
    simp only [layerExpect, ih, bernExpect_mul_const]
    rw [pow_succ, mul_assoc]
    refine congrArg ((q ^ k) ^ d * ·) ?_
    have hstep : ∀ U' ⊆ U,
        bernExpect (cliqueEdges U \ cliqueEdges U') p (fun G_step =>
          bernExpect (cliqueEdges U') p fun G_in =>
            ∑ X ∈ U'.powersetCard k, h (G_ext ∪ G_step ∪ G_in) X) =
        ∑ X ∈ U.powersetCard k,
          if X ⊆ U' then bernExpect (cliqueEdges U) p fun G_in => h (G_ext ∪ G_in) X else 0 := by
      intro U' hU'
      rw [bernExpect_congr (g := fun G_step => bernExpect (cliqueEdges U') p fun G_in =>
            ∑ X ∈ U.powersetCard k, if X ⊆ U' then h (G_ext ∪ (G_step ∪ G_in)) X else 0)
          fun _ _ => bernExpect_congr fun _ _ => by
            simp only [← powersetCard_filter_subset_eq_powersetCard hU', sum_filter, union_assoc],
        bernExpect_cliqueEdges_sdiff_union hU' p (fun G =>
          ∑ X ∈ U.powersetCard k, if X ⊆ U' then h (G_ext ∪ G) X else 0), bernExpect_sum]
      exact sum_congr rfl fun _ _ => by split_ifs <;> simp [bernExpect_const]
    rw [bernExpect_congr hstep, bernExpect_sum, bernExpect_sum, mul_sum]
    exact sum_congr rfl fun X hX => by
      obtain ⟨hXU, hXk⟩ := mem_powersetCard.mp hX
      rw [bernExpect_mul_ind_subset hXU, hXk, bernExpect_const]

/-- Exact vertex-set-only marginal identity: functions depending solely on `U_d` average under
`bernExpect U (q ^ d)`. -/
theorem layerExpect_vertexOnly (d : ℕ) (p q : ℝ) (U : Finset (Fin n)) (G_ext : Finset (Edge n))
    (a : α) (φ : Finset (Fin n) → ℝ) :
    layerExpect step d p q U G_ext a (fun U' _ _ => φ U') = bernExpect U (q ^ d) φ := by
  induction d generalizing U G_ext a with
  | zero =>
    simp only [layerExpect, pow_zero]
    classical
    induction U using Finset.induction generalizing φ with
    | empty => simp
    | insert u s hu ih => simp [bernExpect_insert hu, ih (fun G => φ (insert u G))]
  | succ d ih => simp only [layerExpect, ih, bernExpect_const, bernExpect_comp, pow_succ']

end LayerExpect

end Cslib.Circuits.Boolean.RossmanClique
