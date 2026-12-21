/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.Cheeger
import Mathlib.Tactic.Positivity

/-!
# Algebraic Alon–Boppana Bound on `Cslib.RotationMap`

Following A. Nilli (*On the second eigenvalue of a graph*, 1991) and N. Alon (*Eigenvalues and
expanders*, 1986) (cf. [Hoory, Linial, and Wigderson, Section 5][HooryLinialWigderson2006]), this
module proves the algebraic Alon–Boppana spectral lower bound on arbitrary `d`-regular multigraphs
`G : RotationMap V D` (`d = |D| ≥ 2`, allowing parallel edges and self-loops):

1. Whenever two edges `(u₀, w₀)` and `(u₁, w₁)` have radius-`k` balls at graph distance at least
   `2` (`EdgeBallSeparated`), the geometric radial test function `w_i = (d - 1)^{-i/2}` yields
   `2 √(d - 1) - (2 √(d - 1) - 1) / (k + 1) ≤ d * G.secondEigenvalue`
   (`alonBoppana_secondEigenvalue_ge`).
2. A radius-1 star specialization yields `1 ≤ |D| * G.spectralExpansion ^ 2` once
   `|D| ^ 3 < |V|` (`one_le_card_mul_spectralExpansion_sq`).

## Main definitions

* `Cslib.RotationMap.ReachableIn`: graph reachability within at most `r` edges in a `RotationMap`.
* `Cslib.RotationMap.EdgeBallSeparated`: two edges whose radius-`k` balls lie at distance `≥ 2`.

## Main results

* `Cslib.RotationMap.alonBoppana_secondEigenvalue_ge`: Nilli's (1991) algebraic Alon–Boppana
  lower bound on arbitrary regular multigraphs.
* `Cslib.RotationMap.one_le_card_mul_spectralExpansion_sq`: unconditional `1 ≤ |D| * λ(G) ^ 2`
  for `|D| ≥ 2` and `|V| > |D| ^ 3`.

## References

* N. Alon, *Eigenvalues and expanders*, Combinatorica 6(2):83–96 (1986)
* [S. Hoory, N. Linial, and A. Wigderson, *Expander graphs and their applications*,
  Section 5][HooryLinialWigderson2006]
* A. Nilli, *On the second eigenvalue of a graph*, Discrete Mathematics 91(2):207–210 (1991)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators

/-- `G.ReachableIn r u v` holds when `v` is reachable from `u` by a walk of at most `r` edges in
the regular multigraph `G`. -/
@[expose] def ReachableIn {V D : Type*} (G : RotationMap V D) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | r + 1, u, v => G.ReachableIn r u v ∨ ∃ w i, G.ReachableIn r u w ∧ G.neighbor w i = v

/-- Zero-step reachability is vertex equality. -/
@[simp]
theorem reachableIn_zero {V D : Type*} (G : RotationMap V D) (u v : V) :
    G.ReachableIn 0 u v ↔ u = v :=
  Iff.rfl

/-- One-step expansion of `ReachableIn`. -/
@[simp]
theorem reachableIn_succ {V D : Type*} (G : RotationMap V D) (r : ℕ) (u v : V) :
    G.ReachableIn (r + 1) u v ↔
      G.ReachableIn r u v ∨ ∃ w i, G.ReachableIn r u w ∧ G.neighbor w i = v :=
  Iff.rfl

/-- Two edges `(u₀, w₀)` and `(u₁, w₁)` have radius-`k` balls at graph distance at least `2`:
no vertex reachable from `{u₀, w₀}` in at most `k + 1` steps is reachable from `{u₁, w₁}` in at
most `k` steps. -/
@[expose] def EdgeBallSeparated {V D : Type*} (G : RotationMap V D)
    (u₀ w₀ u₁ w₁ : V) (k : ℕ) : Prop :=
  ∀ v : V,
    (G.ReachableIn (k + 1) u₀ v ∨ G.ReachableIn (k + 1) w₀ v) →
    ¬ (G.ReachableIn k u₁ v ∨ G.ReachableIn k w₁ v)

private noncomputable def ballFinset {V D : Type*} [Fintype V] (G : RotationMap V D)
    (S : Finset V) (r : ℕ) : Finset V := by
  classical
  exact univ.filter fun v => ∃ s ∈ S, G.ReachableIn r s v

private theorem mem_ballFinset {V D : Type*} [Fintype V] (G : RotationMap V D)
    (S : Finset V) (r : ℕ) (v : V) :
    v ∈ ballFinset G S r ↔ ∃ s ∈ S, G.ReachableIn r s v := by
  classical
  simp only [ballFinset, mem_filter, mem_univ, true_and]

private theorem ballFinset_zero {V D : Type*} [Fintype V] (G : RotationMap V D) (S : Finset V) :
    ballFinset G S 0 = S := by
  ext v
  simp only [mem_ballFinset, reachableIn_zero, exists_eq_right]

private theorem ballFinset_mono {V D : Type*} [Fintype V] (G : RotationMap V D)
    (S : Finset V) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    ballFinset G S r₁ ⊆ ballFinset G S r₂ :=
  monotone_nat_of_le_succ (fun r v hv => by
    obtain ⟨s, hs, hr⟩ := (mem_ballFinset G S r v).mp hv
    exact (mem_ballFinset G S (r + 1) v).mpr ⟨s, hs, Or.inl hr⟩) h

private theorem neighbor_mem_ballFinset_succ {V D : Type*} [Fintype V] (G : RotationMap V D)
    (S : Finset V) {r : ℕ} {v : V} (hv : v ∈ ballFinset G S r) (i : D) :
    G.neighbor v i ∈ ballFinset G S (r + 1) := by
  obtain ⟨s, hs, hreach⟩ := (mem_ballFinset G S r v).mp hv
  exact (mem_ballFinset G S (r + 1) _).mpr ⟨s, hs, Or.inr ⟨v, i, hreach, rfl⟩⟩

private noncomputable def layerFinset {V D : Type*} [Fintype V] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) : ℕ → Finset V
  | 0 => ballFinset G S 0
  | j + 1 => ballFinset G S (j + 1) \ ballFinset G S j

private theorem layerFinset_subset_ball {V D : Type*} [Fintype V] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) : ∀ j, layerFinset G S j ⊆ ballFinset G S j
  | 0 => Subset.rfl
  | _ + 1 => sdiff_subset

private theorem layerFinset_disjoint {V D : Type*} [Fintype V] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (layerFinset G S j₁) (layerFinset G S j₂) := by
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  obtain ⟨j₂', rfl⟩ : ∃ m, j₂ = m + 1 := ⟨j₂ - 1, by omega⟩
  exact Finset.disjoint_left.mpr fun v hv₁ hv₂ =>
    (mem_sdiff.mp hv₂).right (ballFinset_mono G S (by omega) (layerFinset_subset_ball G S j₁ hv₁))

private theorem biUnion_layerFinset {V D : Type*} [Fintype V] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) :
    ∀ k : ℕ, (range (k + 1)).biUnion (layerFinset G S) = ballFinset G S k
  | 0 => by rw [Nat.zero_add, range_one, Finset.singleton_biUnion]; rfl
  | k + 1 => by
    rw [range_add_one, biUnion_insert, biUnion_layerFinset G S k, layerFinset]
    exact sdiff_union_of_subset (ballFinset_mono G S (Nat.le_succ k))

private theorem exists_neighbor_in_prev_layer {V D : Type*} [Fintype V] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) {j : ℕ} {v : V} (hv : v ∈ layerFinset G S (j + 1)) :
    ∃ i : D, G.neighbor v i ∈ layerFinset G S j := by
  obtain ⟨hv_in, hv_not⟩ := mem_sdiff.mp hv
  obtain ⟨s, hs, hprev | ⟨w, i₀, hw, rfl⟩⟩ := (mem_ballFinset G S (j + 1) v).mp hv_in
  · exact (hv_not ((mem_ballFinset G S j v).mpr ⟨s, hs, hprev⟩)).elim
  · refine ⟨(G.rot (w, i₀)).snd, ?_⟩
    rw [G.neighbor_neighbor_rot]
    have hw_in : w ∈ ballFinset G S j := (mem_ballFinset G S j w).mpr ⟨s, hs, hw⟩
    cases j with
    | zero => exact hw_in
    | succ j' =>
      exact mem_sdiff.mpr ⟨hw_in, fun hp => hv_not (neighbor_mem_ballFinset_succ G S hp i₀)⟩

private theorem card_interedges_layer_le {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) (j : ℕ)
    (hS : j = 0 → ∀ v ∈ S, ∃ i : D, G.neighbor v i ∈ S)
    {T : Finset V} (hT : Disjoint T (ballFinset G S j)) :
    #(G.interedges (layerFinset G S j) T) ≤ (Fintype.card D - 1) * #(layerFinset G S j) := by
  classical
  rw [interedges, card_filter, sum_product]
  simp_rw [← card_filter]
  refine (sum_le_card_nsmul _ _ (Fintype.card D - 1) fun v hv => ?_).trans_eq (mul_comm _ _)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : D, G.neighbor v i₀ ∈ ballFinset G S j := by
    cases j with
    | zero =>
      rw [layerFinset, ballFinset_zero] at hv
      obtain ⟨i₀, hi₀⟩ := hS rfl v hv
      exact ⟨i₀, by rwa [ballFinset_zero]⟩
    | succ j' =>
      obtain ⟨i₀, hi₀⟩ := exists_neighbor_in_prev_layer G S hv
      exact ⟨i₀, ballFinset_mono G S (Nat.le_succ j') (layerFinset_subset_ball G S j' hi₀)⟩
  have hsub : (univ.filter fun i : D => G.neighbor v i ∈ T) ⊆ univ.erase i₀ := fun i hi =>
    mem_erase.mpr ⟨fun heq => Finset.disjoint_left.mp hT (mem_filter.mp hi).right (heq ▸ hi₀),
      mem_univ i⟩
  exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ i₀), card_univ])

private theorem card_layer_succ_le_interedges {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) (j : ℕ) :
    #(layerFinset G S (j + 1)) ≤
      #(G.interedges (layerFinset G S (j + 1)) (layerFinset G S j)) := by
  refine Finset.card_le_card_of_surjOn Prod.fst fun v hv => ?_
  obtain ⟨i, hi⟩ := exists_neighbor_in_prev_layer G S hv
  exact ⟨(v, i), mem_interedges.mpr ⟨hv, hi⟩, rfl⟩

private theorem card_layer_succ_le_mul {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) (j : ℕ)
    (hS : j = 0 → ∀ v ∈ S, ∃ i : D, G.neighbor v i ∈ S) :
    #(layerFinset G S (j + 1)) ≤ (Fintype.card D - 1) * #(layerFinset G S j) :=
  ((card_layer_succ_le_interedges G S j).trans_eq (G.card_interedges_comm _ _)).trans <|
    card_interedges_layer_le G S j hS (Finset.disjoint_left.mpr fun _ hv => (mem_sdiff.mp hv).right)

private noncomputable def radialTest {V D : Type*} [Fintype V] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) (k : ℕ) (w : ℕ → ℝ) (v : V) : ℝ :=
  ∑ j ∈ range (k + 1), if v ∈ layerFinset G S j then w j else 0

private theorem radialTest_eq_on_layer {V D : Type*} [Fintype V] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) {k j : ℕ} (hj : j ≤ k) (w : ℕ → ℝ)
    {v : V} (hv : v ∈ layerFinset G S j) :
    radialTest G S k w v = w j := by
  rw [radialTest, sum_eq_single j]
  · exact ite_eq_left hv
  · intro j' _ hne
    exact ite_eq_right (Finset.disjoint_left.mp (layerFinset_disjoint G S hne.symm) hv)
  · exact fun hnot => (hnot (mem_range.mpr (Nat.lt_succ_of_le hj))).elim

private theorem radialTest_eq_zero_out {V D : Type*} [Fintype V] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) (k : ℕ) (w : ℕ → ℝ)
    {v : V} (hv : v ∉ ballFinset G S k) :
    radialTest G S k w v = 0 :=
  sum_eq_zero fun j hj => ite_eq_right fun hmem =>
    hv (ballFinset_mono G S (Nat.lt_succ_iff.mp (mem_range.mp hj))
      (layerFinset_subset_ball G S j hmem))

private theorem radialTest_sum_sq {V D : Type*} [Fintype V] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) (k : ℕ) (w : ℕ → ℝ) :
    ∑ v : V, radialTest G S k w v ^ 2 =
      ∑ j ∈ range (k + 1), (#(layerFinset G S j) : ℝ) * w j ^ 2 := by
  classical
  rw [← sum_subset (subset_univ (ballFinset G S k)) fun v _ hv => by
      rw [radialTest_eq_zero_out G S k w hv, zero_pow two_ne_zero],
    ← biUnion_layerFinset G S k, sum_biUnion fun _ _ _ _ hne => layerFinset_disjoint G S hne]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_congr rfl fun v hv => by
      rw [radialTest_eq_on_layer G S (Nat.lt_succ_iff.mp (mem_range.mp hj)) w hv],
    sum_const, nsmul_eq_mul]

private theorem dirichlet_eq_two_mul_sub {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (g : V → ℝ) :
    ∑ p : V × D, (g p.fst - g (G.neighbor p.fst p.snd)) ^ 2 =
      2 * ((Fintype.card D : ℝ) * (∑ v : V, g v ^ 2) -
        ∑ v : V, ∑ i : D, g v * g (G.neighbor v i)) := by
  have hrot : ∑ v, ∑ i, g (G.neighbor v i) ^ 2 = (Fintype.card D : ℝ) * ∑ v, g v ^ 2 := by
    rw [← Fintype.sum_prod_type',
      show ∑ p : V × D, g (G.neighbor p.fst p.snd) ^ 2 = ∑ p : V × D, g p.fst ^ 2 from
        Fintype.sum_bijective G.rot G.rot_involutive.bijective _ _ fun _ => rfl,
      Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [Fintype.sum_prod_type]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul, hrot]
  ring

/-- Dirichlet upper bound for a radial test function `radialTest G S k w` in terms of inter-layer
edge counts. -/
private theorem radialTest_dirichlet_le {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) (k : ℕ) (w : ℕ → ℝ) :
    let g : V → ℝ := radialTest G S k w
    ∑ p : V × D, (g p.fst - g (G.neighbor p.fst p.snd)) ^ 2 ≤
      2 * (∑ j ∈ range k,
        (#(G.interedges (layerFinset G S j) (layerFinset G S (j + 1))) : ℝ) *
          (w j - w (j + 1)) ^ 2) +
      2 * ((#(G.interedges (layerFinset G S k) (ballFinset G S k)ᶜ) : ℝ) * w k ^ 2) := by
  classical
  intro g
  let L (j : ℕ) : Finset V := if j ≤ k then layerFinset G S j else (ballFinset G S k)ᶜ
  let w' (j : ℕ) : ℝ := if j ≤ k then w j else 0
  let term (j : ℕ) (p : V × D) : ℝ :=
    if p ∈ G.interedges (L j) (L (j + 1)) then (w' j - w' (j + 1)) ^ 2 else 0
  let half (p : V × D) : ℝ := ∑ j ∈ range (k + 1), term j p
  have hterm_nn (j : ℕ) (p : V × D) : 0 ≤ term j p := by
    dsimp only [term]
    split_ifs <;> first | exact sq_nonneg _ | exact le_rfl
  have hnn (p : V × D) : 0 ≤ half p := sum_nonneg fun j _ => hterm_nn j p
  have hmem (v : V) : ∃ j ≤ k + 1, v ∈ L j ∧ g v = w' j := by
    by_cases hv : v ∈ ballFinset G S k
    · obtain ⟨a, ha, hva⟩ := mem_biUnion.mp ((biUnion_layerFinset G S k).symm ▸ hv)
      have hak : a ≤ k := Nat.lt_succ_iff.mp (mem_range.mp ha)
      exact ⟨a, by omega, by simpa only [L, hak, ↓reduceIte] using hva,
        (radialTest_eq_on_layer G S hak w hva).trans (ite_eq_left hak).symm⟩
    · exact ⟨k + 1, le_rfl, by simp [L, hv],
        (radialTest_eq_zero_out G S k w hv).trans (ite_eq_right (by omega : ¬ k + 1 ≤ k)).symm⟩
  have hinc {q : V × D} {a b : ℕ} (hb : b ≤ k + 1) (hab : a < b) (hua : q.fst ∈ L a)
      (hvb : G.neighbor q.fst q.snd ∈ L b) : (w' a - w' b) ^ 2 ≤ half q := by
    have hv_ball := neighbor_mem_ballFinset_succ G S
      (layerFinset_subset_ball G S a ((show L a = _ from ite_eq_left (by omega)) ▸ hua)) q.snd
    have hba : b = a + 1 := by
      obtain ⟨b', rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
      by_contra hne
      have hm := ballFinset_mono G S (by omega : a + 1 ≤ b') hv_ball
      by_cases hbk : b' + 1 ≤ k
      · exact (mem_sdiff.mp ((show L (b' + 1) = _ from ite_eq_left hbk) ▸ hvb)).right hm
      · exact mem_compl.mp ((show L (b' + 1) = _ from ite_eq_right hbk) ▸ hvb)
          ((show k = b' by omega).symm ▸ hm)
    subst hba
    exact (show term a q = _ from ite_eq_left (mem_interedges.mpr ⟨hua, hvb⟩)).symm.trans_le
      (single_le_sum (f := fun j => term j q) (fun j _ => hterm_nn j q) (mem_range.mpr (by omega)))
  refine (sum_le_sum (g := fun p => half p + half (G.rot p)) fun p _ => ?_).trans_eq ?_
  · obtain ⟨a, ha, hua, hga⟩ := hmem p.fst
    obtain ⟨b, hb, hvb, hgb⟩ := hmem (G.neighbor p.fst p.snd)
    rw [hga, hgb]
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact (hinc hb hlt hua hvb).trans (le_add_of_nonneg_right (hnn _))
    · rw [sub_self, zero_pow two_ne_zero]
      exact add_nonneg (hnn _) (hnn _)
    · rw [sub_sq_comm]
      exact (hinc (q := G.rot p) ha hgt hvb
        ((show G.neighbor (G.rot p).fst (G.rot p).snd = p.fst from
          congrArg Prod.fst (G.rot_rot p)).symm ▸ hua)).trans (le_add_of_nonneg_left (hnn _))
  · rw [sum_add_distrib,
      Fintype.sum_bijective G.rot G.rot_involutive.bijective (fun p => half (G.rot p)) half
        fun _ => rfl,
      ← two_mul, show ∑ p, half p = ∑ j ∈ range (k + 1), ∑ p, term j p from sum_comm]
    simp only [term, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
      filter_mem_eq_inter, univ_inter, sum_range_succ, mul_add]
    refine congrArg₂ (· + ·) (congrArg (2 * ·) (sum_congr rfl fun j hj => by
      simp only [L, w', (mem_range.mp hj).le, Nat.succ_le_of_lt (mem_range.mp hj), ↓reduceIte])) ?_
    simp only [L, w', le_rfl, Nat.not_succ_le_self, ↓reduceIte, sub_zero]

/-- Single-ball Nilli (1991) quadratic-form lower bound on a regular multigraph. -/
private theorem single_ball_quad_ge {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (G : RotationMap V D) (hd : 2 ≤ Fintype.card D) (k : ℕ)
    (S : Finset V) (hS : ∀ v ∈ S, ∃ i : D, G.neighbor v i ∈ S) :
    let q : ℝ := (Fintype.card D : ℝ) - 1
    let w : ℕ → ℝ := fun j => (Real.sqrt q)⁻¹ ^ j
    let g : V → ℝ := radialTest G S k w
    (2 * Real.sqrt q - (2 * Real.sqrt q - 1) / ((k : ℝ) + 1)) * (∑ v : V, g v ^ 2) ≤
      ∑ v : V, ∑ i : D, g v * g (G.neighbor v i) := by
  classical
  intro q w g
  have hq1 : (1 : ℝ) ≤ q := by linarith [show (2 : ℝ) ≤ Fintype.card D from by exact_mod_cast hd]
  have hqpos : 0 < q := by linarith
  have hsqq_ge1 : (1 : ℝ) ≤ Real.sqrt q := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq1
  have hcastq : ((Fintype.card D - 1 : ℕ) : ℝ) = q := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hw_succ (j : ℕ) : w (j + 1) = (Real.sqrt q)⁻¹ * w j := pow_succ' _ j
  have hinter (j : ℕ) {T : Finset V} (hT : Disjoint T (ballFinset G S j)) :
      (#(G.interedges (layerFinset G S j) T) : ℝ) ≤ q * #(layerFinset G S j) := by
    rw [← hcastq]
    exact_mod_cast card_interedges_layer_le G S j (fun _ => hS) hT
  have hanti : Antitone fun j => (#(layerFinset G S j) : ℝ) * w j ^ 2 :=
    antitone_nat_of_succ_le fun j => by
      have hcard : (#(layerFinset G S (j + 1)) : ℝ) ≤ q * #(layerFinset G S j) := by
        rw [← hcastq, ← Nat.cast_mul]
        exact Nat.cast_le.mpr (card_layer_succ_le_mul G S j fun _ => hS)
      rw [hw_succ, mul_pow, inv_pow, Real.sq_sqrt hqpos.le]
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by field_simp [hqpos.ne'])
  have hlast_le : ((k : ℝ) + 1) * ((#(layerFinset G S k) : ℝ) * w k ^ 2) ≤ ∑ v : V, g v ^ 2 := by
    rw [radialTest_sum_sq, show ((k : ℝ) + 1) * ((#(layerFinset G S k) : ℝ) * w k ^ 2) =
        ∑ _j ∈ range (k + 1), (#(layerFinset G S k) : ℝ) * w k ^ 2 by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]]
    exact sum_le_sum fun j hj => hanti (Nat.lt_succ_iff.mp (mem_range.mp hj))
  have hstep_alg (j : ℕ) :
      q * (w j - w (j + 1)) ^ 2 = ((Fintype.card D : ℝ) - 2 * Real.sqrt q) * w j ^ 2 := by
    rw [hw_succ, show (Fintype.card D : ℝ) = q + 1 from (sub_add_cancel _ 1).symm]
    field_simp [hqpos.ne']
    linear_combination (w j ^ 2 * (2 * Real.sqrt q - 1)) * Real.sq_sqrt hqpos.le
  have hsum_le := sum_le_sum (s := range k) fun j _ =>
    (mul_le_mul_of_nonneg_right
      (hinter j (T := layerFinset G S (j + 1))
        (Finset.disjoint_left.mpr fun _ hv => (mem_sdiff.mp hv).right))
      (sq_nonneg (w j - w (j + 1)))).trans_eq
      (show q * #(layerFinset G S j) * (w j - w (j + 1)) ^ 2 =
          ((Fintype.card D : ℝ) - 2 * Real.sqrt q) * (#(layerFinset G S j) * w j ^ 2) by
        linear_combination (#(layerFinset G S j) : ℝ) * hstep_alg j)
  have hout_le := mul_le_mul_of_nonneg_right (hinter k disjoint_compl_left) (sq_nonneg (w k))
  have hsplit : (∑ j ∈ range k, ((Fintype.card D : ℝ) - 2 * Real.sqrt q) *
      ((#(layerFinset G S j) : ℝ) * w j ^ 2)) + q * (#(layerFinset G S k) : ℝ) * w k ^ 2 =
      ((Fintype.card D : ℝ) - 2 * Real.sqrt q) * (∑ v : V, g v ^ 2) +
        (2 * Real.sqrt q - 1) * ((#(layerFinset G S k) : ℝ) * w k ^ 2) := by
    rw [radialTest_sum_sq, sum_range_succ, mul_add, ← mul_sum]
    dsimp only [q]
    ring
  have hdiv : (2 * Real.sqrt q - 1) * ((#(layerFinset G S k) : ℝ) * w k ^ 2) ≤
      ((2 * Real.sqrt q - 1) / ((k : ℝ) + 1)) * (∑ v : V, g v ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1), mul_assoc,
      mul_comm ((#(layerFinset G S k) : ℝ) * w k ^ 2)]
    exact mul_le_mul_of_nonneg_left hlast_le (by linarith)
  linarith [dirichlet_eq_two_mul_sub G g, radialTest_dirichlet_le G S k w]

/-- Radius-1 star quadratic-form lower bound around a single vertex `v₀`:
`√|D| * ∑ v, g v ^ 2 ≤ ∑ v, ∑ i, g v * g (G.neighbor v i)` for the radial star test function. -/
private theorem single_star_quad_ge {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (G : RotationMap V D) [Nonempty D] (v₀ : V) :
    let d : ℝ := (Fintype.card D : ℝ)
    let w : ℕ → ℝ := fun j => if j = 0 then Real.sqrt d else 1
    let g : V → ℝ := radialTest G {v₀} 1 w
    Real.sqrt d * (∑ v : V, g v ^ 2) ≤ ∑ v : V, ∑ i : D, g v * g (G.neighbor v i) := by
  classical
  intro d w g
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
  have hsqd1 : (1 : ℝ) ≤ Real.sqrt d := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd1
  have hsqd_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by linarith)
  have hL0 : #(layerFinset G {v₀} 0) = 1 := by rw [layerFinset, ballFinset_zero, card_singleton]
  have hnorm : ∑ v : V, g v ^ 2 = d + #(layerFinset G {v₀} 1) := by
    rw [radialTest_sum_sq, sum_range_succ, sum_range_one, hL0]
    simp [w, hsqd_sq]
  have hdir := (dirichlet_eq_two_mul_sub G g).symm.trans_le (radialTest_dirichlet_le G {v₀} 1 w)
  have he_le : (#(G.interedges (layerFinset G {v₀} 0) (layerFinset G {v₀} 1)) : ℝ) ≤ d := by
    have h :=
      G.card_interedges_add_card_interedges_compl (layerFinset G {v₀} 0) (layerFinset G {v₀} 1)
    rw [hL0, one_mul] at h
    exact Nat.cast_le.mpr (le_self_add.trans_eq h)
  have hm_le : (#(layerFinset G {v₀} 1) : ℝ) ≤
      #(G.interedges (layerFinset G {v₀} 0) (layerFinset G {v₀} 1)) := by
    exact_mod_cast (card_layer_succ_le_interedges G {v₀} 0).trans_eq (G.card_interedges_comm _ _)
  have hout_le : (#(G.interedges (layerFinset G {v₀} 1) (ballFinset G {v₀} 1)ᶜ) : ℝ) ≤
      (d - 1) * #(layerFinset G {v₀} 1) := by
    have h := Nat.cast_le (α := ℝ).mpr
      (card_interedges_layer_le G {v₀} 1 (by omega) disjoint_compl_left)
    rwa [Nat.cast_mul, Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card D), Nat.cast_one] at h
  simp only [sum_range_one, w, Nat.zero_add, ↓reduceIte, Nat.one_ne_zero, one_pow, mul_one] at hdir
  have hd_sub : 0 ≤ d - Real.sqrt d :=
    (mul_nonneg (Real.sqrt_nonneg d) (sub_nonneg.mpr hsqd1)).trans_eq
      (by linear_combination hsqd_sq)
  have halg : 2 * (d * ∑ v : V, g v ^ 2 - Real.sqrt d * ∑ v : V, g v ^ 2) -
      2 * ((#(G.interedges (layerFinset G {v₀} 0) (layerFinset G {v₀} 1)) : ℝ) *
        (Real.sqrt d - 1) ^ 2 +
        (#(G.interedges (layerFinset G {v₀} 1) (ballFinset G {v₀} 1)ᶜ) : ℝ)) =
      2 * ((d - #(G.interedges (layerFinset G {v₀} 0) (layerFinset G {v₀} 1))) * (d - Real.sqrt d) +
        ((#(G.interedges (layerFinset G {v₀} 0) (layerFinset G {v₀} 1)) : ℝ) -
          #(layerFinset G {v₀} 1)) * (Real.sqrt d - 1) +
        ((d - 1) * #(layerFinset G {v₀} 1) -
          #(G.interedges (layerFinset G {v₀} 1) (ballFinset G {v₀} 1)ᶜ))) := by
    linear_combination 2 * (d - Real.sqrt d) * hnorm -
      2 * (#(G.interedges (layerFinset G {v₀} 0) (layerFinset G {v₀} 1)) : ℝ) * hsqd_sq
  linarith [hdir, hout_le, halg,
    mul_nonneg (sub_nonneg.mpr he_le) hd_sub,
    mul_nonneg (sub_nonneg.mpr hm_le) (sub_nonneg.mpr hsqd1)]

/-- Rayleigh-quotient combination of two radial test functions whose balls are separated by at
least one edge: if both achieve quadratic-form ratio `≥ B`, then `B ≤ |D| * G.secondEigenvalue`. -/
private theorem secondEigenvalue_ge_of_disjoint_radialTest {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] (G : RotationMap V D)
    {S₀ S₁ : Finset V} (hS₀ : S₀.Nonempty) (hS₁ : S₁.Nonempty) (k : ℕ) (w : ℕ → ℝ) (B : ℝ)
    (hw_nn : ∀ j ≤ k, 0 ≤ w j) (hw₀ : 0 < w 0)
    (hdisj : Disjoint (ballFinset G S₀ (k + 1)) (ballFinset G S₁ k))
    (hq₀ : B * (∑ v : V, radialTest G S₀ k w v ^ 2) ≤
      ∑ v : V, ∑ i : D, radialTest G S₀ k w v * radialTest G S₀ k w (G.neighbor v i))
    (hq₁ : B * (∑ v : V, radialTest G S₁ k w v ^ 2) ≤
      ∑ v : V, ∑ i : D, radialTest G S₁ k w v * radialTest G S₁ k w (G.neighbor v i)) :
    B ≤ (Fintype.card D : ℝ) * G.secondEigenvalue := by
  let g₀ : V → ℝ := radialTest G S₀ k w
  let g₁ : V → ℝ := radialTest G S₁ k w
  have hg_seed {S : Finset V} {v : V} (hv : v ∈ S) : 0 < radialTest G S k w v :=
    radialTest_eq_on_layer G S (Nat.zero_le k) w (by rwa [layerFinset, ballFinset_zero]) ▸ hw₀
  rcases hS₀, hS₁ with ⟨⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩⟩
  have hc₀_pos : 0 < ∑ v : V, g₁ v := lt_of_lt_of_le (hg_seed hu₁) <|
    single_le_sum (f := g₁) (fun v _ => sum_nonneg fun j hj => by
      split_ifs <;> first | exact le_rfl | exact hw_nn j (Nat.lt_succ_iff.mp (mem_range.mp hj)))
      (mem_univ u₁)
  have hsq₀_pos : 0 < ∑ v : V, g₀ v ^ 2 :=
    (sq_pos_of_pos (hg_seed hu₀)).trans_le (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ u₀))
  have hz {u v} (h : u ∈ ballFinset G S₀ k → v ∈ ballFinset G S₀ (k + 1)) : g₀ u * g₁ v = 0 := by
    by_cases hu : u ∈ ballFinset G S₀ k
    · rw [show g₁ v = 0 from radialTest_eq_zero_out G S₁ k w (Finset.disjoint_left.mp hdisj (h hu)),
        mul_zero]
    · rw [show g₀ u = 0 from radialTest_eq_zero_out G S₀ k w hu, zero_mul]
  set c₀ : ℝ := ∑ v : V, g₁ v
  set c₁ : ℝ := ∑ v : V, g₀ v
  let f : V → ℝ := fun v => c₀ * g₀ v - c₁ * g₁ v
  have hf_exp : 𝔼 v, f v = 0 := by
    simp only [Fintype.expect_eq_sum_div_card, f, sum_sub_distrib, ← mul_sum, c₀, c₁]
    ring
  have hf_sq : ∑ v : V, f v ^ 2 = c₀ ^ 2 * ∑ v : V, g₀ v ^ 2 + c₁ ^ 2 * ∑ v : V, g₁ v ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by
      dsimp only [f]
      linear_combination -2 * c₀ * c₁ * hz fun hv => ballFinset_mono G S₀ (Nat.le_succ k) hv
  have hf_sq_pos : 0 < ∑ v : V, f v ^ 2 :=
    hf_sq.symm ▸ add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hc₀_pos) hsq₀_pos)
      (mul_nonneg (sq_nonneg c₁) (sum_nonneg fun _ _ => sq_nonneg _))
  have hf_quad : ∑ v : V, ∑ i : D, f v * f (G.neighbor v i) =
      c₀ ^ 2 * (∑ v : V, ∑ i : D, g₀ v * g₀ (G.neighbor v i)) +
      c₁ ^ 2 * (∑ v : V, ∑ i : D, g₁ v * g₁ (G.neighbor v i)) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => by
      have hno₁₀ : g₁ v * g₀ (G.neighbor v i) = 0 := by
        simpa only [mul_comm, G.neighbor_neighbor_rot] using
          hz (u := G.neighbor v i) (v := G.neighbor (G.neighbor v i) (G.rot (v, i)).snd)
            fun hv => neighbor_mem_ballFinset_succ G S₀ hv _
      dsimp only [f]
      linear_combination -(c₀ * c₁) * hz (fun hv => neighbor_mem_ballFinset_succ G S₀ hv i) -
        (c₁ * c₀) * hno₁₀
  have hray := mul_le_mul_of_nonneg_left (G.expect_mul_walk_le_secondEigenvalue_mul hf_exp)
    (mul_nonneg (Nat.cast_nonneg (Fintype.card D)) (Nat.cast_nonneg (Fintype.card V)))
  rw [mul_assoc, mul_assoc, Fintype.card_mul_expect, mul_left_comm (Fintype.card V : ℝ),
    Fintype.card_mul_expect, ← mul_assoc, mul_sum] at hray
  simp only [walk_apply, mul_left_comm (Fintype.card D : ℝ) (f _), Fintype.card_mul_expect,
    mul_sum] at hray
  rw [← mul_sum] at hray
  have hquad_ge : B * ∑ v : V, f v ^ 2 ≤ ∑ v : V, ∑ i : D, f v * f (G.neighbor v i) := by
    rw [hf_sq, hf_quad, mul_add, mul_left_comm B, mul_left_comm B]
    exact add_le_add (mul_le_mul_of_nonneg_left hq₀ (sq_nonneg c₀))
      (mul_le_mul_of_nonneg_left hq₁ (sq_nonneg c₁))
  exact le_of_mul_le_mul_right (hquad_ge.trans hray) hf_sq_pos

/-- Nilli's (1991) algebraic Alon–Boppana lower bound on arbitrary regular multigraphs
(parallel edges and self-loops allowed; cf. Alon 1986, Nilli 1991,
[Hoory, Linial, and Wigderson, Section 5][HooryLinialWigderson2006]):
if two edges `(u₀, w₀)` and `(u₁, w₁)` have radius-`k` balls at distance at least `2`, then
`2 * √(|D| - 1) - (2 * √(|D| - 1) - 1) / (k + 1) ≤ |D| * G.secondEigenvalue`. -/
theorem alonBoppana_secondEigenvalue_ge {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (hd : 2 ≤ Fintype.card D) (k : ℕ)
    (u₀ w₀ u₁ w₁ : V) (he₀ : ∃ i : D, G.neighbor u₀ i = w₀)
    (he₁ : ∃ i : D, G.neighbor u₁ i = w₁)
    (hsep : EdgeBallSeparated G u₀ w₀ u₁ w₁ k) :
    2 * Real.sqrt ((Fintype.card D : ℝ) - 1) -
      (2 * Real.sqrt ((Fintype.card D : ℝ) - 1) - 1) / ((k : ℝ) + 1) ≤
      (Fintype.card D : ℝ) * G.secondEigenvalue := by
  classical
  have hS_closed (u w : V) (he : ∃ i : D, G.neighbor u i = w) :
      ∀ v ∈ ({u, w} : Finset V), ∃ i : D, G.neighbor v i ∈ ({u, w} : Finset V) := by
    obtain ⟨i₀, rfl⟩ := he
    intro v hv
    rcases mem_insert.mp hv with rfl | hv'
    · exact ⟨i₀, mem_insert_of_mem (mem_singleton_self _)⟩
    · rw [mem_singleton.mp hv']
      exact ⟨(G.rot (u, i₀)).snd, by rw [G.neighbor_neighbor_rot]; exact mem_insert_self _ _⟩
  have hdisj : Disjoint (ballFinset G {u₀, w₀} (k + 1)) (ballFinset G {u₁, w₁} k) :=
    Finset.disjoint_left.mpr fun v hv₀ hv₁ => by
      obtain ⟨s₀, hs₀, hr₀⟩ := (mem_ballFinset G {u₀, w₀} (k + 1) v).mp hv₀
      obtain ⟨s₁, hs₁, hr₁⟩ := (mem_ballFinset G {u₁, w₁} k v).mp hv₁
      simp only [mem_insert, mem_singleton] at hs₀ hs₁
      exact hsep v (hs₀.elim (· ▸ Or.inl hr₀) (· ▸ Or.inr hr₀))
        (hs₁.elim (· ▸ Or.inl hr₁) (· ▸ Or.inr hr₁))
  exact secondEigenvalue_ge_of_disjoint_radialTest G
    (insert_nonempty u₀ {w₀}) (insert_nonempty u₁ {w₁}) k
    (fun j => (Real.sqrt ((Fintype.card D : ℝ) - 1))⁻¹ ^ j) _
    (fun _ _ => by positivity) (by simp) hdisj
    (single_ball_quad_ge G hd k {u₀, w₀} (hS_closed u₀ w₀ he₀))
    (single_ball_quad_ge G hd k {u₁, w₁} (hS_closed u₁ w₁ he₁))

private theorem card_ballFinset_three_le_cube {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (hd : 2 ≤ Fintype.card D) (v₀ : V) :
    #(ballFinset G {v₀} 3) ≤ Fintype.card D ^ 3 := by
  classical
  have hL0 : #(layerFinset G {v₀} 0) = 1 := by rw [layerFinset, ballFinset_zero, card_singleton]
  have hL1 : #(layerFinset G {v₀} 1) ≤ Fintype.card D :=
    ((card_layer_succ_le_interedges G {v₀} 0).trans_eq (G.card_interedges_comm _ _)).trans
      (le_self_add.trans_eq (by simpa [hL0] using
        G.card_interedges_add_card_interedges_compl (layerFinset G {v₀} 0) (layerFinset G {v₀} 1)))
  have hL2 := (card_layer_succ_le_mul G {v₀} 1 (by omega)).trans (Nat.mul_le_mul_left _ hL1)
  have hL3 := (card_layer_succ_le_mul G {v₀} 2 (by omega)).trans (Nat.mul_le_mul_left _ hL2)
  rw [← biUnion_layerFinset G {v₀} 3,
    card_biUnion fun _ _ _ _ hne => layerFinset_disjoint G {v₀} hne,
    sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, hL0]
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card D = q + 2 := ⟨Fintype.card D - 2, by omega⟩
  simp only [hq, show q + 2 - 1 = q + 1 by omega] at hL1 hL2 hL3 ⊢
  nlinarith

/-- Unconditionally discharges `1 ≤ |D| * G.spectralExpansion ^ 2` for every `|D|`-regular
multigraph with `2 ≤ |D|` and `|D| ^ 3 < |V|`. -/
theorem one_le_card_mul_spectralExpansion_sq {V D : Type*} [Fintype V] [Fintype D] [Nonempty D]
    (G : RotationMap V D) (hd : 2 ≤ Fintype.card D)
    (hcard : Fintype.card D ^ 3 < Fintype.card V) :
    1 ≤ (Fintype.card D : ℝ) * G.spectralExpansion ^ 2 := by
  classical
  have hVpos : 0 < Fintype.card V := lt_of_le_of_lt (Nat.zero_le _) hcard
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hVpos
  obtain ⟨v₁, _, hv₁⟩ := Finset.exists_mem_notMem_of_card_lt_card
    ((card_ballFinset_three_le_cube G hd v₀).trans_lt (by rw [card_univ]; exact hcard))
  have hdisj : Disjoint (ballFinset G {v₀} 2) (ballFinset G {v₁} 1) := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₁
    obtain ⟨s, hs, hr₁⟩ := (mem_ballFinset G {v₁} 1 x).mp hx₁
    rw [mem_singleton.mp hs] at hr₁
    rcases hr₁ with rfl | ⟨u, i, hu, hui⟩
    · exact hv₁ (ballFinset_mono G {v₀} (by omega) hx₀)
    · rw [reachableIn_zero] at hu
      subst hu
      exact hv₁ (by
        rw [← G.neighbor_neighbor_rot v₁ i, hui]
        exact neighbor_mem_ballFinset_succ G {v₀} hx₀ (G.rot (v₁, i)).snd)
  set d : ℝ := (Fintype.card D : ℝ)
  have hdpos : 0 < d := Nat.cast_pos.mpr (by omega)
  have hlam2 : Real.sqrt d ≤ d * G.secondEigenvalue :=
    secondEigenvalue_ge_of_disjoint_radialTest G
      (singleton_nonempty v₀) (singleton_nonempty v₁) 1
      (fun j => if j = 0 then Real.sqrt d else 1) (Real.sqrt d)
      (fun j _ => by split_ifs <;> positivity) (by simp [Real.sqrt_pos.mpr hdpos]) hdisj
      (single_star_quad_ge G v₀) (single_star_quad_ge G v₁)
  have hlam : Real.sqrt d ≤ d * G.spectralExpansion :=
    hlam2.trans (mul_le_mul_of_nonneg_left G.secondEigenvalue_le_spectralExpansion hdpos.le)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg d) hlam 2
  rw [Real.sq_sqrt hdpos.le, mul_pow] at hsq
  exact le_of_mul_le_mul_left (by nlinarith : d * 1 ≤ d * (d * G.spectralExpansion ^ 2)) hdpos

end Cslib.RotationMap
