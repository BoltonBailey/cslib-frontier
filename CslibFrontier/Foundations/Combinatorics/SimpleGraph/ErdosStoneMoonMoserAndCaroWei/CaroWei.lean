/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Data.Rat.Defs

import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Positivity.Finset

/-!
# Caro–Wei Rational Independence and Clique Bounds

Strictly zero-`Real`, zero-`Complex`, zero-probability pure-Mathlib formalization of Y. Caro's
(1979) and V. K. Wei's (1981) rational lower bounds on `α(G)` and `ω(G)` and their exact equality
classifications, together with computable `Finset.sup` definitions bridged to Mathlib's
`SimpleGraph.indepNum` and `SimpleGraph.cliqueNum`.

## Main definitions

* `maxIndepCard`, `maxCliqueCard`: computable independence and clique numbers `α(G)` and `ω(G)`.

## Main results

* `maxIndepCard_and_maxCliqueCard_spec`, `maxIndepCard_eq_indepNum`, `maxCliqueCard_eq_cliqueNum`:
  exact attainment and bridges to Mathlib's `SimpleGraph.indepNum` and `SimpleGraph.cliqueNum`.
* `caro_wei_le_maxIndepCard`, `caro_wei_le_maxCliqueCard`: Caro–Wei rational bounds via
  deterministic permutation double-counting.
* `caro_wei_eq_maxIndepCard_iff`, `caro_wei_eq_maxCliqueCard_iff`: exact equality `iff`
  characterizations (disjoint union of cliques / `SimpleGraph.IsCompleteMultipartite`).

## References

* Y. Caro, *New results on the independence number*, Tech. Report, Tel-Aviv Univ., 1979.
* V. K. Wei, *A lower bound on the stability number of a simple graph*, Bell Labs Tech. Memo., 1981.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.SimpleGraph.ErdosStoneMoonMoser

open scoped BigOperators _root_.SimpleGraph

universe u

/-- Computable independence number `α(G)` of a finite simple graph (`0` when `IsEmpty V`). -/
@[expose] def maxIndepCard {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun S : Finset V => G.IsIndepSet (S : Set V)).sup Finset.card

/-- Computable clique number `ω(G)` of a finite simple graph (`0` when `IsEmpty V`). -/
@[expose] def maxCliqueCard {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun S : Finset V => G.IsClique (S : Set V)).sup Finset.card

private theorem sup_card_filter_spec {V : Type u} [Fintype V] (P : Finset V → Prop)
    [DecidablePred P] (h0 : P ∅) :
    (∃ S : Finset V, P S ∧ S.card = (Finset.univ.filter P).sup Finset.card) ∧
    (∀ S : Finset V, P S → S.card ≤ (Finset.univ.filter P).sup Finset.card) := by
  have hne : (Finset.univ.filter P).Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  obtain ⟨S, hS, hScard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨⟨S, (Finset.mem_filter.mp hS).2, hScard.symm⟩,
    fun T hT => Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)⟩

/-- Exact attainment and upper-bound specification of `maxIndepCard` and `maxCliqueCard`
(valid for every finite type `V`, including `Empty`). -/
theorem maxIndepCard_and_maxCliqueCard_spec {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = maxIndepCard G) ∧
    (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ maxIndepCard G) ∧
    (∃ C : Finset V, G.IsClique (C : Set V) ∧ C.card = maxCliqueCard G) ∧
    (∀ C : Finset V, G.IsClique (C : Set V) → C.card ≤ maxCliqueCard G) := by
  have hI := sup_card_filter_spec (fun S : Finset V => G.IsIndepSet (S : Set V))
    (by simp only [SimpleGraph.isIndepSet_iff, Finset.coe_empty, Set.pairwise_empty])
  have hC := sup_card_filter_spec (fun S : Finset V => G.IsClique (S : Set V))
    (by simp only [SimpleGraph.isClique_iff, Finset.coe_empty, Set.pairwise_empty])
  exact ⟨hI.1, hI.2, hC.1, hC.2⟩

/-- Bridge between computable `maxIndepCard G` and Mathlib's `G.indepNum`. -/
theorem maxIndepCard_eq_indepNum {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    maxIndepCard G = G.indepNum := by
  obtain ⟨⟨S, hS_indep, hS_card⟩, hS_le, _, _⟩ := maxIndepCard_and_maxCliqueCard_spec G
  apply le_antisymm
  · exact hS_card ▸ hS_indep.card_le_indepNum
  · obtain ⟨T, hT⟩ := G.exists_isNIndepSet_indepNum
    exact hT.card_eq ▸ hS_le T hT.isIndepSet

/-- Bridge between computable `maxCliqueCard G` and Mathlib's `G.cliqueNum`. -/
theorem maxCliqueCard_eq_cliqueNum {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    maxCliqueCard G = G.cliqueNum := by
  obtain ⟨_, _, ⟨C, hC_cl, hC_card⟩, hC_le⟩ := maxIndepCard_and_maxCliqueCard_spec G
  apply le_antisymm
  · exact hC_card ▸ hC_cl.card_le_cliqueNum
  · obtain ⟨T, hT⟩ := G.exists_isNClique_cliqueNum
    exact hT.card_eq ▸ hC_le T hT.isClique

private def permMinIndep {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : V ≃ Fin (Fintype.card V)) (σ : Equiv.Perm V) : Finset V :=
  Finset.univ.filter fun v => ∀ w : V, G.Adj v w → e (σ v) < e (σ w)

private theorem isIndepSet_permMinIndep {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin (Fintype.card V)) (σ : Equiv.Perm V) :
    G.IsIndepSet ((permMinIndep G e σ : Finset V) : Set V) := fun u hu v hv _ hadj =>
  lt_asymm ((Finset.mem_filter.mp hu).2 v hadj) ((Finset.mem_filter.mp hv).2 u hadj.symm)

private theorem card_perm_mem_permMinIndep {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin (Fintype.card V)) (v : V) :
    (G.degree v + 1) * (Finset.univ.filter fun σ : Equiv.Perm V => v ∈ permMinIndep G e σ).card =
      Fintype.card (Equiv.Perm V) := by
  let Nv : Finset V := insert v (G.neighborFinset v)
  let F : V → Finset (Equiv.Perm V) := fun u =>
    Finset.univ.filter fun σ : Equiv.Perm V => ∀ w ∈ Nv, w ≠ u → e (σ u) < e (σ w)
  have hFv : F v = Finset.univ.filter fun σ : Equiv.Perm V => v ∈ permMinIndep G e σ := by
    ext σ
    simp only [F, Nv, permMinIndep, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, G.mem_neighborFinset]
    exact ⟨fun h w hadj => h w (Or.inr hadj) (G.ne_of_adj hadj).symm,
      fun h w hw hne => hw.elim (absurd · hne) (h w)⟩
  have hswap : ∀ a ∈ Nv, ∀ b ∈ Nv, ∀ σ ∈ F a, σ * Equiv.swap a b ∈ F b := by
    intro a _ b hb σ hσ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw hne => ?_⟩
    have hsw_mem : Equiv.swap a b w ∈ Nv := by
      by_cases hwa : w = a
      · subst hwa; rwa [Equiv.swap_apply_left]
      · rwa [Equiv.swap_apply_of_ne_of_ne hwa hne]
    have hsw_ne : Equiv.swap a b w ≠ a := fun heq => hne <| by
      simpa only [Equiv.swap_apply_self, Equiv.swap_apply_left] using
        congrArg (Equiv.swap a b) heq
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_right] using
      (Finset.mem_filter.mp hσ).2 _ hsw_mem hsw_ne
  have hcard_eq : ∀ u ∈ Nv, (F u).card = (F v).card := fun u hu => by
    have hv_mem : v ∈ Nv := Finset.mem_insert_self v _
    exact Finset.card_bij (fun σ _ => σ * Equiv.swap u v)
      (fun σ hσ => hswap u hu v hv_mem σ hσ) (fun _ _ _ _ h => mul_right_cancel h)
      fun τ hτ => ⟨τ * Equiv.swap v u, hswap v hv_mem u hu τ hτ, by
        rw [mul_assoc, Equiv.swap_comm u v, Equiv.swap_mul_self, mul_one]⟩
  have hdisj : Set.PairwiseDisjoint (Nv : Set V) F := fun u₁ hu₁ u₂ hu₂ hne =>
    Finset.disjoint_left.mpr fun σ h₁ h₂ =>
      lt_asymm ((Finset.mem_filter.mp h₁).2 u₂ hu₂ hne.symm)
        ((Finset.mem_filter.mp h₂).2 u₁ hu₁ hne)
  have hbiUnion : Nv.biUnion F = Finset.univ := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨u, hu, hmin⟩ :=
      Finset.exists_min_image Nv (fun w => e (σ w)) ⟨v, Finset.mem_insert_self v _⟩
    exact ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw hne =>
      lt_of_le_of_ne (hmin w hw) fun heq => hne (σ.injective (e.injective heq)).symm⟩⟩
  calc
    (G.degree v + 1) * (Finset.univ.filter fun σ : Equiv.Perm V => v ∈ permMinIndep G e σ).card
        = Nv.card * (F v).card := by
            rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v), hFv]
            rfl
    _ = ∑ u ∈ Nv, (F u).card := by
          rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul]
    _ = (Nv.biUnion F).card := (Finset.card_biUnion hdisj).symm
    _ = Fintype.card (Equiv.Perm V) := by rw [hbiUnion, Finset.card_univ]

private theorem sum_caro_wei_mul_perm {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : V ≃ Fin (Fintype.card V)) :
    (Fintype.card (Equiv.Perm V) : ℚ) * ∑ v : V, ((G.degree v + 1 : ℚ))⁻¹ =
      ∑ σ : Equiv.Perm V, ((permMinIndep G e σ).card : ℚ) := by
  have h1 : ∀ v : V, (Fintype.card (Equiv.Perm V) : ℚ) * ((G.degree v + 1 : ℚ))⁻¹ =
      ((Finset.univ.filter fun σ : Equiv.Perm V => v ∈ permMinIndep G e σ).card : ℚ) := fun v => by
    have hnat : ((G.degree v : ℚ) + 1) *
        ((Finset.univ.filter fun σ : Equiv.Perm V => v ∈ permMinIndep G e σ).card : ℚ) =
        (Fintype.card (Equiv.Perm V) : ℚ) := by
      exact_mod_cast card_perm_mem_permMinIndep G e v
    rw [← hnat, mul_comm ((G.degree v : ℚ) + 1), mul_assoc,
      mul_inv_cancel₀ (by positivity), mul_one]
  rw [Finset.mul_sum]
  simp_rw [h1]
  norm_cast
  have hmem (σ : Equiv.Perm V) : (permMinIndep G e σ).card =
      ∑ v : V, if v ∈ permMinIndep G e σ then 1 else 0 := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  sum_ring [Finset.card_filter, hmem]

/-- Caro (1979) and Wei's (1981) rational lower bound on the independence number `α(G)`, proved
by deterministic permutation double-counting (including `V = Empty`). -/
theorem caro_wei_le_maxIndepCard {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, ((G.degree v + 1 : ℚ))⁻¹ ≤ (maxIndepCard G : ℚ) := by
  have e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hperm_pos : (0 : ℚ) < Fintype.card (Equiv.Perm V) := by
    rw [Fintype.card_perm]
    exact_mod_cast Nat.factorial_pos (Fintype.card V)
  have hle : ∑ σ : Equiv.Perm V, ((permMinIndep G e σ).card : ℚ) ≤
      (Fintype.card (Equiv.Perm V) : ℚ) * (maxIndepCard G : ℚ) := by
    obtain ⟨_, hS_le, _, _⟩ := maxIndepCard_and_maxCliqueCard_spec G
    calc
      ∑ σ : Equiv.Perm V, ((permMinIndep G e σ).card : ℚ)
          ≤ ∑ _σ : Equiv.Perm V, (maxIndepCard G : ℚ) :=
            Finset.sum_le_sum fun σ _ => by
              exact_mod_cast hS_le _ (isIndepSet_permMinIndep G e σ)
      _ = (Fintype.card (Equiv.Perm V) : ℚ) * (maxIndepCard G : ℚ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_mul_le_mul_left (sum_caro_wei_mul_perm G e ▸ hle) hperm_pos

private theorem maxIndepCard_compl_and_sum {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    maxIndepCard Gᶜ = maxCliqueCard G ∧
    ∑ v : V, ((Gᶜ.degree v + 1 : ℚ))⁻¹ = ∑ v : V, ((Fintype.card V - G.degree v : ℚ))⁻¹ := by
  refine ⟨?_, Finset.sum_congr rfl fun v _ => ?_⟩
  · simp only [maxIndepCard, maxCliqueCard, SimpleGraph.isIndepSet_compl]
  · have hdeg := G.degree_compl v
    have hlt := G.degree_lt_card_verts v
    have hq : (Gᶜ.degree v + 1 : ℚ) = (Fintype.card V : ℚ) - (G.degree v : ℚ) := by
      have hcast : ((Gᶜ.degree v + 1 : ℕ) : ℚ) = ((Fintype.card V - G.degree v : ℕ) : ℚ) := by
        exact_mod_cast (by omega : Gᶜ.degree v + 1 = Fintype.card V - G.degree v)
      rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub (le_of_lt hlt)] at hcast
    rw [hq]

/-- Dual Caro–Wei rational lower bound on the clique number `ω(G)` (including `V = Empty`). -/
theorem caro_wei_le_maxCliqueCard {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, ((Fintype.card V - G.degree v : ℚ))⁻¹ ≤ (maxCliqueCard G : ℚ) := by
  let _ : DecidableRel Gᶜ.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v))
  obtain ⟨hcard_eq, hsum_eq⟩ := maxIndepCard_compl_and_sum G
  rw [← hsum_eq, ← hcard_eq]
  exact caro_wei_le_maxIndepCard Gᶜ

private theorem exists_perm_map_triple {V : Type u} {u v w x₀ x₁ x₂ : V}
    (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    ∃ σ : Equiv.Perm V, σ v = x₀ ∧ σ u = x₁ ∧ σ w = x₂ := by
  let _ : DecidableEq V := Classical.decEq V
  let s₁ := Equiv.swap v x₀
  let s₂ := Equiv.swap (s₁ u) x₁
  let s₃ := Equiv.swap (s₂ (s₁ w)) x₂
  have hsu : s₁ u ≠ x₀ := fun h =>
    hvu (s₁.injective (h.trans (Equiv.swap_apply_left v x₀).symm)).symm
  have hsw : s₁ w ≠ x₀ := fun h =>
    hvw (s₁.injective (h.trans (Equiv.swap_apply_left v x₀).symm)).symm
  have hs20 : s₂ x₀ = x₀ := Equiv.swap_apply_of_ne_of_ne hsu.symm h01
  have hs2w0 : s₂ (s₁ w) ≠ x₀ := fun h => hsw (s₂.injective (h.trans hs20.symm))
  have hs2w1 : s₂ (s₁ w) ≠ x₁ := fun h => huw <| s₁.injective <|
    (s₂.injective (h.trans (Equiv.swap_apply_left (s₁ u) x₁).symm)).symm
  refine ⟨s₃ * s₂ * s₁, ?_, ?_, ?_⟩ <;>
    simp only [Equiv.Perm.mul_apply, s₁, s₂, s₃, Equiv.swap_apply_left, hs20,
      Equiv.swap_apply_of_ne_of_ne hs2w0.symm h02, Equiv.swap_apply_of_ne_of_ne hs2w1.symm h12]

/-- Exact equality characterization for Caro–Wei: `∑ v, (deg v + 1)⁻¹ = α(G)` iff `G` is a
disjoint union of cliques (adjacency is transitive on distinct vertices). -/
theorem caro_wei_eq_maxIndepCard_iff {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ v : V, ((G.degree v + 1 : ℚ))⁻¹ = (maxIndepCard G : ℚ)) ↔
      ∀ u v w : V, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w := by
  obtain ⟨⟨S₀, hS₀_ind, hS₀_card⟩, hS_le, _, _⟩ := maxIndepCard_and_maxCliqueCard_spec G
  constructor
  · intro heq u v w huv hvw huw
    by_contra hnuw
    have e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    have hvu : v ≠ u := (G.ne_of_adj huv).symm
    have hvw_ne : v ≠ w := G.ne_of_adj hvw
    have h3 : 3 ≤ Fintype.card V := by
      have hle : ({u, v, w} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      finset_card [hvu, hvw_ne, huw, hle]
    obtain ⟨σ₁, hσv, hσu, hσw⟩ := exists_perm_map_triple
      (x₀ := e.symm ⟨0, by omega⟩) (x₁ := e.symm ⟨1, by omega⟩) (x₂ := e.symm ⟨2, by omega⟩)
      hvu hvw_ne huw
      (e.symm.injective.ne (Fin.ne_of_val_ne (by simp)))
      (e.symm.injective.ne (Fin.ne_of_val_ne (by simp)))
      (e.symm.injective.ne (Fin.ne_of_val_ne (by simp)))
    have hv_val : (e (σ₁ v)).val = 0 := by simp [hσv]
    have hu_val : (e (σ₁ u)).val = 1 := by simp [hσu]
    have hw_val : (e (σ₁ w)).val = 2 := by simp [hσw]
    have hσ1_card : (permMinIndep G e σ₁).card = maxIndepCard G := by
      have hsum_eq : ∑ σ : Equiv.Perm V, ((permMinIndep G e σ).card : ℚ) =
          ∑ _σ : Equiv.Perm V, (maxIndepCard G : ℚ) := by
        rw [← sum_caro_wei_mul_perm G e, heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact_mod_cast (Finset.sum_eq_sum_iff_of_le fun σ _ =>
        by exact_mod_cast hS_le _ (isIndepSet_permMinIndep G e σ)).mp hsum_eq σ₁ (Finset.mem_univ _)
    have hval_ne {a b : V} (hab : a ≠ b) : (e (σ₁ a)).val ≠ (e (σ₁ b)).val :=
      fun h => hab (σ₁.injective (e.injective (Fin.ext h)))
    have hlt_perm {a b : V} (ha : a ∈ permMinIndep G e σ₁) (hab : G.Adj a b) :
        (e (σ₁ a)).val < (e (σ₁ b)).val := Fin.lt_def.mp ((Finset.mem_filter.mp ha).2 b hab)
    have hv_mem : v ∈ permMinIndep G e σ₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ v,
      fun z hadj => Fin.lt_def.mpr (Nat.lt_of_le_of_ne (hv_val ▸ Nat.zero_le _)
        (hval_ne (G.ne_of_adj hadj)))⟩
    have hu_not : u ∉ permMinIndep G e σ₁ := fun hu => Nat.not_lt.mpr (by omega) (hlt_perm hu huv)
    have hw_not : w ∉ permMinIndep G e σ₁ :=
      fun hw => Nat.not_lt.mpr (by omega) (hlt_perm hw hvw.symm)
    have hno_adj : ∀ z ∈ (permMinIndep G e σ₁).erase v, ¬ G.Adj z u ∧ ¬ G.Adj z w := fun z hz => by
      obtain ⟨hzv, hzm⟩ := Finset.mem_erase.mp hz
      have h0 := hval_ne hzv
      have h1 := hval_ne (show z ≠ u from fun h => hu_not (h ▸ hzm))
      have h2 := hval_ne (show z ≠ w from fun h => hw_not (h ▸ hzm))
      exact ⟨fun hadj => Nat.not_lt.mpr (by omega) (hlt_perm hzm hadj),
        fun hadj => Nat.not_lt.mpr (by omega) (hlt_perm hzm hadj)⟩
    let J : Finset V := insert u (insert w ((permMinIndep G e σ₁).erase v))
    have hJ_indep : G.IsIndepSet (J : Set V) := by
      intro a ha b hb hab hadj
      simp only [J, Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | rfl | ha' <;> rcases hb with rfl | rfl | hb'
      · exact hab rfl
      · exact hnuw hadj
      · exact (hno_adj b hb').1 hadj.symm
      · exact hnuw hadj.symm
      · exact hab rfl
      · exact (hno_adj b hb').2 hadj.symm
      · exact (hno_adj a ha').1 hadj
      · exact (hno_adj a ha').2 hadj
      · exact isIndepSet_permMinIndep G e σ₁ (Finset.mem_erase.mp ha').2
          (Finset.mem_erase.mp hb').2 hab hadj
    have hle := hS_le J hJ_indep
    dsimp only [J] at hle
    finset_card [hle, hσ1_card, hv_mem, hu_not, hw_not, huw]
  · intro htrans
    let cl : V → Finset V := fun v => insert v (G.neighborFinset v)
    have hcl_sub : ∀ {u v : V}, G.Adj u v → cl u ⊆ cl v := fun {u v} huv w hw => by
      simp only [cl, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hw ⊢
      rcases hw with rfl | huw
      · exact Or.inr huv.symm
      · exact if hwv : w = v then Or.inl hwv else Or.inr (htrans v u w huv.symm huw (Ne.symm hwv))
    have hcl_eq : ∀ u v : V, u ∈ cl v → cl u = cl v := fun u v huv =>
      (Finset.mem_insert.mp huv).elim (congrArg cl) fun hvu =>
        Finset.Subset.antisymm (hcl_sub ((G.mem_neighborFinset v u).mp hvu).symm)
          (hcl_sub ((G.mem_neighborFinset v u).mp hvu))
    let K : Finset (Finset V) := Finset.univ.image cl
    have hsum_K : ∑ v : V, ((G.degree v + 1 : ℚ))⁻¹ = (K.card : ℚ) := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := cl) (t := K) (fun v _ => Finset.mem_image_of_mem cl (Finset.mem_univ v))]
      have hfiber : ∀ A ∈ K, ∑ v ∈ Finset.univ.filter (fun v => cl v = A),
          ((G.degree v + 1 : ℚ))⁻¹ = 1 := fun A hA => by
        obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.mp hA
        have hfilt : Finset.univ.filter (fun v => cl v = cl v₀) = cl v₀ := by
          ext u
          exact ⟨fun h => (Finset.mem_filter.mp h).2 ▸ Finset.mem_insert_self u _,
            fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcl_eq u v₀ h⟩⟩
        rw [hfilt, Finset.sum_congr rfl (g := fun _ => ((cl v₀).card : ℚ)⁻¹) fun u hu => by
          rw [← hcl_eq u v₀ hu]
          exact_mod_cast congrArg (fun k : ℕ => (k : ℚ)⁻¹)
            (Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u)).symm,
          Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
          ⟨v₀, Finset.mem_insert_self v₀ _⟩).ne')
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hmax_le : maxIndepCard G ≤ K.card := by
      have hinj : Set.InjOn cl (S₀ : Set V) := fun u hu v hv heq =>
        (Finset.mem_insert.mp (show u ∈ cl v from heq ▸ Finset.mem_insert_self u _)).elim id
          fun hvu => by_contra fun hne => hS₀_ind hv hu (Ne.symm hne)
            ((G.mem_neighborFinset v u).mp hvu)
      exact hS₀_card ▸ (Finset.card_image_of_injOn hinj).symm.trans_le
        (Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ S₀)))
    rw [hsum_K]
    exact le_antisymm (hsum_K ▸ caro_wei_le_maxIndepCard G) (by exact_mod_cast hmax_le)

/-- Dual Caro–Wei equality characterization: `∑ v, (|V| - deg v)⁻¹ = ω(G)` iff `G` is complete
multipartite (`G.IsCompleteMultipartite`). -/
theorem caro_wei_eq_maxCliqueCard_iff {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ v : V, ((Fintype.card V - G.degree v : ℚ))⁻¹ = (maxCliqueCard G : ℚ)) ↔
      G.IsCompleteMultipartite := by
  let _ : DecidableRel Gᶜ.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v))
  obtain ⟨hcard_eq, hsum_eq⟩ := maxIndepCard_compl_and_sum G
  rw [← hsum_eq, ← hcard_eq, caro_wei_eq_maxIndepCard_iff Gᶜ]
  refine ⟨fun h => ⟨fun u v w hnuv hnvw => ?_⟩, fun h u v w huv hvw huw =>
    ⟨huw, h.trans u v w huv.2 hvw.2⟩⟩
  by_cases huv : u = v
  · exact huv ▸ hnvw
  · by_cases hvw : v = w
    · exact hvw ▸ hnuv
    · by_cases huw : u = w
      · exact huw ▸ G.loopless.irrefl u
      · exact (h u v w ⟨huv, hnuv⟩ ⟨hvw, hnvw⟩ huw).2

end Cslib.SimpleGraph.ErdosStoneMoonMoser
