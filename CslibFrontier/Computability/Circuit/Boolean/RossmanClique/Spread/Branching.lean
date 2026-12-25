/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Spread.Basic
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import Mathlib.Tactic.Positivity

/-!
# Canonical branching expansions (`posBranch` and `diffExpand`)

This module implements the two canonical bounded-depth branching expansions used in Rossman's
`k`-clique lower bound [Rossman2008] as instances of a single generic branching-tree recursion:

* `posBranch s Ds`: positive branching tree for a conjunction `⋀_{D ∈ Ds} D` of spread positive
  DNFs, returning accepted terms, depth-`s` truncated leaves, and all visited nodes.
* `diffExpand s D₀ F E₀` / `diffExpandToPairDNF s D₀ F E₀`: difference expansion for
  `D₀ ∧ ¬F.eval`, yielding a well-formed `PairDNF` whose negative guards are `reduceDNF E' F.dom`.

Both trees share the `PosBranchOut` output record and inherit soundness, completeness,
node-inclusion, width/support, weight-sum, extension-spread (`if E ⊆ S then γ else 1`), and prefix
high-potential bounds from the shared `branchTree` induction lemmas.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.PosBranchOut`: accepted terms, truncated leaves, and
  visited nodes of a branching expansion.
* `Cslib.Circuits.Boolean.RossmanClique.posBranch`: canonical positive branching expansion of a
  conjunction of positive DNFs.
* `Cslib.Circuits.Boolean.RossmanClique.diffExpand`, `diffExpandToPairDNF`: canonical difference
  expansion of `D₀ ∧ ¬F.eval` and its `PairDNF` packaging.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.posBranch_isSpread`, `posBranch_trunc_weight_le`,
  `posBranch_nodes_weight_le`, `posBranch_sound_of_accept`, `posBranch_complete`,
  `posBranch_exists_high_potential`, `posBranch_shifted_exists_high_potential`.
* `Cslib.Circuits.Boolean.RossmanClique.diffExpand_isSpread`, `diffExpand_trunc_weight_le`,
  `diffExpand_nodes_weight_le`, `diffExpandToPairDNF_eval_sound`,
  `diffExpandToPairDNF_eval_complete`, `PairDNF.wellFormed_diffExpandToPairDNF`,
  `PairDNF.smallOn_diffExpandToPairDNF_of_nodes`, `diffExpand_exists_high_potential`.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset

variable {n : ℕ}

/-! ### Generic bounded-depth branching tree -/

/-- Output of the canonical positive branching expansion: accepted conjunctions, depth-truncated
leaves, and all intermediate nodes (for prefix `Small k` bounds). -/
structure PosBranchOut (n : ℕ) where
  /-- Accepted conjunctions implying all conjuncts. -/
  accept : PosDNF n
  /-- Depth-truncated leaves. -/
  trunc : PosDNF n
  /-- All intermediate edge sets visited by the tree. -/
  nodes : PosDNF n

/-- Generic bounded-depth branching tree parameterized by depth-0 acceptance/truncation flags and
a per-node step returning `(acceptHere, optionalBranchDNF)`. -/
private def branchTree (baseAccept baseTrunc : Finset (Edge n) → Bool)
    (step : Finset (Edge n) → Bool × Option (PosDNF n)) :
    ℕ → Finset (Edge n) → PosBranchOut n
  | 0, E =>
    ⟨if baseAccept E then {E} else ∅, if baseTrunc E then {E} else ∅, {E}⟩
  | s + 1, E =>
    match step E with
    | (acc, none) => ⟨if acc then {E} else ∅, ∅, {E}⟩
    | (acc, some D) =>
      let sub := fun A => branchTree baseAccept baseTrunc step s (E ∪ A)
      ⟨if acc then insert E (D.biUnion fun A => (sub A).accept)
         else D.biUnion fun A => (sub A).accept,
       D.biUnion fun A => (sub A).trunc,
       insert E (D.biUnion fun A => (sub A).nodes)⟩

private theorem mem_branchTree_nodes_self {bA bT : Finset (Edge n) → Bool}
    {step : Finset (Edge n) → Bool × Option (PosDNF n)} (s : ℕ) (E : Finset (Edge n)) :
    E ∈ (branchTree bA bT step s E).nodes := by
  cases s with
  | zero => simp [branchTree]
  | succ _ =>
    dsimp only [branchTree]
    rcases step E with ⟨_, _ | _⟩ <;> simp

private theorem branchTree_subsets {bA bT : Finset (Edge n) → Bool}
    {step : Finset (Edge n) → Bool × Option (PosDNF n)} (s : ℕ) (E : Finset (Edge n)) :
    (branchTree bA bT step s E).accept ⊆ (branchTree bA bT step s E).nodes ∧
      (branchTree bA bT step s E).trunc ⊆ (branchTree bA bT step s E).nodes := by
  induction s generalizing E with
  | zero =>
    dsimp only [branchTree]
    exact ⟨by split_ifs <;> simp, by split_ifs <;> simp⟩
  | succ s ih =>
    dsimp only [branchTree]
    rcases step E with ⟨acc, _ | D⟩
    · exact ⟨by cases acc <;> simp, empty_subset _⟩
    · refine ⟨?_, fun _ hx => let ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
        mem_insert_of_mem (mem_biUnion.mpr ⟨A, hA, (ih (E ∪ A)).2 hxA⟩)⟩
      cases acc
      · exact fun _ hx => let ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
          mem_insert_of_mem (mem_biUnion.mpr ⟨A, hA, (ih (E ∪ A)).1 hxA⟩)
      · exact insert_subset_insert E fun _ hx => let ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
          mem_biUnion.mpr ⟨A, hA, (ih (E ∪ A)).1 hxA⟩

/-- Every accepted leaf `x` of `branchTree` satisfies `bA x = true` or `(step x).1 = true`. -/
private theorem branchTree_mem_accept {bA bT : Finset (Edge n) → Bool}
    {step : Finset (Edge n) → Bool × Option (PosDNF n)} {s : ℕ} {E x : Finset (Edge n)}
    (hx : x ∈ (branchTree bA bT step s E).accept) :
    bA x = true ∨ (step x).1 = true := by
  induction s generalizing E with
  | zero =>
    dsimp only [branchTree] at hx
    cases h : bA E <;> simp only [h, Bool.false_eq_true, ↓reduceIte, notMem_empty] at hx
    exact Or.inl (mem_singleton.mp hx ▸ h)
  | succ s ih =>
    dsimp only [branchTree] at hx
    rcases hs : step E with ⟨acc, _ | D⟩ <;> rw [hs] at hx <;>
      cases acc <;> simp only [Bool.false_eq_true, ↓reduceIte, notMem_empty] at hx
    · exact Or.inr (mem_singleton.mp hx ▸ hs ▸ rfl)
    · exact (mem_biUnion.mp hx).elim fun _ h => ih h.2
    · exact (mem_insert.mp hx).elim (fun h => Or.inr (h ▸ hs ▸ rfl))
        fun h => (mem_biUnion.mp h).elim fun _ h' => ih h'.2

/-- Completeness induction for `branchTree`. -/
private theorem branchTree_complete {bA bT : Finset (Edge n) → Bool}
    {step : Finset (Edge n) → Bool × Option (PosDNF n)} {P : Finset (Edge n) → Prop}
    {s : ℕ} {E G : Finset (Edge n)} (hEG : E ⊆ G)
    (hbase : ∀ E' ⊆ G, (bA E' = true ∧ P E') ∨ bT E' = true)
    (hstep : ∀ E' ⊆ G, match step E' with
      | (acc, none) => acc = true ∧ P E'
      | (acc, some D) => (acc = true ∧ P E') ∨ ∃ C ∈ D, C ⊆ G) :
    (∃ x ∈ (branchTree bA bT step s E).accept, x ⊆ G ∧ P x) ∨
      (branchTree bA bT step s E).trunc.eval G := by
  induction s generalizing E with
  | zero =>
    dsimp only [branchTree]
    exact (hbase E hEG).imp (fun ⟨hA, hP⟩ => ⟨E, by simp [hA], hEG, hP⟩)
      fun hT => ⟨E, by simp [hT], hEG⟩
  | succ s ih =>
    dsimp only [branchTree]
    have hE := hstep E hEG
    rcases hs : step E with ⟨acc, _ | D⟩ <;> rw [hs] at hE
    · exact Or.inl ⟨E, by simp [hE.1], hEG, hE.2⟩
    · rcases hE with ⟨rfl, hP⟩ | ⟨C, hC, hCG⟩
      · exact Or.inl ⟨E, by simp, hEG, hP⟩
      · exact (ih (union_subset hEG hCG)).imp
          (fun ⟨x, hx, hxG, hP⟩ => ⟨x, by
              cases acc
              · exact mem_biUnion.mpr ⟨C, hC, hx⟩
              · exact mem_insert_of_mem (mem_biUnion.mpr ⟨C, hC, hx⟩),
            hxG, hP⟩)
          fun ⟨x, hx, hxG⟩ => ⟨x, mem_biUnion.mpr ⟨C, hC, hx⟩, hxG⟩

private theorem branchTree_nodes_props {bA bT : Finset (Edge n) → Bool}
    {step : Finset (Edge n) → Bool × Option (PosDNF n)} {s r : ℕ} {V : Finset (Edge n)}
    (hstep : ∀ E acc D, step E = (acc, some D) → ∀ A ∈ D, A.card ≤ r ∧ A ⊆ V)
    {E : Finset (Edge n)} (hEV : E ⊆ V) :
    ∀ x ∈ (branchTree bA bT step s E).nodes, E ⊆ x ∧ x.card ≤ E.card + s * r ∧ x ⊆ V := by
  induction s generalizing E with
  | zero => exact fun _ hx => (mem_singleton.mp hx).symm ▸ ⟨Subset.rfl, by simp, hEV⟩
  | succ s ih =>
    intro x hx
    dsimp only [branchTree] at hx
    rcases hs : step E with ⟨acc, _ | D⟩ <;> rw [hs] at hx
    · exact (mem_singleton.mp hx).symm ▸ ⟨Subset.rfl, by omega, hEV⟩
    · rcases mem_insert.mp hx with rfl | hmem
      · exact ⟨Subset.rfl, by omega, hEV⟩
      · obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hmem
        have ⟨h1, h2, h3⟩ := ih (union_subset hEV (hstep E acc D hs A hA).2) x hxA
        have := card_union_le E A
        have := (hstep E acc D hs A hA).1
        exact ⟨subset_union_left.trans h1, by nlinarith, h3⟩

private theorem branchTree_subset_of_mem_nodes {bA bT : Finset (Edge n) → Bool}
    {step : Finset (Edge n) → Bool × Option (PosDNF n)} {s : ℕ} {E x : Finset (Edge n)}
    (hx : x ∈ (branchTree bA bT step s E).nodes) : E ⊆ x :=
  (branchTree_nodes_props (V := univ) (r := edgeCount n)
    (fun _ _ _ _ A _ => ⟨card_le_univ A, subset_univ _⟩) (subset_univ _) x hx).1

/-! ### Shared branching weight, spread, and high-potential inductions -/

/-- Generic branching weight-sum bound over a `biUnion` of child sets extending `E ∪ A`. -/
private theorem sum_sdiff_biUnion_le {p γ C M : ℝ} (hp0 : 0 ≤ p) (hM0 : 0 ≤ M)
    {E : Finset (Edge n)} {D : PosDNF n} (hDs : IsSpread p γ D) (hnot : ∀ A ∈ D, ¬A ⊆ E)
    (hC : (2 : ℝ) ^ E.card * γ ≤ C) {child : Finset (Edge n) → PosDNF n}
    (hsub : ∀ A ∈ D, ∀ F ∈ child A, E ∪ A ⊆ F)
    (hbound : ∀ A ∈ D, ∑ F ∈ child A, p ^ (F \ (E ∪ A)).card ≤ M) :
    ∑ F ∈ D.biUnion child, p ^ (F \ E).card ≤ C * M := by
  refine ((sum_biUnion_le_of_nonneg D child fun _ _ => pow_nonneg hp0 _).trans
    ((sum_le_sum (g := fun A => p ^ (A \ E).card * M) fun A hA => ?_).trans_eq
      (sum_mul ..).symm)).trans ?_
  · rw [sum_congr (g := fun F => p ^ (A \ E).card * p ^ (F \ (E ∪ A)).card) rfl fun F hF => by
        rw [← pow_add, add_comm, show F \ (E ∪ A) = (F \ E) \ (A \ E) from Finset.ext fun x => by
              simp only [mem_sdiff, mem_union]
              tauto,
          card_sdiff_add_card_eq_card
            (sdiff_subset_sdiff (subset_union_right.trans (hsub A hA F hF)) Subset.rfl)],
      ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hbound A hA) (pow_nonneg hp0 _)
  · exact mul_le_mul_of_nonneg_right
      ((filter_eq_self.mpr hnot ▸ sum_sdiff_not_subset_le hp0 hDs E).trans hC) hM0

/-- Unified inductive weight bounds for `trunc` and `nodes` of `branchTree`. -/
private theorem branchTree_weights_le {bA bT : Finset (Edge n) → Bool}
    {step : Finset (Edge n) → Bool × Option (PosDNF n)} {s r : ℕ} {p γ : ℝ}
    (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ)
    (hstep : ∀ E acc D, step E = (acc, some D) →
      IsSpread p γ D ∧ (∀ A ∈ D, A.card ≤ r) ∧ (∀ A ∈ D, ¬A ⊆ E))
    (E : Finset (Edge n)) :
    ∑ x ∈ (branchTree bA bT step s E).trunc, p ^ (x \ E).card ≤
        ((2 : ℝ) ^ (E.card + s * r) * γ) ^ s ∧
      ∑ x ∈ (branchTree bA bT step s E).nodes, p ^ (x \ E).card ≤
        (1 + (2 : ℝ) ^ (E.card + s * r) * γ) ^ s := by
  induction s generalizing E with
  | zero =>
    dsimp only [branchTree]
    exact ⟨by cases bT E <;> simp, by simp⟩
  | succ s ih =>
    dsimp only [branchTree]
    set C₀ := (2 : ℝ) ^ (E.card + (s + 1) * r) * γ
    rcases hs : step E with ⟨acc, _ | D⟩
    · exact ⟨by
          simp only [sum_empty]
          positivity,
        by simpa only [sum_singleton, Finset.sdiff_self, card_empty, pow_zero] using
          one_le_pow₀ (le_add_of_nonneg_right (by positivity : 0 ≤ C₀))⟩
    · obtain ⟨hDs, hDr, hnot⟩ := hstep E acc D hs
      have hC_base : (2 : ℝ) ^ E.card * γ ≤ C₀ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hγ0
      have hC_child : ∀ A ∈ D, (2 : ℝ) ^ ((E ∪ A).card + s * r) * γ ≤ C₀ := fun A hA => by
        have := card_union_le E A
        have := hDr A hA
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by nlinarith)) hγ0
      refine ⟨pow_succ' C₀ s ▸ sum_sdiff_biUnion_le hp0 (by positivity) hDs hnot hC_base
          (fun _ _ _ hx => branchTree_subset_of_mem_nodes ((branchTree_subsets s _).2 hx))
          fun A hA => (ih (E ∪ A)).1.trans (pow_le_pow_left₀ (by positivity) (hC_child A hA) s), ?_⟩
      have hins := sum_pow_sdiff_insert_le hp0 E E
        (D.biUnion fun A => (branchTree bA bT step s (E ∪ A)).nodes)
      simp only [Finset.sdiff_self, card_empty, pow_zero] at hins
      have hsum := sum_sdiff_biUnion_le (M := (1 + C₀) ^ s) hp0 (by positivity) hDs hnot hC_base
        (fun _ _ _ hx => branchTree_subset_of_mem_nodes hx)
        fun A hA => (ih (E ∪ A)).2.trans
          (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (hC_child A hA)) s)
      rw [pow_succ']
      linarith [one_le_pow₀ (le_add_of_nonneg_right (by positivity : 0 ≤ C₀)) (n := s)]

/-- Base-case `extSum` bound for `{E}` or `∅` against a branching multiplier `C ≥ 1`. -/
private theorem extSum_flag_singleton_le {p γ C : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ)
    (hC : 1 ≤ C) (b : Bool) (E S : Finset (Edge n)) :
    extSum p (if b then ({E} : PosDNF n) else ∅) S ≤
      (if E ⊆ S then γ else 1) * C * p ^ (E \ S).card := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, extSum, filter_empty, sum_empty]
    split_ifs <;> positivity
  · simp only [↓reduceIte, extSum, filter_singleton]
    split_ifs with hSE hES
    · exact absurd hSE (not_ssubset_of_subset hES)
    · simpa only [sum_singleton, one_mul] using mul_le_mul_of_nonneg_right hC (pow_nonneg hp0 _)
    all_goals
      simp only [sum_empty]
      positivity

/-- Generic `extSum` branching step shared by `branchTree_extSum_le` and `diffExpand_isSpread`. -/
private theorem sum_extSum_branch_le {p γ K M : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hK0 : 0 ≤ K) {E S : Finset (Edge n)} {D : PosDNF n} (hDs : IsSpread p γ D)
    {child : Finset (Edge n) → PosDNF n}
    (hchild : ∀ A ∈ D,
      extSum p (child A) S ≤ (if E ∪ A ⊆ S then γ else 1) * K * p ^ ((E ∪ A) \ S).card)
    (hM_sub : E ⊆ S → 2 * (2 : ℝ) ^ S.card ≤ M)
    (hM_nsub : ¬E ⊆ S → (2 : ℝ) ^ (E ∪ S).card * 2 ≤ M) :
    ∑ A ∈ D, extSum p (child A) S ≤ (if E ⊆ S then γ else 1) * M * K * p ^ (E \ S).card := by
  by_cases hES : E ⊆ S
  · simp only [hES, ↓reduceIte, sdiff_eq_empty_iff_subset.mpr hES, card_empty, pow_zero, mul_one]
    rw [← sum_filter_add_sum_filter_not D (· ⊆ S)]
    have hcard : ((D.filter (· ⊆ S)).card : ℝ) ≤ (2 : ℝ) ^ S.card := by
      exact_mod_cast (card_le_card fun _ h => mem_powerset.mpr (mem_filter.mp h).2).trans_eq
        (card_powerset S)
    have h1 := ((sum_le_card_nsmul _ _ (γ * K) fun A hA =>
        (hchild A (mem_filter.mp hA).1).trans_eq <| by
          have hEAS : E ∪ A ⊆ S := union_subset hES (mem_filter.mp hA).2
          simp only [hEAS, ↓reduceIte, sdiff_eq_empty_iff_subset.mpr hEAS, card_empty, pow_zero,
            mul_one]).trans_eq (nsmul_eq_mul _ _)).trans
      (mul_le_mul_of_nonneg_right hcard (mul_nonneg hγ0 hK0))
    have h2 : ∑ A ∈ D.filter (¬· ⊆ S), extSum p (child A) S ≤ (2 : ℝ) ^ S.card * γ * K :=
      ((sum_le_sum (g := fun A => K * p ^ (A \ S).card) fun A hA =>
          (hchild A (mem_filter.mp hA).1).trans_eq <| by
        have hEAS : ¬(E ∪ A ⊆ S) := fun h => (mem_filter.mp hA).2 (subset_union_right.trans h)
        simp only [hEAS, ↓reduceIte, one_mul, union_sdiff_distrib,
          sdiff_eq_empty_iff_subset.mpr hES, empty_union]).trans_eq (mul_sum ..).symm).trans
        ((mul_le_mul_of_nonneg_left (sum_sdiff_not_subset_le hp0 hDs S) hK0).trans_eq (by ring))
    have := hM_sub hES
    exact ((add_le_add h1 h2).trans_eq (c := γ * (2 * (2 : ℝ) ^ S.card) * K) (by ring)).trans
      (by gcongr)
  · simp only [hES, ↓reduceIte, one_mul]
    refine ((sum_le_sum (g := fun A => K * p ^ (E \ S).card * p ^ (A \ (E ∪ S)).card)
        fun A hA => (hchild A hA).trans_eq <| by
          have hEAS : ¬(E ∪ A ⊆ S) := fun h => hES (subset_union_left.trans h)
          have hcard : ((E ∪ A) \ S).card = (E \ S).card + (A \ (E ∪ S)).card := by
            rw [union_sdiff_distrib, union_comm, ← card_sdiff_add_card, add_comm,
              sdiff_sdiff_left, union_comm S, sdiff_union_self_eq_union]
          simp only [hEAS, ↓reduceIte, one_mul, hcard, pow_add]
          ring).trans_eq (mul_sum ..).symm).trans <|
      (mul_le_mul_of_nonneg_left ((sum_sdiff_all_le hp0 hDs (E ∪ S)).trans
        ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (hM_nsub hES)))
        (mul_nonneg hK0 (pow_nonneg hp0 _))).trans_eq (by ring)

/-- Unified extension-spread bound for `branchTree`: uses extra exponent `c ≥ 1`, requiring
`2 ≤ c` whenever a branching step also inserts `E` into `accept`. -/
private theorem branchTree_extSum_le {bA bT : Finset (Edge n) → Bool}
    {step : Finset (Edge n) → Bool × Option (PosDNF n)} {j r c : ℕ} {p γ : ℝ}
    (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hc1 : 1 ≤ c)
    (hstep : ∀ E acc D, step E = (acc, some D) →
      IsSpread p γ D ∧ (∀ A ∈ D, A.card ≤ r) ∧ (acc = true → 2 ≤ c))
    (E S : Finset (Edge n)) :
    extSum p (branchTree bA bT step j E).accept S ≤
      (if E ⊆ S then γ else 1) * ((2 : ℝ) ^ (E.card + j * r + S.card + c)) ^ j *
        p ^ (E \ S).card := by
  induction j generalizing E with
  | zero =>
    simpa only [branchTree, pow_zero] using extSum_flag_singleton_le hp0 hγ0 le_rfl (bA E) E S
  | succ j ih =>
    dsimp only [branchTree]
    set B := (2 : ℝ) ^ (E.card + (j + 1) * r + S.card + c)
    rcases hs : step E with ⟨acc, _ | D⟩
    · exact extSum_flag_singleton_le hp0 hγ0 (one_le_pow₀ (one_le_pow₀ (by norm_num))) acc E S
    · obtain ⟨hDs, hDr, hacc⟩ := hstep E acc D hs
      have hpow : ∀ k d : ℕ, k + d ≤ E.card + (j + 1) * r + S.card + c →
          (2 : ℝ) ^ k * (2 : ℝ) ^ d ≤ B := fun k d hkd =>
        (pow_add (2 : ℝ) k d).symm.trans_le (pow_le_pow_right₀ (by norm_num) hkd)
      have hchild : ∀ A ∈ D, extSum p (branchTree bA bT step j (E ∪ A)).accept S ≤
          (if E ∪ A ⊆ S then γ else 1) * B ^ j * p ^ ((E ∪ A) \ S).card := fun A hA =>
        (ih (E ∪ A)).trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by
            have := card_union_le E A
            have := hDr A hA
            nlinarith)) j) (by split_ifs <;> linarith)) (pow_nonneg hp0 _)
      have hbr_of : ∀ (M : ℝ) (d : ℕ), d ≤ c → (∀ k, k + d ≤ E.card + (j + 1) * r + S.card + c →
            (2 : ℝ) ^ k * 2 ≤ M) →
          extSum p (D.biUnion fun A => (branchTree bA bT step j (E ∪ A)).accept) S ≤
            (if E ⊆ S then γ else 1) * M * B ^ j * p ^ (E \ S).card := fun M d hd hM =>
        (extSum_biUnion_le hp0 D _ S).trans (sum_extSum_branch_le hp0 hγ0 hγ1 (by positivity) hDs
          hchild (fun _ => by linarith [hM S.card (by omega)])
          (fun _ => hM (E ∪ S).card
            ((Nat.add_le_add_right (card_union_le E S) _).trans (by omega))))
      cases acc
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (hbr_of B 1 hc1 fun k hk => by simpa only [pow_one] using hpow k 1 hk).trans_eq
          (by rw [pow_succ', mul_assoc (if E ⊆ S then γ else 1)])
      · have hc2 : 2 ≤ c := hacc rfl
        simp only [↓reduceIte]
        have hB2 : (1 : ℝ) ≤ (B / 2) * B ^ j := by
          have hBge : (2 : ℝ) ≤ B := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
              (by omega : 1 ≤ E.card + (j + 1) * r + S.card + c)
          nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ B) (n := j)]
        exact ((insert_eq E _ ▸ extSum_union_le hp0 {E} _ S).trans (add_le_add
          (by simpa only [↓reduceIte] using extSum_flag_singleton_le hp0 hγ0 hB2 true E S)
          (hbr_of (B / 2) 2 hc2 fun k hk =>
            (le_div_iff₀ (by norm_num)).mpr (by linarith [hpow k 2 hk])))).trans_eq (by
          rw [pow_succ']
          ring)

/-- Unified prefix `Small k` witness lemma for `branchTree` shifted by an ambient `Small k` set
`A'`. -/
private theorem branchTree_exists_high_potential {bA bT : Finset (Edge n) → Bool}
    {step : Finset (Edge n) → Bool × Option (PosDNF n)} {k s : ℕ} (hk : 3 ≤ k)
    {A' E G E_X : Finset (Edge n)} (hAE : Small k ((A' ∪ E) ∩ E_X))
    (hstep : ∀ E' acc D, step E' = (acc, some D) → ∀ C ∈ D, A' ∪ (E' ∪ C) ⊆ G ∪ E_X →
      Small k (C ∩ E_X) ∨ ∃ e : Edge n, C = {e})
    {F : Finset (Edge n)} (hF : F ∈ (branchTree bA bT step s E).nodes)
    (hFG : A' ∪ F ⊆ G ∪ E_X) (hnot : ¬Small k ((A' ∪ F) ∩ E_X)) :
    ∃ F' ∈ (branchTree bA bT step s E).nodes, A' ∪ F' ⊆ G ∪ E_X ∧
      ((k : ℝ) + 1) / 4 ≤ potential k ((A' ∪ F') ∩ E_X) := by
  induction s generalizing E with
  | zero => exact absurd (mem_singleton.mp hF ▸ hAE) hnot
  | succ s ih =>
    dsimp only [branchTree] at hF ⊢
    rcases hs : step E with ⟨acc, _ | D⟩ <;> rw [hs] at hF
    · exact absurd (mem_singleton.mp hF ▸ hAE) hnot
    · rcases mem_insert.mp hF with rfl | hmem
      · exact absurd hAE hnot
      · obtain ⟨C, hC, hFC⟩ := mem_biUnion.mp hmem
        have hAEC_sub : A' ∪ (E ∪ C) ⊆ G ∪ E_X :=
          (union_subset_union Subset.rfl (branchTree_subset_of_mem_nodes hFC)).trans hFG
        by_cases hEC_sm : Small k ((A' ∪ (E ∪ C)) ∩ E_X)
        · obtain ⟨F', hF', hF'G, hpot⟩ := ih hEC_sm hFC
          exact ⟨F', mem_insert_of_mem (mem_biUnion.mpr ⟨C, hC, hF'⟩), hF'G, hpot⟩
        · exact ⟨E ∪ C, mem_insert_of_mem (mem_biUnion.mpr ⟨C, hC, mem_branchTree_nodes_self ..⟩),
            hAEC_sub, union_assoc A' E C ▸ potential_ge_of_small_union_or_singleton hk hAE
              (hstep E acc D hs C hC hAEC_sub) (union_assoc A' E C ▸ hEC_sm)⟩

/-- Generic top-level `weightSum` bound over a `biUnion` of sets extending each `B ∈ D₀`. -/
private theorem weightSum_biUnion_le {p M : ℝ} (hp0 : 0 ≤ p) {D₀ : PosDNF n}
    {child : Finset (Edge n) → PosDNF n}
    (hsub : ∀ B ∈ D₀, ∀ x ∈ child B, B ⊆ x)
    (hbound : ∀ B ∈ D₀, ∑ x ∈ child B, p ^ (x \ B).card ≤ M) :
    weightSum p (D₀.biUnion child) ≤ weightSum p D₀ * M := by
  rw [weightSum, weightSum]
  refine ((sum_biUnion_le_of_nonneg D₀ child fun _ _ => pow_nonneg hp0 _).trans
    (sum_le_sum (g := fun B => p ^ B.card * M) fun B hB => ?_)).trans_eq (sum_mul ..).symm
  rw [sum_congr (g := fun x => p ^ B.card * p ^ (x \ B).card) rfl fun x hx => by
    rw [← pow_add, add_comm, card_sdiff_add_card_eq_card (hsub B hB x hx)], ← mul_sum]
  exact mul_le_mul_of_nonneg_left (hbound B hB) (pow_nonneg hp0 _)

/-! ### Canonical positive branching tree (`posBranch`) -/

private def posBranchStep (Ds : List (PosDNF n)) (E : Finset (Edge n)) : Bool × Option (PosDNF n) :=
  match Ds.find? (fun D => !decide (∃ A ∈ D, A ⊆ E)) with
  | none => (true, none)
  | some D => (false, some D)

private abbrev posBranchAux (s : ℕ) (Ds : List (PosDNF n)) (E : Finset (Edge n)) :
    PosBranchOut n :=
  branchTree (fun E => decide (∀ D ∈ Ds, ∃ A ∈ D, A ⊆ E))
    (fun E => !decide (∀ D ∈ Ds, ∃ A ∈ D, A ⊆ E)) (posBranchStep Ds) s E

/-- Top-level positive branching expansion of `⋀_{D ∈ Ds} D` with depth bound `s`. -/
def posBranch (s : ℕ) (Ds : List (PosDNF n)) : PosBranchOut n :=
  posBranchAux s Ds ∅

private theorem posBranchStep_some_spec {Ds : List (PosDNF n)} {E : Finset (Edge n)} {acc : Bool}
    {D : PosDNF n} (hs : posBranchStep Ds E = (acc, some D)) :
    acc = false ∧ D ∈ Ds ∧ ∀ A ∈ D, ¬A ⊆ E := by
  unfold posBranchStep at hs
  cases hf : Ds.find? (fun D => !decide (∃ A ∈ D, A ⊆ E)) with
  | none => simp [hf] at hs
  | some D₀ =>
    rw [hf] at hs
    rcases Prod.mk.inj hs with ⟨rfl, hD⟩
    obtain rfl := Option.some.inj hD
    exact ⟨rfl, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

/-- Every accepted leaf of `posBranch s Ds` is a node of the branching tree. -/
theorem posBranch_accept_subset_nodes (s : ℕ) (Ds : List (PosDNF n)) :
    (posBranch s Ds).accept ⊆ (posBranch s Ds).nodes :=
  (branchTree_subsets s ∅).1

/-- Every truncated leaf of `posBranch s Ds` is a node of the branching tree. -/
theorem posBranch_trunc_subset_nodes (s : ℕ) (Ds : List (PosDNF n)) :
    (posBranch s Ds).trunc ⊆ (posBranch s Ds).nodes :=
  (branchTree_subsets s ∅).2

/-- Soundness of `posBranch`: every accepted term implies every conjunct in `Ds`. -/
theorem posBranch_sound_of_accept {s : ℕ} {Ds : List (PosDNF n)} {G F : Finset (Edge n)}
    (hF : F ∈ (posBranch s Ds).accept) (hFG : F ⊆ G) :
    ∀ D ∈ Ds, D.eval G := fun D hD => by
  have hall : ∀ D ∈ Ds, ∃ A ∈ D, A ⊆ F :=
    (branchTree_mem_accept hF).elim of_decide_eq_true fun h => by
    unfold posBranchStep at h
    cases hf : Ds.find? (fun D => !decide (∃ A ∈ D, A ⊆ F)) with
    | none => exact fun D hD => by simpa using List.find?_eq_none.mp hf D hD
    | some _ => simp [hf] at h
  obtain ⟨A, hA, hAF⟩ := hall D hD
  exact ⟨A, hA, hAF.trans hFG⟩

/-- Completeness of `posBranch`: if every conjunct in `Ds` holds on `G`, then either an accepted
term or a depth-truncated leaf holds on `G`. -/
theorem posBranch_complete {s : ℕ} {Ds : List (PosDNF n)} {G : Finset (Edge n)}
    (hall : ∀ D ∈ Ds, D.eval G) :
    (posBranch s Ds).accept.eval G ∨ (posBranch s Ds).trunc.eval G :=
  (branchTree_complete (P := fun _ => True)
    (bA := fun E => decide (∀ D ∈ Ds, ∃ A ∈ D, A ⊆ E))
    (bT := fun E => !decide (∀ D ∈ Ds, ∃ A ∈ D, A ⊆ E)) (step := posBranchStep Ds)
    (empty_subset G)
    (fun E _ => (em (∀ D ∈ Ds, ∃ A ∈ D, A ⊆ E)).imp (fun h => ⟨decide_eq_true h, trivial⟩)
      fun h => by simp [h])
    (fun E _ => by
      unfold posBranchStep
      cases hf : Ds.find? (fun D => !decide (∃ A ∈ D, A ⊆ E)) with
      | none => exact ⟨rfl, trivial⟩
      | some D₀ => exact Or.inr (hall D₀ (List.mem_of_find?_eq_some hf)))).imp_left
    fun ⟨F, hF, hFG, _⟩ => ⟨F, hF, hFG⟩

/-- Every node of `posBranch s Ds` has size at most `s * r` and lies in `V`. -/
theorem posBranch_nodes_props {s r : ℕ} {V : Finset (Edge n)} {Ds : List (PosDNF n)}
    (hDs : ∀ D ∈ Ds, ∀ A ∈ D, A.card ≤ r ∧ A ⊆ V) :
    ∀ F ∈ (posBranch s Ds).nodes, F.card ≤ s * r ∧ F ⊆ V := fun F hF =>
  let h := branchTree_nodes_props (fun _ _ _ hs => hDs _ (posBranchStep_some_spec hs).2.1)
    (empty_subset V) F hF
  ⟨by simpa using h.2.1, h.2.2⟩

/-- When `Ds` is nonempty and every term of every conjunct is nonempty, every accepted leaf of
`posBranch s Ds` is nonempty. -/
theorem posBranch_accept_nonempty {s : ℕ} {Ds : List (PosDNF n)} (hDs_ne : Ds ≠ [])
    (hne : ∀ D ∈ Ds, ∀ A ∈ D, A.Nonempty) :
    ∀ F ∈ (posBranch s Ds).accept, F.Nonempty := fun F hF => match Ds, hDs_ne, hne, hF with
  | [], h, _, _ => absurd rfl h
  | D₀ :: _, _, hne, hF =>
    let ⟨A, hA, hAF⟩ := posBranch_sound_of_accept hF Subset.rfl D₀ (by simp)
    (hne D₀ (by simp) A hA).mono hAF

/-- Total weight of depth-truncated leaves of `posBranch s Ds` is at most
`(2 ^ (s * r) * γ) ^ s`. -/
theorem posBranch_trunc_weight_le {s r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ)
    {Ds : List (PosDNF n)}
    (hDs : ∀ D ∈ Ds, IsSpread p γ D ∧ ∀ A ∈ D, A.card ≤ r) :
    weightSum p (posBranch s Ds).trunc ≤ ((2 : ℝ) ^ (s * r) * γ) ^ s := by
  simpa [posBranch, posBranchAux, weightSum] using (branchTree_weights_le (s := s) hp0 hγ0
    (fun _ _ _ hs =>
      let ⟨_, hmem, hnot⟩ := posBranchStep_some_spec hs
      ⟨(hDs _ hmem).1, (hDs _ hmem).2, hnot⟩) ∅).1

/-- Total weight of all intermediate nodes of `posBranch s Ds` is at most
`(1 + 2 ^ (s * r) * γ) ^ s`. -/
theorem posBranch_nodes_weight_le {s r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ)
    {Ds : List (PosDNF n)}
    (hDs : ∀ D ∈ Ds, IsSpread p γ D ∧ ∀ A ∈ D, A.card ≤ r) :
    weightSum p (posBranch s Ds).nodes ≤ (1 + (2 : ℝ) ^ (s * r) * γ) ^ s := by
  simpa [posBranch, posBranchAux, weightSum] using (branchTree_weights_le (s := s) hp0 hγ0
    (fun _ _ _ hs =>
      let ⟨_, hmem, hnot⟩ := posBranchStep_some_spec hs
      ⟨(hDs _ hmem).1, (hDs _ hmem).2, hnot⟩) ∅).2

/-- Spreadness of `posBranch s Ds`: if every `D ∈ Ds` is `(p, γ)`-spread with width `≤ r` and
`γ ≤ 1`, then `(posBranch s Ds).accept` is `(p, γ * (2 ^ (2 * s * r + 1)) ^ s)`-spread. -/
theorem posBranch_isSpread {s r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {Ds : List (PosDNF n)}
    (hDs : ∀ D ∈ Ds, IsSpread p γ D ∧ ∀ A ∈ D, A.card ≤ r) :
    IsSpread p (γ * ((2 : ℝ) ^ (2 * s * r + 1)) ^ s) (posBranch s Ds).accept := fun S => by
  by_cases hS : s * r ≤ S.card
  · rw [extSum_eq_zero_of_width (r := s * r) (fun F hF =>
      (posBranch_nodes_props (V := univ) (fun D hD A hA => ⟨(hDs D hD).2 A hA, subset_univ _⟩)
        F (posBranch_accept_subset_nodes s Ds hF)).1) hS]
    positivity
  · refine (branchTree_extSum_le (c := 1) hp0 hγ0 hγ1 le_rfl (fun _ _ _ hs =>
      let ⟨hacc, hmem, _⟩ := posBranchStep_some_spec hs
      ⟨(hDs _ hmem).1, (hDs _ hmem).2, fun ht => absurd (hacc.symm.trans ht) (by decide)⟩)
      ∅ S).trans ?_
    simp only [empty_subset, ↓reduceIte, card_empty, zero_add, empty_sdiff, pow_zero, mul_one]
    gcongr
    · norm_num
    · nlinarith

/-- Shifted prefix `Small k` witness lemma for `posBranch`: if `A'` is `Small k` on `E_X` and every
`D ∈ Ds` satisfies `SmallOn` (or holds on singletons when `k = 3, 4`), then any node
`F ∈ (posBranch s Ds).nodes` with `A' ∪ F ⊆ G ∪ E_X` and `¬Small k ((A' ∪ F) ∩ E_X)` yields a node
`F' ∈ (posBranch s Ds).nodes` with `A' ∪ F' ⊆ G ∪ E_X` and
`potential k ((A' ∪ F') ∩ E_X) ≥ (k + 1) / 4`. -/
theorem posBranch_shifted_exists_high_potential {k s : ℕ} (hk : 3 ≤ k)
    {Ds : List (PosDNF n)} {A' G E_X : Finset (Edge n)}
    (hA' : Small k (A' ∩ E_X))
    (hDs : ∀ D ∈ Ds, ∀ A ∈ D, A ⊆ G ∪ E_X →
      Small k (A ∩ E_X) ∨ ∃ e : Edge n, A = {e})
    {F : Finset (Edge n)} (hF : F ∈ (posBranch s Ds).nodes)
    (hFG : A' ∪ F ⊆ G ∪ E_X) (hnot : ¬Small k ((A' ∪ F) ∩ E_X)) :
    ∃ F' ∈ (posBranch s Ds).nodes, A' ∪ F' ⊆ G ∪ E_X ∧
      ((k : ℝ) + 1) / 4 ≤ potential k ((A' ∪ F') ∩ E_X) :=
  branchTree_exists_high_potential hk (by simpa using hA')
    (fun _ _ _ hs C hC hsub =>
      hDs _ (posBranchStep_some_spec hs).2.1 C hC
        ((subset_union_right.trans subset_union_right).trans hsub))
    hF hFG hnot

/-- Prefix `Small k` witness lemma for `posBranch`: if every `D ∈ Ds` satisfies `SmallOn` (or
holds on singletons when `k = 3, 4`), then any node `F ∈ (posBranch s Ds).nodes` with
`F ⊆ G ∪ E_X` and `¬Small k (F ∩ E_X)` yields a node `F' ∈ (posBranch s Ds).nodes` with
`F' ⊆ G ∪ E_X` and `potential k (F' ∩ E_X) ≥ (k + 1) / 4`. -/
theorem posBranch_exists_high_potential {k s : ℕ} (hk : 3 ≤ k)
    {Ds : List (PosDNF n)} {G E_X : Finset (Edge n)}
    (hDs : ∀ D ∈ Ds, ∀ A ∈ D, A ⊆ G ∪ E_X →
      Small k (A ∩ E_X) ∨ ∃ e : Edge n, A = {e})
    {F : Finset (Edge n)} (hF : F ∈ (posBranch s Ds).nodes)
    (hFG : F ⊆ G ∪ E_X) (hnot : ¬Small k (F ∩ E_X)) :
    ∃ F' ∈ (posBranch s Ds).nodes, F' ⊆ G ∪ E_X ∧
      ((k : ℝ) + 1) / 4 ≤ potential k (F' ∩ E_X) := by
  simpa using posBranch_shifted_exists_high_potential hk (A' := ∅)
    (by simpa using small_empty (by omega)) hDs hF (by simpa using hFG) (by simpa using hnot)

/-! ### Difference expansion (`diffExpand`) for `D₀ ∧ ¬F.eval` -/

private noncomputable def diffExpandStep (F : PairDNF n) (E : Finset (Edge n)) :
    Bool × Option (PosDNF n) :=
  match F.dom.toList.find? (fun A => decide (A ⊆ E ∧ ¬(F.neg A).eval E)) with
  | some A => (false, some (F.neg A))
  | none => (true, some (F.dom.filter (fun A => ¬A ⊆ E)))

private noncomputable abbrev diffExpandAux (s : ℕ) (F : PairDNF n) (E : Finset (Edge n)) :
    PosBranchOut n :=
  branchTree (fun E => decide (∀ A ∈ F.dom, A ⊆ E → (F.neg A).eval E)) (fun _ => true)
    (diffExpandStep F) s E

/-- Top-level expansion of `D₀ ∧ ¬F.eval` starting from `E₀` (typically `E₀ = ∅`). -/
noncomputable def diffExpand (s : ℕ) (D₀ : PosDNF n) (F : PairDNF n) (E₀ : Finset (Edge n) := ∅) :
    PosBranchOut n :=
  ⟨D₀.biUnion (fun B => (diffExpandAux s F (E₀ ∪ B)).accept),
   D₀.biUnion (fun B => (diffExpandAux s F (E₀ ∪ B)).trunc),
   D₀.biUnion (fun B => (diffExpandAux s F (E₀ ∪ B)).nodes)⟩

/-- Convert the accepted sets of `diffExpand` into a `PairDNF` whose negative guards are
`reduceDNF E' F.dom` (so every negative term is nonempty and disjoint from `E'`). -/
@[expose] noncomputable def diffExpandToPairDNF (s : ℕ) (D₀ : PosDNF n) (F : PairDNF n)
    (E₀ : Finset (Edge n) := ∅) : PairDNF n :=
  ⟨(diffExpand s D₀ F E₀).accept, fun E' => reduceDNF E' F.dom⟩

/-- Unpack the `find?` predicate used by `diffExpandStep`. -/
private theorem find?_dom_spec {F : PairDNF n} {E A : Finset (Edge n)}
    (hf : F.dom.toList.find? (fun A => decide (A ⊆ E ∧ ¬(F.neg A).eval E)) = some A) :
    A ∈ F.dom ∧ A ⊆ E ∧ ¬(F.neg A).eval E := by
  have hspec := List.find?_some hf
  simp only [decide_eq_true_eq] at hspec
  exact ⟨mem_toList.mp (List.mem_of_find?_eq_some hf), hspec.1, hspec.2⟩

private theorem diffExpandStep_some_cases {F : PairDNF n} {E : Finset (Edge n)} {acc : Bool}
    {D : PosDNF n} (hs : diffExpandStep F E = (acc, some D)) :
    (∃ A ∈ F.dom, A ⊆ E ∧ ¬(F.neg A).eval E ∧ D = F.neg A) ∨
      D = F.dom.filter (fun A => ¬A ⊆ E) := by
  unfold diffExpandStep at hs
  cases hf : F.dom.toList.find? (fun A => decide (A ⊆ E ∧ ¬(F.neg A).eval E)) with
  | some A =>
    rw [hf] at hs
    obtain ⟨hA, hAE, hnot⟩ := find?_dom_spec hf
    exact Or.inl ⟨A, hA, hAE, hnot, (Option.some.inj (Prod.mk.inj hs).2).symm⟩
  | none => exact Or.inr (Option.some.inj (Prod.mk.inj (hf ▸ hs)).2).symm

private theorem diffExpandStep_spread {r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) {F : PairDNF n}
    (hF : IsSpread p γ F.dom ∧ (∀ A ∈ F.dom, A.card ≤ r) ∧
      ∀ A ∈ F.dom, IsSpread p γ (F.neg A) ∧ ∀ C ∈ F.neg A, C.card ≤ r)
    (E : Finset (Edge n)) (acc : Bool) (D : PosDNF n) (hs : diffExpandStep F E = (acc, some D)) :
    IsSpread p γ D ∧ (∀ C ∈ D, C.card ≤ r) ∧ (∀ C ∈ D, ¬C ⊆ E) := by
  rcases diffExpandStep_some_cases hs with ⟨A, hA, _, hnotE, rfl⟩ | rfl
  · simp only [PosDNF.eval, not_exists, not_and] at hnotE
    exact ⟨(hF.2.2 A hA).1, (hF.2.2 A hA).2, hnotE⟩
  · exact ⟨hF.1.mono_set hp0 (filter_subset _ _), fun A hA => hF.2.1 A (mem_filter.mp hA).1,
      fun _ hA => (mem_filter.mp hA).2⟩

/-- Every accepted leaf of `diffExpand` is a node of the expansion tree. -/
theorem diffExpand_accept_subset_nodes (s : ℕ) (D₀ : PosDNF n) (F : PairDNF n)
    (E₀ : Finset (Edge n) := ∅) :
    (diffExpand s D₀ F E₀).accept ⊆ (diffExpand s D₀ F E₀).nodes :=
  biUnion_subset.mpr fun B hB =>
    (branchTree_subsets s (E₀ ∪ B)).1.trans
      (subset_biUnion_of_mem (fun K => (diffExpandAux s F (E₀ ∪ K)).nodes) hB)

/-- Every truncated leaf of `diffExpand` is a node of the expansion tree. -/
theorem diffExpand_trunc_subset_nodes (s : ℕ) (D₀ : PosDNF n) (F : PairDNF n)
    (E₀ : Finset (Edge n) := ∅) :
    (diffExpand s D₀ F E₀).trunc ⊆ (diffExpand s D₀ F E₀).nodes :=
  biUnion_subset.mpr fun B hB =>
    (branchTree_subsets s (E₀ ∪ B)).2.trans
      (subset_biUnion_of_mem (fun K => (diffExpandAux s F (E₀ ∪ K)).nodes) hB)

/-- Every node of `diffExpand s D₀ F ∅` extends some `B ∈ D₀`, has size at most `r₀ + s * r`, and
lies inside `V`. -/
theorem diffExpand_nodes_props {s r₀ r : ℕ} {V : Finset (Edge n)} {D₀ : PosDNF n} {F : PairDNF n}
    (hD₀ : ∀ B ∈ D₀, B.card ≤ r₀ ∧ B ⊆ V)
    (hF : (∀ A ∈ F.dom, A.card ≤ r ∧ A ⊆ V) ∧
      ∀ A ∈ F.dom, ∀ C ∈ F.neg A, C.card ≤ r ∧ C ⊆ V) :
    ∀ x ∈ (diffExpand s D₀ F ∅).nodes,
      (∃ B ∈ D₀, B ⊆ x) ∧ x.card ≤ r₀ + s * r ∧ x ⊆ V := fun x hx =>
  let ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
  let h := branchTree_nodes_props (fun _ _ _ hs C hC =>
    (diffExpandStep_some_cases hs).elim (fun ⟨A, hA, _, _, hD⟩ => hF.2 A hA C (hD ▸ hC))
      fun hD => hF.1 C (mem_filter.mp (hD ▸ hC)).1) (hD₀ B hB).2 x (empty_union B ▸ hxB)
  ⟨⟨B, hB, h.1⟩, h.2.1.trans (Nat.add_le_add_right (hD₀ B hB).1 _), h.2.2⟩

/-- Soundness of `diffExpandToPairDNF`: whenever `(diffExpandToPairDNF s D₀ F ∅).eval G` holds,
both `D₀.eval G` and `¬F.eval G` hold. -/
theorem diffExpandToPairDNF_eval_sound {s : ℕ} {D₀ : PosDNF n} {F : PairDNF n}
    {G : Finset (Edge n)} (he : (diffExpandToPairDNF s D₀ F ∅).eval G) :
    D₀.eval G ∧ ¬F.eval G := by
  obtain ⟨x, hx, hxG, hno⟩ := he
  obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
  rw [empty_union] at hxB
  have hleaf : ∀ A ∈ F.dom, A ⊆ x → (F.neg A).eval x :=
    (branchTree_mem_accept hxB).elim of_decide_eq_true fun h => by
      unfold diffExpandStep at h
      cases hf : F.dom.toList.find? (fun A => decide (A ⊆ x ∧ ¬(F.neg A).eval x)) with
      | some _ => simp only [hf, Bool.false_eq_true] at h
      | none =>
        exact fun A hA hAx => by
          simpa [hAx] using List.find?_eq_none.mp hf A (mem_toList.mpr hA)
  refine ⟨⟨B, hB, (branchTree_subset_of_mem_nodes ((branchTree_subsets s B).1 hxB)).trans hxG⟩,
    fun ⟨A, hA, hAG, hneg⟩ => if hAx : A ⊆ x then hneg (PosDNF.eval_mono hxG (hleaf A hA hAx))
      else hno ⟨A \ x, mem_image.mpr ⟨A, mem_filter.mpr ⟨hA, hAx⟩, rfl⟩, sdiff_subset.trans hAG⟩⟩

/-- Completeness of `diffExpandToPairDNF`: if `D₀.eval G` and `¬F.eval G`, then either
`(diffExpandToPairDNF s D₀ F ∅).eval G` or a depth-truncated leaf of `diffExpand s D₀ F ∅` holds
on `G`. -/
theorem diffExpandToPairDNF_eval_complete {s : ℕ} {D₀ : PosDNF n} {F : PairDNF n}
    {G : Finset (Edge n)} (hD₀ : D₀.eval G) (hnot : ¬F.eval G) :
    (diffExpandToPairDNF s D₀ F ∅).eval G ∨ (diffExpand s D₀ F ∅).trunc.eval G := by
  obtain ⟨B, hB, hBG⟩ := hD₀
  exact (branchTree_complete (P := fun x => ¬(reduceDNF x F.dom).eval G)
    (bA := fun E => decide (∀ A ∈ F.dom, A ⊆ E → (F.neg A).eval E))
    (bT := fun _ => true) (step := diffExpandStep F) (s := s) hBG
    (fun _ _ => Or.inr rfl)
    (fun E hEG => by
      unfold diffExpandStep
      cases hf : F.dom.toList.find? (fun A => decide (A ⊆ E ∧ ¬(F.neg A).eval E)) with
      | some A =>
        obtain ⟨hA, hAE, _⟩ := find?_dom_spec hf
        exact Or.inr (by_contra fun hc => hnot ⟨A, hA, hAE.trans hEG, hc⟩)
      | none =>
        exact (em ((reduceDNF E F.dom).eval G)).elim (fun ⟨_, hA', hA'G⟩ =>
          let ⟨_, _, A, hAD, hAnE, heq⟩ := mem_reduceDNF_props hA'
          Or.inr ⟨A, mem_filter.mpr ⟨hAD, hAnE⟩,
            (sdiff_le_iff.mp (heq ▸ hA'G)).trans (union_subset hEG Subset.rfl)⟩)
          fun hred => Or.inl ⟨rfl, hred⟩)).imp
    (fun ⟨x, hx, hxG, hno⟩ => ⟨x, mem_biUnion.mpr ⟨B, hB, by simpa using hx⟩, hxG, hno⟩)
    fun ⟨x, hx, hxG⟩ => ⟨x, mem_biUnion.mpr ⟨B, hB, by simpa using hx⟩, hxG⟩

/-- Spreadness of `(diffExpand s D₀ F ∅).accept`. -/
theorem diffExpand_isSpread {s r₀ r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {D₀ : PosDNF n} (hD₀ : IsSpread p γ D₀ ∧ ∀ B ∈ D₀, B.card ≤ r₀)
    {F : PairDNF n}
    (hF : IsSpread p γ F.dom ∧ (∀ A ∈ F.dom, A.card ≤ r) ∧
      ∀ A ∈ F.dom, IsSpread p γ (F.neg A) ∧ ∀ C ∈ F.neg A, C.card ≤ r) :
    IsSpread p (γ * ((2 : ℝ) ^ (2 * (r₀ + s * r) + 2)) ^ (s + 1))
      (diffExpand s D₀ F ∅).accept := fun S => by
  by_cases hS : r₀ + s * r ≤ S.card
  · rw [extSum_eq_zero_of_width (r := r₀ + s * r) (fun x hx =>
      (diffExpand_nodes_props (V := univ) (fun B hB => ⟨hD₀.2 B hB, subset_univ _⟩)
        ⟨fun A hA => ⟨hF.2.1 A hA, subset_univ _⟩,
         fun A hA C hC => ⟨(hF.2.2 A hA).2 C hC, subset_univ _⟩⟩
        x (diffExpand_accept_subset_nodes s D₀ F ∅ hx)).2.1) hS]
    positivity
  · set K := (2 : ℝ) ^ (2 * (r₀ + s * r) + 2)
    refine ((by simpa only [diffExpand, empty_union] using
        extSum_biUnion_le hp0 D₀ (fun B => (diffExpandAux s F B).accept) S) :
        extSum p (diffExpand s D₀ F ∅).accept S ≤ _).trans
      ((sum_extSum_branch_le (E := ∅) (S := S) (K := K ^ s) (M := K) hp0 hγ0 hγ1 (by positivity)
        hD₀.1 (fun B hB => (branchTree_extSum_le (c := 2) hp0 hγ0 hγ1 (by omega)
          (fun E acc D hs =>
            let ⟨hDs, hDr, _⟩ := diffExpandStep_spread hp0 hF E acc D hs
            ⟨hDs, hDr, fun _ => le_rfl⟩) B S).trans <| by
          have := hD₀.2 B hB
          have : 0 ≤ if B ⊆ S then γ else 1 := by split_ifs <;> linarith
          simp only [empty_union]
          dsimp only [K]
          gcongr
          · norm_num
          · omega)
        (fun _ => pow_succ' (2 : ℝ) S.card ▸ pow_le_pow_right₀ (by norm_num) (by omega))
        (fun h => absurd (empty_subset S) h)).trans_eq <| by
          simp only [empty_subset, ↓reduceIte, empty_sdiff, card_empty, pow_zero, mul_one,
            pow_succ', mul_assoc])

/-- Total weight of depth-truncated leaves of `diffExpand s D₀ F ∅`. -/
theorem diffExpand_trunc_weight_le {s r₀ r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ)
    {D₀ : PosDNF n} (hD₀ : ∀ B ∈ D₀, B.card ≤ r₀)
    {F : PairDNF n}
    (hF : IsSpread p γ F.dom ∧ (∀ A ∈ F.dom, A.card ≤ r) ∧
      ∀ A ∈ F.dom, IsSpread p γ (F.neg A) ∧ ∀ C ∈ F.neg A, C.card ≤ r) :
    weightSum p (diffExpand s D₀ F ∅).trunc ≤
      weightSum p D₀ * ((2 : ℝ) ^ (r₀ + s * r) * γ) ^ s := by
  simpa only [diffExpand, empty_union] using weightSum_biUnion_le hp0
    (fun _ _ _ hx => branchTree_subset_of_mem_nodes ((branchTree_subsets s _).2 hx))
    fun B hB => (branchTree_weights_le hp0 hγ0 (diffExpandStep_spread hp0 hF) B).1.trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (hD₀ B hB) _)) hγ0) s)

/-- Total weight of all intermediate nodes of `diffExpand s D₀ F ∅`. -/
theorem diffExpand_nodes_weight_le {s r₀ r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ)
    {D₀ : PosDNF n} (hD₀ : ∀ B ∈ D₀, B.card ≤ r₀)
    {F : PairDNF n}
    (hF : IsSpread p γ F.dom ∧ (∀ A ∈ F.dom, A.card ≤ r) ∧
      ∀ A ∈ F.dom, IsSpread p γ (F.neg A) ∧ ∀ C ∈ F.neg A, C.card ≤ r) :
    weightSum p (diffExpand s D₀ F ∅).nodes ≤
      weightSum p D₀ * (1 + (2 : ℝ) ^ (r₀ + s * r) * γ) ^ s := by
  simpa only [diffExpand, empty_union] using weightSum_biUnion_le hp0
    (fun _ _ _ hx => branchTree_subset_of_mem_nodes hx)
    fun B hB => (branchTree_weights_le hp0 hγ0 (diffExpandStep_spread hp0 hF) B).2.trans
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (hD₀ B hB) _)) hγ0)) s)

/-- Well-formedness of `diffExpandToPairDNF`: if `D₀` is bounded and spread and `F` is well-formed
with `γ ≤ 1`, then `diffExpandToPairDNF s D₀ F ∅` is well-formed with width `max (r₀ + s * r) r`
and spread `γ * (2 ^ (2 * (r₀ + s * r) + 2)) ^ (s + 1)`. -/
theorem PairDNF.wellFormed_diffExpandToPairDNF {s r₀ r : ℕ} {V : Finset (Edge n)} {p γ : ℝ}
    (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {D₀ : PosDNF n} (hD₀b : D₀.BoundedIn V r₀) (hD₀s : IsSpread p γ D₀)
    {F : PairDNF n} (hF : F.WellFormed V p γ r) :
    (diffExpandToPairDNF s D₀ F ∅).WellFormed V p
      (γ * ((2 : ℝ) ^ (2 * (r₀ + s * r) + 2)) ^ (s + 1)) (max (r₀ + s * r) r) :=
  have hnp : ∀ x ∈ (diffExpand s D₀ F ∅).accept,
      (∃ B ∈ D₀, B ⊆ x) ∧ x.card ≤ r₀ + s * r ∧ x ⊆ V := fun x hx =>
    diffExpand_nodes_props (fun B hB => ⟨(hD₀b B hB).2.1, (hD₀b B hB).2.2⟩)
      ⟨fun A hA => ⟨(hF.1 A hA).2.1, (hF.1 A hA).2.2⟩,
       fun A hA C hC => ⟨((hF.2.2 A hA).1 C hC).2.1, ((hF.2.2 A hA).1 C hC).2.2⟩⟩
      x (diffExpand_accept_subset_nodes s D₀ F ∅ hx)
  ⟨fun x hx => let ⟨⟨B, hB, hBx⟩, hxc, hxV⟩ := hnp x hx
      ⟨(hD₀b B hB).1.mono hBx, hxc.trans (le_max_left _ _), hxV⟩,
    diffExpand_isSpread hp0 hγ0 hγ1 ⟨hD₀s, fun B hB => (hD₀b B hB).2.1⟩
      ⟨hF.2.1, fun A hA => (hF.1 A hA).2.1,
       fun A hA => ⟨(hF.2.2 A hA).2.1, fun C hC => ((hF.2.2 A hA).1 C hC).2.1⟩⟩,
    fun x hx => ⟨fun _ hB' => by
        obtain ⟨hne, _, A, hA, _, rfl⟩ := mem_reduceDNF_props hB'
        exact ⟨hne, ((card_le_card sdiff_subset).trans (hF.1 A hA).2.1).trans (le_max_right _ _),
          sdiff_subset.trans (hF.1 A hA).2.2⟩,
      (isSpread_reduceDNF hp0 hγ0 hF.2.1 x).mono_gamma <|
        (mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          ((hnp x hx).2.1.trans (by omega : r₀ + s * r ≤ 2 * (r₀ + s * r) + 2))).trans_eq
          (pow_one _).symm).trans
          (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (Nat.succ_pos s)))
          hγ0).trans_eq (mul_comm _ γ),
      fun _ hB' => (mem_reduceDNF_props hB').2.1⟩⟩

/-- `SmallOn` preservation for `diffExpandToPairDNF`: if every active node of `diffExpand` on
`G ∪ E_X` is `Small k` on `E_X` and `F.dom` is `SmallOn`, then `diffExpandToPairDNF` is
`PairDNF.SmallOn`. -/
theorem PairDNF.smallOn_diffExpandToPairDNF_of_nodes {k s : ℕ} {D₀ : PosDNF n} {F : PairDNF n}
    {G E_X : Finset (Edge n)}
    (hnodes : RossmanClique.SmallOn k G E_X (diffExpand s D₀ F ∅).nodes)
    (hFdom : RossmanClique.SmallOn k G E_X F.dom) :
    (diffExpandToPairDNF s D₀ F ∅).SmallOn k G E_X :=
  ⟨fun x hx hxG => hnodes x (diffExpand_accept_subset_nodes s D₀ F ∅ hx) hxG,
    fun _ _ hxG _ hB' hB'G => let ⟨_, _, A, hA, _, h⟩ := mem_reduceDNF_props hB'
      h ▸ (hFdom A hA ((sdiff_le_iff.mp (h ▸ hB'G)).trans (union_subset hxG Subset.rfl))).mono
        (inter_subset_inter sdiff_subset Subset.rfl)⟩

/-- Prefix `Small k` witness lemma for `diffExpand`: if `D₀` and `F` satisfy `SmallOn`, then any
node `x ∈ (diffExpand s D₀ F ∅).nodes` with `x ⊆ G ∪ E_X` and `¬Small k (x ∩ E_X)` yields a node
`x' ∈ (diffExpand s D₀ F ∅).nodes` with `x' ⊆ G ∪ E_X` and `potential k (x' ∩ E_X) ≥ (k + 1) / 4`.
-/
theorem diffExpand_exists_high_potential {k s : ℕ} (hk : 3 ≤ k)
    {D₀ : PosDNF n} {F : PairDNF n} {G E_X : Finset (Edge n)}
    (hD₀ : SmallOn k G E_X D₀) (hF : F.SmallOn k G E_X)
    {x : Finset (Edge n)} (hx : x ∈ (diffExpand s D₀ F ∅).nodes)
    (hxG : x ⊆ G ∪ E_X) (hnot : ¬Small k (x ∩ E_X)) :
    ∃ x' ∈ (diffExpand s D₀ F ∅).nodes, x' ⊆ G ∪ E_X ∧
      ((k : ℝ) + 1) / 4 ≤ potential k (x' ∩ E_X) :=
  let ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
  let ⟨x', hx', hx'G, hpot⟩ := branchTree_exists_high_potential (A' := ∅) hk
    (by simpa using hD₀ B hB ((branchTree_subset_of_mem_nodes (empty_union B ▸ hxB)).trans hxG))
    (fun E' _ _ hs C hC hsub =>
      (diffExpandStep_some_cases hs).elim
        (fun ⟨A, hA, hAE', _, hD⟩ => Or.inl (hF.2 A hA
          (hAE'.trans (subset_union_left.trans (empty_union (E' ∪ C) ▸ hsub))) C (hD ▸ hC)
          (subset_union_right.trans (empty_union (E' ∪ C) ▸ hsub))))
        fun hD => Or.inl (hF.1 C (mem_filter.mp (hD ▸ hC)).1
          (subset_union_right.trans (empty_union (E' ∪ C) ▸ hsub))))
    (empty_union B ▸ hxB) (by simpa using hxG) (by simpa using hnot)
  ⟨x', mem_biUnion.mpr ⟨B, hB, by simpa using hx'⟩, by simpa using hx'G, by simpa using hpot⟩

end Cslib.Circuits.Boolean.RossmanClique
