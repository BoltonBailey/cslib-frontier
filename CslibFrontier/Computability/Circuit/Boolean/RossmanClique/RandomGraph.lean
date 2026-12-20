/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Clique
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Density
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős–Rényi random graphs, bitstring encodings, and planted-clique bounds

Built on the shared finite-subset Bernoulli product measure and slice-probability library
`CslibFrontier.Foundations.Combinatorics.BernoulliSubset`, this module provides the graph- and
clique-specific probability interface for Rossman's `k`-clique lower bound [Rossman2008]:

* `toBitString` / `ofBitString`: equivalence between edge sets `Finset (Edge n)` and circuit
  inputs `BitString (edgeCount n)`.
* `plantClique`: planting a complete graph on a vertex subset `X` into an edge set `G`.
* `fullBernProb_clique_le`: at the critical threshold `p = n ^ (-2 / (k - 1))`,
  `Pr[clique n k G = true] ≤ 1 / k!`.
* `bernExpect_sliceProb_subset_plant_le`, `prob_subset_plant_le_of_potential`: change-of-measure
  bounds for `F ⊆ G ∪ cliqueEdges X` under `G ~ Bern(p)^⊗cliqueEdges V` and uniform `k`-clique
  vertex set `X ⊆ U`.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.toBitString`, `ofBitString`: equivalence between edge sets
  `Finset (Edge n)` and circuit inputs `BitString (edgeCount n)`.
* `Cslib.Circuits.Boolean.RossmanClique.plantClique`: union of an edge set with `cliqueEdges X`.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.clique_toBitString_plantClique`: planting a `k`-set yields
  a `k`-clique.
* `Cslib.Circuits.Boolean.RossmanClique.clique_toBitString_iff`: characterization of `clique n k`
  in terms of `cliqueEdges X ⊆ G`.
* `Cslib.Circuits.Boolean.RossmanClique.fullBernProb_clique_le`: at `p = n ^ (-2 / (k - 1))`,
  `bernProb univ p (fun G => clique n k (toBitString G) = true) ≤ 1 / k!`.
* `Cslib.Circuits.Boolean.RossmanClique.bernExpect_sliceProb_subset_plant_le`,
  `Cslib.Circuits.Boolean.RossmanClique.prob_subset_plant_le_of_potential`: planted-clique
  containment bounds via the threshold potential.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset

variable {n : ℕ}

/-! ### Bitstring encoding and planted cliques -/

/-- Convert an edge set `G : Finset (Edge n)` to its circuit input bitstring. -/
noncomputable def toBitString (G : Finset (Edge n)) : BitString (edgeCount n) :=
  fun i => decide ((edgeEquiv n).symm i ∈ G)

/-- Convert a circuit input bitstring to its edge set `Finset (Edge n)`. -/
noncomputable def ofBitString (x : BitString (edgeCount n)) : Finset (Edge n) :=
  univ.filter fun e => x (edgeEquiv n e) = true

/-- Reading `toBitString G` at `edgeEquiv n e` decides membership `e ∈ G`. -/
@[simp] theorem toBitString_edgeEquiv (G : Finset (Edge n)) (e : Edge n) :
    toBitString G (edgeEquiv n e) = decide (e ∈ G) := by
  simp [toBitString]

/-- `ofBitString` is a left inverse to `toBitString`. -/
@[simp] theorem ofBitString_toBitString (G : Finset (Edge n)) :
    ofBitString (toBitString G) = G := by
  ext e
  simp [ofBitString, toBitString]

/-- `toBitString` is a left inverse to `ofBitString`. -/
@[simp] theorem toBitString_ofBitString (x : BitString (edgeCount n)) :
    toBitString (ofBitString x) = x := by
  funext i
  simp [toBitString, ofBitString]

/-- Plant the complete graph on `X` into the edge set `G`. -/
@[expose] def plantClique (G : Finset (Edge n)) (X : Finset (Fin n)) : Finset (Edge n) :=
  G ∪ cliqueEdges X

/-- Planting a `k`-element vertex set always yields a graph with a `k`-clique. -/
theorem clique_toBitString_plantClique {k : ℕ} (G : Finset (Edge n))
    {X : Finset (Fin n)} (hX : X.card = k) :
    clique n k (toBitString (plantClique G X)) = true := by
  refine decide_eq_true ⟨X, hX, fun e he => ?_⟩
  simp only [toBitString_edgeEquiv, decide_eq_true_eq, plantClique, mem_union, mem_cliqueEdges]
  exact Or.inr he

/-- If `G` has a `k`-clique, some `k`-set `X` has `cliqueEdges X ⊆ G`. -/
theorem clique_toBitString_iff {k : ℕ} (G : Finset (Edge n)) :
    clique n k (toBitString G) = true ↔
      ∃ X ∈ (univ : Finset (Fin n)).powersetCard k, cliqueEdges X ⊆ G := by
  simp only [clique, decide_eq_true_iff, Clique.Contains, toBitString_edgeEquiv,
    mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨X, hX, h⟩
    exact ⟨X, hX, fun e he => h e (mem_cliqueEdges.mp he)⟩
  · rintro ⟨X, hX, h⟩
    exact ⟨X, hX, fun e he => h (mem_cliqueEdges.mpr he)⟩

/-- At the critical threshold `p = n ^ (-cliqueAlpha k)`, the probability that `G(n, p)` contains
a `k`-clique is at most `1 / k!`. -/
theorem fullBernProb_clique_le {k : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    bernProb (univ : Finset (Edge n)) ((n : ℝ) ^ (-cliqueAlpha k))
      (fun G => clique n k (toBitString G) = true) ≤ 1 / (k.factorial : ℝ) := by
  set p : ℝ := (n : ℝ) ^ (-cliqueAlpha k)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp0 : 0 ≤ p := Real.rpow_nonneg hn_pos.le _
  have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_one
    (neg_nonpos.mpr (cliqueAlpha_pos hk).le)
  have h1 : bernProb (univ : Finset (Edge n)) p (fun G => clique n k (toBitString G) = true) ≤
      ∑ X ∈ (univ : Finset (Fin n)).powersetCard k,
        bernProb (univ : Finset (Edge n)) p (fun G => cliqueEdges X ⊆ G) := by
    calc bernProb (univ : Finset (Edge n)) p (fun G => clique n k (toBitString G) = true)
        ≤ bernProb (univ : Finset (Edge n)) p
            (fun G => ∃ X ∈ (univ : Finset (Fin n)).powersetCard k, cliqueEdges X ⊆ G) :=
          bernProb_mono hp0 hp1 fun G _ hG => (clique_toBitString_iff G).mp hG
      _ ≤ _ := bernProb_exists_le _ univ hp0 hp1 _
  refine h1.trans ?_
  have hterm : ∀ X ∈ (univ : Finset (Fin n)).powersetCard k,
      bernProb (univ : Finset (Edge n)) p (fun G => cliqueEdges X ⊆ G) = ((n : ℝ) ^ k)⁻¹ := by
    intro X hX
    have hcard : X.card = k := (mem_powersetCard.mp hX).2
    rw [bernProb_subset (subset_univ _), card_cliqueEdges, hcard]
    simp only [p]
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-cliqueAlpha k)), ← Real.rpow_mul hn_pos.le,
      neg_mul, cliqueAlpha_mul_choose_two k hk, Real.rpow_neg hn_pos.le, Real.rpow_natCast]
  rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  calc (n.choose k : ℝ) * ((n : ℝ) ^ k)⁻¹
      ≤ ((n : ℝ) ^ k / (k.factorial : ℝ)) * ((n : ℝ) ^ k)⁻¹ :=
        mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div (α := ℝ) k n) (by positivity)
    _ = 1 / (k.factorial : ℝ) := by
        have hnk : (n : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hnk]

/-! ### Planted-clique containment bounds -/

/-- General planted-containment probability bound on `s = cliqueEdges V` with `X` uniform in
`U.powersetCard k` (`U ⊆ V`, `k ≤ #U`): summing over `B = F ∩ cliqueEdges X` satisfying a predicate
`cond : Finset (Edge n) → Prop`. -/
theorem bernExpect_sliceProb_subset_plant_le
    {V U : Finset (Fin n)} {k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hk : k ≤ U.card) {F : Finset (Edge n)} (hFV : F ⊆ cliqueEdges V)
    (cond : Finset (Edge n) → Prop) [DecidablePred cond] :
    bernExpect (cliqueEdges V) p (fun G =>
      sliceProb U k fun X => F ⊆ G ∪ cliqueEdges X ∧ cond (F ∩ cliqueEdges X)) ≤
      ∑ B ∈ F.powerset.filter (fun B => (verts B).card ≤ k ∧ cond B),
        ((k : ℝ) / (U.card : ℝ)) ^ (verts B).card * p ^ (F \ B).card := by
  have hpt : ∀ G : Finset (Edge n),
      sliceProb U k (fun X => F ⊆ G ∪ cliqueEdges X ∧ cond (F ∩ cliqueEdges X)) ≤
        ∑ B ∈ F.powerset.filter (fun B => (verts B).card ≤ k ∧ cond B),
          (if F \ B ⊆ G then (1 : ℝ) else 0) *
            sliceProb U k (fun X => verts B ⊆ X) := by
    intro G
    unfold sliceProb
    have hmul : ∀ B, (if F \ B ⊆ G then (1 : ℝ) else 0) *
        ((((U.powersetCard k).filter (verts B ⊆ ·)).card : ℝ) / (U.card.choose k : ℝ)) =
        (if F \ B ⊆ G then (((U.powersetCard k).filter (verts B ⊆ ·)).card : ℝ) else 0) /
          (U.card.choose k : ℝ) := by
      intro B; split_ifs <;> ring
    simp_rw [hmul, div_eq_mul_inv]
    rw [← Finset.sum_mul]
    gcongr
    have hcov : (U.powersetCard k).filter
        (fun X => F ⊆ G ∪ cliqueEdges X ∧ cond (F ∩ cliqueEdges X)) ⊆
        (F.powerset.filter (fun B => (verts B).card ≤ k ∧ cond B)).biUnion fun B =>
          if F \ B ⊆ G then (U.powersetCard k).filter (verts B ⊆ ·) else ∅ := by
      intro X hX
      simp only [mem_filter, mem_powersetCard] at hX
      set B := F ∩ cliqueEdges X
      refine mem_biUnion.mpr ⟨B, ?_, ?_⟩
      · simp only [mem_filter, mem_powerset]
        have hBX : verts B ⊆ X := subset_cliqueEdges_iff.mp inter_subset_right
        exact ⟨inter_subset_left, (card_le_card hBX).trans_eq hX.1.2, hX.2.2⟩
      · have hFB : F \ B ⊆ G := by
          intro e he
          simp only [mem_sdiff, B, mem_inter] at he
          rcases mem_union.mp (hX.2.1 he.1) with hG | hCX
          · exact hG
          · exact absurd ⟨he.1, hCX⟩ he.2
        simp only [hFB, ↓reduceIte, mem_filter, mem_powersetCard]
        exact ⟨hX.1, subset_cliqueEdges_iff.mp inter_subset_right⟩
    have hcard := (card_le_card hcov).trans card_biUnion_le
    refine (Nat.cast_le.mpr hcard).trans_eq ?_
    rw [Nat.cast_sum]
    exact sum_congr rfl fun B _ => by split_ifs <;> simp
  calc bernExpect (cliqueEdges V) p (fun G =>
        sliceProb U k fun X => F ⊆ G ∪ cliqueEdges X ∧ cond (F ∩ cliqueEdges X))
      ≤ bernExpect (cliqueEdges V) p (fun G =>
          ∑ B ∈ F.powerset.filter (fun B => (verts B).card ≤ k ∧ cond B),
            (if F \ B ⊆ G then (1 : ℝ) else 0) *
              sliceProb U k (fun X => verts B ⊆ X)) :=
        bernExpect_le_bernExpect hp0.le hp1 fun G _ => hpt G
    _ = ∑ B ∈ F.powerset.filter (fun B => (verts B).card ≤ k ∧ cond B),
          sliceProb U k (fun X => verts B ⊆ X) * p ^ (F \ B).card := by
        rw [bernExpect_sum]
        refine sum_congr rfl fun B _ => ?_
        have hcongr : bernExpect (cliqueEdges V) p (fun G =>
            (if F \ B ⊆ G then (1 : ℝ) else 0) * sliceProb U k (fun X => verts B ⊆ X)) =
            sliceProb U k (fun X => verts B ⊆ X) *
              bernProb (cliqueEdges V) p (fun G => F \ B ⊆ G) := by
          rw [bernProb, ← bernExpect_mul_const]
          exact bernExpect_congr fun R _ => by by_cases h : F \ B ⊆ R <;> simp [h]
        rw [hcongr, bernProb_subset (sdiff_subset.trans hFV)]
    _ ≤ _ := by
        refine sum_le_sum fun B hB => ?_
        have hBk : (verts B).card ≤ k := (mem_filter.mp hB).2.1
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0.le _)
        simpa [hBk] using sliceProb_subset_le U (verts B) hk

/-- Termwise potential bound used inside `prob_subset_plant_le_of_potential`. -/
private theorem planted_term_le_of_potential {k : ℕ} {β Φ₀ : ℝ} {U : Finset (Fin n)}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (hβ : 0 ≤ β)
    (hU : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - β) ≤ (U.card : ℝ))
    {F B : Finset (Edge n)} (hBF : B ⊆ F) (hBk : (verts B).card ≤ k)
    (hΦ : Φ₀ ≤ potential k B) :
    ((k : ℝ) / (U.card : ℝ)) ^ (verts B).card *
        ((n : ℝ) ^ (-cliqueAlpha k)) ^ (F \ B).card ≤
      (2 * (k : ℝ)) ^ k * (n : ℝ) ^ (β * (k : ℝ) - Φ₀) *
        ((n : ℝ) ^ (-cliqueAlpha k)) ^ F.card := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := lt_of_lt_of_le (by positivity) hU
  set v : ℕ := (verts B).card
  set p : ℝ := (n : ℝ) ^ (-cliqueAlpha k)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hrat : (k : ℝ) / (U.card : ℝ) ≤ (2 * (k : ℝ)) * (n : ℝ) ^ (-(1 - β)) := by real_log [hU]
  have hpow1 : ((k : ℝ) / (U.card : ℝ)) ^ v ≤
      (2 * (k : ℝ)) ^ v * (n : ℝ) ^ (-(v : ℝ) + β * (v : ℝ)) := by
    real_log [hrat, Nat.cast_nonneg (α := ℝ) v]
  have h2k : (2 * (k : ℝ)) ^ v ≤ (2 * (k : ℝ)) ^ k := by
    refine pow_le_pow_right₀ ?_ hBk
    cast_linarith [hk]
  have hexp : -(v : ℝ) + β * (v : ℝ) + cliqueAlpha k * (B.card : ℝ) ≤ β * (k : ℝ) - Φ₀ := by
    have hvr : (v : ℝ) ≤ (k : ℝ) := by exact_mod_cast hBk
    rw [potential] at hΦ
    have : β * (v : ℝ) ≤ β * (k : ℝ) := mul_le_mul_of_nonneg_left hvr hβ
    linarith
  have hpF : p ^ (F \ B).card = (n : ℝ) ^ (cliqueAlpha k * (B.card : ℝ)) * p ^ F.card := by
    rw [← card_sdiff_add_card_eq_card hBF]
    real_log [p]
  rw [hpF]
  real_log [hpow1, h2k]

/-- Concise planted containment bound when every matching `B` satisfies `Φ₀ ≤ potential k B`. -/
theorem prob_subset_plant_le_of_potential {V U : Finset (Fin n)} {k : ℕ} {β Φ₀ : ℝ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (hβ : 0 ≤ β) (hkU : k ≤ U.card)
    (hU : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - β) ≤ (U.card : ℝ))
    {F : Finset (Edge n)} (hFV : F ⊆ cliqueEdges V)
    (cond : Finset (Edge n) → Prop) [DecidablePred cond]
    (hcond : ∀ B ⊆ F, (verts B).card ≤ k → cond B → Φ₀ ≤ potential k B) :
    bernExpect (cliqueEdges V) ((n : ℝ) ^ (-cliqueAlpha k)) (fun G =>
      sliceProb U k fun X => F ⊆ G ∪ cliqueEdges X ∧ cond (F ∩ cliqueEdges X)) ≤
      (2 : ℝ) ^ F.card * (2 * (k : ℝ)) ^ k * (n : ℝ) ^ (β * (k : ℝ) - Φ₀) *
        ((n : ℝ) ^ (-cliqueAlpha k)) ^ F.card := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp0 : 0 < (n : ℝ) ^ (-cliqueAlpha k) := Real.rpow_pos_of_pos hn_pos _
  have hp1 : (n : ℝ) ^ (-cliqueAlpha k) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn_one (neg_nonpos.mpr (cliqueAlpha_pos hk).le)
  refine (bernExpect_sliceProb_subset_plant_le hp0 hp1 hkU hFV cond).trans ?_
  calc ∑ B ∈ F.powerset.filter (fun B => (verts B).card ≤ k ∧ cond B),
        ((k : ℝ) / (U.card : ℝ)) ^ (verts B).card *
          ((n : ℝ) ^ (-cliqueAlpha k)) ^ (F \ B).card
      ≤ ∑ _B ∈ F.powerset.filter (fun B => (verts B).card ≤ k ∧ cond B),
          ((2 * (k : ℝ)) ^ k * (n : ℝ) ^ (β * (k : ℝ) - Φ₀) *
            ((n : ℝ) ^ (-cliqueAlpha k)) ^ F.card) := by
          refine sum_le_sum fun B hB => ?_
          simp only [mem_filter, mem_powerset] at hB
          exact planted_term_le_of_potential hn hk hβ hU hB.1 hB.2.1
            (hcond B hB.1 hB.2.1 hB.2.2)
    _ ≤ (2 : ℝ) ^ F.card * ((2 * (k : ℝ)) ^ k * (n : ℝ) ^ (β * (k : ℝ) - Φ₀) *
          ((n : ℝ) ^ (-cliqueAlpha k)) ^ F.card) := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (F.powerset.filter (fun B => (verts B).card ≤ k ∧ cond B)).card ≤ 2 ^ F.card :=
            (card_filter_le _ _).trans_eq (card_powerset F)
          exact_mod_cast this
    _ = _ := by ring

end Cslib.Circuits.Boolean.RossmanClique
