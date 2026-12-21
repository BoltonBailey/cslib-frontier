/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.CellProbe.HardDist
public import CslibFrontier.DataStructure.Dictionary.CellProbe.MetaTree
public import CslibFrontier.Foundations.Combinatorics.Hypergeometric.IntersectionTail -- shake: keep
public import CslibFrontier.Foundations.Data.Finset.OrderEmb
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Tactic.UniformRelabel

/-!
# Single-Level Qualification, Capped Consistency, and Binomial Log Estimates

Single-level segment qualification and consistency predicates, Claim 4.1's good-segment expectation
lower bound, candidate segment simulations, global-value `HardKeyValSeed` seeds, and binomial
logarithm estimates from Sections 4–5 and 8 of Li, Liang, Yu, and Zhou ([LiLiangYuZhou2023];
locators follow `arXiv:2306.02253v3`, printed page `p` = PDF page `p + 1`).

Pinned source: [LiLiangYuZhou2023] (`arXiv:2306.02253v3`), Section 4.2, pp. 14–16 (PDF pp. 15–17);
Section 4.3, Claim 4.1, Eq. (5), Definition 4.3, p. 17 (PDF p. 18), Claim 4.2, pp. 17–18 (PDF
pp. 18–19), and Claim 4.6, Eq. (7), p. 19 (PDF p. 20); Section 5.1, Step 1, p. 22 (PDF p. 23);
Section 5.2, Eq. (11) and binomial log bounds, pp. 24–25 (PDF pp. 25–26); Section 8, p. 28 (PDF
p. 29).

Original formalization adaptation (`c = 1` deterministic probe cap): `MetaTree.IsGoodSeg`,
`IsQualified`, and `IsCappedConsistent` include `|S_A| ≤ m * t` and `|S_B| ≤ m * t` to prevent
`{W = 1}` conditional probe inflation in Eq. (11), adding at most `λ_{ℓ+1} / 16` failure mass via
Markov's inequality on `nodeProbes` so Claim 4.1 (`λ_{ℓ+1} / 4`) and Eq. (11) (`2 (β + 1) m t`)
hold.

## Main definitions

* `IsQualified`, `IsCappedConsistent`, `MetaTree.IsGoodSeg`: probe-capped qualification,
  consistency, and good child-segment predicates.
* `candidateQueryDeleteInsertOps`, `candidateDeleteInsertOps`, `HardKeyValSeed`,
  `modeStride`, `modeHorizon`, `modeDist`, `HardKeyValSeed.modeOps`,
  `HardKeyValSeed.modeCandidateOps`: candidate segment simulations, global-value seeds, and
  mode-parametric (`withQueries : Bool`) hard sequences.

## Main results

* `MetaTree.isQualified_elemSlice_of_isGoodSeg`, `IsQualified.isCappedConsistent`,
  `MetaTree.quarter_fanout_le_sum_prob_isGoodSeg`: qualification, consistency, and Claim 4.1.
* `insertQueryDeleteDist_eq_bind_keyVals`, `insertDeleteDist_eq_bind_keyVals`,
  `map_ops_uniformOfFintype_hardKeyValSeed`, `map_modeOps_uniformOfFintype_hardKeyValSeed`,
  `HardKeyValSeed.run_take_modeOps_fst`, `HardKeyValSeed.windowDict_eq_ite`,
  `HardKeyValSeed.decodeDict_memAt_modeOps`, `HardKeyValSeed.activeKeys_add`, `dom_ite_eq`,
  `card_activeKeys`, `card_insertedSet`, `card_deletedSet`, `segDeletedKeys_subset_activeKeys`,
  `disjoint_insertedSet_activeKeys`: global-value reparametrization, seed-window geometry, and
  decoded prefix-state characterizations of `insertQueryDeleteDist` and `insertDeleteDist`.

## References

* [T. Li, J. Liang, H. Yu and R. Zhou, *Tight Cell-Probe Lower Bounds for Dynamic Succinct
  Dictionaries*][LiLiangYuZhou2023], Sections 4.2, 4.3, 5.1, 5.2, and 8 (`arXiv:2306.02253v3`).
-/

public section

namespace Cslib.DataStructure.Dictionary.CellProbe

open Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.Probability
open Finset (orderSubset orderSubset_apply image_orderSubset
  orderSubset_eq_of_embSetPermEquiv_fst embSetPermEquiv
  embSetPermEquiv_symm_apply embSetPermEquiv_fst)
open scoped BigOperators ENNReal

/-! ### Qualification, `c = 1` capped consistency, and Claim 4.1 -/

section Qualification

variable {Op : Type*} {Result : Op → Type} {cells w : ℕ}

/-- Bob's candidate-segment qualification predicate ([LiLiangYuZhou2023], Section 4.2, pp. 15–16 /
PDF pp. 16–17, adapted with the deterministic `|S_B| ≤ m * t` probe cap). -/
@[expose] def IsQualified (D : IndexedScheme Op Result cells w) (step₀ : ℕ)
    (C_bef C_end : Mem cells w) (γ : ℝ) (m : ℕ) (t : ℝ) (ops_B : List Op) : Prop :=
  let S_B := D.probedCellsInterval step₀ C_bef ops_B
  let C_B := (D.runInterval step₀ C_bef ops_B).2
  (((S_B.filter fun j => C_B j ≠ C_end j).card : ℕ) : ℝ) ≤ γ * (m : ℝ) / 2 ∧
    ((S_B.card : ℕ) : ℝ) ≤ (m : ℝ) * t

/-- Probe-capped consistency between two candidate segment executions ([LiLiangYuZhou2023],
Section 4.3, Definition 4.3, p. 17 / PDF p. 18 and Section 5.1, Step 1, p. 22 / PDF p. 23, adapted
with `|S_A| ≤ m * t` and `|S_B| ≤ m * t`). -/
@[expose] def IsCappedConsistent (D : IndexedScheme Op Result cells w) (step₀ : ℕ)
    (C_bef : Mem cells w) (γ : ℝ) (m : ℕ) (t : ℝ) (ops_A ops_B : List Op) : Prop :=
  let S_A := D.probedCellsInterval step₀ C_bef ops_A
  let C_A := (D.runInterval step₀ C_bef ops_A).2
  let S_B := D.probedCellsInterval step₀ C_bef ops_B
  let C_B := (D.runInterval step₀ C_bef ops_B).2
  ((((S_A ∩ S_B).filter fun j => C_A j ≠ C_B j).card : ℕ) : ℝ) ≤ γ * (m : ℝ) ∧
    ((S_A.card : ℕ) : ℝ) ≤ (m : ℝ) * t ∧ ((S_B.card : ℕ) : ℝ) ≤ (m : ℝ) * t

/-- Capped consistency is symmetric in the two operation sequences `ops_A` and `ops_B`. -/
theorem IsCappedConsistent.symm {D : IndexedScheme Op Result cells w} {step₀ : ℕ}
    {C_bef : Mem cells w} {γ : ℝ} {m : ℕ} {t : ℝ} {ops_A ops_B : List Op}
    (h : IsCappedConsistent D step₀ C_bef γ m t ops_A ops_B) :
    IsCappedConsistent D step₀ C_bef γ m t ops_B ops_A := by
  refine ⟨?_, h.2.2, h.2.1⟩
  convert h.1 using 3; ext j; simp [Finset.mem_inter, and_comm, ne_comm]

/-- Two segment executions qualified against the same `C_end` are capped-consistent
([LiLiangYuZhou2023], Section 4.3, proof of Claim 4.2, p. 17 / PDF p. 18). -/
theorem IsQualified.isCappedConsistent {D : IndexedScheme Op Result cells w} {step₀ : ℕ}
    {C_bef C_end : Mem cells w} {γ : ℝ} {m : ℕ} {t : ℝ} {ops_A ops_B : List Op}
    (hA : IsQualified D step₀ C_bef C_end γ m t ops_A)
    (hB : IsQualified D step₀ C_bef C_end γ m t ops_B) :
    IsCappedConsistent D step₀ C_bef γ m t ops_A ops_B := by
  refine ⟨?_, hA.2, hB.2⟩
  have hsub : (D.probedCellsInterval step₀ C_bef ops_A ∩
        D.probedCellsInterval step₀ C_bef ops_B).filter
        (fun j => (D.runInterval step₀ C_bef ops_A).2 j ≠ (D.runInterval step₀ C_bef ops_B).2 j) ⊆
      (D.probedCellsInterval step₀ C_bef ops_A).filter
        (fun j => (D.runInterval step₀ C_bef ops_A).2 j ≠ C_end j) ∪
      (D.probedCellsInterval step₀ C_bef ops_B).filter
        (fun j => (D.runInterval step₀ C_bef ops_B).2 j ≠ C_end j) := fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union] at hj ⊢
    by_cases hEq : (D.runInterval step₀ C_bef ops_A).2 j = C_end j
    · exact Or.inr ⟨hj.1.2, fun hB => hj.2 (hEq.trans hB.symm)⟩
    · exact Or.inl ⟨hj.1.1, hEq⟩
  exact (by exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _) :
      _ ≤ _ + _).trans ((add_le_add hA.1 hB.1).trans_eq (add_halves (γ * (m : ℝ))))

namespace MetaTree

/-- Alice's good child-segment predicate `X_i = 1` at child `i` of internal node `(ℓ + 1, b)`
([LiLiangYuZhou2023], Section 4.2, p. 15 / PDF p. 16, adapted with `|S_A^{[i]}| ≤ m_ℓ * t`). -/
@[expose] def IsGoodSeg (T : MetaTree) (D : IndexedScheme Op Result cells w)
    (initLen stride : ℕ) (ops : List Op) (γ t : ℝ) (ℓ b : ℕ)
    (i : Fin (T.fanout (ℓ + 1))) : Prop :=
  (((T.segProbedCells D initLen stride ops ℓ b i ∩
      T.badCells D initLen stride ops ℓ b).card : ℕ) : ℝ) ≤ γ * (T.blockSize ℓ : ℝ) / 2 ∧
    (((T.segProbedCells D initLen stride ops ℓ b i).card : ℕ) : ℝ) ≤ (T.blockSize ℓ : ℝ) * t

/-- When `T.IsGoodSeg` holds, the true child-segment slice `elemSlice` is qualified against `C_end`
([LiLiangYuZhou2023], Section 4.2, pp. 15–16 / PDF pp. 16–17). -/
theorem isQualified_elemSlice_of_isGoodSeg (T : MetaTree) (D : IndexedScheme Op Result cells w)
    (initLen stride : ℕ) (ops : List Op) {γ t : ℝ} (ℓ b : ℕ) (i : Fin (T.fanout (ℓ + 1)))
    (hgood : T.IsGoodSeg D initLen stride ops γ t ℓ b i) :
    let segIdx := b * T.fanout (ℓ + 1) + i.val
    IsQualified D (initLen + stride * T.nodeStart ℓ segIdx)
      (memAt D ops (initLen + stride * T.nodeStart ℓ segIdx))
      (memAt D ops (initLen + stride * T.nodeStop (ℓ + 1) b))
      γ (T.blockSize ℓ) t
      (elemSlice initLen stride ops (T.nodeStart ℓ segIdx) (T.nodeStop ℓ segIdx)) := by
  refine ⟨?_, hgood.2⟩
  set segIdx := b * T.fanout (ℓ + 1) + i.val
  have hle_seg : T.nodeStart ℓ segIdx ≤ T.nodeStop ℓ segIdx :=
    Nat.mul_le_mul_right _ (Nat.le_succ segIdx)
  change (((T.segProbedCells D initLen stride ops ℓ b i).filter _).card : ℝ) ≤ _
  rw [(memAt_eq_runInterval_elemSlice D initLen stride ops hle_seg).symm]
  exact (Nat.cast_le.mpr
    (T.card_filter_seg_postMem_ne_node_postMem_le D initLen stride ops ℓ b i)).trans hgood.1

/-- When `T.IsGoodSeg` holds and `ops_B` is qualified against `C_end`, the true segment slice and
`ops_B` are capped-consistent ([LiLiangYuZhou2023], Section 4.3, p. 17 / PDF p. 18). -/
theorem isCappedConsistent_of_isGoodSeg (T : MetaTree) (D : IndexedScheme Op Result cells w)
    (initLen stride : ℕ) (ops : List Op) {γ t : ℝ} (ℓ b : ℕ) (i : Fin (T.fanout (ℓ + 1)))
    {ops_B : List Op} (hgood : T.IsGoodSeg D initLen stride ops γ t ℓ b i)
    (hqualB : IsQualified D (initLen + stride * T.nodeStart ℓ (b * T.fanout (ℓ + 1) + i.val))
      (memAt D ops (initLen + stride * T.nodeStart ℓ (b * T.fanout (ℓ + 1) + i.val)))
      (memAt D ops (initLen + stride * T.nodeStop (ℓ + 1) b)) γ (T.blockSize ℓ) t ops_B) :
    IsCappedConsistent D (initLen + stride * T.nodeStart ℓ (b * T.fanout (ℓ + 1) + i.val))
      (memAt D ops (initLen + stride * T.nodeStart ℓ (b * T.fanout (ℓ + 1) + i.val)))
      γ (T.blockSize ℓ) t (elemSlice initLen stride ops
        (T.nodeStart ℓ (b * T.fanout (ℓ + 1) + i.val))
        (T.nodeStop ℓ (b * T.fanout (ℓ + 1) + i.val))) ops_B :=
  (T.isQualified_elemSlice_of_isGoodSeg D initLen stride ops ℓ b i hgood).isCappedConsistent hqualB

open Classical in
/-- Total bad-segment probability across all `λ_{ℓ+1}` child segments of internal node `(ℓ + 1, b)`
is at most `(41 / 400) * λ_{ℓ+1}` ([LiLiangYuZhou2023], Section 4.3, Claim 4.1 and Eq. (5), p. 17 /
PDF p. 18, extended with Markov's inequality on `nodeProbes` for the `c = 1` probe cap). -/
theorem sum_prob_not_isGoodSeg_le {Ω : Type*} [Fintype Ω]
    (T : MetaTree) (D : IndexedScheme Op Result cells w) (initLen stride : ℕ)
    (p : PMF Ω) (opsOf : Ω → List Op) {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) (ℓ b : ℕ)
    (hcost : ∑ ω, (p ω).toReal * (T.nodeCost D initLen stride (opsOf ω) ℓ b : ℝ) ≤
      (γ / 100) * (T.blockSize (ℓ + 1) : ℝ))
    (hprobe : ∑ ω, (p ω).toReal * (T.nodeProbes D initLen stride (opsOf ω) (ℓ + 1) b : ℝ) ≤
      (1 / 16) * (T.blockSize (ℓ + 1) : ℝ) * t) :
    (∑ i : Fin (T.fanout (ℓ + 1)), ∑ ω, (p ω).toReal *
        (if T.IsGoodSeg D initLen stride (opsOf ω) γ t ℓ b i then (0 : ℝ) else 1)) ≤
      (41 / 400) * (T.fanout (ℓ + 1) : ℝ) := by
  set m : ℝ := (T.blockSize ℓ : ℝ)
  set F : ℝ := (T.fanout (ℓ + 1) : ℝ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (T.blockSize_pos ℓ)
  have hblock : (T.blockSize (ℓ + 1) : ℝ) = m * F := by
    simp only [MetaTree.blockSize_succ, Nat.cast_mul, m, F]
  let badVal (ω : Ω) (i : Fin (T.fanout (ℓ + 1))) : ℝ :=
    ((T.segProbedCells D initLen stride (opsOf ω) ℓ b i ∩
      T.badCells D initLen stride (opsOf ω) ℓ b).card : ℝ)
  let probeVal (ω : Ω) (i : Fin (T.fanout (ℓ + 1))) : ℝ :=
    ((T.segProbedCells D initLen stride (opsOf ω) ℓ b i).card : ℝ)
  have hmarkov {c B : ℝ} {g : Ω → Fin (T.fanout (ℓ + 1)) → ℝ}
      (hg_nn : ∀ ω i, 0 ≤ g ω i) (hsum : ∑ ω, (p ω).toReal * (∑ i, g ω i) ≤ B) :
      c * (∑ i, ∑ ω, (p ω).toReal * (if g ω i ≤ c then (0 : ℝ) else 1)) ≤ B := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine (Finset.sum_le_sum fun ω _ => ?_).trans hsum
    rw [Finset.mul_sum]
    exact ((Finset.sum_congr rfl fun _ _ => mul_left_comm ..).trans
        (Finset.mul_sum ..).symm).trans_le
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by
        split_ifs with h1
        · exact (mul_zero c).trans_le (hg_nn ω i)
        · exact (mul_one c).trans_le (le_of_not_ge h1)) ENNReal.toReal_nonneg)
  have hbad_sum : (∑ i, ∑ ω, (p ω).toReal * (if badVal ω i ≤ γ * m / 2 then (0 : ℝ) else 1)) ≤
      (1 / 25) * F :=
    le_of_mul_le_mul_left ((hmarkov (fun _ _ => Nat.cast_nonneg _) <|
      (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        ((Nat.cast_sum ..).symm.trans_le ((Nat.cast_le.mpr
          (T.sum_card_segProbedCells_inter_badCells_le_two_mul_nodeCost
            D initLen stride (opsOf ω) ℓ b)).trans_eq
          (by rw [Nat.cast_mul, Nat.cast_ofNat])))
        ENNReal.toReal_nonneg).trans <|
      ((Finset.sum_congr rfl fun _ _ => mul_left_comm _ (2 : ℝ) _).trans
        (Finset.mul_sum ..).symm).trans_le
        (mul_le_mul_of_nonneg_left (hblock ▸ hcost) zero_le_two)).trans_eq <| by
      rw [show (100 : ℝ) = 2 * (2 * 25) from by exact_mod_cast (rfl : 100 = 2 * (2 * 25)),
        div_mul_eq_mul_div, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero,
        ← mul_assoc, one_div_mul_eq_div, div_mul_div_comm]) (half_pos (mul_pos hγ hm_pos))
  have hprobe_sum : (∑ i, ∑ ω, (p ω).toReal * (if probeVal ω i ≤ m * t then (0 : ℝ) else 1)) ≤
      (1 / 16) * F :=
    le_of_mul_le_mul_left ((hmarkov (fun _ _ => Nat.cast_nonneg _) <|
      (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        ((Nat.cast_sum ..).symm.trans_le (Nat.cast_le.mpr
          (T.sum_card_segProbedCells_le_nodeProbes D initLen stride (opsOf ω) ℓ b)))
        ENNReal.toReal_nonneg).trans (hblock ▸ hprobe)).trans_eq <| by
      rw [mul_left_comm (1 / 16 : ℝ) m, mul_right_comm m]) (mul_pos hm_pos ht)
  have hsum_le : (∑ i, ∑ ω, (p ω).toReal *
        (if T.IsGoodSeg D initLen stride (opsOf ω) γ t ℓ b i then (0 : ℝ) else 1)) ≤
      (∑ i, ∑ ω, (p ω).toReal * (if badVal ω i ≤ γ * m / 2 then (0 : ℝ) else 1)) +
        (∑ i, ∑ ω, (p ω).toReal * (if probeVal ω i ≤ m * t then (0 : ℝ) else 1)) := by
    simp_rw [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases h1 : badVal ω i ≤ γ * m / 2 <;> by_cases h2 : probeVal ω i ≤ m * t <;>
      simp only [IsGoodSeg, badVal, probeVal, m, h1, h2, and_self, and_false, false_and,
        ↓reduceIte, add_zero, zero_add, le_refl, zero_le_one, le_add_of_nonneg_left]
  refine hsum_le.trans <| (add_le_add hbad_sum hprobe_sum).trans_eq <|
    (add_mul ..).symm.trans (congrArg (· * F) <| by
      rw [div_add_div _ _ (Nat.cast_ne_zero.mpr (by decide)) (Nat.cast_ne_zero.mpr (by decide))]
      exact congrArg₂ (· / ·) (by exact_mod_cast (rfl : 1 * 16 + 25 * 1 = 41))
        (by exact_mod_cast (rfl : 25 * 16 = 400)))

open Classical in
/-- Claim 4.1 under the `c = 1` probe cap ([LiLiangYuZhou2023], Section 4.3, Claim 4.1, p. 17 /
PDF p. 18, adapted with `|S_A^{[i]}| ≤ m_ℓ * t`): across the first `λ_{ℓ+1} / 2` child segments of
internal node `(ℓ + 1, b)`, the expected number of good segments is at least `λ_{ℓ+1} / 4`. -/
theorem quarter_fanout_le_sum_prob_isGoodSeg {Ω : Type*} [Fintype Ω]
    (T : MetaTree) (D : IndexedScheme Op Result cells w) (initLen stride : ℕ)
    (p : PMF Ω) (opsOf : Ω → List Op) {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) (ℓ b : ℕ)
    (hcost : ∑ ω, (p ω).toReal * (T.nodeCost D initLen stride (opsOf ω) ℓ b : ℝ) ≤
      (γ / 100) * (T.blockSize (ℓ + 1) : ℝ))
    (hprobe : ∑ ω, (p ω).toReal * (T.nodeProbes D initLen stride (opsOf ω) (ℓ + 1) b : ℝ) ≤
      (1 / 16) * (T.blockSize (ℓ + 1) : ℝ) * t) :
    ((T.fanout (ℓ + 1) : ℝ) / 4) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (T.fanout (ℓ + 1)) => i.val < T.fanout (ℓ + 1) / 2),
        ∑ ω, (p ω).toReal *
          (if T.IsGoodSeg D initLen stride (opsOf ω) γ t ℓ b i then (1 : ℝ) else 0) := by
  set halfSet := Finset.univ.filter fun i : Fin (T.fanout (ℓ + 1)) => i.val < T.fanout (ℓ + 1) / 2
  obtain ⟨q, hq⟩ := T.even_fanout (ℓ + 1) (Nat.le_add_left 1 ℓ)
  let gprob (i : Fin (T.fanout (ℓ + 1))) (v1 v0 : ℝ) : ℝ :=
    ∑ ω, (p ω).toReal * (if T.IsGoodSeg D initLen stride (opsOf ω) γ t ℓ b i then v1 else v0)
  have hsum_eq : (∑ i ∈ halfSet, gprob i 1 0) + (∑ i ∈ halfSet, gprob i 0 1) =
      (T.fanout (ℓ + 1) : ℝ) / 2 := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr (g := fun _ => (1 : ℝ)) rfl fun i _ => ?_).trans ?_
    · rw [← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun ω _ => by
        split_ifs <;> simp only [mul_one, mul_zero, add_zero, zero_add]).trans
        (Cslib.Probability.PMF.sum_toReal p)
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one,
        Fin.card_filter_val_lt.trans (min_eq_right (Nat.div_le_self _ _)), hq,
        Nat.mul_div_cancel_left q Nat.two_pos, Nat.cast_mul, Nat.cast_ofNat,
        mul_div_cancel_left₀ _ two_ne_zero]
  have hbad_q : (∑ i ∈ halfSet, gprob i 0 1) ≤ (T.fanout (ℓ + 1) : ℝ) / 4 :=
    ((Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> [exact le_rfl; exact zero_le_one])).trans
      (T.sum_prob_not_isGoodSeg_le D initLen stride p opsOf hγ ht ℓ b hcost hprobe)).trans <|
    (mul_le_mul_of_nonneg_right ((div_le_div_iff₀ (Nat.cast_pos.mpr (by decide : 0 < 400))
      (Nat.cast_pos.mpr (by decide : 0 < 4))).mpr (by exact_mod_cast (by decide : 41 * 4 ≤ 400)))
      (Nat.cast_nonneg _)).trans_eq (one_div_mul_eq_div ..)
  exact le_of_add_le_add_right (b := (T.fanout (ℓ + 1) : ℝ) / 4) <|
    (by rw [← add_div, ← two_mul, show (4 : ℝ) = 2 * 2 from by exact_mod_cast (rfl : 4 = 2 * 2),
      mul_div_mul_left _ _ two_ne_zero] :
      (T.fanout (ℓ + 1) : ℝ) / 4 + (T.fanout (ℓ + 1) : ℝ) / 4 = (T.fanout (ℓ + 1) : ℝ) / 2).trans_le
      (hsum_eq ▸ add_le_add le_rfl hbad_q)

end MetaTree

end Qualification

/-! ### Candidate segment simulations and `HardKeyValSeed` -/

/-- Candidate `[query, delete, insert]` segment sequence of length `3 * m` ([LiLiangYuZhou2023],
Section 4.2, p. 15 / PDF p. 16 and Section 5, p. 21 / PDF p. 22). -/
@[expose] def candidateQueryDeleteInsertOps {U V m : ℕ}
    (d b : Fin m → Fin U) (kv : Fin U → Fin V) : List (Dynamic.Op U) :=
  (List.finRange m).flatMap fun r => [.query (d r), .delete (d r), .insert (b r) (kv (b r)).val]

/-- Candidate `[delete, insert]` update-only segment sequence of length `2 * m`
([LiLiangYuZhou2023], Section 8, p. 28 / PDF p. 29). -/
@[expose] def candidateDeleteInsertOps {U V m : ℕ}
    (d b : Fin m → Fin U) (kv : Fin U → Fin V) : List (Dynamic.Op U) :=
  (List.finRange m).flatMap fun r => [.delete (d r), .insert (b r) (kv (b r)).val]

@[simp] theorem length_candidateQueryDeleteInsertOps {U V m : ℕ}
    (d b : Fin m → Fin U) (kv : Fin U → Fin V) :
    (candidateQueryDeleteInsertOps d b kv).length = 3 * m := by
  rw [candidateQueryDeleteInsertOps,
    List.length_flatMap_of_forall_length_eq (k := 3) (fun _ _ => rfl),
    List.length_finRange, Nat.mul_comm]

@[simp] theorem length_candidateDeleteInsertOps {U V m : ℕ}
    (d b : Fin m → Fin U) (kv : Fin U → Fin V) :
    (candidateDeleteInsertOps d b kv).length = 2 * m := by
  rw [candidateDeleteInsertOps,
    List.length_flatMap_of_forall_length_eq (k := 2) (fun _ _ => rfl),
    List.length_finRange, Nat.mul_comm]

theorem candidateQueryDeleteInsertOps_congr {U V m : ℕ}
    (d : Fin m → Fin U) {B : Finset (Fin U)} (hB : B.card = m) (π : Equiv.Perm (Fin m))
    {kv₁ kv₂ : Fin U → Fin V} (hkv : ∀ x ∈ B, kv₁ x = kv₂ x) :
    candidateQueryDeleteInsertOps d (orderSubset B hB π) kv₁ =
      candidateQueryDeleteInsertOps d (orderSubset B hB π) kv₂ := by
  simp only [candidateQueryDeleteInsertOps]; refine List.flatMap_congr fun r _ => ?_
  rw [hkv _ (by rw [orderSubset_apply]; exact Finset.orderEmbOfFin_mem B hB (π r))]

/-- Injective sequence of `m` keys deleted during meta-operations `[t₀, t₀ + m)`. -/
def segDeletedKeys {U n : ℕ} (keys : Fin (2 * n) ↪ Fin U) (delPerm : Equiv.Perm (Fin n))
    (t₀ m : ℕ) (ht : t₀ + m ≤ n) : Fin m ↪ Fin U where
  toFun r := keys ⟨(delPerm ⟨t₀ + r.val, by omega⟩).val, by omega⟩
  inj' r₁ r₂ h := Fin.ext (by
    have hk := congrArg (Fin.val (n := 2 * n)) (keys.injective h)
    have hd := congrArg Fin.val (delPerm.injective (Fin.ext hk)); dsimp only at hd; omega)

@[simp] theorem segDeletedKeys_apply {U n : ℕ} (keys : Fin (2 * n) ↪ Fin U)
    (delPerm : Equiv.Perm (Fin n)) (t₀ m : ℕ) (ht : t₀ + m ≤ n) (r : Fin m) :
    segDeletedKeys keys delPerm t₀ m ht r = keys ⟨(delPerm ⟨t₀ + r.val, by omega⟩).val, by omega⟩ :=
  by rfl

/-- Injective sequence of `m` keys inserted during meta-operations `[t₀, t₀ + m)`. -/
def segInsertedKeys {U n : ℕ} (keys : Fin (2 * n) ↪ Fin U)
    (t₀ m : ℕ) (ht : t₀ + m ≤ n) : Fin m ↪ Fin U where
  toFun r := keys ⟨n + (t₀ + r.val), by omega⟩
  inj' _ _ h := Fin.ext (by have hk := congrArg Fin.val (keys.injective h); dsimp only at hk; omega)

@[simp] theorem segInsertedKeys_apply {U n : ℕ} (keys : Fin (2 * n) ↪ Fin U)
    (t₀ m : ℕ) (ht : t₀ + m ≤ n) (r : Fin m) :
    segInsertedKeys keys t₀ m ht r = keys ⟨n + (t₀ + r.val), by omega⟩ := by rfl

private theorem elemSlice_eq_flatMap_of_drop_take {Op : Type*} (initLen stride n : ℕ)
    (ops : List Op) (metaOp : Fin n → List Op)
    (hunit : ∀ j : Fin n, (ops.drop (initLen + stride * j.val)).take stride = metaOp j)
    {t₀ m : ℕ} (ht : t₀ + m ≤ n) :
    elemSlice initLen stride ops t₀ (t₀ + m) =
      (List.finRange m).flatMap (fun r => metaOp ⟨t₀ + r.val, by omega⟩) := by
  induction m with
  | zero => simp [elemSlice]
  | succ m ih =>
    rw [show elemSlice initLen stride ops t₀ (t₀ + (m + 1)) =
        elemSlice initLen stride ops t₀ (t₀ + m) ++
          (ops.drop (initLen + stride * (t₀ + m))).take stride by
        simp only [elemSlice, Nat.add_sub_cancel_left, Nat.mul_add, Nat.mul_one, List.take_add,
          List.drop_drop, Nat.add_assoc],
      ih (by omega), hunit ⟨t₀ + m, by omega⟩, List.finRange_succ_last, List.flatMap_append,
      List.flatMap_map]
    simp only [Fin.val_castSucc, Fin.val_last, List.flatMap_singleton]

/-- When per-step values are induced by `kv : Fin U → Fin V`, `elemSlice` on `insertQueryDeleteSeq`
over `[t₀, t₀ + m)` equals `candidateQueryDeleteInsertOps` on the true deleted and inserted keys. -/
theorem elemSlice_insertQueryDeleteSeq_eq_candidate {U V n t₀ m : ℕ}
    (keys : Fin (2 * n) ↪ Fin U) (kv : Fin U → Fin V) (delPerm : Equiv.Perm (Fin n))
    (ht : t₀ + m ≤ n) :
    elemSlice n 3 (insertQueryDeleteSeq keys (fun idx => kv (keys idx)) delPerm) t₀ (t₀ + m) =
      candidateQueryDeleteInsertOps (segDeletedKeys keys delPerm t₀ m ht)
        (segInsertedKeys keys t₀ m ht) kv := by
  rw [elemSlice_eq_flatMap_of_drop_take n 3 n _ _
    (drop_take_insertQueryDeleteSeq keys (fun idx => kv (keys idx)) delPerm) ht]; rfl

/-- Update-only counterpart of `elemSlice_insertQueryDeleteSeq_eq_candidate`. -/
theorem elemSlice_insertDeleteSeq_eq_candidate {U V n t₀ m : ℕ}
    (keys : Fin (2 * n) ↪ Fin U) (kv : Fin U → Fin V) (delPerm : Equiv.Perm (Fin n))
    (ht : t₀ + m ≤ n) :
    elemSlice n 2 (insertDeleteSeq keys (fun idx => kv (keys idx)) delPerm) t₀ (t₀ + m) =
      candidateDeleteInsertOps (segDeletedKeys keys delPerm t₀ m ht)
        (segInsertedKeys keys t₀ m ht) kv := by
  rw [elemSlice_eq_flatMap_of_drop_take n 2 n _ _
    (drop_take_insertDeleteSeq keys (fun idx => kv (keys idx)) delPerm) ht]; rfl

private theorem hardDist_eq_bind_keyVals {U V n : ℕ} (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    (seq : (Fin (2 * n) ↪ Fin U) → (Fin (2 * n) → Fin V) →
      Equiv.Perm (Fin n) → List (Dynamic.Op U)) {dist : PMF (List (Dynamic.Op U))}
    (hdist : letI : Nonempty (Fin (2 * n) ↪ Fin U) := ⟨Fin.castLEEmb hU⟩
      letI : Nonempty (Fin V) := ⟨⟨0, hV⟩⟩
      dist = (PMF.uniformOfFintype (((Fin (2 * n) ↪ Fin U) × (Fin (2 * n) → Fin V)) ×
        Equiv.Perm (Fin n))).map (fun ⟨⟨keys, vals⟩, delPerm⟩ => seq keys vals delPerm)) :
    letI : Nonempty (Fin (2 * n) ↪ Fin U) := ⟨Fin.castLEEmb hU⟩
    letI : Nonempty (Fin V) := ⟨⟨0, hV⟩⟩
    dist = (PMF.uniformOfFintype (Fin (2 * n) ↪ Fin U)).bind fun keys =>
      (PMF.uniformOfFintype (Fin U → Fin V)).bind fun kv =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun delPerm =>
          seq keys (fun idx => kv (keys idx)) delPerm := by
  let _ : Nonempty (Fin (2 * n) ↪ Fin U) := ⟨Fin.castLEEmb hU⟩
  let _ : Nonempty (Fin V) := ⟨⟨0, hV⟩⟩
  rw [hdist, ← PMF.uniformOfFintype_prod, _root_.PMF.map_bind, ← PMF.uniformOfFintype_prod,
    _root_.PMF.bind_bind]
  congr 1 with keys; rw [← PMF.uniformOfFintype_pi_map_comp_embedding keys, _root_.PMF.bind_map]
  simp [_root_.PMF.map_comp, Function.comp_def]

/-- Global-value representation of `insertQueryDeleteDist` ([LiLiangYuZhou2023], Section 8, p. 28 /
PDF p. 29). -/
theorem insertQueryDeleteDist_eq_bind_keyVals {U V n : ℕ} (hU : 2 * n ≤ U) (hV : 1 ≤ V) :
    letI : Nonempty (Fin (2 * n) ↪ Fin U) := ⟨Fin.castLEEmb hU⟩
    letI : Nonempty (Fin V) := ⟨⟨0, hV⟩⟩
    insertQueryDeleteDist U V n hU hV =
      (PMF.uniformOfFintype (Fin (2 * n) ↪ Fin U)).bind fun keys =>
        (PMF.uniformOfFintype (Fin U → Fin V)).bind fun kv =>
          (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun delPerm =>
            insertQueryDeleteSeq keys (fun idx => kv (keys idx)) delPerm :=
  hardDist_eq_bind_keyVals hU hV _ (insertQueryDeleteDist_eq_uniformOfFintype_map hU hV)

/-- Update-only counterpart of `insertQueryDeleteDist_eq_bind_keyVals`. -/
theorem insertDeleteDist_eq_bind_keyVals {U V n : ℕ} (hU : 2 * n ≤ U) (hV : 1 ≤ V) :
    letI : Nonempty (Fin (2 * n) ↪ Fin U) := ⟨Fin.castLEEmb hU⟩
    letI : Nonempty (Fin V) := ⟨⟨0, hV⟩⟩
    insertDeleteDist U V n hU hV =
      (PMF.uniformOfFintype (Fin (2 * n) ↪ Fin U)).bind fun keys =>
        (PMF.uniformOfFintype (Fin U → Fin V)).bind fun kv =>
          (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun delPerm =>
            insertDeleteSeq keys (fun idx => kv (keys idx)) delPerm :=
  hardDist_eq_bind_keyVals hU hV _ (insertDeleteDist_eq_uniformOfFintype_map hU hV)

/-- Global-value seed `(keys, kv, delPerm)` underlying `insertQueryDeleteDist`. -/
@[ext] structure HardKeyValSeed (U V n : ℕ) where
  /-- Injective sequence of `2 * n` distinct keys drawn from `Fin U`. -/
  keys : Fin (2 * n) ↪ Fin U
  /-- Global value assignment mapping every universe key in `Fin U` to `Fin V`. -/
  kv : Fin U → Fin V
  /-- Permutation of `Fin n` ordering deletions among the `n` initially inserted keys. -/
  delPerm : Equiv.Perm (Fin n)
  deriving DecidableEq

/-- Deletion-ordered key embedding `(liftDelPerm s.delPerm).toEmbedding.trans s.keys`. -/
@[expose] def HardKeyValSeed.permKeyEmb {U V n : ℕ} (s : HardKeyValSeed U V n) :
    Fin (2 * n) ↪ Fin U := (liftDelPerm s.delPerm).toEmbedding.trans s.keys

/-- Coordinates of a global-value seed in deletion order. The embedding can be permuted
independently of the deletion permutation and the global value assignment. -/
@[expose] def HardKeyValSeed.permKeyEquiv (U V n : ℕ) :
    HardKeyValSeed U V n ≃ ((Fin (2 * n) ↪ Fin U) × Equiv.Perm (Fin n)) × (Fin U → Fin V) where
  toFun s := ((s.permKeyEmb, s.delPerm), s.kv)
  invFun := fun ⟨⟨pk, d⟩, kv⟩ => ⟨(liftDelPerm d.symm).toEmbedding.trans pk, kv, d⟩
  left_inv s := by ext m <;> simp [HardKeyValSeed.permKeyEmb, ← liftDelPerm_symm]
  right_inv := fun ⟨⟨_, _⟩, _⟩ => by ext m <;> simp [HardKeyValSeed.permKeyEmb, ← liftDelPerm_symm]

noncomputable instance (U V n : ℕ) : Fintype (HardKeyValSeed U V n) :=
  Fintype.ofEquiv _ (HardKeyValSeed.permKeyEquiv U V n).symm

/-- Elementary-step stride per meta-operation: `3` (`[query, delete, insert]`) when
`withQueries = true`, and `2` (`[delete, insert]`) when `withQueries = false`. -/
@[expose] def modeStride (withQueries : Bool) : ℕ :=
  if withQueries then 3 else 2

/-- Correctness horizon `n + modeStride withQueries * n` (`4 * n` vs. `3 * n`). -/
@[expose] def modeHorizon (withQueries : Bool) (n : ℕ) : ℕ :=
  n + modeStride withQueries * n

/-- Mode-parametric hard operational sequence distribution (`insertQueryDeleteDist` vs.
`insertDeleteDist`). -/
@[expose] noncomputable def modeDist (withQueries : Bool) (U V n : ℕ) (hU : 2 * n ≤ U)
    (hV : 1 ≤ V) : PMF (List (Dynamic.Op U)) :=
  if withQueries then insertQueryDeleteDist U V n hU hV else insertDeleteDist U V n hU hV

@[simp]
theorem modeDist_true (U V n : ℕ) (hU : 2 * n ≤ U) (hV : 1 ≤ V) :
    modeDist true U V n hU hV = insertQueryDeleteDist U V n hU hV := by rfl

@[simp]
theorem modeDist_false (U V n : ℕ) (hU : 2 * n ≤ U) (hV : 1 ≤ V) :
    modeDist false U V n hU hV = insertDeleteDist U V n hU hV := by rfl

/-- Full `4 * n`-operation `[query, delete, insert]` sequence generated by `s`. -/
@[expose] def HardKeyValSeed.ops {U V n : ℕ} (s : HardKeyValSeed U V n) : List (Dynamic.Op U) :=
  insertQueryDeleteSeq s.keys (fun idx => s.kv (s.keys idx)) s.delPerm

/-- Full `3 * n`-operation `[delete, insert]` update-only sequence generated by `s`. -/
@[expose] def HardKeyValSeed.updateOps {U V n : ℕ} (s : HardKeyValSeed U V n) :
    List (Dynamic.Op U) :=
  insertDeleteSeq s.keys (fun idx => s.kv (s.keys idx)) s.delPerm

/-- Mode-parametric full sequence generated by `s` (`s.ops` vs. `s.updateOps`). -/
@[expose] def HardKeyValSeed.modeOps {U V n : ℕ} (withQueries : Bool) (s : HardKeyValSeed U V n) :
    List (Dynamic.Op U) :=
  if withQueries then s.ops else s.updateOps

/-- Active size-`n` key set `K` before meta-operation `t₀ ≤ n`. -/
@[expose] def HardKeyValSeed.activeKeys {U V n : ℕ} (s : HardKeyValSeed U V n)
    (t₀ : ℕ) (ht : t₀ ≤ n) : Finset (Fin U) := Finset.univ.map (windowEmb s.permKeyEmb t₀ ht)

/-- Size-`r` key set inserted during meta-operations `[t₀, t₀ + r)`. -/
@[expose] def HardKeyValSeed.insertedSet {U V n : ℕ} (s : HardKeyValSeed U V n)
    (t₀ r : ℕ) (ht : t₀ + r ≤ n) : Finset (Fin U) :=
  Finset.univ.image (segInsertedKeys s.keys t₀ r ht)

/-- Candidate `[query, delete, insert]` segment sequence for candidate set `B` (`B.card = m`). -/
noncomputable def HardKeyValSeed.candidateOps {U V n : ℕ} (s : HardKeyValSeed U V n)
    (t₀ m : ℕ) (ht : t₀ + m ≤ n) (B : Finset (Fin U)) (hB : B.card = m) : List (Dynamic.Op U) :=
  candidateQueryDeleteInsertOps (segDeletedKeys s.keys s.delPerm t₀ m ht)
    (orderSubset B hB (embSetPermEquiv (Fin U) m (segInsertedKeys s.keys t₀ m ht)).2) s.kv

@[simp] theorem HardKeyValSeed.candidateOps_eq {U V n : ℕ} (s : HardKeyValSeed U V n)
    (t₀ m : ℕ) (ht : t₀ + m ≤ n) (B : Finset (Fin U)) (hB : B.card = m) :
    s.candidateOps t₀ m ht B hB = candidateQueryDeleteInsertOps
      (segDeletedKeys s.keys s.delPerm t₀ m ht)
      (orderSubset B hB (embSetPermEquiv (Fin U) m
        (segInsertedKeys s.keys t₀ m ht)).2) s.kv := by rfl

/-- Candidate `[delete, insert]` segment sequence for candidate set `B` (`B.card = m`). -/
noncomputable def HardKeyValSeed.candidateUpdateOps {U V n : ℕ} (s : HardKeyValSeed U V n)
    (t₀ m : ℕ) (ht : t₀ + m ≤ n) (B : Finset (Fin U)) (hB : B.card = m) : List (Dynamic.Op U) :=
  candidateDeleteInsertOps (segDeletedKeys s.keys s.delPerm t₀ m ht)
    (orderSubset B hB (embSetPermEquiv (Fin U) m (segInsertedKeys s.keys t₀ m ht)).2) s.kv

theorem HardKeyValSeed.candidateUpdateOps_eq {U V n : ℕ} (s : HardKeyValSeed U V n)
    (t₀ m : ℕ) (ht : t₀ + m ≤ n) (B : Finset (Fin U)) (hB : B.card = m) :
    s.candidateUpdateOps t₀ m ht B hB =
      candidateDeleteInsertOps (segDeletedKeys s.keys s.delPerm t₀ m ht)
        (orderSubset B hB (embSetPermEquiv (Fin U) m (segInsertedKeys s.keys t₀ m ht)).2) s.kv := by
  rfl

/-- Mode-parametric candidate segment sequence for candidate set `B` (`B.card = m`). -/
noncomputable def HardKeyValSeed.modeCandidateOps {U V n : ℕ} (withQueries : Bool)
    (s : HardKeyValSeed U V n) (t₀ m : ℕ) (ht : t₀ + m ≤ n) (B : Finset (Fin U))
    (hB : B.card = m) : List (Dynamic.Op U) :=
  if withQueries then s.candidateOps t₀ m ht B hB else s.candidateUpdateOps t₀ m ht B hB

theorem HardKeyValSeed.modeCandidateOps_eq {U V n : ℕ} (withQueries : Bool)
    (s : HardKeyValSeed U V n) (t₀ m : ℕ) (ht : t₀ + m ≤ n) (B : Finset (Fin U))
    (hB : B.card = m) :
    s.modeCandidateOps withQueries t₀ m ht B hB =
      if withQueries then s.candidateOps t₀ m ht B hB else s.candidateUpdateOps t₀ m ht B hB := by
  rfl

/-- Dictionary state reached after `n` initial insertions and `t ≤ n` meta-operations of
`s.modeOps withQueries`. -/
theorem HardKeyValSeed.run_take_modeOps_fst (withQueries : Bool) {U V n t : ℕ}
    (s : HardKeyValSeed U V n) (ht : t ≤ n) :
    ((Dynamic.spec U V n).run (Dictionary.empty U)
        ((s.modeOps withQueries).take (n + modeStride withQueries * t))).1 =
      (windowDict s.permKeyEmb (fun idx => s.kv (s.permKeyEmb idx)) t ht).val := by
  let vals := fun idx => s.kv (s.keys idx)
  let pvals := fun idx => s.kv (s.permKeyEmb idx)
  have hinit : ((Dynamic.spec U V n).run (Dictionary.empty U) (initInsertSeq s.keys vals)).1 =
      ((Dynamic.spec U V n).run (Dictionary.empty U) (initInsertSeq s.permKeyEmb pvals)).1 := by
    rw [run_initInsertSeq_fst, run_initInsertSeq_fst, windowDict_coe, windowDict_coe]
    have hemb (k : Fin n) : windowEmb s.permKeyEmb 0 (Nat.zero_le n) k =
        windowEmb s.keys 0 (Nat.zero_le n) (s.delPerm k) := by simp [HardKeyValSeed.permKeyEmb]
    funext u
    by_cases hex : ∃ i : Fin n, windowEmb s.keys 0 (Nat.zero_le n) i = u
    · obtain ⟨i, rfl⟩ := hex
      have hk := (hemb (s.delPerm.symm i)).trans (congrArg _ (Equiv.apply_symm_apply _ i))
      rw [dictOfEmb_apply_self, ← hk, dictOfEmb_apply_self]
      simp [vals, pvals, HardKeyValSeed.permKeyEmb]
    · push Not at hex
      exact (dictOfEmb_apply_eq_none _ _ hex).trans
        (dictOfEmb_apply_eq_none _ _ fun k => (hemb k).symm ▸ hex (s.delPerm k)).symm
  have hrun_eq (metaOp₁ metaOp₂ : Fin n → List (Dynamic.Op U))
      (hmeta : ∀ j, metaOp₁ j = metaOp₂ j) :
      ((Dynamic.spec U V n).run (Dictionary.empty U)
          (initInsertSeq s.keys vals ++ ((List.finRange n).take t).flatMap metaOp₁)).1 =
        ((Dynamic.spec U V n).run (Dictionary.empty U)
          (initInsertSeq s.permKeyEmb pvals ++ ((List.finRange n).take t).flatMap metaOp₂)).1 := by
    rw [StateTransitionSpec.run_append, StateTransitionSpec.run_append, hinit,
      List.flatMap_congr fun j _ => hmeta j]
  cases withQueries
  · have hrhs := (validHistory_and_run_take_insertDeleteSeq s.permKeyEmb pvals (Equiv.refl _) ht).2
    rw [take_insertDeleteSeq, activeWindowDict_refl] at hrhs
    simpa only [modeOps, Bool.false_eq_true, ↓reduceIte, modeStride, updateOps,
      take_insertDeleteSeq] using (hrun_eq _ _ fun j => by
        simp [deleteInsertMetaOp, pvals, HardKeyValSeed.permKeyEmb]).trans hrhs
  · have hrhs :=
      (validHistory_and_run_take_insertQueryDeleteSeq s.permKeyEmb pvals (Equiv.refl _) ht).2
    rw [take_insertQueryDeleteSeq, activeWindowDict_refl] at hrhs
    simpa only [modeOps, ↓reduceIte, modeStride, ops, take_insertQueryDeleteSeq] using
      (hrun_eq _ _ fun j => by
        simp [queryDeleteInsertMetaOp, pvals, HardKeyValSeed.permKeyEmb]).trans hrhs

/-- Dictionary state reached after `n` initial insertions and `t ≤ n` meta-operations of `s.ops`. -/
theorem HardKeyValSeed.run_take_ops_fst {U V n t : ℕ} (s : HardKeyValSeed U V n) (ht : t ≤ n) :
    ((Dynamic.spec U V n).run (Dictionary.empty U) (s.ops.take (n + 3 * t))).1 =
      (windowDict s.permKeyEmb (fun idx => s.kv (s.permKeyEmb idx)) t ht).val :=
  s.run_take_modeOps_fst true ht

/-- Any prefix `n + modeStride withQueries * t` (`t ≤ n`) of `s.modeOps withQueries` is admissible
under `Dynamic.spec U V n`. -/
theorem HardKeyValSeed.validHistory_take_modeOps (withQueries : Bool) {U V n t : ℕ}
    (s : HardKeyValSeed U V n) (ht : t ≤ n) :
    (Dynamic.spec U V n).ValidHistory (Dictionary.empty U)
      ((s.modeOps withQueries).take (n + modeStride withQueries * t)) := by
  cases withQueries
  · exact (validHistory_and_run_take_insertDeleteSeq s.keys (fun idx => s.kv (s.keys idx))
      s.delPerm ht).1
  · exact (validHistory_and_run_take_insertQueryDeleteSeq s.keys (fun idx => s.kv (s.keys idx))
      s.delPerm ht).1

private theorem HardKeyValSeed.length_modeOps (withQueries : Bool) {U V n : ℕ}
    (s : HardKeyValSeed U V n) :
    (s.modeOps withQueries).length = modeHorizon withQueries n := by
  cases withQueries <;>
    simp only [modeOps, Bool.false_eq_true, ↓reduceIte, updateOps, HardKeyValSeed.ops, modeHorizon,
      modeStride, length_insertDeleteSeq, length_insertQueryDeleteSeq]
  · exact (Nat.succ_mul 2 n).trans (Nat.add_comm (2 * n) n)
  · exact (Nat.succ_mul 3 n).trans (Nat.add_comm (3 * n) n)

/-- Length of the `t`-meta-operation prefix of `s.modeOps withQueries` for `t ≤ n`. -/
theorem HardKeyValSeed.length_take_modeOps (withQueries : Bool) {U V n t : ℕ}
    (s : HardKeyValSeed U V n) (ht : t ≤ n) :
    ((s.modeOps withQueries).take (n + modeStride withQueries * t)).length =
      n + modeStride withQueries * t := by
  rw [List.length_take, s.length_modeOps, Nat.min_eq_left]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) n

open Classical in
/-- Domain of an indicator dictionary `u ↦ if u ∈ S then some (kv u).val else none` is `S`. -/
theorem dom_ite_eq {U V : ℕ} (S : Finset (Fin U)) (kv : Fin U → Fin V) :
    Dictionary.dom (fun u => if u ∈ S then some (kv u).val else none) = S :=
  Finset.ext fun u => by by_cases hu : u ∈ S <;> simp [hu]

open Classical in
/-- Pointwise indicator form of `windowDict` for a `HardKeyValSeed`. -/
theorem HardKeyValSeed.windowDict_eq_ite {U V n t : ℕ} (s : HardKeyValSeed U V n)
    (ht : t ≤ n) :
    (windowDict s.permKeyEmb (fun idx => s.kv (s.permKeyEmb idx)) t ht).val =
      fun u => if u ∈ s.activeKeys t ht then some (s.kv u).val else none := by
  rw [windowDict_coe]; funext u; split_ifs with hu
  · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hu
    rw [dictOfEmb_apply_self, windowVals_apply, windowEmb_apply]
  · exact dictOfEmb_apply_eq_none _ _ fun k heq =>
      hu (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, heq⟩)

open Classical in
/-- Decoded dictionary at meta-step `t ≤ n` of `s.modeOps withQueries`. -/
theorem HardKeyValSeed.decodeDict_memAt_modeOps (withQueries : Bool) {U V n t cells w : ℕ}
    {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (modeHorizon withQueries n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    (s : HardKeyValSeed U V n) (ht : t ≤ n) :
    decodeDict D_det (n + modeStride withQueries * t)
        (memAt D_det (s.modeOps withQueries) (n + modeStride withQueries * t)) =
      fun u => if u ∈ s.activeKeys t ht then some (s.kv u).val else none := by
  have hlen := s.length_take_modeOps withQueries ht
  exact (hlen ▸ decodeDict_runSeq_eq hcorr (s.validHistory_take_modeOps withQueries ht)
    (hlen.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) n))).trans
    ((s.run_take_modeOps_fst withQueries ht).trans (s.windowDict_eq_ite ht))

/-- Advancing the active window by `m` meta-operations deletes `segDeletedKeys` and inserts
`insertedSet`. -/
theorem HardKeyValSeed.activeKeys_add {U V n t₀ m : ℕ} (s : HardKeyValSeed U V n)
    (ht₀ : t₀ + m ≤ n) :
    s.activeKeys (t₀ + m) ht₀ =
      (s.activeKeys t₀ (by omega) \
        Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht₀)) ∪
      s.insertedSet t₀ m ht₀ := by
  have hdel (r : Fin m) : segDeletedKeys s.keys s.delPerm t₀ m ht₀ r =
      s.permKeyEmb ⟨t₀ + r.val, by omega⟩ := by
    simp only [segDeletedKeys_apply, HardKeyValSeed.permKeyEmb, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, liftDelPerm_apply_lt s.delPerm (by omega : t₀ + r.val < n)]
  have hins (r : Fin m) : segInsertedKeys s.keys t₀ m ht₀ r =
      s.permKeyEmb ⟨n + t₀ + r.val, by omega⟩ := by
    simp only [segInsertedKeys_apply, HardKeyValSeed.permKeyEmb, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, liftDelPerm_apply_ge s.delPerm
        (by omega : n ≤ n + t₀ + r.val) (by omega : n + t₀ + r.val < 2 * n)]
    exact congrArg s.keys (Fin.ext (Nat.add_assoc n t₀ r.val).symm)
  ext u
  simp only [HardKeyValSeed.activeKeys, HardKeyValSeed.insertedSet, Finset.mem_map,
    Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
    windowEmb_apply, hdel, hins]
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k.val < n - m
    · exact Or.inl ⟨⟨⟨m + k.val, by omega⟩, congrArg s.permKeyEmb (Fin.ext (by dsimp; omega))⟩,
        fun ⟨r, hr⟩ => by
          have := congrArg Fin.val (s.permKeyEmb.injective hr)
          dsimp at this
          omega⟩
    · exact Or.inr ⟨⟨k.val - (n - m), by omega⟩, congrArg s.permKeyEmb (Fin.ext (by dsimp; omega))⟩
  · rintro (⟨⟨k, rfl⟩, hnotD⟩ | ⟨r, rfl⟩)
    · have hge : m ≤ k.val := Nat.le_of_not_lt fun hlt =>
        hnotD ⟨⟨k.val, hlt⟩, congrArg s.permKeyEmb (Fin.ext rfl)⟩
      exact ⟨⟨k.val - m, by omega⟩, congrArg s.permKeyEmb (Fin.ext (by dsimp; omega))⟩
    · exact ⟨⟨n - m + r.val, by omega⟩, congrArg s.permKeyEmb (Fin.ext (by dsimp; omega))⟩

/-- The active key set at round `t₀` has cardinality `n`. -/
theorem card_activeKeys {U V n t₀ : ℕ} (s : HardKeyValSeed U V n) (ht₀ : t₀ ≤ n) :
    (s.activeKeys t₀ ht₀).card = n := by
  simp only [HardKeyValSeed.activeKeys, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The inserted key set over a window of length `r` has cardinality `r`. -/
theorem card_insertedSet {U V n t₀ r : ℕ} (s : HardKeyValSeed U V n) (hr : t₀ + r ≤ n) :
    (s.insertedSet t₀ r hr).card = r :=
  (Finset.card_image_of_injective _ (segInsertedKeys s.keys t₀ r hr).injective).trans
    (by simp only [Finset.card_univ, Fintype.card_fin])

/-- The segment deleted key set has cardinality `m`. -/
theorem card_deletedSet {U V n t₀ m : ℕ} (s : HardKeyValSeed U V n) (ht₀ : t₀ + m ≤ n) :
    (Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht₀)).card = m :=
  (Finset.card_image_of_injective _ (segDeletedKeys s.keys s.delPerm t₀ m ht₀).injective).trans
    (by simp only [Finset.card_univ, Fintype.card_fin])

/-- All keys deleted during `[t₀, t₀ + m)` are active at round `t₀`. -/
theorem segDeletedKeys_subset_activeKeys {U V n t₀ m : ℕ} (s : HardKeyValSeed U V n)
    (ht₀ : t₀ + m ≤ n) :
    Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht₀) ⊆
      s.activeKeys t₀ (Nat.le_of_add_right_le ht₀) := fun _ hu => by
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu
  refine Finset.mem_map.mpr ⟨⟨r.val, by omega⟩, Finset.mem_univ _, ?_⟩
  simp only [windowEmb_apply, HardKeyValSeed.permKeyEmb, segDeletedKeys_apply,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    liftDelPerm_apply_lt s.delPerm (by omega : t₀ + r.val < n)]

/-- Keys inserted during `[t₀, t₀ + r)` are disjoint from the keys active at round `t₀`. -/
theorem disjoint_insertedSet_activeKeys {U V n t₀ r : ℕ} (s : HardKeyValSeed U V n)
    (hr : t₀ + r ≤ n) :
    Disjoint (s.insertedSet t₀ r hr) (s.activeKeys t₀ (Nat.le_of_add_right_le hr)) :=
  Finset.disjoint_left.mpr fun _ hI hK => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hK
    simp only [windowEmb_apply, HardKeyValSeed.permKeyEmb, segInsertedKeys_apply,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hk
    have hv := congrArg Fin.val (s.keys.injective hk)
    by_cases hlt : t₀ + k.val < n
    · rw [liftDelPerm_apply_lt s.delPerm hlt] at hv
      exact absurd hv (by dsimp only; omega)
    · rw [liftDelPerm_apply_ge s.delPerm (by omega) (by omega)] at hv
      exact absurd hv (by dsimp only; omega)

/-- Segment slice `[t₀, t₀ + m)` of `s.modeOps withQueries` equals `s.modeCandidateOps` on the true
inserted key set `s.insertedSet t₀ m ht`. -/
theorem HardKeyValSeed.elemSlice_modeOps_eq_trueCandidate (withQueries : Bool) {U V n t₀ m : ℕ}
    (s : HardKeyValSeed U V n) (ht : t₀ + m ≤ n) :
    elemSlice n (modeStride withQueries) (s.modeOps withQueries) t₀ (t₀ + m) =
      s.modeCandidateOps withQueries t₀ m ht (s.insertedSet t₀ m ht) (card_insertedSet s ht) := by
  have hord := orderSubset_eq_of_embSetPermEquiv_fst (hS := card_insertedSet s ht)
    (Subtype.ext (embSetPermEquiv_fst m (segInsertedKeys s.keys t₀ m ht)))
  cases withQueries
  · simpa only [modeStride, Bool.false_eq_true, ↓reduceIte, modeOps, HardKeyValSeed.updateOps,
      modeCandidateOps, candidateUpdateOps, hord] using
      elemSlice_insertDeleteSeq_eq_candidate s.keys s.kv s.delPerm ht
  · simpa only [modeStride, ↓reduceIte, modeOps, HardKeyValSeed.ops, modeCandidateOps,
      HardKeyValSeed.candidateOps_eq, hord] using
      elemSlice_insertQueryDeleteSeq_eq_candidate s.keys s.kv s.delPerm ht

private theorem map_seedSeq_uniformOfFintype_hardKeyValSeed {U V n : ℕ}
    (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    (seq : (Fin (2 * n) ↪ Fin U) → (Fin (2 * n) → Fin V) →
      Equiv.Perm (Fin n) → List (Dynamic.Op U)) {dist : PMF (List (Dynamic.Op U))}
    (hdist : letI : Nonempty (Fin (2 * n) ↪ Fin U) := ⟨Fin.castLEEmb hU⟩
      letI : Nonempty (Fin V) := ⟨⟨0, hV⟩⟩
      dist = (PMF.uniformOfFintype (Fin (2 * n) ↪ Fin U)).bind fun keys =>
        (PMF.uniformOfFintype (Fin U → Fin V)).bind fun kv =>
          (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun delPerm =>
            seq keys (fun idx => kv (keys idx)) delPerm) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    (PMF.uniformOfFintype (HardKeyValSeed U V n)).map
      (fun s => seq s.keys (fun idx => s.kv (s.keys idx)) s.delPerm) = dist := by
  let _ : Nonempty (Fin (2 * n) ↪ Fin U) := ⟨Fin.castLEEmb hU⟩
  let _ : Nonempty (Fin V) := ⟨⟨0, hV⟩⟩
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  let e : ((Fin (2 * n) ↪ Fin U) × (Fin U → Fin V) × Equiv.Perm (Fin n)) ≃
      HardKeyValSeed U V n :=
    ⟨fun ⟨k, kv, d⟩ => ⟨k, kv, d⟩, fun s => (s.keys, s.kv, s.delPerm),
      fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
  rw [hdist]
  relabel_uniform e

/-- Pushing `PMF.uniformOfFintype (HardKeyValSeed U V n)` forward by `HardKeyValSeed.ops` recovers
`insertQueryDeleteDist U V n hU hV`. -/
theorem map_ops_uniformOfFintype_hardKeyValSeed {U V n : ℕ} (hU : 2 * n ≤ U) (hV : 1 ≤ V) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    (PMF.uniformOfFintype (HardKeyValSeed U V n)).map HardKeyValSeed.ops =
      insertQueryDeleteDist U V n hU hV :=
  map_seedSeq_uniformOfFintype_hardKeyValSeed hU hV _ (insertQueryDeleteDist_eq_bind_keyVals hU hV)

/-- Pushing `PMF.uniformOfFintype (HardKeyValSeed U V n)` forward by `HardKeyValSeed.modeOps`
recovers `modeDist withQueries U V n hU hV`. -/
theorem map_modeOps_uniformOfFintype_hardKeyValSeed (withQueries : Bool) {U V n : ℕ}
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    (PMF.uniformOfFintype (HardKeyValSeed U V n)).map (HardKeyValSeed.modeOps withQueries) =
      modeDist withQueries U V n hU hV := by
  cases withQueries
  · rw [modeDist_false]
    exact map_seedSeq_uniformOfFintype_hardKeyValSeed hU hV _
      (insertDeleteDist_eq_bind_keyVals hU hV)
  · rw [modeDist_true]
    exact map_ops_uniformOfFintype_hardKeyValSeed hU hV

end Cslib.DataStructure.Dictionary.CellProbe
