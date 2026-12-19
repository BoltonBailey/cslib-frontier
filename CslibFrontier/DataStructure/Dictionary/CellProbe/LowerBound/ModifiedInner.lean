/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.CellProbe.OuterGame
import CslibFrontier.DataStructure.Dictionary.CellProbe.LowerBound.PrefixMessage

/-!
# Section 8.1 Modified Inner Game and Outer Lemmas

Public endpoints for the Section 8.1 query-free inner game of [LiLiangYuZhou2023] (Lemma 8.1,
pp. 28–30): `queryFreeInnerDist`, its consistency probability bound, segment-rest expectation bound,
the update-only `OuterLemma` (`outer_lemma_insertDelete`), and the large-value `OuterLemma`
(`outer_lemma_largeVal_insertQueryDelete`).

All internal replay, symmetry, target-fiber, and prefix-free message helpers are imported privately
so downstream callers receive only these five public declarations.

## Main definitions

* `Cslib.DataStructure.Dictionary.CellProbe.queryFreeInnerDist`: conditional `(seed, B)`
  distribution for the query-free inner game of Section 8.1.

## Main results

* `Cslib.DataStructure.Dictionary.CellProbe.prob_isModeSeedConsistent_queryFreeInnerDist_le`:
  Section 8.1 Lemma 8.1 consistency upper bound.
* `Cslib.DataStructure.Dictionary.CellProbe.expected_card_modeConsistent_segmentRest_lt_half_le`:
  half-block consistency expectation bound.
* `Cslib.DataStructure.Dictionary.CellProbe.outer_lemma_insertDelete`: update-only `OuterLemma`.
* `Cslib.DataStructure.Dictionary.CellProbe.outer_lemma_largeVal_insertQueryDelete`: large-value
  (`V > U ^ 3`) `OuterLemma` for `insertQueryDeleteDist`.
-/

public section

open scoped BigOperators ENNReal

namespace Cslib.DataStructure.Dictionary.CellProbe

open Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.Probability

/-! #### Public Section 8.1 theorems (Lemma 8.1 and update-only / large-value `OuterLemma`) -/

open Classical in
/-- Query-free inner-game conditional `(seed, B)` distribution sampling `B ⊆ Finset.univ \ K`
uniformly among `m`-subsets with `(A ∩ B).card = g` under `3 * n ≤ U` ([LiLiangYuZhou2023],
Section 8.1, Lemma 8.1, p. 28 / PDF p. 29). -/
noncomputable def queryFreeInnerDist {U V n : ℕ} (t₀ m g : ℕ) (hU : 3 * n ≤ U) (hV : 1 ≤ V)
    (hg : g ≤ m) (ht₀ : t₀ + m ≤ n) :
    PMF (HardKeyValSeed U V n × Finset (Fin U)) :=
  innerPoolDist (by omega) hV
    (fun s => (((Finset.univ \ s.activeKeys t₀ (Nat.le_of_add_right_le ht₀)).powersetCard m).filter
      fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g))
    (sdiffPoolCtx t₀ m g ht₀ hg (by omega)).hne

open Classical in
/-- **Lemma 8.1** ([LiLiangYuZhou2023], Section 8.1, pp. 28–30 / PDF pp. 29–31, adapted with the
deterministic `c = 1` probe cap and Step 6 internal Markov sub-conditioning): under `3 * n ≤ U`,
`2 ≤ m`, `2 * m ≤ n`, and `g < m / 2`, the probability of `IsModeSeedConsistent` on
`queryFreeInnerDist` (`|A ∩ B| = g`) is at most `U ^ (-γ * m)`. -/
theorem prob_isModeSeedConsistent_queryFreeInnerDist_le (withQueries : Bool)
    {U V n t₀ m g cells w : ℕ} {γ R t : ℝ}
    (hU : 3 * n ≤ U) (hV : 1 ≤ V) (hm : 2 ≤ m) (hm_n : 2 * m ≤ n)
    (hg : g < m / 2) (ht₀ : t₀ + m ≤ n)
    (hspace : ((cells * w : ℕ) : ℝ) ≤ benchmarkBits U V n + R)
    (hbudget : 2 * R + 7 * (m : ℝ) + 2 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) +
      2 * γ * (m : ℝ) * Real.logb 2 U ≤
      ((m : ℝ) / 2) * Real.logb 2 V - (m : ℝ) * Real.logb 2 ((U : ℝ) / (n : ℝ)))
    {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (modeHorizon withQueries n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2) :
    (((queryFreeInnerDist t₀ m g hU hV (by omega) ht₀).map fun sb =>
      decide (IsModeSeedConsistent withQueries D_det t₀ m ht₀ γ t sb.1 sb.2)) true).toReal ≤
      (U : ℝ) ^ (-γ * (m : ℝ)) :=
  prob_queryFreePool_eq_le withQueries hU hV hm hm_n hg hspace hbudget hcorr
    (sdiffPoolCtx t₀ m g ht₀ (by omega) (by omega))

open Classical in
/-- Claim 4.2 far-candidate expectation bound for `IsModeSeedConsistent` over the remaining
inserted-key pool `s.insertedSet t₀ r_rest hrest` ([LiLiangYuZhou2023], Section 4.3, Claim 4.2,
p. 17 / PDF p. 18 and Section 8.1, Lemma 8.1, p. 28 / PDF p. 29). -/
theorem expected_card_modeConsistent_segmentRest_lt_half_le (withQueries : Bool)
    {U V n t₀ m r_rest cells w : ℕ} {γ R t : ℝ}
    (hU : 3 * n ≤ U) (hV : 1 ≤ V) (hm : 2 ≤ m) (hm_n : 2 * m ≤ n)
    (hrest_ge : 2 * m ≤ r_rest) (hrest : t₀ + r_rest ≤ n)
    (hspace : ((cells * w : ℕ) : ℝ) ≤ benchmarkBits U V n + R)
    (hbudget : 2 * R + 7 * (m : ℝ) + 2 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) +
      2 * γ * (m : ℝ) * Real.logb 2 U ≤
      ((m : ℝ) / 2) * Real.logb 2 V - (m : ℝ) * Real.logb 2 ((U : ℝ) / (n : ℝ)))
    {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (modeHorizon withQueries n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2) :
    let ht₀ : t₀ + m ≤ n := by omega
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    (∑ s : HardKeyValSeed U V n, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
      ((((((s.insertedSet t₀ r_rest hrest).powersetCard m).filter fun B =>
        (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2).filter
        (IsModeSeedConsistent withQueries D_det t₀ m ht₀ γ t s)).card : ℕ) : ℝ)) ≤
      (r_rest.choose m : ℝ) * (U : ℝ) ^ (-γ * (m : ℝ)) := by
  dsimp only
  let ctx0 := segRestPoolCtx (U := U) (V := V) t₀ m r_rest 0 hrest (Nat.zero_le m) (by omega)
  exact (prob_and_expect_innerPoolDist_lt_half_le (by omega) hV (by omega) hrest_ge
    (Real.rpow_nonneg (Nat.cast_nonneg U) _) ctx0.pool ctx0.hcard ctx0.hA
    (IsModeSeedConsistent withQueries D_det t₀ m (by omega) γ t)
    (fun g hg _ => prob_queryFreePool_eq_le withQueries hU hV hm hm_n hg hspace hbudget hcorr
      (segRestPoolCtx t₀ m r_rest g hrest (by omega) (by omega))) (ctx0.nonempty_slice_lt hm)).2

private theorem outer_lemma_of_val_budget (withQueries : Bool) {U V n cells w : ℕ}
    {R_outer R_inner γ t : ℝ} (hU : 3 * n ≤ U) (hV : 1 ≤ V)
    (hspace_outer : ((cells * w : ℕ) : ℝ) ≤ benchmarkBits U V n + R_outer)
    (hspace_inner : ((cells * w : ℕ) : ℝ) ≤ benchmarkBits U V n + R_inner)
    (T : MetaTree) {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (modeHorizon withQueries n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    (hγ : 0 < γ) (ht : 0 < t) {ℓ b : ℕ} (hℓ : 1 ≤ ℓ)
    (ht_stop : T.nodeStop (ℓ + 1) b ≤ n)
    (hF_lo : 2 ^ 64 ≤ T.fanout (ℓ + 1))
    (hF_hi : (T.fanout (ℓ + 1) : ℝ) ≤ (γ / 2) * Real.logb 2 U)
    (hR_outer : 100 * R_outer ≤ (T.blockSize (ℓ + 1) : ℝ) * Real.logb 2 (T.fanout (ℓ + 1)))
    (hbudget_inner : 2 * R_inner + 7 * (T.blockSize ℓ : ℝ) + 2 * (T.blockSize ℓ : ℝ) * t +
      γ * (T.blockSize ℓ : ℝ) * (w : ℝ) + 2 * γ * (T.blockSize ℓ : ℝ) * Real.logb 2 U ≤
      ((T.blockSize ℓ : ℝ) / 2) * Real.logb 2 V -
        (T.blockSize ℓ : ℝ) * Real.logb 2 ((U : ℝ) / (n : ℝ))) :
    (γ / 100) * (T.blockSize (ℓ + 1) : ℝ) ≤
        ∑' ops, (modeDist withQueries U V n
          (Nat.le_trans (Nat.mul_le_mul_right n (by decide)) hU) hV ops).toReal *
          (T.nodeCost D_det n (modeStride withQueries) ops ℓ b : ℝ) ∨
      (1 / 16) * (T.blockSize (ℓ + 1) : ℝ) * t ≤
        ∑' ops, (modeDist withQueries U V n
          (Nat.le_trans (Nat.mul_le_mul_right n (by decide)) hU) hV ops).toReal *
          (T.nodeProbes D_det n (modeStride withQueries) ops (ℓ + 1) b : ℝ) := by
  have hm_ge2 : 2 ≤ T.blockSize ℓ :=
    (Nat.pow_le_pow_right (by decide) hℓ).trans (T.two_pow_le_blockSize ℓ)
  have hF_ge2 : 2 ≤ T.fanout (ℓ + 1) := T.two_le_fanout (Nat.le_add_left 1 ℓ)
  have hm_n : 2 * T.blockSize ℓ ≤ n := by
    clear hF_lo
    have h1 : 2 * T.blockSize ℓ ≤ T.blockSize ℓ * T.fanout (ℓ + 1) := by
      rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hF_ge2
    have h2 : T.blockSize (ℓ + 1) ≤ T.nodeStop (ℓ + 1) b :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos b)
    rw [T.blockSize_succ] at h2; omega
  have hU2 : 2 ≤ U := by clear hF_lo; omega
  exact outer_node_lower_bound withQueries
    (Nat.le_trans (Nat.mul_le_mul_right n (by decide)) hU) hU2 hV hspace_outer T hcorr
    hγ ht hℓ ht_stop hF_lo hF_hi hR_outer fun i _ => by
      clear hF_lo
      have hFh : 2 ≤ T.fanout (ℓ + 1) - i.val := by omega
      exact expected_card_modeConsistent_segmentRest_lt_half_le withQueries hU hV hm_ge2 hm_n
        (Nat.mul_le_mul_right _ hFh) (nodeStart_add_rest_le T ht_stop i.val i.isLt.le)
        hspace_inner hbudget_inner hcorr

/-- Update-only **Outer Lemma** on `insertDeleteDist` ([LiLiangYuZhou2023], Section 8.1, pp. 27–30 /
PDF pp. 28–31, combining Protocol 1 `outer_node_lower_bound false` with Lemma 8.1). -/
theorem outer_lemma_insertDelete {U V n cells w : ℕ} {R_outer R_inner γ t : ℝ}
    (hU : 3 * n ≤ U) (hV : 1 ≤ V)
    (hspace_outer : ((cells * w : ℕ) : ℝ) ≤ benchmarkBits U V n + R_outer)
    (hspace_inner : ((cells * w : ℕ) : ℝ) ≤ benchmarkBits U V n + R_inner)
    (T : MetaTree) {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (3 * n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    (hγ : 0 < γ) (ht : 0 < t) {ℓ b : ℕ} (hℓ : 1 ≤ ℓ)
    (ht_stop : T.nodeStop (ℓ + 1) b ≤ n)
    (hF_lo : 2 ^ 64 ≤ T.fanout (ℓ + 1))
    (hF_hi : (T.fanout (ℓ + 1) : ℝ) ≤ (γ / 2) * Real.logb 2 U)
    (hR_outer : 100 * R_outer ≤ (T.blockSize (ℓ + 1) : ℝ) * Real.logb 2 (T.fanout (ℓ + 1)))
    (hbudget_inner : 2 * R_inner + 7 * (T.blockSize ℓ : ℝ) + 2 * (T.blockSize ℓ : ℝ) * t +
      γ * (T.blockSize ℓ : ℝ) * (w : ℝ) + 2 * γ * (T.blockSize ℓ : ℝ) * Real.logb 2 U ≤
      ((T.blockSize ℓ : ℝ) / 2) * Real.logb 2 V -
        (T.blockSize ℓ : ℝ) * Real.logb 2 ((U : ℝ) / (n : ℝ))) :
    (γ / 100) * (T.blockSize (ℓ + 1) : ℝ) ≤
        ∑' ops, (insertDeleteDist U V n (Nat.le_trans (Nat.mul_le_mul_right n (by decide)) hU)
          hV ops).toReal * (T.nodeCost D_det n 2 ops ℓ b : ℝ) ∨
      (1 / 16) * (T.blockSize (ℓ + 1) : ℝ) * t ≤
        ∑' ops, (insertDeleteDist U V n (Nat.le_trans (Nat.mul_le_mul_right n (by decide)) hU)
          hV ops).toReal * (T.nodeProbes D_det n 2 ops (ℓ + 1) b : ℝ) := by
  exact
    outer_lemma_of_val_budget false hU hV hspace_outer hspace_inner T
      (by simpa only [modeHorizon, modeStride, Bool.false_eq_true, ↓reduceIte,
        show n + 2 * n = 3 * n by ring] using hcorr)
      hγ ht hℓ ht_stop hF_lo hF_hi hR_outer hbudget_inner

/-- Large-value **Outer Lemma** on `insertQueryDeleteDist` ([LiLiangYuZhou2023], Sections 7 and 8.1,
combining `outer_node_lower_bound true` with Lemma 8.1 so word sizes `w = Θ(log U + log V)` remain
covered when `V > U ^ 3` without secondary hash-table reductions). -/
theorem outer_lemma_largeVal_insertQueryDelete {U V n cells w : ℕ} {R_outer R_inner γ t : ℝ}
    (hU : 3 * n ≤ U) (hV : 1 ≤ V)
    (hspace_outer : ((cells * w : ℕ) : ℝ) ≤ benchmarkBits U V n + R_outer)
    (hspace_inner : ((cells * w : ℕ) : ℝ) ≤ benchmarkBits U V n + R_inner)
    (T : MetaTree) {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    (hγ : 0 < γ) (ht : 0 < t) {ℓ b : ℕ} (hℓ : 1 ≤ ℓ)
    (ht_stop : T.nodeStop (ℓ + 1) b ≤ n)
    (hF_lo : 2 ^ 64 ≤ T.fanout (ℓ + 1))
    (hF_hi : (T.fanout (ℓ + 1) : ℝ) ≤ (γ / 2) * Real.logb 2 U)
    (hR_outer : 100 * R_outer ≤ (T.blockSize (ℓ + 1) : ℝ) * Real.logb 2 (T.fanout (ℓ + 1)))
    (hbudget_inner : 2 * R_inner + 7 * (T.blockSize ℓ : ℝ) + 2 * (T.blockSize ℓ : ℝ) * t +
      γ * (T.blockSize ℓ : ℝ) * (w : ℝ) + 2 * γ * (T.blockSize ℓ : ℝ) * Real.logb 2 U ≤
      ((T.blockSize ℓ : ℝ) / 2) * Real.logb 2 V -
        (T.blockSize ℓ : ℝ) * Real.logb 2 ((U : ℝ) / (n : ℝ))) :
    (γ / 100) * (T.blockSize (ℓ + 1) : ℝ) ≤
        ∑' ops, (insertQueryDeleteDist U V n
          (Nat.le_trans (Nat.mul_le_mul_right n (by decide)) hU) hV ops).toReal *
          (T.nodeCost D_det n 3 ops ℓ b : ℝ) ∨
      (1 / 16) * (T.blockSize (ℓ + 1) : ℝ) * t ≤
        ∑' ops, (insertQueryDeleteDist U V n
          (Nat.le_trans (Nat.mul_le_mul_right n (by decide)) hU) hV ops).toReal *
          (T.nodeProbes D_det n 3 ops (ℓ + 1) b : ℝ) := by
  exact
    outer_lemma_of_val_budget true hU hV hspace_outer hspace_inner T
      (by simpa only [modeHorizon, modeStride, ↓reduceIte,
        show n + 3 * n = 4 * n by ring] using hcorr)
      hγ ht hℓ ht_stop hF_lo hF_hi hR_outer hbudget_inner

end Cslib.DataStructure.Dictionary.CellProbe
