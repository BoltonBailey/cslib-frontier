/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.CellProbe.InnerGame.PoolDist
import CslibFrontier.DataStructure.Dictionary.CellProbe.InnerGame.Internal
import CslibFrontier.DataStructure.Dictionary.CellProbe.InnerGame.PostMemDiffCode
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Probability.Coding.PrefixFreeEntropy
import CslibFrontier.Probability.Coding.SetSeparator
import CslibFrontier.Probability.Conditioning.Observation
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# Section 5 Inner Game Distributions and Consistency Bounds

Section 5's single-segment inner communication game and entropy compression argument from
[LiLiangYuZhou2023], Sections 4.2, 4.3, and 5, proving Lemma 5.1, Lemma 4.4, and Claim 4.2's
far-candidate expectation bound over both `Finset.univ \ K` and `s.insertedSet t₀ r_rest`.

## Main definitions

* `Cslib.DataStructure.Dictionary.CellProbe.section5Dist`,
  `Cslib.DataStructure.Dictionary.CellProbe.section5LtHalfDist`,
  `Cslib.DataStructure.Dictionary.CellProbe.segmentRestDist`,
  `Cslib.DataStructure.Dictionary.CellProbe.segmentRestLtHalfDist`

## Main results

* `Cslib.DataStructure.Dictionary.CellProbe.toReal_section5Dist_apply`,
  `Cslib.DataStructure.Dictionary.CellProbe.toReal_section5LtHalfDist_apply`,
  `Cslib.DataStructure.Dictionary.CellProbe.toReal_segmentRestDist_apply`,
  `Cslib.DataStructure.Dictionary.CellProbe.toReal_segmentRestLtHalfDist_apply`
* `Cslib.DataStructure.Dictionary.CellProbe.prob_isCappedConsistent_section5_le`,
  `Cslib.DataStructure.Dictionary.CellProbe.prob_isCappedConsistent_section5_lt_half_le`,
  `Cslib.DataStructure.Dictionary.CellProbe.prob_isCappedConsistent_segmentRest_le`,
  `Cslib.DataStructure.Dictionary.CellProbe.prob_isCappedConsistent_segmentRest_lt_half_le`,
  `Cslib.DataStructure.Dictionary.CellProbe.expected_card_cappedConsistent_segmentRest_lt_half_le`

## References

* [T. Li, J. Liang, H. Yu and R. Zhou, *Tight Cell-Probe Lower Bounds for Dynamic Succinct
  Dictionaries*][LiLiangYuZhou2023], Sections 4.2, 4.3, and 5 (`arXiv:2306.02253v3`).
-/

public section

namespace Cslib.DataStructure.Dictionary.CellProbe

open Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.BitString Cslib.Probability Cslib.Probability.Coding InformationTheory
open InnerGame.Internal
open Finset (orderSubset image_orderSubset orderSubset_congr
  orderSubset_eq_of_embSetPermEquiv_fst embSetPermEquiv_fst)
open scoped BigOperators ENNReal

/-! ### Seven-part prefix-free encoding and Section 5.2 log budget -/

section InnerEncoding

variable {U V n t₀ m cells w : ℕ}
  (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)

private abbrev innerOpsA (s : HardKeyValSeed U V n) (t₀ m : ℕ) : List (Dynamic.Op U) :=
  elemSlice n 3 s.ops t₀ (t₀ + m)

open Classical in
private noncomputable def innerOpsB (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n)
    (sb : HardKeyValSeed U V n × Finset (Fin U)) : List (Dynamic.Op U) :=
  if hB : sb.2.card = m then sb.1.candidateOps t₀ m ht₀ sb.2 hB else []

private abbrev innerPostMem (s : HardKeyValSeed U V n) (t₀ m : ℕ) : Mem cells w :=
  (D_det.runInterval (n + 3 * t₀) (memAt D_det s.ops (n + 3 * t₀)) (innerOpsA s t₀ m)).2

open Classical in
private noncomputable abbrev innerProbedPair (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n)
    (sb : HardKeyValSeed U V n × Finset (Fin U)) : Finset (Fin cells) × Finset (Fin cells) :=
  let C_bef := memAt D_det sb.1.ops (n + 3 * t₀)
  let S_B := D_det.probedCellsInterval (n + 3 * t₀) C_bef (innerOpsB t₀ m ht₀ sb)
  (S_B, D_det.probedCellsInterval (n + 3 * t₀) C_bef (innerOpsA sb.1 t₀ m) \ S_B)

open Classical in
private noncomputable def innerDeletionPassSet (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n)
    (mask : Finset (Fin cells)) (sb : HardKeyValSeed U V n × Finset (Fin U)) :
    Finset (Finset (Fin U)) :=
  if hB : sb.2.card = m then
    let C_mix := mixMem (memAt D_det sb.1.ops (n + 3 * t₀)) (innerPostMem D_det sb.1 t₀ m) mask
    ((Finset.univ : Finset (Fin U)).powersetCard m).filter fun D_c =>
      ∃ hD : D_c.card = m, passesDeletionTest D_det (n + 3 * t₀) C_mix mask sb.2 hB
        (innerObs t₀ m ht₀ sb).insPerm (innerObs t₀ m ht₀ sb).delPerm sb.1.kv D_c hD
  else ∅

open Classical in
private noncomputable def innerPoolMsg (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n)
    (enc_sep : Finset (Fin cells) × Finset (Fin cells) → List Bool)
    (sep : List Bool → Fin cells → Bool) (sb : HardKeyValSeed U V n × Finset (Fin U)) :
    List Bool :=
  let C_bef := memAt D_det sb.1.ops (n + 3 * t₀)
  let m₄ := enc_sep (innerProbedPair D_det t₀ m ht₀ sb)
  let mask := sepSet sep m₄
  let K_after :=
    Dictionary.dom (decodeDict D_det (n + 3 * (t₀ + m)) (innerPostMem D_det sb.1 t₀ m))
  encodeMemFinset ((Finset.univ : Finset (Fin U)).powersetCard m) (U.choose m) sb.2 ++
    (encodeRestr sb.2 sb.1.kv ++
      (encodeFintype (mixMem C_bef (innerPostMem D_det sb.1 t₀ m) mask) ++
        (m₄ ++
          (encodeMemFinset (innerDeletionPassSet D_det t₀ m ht₀ mask sb) ((n + m).choose m)
              (Finset.univ.image (segDeletedKeys sb.1.keys sb.1.delPerm t₀ m ht₀)) ++
            (postMemDiffCode D_det (n + 3 * t₀) C_bef mask (innerOpsA sb.1 t₀ m)
                (innerOpsB t₀ m ht₀ sb) ++
              encodeMemFinset (K_after.powersetCard m) (n.choose m) (sb.1.insertedSet t₀ m ht₀))))))

open Classical in
private theorem innerOpsB_eq_candidate (ht₀ : t₀ + m ≤ n)
    (sb : HardKeyValSeed U V n × Finset (Fin U)) (hB : sb.2.card = m) :
    innerOpsB t₀ m ht₀ sb = candidateQueryDeleteInsertOps
      (orderSubset _ (card_deletedSet sb.1 ht₀) (innerObs t₀ m ht₀ sb).delPerm)
      (orderSubset sb.2 hB (innerObs t₀ m ht₀ sb).insPerm) sb.1.kv := by
  dsimp only [innerObs]
  rw [innerOpsB, dite_eq_left hB, HardKeyValSeed.candidateOps_eq]
  congr 1
  exact congrArg DFunLike.coe (orderSubset_eq_of_embSetPermEquiv_fst
    (Subtype.ext (embSetPermEquiv_fst m (segDeletedKeys sb.1.keys sb.1.delPerm t₀ m ht₀)))).symm

open Classical in
private theorem expected_length_innerPoolMsg_le {γ R t : ℝ}
    (ht₀ : t₀ + m ≤ n) (hU : 4 * n ≤ U) (hV : 1 ≤ V)
    (hspace : ((cells * w : ℕ) : ℝ) ≤ Real.logb 2 (U.choose n) + (n : ℝ) * Real.logb 2 V + R)
    (p : PMF (HardKeyValSeed U V n × Finset (Fin U)))
    (hp_supp : ∀ sb ∈ p.support,
      sb.2.card = m ∧
        IsCappedConsistent D_det (n + 3 * t₀) (memAt D_det sb.1.ops (n + 3 * t₀)) γ m t
          (innerOpsA sb.1 t₀ m) (innerOpsB t₀ m ht₀ sb))
    {enc_sep : Finset (Fin cells) × Finset (Fin cells) → List Bool}
    {sep : List Bool → Fin cells → Bool}
    (hsep_corr : ∀ S₁ S₂ : Finset (Fin cells), Disjoint S₁ S₂ →
      (∀ x ∈ S₁, sep (enc_sep (S₁, S₂)) x = true) ∧
      (∀ x ∈ S₂, sep (enc_sep (S₁, S₂)) x = false))
    (hsep_len : ∑ sb, (p sb).toReal *
        ((enc_sep (innerProbedPair D_det t₀ m ht₀ sb)).length : ℝ) ≤
      2 * (∑ sb, (p sb).toReal *
        (((innerProbedPair D_det t₀ m ht₀ sb).1.card +
          (innerProbedPair D_det t₀ m ht₀ sb).2.card : ℕ) : ℝ)) + 7) :
    ∑ sb, (p sb).toReal * ((innerPoolMsg D_det t₀ m ht₀ enc_sep sep sb).length : ℝ) ≤
      Real.logb 2 (U.choose m) + Real.logb 2 (U.choose n) + ((n + m : ℕ) : ℝ) * Real.logb 2 V +
        R + Real.logb 2 ((n + m).choose m) + Real.logb 2 (n.choose m) +
        6 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) + 11 := by
  have hcard : ∑ sb, (p sb).toReal *
      (((innerProbedPair D_det t₀ m ht₀ sb).1.card +
        (innerProbedPair D_det t₀ m ht₀ sb).2.card : ℕ) : ℝ) ≤ 2 * (m : ℝ) * t :=
    PMF.sum_toReal_mul_le_of_support p fun sb hsb => by
      obtain ⟨_, _, hSA_c, hSB_c⟩ := hp_supp sb hsb
      cast_linarith [show (innerProbedPair D_det t₀ m ht₀ sb).2.card ≤
          (D_det.probedCellsInterval (n + 3 * t₀) (memAt D_det sb.1.ops (n + 3 * t₀))
            (innerOpsA sb.1 t₀ m)).card from Finset.card_le_card Finset.sdiff_subset,
        hSA_c, hSB_c]
  set C_const := Real.logb 2 (U.choose m) + (m : ℝ) * Real.logb 2 V + ((cells * w : ℕ) : ℝ) +
    Real.logb 2 ((n + m).choose m) + Real.logb 2 (n.choose m) +
    2 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) + 4
  have hpt : ∑ sb, (p sb).toReal * ((innerPoolMsg D_det t₀ m ht₀ enc_sep sep sb).length : ℝ) ≤
      ∑ sb, (p sb).toReal *
        (C_const + ((enc_sep (innerProbedPair D_det t₀ m ht₀ sb)).length : ℝ)) := by
    refine PMF.sum_toReal_mul_mono_support p fun sb hsb => ?_
    obtain ⟨hB_c, hcap⟩ := hp_supp sb hsb
    set mask := sepSet sep (enc_sep (innerProbedPair D_det t₀ m ht₀ sb))
    have hm2 : ((encodeRestr sb.2 sb.1.kv).length : ℝ) ≤ (m : ℝ) * Real.logb 2 V + 1 := by
      simpa only [length_encodeRestr, Fintype.card_fin, hB_c, Nat.cast_pow, Real.logb_pow] using
        (clog_two_lt_logb_add_one (pow_pos (by omega : 0 < V) m)).le
    have hm3 : ((encodeFintype (mixMem (memAt D_det sb.1.ops (n + 3 * t₀))
        (innerPostMem D_det sb.1 t₀ m) mask)).length : ℝ) = ((cells * w : ℕ) : ℝ) := by
      simp [length_encodeFintype, ← pow_mul, Nat.clog_pow _ _ Nat.one_lt_two, mul_comm]
    have hs := hsep_corr _ _ (Finset.disjoint_sdiff :
      Disjoint (innerProbedPair D_det t₀ m ht₀ sb).1 (innerProbedPair D_det t₀ m ht₀ sb).2)
    have hmdiff := length_postMemDiffCode_le D_det (n + 3 * t₀)
      (memAt D_det sb.1.ops (n + 3 * t₀)) mask (innerOpsA sb.1 t₀ m) (innerOpsB t₀ m ht₀ sb)
      hcap.1 hcap.2.2 (subset_sepSet_and_disjoint hs.1 hs.2).1
    simp only [innerPoolMsg, List.length_append, length_encodeMemFinset, Nat.cast_add, C_const]
    linarith only [hm2, hm3, hmdiff,
      (clog_two_lt_logb_add_one (Nat.choose_pos (show m ≤ U by omega))).le,
      (clog_two_lt_logb_add_one (Nat.choose_pos (Nat.le_add_left m n))).le,
      (clog_two_lt_logb_add_one (Nat.choose_pos (show m ≤ n by omega))).le]
  simp only [mul_add, Finset.sum_add_distrib, PMF.sum_toReal_mul_const] at hpt
  rw [Nat.cast_add]
  dsimp only [C_const] at hpt
  linarith only [hpt, hspace, hsep_len, hcard]

variable {D_det} (ht₀ : t₀ + m ≤ n)
  (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
    (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)

include ht₀ hcorr

open Classical in
private theorem decodeDict_segPostMem_eq (s : HardKeyValSeed U V n) :
    decodeDict D_det (n + 3 * (t₀ + m)) (innerPostMem D_det s t₀ m) =
      fun u => if u ∈ (s.activeKeys t₀ (Nat.le_of_add_right_le ht₀) \
          Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht₀)) ∪
          s.insertedSet t₀ m ht₀
        then some (s.kv u).val else none := by
  rw [innerPostMem, ← memAt_eq_runInterval_elemSlice D_det n 3 s.ops (Nat.le_add_right t₀ m)]
  have hd := s.decodeDict_memAt_modeOps true
    (by simpa [modeHorizon, modeStride, show n + 3 * n = 4 * n by ring] using hcorr) ht₀
  simp only [modeStride, HardKeyValSeed.modeOps, ↓reduceIte] at hd
  rw [hd, s.activeKeys_add ht₀]

open Classical in
private theorem innerDeletionPassSet_spec (sb : HardKeyValSeed U V n × Finset (Fin U))
    (hB : sb.2.card = m) (hBK : Disjoint sb.2 (sb.1.activeKeys t₀ (Nat.le_of_add_right_le ht₀)))
    (mask : Finset (Fin cells)) (hmask : (innerProbedPair D_det t₀ m ht₀ sb).1 ⊆ mask) :
    let D := Finset.univ.image (segDeletedKeys sb.1.keys sb.1.delPerm t₀ m ht₀)
    let C_mix := mixMem (memAt D_det sb.1.ops (n + 3 * t₀)) (innerPostMem D_det sb.1 t₀ m) mask
    D ∈ innerDeletionPassSet D_det t₀ m ht₀ mask sb ∧
      (innerDeletionPassSet D_det t₀ m ht₀ mask sb).card ≤ (n + m).choose m ∧
      ∀ r : Fin m,
        queryOutAt (D_det.runInterval (n + 3 * t₀) C_mix (innerOpsB t₀ m ht₀ sb)).1 r.val =
          some (sb.1.kv (orderSubset D (card_deletedSet sb.1 ht₀)
            (innerObs t₀ m ht₀ sb).delPerm r)).val := by
  dsimp only
  set K := sb.1.activeKeys t₀ (Nat.le_of_add_right_le ht₀)
  have hst₀ := (sb.1.run_take_ops_fst (Nat.le_of_add_right_le ht₀)).trans
    (sb.1.windowDict_eq_ite (Nat.le_of_add_right_le ht₀))
  have hvh_b := sb.1.validHistory_take_modeOps true (Nat.le_of_add_right_le ht₀)
  have hlen_b := sb.1.length_take_modeOps true (Nat.le_of_add_right_le ht₀)
  simp only [modeStride, HardKeyValSeed.modeOps, ↓reduceIte] at hvh_b hlen_b
  have hdom_b : Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U)
      (sb.1.ops.take (n + 3 * t₀))).1 = K := hst₀ ▸ dom_ite_eq _ _
  rw [innerProbedPair, innerOpsB_eq_candidate ht₀ sb hB] at hmask
  rw [innerOpsB_eq_candidate ht₀ sb hB]
  obtain ⟨hpass_D, hq_D⟩ := passesDeletionTest_and_queryOutAt_eq hcorr hlen_b ht₀ hvh_b
    hB (card_deletedSet sb.1 ht₀)
    (fun u hu => by
      rw [congrFun hst₀ u, ite_eq_left (segDeletedKeys_subset_activeKeys sb.1 ht₀ hu)])
    hmask
  have hsub_KB : innerDeletionPassSet D_det t₀ m ht₀ mask sb ⊆ (K ∪ sb.2).powersetCard m :=
    fun D_c hDc => by
      simp only [innerDeletionPassSet, dite_eq_left hB, Finset.mem_filter,
        Finset.mem_powersetCard] at hDc ⊢
      obtain ⟨⟨_, hDc_m⟩, _, hpc⟩ := hDc
      exact ⟨hdom_b ▸ subset_union_of_passesDeletionTest hcorr hlen_b ht₀ hvh_b hB hDc_m hpc, hDc_m⟩
  refine ⟨?_, (Finset.card_le_card hsub_KB).trans_eq (by
    rw [Finset.card_powersetCard, Finset.card_union_of_disjoint hBK.symm,
      card_activeKeys sb.1 _, hB]), hq_D⟩
  simp only [innerDeletionPassSet, dite_eq_left hB, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨⟨Finset.subset_univ _, card_deletedSet sb.1 ht₀⟩, card_deletedSet sb.1 ht₀, hpass_D⟩

open Classical in
private theorem kAfter_spec (s : HardKeyValSeed U V n) :
    let K := s.activeKeys t₀ (Nat.le_of_add_right_le ht₀)
    let D := Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht₀)
    let A := s.insertedSet t₀ m ht₀
    let K_after := Dictionary.dom (decodeDict D_det (n + 3 * (t₀ + m)) (innerPostMem D_det s t₀ m))
    A ∈ K_after.powersetCard m ∧ (K_after.powersetCard m).card ≤ n.choose m ∧
      K = (K_after \ A) ∪ D := by
  dsimp only
  set K := s.activeKeys t₀ (Nat.le_of_add_right_le ht₀)
  set D := Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht₀)
  set A := s.insertedSet t₀ m ht₀
  have hKa : Dictionary.dom (decodeDict D_det (n + 3 * (t₀ + m)) (innerPostMem D_det s t₀ m)) =
      (K \ D) ∪ A := by rw [decodeDict_segPostMem_eq ht₀ hcorr s, dom_ite_eq]
  have hDK := segDeletedKeys_subset_activeKeys s ht₀
  have hdisj : Disjoint (K \ D) A :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset (disjoint_insertedSet_activeKeys s ht₀).symm
  have hKa_card : ((K \ D) ∪ A).card = n := by
    finset_card [hdisj, hDK, card_activeKeys s _, card_deletedSet s ht₀, card_insertedSet s ht₀]
  rw [hKa]
  exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_union_right, card_insertedSet s ht₀⟩,
    by rw [Finset.card_powersetCard, hKa_card],
    by rw [Finset.union_sdiff_cancel_right hdisj, Finset.sdiff_union_of_subset hDK]⟩

open Classical in
private theorem innerPoolMsg_prefix_imp_target
    {enc_sep : Finset (Fin cells) × Finset (Fin cells) → List Bool}
    {sep : List Bool → Fin cells → Bool}
    (hpf_sep : IsPrefixFree (Set.range enc_sep))
    (hsep_corr : ∀ S₁ S₂ : Finset (Fin cells), Disjoint S₁ S₂ →
      (∀ x ∈ S₁, sep (enc_sep (S₁, S₂)) x = true) ∧
      (∀ x ∈ S₂, sep (enc_sep (S₁, S₂)) x = false))
    {sb₁ sb₂ : HardKeyValSeed U V n × Finset (Fin U)}
    (hB₁ : sb₁.2.card = m) (hB₂ : sb₂.2.card = m)
    (hBK₁ : Disjoint sb₁.2 (sb₁.1.activeKeys t₀ (Nat.le_of_add_right_le ht₀)))
    (hBK₂ : Disjoint sb₂.2 (sb₂.1.activeKeys t₀ (Nat.le_of_add_right_le ht₀)))
    (hobs : innerObs t₀ m ht₀ sb₁ = innerObs t₀ m ht₀ sb₂)
    (hp_all : innerPoolMsg D_det t₀ m ht₀ enc_sep sep sb₁ <+:
      innerPoolMsg D_det t₀ m ht₀ enc_sep sep sb₂) :
    innerTgt t₀ m ht₀ sb₁ = innerTgt t₀ m ht₀ sb₂ := by
  dsimp only [innerPoolMsg] at hp_all
  let mask (sb : HardKeyValSeed U V n × Finset (Fin U)) :=
    sepSet sep (enc_sep (innerProbedPair D_det t₀ m ht₀ sb))
  have hmask_prop (sb : HardKeyValSeed U V n × Finset (Fin U)) :
      (innerProbedPair D_det t₀ m ht₀ sb).1 ⊆ mask sb ∧
        Disjoint (innerProbedPair D_det t₀ m ht₀ sb).2 (mask sb) :=
    let hs := hsep_corr _ _ Finset.disjoint_sdiff
    subset_sepSet_and_disjoint hs.1 hs.2
  have hπ := congrArg InnerObs.insPerm hobs
  have hσ := congrArg InnerObs.delPerm hobs
  obtain ⟨hm₁, hp2⟩ := prefix_append_of_length_eq (by simp [length_encodeMemFinset]) hp_all
  obtain ⟨hm₂, hp3⟩ := prefix_append_of_length_eq (by simp [length_encodeRestr, hB₁, hB₂]) hp2
  obtain ⟨hm₃, hp4⟩ := prefix_append_of_length_eq (by simp [length_encodeFintype]) hp3
  obtain ⟨hm₄, hp5⟩ := prefix_append_of_isPrefixFree hpf_sep ⟨_, rfl⟩ ⟨_, rfl⟩ hp4
  obtain ⟨hm₅, hp6⟩ := prefix_append_of_length_eq (by simp [length_encodeMemFinset]) hp5
  have hB : sb₁.2 = sb₂.2 := encodeMemFinset_inj
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB₁⟩)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB₂⟩) (by simp) hm₁
  have hkvB : ∀ x ∈ sb₁.2, sb₁.1.kv x = sb₂.1.kv x := encodeRestr_inj hB hm₂
  have hcm := encodeFintype_injective hm₃
  have hmask_eq : mask sb₁ = mask sb₂ := congrArg (sepSet sep) hm₄
  have hcand {D₁ D₂ : Finset (Fin U)} (hD₁ : D₁.card = m) (hD₂ : D₂.card = m) (hDeq : D₁ = D₂) :
      candidateQueryDeleteInsertOps (orderSubset D₁ hD₁ (innerObs t₀ m ht₀ sb₁).delPerm)
        (orderSubset sb₁.2 hB₁ (innerObs t₀ m ht₀ sb₁).insPerm) sb₁.1.kv =
      candidateQueryDeleteInsertOps (orderSubset D₂ hD₂ (innerObs t₀ m ht₀ sb₂).delPerm)
        (orderSubset sb₂.2 hB₂ (innerObs t₀ m ht₀ sb₂).insPerm) sb₂.1.kv := by
    rw [candidateQueryDeleteInsertOps_congr _ hB₁ _ hkvB,
      orderSubset_congr hDeq hσ, orderSubset_congr hB hπ]
  have hF_eq : innerDeletionPassSet D_det t₀ m ht₀ (mask sb₁) sb₁ =
      innerDeletionPassSet D_det t₀ m ht₀ (mask sb₂) sb₂ := by
    ext D_c
    simp only [innerDeletionPassSet, dite_eq_left hB₁, dite_eq_left hB₂, Finset.mem_filter]
    refine and_congr_right fun _ => exists_congr fun hD => ?_
    simp only [passesDeletionTest]
    rw [hcand hD hD rfl, hcm, hmask_eq]
  obtain ⟨hD₁, hFcard₁, hq₁_all⟩ :=
    innerDeletionPassSet_spec ht₀ hcorr sb₁ hB₁ hBK₁ (mask sb₁) (hmask_prop sb₁).1
  obtain ⟨hD₂, _, hq₂_all⟩ :=
    innerDeletionPassSet_spec ht₀ hcorr sb₂ hB₂ hBK₂ (mask sb₂) (hmask_prop sb₂).1
  have hD : Finset.univ.image (segDeletedKeys sb₁.1.keys sb₁.1.delPerm t₀ m ht₀) =
      Finset.univ.image (segDeletedKeys sb₂.1.keys sb₂.1.delPerm t₀ m ht₀) :=
    encodeMemFinset_inj hD₁ (hF_eq ▸ hD₂) hFcard₁ (by simpa only [mask, hF_eq] using hm₅)
  have hopsB : innerOpsB t₀ m ht₀ sb₁ = innerOpsB t₀ m ht₀ sb₂ := by
    rw [innerOpsB_eq_candidate ht₀ sb₁ hB₁, innerOpsB_eq_candidate ht₀ sb₂ hB₂]
    exact hcand (card_deletedSet sb₁.1 ht₀) (card_deletedSet sb₂.1 ht₀) hD
  obtain ⟨_, hp9, _, hCA⟩ := postMemDiffCode_prefix_imp D_det (n + 3 * t₀) hcm hopsB
    (hmask_prop sb₁).1 (hmask_prop sb₂).1 (hmask_prop sb₁).2 (hmask_prop sb₂).2 hp6
  have hKa_eq := congrArg (fun C => Dictionary.dom (decodeDict D_det (n + 3 * (t₀ + m)) C)) hCA
  obtain ⟨hA₁, hKcard₁, hKeq₁⟩ := kAfter_spec ht₀ hcorr sb₁.1
  obtain ⟨hA₂, _, hKeq₂⟩ := kAfter_spec ht₀ hcorr sb₂.1
  have hA : sb₁.1.insertedSet t₀ m ht₀ = sb₂.1.insertedSet t₀ m ht₀ :=
    encodeMemFinset_inj hA₁ (by rwa [hKa_eq]) hKcard₁
      (by simpa only [hKa_eq] using hp9.eq_of_length (by simp only [length_encodeMemFinset]))
  have hK : sb₁.1.activeKeys t₀ (Nat.le_of_add_right_le ht₀) =
      sb₂.1.activeKeys t₀ (Nat.le_of_add_right_le ht₀) := by
    rw [hKeq₁, hKeq₂, hKa_eq, hA, hD]
  refine InnerTgt.ext hK hD hA hB (funext fun u => ?_)
  dsimp only [innerTgt]
  rw [← hK, ← hB]
  split_ifs with hu
  · refine congrArg some ?_
    by_cases huB : u ∈ sb₁.2
    · exact hkvB u huB
    · have huK := (Finset.mem_union.mp hu).resolve_right huB
      by_cases huD : u ∈ Finset.univ.image (segDeletedKeys sb₁.1.keys sb₁.1.delPerm t₀ m ht₀)
      · obtain ⟨r₁, -, rfl⟩ := Finset.mem_image.mp (image_orderSubset _
          (card_deletedSet sb₁.1 ht₀) (innerObs t₀ m ht₀ sb₁).delPerm ▸ huD)
        have hq₂ := hq₂_all r₁
        rw [← orderSubset_congr (h₁ := card_deletedSet sb₁.1 ht₀) hD hσ, ← hcm, ← hopsB] at hq₂
        exact Fin.ext (Option.some.inj ((hq₁_all r₁).symm.trans hq₂))
      · have hdec := congrFun (congrArg (decodeDict D_det (n + 3 * (t₀ + m))) hCA) u
        rw [decodeDict_segPostMem_eq ht₀ hcorr sb₁.1, decodeDict_segPostMem_eq ht₀ hcorr sb₂.1,
          ← hK, ← hD, ← hA] at hdec
        simpa [Finset.mem_union, Finset.mem_sdiff, huK, huD, Fin.ext_iff] using hdec
  · rfl

end InnerEncoding

private theorem log_innerPool_budget_le {U V n m g w : ℕ} {γ R t pW : ℝ}
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hm_n : 2 * m ≤ n) (hg : g < m / 2)
    (hγ : 0 < γ) (hm_lo : (n : ℝ) ^ (1 - γ / 2) ≤ (m : ℝ))
    (hbudget : R + 11 * (m : ℝ) + 6 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) +
      (3 / 2) * γ * (m : ℝ) * Real.logb 2 U ≤ ((m : ℝ) / 2) * Real.logb 2 ((U : ℝ) / (n : ℝ)))
    (hpW_pos : 0 < pW)
    (hineq : Real.logb 2 pW + Real.logb 2
        ((U.choose n * n.choose m * (U - n).choose m *
          (U - n - m).choose (m - g) * V ^ (n + m) : ℕ) : ℝ) ≤
      Real.logb 2 (U.choose m) + Real.logb 2 (U.choose n) + ((n + m : ℕ) : ℝ) * Real.logb 2 V +
        R + Real.logb 2 ((n + m).choose m) + Real.logb 2 (n.choose m) +
        6 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) + 11) :
    pW ≤ (U : ℝ) ^ (-γ * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hlog_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) := Real.logb_le_logb_of_le one_lt_two ha hab
  have hlog_tgt : Real.logb 2
        ((U.choose n * n.choose m * (U - n).choose m *
          (U - n - m).choose (m - g) * V ^ (n + m) : ℕ) : ℝ) =
      Real.logb 2 (U.choose n) + Real.logb 2 (n.choose m) + Real.logb 2 ((U - n).choose m) +
        Real.logb 2 ((U - n - m).choose (m - g)) + ((n + m : ℕ) : ℝ) * Real.logb 2 V := by
    have hc {a b : ℕ} (h : b ≤ a) : (0 : ℝ) < (a.choose b : ℝ) := by exact_mod_cast Nat.choose_pos h
    have := hc (show n ≤ U by omega)
    have := hc (show m ≤ n by omega)
    have := hc (show m ≤ U - n by omega)
    have := hc (show m - g ≤ U - n - m by omega)
    have : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV
    push_cast
    real_log [Real.logb, Real.log_pos one_lt_two]
  have hUm_eq : Real.logb 2 ((U : ℝ) / (2 * (m : ℝ))) = Real.logb 2 U - 1 - Real.logb 2 m := by
    real_log [Real.logb, Real.log_pos one_lt_two]
  have h_Umg2 : ((m : ℝ) / 2) * (Real.logb 2 U - 1 - Real.logb 2 m) ≤
      Real.logb 2 ((U - m).choose (m - g)) := by
    have h2 : (U : ℝ) / (2 * (m : ℝ)) ≤ ((U - m : ℕ) : ℝ) / ((m - g : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast (show 0 < m - g by omega))]
      cast_nlinarith [show U ≤ 2 * (U - m) by omega, Nat.sub_le m g]
    have hhalf : ((m : ℝ) / 2) * (Real.logb 2 U - 1 - Real.logb 2 m) ≤
        ((m - g : ℕ) : ℝ) * (Real.logb 2 U - 1 - Real.logb 2 m) :=
      mul_le_mul_of_nonneg_right
        ((div_le_iff₀ zero_lt_two).mpr (by exact_mod_cast (show m ≤ (m - g) * 2 by omega)))
        (hUm_eq ▸ Real.logb_nonneg one_lt_two ((one_le_div (by positivity)).mpr
          (by exact_mod_cast (show 2 * m ≤ U by omega))))
    exact hhalf.trans <| (mul_le_mul_of_nonneg_left (hUm_eq ▸ hlog_le (by positivity) h2)
      (Nat.cast_nonneg (m - g))).trans
      (mul_logb_div_le_logb_choose (k := m - g) (N := U - m) (by omega) (by omega))
  have h_nm := logb_add_choose_le (n := n) (m := m) (by omega) (by omega)
  rw [Real.logb_div hn_pos.ne' hm_pos.ne'] at h_nm
  have hm_logm : ((m : ℝ) / 2) * ((1 - γ / 2) * Real.logb 2 n) ≤ ((m : ℝ) / 2) * Real.logb 2 m :=
    mul_le_mul_of_nonneg_left
      (by simpa only [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] using
        hlog_le (Real.rpow_pos_of_pos hn_pos _) hm_lo) (by positivity)
  rw [Real.logb_div hU_pos.ne' hn_pos.ne'] at hbudget
  have h_Umg1 : Real.logb 2 ((U - m).choose (m - g)) -
      Real.logb 2 ((U - n - m).choose (m - g)) ≤ ((m - g : ℕ) : ℝ) := by
    simpa [Nat.sub_right_comm U m n] using
      logb_choose_sub_logb_choose_sub_le (U := U - m) (d := n) (k := m - g) (by omega) (by omega)
  have hlog_pW : Real.logb 2 pW ≤ (-γ * (m : ℝ)) * Real.logb 2 U := by
    cast_linarith [hineq, hlog_tgt, h_Umg1, h_Umg2, h_nm, hm_logm, hbudget,
      logb_choose_sub_logb_choose_sub_le (U := U) (d := n) (k := m) (by omega) (by omega),
      mul_le_mul_of_nonneg_left (hlog_le hn_pos (Nat.cast_le.mpr (show n ≤ U by omega)))
        (mul_pos hγ hm_pos).le,
      mul_nonneg (mul_pos hγ hm_pos).le
        (Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr (show 1 ≤ U by omega))),
      show 2 ≤ m by omega, Nat.sub_le m g]
  real_log [Real.logb, Real.log_pos one_lt_two, hlog_pW]

/-! ### Specialized pools, distributions, and public Section 5 bounds -/

open Classical in
/-- Conditional joint distribution of `(seed, B)` in the Section 5 Inner Game ([LiLiangYuZhou2023],
Section 5, p. 21 / PDF p. 22): `seed` is uniform on `HardKeyValSeed U V n` and `B` is
uniform among size-`m` subsets of `Finset.univ \ s.activeKeys t₀` with `|A ∩ B| = g`. -/
noncomputable def section5Dist {U V n : ℕ} (t₀ m g : ℕ)
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hg : g < m / 2) (ht₀ : t₀ + m ≤ n) :
    PMF (HardKeyValSeed U V n × Finset (Fin U)) :=
  innerPoolDist (by omega) hV
    (fun s => (((Finset.univ \ s.activeKeys t₀ (by omega)).powersetCard m).filter fun B =>
      (s.insertedSet t₀ m ht₀ ∩ B).card = g))
    (sdiffPoolCtx t₀ m g ht₀ (by omega) (by omega)).hne

open Classical in
/-- Conditional joint distribution of `(seed, B)` in the Section 5 Inner Game conditioned on
`|A ∩ B| < m / 2` ([LiLiangYuZhou2023], Section 4.3, Lemma 4.4, p. 18 / PDF p. 19 and Section 5,
p. 20 / PDF p. 21). -/
noncomputable def section5LtHalfDist {U V n : ℕ} (t₀ m : ℕ)
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hm : 2 ≤ m) (ht₀ : t₀ + m ≤ n) :
    PMF (HardKeyValSeed U V n × Finset (Fin U)) :=
  innerPoolDist (by omega) hV
    (fun s => (((Finset.univ \ s.activeKeys t₀ (by omega)).powersetCard m).filter fun B =>
      (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2))
    ((sdiffPoolCtx t₀ m 0 ht₀ (Nat.zero_le m) (by omega)).nonempty_slice_lt hm)

open Classical in
/-- Conditional joint distribution of `(seed, B)` when `B` is drawn uniformly from size-`m` subsets
of the remaining multi-round pool `s.insertedSet t₀ r_rest` with `|A ∩ B| = g`
([LiLiangYuZhou2023], Section 4.2, p. 15 / PDF p. 16 and Section 4.3, Lemma 4.4, p. 18 /
PDF p. 19). -/
noncomputable def segmentRestDist {U V n : ℕ} (t₀ m r_rest g : ℕ)
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) (hg : g < m / 2) (hrest_ge : 2 * m ≤ r_rest)
    (hrest : t₀ + r_rest ≤ n) :
    PMF (HardKeyValSeed U V n × Finset (Fin U)) :=
  innerPoolDist (by omega) hV
    (fun s => (((s.insertedSet t₀ r_rest hrest).powersetCard m).filter fun B =>
      (s.insertedSet t₀ m (by omega) ∩ B).card = g))
    (segRestPoolCtx t₀ m r_rest g hrest (by omega) (by omega)).hne

open Classical in
/-- Conditional joint distribution of `(seed, B)` when `B` is drawn uniformly from size-`m` subsets
of `s.insertedSet t₀ r_rest` with `|A ∩ B| < m / 2` ([LiLiangYuZhou2023], Section 4.3, Lemma 4.4,
p. 18 / PDF p. 19). -/
noncomputable def segmentRestLtHalfDist {U V n : ℕ} (t₀ m r_rest : ℕ)
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) (hm : 2 ≤ m) (hrest_ge : 2 * m ≤ r_rest)
    (hrest : t₀ + r_rest ≤ n) :
    PMF (HardKeyValSeed U V n × Finset (Fin U)) :=
  innerPoolDist (by omega) hV
    (fun s => (((s.insertedSet t₀ r_rest hrest).powersetCard m).filter fun B =>
      (s.insertedSet t₀ m (by omega) ∩ B).card < m / 2))
    ((segRestPoolCtx t₀ m r_rest 0 hrest (Nat.zero_le m) (by omega)).nonempty_slice_lt hm)

open Classical in
/-- Pointwise probability density of `section5Dist` on seed-candidate pair `(s, B)`. -/
theorem toReal_section5Dist_apply {U V n : ℕ} (t₀ m g : ℕ)
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hg : g < m / 2) (ht₀ : t₀ + m ≤ n)
    (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    let pool := ((Finset.univ \ s.activeKeys t₀ (by omega)).powersetCard m).filter fun B' =>
      (s.insertedSet t₀ m ht₀ ∩ B').card = g
    ((section5Dist t₀ m g hU hV hg ht₀) (s, B)).toReal =
      if B ∈ pool then
        ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal / (pool.card : ℝ)
      else 0 :=
  toReal_innerPoolDist_apply (by omega) hV _ _ s B

open Classical in
/-- Pointwise probability density of `section5LtHalfDist` on seed-candidate pair `(s, B)`. -/
theorem toReal_section5LtHalfDist_apply {U V n : ℕ} (t₀ m : ℕ)
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hm : 2 ≤ m) (ht₀ : t₀ + m ≤ n)
    (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    let pool := ((Finset.univ \ s.activeKeys t₀ (by omega)).powersetCard m).filter fun B' =>
      (s.insertedSet t₀ m ht₀ ∩ B').card < m / 2
    ((section5LtHalfDist t₀ m hU hV hm ht₀) (s, B)).toReal =
      if B ∈ pool then
        ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal / (pool.card : ℝ)
      else 0 :=
  toReal_innerPoolDist_apply (by omega) hV _ _ s B

open Classical in
/-- Pointwise probability density of `segmentRestDist` on seed-candidate pair `(s, B)`. -/
theorem toReal_segmentRestDist_apply {U V n : ℕ} (t₀ m r_rest g : ℕ)
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) (hg : g < m / 2) (hrest_ge : 2 * m ≤ r_rest)
    (hrest : t₀ + r_rest ≤ n) (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    let pool := ((s.insertedSet t₀ r_rest hrest).powersetCard m).filter fun B' =>
      (s.insertedSet t₀ m (by omega) ∩ B').card = g
    ((segmentRestDist t₀ m r_rest g hU hV hg hrest_ge hrest) (s, B)).toReal =
      if B ∈ pool then
        ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal / (pool.card : ℝ)
      else 0 :=
  toReal_innerPoolDist_apply (by omega) hV _ _ s B

open Classical in
/-- Pointwise probability density of `segmentRestLtHalfDist` on seed-candidate pair `(s, B)`. -/
theorem toReal_segmentRestLtHalfDist_apply {U V n : ℕ} (t₀ m r_rest : ℕ)
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) (hm : 2 ≤ m) (hrest_ge : 2 * m ≤ r_rest)
    (hrest : t₀ + r_rest ≤ n) (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    let pool := ((s.insertedSet t₀ r_rest hrest).powersetCard m).filter fun B' =>
      (s.insertedSet t₀ m (by omega) ∩ B').card < m / 2
    ((segmentRestLtHalfDist t₀ m r_rest hU hV hm hrest_ge hrest) (s, B)).toReal =
      if B ∈ pool then
        ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal / (pool.card : ℝ)
      else 0 :=
  toReal_innerPoolDist_apply (by omega) hV _ _ s B

section PublicBounds

variable {U V n t₀ m cells w : ℕ} {γ R t : ℝ}
  (hU : 4 * n ≤ U) (hV : 1 ≤ V)
  (hγ : 0 < γ) (hm_lo : (n : ℝ) ^ (1 - γ / 2) ≤ (m : ℝ))
  (hspace : ((cells * w : ℕ) : ℝ) ≤ Real.logb 2 (U.choose n) + (n : ℝ) * Real.logb 2 V + R)
  (hbudget : R + 11 * (m : ℝ) + 6 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) +
    (3 / 2) * γ * (m : ℝ) * Real.logb 2 U ≤ ((m : ℝ) / 2) * Real.logb 2 ((U : ℝ) / (n : ℝ)))
  {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
  (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
    (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)

include hU hV hγ hm_lo hspace hbudget hcorr

open Classical in
private theorem prob_innerPool_eq_le (hm_n : 2 * m ≤ n) {g P : ℕ} (hg : g < m / 2)
    {ht₀ : t₀ + m ≤ n} (ctx : PoolCtx U V n t₀ m g P ht₀) :
    (((innerPoolDist (by omega) hV ctx.Fg ctx.hne).map fun sb =>
      decide (IsSeedConsistent D_det t₀ m ht₀ γ t sb.1 sb.2)) true).toReal ≤
      (U : ℝ) ^ (-γ * (m : ℝ)) := by
  let μ := innerPoolDist (by omega) hV ctx.Fg ctx.hne
  let W (sb : HardKeyValSeed U V n × Finset (Fin U)) : Bool :=
    decide (IsSeedConsistent D_det t₀ m ht₀ γ t sb.1 sb.2)
  by_cases hW0 : (μ.map W) true = 0
  · rw [hW0, ENNReal.toReal_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg U) _
  set p := PMF.conditionalSnd (μ.map fun sb => (W sb, sb)) true
  have hp_mem (sb : HardKeyValSeed U V n × Finset (Fin U)) (hsb : sb ∈ p.support) :
      sb.2.card = m ∧ Disjoint sb.2 (sb.1.activeKeys t₀ (Nat.le_of_add_right_le ht₀)) ∧
        IsCappedConsistent D_det (n + 3 * t₀) (memAt D_det sb.1.ops (n + 3 * t₀)) γ m t
          (innerOpsA sb.1 t₀ m) (innerOpsB t₀ m ht₀ sb) := by
    obtain ⟨hμ, hW⟩ := (PMF.mem_support_conditionalSnd_map_iff μ W hW0 sb).mp hsb
    obtain ⟨hB_pow, _⟩ := Finset.mem_filter.mp (ctx.hFg sb.1 ▸ mem_support_innerPoolDist_iff.mp hμ)
    obtain ⟨hB_c, hcap⟩ := of_decide_eq_true hW
    exact ⟨hB_c, (ctx.hdisj sb.1).mono_left (Finset.mem_powersetCard.mp hB_pow).1,
      by simpa only [innerOpsB, innerOpsA, memAt, dite_eq_left hB_c] using hcap⟩
  obtain ⟨enc_sep, sep, hpf_sep, hsep_corr, hsep_len⟩ :=
    exists_prefixFree_separator_code cells (p.map (innerProbedPair D_det t₀ m ht₀)) (by
      rintro ab hab
      obtain ⟨_, _, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hab
      exact Finset.disjoint_sdiff)
  rw [PMF.sum_map_mul, PMF.sum_map_mul] at hsep_len
  have hent_lo :=
    logb_prob_add_logb_innerPool_le_conditionalEntropy (by omega) hV ctx W hW0
  have hcomp := conditionalEntropy_map_le_expected_length_of_prefix_imp p (innerObs t₀ m ht₀)
    (innerTgt t₀ m ht₀) (innerPoolMsg D_det t₀ m ht₀ enc_sep sep)
    fun sb₁ h₁ sb₂ h₂ => innerPoolMsg_prefix_imp_target ht₀ hcorr hpf_sep hsep_corr
      (hp_mem sb₁ h₁).1 (hp_mem sb₂ h₂).1 (hp_mem sb₁ h₁).2.1 (hp_mem sb₂ h₂).2.1
  have hexp := expected_length_innerPoolMsg_le D_det ht₀ hU hV hspace p
    (fun sb hsb => ⟨(hp_mem sb hsb).1, (hp_mem sb hsb).2.2⟩) hsep_corr hsep_len
  exact log_innerPool_budget_le hU hV hm_n hg hγ hm_lo hbudget
    (ENNReal.toReal_pos hW0 (PMF.apply_ne_top (μ.map W) true))
    (hent_lo.trans (hcomp.trans hexp))

open Classical in
private theorem prob_and_expect_innerPool_lt_half_le (hm_n : 2 * m ≤ n) {P : ℕ} {ht₀ : t₀ + m ≤ n}
    (hP_ge : 2 * m ≤ P) (ctx0 : PoolCtx U V n t₀ m 0 P ht₀) :
    let F_lt : HardKeyValSeed U V n → Finset (Finset (Fin U)) := fun s =>
      ((ctx0.pool s).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    ∀ hne : ∀ s, (F_lt s).Nonempty,
      (((innerPoolDist (by omega) hV F_lt hne).map fun sb =>
        decide (IsSeedConsistent D_det t₀ m ht₀ γ t sb.1 sb.2)) true).toReal ≤
          (U : ℝ) ^ (-γ * (m : ℝ)) ∧
        (∑ s : HardKeyValSeed U V n, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
          (((F_lt s).filter (IsSeedConsistent D_det t₀ m ht₀ γ t s)).card : ℝ)) ≤
          (P.choose m : ℝ) * (U : ℝ) ^ (-γ * (m : ℝ)) :=
  prob_and_expect_innerPoolDist_lt_half_le (by omega) hV ht₀ hP_ge
    (Real.rpow_nonneg (Nat.cast_nonneg U) _) ctx0.pool ctx0.hcard ctx0.hA
    (IsSeedConsistent D_det t₀ m ht₀ γ t)
    (fun g hg hne_g => prob_innerPool_eq_le hU hV hγ hm_lo hspace hbudget hcorr hm_n hg
      { pool := ctx0.pool
        hcard := ctx0.hcard
        hA := ctx0.hA
        hdisj := ctx0.hdisj
        hact := ctx0.hact
        Fg := _
        hFg := fun _ => rfl
        hne := hne_g })

open Classical in
/-- Inner Lemma ([LiLiangYuZhou2023], Section 5, Lemma 5.1, p. 21 / PDF p. 22, adapted with the
`c = 1` deterministic probe cap and Elias-gamma `β = 2` separator): conditioned on `|A ∩ B| = g`
(`g < m / 2`) for uniform size-`m` `B ⊆ Finset.univ \ K`, `Pr[IsSeedConsistent] ≤ U ^ (-γ * m)`.

In the paper setting where `w = Θ(log U)`, hypothesis `hbudget` corresponds
to Lemma 5.1's premise `(1/2) * γ * m * log₂ U ≥ R + 5 * m + 2 * (β + 1) * m * t` (p. 21 / PDF
p. 22) and Eq. (14) (p. 24 / PDF p. 25) with `6 * m * t + 11 * m` separator and prefix-free
overhead, which holds for sufficiently small constant `γ > 0`. -/
theorem prob_isCappedConsistent_section5_le (hm_n : 2 * m ≤ n) {g : ℕ} (hg : g < m / 2)
    (ht₀ : t₀ + m ≤ n) :
    (((section5Dist t₀ m g hU hV hg ht₀).map fun sb =>
      decide (IsSeedConsistent D_det t₀ m ht₀ γ t sb.1 sb.2)) true).toReal ≤
      (U : ℝ) ^ (-γ * (m : ℝ)) :=
  prob_innerPool_eq_le hU hV hγ hm_lo hspace hbudget hcorr hm_n hg
    (sdiffPoolCtx t₀ m g ht₀ (by omega) (by omega))

open Classical in
/-- Inner Lemma for `|A ∩ B| < m / 2` ([LiLiangYuZhou2023], Section 4.3, Lemma 4.4, p. 18 /
PDF p. 19 and Section 5.2, p. 25 / PDF p. 26): over `B ⊆ Finset.univ \ K` conditioned on
`|A ∩ B| < m / 2`, `Pr[IsSeedConsistent] ≤ U ^ (-γ * m)`.

Under `w = Θ(log U)`, `hbudget` reflects Lemma 5.1's premise
`(1/2) * γ * m * log₂ U ≥ R + 5 * m + 2 * (β + 1) * m * t` (p. 21 / PDF p. 22) and Eq. (14)
(p. 24 / PDF p. 25). -/
theorem prob_isCappedConsistent_section5_lt_half_le (hm_n : 2 * m ≤ n) (hm : 2 ≤ m)
    (ht₀ : t₀ + m ≤ n) :
    (((section5LtHalfDist t₀ m hU hV hm ht₀).map fun sb =>
      decide (IsSeedConsistent D_det t₀ m ht₀ γ t sb.1 sb.2)) true).toReal ≤
      (U : ℝ) ^ (-γ * (m : ℝ)) :=
  (prob_and_expect_innerPool_lt_half_le hU hV hγ hm_lo hspace hbudget hcorr hm_n (by omega)
    (sdiffPoolCtx t₀ m 0 ht₀ (Nat.zero_le m) (by omega)) _).1

open Classical in
/-- Inner Lemma on the multi-round remaining pool ([LiLiangYuZhou2023], Section 4.2, p. 15 /
PDF p. 16 and Section 5, Lemma 5.1, p. 21 / PDF p. 22): conditioned on `|A ∩ B| = g` (`g < m / 2`)
for uniform `B ⊆ s.insertedSet t₀ r_rest` (`2 * m ≤ r_rest`),
`Pr[IsSeedConsistent] ≤ U ^ (-γ * m)`. -/
theorem prob_isCappedConsistent_segmentRest_le {r_rest g : ℕ} (hg : g < m / 2)
    (hrest_ge : 2 * m ≤ r_rest) (hrest : t₀ + r_rest ≤ n) :
    (((segmentRestDist t₀ m r_rest g (by omega) hV hg hrest_ge hrest).map fun sb =>
      decide (IsSeedConsistent D_det t₀ m (by omega) γ t sb.1 sb.2)) true).toReal ≤
      (U : ℝ) ^ (-γ * (m : ℝ)) :=
  prob_innerPool_eq_le hU hV hγ hm_lo hspace hbudget hcorr (by omega) hg
    (segRestPoolCtx t₀ m r_rest g hrest (by omega) (by omega))

open Classical in
/-- Inner Lemma on the multi-round remaining pool for `|A ∩ B| < m / 2` ([LiLiangYuZhou2023],
Section 4.3, Lemma 4.4, p. 18 / PDF p. 19): conditioned on `|A ∩ B| < m / 2` for uniform
`B ⊆ s.insertedSet t₀ r_rest` (`2 * m ≤ r_rest`), `Pr[IsSeedConsistent] ≤ U ^ (-γ * m)`. -/
theorem prob_isCappedConsistent_segmentRest_lt_half_le {r_rest : ℕ} (hm : 2 ≤ m)
    (hrest_ge : 2 * m ≤ r_rest) (hrest : t₀ + r_rest ≤ n) :
    (((segmentRestLtHalfDist t₀ m r_rest (by omega) hV hm hrest_ge hrest).map fun sb =>
      decide (IsSeedConsistent D_det t₀ m (by omega) γ t sb.1 sb.2)) true).toReal ≤
      (U : ℝ) ^ (-γ * (m : ℝ)) :=
  (prob_and_expect_innerPool_lt_half_le hU hV hγ hm_lo hspace hbudget hcorr (by omega) hrest_ge
    (segRestPoolCtx t₀ m r_rest 0 hrest (Nat.zero_le m) (by omega)) _).1

open Classical in
/-- Expected far-consistent candidate count ([LiLiangYuZhou2023], Section 4.3, Claim 4.2 and
Lemma 4.4, pp. 17–18 / PDF pp. 18–19): over uniform `s : HardKeyValSeed U V n`, the expected
number of size-`m` subsets `B ⊆ s.insertedSet t₀ r_rest` with `|A ∩ B| < m / 2` that satisfy
`IsSeedConsistent` is at most `(r_rest.choose m : ℝ) * (U : ℝ) ^ (-γ * m)`. -/
theorem expected_card_cappedConsistent_segmentRest_lt_half_le {r_rest : ℕ} (hm : 2 ≤ m)
    (hrest_ge : 2 * m ≤ r_rest) (hrest : t₀ + r_rest ≤ n) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    (∑ s : HardKeyValSeed U V n, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
      ((((((s.insertedSet t₀ r_rest hrest).powersetCard m).filter fun B =>
        (s.insertedSet t₀ m (by omega) ∩ B).card < m / 2)).filter
          (IsSeedConsistent D_det t₀ m (by omega) γ t s)).card : ℝ)) ≤
      (r_rest.choose m : ℝ) * (U : ℝ) ^ (-γ * (m : ℝ)) :=
  (prob_and_expect_innerPool_lt_half_le hU hV hγ hm_lo hspace hbudget hcorr (by omega) hrest_ge
    (segRestPoolCtx t₀ m r_rest 0 hrest (Nat.zero_le m) (by omega))
    ((segRestPoolCtx t₀ m r_rest 0 hrest (Nat.zero_le m) (by omega)).nonempty_slice_lt hm)).2

end PublicBounds

end Cslib.DataStructure.Dictionary.CellProbe
