/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.Canonical
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeDelete
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Probability.KWiseIndependent.VarianceTail
import CslibFrontier.Tactic.NatLog
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gradual Global-Rehash Bridge Mathematics and Waiting-List Tracking (`Section 5.6`)

This module formalizes the pure Section 5 mathematics of [LiLiangYuZhou2024]
(`arXiv:2310.20536v1`, Sections 5.5–5.6, PDF pp. 34–36 / printed pp. 33–35) supporting the
upcoming Word-RAM gradual global-rehash modules (`GlobalBridgeScanSample`, `GlobalBridgeRounds`,
and `SubtreeRebuild` under `#5349`):

## Main definitions

* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.prim1OfPaddedKey`, `liftPrimOne`:
  seed-independent level-`1` primitive identifiers and per-root padded-key lifts.
* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.bridgeStepBits`, `BridgeSeed`,
  `bridgeRound`, `roundSlice`, `PrefixBalanced`, `IsGoodBridgeSeed`, `goodBridgeSeeds`,
  `curBridgeSet`: gradual global-rehash round hash and intermediate root primitive-ID sets.
* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.WaitEntries`, `waitEntriesOf`,
  `leafDomOfWaitEntries`, `storeLvlOfWaitEntries`, `stepWaitNormalInsert`, `stepWaitDeleteAt`:
  scheme-independent waiting-list snapshots and exact tree-operation transition laws.

## Main results

* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.primCoordAt_one_snd_eq`: level-`1`
  primitive coordinates are independent of the `SeedAssignment`.
* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.dens_not_isGoodBridgeSeed_le`,
  `uniform_goodBridgeSeeds_ge_half`: at least half of all `BridgeSeed (canonicalSchedule h)`
  seeds satisfy `IsGoodBridgeSeed`.
* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.card_curBridgeSet_bounds`,
  `card_roundSlice_lt_delta`, `card_curBridgeSet_sdiff_dep_ge`,
  `bridge_two_bucket_pool_conservation`: intermediate load bounds and `2 * N₁`-bucket conservation.
* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.dens_not_isGoodNodeSeed_lvl1_reduced_le`,
  `card_le_two_mul_card_isGoodNodeSeed_lvl1_reduced`: level-`1` node-seed concentration on the
  relaxed bridge window `[nLow 1 - 2 * delta 1, nHigh 1]`.
* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.leafDom_eq_of_wellFormedPadded`,
  `storeLvl_eq_of_waitEntries`, `waitEntriesOf_rawOverwrite`, `waitEntriesOf_normalInsertFresh`,
  `waitEntriesOf_deleteAndGetQuotient`, `waitEntriesOf_normalDeleteMem`,
  `waitEntriesOf_deletePrefix_eq`, `stepWaitDeleteAt_eq_of_ne_ancestor`: scheme-independent
  recovery, frame, and update laws for leaf domains, storage levels, and waiting lists.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy

open Cslib.Probability Finset
open scoped BigOperators ENNReal TreeSchedule TreeSchedule.SeedAssignment

/-! ## Section 1: Seed-Independent `PrimId 1` Coordinates and Synthetic Lifting -/

section PrimOne

variable (P : TreeSchedule)

/-- Exact mixed-domain bijection `P.PrimId 1 ≃ Fin (P.routerRightUniv 0)`. -/
@[expose] def prim1ToRouterRight : P.PrimId 1 ≃ Fin (P.routerRightUniv 0) :=
  (FeistelPerm.mixedDomainEquiv (P.idBits 1) (P.idCompRightUniv 1)).symm.trans
    (finCongr (rfl : 2 ^ P.idBits 1 * P.idCompRightUniv 1 = P.routerRightUniv 0))

/-- Seed-independent level-`1` primitive identifier of `x : Fin P.paddedUniv`. -/
@[expose] def prim1OfPaddedKey (x : Fin P.paddedUniv) : P.PrimId 1 :=
  let (_, _, r) := P.paddedToPrimZeroEquiv x
  (prim1ToRouterRight P).symm r

variable {P} (seeds : P.SeedAssignment) (h1d : 1 ≤ P.depth) (u : Fin (P.numNodes 1))

/-- Every `SeedAssignment` assigns `prim1OfPaddedKey P x` as the `PrimId 1` coordinate of `x`. -/
@[local grind =]
theorem primCoordAt_one_snd_eq (x : Fin P.paddedUniv) :
    (seeds.primCoordAt 1 h1d x).2 = prim1OfPaddedKey P x := by
  rw [TreeSchedule.SeedAssignment.primCoordAt_one,
    TreeSchedule.SeedAssignment.primZeroToOneEquiv_snd]
  dsimp only [prim1OfPaddedKey, prim1ToRouterRight]
  rw [Equiv.symm_trans_apply, Equiv.symm_symm]
  rfl

private theorem primSetAt_one_eq_image (S : Finset (Fin P.paddedUniv)) :
    seeds.primSetAt S 1 h1d u = (seeds.activeAt S 1 h1d u).image (prim1OfPaddedKey P) :=
  Finset.image_congr fun x _ => primCoordAt_one_snd_eq seeds h1d x

private theorem injOn_prim1OfPaddedKey_nodeAt :
    Set.InjOn (prim1OfPaddedKey P) {x : Fin P.paddedUniv | seeds.nodeAt 1 h1d x = u} :=
  fun x1 hx1 x2 hx2 hp => (P.paddedToPrimZeroEquiv.trans seeds.primZeroToOneEquiv).injective <| by
    rw [Equiv.trans_apply, Equiv.trans_apply,
      ← TreeSchedule.SeedAssignment.primCoordAt_one seeds h1d,
      ← TreeSchedule.SeedAssignment.primCoordAt_one seeds h1d]
    exact Prod.ext (hx1.trans hx2.symm) (by grind)

/-- Canonical embedding lifting a primitive ID `p` at root `u` to a padded key. -/
@[expose] noncomputable def liftPrimOne : P.PrimId 1 ↪ Fin P.paddedUniv where
  toFun p := (P.paddedToPrimZeroEquiv.trans seeds.primZeroToOneEquiv).symm (u, p)
  inj' _ _ h :=
    (Prod.mk.inj ((P.paddedToPrimZeroEquiv.trans seeds.primZeroToOneEquiv).symm.injective h)).2

/-- `primCoordAt 1` recovers `(u, p)` on `liftPrimOne seeds u p`. -/
theorem primCoordAt_one_liftPrimOne (p : P.PrimId 1) :
    seeds.primCoordAt 1 h1d (liftPrimOne seeds u p) = (u, p) := by
  rw [TreeSchedule.SeedAssignment.primCoordAt_one]
  exact (P.paddedToPrimZeroEquiv.trans seeds.primZeroToOneEquiv).apply_symm_apply (u, p)

/-- Lifting `prim1OfPaddedKey P x` at `seeds.nodeAt 1 h1d x` recovers `x`. -/
theorem liftPrimOne_prim1OfPaddedKey {u} {x : Fin P.paddedUniv}
    (hx : seeds.nodeAt 1 h1d x = u) :
    liftPrimOne seeds u (prim1OfPaddedKey P x) = x := by
  change (P.paddedToPrimZeroEquiv.trans seeds.primZeroToOneEquiv).symm (u, prim1OfPaddedKey P x) = x
  rw [show (u, prim1OfPaddedKey P x) = seeds.primCoordAt 1 h1d x from Prod.ext hx.symm (by grind),
    TreeSchedule.SeedAssignment.primCoordAt_one]
  exact (P.paddedToPrimZeroEquiv.trans seeds.primZeroToOneEquiv).symm_apply_apply x

/-- `primSetAt` of `A.map (liftPrimOne seeds u)` at `(1, u)` equals `A`. -/
theorem primSetAt_one_map_liftPrimOne (A : Finset (P.PrimId 1)) :
    seeds.primSetAt (A.map (liftPrimOne seeds u)) 1 h1d u = A := by
  have hc := primCoordAt_one_liftPrimOne seeds h1d u
  rw [primSetAt_one_eq_image]
  ext p
  simp only [Finset.mem_image, TreeSchedule.SeedAssignment.mem_activeAt_iff, Finset.mem_map]
  exact ⟨fun ⟨_, ⟨⟨q, hq, rfl⟩, _⟩, heq⟩ => by grind,
    fun hp => ⟨liftPrimOne seeds u p, ⟨⟨p, hp, rfl⟩, congrArg Prod.fst (hc p)⟩, by grind⟩⟩

end PrimOne

/-! ## Section 2: `BridgeSeed`, Concentration, and `2 * N₁` Pool Conservation -/

section BridgeSeed

variable (P : TreeSchedule)

/-- Bit length of the gradual global-rehash bridge round index (`T = 2 ^ bridgeStepBits P`). -/
@[expose] def bridgeStepBits : ℕ := 3 * Nat.clog 2 (max (Nat.log 2 P.univ) 2) + 8

/-- Seed space for `bridgeRound`. -/
abbrev BridgeSeed : Type :=
  Fin (2 * FeistelPerm.childRouterHalfInd (P.nHigh 0)) →
    Fin (2 ^ (2 * 3 ^ trinomialStep (P.routerRightUniv 0) (bridgeStepBits P)))

/-- Bridge round assignment `p ↦ h(prim1ToRouterRight P p)` in `Fin (2 ^ bridgeStepBits P)`. -/
@[expose] noncomputable def bridgeRound (θ : BridgeSeed P) (p : P.PrimId 1) :
    Fin (2 ^ bridgeStepBits P) :=
  trinomialPolyHash (trinomialStep (P.routerRightUniv 0) (bridgeStepBits P))
    (2 * FeistelPerm.childRouterHalfInd (P.nHigh 0)) (P.routerRightUniv 0) (bridgeStepBits P)
    θ (prim1ToRouterRight P p)

private theorem isKWiseIndependentHash_bridgeRound :
    IsKWiseIndependentHash (2 * FeistelPerm.childRouterHalfInd (P.nHigh 0)) (bridgeRound P) :=
  (isKWiseIndependentHash_trinomialPolyHash
    (le_two_pow_trinomialDeg (P.routerRightUniv 0) (bridgeStepBits P))
    (le_trinomialDeg (P.routerRightUniv 0) (bridgeStepBits P))).comp
    (prim1ToRouterRight P).injective

variable (θ : BridgeSeed P)

/-- Subset of `A` scheduled at bridge round `r`. -/
@[expose] noncomputable def roundSlice (A : Finset (P.PrimId 1)) (r : ℕ) : Finset (P.PrimId 1) :=
  A.filter fun p => (bridgeRound P θ p).val = r

/-- Prefix-load balance condition for `A` across all non-empty prefixes `[0, t + 1)`. -/
@[expose] def PrefixBalanced (A : Finset (P.PrimId 1)) : Prop :=
  let T := 2 ^ bridgeStepBits P
  let q := P.delta 1 / 4
  ∀ t : Fin T, let t1 := t.val + 1
    let pf := #(A.filter fun p => (bridgeRound P θ p).val < t1)
    #A * t1 ≤ (pf + q) * T ∧ pf * T ≤ #A * t1 + q * T

variable (Ao An : Fin (P.numNodes 1) → Finset (P.PrimId 1))

/-- Goodness of a bridge seed across all `N₁` roots for both `Ao` and `An`. -/
@[expose] def IsGoodBridgeSeed : Prop :=
  ∀ u, PrefixBalanced P θ (Ao u) ∧ PrefixBalanced P θ (An u)

open scoped Classical in
/-- Finset of good bridge seeds for `(Ao, An)`. -/
@[expose] noncomputable def goodBridgeSeeds : Finset (BridgeSeed P) :=
  Finset.univ.filter fun θ => IsGoodBridgeSeed P θ Ao An

variable (u : Fin (P.numNodes 1))

/-- Per-root set of `PrimId 1`s held at root `u` at the start of bridge round `t`. -/
@[expose] noncomputable def curBridgeSet (t : ℕ) : Finset (P.PrimId 1) :=
  (Ao u).filter (fun p => t ≤ (bridgeRound P θ p).val) ∪
    (An u).filter fun p => (bridgeRound P θ p).val < t

variable {P}

private noncomputable def prefixRoundLoad (P : TreeSchedule) (θ : BridgeSeed P)
    (A : Finset (P.PrimId 1)) (t : ℕ) : ℕ :=
  #(A.filter fun p => (bridgeRound P θ p).val < t)

private theorem prefixRoundLoad_succ (P : TreeSchedule) (θ : BridgeSeed P)
    (A : Finset (P.PrimId 1)) (t : ℕ) :
    prefixRoundLoad P θ A (t + 1) = prefixRoundLoad P θ A t + #(roundSlice P θ A t) := by
  rw [prefixRoundLoad, prefixRoundLoad, roundSlice, ← Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun _ h1 h2 =>
      Nat.ne_of_lt (mem_filter.mp h1).2 (mem_filter.mp h2).2)]
  refine congrArg Finset.card (Finset.ext fun p => ?_)
  simp only [Finset.mem_filter, Finset.mem_union]
  grind

private theorem prefixBalanced_at (P : TreeSchedule) {θ : BridgeSeed P}
    {A : Finset (P.PrimId 1)} (hb : PrefixBalanced P θ A) {t : ℕ}
    (ht : t ≤ 2 ^ bridgeStepBits P) :
    #A * t ≤ (prefixRoundLoad P θ A t + P.delta 1 / 4) * 2 ^ bridgeStepBits P ∧
      prefixRoundLoad P θ A t * 2 ^ bridgeStepBits P ≤
        #A * t + (P.delta 1 / 4) * 2 ^ bridgeStepBits P := by
  rcases Nat.eq_zero_or_pos t with rfl | hpos
  · simp [prefixRoundLoad]
  · simpa only [prefixRoundLoad, Nat.sub_add_cancel hpos] using hb ⟨t - 1, by omega⟩

/-- At round `0`, `curBridgeSet` equals `Ao u`. -/
theorem curBridgeSet_zero : curBridgeSet P θ Ao An u 0 = Ao u :=
  Finset.ext fun _ => by simp [curBridgeSet]

/-- At round `2 ^ bridgeStepBits P`, `curBridgeSet` equals `An u`. -/
theorem curBridgeSet_end : curBridgeSet P θ Ao An u (2 ^ bridgeStepBits P) = An u := by
  ext p
  have := (bridgeRound P θ p).isLt
  simp only [curBridgeSet, Finset.mem_union, Finset.mem_filter]
  grind

/-- One-round transition identity for `curBridgeSet`. -/
theorem curBridgeSet_succ_eq (t : ℕ) :
    curBridgeSet P θ Ao An u (t + 1) =
      (curBridgeSet P θ Ao An u t \ roundSlice P θ (Ao u) t) ∪ roundSlice P θ (An u) t := by
  ext p
  simp only [curBridgeSet, roundSlice, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
  grind

private theorem card_curBridgeSet_eq (P : TreeSchedule) (θ : BridgeSeed P)
    (Ao An : Fin (P.numNodes 1) → Finset (P.PrimId 1)) (u : Fin (P.numNodes 1)) (t : ℕ) :
    #(curBridgeSet P θ Ao An u t) =
      (#(Ao u) - prefixRoundLoad P θ (Ao u) t) + prefixRoundLoad P θ (An u) t := by
  rw [curBridgeSet, Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun _ h1 h2 =>
      Nat.not_lt.mpr (mem_filter.mp h1).2 (mem_filter.mp h2).2)]
  have hsum := Finset.card_filter_add_card_filter_not (s := Ao u)
    (p := fun p => (bridgeRound P θ p).val < t)
  rw [filter_congr fun _ _ => Nat.not_lt] at hsum
  exact congrArg (· + _) (Nat.eq_sub_of_add_eq' hsum)

/-- Under `PrefixBalanced` on both `Ao u` and `An u`, `curBridgeSet` size satisfies
`P.nLow 1 ≤ c + 2 * q` and `c ≤ P.nHigh 1 + 2 * q`. -/
theorem card_curBridgeSet_bounds {θ Ao An} (hbo : PrefixBalanced P θ (Ao u))
    (hbn : PrefixBalanced P θ (An u))
    (ho : P.nLow 1 ≤ #(Ao u) ∧ #(Ao u) ≤ P.nHigh 1)
    (hn : P.nLow 1 ≤ #(An u) ∧ #(An u) ≤ P.nHigh 1)
    {t : ℕ} (ht : t ≤ 2 ^ bridgeStepBits P) :
    let q := P.delta 1 / 4
    let c := #(curBridgeSet P θ Ao An u t)
    P.nLow 1 ≤ c + 2 * q ∧ c ≤ P.nHigh 1 + 2 * q := by
  obtain ⟨hbo_lo, hbo_hi⟩ := prefixBalanced_at P hbo ht
  obtain ⟨hbn_lo, hbn_hi⟩ := prefixBalanced_at P hbn ht
  have hpo_le : prefixRoundLoad P θ (Ao u) t ≤ #(Ao u) := Finset.card_filter_le _ _
  rw [card_curBridgeSet_eq]
  have hT_pos : 0 < 2 ^ bridgeStepBits P := Nat.two_pow_pos _
  refine ⟨Nat.le_of_mul_le_mul_right ?_ hT_pos, Nat.le_of_mul_le_mul_right ?_ hT_pos⟩
  · zify [hpo_le] at hbo_hi hbn_lo ho hn ht ⊢
    nlinarith
  · zify [hpo_le] at hbo_lo hbn_hi ho hn ht ⊢
    nlinarith

private theorem sum_primSetAt_filter_eq (θ : BridgeSeed P) (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (pred : ℕ → Prop) [DecidablePred pred] :
    let h1d := Nat.one_le_of_lt P.two_le_depth
    (∑ v : Fin (P.numNodes 1),
      #((seeds.primSetAt S 1 h1d v).filter fun p => pred (bridgeRound P θ p).val)) =
      #(S.filter fun y => pred (bridgeRound P θ (prim1OfPaddedKey P y)).val) := by
  intro h1d
  rw [show S.filter (fun y => pred (bridgeRound P θ (prim1OfPaddedKey P y)).val) =
      Finset.univ.biUnion fun v : Fin (P.numNodes 1) =>
        (seeds.activeAt S 1 h1d v).filter
          fun y => pred (bridgeRound P θ (prim1OfPaddedKey P y)).val from
      Finset.ext fun y => by simp [TreeSchedule.SeedAssignment.mem_activeAt_iff],
    Finset.card_biUnion fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => by grind]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [primSetAt_one_eq_image, Finset.filter_image]
  exact Finset.card_image_of_injOn fun _ _ _ _ hp =>
    injOn_prim1OfPaddedKey_nodeAt seeds h1d v (by grind) (by grind) hp

/-- Total active keys across all level-`1` roots at round `t` never exceed `#(So ∪ S')`. -/
theorem sum_card_curBridgeSet_le (s0 g : P.SeedAssignment) (So S' : Finset (Fin P.paddedUniv))
    (t : ℕ) :
    let h1d := Nat.one_le_of_lt P.two_le_depth
    (∑ v, #(curBridgeSet P θ (s0.primSetAt So 1 h1d) (g.primSetAt S' 1 h1d) v t)) ≤
      #(So ∪ S') := by
  intro h1d
  simp only [curBridgeSet]
  rw [Finset.sum_congr rfl fun _ _ => Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun _ h1 h2 =>
        Nat.not_lt.mpr (mem_filter.mp h1).2 (mem_filter.mp h2).2),
    Finset.sum_add_distrib, sum_primSetAt_filter_eq (pred := (t ≤ ·)),
    sum_primSetAt_filter_eq (pred := (· < t)), ← Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun _ h1 h2 =>
        Nat.not_lt.mpr (mem_filter.mp h1).2 (mem_filter.mp h2).2)]
  exact Finset.card_le_card fun _ hy =>
    (mem_union.mp hy).elim (fun h => mem_union_left _ (mem_filter.mp h).1)
      fun h => mem_union_right _ (mem_filter.mp h).1

/-- Global conservation for the `2 * N₁`-bucket root value pool. -/
theorem bridge_two_bucket_pool_conservation (tL ov : Fin (P.numNodes 1) → ℕ)
    (hlo : ∀ v, P.branchFactor 1 * P.nLow 2 ≤ tL v)
    (hsum : ∑ v, (tL v + ov v) ≤ P.cap) :
    (∑ v, ((tL v - P.branchFactor 1 * P.nLow 2) + ov v)) ≤ P.rootValPoolCap := by
  have hconst : P.numNodes 2 * P.nLow 2 =
      ∑ _v : Fin (P.numNodes 1), P.branchFactor 1 * P.nLow 2 := by
    simp [P.numNodes_succ 1, Nat.mul_assoc]
  have hsplit : (∑ v, ((tL v - P.branchFactor 1 * P.nLow 2) + ov v)) +
      P.numNodes 2 * P.nLow 2 = ∑ v, (tL v + ov v) := by
    rw [hconst, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by grind [hlo v]
  grind [TreeSchedule.rootValPoolCap]

end BridgeSeed

section CanonicalBridge

variable {U V n R p_min q_min p_max q_max : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
include h

local notation "cP" => canonicalSchedule h

private theorem log_n_ge_2560000 : 2560000 ≤ Nat.log 2 n :=
  (Nat.le_mul_of_pos_right 2560000 (by positivity)).trans h.poly_le_log

private theorem clog_log_univ_le_div_eight :
    Nat.clog 2 (max (Nat.log 2 U) 2) ≤ Nat.log 2 n / 8 := by
  have hL_ge := log_n_ge_2560000 h
  have hsq : (Nat.log 2 n / 8 - 10) ^ 2 ≤ 2 ^ (Nat.log 2 n / 8 - 10) :=
    Nat.sq_le_two_pow (by omega)
  have hL2_pow : (Nat.log 2 n) ^ 2 ≤ 2 ^ (Nat.log 2 n / 8) := by
    have : (Nat.log 2 n) ^ 2 ≤ 1024 * (Nat.log 2 n / 8 - 10) ^ 2 := by
      nlinarith [show Nat.log 2 n ≤ 32 * (Nat.log 2 n / 8 - 10) by omega]
    nat_log
  exact Nat.clog_le_of_le_pow (max_le (h.log_univ_le_sq_log.trans hL2_pow) (by nat_log))

private theorem log_univ_ge_2560000 : 2560000 ≤ Nat.log 2 U :=
  (log_n_ge_2560000 h).trans h.log_univ_bounds.1

private theorem canonical_nFloor_one_bounds :
    (Nat.log 2 U) ^ 9 ≤ (cP).nFloor 1 ∧ (cP).nFloor 1 < 2 * (Nat.log 2 U) ^ 9 := by
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have h1k : 1 < treeDepth U (redundancyRatio n R) :=
    lt_of_lt_of_le Nat.one_lt_two (two_le_treeDepth U (redundancyRatio n R))
  rw [canonicalSchedule_nFloor_eq h 1]
  simpa only [targetSize_eq_levelScale_pow le_rfl, levelScale, h1k, ↓reduceIte, Nat.iterLog] using
    targetSize_le_nFloor_and_lt (hT_pos 1 h1k.le) (hT_le 1 h1k.le)

private theorem canonical_nHigh_one_le : (cP).nHigh 1 ≤ 3 * (Nat.log 2 U) ^ 9 := by
  have := (canonical_nFloor_one_bounds h).2
  have := canonicalSchedule_two_mul_delta_le_nFloor h (Nat.one_le_of_lt (cP).two_le_depth)
  grind

/-- Lower bound `(Nat.log 2 U) ^ 6 ≤ (canonicalSchedule h).delta 1`. -/
theorem canonical_log_univ_pow_six_le_delta_one :
    (Nat.log 2 U) ^ 6 ≤ (cP).delta 1 := by
  have hnf1_lo := (canonical_nFloor_one_bounds h).1
  rw [canonicalSchedule_nFloor_eq h 1] at hnf1_lo
  rw [canonicalSchedule_delta_eq h 1, delta, Nat.le_nthRoot_iff (by decide)]
  exact (show ((Nat.log 2 U) ^ 6) ^ 3 = ((Nat.log 2 U) ^ 9) ^ 2 by ring) ▸
    Nat.pow_le_pow_left hnf1_lo 2

/-- Tight cubic bounds on `2 ^ bridgeStepBits (cP)` in terms of `(Nat.log 2 U) ^ 3`. -/
theorem canonical_two_pow_bridgeStepBits_bounds :
    256 * (Nat.log 2 U) ^ 3 ≤ 2 ^ bridgeStepBits (cP) ∧
      2 ^ bridgeStepBits (cP) ≤ 2048 * (Nat.log 2 U) ^ 3 := by
  have hs1_256 := log_univ_ge_2560000 h
  have hlo := (le_max_left (Nat.log 2 U) 2).trans (Nat.le_pow_clog Nat.one_lt_two _)
  have hhi : 2 ^ Nat.clog 2 (max (Nat.log 2 U) 2) ≤ 2 * Nat.log 2 U :=
    (Nat.pow_clog_le_mul Nat.one_lt_two (by omega)).trans_eq (by rw [max_eq_left (by omega)])
  rw [bridgeStepBits, canonicalSchedule_univ h, Nat.add_comm _ 8, Nat.pow_add,
    show (2 : ℕ) ^ 8 = 256 by decide, Nat.mul_comm 3, Nat.pow_mul]
  exact ⟨Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hlo 3),
    (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hhi 3)).trans_eq (by ring)⟩

/-- The bridge round bit-width is strictly smaller than `Nat.log 2 n`. -/
theorem canonical_bridgeStepBits_lt_log : bridgeStepBits (cP) < Nat.log 2 n := by
  have := log_n_ge_2560000 h
  have := clog_log_univ_le_div_eight h
  rw [bridgeStepBits, canonicalSchedule_univ h]
  omega

/-- The bridge round count `2 ^ bridgeStepBits (cP)` is strictly less than `n`. -/
theorem canonical_two_pow_bridgeStepBits_lt_n : 2 ^ bridgeStepBits (cP) < n := by
  have := canonical_bridgeStepBits_lt_log h
  have := h.two_le_n
  nat_log

/-- The bridge round count `2 ^ bridgeStepBits (cP)` is at most `(canonicalSchedule h).delta 1`. -/
theorem canonical_two_pow_bridgeStepBits_le_delta_one :
    2 ^ bridgeStepBits (cP) ≤ (cP).delta 1 := by
  have hs1_256 := log_univ_ge_2560000 h
  exact (canonical_two_pow_bridgeStepBits_bounds h).2.trans
    (((Nat.mul_le_mul_right ((Nat.log 2 U) ^ 3) ((by omega : 2048 ≤ Nat.log 2 U).trans
        (Nat.le_self_pow (by decide : 3 ≠ 0) _))).trans_eq (by ring)).trans
      (canonical_log_univ_pow_six_le_delta_one h))

/-- Level-1 upper load satisfies `(cP).nHigh 1 < ((cP).delta 1 / 4) * 2 ^ bridgeStepBits (cP)`. -/
theorem canonical_nHigh_one_lt_quarter_delta_mul_steps :
    (cP).nHigh 1 < ((cP).delta 1 / 4) * 2 ^ bridgeStepBits (cP) := by
  have hs1 := log_univ_ge_2560000 h
  have h8q : (Nat.log 2 U) ^ 6 ≤ 8 * ((cP).delta 1 / 4) := by
    have := hs1.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)
    have := canonical_log_univ_pow_six_le_delta_one h
    omega
  have : 256 * (Nat.log 2 U) ^ 9 ≤ 8 * (((cP).delta 1 / 4) * 2 ^ bridgeStepBits (cP)) := by
    linarith [Nat.mul_le_mul h8q (canonical_two_pow_bridgeStepBits_bounds h).1,
      show (Nat.log 2 U) ^ 6 * (256 * (Nat.log 2 U) ^ 3) = 256 * (Nat.log 2 U) ^ 9 by ring,
      show 8 * ((cP).delta 1 / 4) * 2 ^ bridgeStepBits (cP) =
        8 * (((cP).delta 1 / 4) * 2 ^ bridgeStepBits (cP)) by ring]
  have := canonical_nHigh_one_le h
  have := Nat.one_le_pow 9 (Nat.log 2 U) (by omega)
  omega

/-- Structural pool-capacity inequalities for the `2 * N₁`-bucket root value pool. -/
theorem canonical_bridge_pool_params :
    (cP).branchFactor 1 * (cP).nLow 2 + 2 * (cP).delta 1 ≤ (cP).nLow 1 ∧
      2 * (cP).delta 1 ≤ (cP).tableCap 1 := by
  have h1lt : 1 < treeDepth U (redundancyRatio n R) :=
    lt_of_lt_of_le Nat.one_lt_two (two_le_treeDepth U (redundancyRatio n R))
  have hS17 := canonical_cumBranchBits_add_seventeen_le h h1lt
  have h10 : 10 * (cP).delta 1 ≤ (cP).branchFactor 1 * (cP).delta 2 := by
    rw [canonicalSchedule_delta_eq h 1, canonicalSchedule_branchFactor_eq h 1,
      canonicalSchedule_delta_eq h 2]
    exact ten_mul_delta_le_branchFactor_mul_delta_succ hS17
      (le_trans (by decide : 8 ≤ 256 ^ 9) (canonical_nFloor_ge_pow_256 h h1lt))
  have hBx_le : (cP).branchFactor 1 * (cP).nFloor 2 ≤ (cP).nFloor 1 := by
    rw [canonicalSchedule_nFloor_eq h 2, canonicalSchedule_nFloor_eq h 1,
      canonicalSchedule_branchFactor_eq h 1,
      nFloor_succ_eq_div (Nat.le_trans (Nat.le_add_right _ 17) hS17)]
    exact Nat.mul_div_le ..
  have := Nat.mul_le_mul_left ((cP).branchFactor 1)
    ((cP).delta_lt_nFloor 2 (by decide) (by rw [canonicalSchedule_depth]; exact h1lt)).le
  have := Nat.mul_sub ((cP).branchFactor 1) ((cP).nFloor 2) ((cP).delta 2)
  have := canonicalSchedule_six_mul_delta_le_nFloor h (Nat.one_le_of_lt (cP).two_le_depth)
  grind

/-- The root slab size of `canonicalSchedule h` is at least `64`. -/
theorem canonical_rootSlabSize_ge_64 : 64 ≤ (cP).rootSlabSize := by
  have hL_256 := log_n_ge_2560000 h
  have h2n : 2 ^ 8 ≤ (cP).cap + 2 := by
    rw [canonicalSchedule_cap h]
    have := h.two_le_n
    nat_log
  exact (show 64 = 8 ^ 2 by decide) ▸
    Nat.pow_le_pow_left ((show 8 = Nat.clog 2 (2 ^ 8) by decide) ▸ Nat.clog_mono_right 2 h2n) 2

/-- Under `PrefixBalanced`, each round slice has strictly fewer than `3 * (delta 1 / 4)` keys. -/
theorem card_roundSlice_lt_delta {θ : BridgeSeed (cP)} {A : Finset ((cP).PrimId 1)}
    (hb : PrefixBalanced (cP) θ A) (hhi : #A ≤ (cP).nHigh 1)
    {r : ℕ} (hr : r < 2 ^ bridgeStepBits (cP)) :
    #(roundSlice (cP) θ A r) < 3 * ((cP).delta 1 / 4) := by
  have hA_lt := hhi.trans_lt (canonical_nHigh_one_lt_quarter_delta_mul_steps h)
  have hb0_lo := (prefixBalanced_at (cP) hb hr.le).1
  have hb1_hi := (prefixBalanced_at (cP) hb (Nat.succ_le_of_lt hr)).2
  rw [prefixRoundLoad_succ] at hb1_hi
  refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ bridgeStepBits (cP)) ?_
  nlinarith

section BridgeSets

variable (Ao An : Fin ((cP).numNodes 1) → Finset ((cP).PrimId 1))

/-- After removing departing round-`r` items, `curBridgeSet` remains at least
`nLow 1 - 3 * (delta 1 / 4)`. -/
theorem card_curBridgeSet_sdiff_dep_ge {θ : BridgeSeed (cP)} {Ao An}
    (u : Fin ((cP).numNodes 1))
    (hbo : PrefixBalanced (cP) θ (Ao u)) (hbn : PrefixBalanced (cP) θ (An u))
    (ho : (cP).nLow 1 ≤ #(Ao u)) (hn : (cP).nLow 1 ≤ #(An u))
    {r : ℕ} (hr : r < 2 ^ bridgeStepBits (cP)) :
    (cP).nLow 1 - 3 * ((cP).delta 1 / 4) ≤
      #(curBridgeSet (cP) θ Ao An u r \ roundSlice (cP) θ (Ao u) r) := by
  have hpo_le : prefixRoundLoad (cP) θ (Ao u) (r + 1) ≤ #(Ao u) := Finset.card_filter_le _ _
  rw [Finset.card_sdiff_of_subset
      (show roundSlice (cP) θ (Ao u) r ⊆ curBridgeSet (cP) θ Ao An u r from fun _ hp =>
        mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.ge⟩)),
    card_curBridgeSet_eq,
    Nat.sub_add_comm (Nat.le_sub_of_add_le' (prefixRoundLoad_succ (cP) θ (Ao u) r ▸ hpo_le)),
    Nat.sub_sub, ← prefixRoundLoad_succ, Nat.sub_le_iff_le_add]
  have hbo_hi := (prefixBalanced_at (cP) hbo (Nat.succ_le_of_lt hr)).2
  have hbn_lo := (prefixBalanced_at (cP) hbn hr.le).1
  have hlow_lt_qT :=
    ((cP).nLow_le_nHigh 1).trans_lt (canonical_nHigh_one_lt_quarter_delta_mul_steps h)
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ bridgeStepBits (cP)) ?_ (Nat.two_pow_pos _)
  zify [hpo_le] at hbo_hi hbn_lo ho hn hr hlow_lt_qT ⊢
  rcases le_total (#(Ao u) : ℤ) (((cP).delta 1 / 4 : ℕ) * (2 ^ bridgeStepBits (cP) : ℕ)) with
    _ | _ <;> nlinarith

omit h in
private theorem bridgeInd_expect_eq {T : ℕ} (t : Fin T) :
    (𝔼 y : Fin T, if y.val < t.val + 1 then (1 : ℝ) else 0) =
      ((t.val + 1 : ℕ) : ℝ) / (T : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_boole,
    Fin.card_filter_val_lt_of_le t.isLt]

private theorem prefixBalanced_bad_subset (A : Finset ((cP).PrimId 1))
    (t : Fin (2 ^ bridgeStepBits (cP))) :
    let T := 2 ^ bridgeStepBits (cP)
    let q := (cP).delta 1 / 4
    let g_ind : (cP).PrimId 1 → Fin T → ℝ := fun _ y => if y.val < t.val + 1 then 1 else 0
    (Finset.univ.filter fun θ : BridgeSeed (cP) =>
      ¬ (#A * (t.val + 1) ≤ (prefixRoundLoad (cP) θ A (t.val + 1) + q) * T ∧
          prefixRoundLoad (cP) θ A (t.val + 1) * T ≤ #A * (t.val + 1) + q * T)) ⊆
      Finset.univ.filter fun θ : BridgeSeed (cP) =>
        (q : ℝ) ≤ |∑ p ∈ A, (g_ind p (bridgeRound (cP) θ p) - 𝔼 y : Fin T, g_ind p y)| := by
  intro T q g_ind θ hθ
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hsum_g : ∑ p ∈ A, (g_ind p (bridgeRound (cP) θ p) - 𝔼 y : Fin T, g_ind p y) =
      (prefixRoundLoad (cP) θ A (t.val + 1) : ℝ) - (#A : ℝ) * ((t.val + 1 : ℕ) : ℝ) / (T : ℝ) := by
    rw [Finset.sum_sub_distrib]
    simp only [g_ind, bridgeInd_expect_eq, Finset.sum_const, nsmul_eq_mul, mul_div_assoc,
      prefixRoundLoad, Finset.sum_boole]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsum_g] at hθ ⊢
  by_contra hlt
  obtain ⟨h1, h2⟩ := abs_lt.mp (not_le.mp hlt)
  have hmul₁ : (#A : ℝ) * ((t.val + 1 : ℕ) : ℝ) <
      ((prefixRoundLoad (cP) θ A (t.val + 1) : ℝ) + q) * T :=
    (div_lt_iff₀ hT_pos).mp (by linarith)
  have hmul₂ : ((prefixRoundLoad (cP) θ A (t.val + 1) : ℝ) - q) * T <
      (#A : ℝ) * ((t.val + 1 : ℕ) : ℝ) :=
    (lt_div_iff₀ hT_pos).mp (by linarith)
  exact hθ ⟨by exact_mod_cast hmul₁.le, by exact_mod_cast (by linarith :
    (prefixRoundLoad (cP) θ A (t.val + 1) : ℝ) * T ≤
      (#A : ℝ) * ((t.val + 1 : ℕ) : ℝ) + (q : ℝ) * T)⟩

private theorem prefixBalanced_m0_bounds :
    let s1 := Nat.log 2 U
    let q := (cP).delta 1 / 4
    let m0 := FeistelPerm.childRouterHalfInd ((cP).nHigh 0)
    1 ≤ m0 ∧ 1 ≤ q ∧ m0 ≤ 4 * s1 ∧ s1 ^ 6 ≤ 8 * q ∧ 2560000 ≤ s1 := by
  have hs1_256 := log_univ_ge_2560000 h
  have := hs1_256.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)
  have := canonical_log_univ_pow_six_le_delta_one h
  have := canonicalSchedule_childRouterHalfInd_nHigh_zero_le h
  have := h.log_univ_bounds.1
  have := FeistelPerm.childRouterHalfInd_eq ((cP).nHigh 0)
  omega

private theorem prefixBalanced_ratio_le (A : Finset ((cP).PrimId 1)) (hhi : #A ≤ (cP).nHigh 1)
    (t : Fin (2 ^ bridgeStepBits (cP))) :
    let T := 2 ^ bridgeStepBits (cP)
    let q := (cP).delta 1 / 4
    let m0 := FeistelPerm.childRouterHalfInd ((cP).nHigh 0)
    let g_ind : (cP).PrimId 1 → Fin T → ℝ := fun _ y => if y.val < t.val + 1 then 1 else 0
    1 ≤ m0 ∧ 1 ≤ q ∧
      (m0 : ℝ) ^ 2 * max (∑ p ∈ A, 𝔼 y : Fin T, g_ind p y) 1 / (q : ℝ) ^ 2 ≤ (1 : ℝ) / 2 := by
  intro T q m0 g_ind
  obtain ⟨hm1, hq1, hm0_le, h8q, hs1_256⟩ := prefixBalanced_m0_bounds h
  set s1 := Nat.log 2 U
  have hmax_le : max (∑ p ∈ A, 𝔼 y : Fin T, g_ind p y) 1 ≤ (3 * s1 ^ 9 : ℝ) := by
    simp only [g_ind, bridgeInd_expect_eq, Finset.sum_const, nsmul_eq_mul]
    have hA_3 : (#A : ℝ) ≤ (3 * s1 ^ 9 : ℝ) := by
      exact_mod_cast hhi.trans (canonical_nHigh_one_le h)
    exact max_le ((mul_le_of_le_one_right (Nat.cast_nonneg _)
        ((div_le_one (by positivity)).mpr (by exact_mod_cast t.isLt))).trans hA_3)
      (by exact_mod_cast Nat.mul_pos (by decide) (Nat.one_le_pow 9 s1 (by omega)))
  have h96_r : (2 : ℝ) * (((4 * s1 : ℕ) : ℝ) ^ 2 * (3 * s1 ^ 9 : ℝ)) ≤ (q : ℝ) ^ 2 := by
    have h64 : 6144 * s1 ^ 11 ≤ (8 * q) ^ 2 :=
      ((Nat.mul_le_mul_right _ (by omega : 6144 ≤ s1)).trans_eq (by ring)).trans
        (Nat.pow_le_pow_left h8q 2)
    have h64' : 64 * (2 * ((4 * s1) ^ 2 * (3 * s1 ^ 9))) ≤ 64 * q ^ 2 := by
      linarith [show 64 * (2 * ((4 * s1) ^ 2 * (3 * s1 ^ 9))) = 6144 * s1 ^ 11 by ring,
        show (8 * q) ^ 2 = 64 * q ^ 2 by ring]
    exact_mod_cast Nat.le_of_mul_le_mul_left h64' (by decide : 0 < 64)
  refine ⟨hm1, hq1, (div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hq1))).mpr ?_⟩
  have := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast hm0_le : (m0 : ℝ) ≤ ((4 * s1 : ℕ) : ℝ)) 2)
    hmax_le (le_trans zero_le_one (le_max_right _ _)) (by positivity)
  linarith

open scoped Classical in
private theorem dens_not_prefixBalanced_step_le (A : Finset ((cP).PrimId 1))
    (hhi : #A ≤ (cP).nHigh 1) (t : Fin (2 ^ bridgeStepBits (cP))) :
    let T : ℕ := 2 ^ bridgeStepBits (cP)
    let q := (cP).delta 1 / 4
    let m0 := FeistelPerm.childRouterHalfInd ((cP).nHigh 0)
    (dens {θ : BridgeSeed (cP) |
      ¬ (#A * (t.val + 1) ≤ (prefixRoundLoad (cP) θ A (t.val + 1) + q) * T ∧
          prefixRoundLoad (cP) θ A (t.val + 1) * T ≤ #A * (t.val + 1) + q * T)} : ℝ) ≤
      (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0 := by
  intro T q m0
  let g_ind : (cP).PrimId 1 → Fin T → ℝ := fun _ y => if y.val < t.val + 1 then 1 else 0
  obtain ⟨hm1, hq1, hrat⟩ := prefixBalanced_ratio_le h A hhi t
  have htail := (isKWiseIndependentHash_bridgeRound (cP)).dens_filter_le_abs_sum_sub_expect_of_Icc
    hm1 A g_ind (fun _ _ y => by dsimp only [g_ind]; split_ifs <;> norm_num) (Nat.cast_pos.mpr hq1)
  exact (NNRat.cast_le.mpr (dens_le_dens (prefixBalanced_bad_subset h A t))).trans
    (htail.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hrat m0) (by positivity)))

open scoped Classical in
private theorem dens_not_prefixBalanced_le (A : Finset ((cP).PrimId 1)) (hhi : #A ≤ (cP).nHigh 1) :
    let T : ℕ := 2 ^ bridgeStepBits (cP)
    let m0 := FeistelPerm.childRouterHalfInd ((cP).nHigh 0)
    (dens {θ : BridgeSeed (cP) | ¬ PrefixBalanced (cP) θ A} : ℝ) ≤
      (T : ℝ) * (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0 := by
  intro T m0
  let q := (cP).delta 1 / 4
  calc (dens {θ : BridgeSeed (cP) | ¬ PrefixBalanced (cP) θ A} : ℝ)
      ≤ ∑ t : Fin T, (dens {θ : BridgeSeed (cP) |
          ¬ (#A * (t.val + 1) ≤ (prefixRoundLoad (cP) θ A (t.val + 1) + q) * T ∧
            prefixRoundLoad (cP) θ A (t.val + 1) * T ≤ #A * (t.val + 1) + q * T)} : ℝ) := by
        simpa only [NNRat.cast_sum] using
          (NNRat.cast_le (K := ℝ)).2 ((dens_le_dens
            (t := Finset.univ.biUnion fun t : Fin T => Finset.univ.filter fun θ : BridgeSeed (cP) =>
              ¬ (#A * (t.val + 1) ≤ (prefixRoundLoad (cP) θ A (t.val + 1) + q) * T ∧
                prefixRoundLoad (cP) θ A (t.val + 1) * T ≤ #A * (t.val + 1) + q * T))
            fun θ hθ => by
              simp only [mem_filter, mem_univ, true_and, mem_biUnion, PrefixBalanced,
                prefixRoundLoad, not_forall] at hθ ⊢
              exact hθ.imp fun _ ha => mem_filter.mpr ⟨mem_univ _, ha⟩).trans dens_biUnion_le)
    _ ≤ ∑ _t : Fin T, (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0 :=
        Finset.sum_le_sum fun t _ => dens_not_prefixBalanced_step_le h A hhi t
    _ = (T : ℝ) * (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0 := by simp [mul_assoc]

private theorem bridgeSeed_union_prod_le :
    let T : ℕ := 2 ^ bridgeStepBits (cP)
    let m0 := FeistelPerm.childRouterHalfInd ((cP).nHigh 0)
    ((cP).numNodes 1 : ℝ) * (2 * (T : ℝ) * (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0) ≤ 1 / 2 := by
  intro T m0
  have hbsb_lt_L := canonical_bridgeStepBits_lt_log h
  set L := Nat.log 2 n
  have hL_256 := log_n_ge_2560000 h
  have hN1_le : (cP).numNodes 1 ≤ 2 * 2 ^ L := by
    have : (cP).numNodes 1 ≤ n :=
      ((cP).numNodes_le_cap (Nat.one_le_of_lt (cP).two_le_depth)).trans_eq (canonicalSchedule_cap h)
    nat_log
  have hT_le : T ≤ 2 ^ L := by nat_log
  have hm0_lo : 3 * L + 4 ≤ m0 := by
    have hL_cl : L ≤ Nat.clog 2 (max n 2) := by
      have := le_max_left n 2
      nat_log
    have : m0 = 3 * Nat.clog 2 (max n 2) + 4 := by
      simp [m0, TreeSchedule.nHigh, FeistelPerm.childRouterHalfInd_eq]
    omega
  have hm0_hi : m0 ≤ 2 ^ L :=
    (canonicalSchedule_childRouterHalfInd_nHigh_zero_le h).trans
      ((by omega : 3 * L + 7 ≤ 4 * L).trans
        ((Nat.mul_le_mul_right L (by omega : 4 ≤ L)).trans (sq L ▸ Nat.sq_le_two_pow (by omega))))
  have hprod_r : (4 : ℝ) * ((cP).numNodes 1 : ℝ) * (T : ℝ) * (m0 : ℝ) ≤ (2 : ℝ) ^ m0 := by
    exact_mod_cast (by nat_log : 4 * (cP).numNodes 1 * T * m0 ≤ 2 ^ m0)
  rw [show ((cP).numNodes 1 : ℝ) * (2 * (T : ℝ) * (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0) =
      (2 * ((cP).numNodes 1 : ℝ) * (T : ℝ) * (m0 : ℝ)) / (2 : ℝ) ^ m0 by rw [one_div_pow]; ring,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

open scoped Classical in
/-- At most half of all `BridgeSeed (cP)` fail `IsGoodBridgeSeed`. -/
theorem dens_not_isGoodBridgeSeed_le
    (Ao An : Fin ((cP).numNodes 1) → Finset ((cP).PrimId 1))
    (ho : ∀ u, #(Ao u) ≤ (cP).nHigh 1) (hn : ∀ u, #(An u) ≤ (cP).nHigh 1) :
    (dens {θ : BridgeSeed (cP) | ¬ IsGoodBridgeSeed (cP) θ Ao An} : ℝ) ≤ 1 / 2 := by
  let T : ℕ := 2 ^ bridgeStepBits (cP)
  let m0 := FeistelPerm.childRouterHalfInd ((cP).nHigh 0)
  calc (dens {θ : BridgeSeed (cP) | ¬ IsGoodBridgeSeed (cP) θ Ao An} : ℝ)
      ≤ ∑ u : Fin ((cP).numNodes 1),
          ((dens {θ : BridgeSeed (cP) | ¬ PrefixBalanced (cP) θ (Ao u)} : ℝ) +
            (dens {θ : BridgeSeed (cP) | ¬ PrefixBalanced (cP) θ (An u)} : ℝ)) := by
        simpa only [NNRat.cast_sum, NNRat.cast_add] using
          (NNRat.cast_le (K := ℝ)).2 ((dens_le_dens
            (t := Finset.univ.biUnion fun u : Fin ((cP).numNodes 1) =>
              (Finset.univ.filter fun θ => ¬ PrefixBalanced (cP) θ (Ao u)) ∪
                (Finset.univ.filter fun θ => ¬ PrefixBalanced (cP) θ (An u)))
            fun θ hθ => by
              simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_union, IsGoodBridgeSeed,
                not_forall, not_and_or] at hθ ⊢
              exact hθ).trans
            (dens_biUnion_le.trans (Finset.sum_le_sum fun u _ => dens_union_le _ _)))
    _ ≤ ∑ _u : Fin ((cP).numNodes 1), (2 * ((T : ℝ) * (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0)) :=
        Finset.sum_le_sum fun u _ => by
          linarith [dens_not_prefixBalanced_le h (Ao u) (ho u),
            dens_not_prefixBalanced_le h (An u) (hn u)]
    _ ≤ 1 / 2 := by simpa [T, m0, mul_assoc] using bridgeSeed_union_prod_le h

open scoped Classical in
/-- Uniform `BridgeSeed (cP)` assigns probability at least `1 / 2` to `goodBridgeSeeds`. -/
theorem uniform_goodBridgeSeeds_ge_half
    (Ao An : Fin ((cP).numNodes 1) → Finset ((cP).PrimId 1))
    (ho : ∀ u, #(Ao u) ≤ (cP).nHigh 1) (hn : ∀ u, #(An u) ≤ (cP).nHigh 1) :
    (1 : ℝ≥0∞) / 2 ≤
      (PMF.uniformOfFintype (BridgeSeed cP)).toOuterMeasure (goodBridgeSeeds cP Ao An : Set _) := by
  have hle := Fintype.card_le_two_mul_card_filter_of_dens_not_le_half
    (fun θ : BridgeSeed (cP) => IsGoodBridgeSeed (cP) θ Ao An)
    ((NNRat.cast_le (K := ℝ)).mp (by simpa using dens_not_isGoodBridgeSeed_le h Ao An ho hn))
  rw [PMF.toOuterMeasure_uniformOfFintype, show (Finset.univ.filter
    (· ∈ (goodBridgeSeeds (cP) Ao An : Set (BridgeSeed (cP))))) = goodBridgeSeeds (cP) Ao An by
      simp,
    ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
      (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')) (Or.inl (ENNReal.natCast_ne_top _)),
    one_div, ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)]
  exact_mod_cast hle

end BridgeSets

section ReducedLvl1

open scoped Classical in
/-- Level-`1` node-seed failure density is at most `3 / (nFloor 1) ^ 2` on
`[nLow 1 - 2 * delta 1, nHigh 1]`. -/
theorem dens_not_isGoodNodeSeed_lvl1_reduced_le (S : Finset ((cP).PrimId 1))
    (hlo : (cP).nLow 1 - 2 * (cP).delta 1 ≤ #S) (hhi : #S ≤ (cP).nHigh 1) :
    (dens {g : (cP).NodeSeed 1 | ¬ (cP).IsGoodNodeSeed 1 g S} : ℝ) ≤
      3 / ((cP).nFloor 1 : ℝ) ^ 2 := by
  have h1lt : 1 < (cP).depth := lt_of_lt_of_le Nat.one_lt_two (cP).two_le_depth
  have := canonicalSchedule_six_mul_delta_le_nFloor h h1lt.le
  exact (cP).dens_not_isGoodNodeSeed_of_sub_le (canonicalSchedule_concentrationReady h)
    le_rfl h1lt.le S hlo hhi (by grind)
    (fun _ => canonicalSchedule_conc_bound_sub h le_rfl h1lt)
    (fun _ => canonicalSchedule_window_contained_sub h le_rfl h1lt)

open scoped Classical in
/-- At least half of all `NodeSeed 1` seeds satisfy `IsGoodNodeSeed 1 · S` on the reduced window. -/
theorem card_le_two_mul_card_isGoodNodeSeed_lvl1_reduced (S : Finset ((cP).PrimId 1))
    (hlo : (cP).nLow 1 - 2 * (cP).delta 1 ≤ #S) (hhi : #S ≤ (cP).nHigh 1) :
    Fintype.card ((cP).NodeSeed 1) ≤ 2 * #{g : (cP).NodeSeed 1 | (cP).IsGoodNodeSeed 1 g S} := by
  have hdens := dens_not_isGoodNodeSeed_lvl1_reduced_le h S hlo hhi
  have hn6 : (6 : ℝ) ≤ ((cP).nFloor 1 : ℝ) := by
    exact_mod_cast (canonicalSchedule_concentrationReady h).six_le_nFloor 1
      (Nat.one_le_of_lt (cP).two_le_depth)
  have hdens_half : (dens {g : (cP).NodeSeed 1 | ¬ (cP).IsGoodNodeSeed 1 g S} : ℝ) ≤ 1 / 2 :=
    hdens.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith))
  exact Fintype.card_le_two_mul_card_filter_of_dens_not_le_half _
    ((NNRat.cast_le (K := ℝ)).mp (by simpa using hdens_half))

end ReducedLvl1

end CanonicalBridge

/-! ## Section 3: Scheme-Independent Waiting-List Tracking (`WaitEntries`) -/

section WaitTracking

/-- Non-dependent waiting-list snapshot mapping `(ℓ, u)` to raw `(id_cur, id_prev)` pairs. -/
abbrev WaitEntries : Type := ℕ → ℕ → List (ℕ × ℕ)

variable (P : TreeSchedule)

/-- Non-dependent waiting-list snapshot extracted from a pure `TreeState`. -/
@[expose] def waitEntriesOf (st : P.TreeState) : WaitEntries := fun ℓ u =>
  if h : 2 ≤ ℓ ∧ ℓ ≤ P.depth ∧ u < P.numNodes ℓ then
    let ⟨h2, hℓ, hu⟩ := h
    (st.nodeWait ℓ h2 hℓ ⟨u, hu⟩).entries.map fun p => (p.1.val, p.2.val)
  else []

variable (g : P.SeedAssignment) (we : WaitEntries)

/-- Leaf storage domain recovered purely from `(g, S, we)` without `scheme`. -/
@[expose] noncomputable def leafDomOfWaitEntries (S : Finset (Fin P.paddedUniv))
    (u : Fin (P.numNodes P.depth)) : Finset (Fin (2 ^ P.idBits P.depth)) :=
  ((g.activeAt S P.depth le_rfl u).image
    (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl)).filter fun id =>
    !(we P.depth u.val).any (·.1 == id.val)

/-- Storage level of `x` recovered purely from `(g, we)` without `scheme`. -/
@[expose] noncomputable def storeLvlOfWaitEntries (x : Fin P.paddedUniv) : ℕ :=
  1 + ((Finset.Icc 2 P.depth).filter fun m =>
    if hm : 2 ≤ m ∧ m ≤ P.depth then
      !(we m (g.nodeAt m hm.2 x).val).any (·.1 == (g.idAt m (by omega) hm.2 x).val)
    else false).card

/-- Scheme-independent waiting-list transition for `normalInsertFresh`. -/
@[expose] noncomputable def stepWaitNormalInsert (x : Fin P.paddedUniv) : WaitEntries := fun ℓ u =>
  if h : 2 ≤ ℓ ∧ ℓ ≤ P.depth ∧ u < P.numNodes ℓ then
    let ⟨_, hℓ, _⟩ := h
    if u = (g.nodeAt ℓ hℓ x).val then
      ((g.idAt ℓ (by omega) hℓ x).val, (g.idAt (ℓ - 1) (by omega) (by omega) x).val) :: we ℓ u
    else we ℓ u
  else []

/-- Scheme-independent waiting-list transition for `deleteAndGetQuotient` at `(m, u, zId)`. -/
@[expose] def stepWaitDeleteAt : ℕ → ℕ → ℕ → WaitEntries
  | 0, _, _ => we
  | 1, _, _ => we
  | m + 2, u, zId => if hu : u < P.numNodes (m + 2) then
      let up := (P.parentNode (m + 1) ⟨u, hu⟩).val
      match (we (m + 2) u).find? (·.1 == zId) with
      | some (_, zp) => fun ℓ v =>
        if ℓ = m + 2 ∧ v = u then
          (stepWaitDeleteAt (m + 1) up zp ℓ v).filter (·.1 != zId)
        else stepWaitDeleteAt (m + 1) up zp ℓ v
      | none => match we (m + 2) u with
        | [] => we
        | (yc, yp) :: _ => fun ℓ v =>
          if ℓ = m + 2 ∧ v = u then
            (stepWaitDeleteAt (m + 1) up yp ℓ v).filter (·.1 != yc)
          else stepWaitDeleteAt (m + 1) up yp ℓ v
    else we

variable {P} {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}

private theorem mem_waitDom_iff_any {I_cur I_prev cap : ℕ}
    (wl : WaitingList I_cur I_prev cap) (k : Fin (2 ^ I_cur)) :
    k ∈ wl.dom ↔ (wl.entries.map fun p => (p.1.val, p.2.val)).any (·.1 == k.val) = true := by
  rw [wl.mem_dom_iff, List.any_eq_true]
  simp only [List.mem_map, Prod.exists, beq_iff_eq]
  exact ⟨fun ⟨a, b, hp, h⟩ => ⟨a.val, b.val, ⟨a, b, hp, rfl⟩, by grind⟩,
    fun ⟨_, _, ⟨a, b, hp, h⟩, hk⟩ => ⟨a, b, hp, Fin.ext (by grind)⟩⟩

private theorem find?_waitListRaw {I_cur I_prev cap : ℕ}
    (wl : WaitingList I_cur I_prev cap) (k : Fin (2 ^ I_cur)) :
    (wl.entries.map fun p => (p.1.val, p.2.val)).find? (·.1 == k.val) =
      (wl.lookup k).map fun prev => (k.val, prev.val) := by
  rw [wl.lookup_eq_find?]
  induction wl.entries with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.find?_cons]
    rcases eq_or_ne hd.1 k with rfl | he
    · simp
    · simp [beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr (mt Fin.ext he), ih]

private theorem waitEntriesOf_removeWaitAtNode (st' : P.TreeState)
    {L : ℕ} (h2L : 2 ≤ L) (hL : L ≤ P.depth) (u : Fin (P.numNodes L))
    (k : Fin (2 ^ P.idBits L)) :
    waitEntriesOf P (st'.removeWaitAtNode L h2L hL u k) = fun ℓ v =>
      if ℓ = L ∧ v = u.val then (waitEntriesOf P st' ℓ v).filter (·.1 != k.val)
      else waitEntriesOf P st' ℓ v := by
  funext ℓ v
  dsimp only [waitEntriesOf]
  split_ifs with hc hlv hlv <;> try rfl
  · obtain ⟨rfl, rfl⟩ := hlv
    rw [st'.nodeWait_removeWaitAtNode_same h2L hL u k, WaitingList.entries_remove, List.filter_map]
    rfl
  · rw [st'.nodeWait_removeWaitAtNode_other h2L hL u k hc.1 hc.2.1 ⟨v, hc.2.2⟩ fun he hfin => by
      cases he
      exact hlv ⟨rfl, congrArg Fin.val hfin⟩]

private theorem waitEntriesOf_replaceAtNode (st' : P.TreeState)
    {L : ℕ} (h1L : 1 ≤ L) (h2L : 2 ≤ L) (hL : L ≤ P.depth) (u : Fin (P.numNodes L))
    (wl' : WaitingList (P.idBits L) (P.idBits (L - 1)) (P.waitCap L))
    (old new : Fin (2 ^ P.idBits L)) (v_new : Fin (P.quotUniv L) × Fin P.valBound)
    (hold : old ∈ st'.nodeDom L h1L hL u)
    (hnew : new ∉ (st'.nodeDom L h1L hL u).erase old) :
    waitEntriesOf P (st'.replaceAtNode scheme L h2L hL u wl' old new v_new) =
      fun ℓ v =>
        if ℓ = L ∧ v = u.val then wl'.entries.map fun p => (p.1.val, p.2.val)
        else waitEntriesOf P st' ℓ v := by
  funext ℓ' v'
  dsimp only [waitEntriesOf]
  split_ifs with hc hlv hlv <;> try rfl
  · obtain ⟨rfl, rfl⟩ := hlv
    rw [st'.nodeWait_replaceAtNode_same scheme h1L h2L hL u wl' old new v_new hold hnew]
  · rw [st'.nodeWait_replaceAtNode_other scheme h2L hL u wl' old new v_new hc.1 hc.2.1
      ⟨v', hc.2.2⟩ fun he hfin => by
        cases he
        exact hlv ⟨rfl, congrArg Fin.val hfin⟩]
  · obtain ⟨rfl, rfl⟩ := hlv
    exact absurd ⟨h2L, hL, u.isLt⟩ hc

/-- `stepWaitDeleteAt` preserves waiting lists at every node `(j, u)` not on the ancestor path
of `(ℓ₀, u₀)`. -/
theorem stepWaitDeleteAt_eq_of_ne_ancestor (we : WaitEntries) :
    ∀ {ℓ₀ : ℕ} (u₀ : Fin (P.numNodes ℓ₀)) (zId : ℕ) {j : ℕ} (u : Fin (P.numNodes j)),
      (∀ hle : j ≤ ℓ₀, u ≠ P.ancestorAt hle u₀) →
      stepWaitDeleteAt P we ℓ₀ u₀.val zId j u.val = we j u.val
  | 0, _, _, _, _, _ | 1, _, _, _, _, _ => rfl
  | m + 2, u₀, zId, j, u, hne => by
    have hnot : ¬ (j = m + 2 ∧ u.val = u₀.val) := by
      rintro ⟨rfl, huv⟩
      exact hne le_rfl ((Fin.ext huv).trans (P.ancestorAt_refl u₀).symm)
    have hne_p : ∀ hle : j ≤ m + 1, u ≠ P.ancestorAt hle (P.parentNode (m + 1) u₀) := by
      intro hle
      rw [← P.ancestorAt_succ hle u₀]
      exact hne (Nat.le_succ_of_le hle)
    dsimp only [stepWaitDeleteAt]
    rw [dite_eq_left u₀.isLt]
    cases (we (m + 2) u₀.val).find? (·.1 == zId) with
    | some _ =>
      exact (ite_eq_right hnot).trans
        (stepWaitDeleteAt_eq_of_ne_ancestor we (P.parentNode (m + 1) u₀) _ u hne_p)
    | none =>
      cases we (m + 2) u₀.val with
      | nil => rfl
      | cons _ _ =>
        exact (ite_eq_right hnot).trans
          (stepWaitDeleteAt_eq_of_ne_ancestor we (P.parentNode (m + 1) u₀) _ u hne_p)

private theorem nodeDom_deleteAndGetQuotient_of_lt (st' : P.TreeState)
    {ℓ j : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (zId : Fin (2 ^ P.idBits ℓ)) (h1j : 1 ≤ j) (hj : j ≤ P.depth) (hlt : ℓ < j)
    (v : Fin (P.numNodes j)) :
    (st'.deleteAndGetQuotient scheme ℓ h1 hℓ u zId).1.nodeDom j h1j hj v =
      st'.nodeDom j h1j hj v := by
  have hunt := st'.deleteAndGetQuotient_untouched scheme ℓ h1 hℓ u zId
  exact (TreeSchedule.TreeState.node_congr _ _ h1j hj v
    (fun h => by omega) (fun h2j hjd => hunt.2.1 h2j hjd v fun _ => by omega)
    (fun hd => congrFun (hunt.2.2 (hd ▸ hlt)) _)).1

/-- Overwriting a key preserves `waitEntriesOf`. -/
theorem waitEntriesOf_rawOverwrite (st : P.TreeState) (x : Fin P.paddedUniv)
    (v : Fin P.valBound) :
    waitEntriesOf P (st.rawOverwrite scheme x v) = waitEntriesOf P st := by
  funext ℓ u
  dsimp only [waitEntriesOf]
  split_ifs <;> simp

section WaitWF

variable {st : P.TreeState} {d : P.PaddedDict} {sl : Fin P.paddedUniv → ℕ}
  (hwf : st.WellFormedPadded scheme d sl)
include hwf

local notation "wSt" => waitEntriesOf P st
local notation "Sd" => P.paddedDom d

private theorem waitEntriesOf_not_any_iff_le {m : ℕ} (h2m : 2 ≤ m) (hmd : m ≤ P.depth)
    {x : Fin P.paddedUniv} (hx : x ∈ Sd) :
    (wSt m (st.seeds.nodeAt m hmd x).val).any
        (·.1 == (st.seeds.idAt m (by omega) hmd x).val) = false ↔ m ≤ sl x := by
  have hdom : st.seeds.idAt m (by omega) hmd x ∈
      (st.nodeWait m h2m hmd (st.seeds.nodeAt m hmd x)).dom ↔ sl x < m := by
    rw [hwf.wait_dom_eq m h2m hmd _,
      st.seeds.mem_image_idAt_filter_iff hwf.goodSeeds (by omega) hmd
        (TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hx, rfl⟩)]
  rw [waitEntriesOf, dite_eq_left ⟨h2m, hmd, (st.seeds.nodeAt m hmd x).isLt⟩,
    Bool.eq_false_iff, Ne, ← mem_waitDom_iff_any, hdom, not_lt]

/-- Under `WellFormedPadded`, every leaf domain equals `leafDomOfWaitEntries`. -/
theorem leafDom_eq_of_wellFormedPadded (u : Fin (P.numNodes P.depth)) :
    (st.leaves u).dom = leafDomOfWaitEntries P st.seeds wSt Sd u := by
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  rw [← st.nodeDom_depth h1d le_rfl u, hwf.dom_eq P.depth h1d le_rfl u, leafDomOfWaitEntries]
  ext id
  simp only [Finset.mem_filter, Finset.mem_image, Bool.not_eq_true']
  refine ⟨fun ⟨x, ⟨hx, hsl⟩, hid⟩ => ⟨⟨x, hx, hid⟩,
      let ⟨hx_S, hx_u⟩ := TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx
      hx_u ▸ hid ▸ (waitEntriesOf_not_any_iff_le hwf P.two_le_depth le_rfl hx_S).mpr hsl.ge⟩,
    fun ⟨⟨x, hx, hid⟩, hmf⟩ => ?_⟩
  obtain ⟨hx_S, rfl⟩ := TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx
  have := hwf.storeLvl_bounds x hx_S
  have := (waitEntriesOf_not_any_iff_le hwf P.two_le_depth le_rfl hx_S).mp (hid ▸ hmf)
  exact ⟨x, ⟨hx, by omega⟩, hid⟩

private theorem storeLvl_filter_eq_Icc {x : Fin P.paddedUniv} (hx : x ∈ Sd) :
    ((Finset.Icc 2 P.depth).filter fun m =>
      if hm : 2 ≤ m ∧ m ≤ P.depth then
        !(wSt m (st.seeds.nodeAt m hm.2 x).val).any
          (·.1 == (st.seeds.idAt m (by omega) hm.2 x).val)
      else false) = Finset.Icc 2 (sl x) := by
  have := hwf.storeLvl_bounds x hx
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  split_ifs with hm
  · rw [Bool.not_eq_true', waitEntriesOf_not_any_iff_le hwf hm.1 hm.2 hx]
    omega
  · omega

/-- Under `WellFormedPadded`, `sl x` equals `storeLvlOfWaitEntries` for every `x ∈ Sd`. -/
theorem storeLvl_eq_of_waitEntries {x : Fin P.paddedUniv} (hx : x ∈ Sd) :
    sl x = storeLvlOfWaitEntries P st.seeds wSt x := by
  have := hwf.storeLvl_bounds x hx
  rw [storeLvlOfWaitEntries, storeLvl_filter_eq_Icc hwf hx, Nat.card_Icc]
  omega

/-- Exact `waitEntriesOf` transition for `normalInsertFresh`. -/
theorem waitEntriesOf_normalInsertFresh (x : Fin P.paddedUniv) (v : Fin P.valBound) (hf : x ∉ Sd)
    (hg' : st.seeds.AllGoodSeeds (Insert.insert x Sd)) :
    waitEntriesOf P (st.normalInsertFresh hwf x v hf hg') =
      stepWaitNormalInsert P st.seeds wSt x := by
  funext ℓ u
  dsimp only [waitEntriesOf, stepWaitNormalInsert]
  split_ifs with hc hu
  · rw [show (⟨u, hc.2.2⟩ : Fin (P.numNodes ℓ)) = st.seeds.nodeAt ℓ hc.2.1 x from Fin.ext hu,
      st.nodeWait_normalInsertFresh_self_entries hwf x v hf hg' hc.1 hc.2.1]
    rfl
  · rw [st.nodeWait_normalInsertFresh_of_ne hwf x v hf hg' hc.1 hc.2.1
      fun he => hu (congrArg Fin.val he)]
  · rfl

/-- Exact scheme-independent `waitEntriesOf` transition for `deleteAndGetQuotient`. -/
theorem waitEntriesOf_deleteAndGetQuotient :
    ∀ (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) (z : Fin P.paddedUniv),
      z ∈ st.seeds.activeAt Sd ℓ hℓ u → sl z ≤ ℓ →
      let id := st.seeds.idAt ℓ h1 hℓ z
      waitEntriesOf P (st.deleteAndGetQuotient scheme ℓ h1 hℓ u id).1 =
        stepWaitDeleteAt P wSt ℓ u.val id.val
  | 0, h1, _, _, _, _, _ => absurd h1 (by omega)
  | 1, h1, hℓ, u, z, _, _ => by
    funext ℓ' v'
    simp only [stepWaitDeleteAt, st.deleteAndGetQuotient_one scheme h1 hℓ u, waitEntriesOf]
    split_ifs <;> simp
  | m + 2, h1, hℓ, u, z, hz, hsl => by
    have ⟨h2, hltp⟩ : 2 ≤ m + 2 ∧ m + 1 < P.depth := by omega
    let zId := st.seeds.idAt (m + 2) h1 hℓ z
    let wl := st.nodeWait (m + 2) h2 hℓ u
    dsimp only
    rw [st.deleteAndGetQuotient_succ_succ scheme m h1 hℓ u zId]
    dsimp only [stepWaitDeleteAt]
    rw [dite_eq_left u.isLt, show wSt (m + 2) u.val = wl.entries.map fun p => (p.1.val, p.2.val)
      from dite_eq_left ⟨h2, hℓ, u.isLt⟩, find?_waitListRaw wl zId]
    cases hlk : wl.lookup zId with
    | some zPrev =>
      obtain ⟨hz_sl, hzPrev_eq⟩ := hwf.nodeWait_lookup_some h2 hℓ hz hlk
      have hih := (hzPrev_eq : st.seeds.idAt (m + 1) (by omega) hltp.le z = zPrev) ▸
        waitEntriesOf_deleteAndGetQuotient (m + 1) (by omega) hltp.le (P.parentNode (m + 1) u) z
          (by grind [st.seeds.parentNode_nodeAt hltp z]) (by omega)
      dsimp only at hih
      simp only [Option.map_some, waitEntriesOf_removeWaitAtNode _ h2 hℓ u zId, hih]
      rfl
    | none =>
      rw [Option.map_none]
      by_cases hne : wl.dom.Nonempty
      · rw [dite_eq_left hne]
        cases hent : wl.entries with
        | nil => exact absurd (wl.entries_eq_nil_iff_dom_empty.mp hent) hne.ne_empty
        | cons hd tl =>
          have hpop : wl.pop hne = (hd, wl.remove hd.1) :=
            (wl.pop_eq_head_remove hne).trans (by simp only [wl, hent, List.head_cons])
          have hpe : (st.nodeWait (m + 2) h2 hℓ u).popEntry hne = hd := congrArg Prod.fst hpop
          obtain ⟨y, _, hy_a, _, hy_sl, hy_id, hy_prev⟩ := hwf.nodeWait_pop_spec h2 hℓ u hne
          have hih := (hy_prev.trans (congrArg Prod.snd hpe) :
              st.seeds.idAt (m + 1) (by omega) hltp.le y = hd.2) ▸
            waitEntriesOf_deleteAndGetQuotient (m + 1) (by omega) hltp.le (P.parentNode (m + 1) u) y
              (by grind [st.seeds.parentNode_nodeAt hltp y]) (by omega)
          have hdom := nodeDom_deleteAndGetQuotient_of_lt (scheme := scheme) st (by omega)
            hltp.le (P.parentNode (m + 1) u) hd.2 h1 hℓ (Nat.lt_succ_self _) u
          have hmem {w} (hw : w ∈ st.seeds.activeAt Sd (m + 2) hℓ u) :=
            (hwf.dom_eq (m + 2) h1 hℓ u ▸ st.seeds.mem_image_idAt_filter_iff hwf.goodSeeds h1 hℓ hw)
          rw [List.map_cons, hpe, congrArg Prod.snd hpop,
            waitEntriesOf_replaceAtNode (scheme := scheme) _ h1 h2 hℓ u (wl.remove hd.1) zId hd.1 _
              (hdom.symm ▸ (hmem hz).mpr (le_antisymm hsl (hwf.nodeWait_lookup_none h2 hℓ hz hlk)))
              (hdom.symm ▸ fun hm => Nat.ne_of_lt hy_sl ((hmem hy_a).mp
                ((hy_id.trans (congrArg Prod.fst hpe) : st.seeds.idAt (m + 2) h1 hℓ y = hd.1) ▸
                  Finset.mem_of_mem_erase hm)))]
          funext ℓ' v'
          dsimp only
          split_ifs with hlv
          · obtain ⟨rfl, rfl⟩ := hlv
            simp only [WaitingList.entries_remove,
              stepWaitDeleteAt_eq_of_ne_ancestor _ (P.parentNode (m + 1) u) _ u (fun h => by omega),
              waitEntriesOf, h2, hℓ, u.isLt, and_self, ↓reduceDIte, List.filter_map]
            rfl
          · exact congrFun (congrFun hih ℓ') v'
      · rw [dite_eq_right hne, wl.entries_eq_nil_iff_dom_empty.mpr
          (Finset.not_nonempty_iff_eq_empty.mp hne), List.map_nil]

/-- Exact scheme-independent `waitEntriesOf` transition for `normalDeleteMem`. -/
theorem waitEntriesOf_normalDeleteMem {z : Fin P.paddedUniv} (hz : z ∈ Sd) :
    waitEntriesOf P (st.normalDeleteMem scheme z) = stepWaitDeleteAt P wSt P.depth
      (st.seeds.nodeAt P.depth le_rfl z).val
      (st.seeds.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl z).val := by
  rw [st.normalDeleteMem_eq scheme z]
  exact waitEntriesOf_deleteAndGetQuotient hwf P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl
    (st.seeds.nodeAt P.depth le_rfl z) z
    (TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hz, rfl⟩)
    (hwf.storeLvl_bounds z hz).2

/-- Exact scheme-independent `waitEntriesOf` transition for a prefix deletion at `2 ≤ ℓ₀`
(removing `z`'s waiting entry if present, or popping the head entry otherwise, after recursing at
level `ℓ₀ - 1`), holding even when `sl z > ℓ₀`. -/
theorem waitEntriesOf_deletePrefix_eq {st_post : P.TreeState} {z : Fin P.paddedUniv}
    {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (hsome : ∀ zPrev,
      (st.nodeWait ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z)).lookup
        (st.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ z) = some zPrev →
      st_post =
        (st.deleteAndGetQuotient scheme (ℓ₀ - 1) (by omega) (by omega)
          (st.seeds.nodeAt (ℓ₀ - 1) (by omega) z) zPrev).1.removeWaitAtNode
          ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z) (st.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ z))
    (hnone : (st.nodeWait ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z)).lookup
        (st.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ z) = none →
      ∃ hne : (st.nodeWait ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z)).dom.Nonempty,
        match (st.nodeWait ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z)).pop hne with
        | ((kPop, prevPop), _) =>
          st_post =
            (st.deleteAndGetQuotient scheme (ℓ₀ - 1) (by omega) (by omega)
              (st.seeds.nodeAt (ℓ₀ - 1) (by omega) z) prevPop).1.removeWaitAtNode
              ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z) kPop) :
    waitEntriesOf P st_post =
      stepWaitDeleteAt P wSt ℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z).val
        (st.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ z).val := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ₀ = m + 2 := ⟨ℓ₀ - 2, by omega⟩
  have h1p : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  let u := st.seeds.nodeAt (m + 2) hℓ₀ z
  let zId := st.seeds.idAt (m + 2) (Nat.one_le_of_lt h2₀) hℓ₀ z
  let wl := st.nodeWait (m + 2) h2₀ hℓ₀ u
  have hstep {w} (hw_a : w ∈ st.seeds.activeAt Sd (m + 2) hℓ₀ u) (hw_sl : sl w < m + 2)
      (curId) {prevId} (hprev : st.seeds.idAt (m + 1) h1p (Nat.le_of_succ_le hℓ₀) w = prevId) :
      waitEntriesOf P ((st.deleteAndGetQuotient scheme (m + 1) h1p (Nat.le_of_succ_le hℓ₀)
          (st.seeds.nodeAt (m + 1) (Nat.le_of_succ_le hℓ₀) z) prevId).1.removeWaitAtNode
          (m + 2) h2₀ hℓ₀ u curId) = fun ℓ v =>
        let we' := stepWaitDeleteAt P wSt (m + 1) (P.parentNode (m + 1) u).val prevId.val ℓ v
        if ℓ = m + 2 ∧ v = u.val then we'.filter (·.1 != curId.val) else we' := by
    obtain ⟨hw_S, hwn⟩ := TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hw_a
    have hrec := hprev ▸ waitEntriesOf_deleteAndGetQuotient hwf (m + 1) h1p (Nat.le_of_succ_le hℓ₀)
      (P.parentNode (m + 1) u) w (TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr
        ⟨hw_S, (st.seeds.parentNode_nodeAt hℓ₀ w).symm.trans (congrArg _ hwn)⟩)
      (Nat.le_of_lt_succ hw_sl)
    dsimp only at hrec
    have hpz : st.seeds.nodeAt (m + 1) (Nat.le_of_succ_le hℓ₀) z = P.parentNode (m + 1) u :=
      (st.seeds.parentNode_nodeAt hℓ₀ z).symm
    rw [hpz, waitEntriesOf_removeWaitAtNode _ h2₀ hℓ₀ u curId, hrec]
  dsimp only [stepWaitDeleteAt]
  rw [dite_eq_left u.isLt,
    show wSt (m + 2) u.val = wl.entries.map fun p => (p.1.val, p.2.val) from
      dite_eq_left ⟨h2₀, hℓ₀, u.isLt⟩, find?_waitListRaw wl zId]
  rcases hlk : wl.lookup zId with _ | zPrev
  · obtain ⟨hne, hst_eq⟩ := hnone hlk
    rw [Option.map_none]
    cases hent : wl.entries with
    | nil => exact absurd (wl.entries_eq_nil_iff_dom_empty.mp hent) hne.ne_empty
    | cons hd tl =>
      rcases hd with ⟨kPop, prevPop⟩
      have hpop : (st.nodeWait (m + 2) h2₀ hℓ₀ u).pop hne = ((kPop, prevPop), wl.remove kPop) :=
        (wl.pop_eq_head_remove hne).trans (by simp only [hent, List.head_cons])
      have hspec := hwf.nodeWait_pop_spec h2₀ hℓ₀ (st.seeds.nodeAt (m + 2) hℓ₀ z) hne
      dsimp only [u] at hpop
      rw [hpop] at hst_eq hspec
      dsimp only at hst_eq hspec
      obtain ⟨y, _, hy_a, _, hy_sl, _, hy_prev⟩ := hspec
      rw [List.map_cons, hst_eq]
      exact hstep hy_a hy_sl kPop hy_prev
  · obtain ⟨y, _, hy_a, _, hy_sl, _, hy_prev⟩ :=
      hwf.exists_active_of_waitLookup_some h2₀ hℓ₀ u hlk
    rw [hsome zPrev hlk, Option.map_some]
    exact hstep hy_a hy_sl zId hy_prev

end WaitWF

end WaitTracking

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
