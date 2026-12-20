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
  `waitEntriesOf_deleteAndGetQuotient`, `waitEntriesOf_normalDeleteMem`: scheme-independent
  recovery and update laws for leaf domains and storage levels.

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
    Set.InjOn (prim1OfPaddedKey P) {x : Fin P.paddedUniv | seeds.nodeAt 1 h1d x = u} := by
  intro x1 hx1 x2 hx2 hp
  have hpc : seeds.primCoordAt 1 h1d x1 = seeds.primCoordAt 1 h1d x2 :=
    Prod.ext (hx1.trans hx2.symm) (by grind)
  rw [TreeSchedule.SeedAssignment.primCoordAt_one,
    TreeSchedule.SeedAssignment.primCoordAt_one] at hpc
  exact (P.paddedToPrimZeroEquiv.trans seeds.primZeroToOneEquiv).injective hpc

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
  have hpair : (u, prim1OfPaddedKey P x) = seeds.primCoordAt 1 h1d x :=
    Prod.ext hx.symm (primCoordAt_one_snd_eq seeds h1d x).symm
  change (P.paddedToPrimZeroEquiv.trans seeds.primZeroToOneEquiv).symm
    (u, prim1OfPaddedKey P x) = x
  rw [hpair, TreeSchedule.SeedAssignment.primCoordAt_one]
  exact (P.paddedToPrimZeroEquiv.trans seeds.primZeroToOneEquiv).symm_apply_apply x

/-- `primSetAt` of `A.map (liftPrimOne seeds u)` at `(1, u)` equals `A`. -/
theorem primSetAt_one_map_liftPrimOne (A : Finset (P.PrimId 1)) :
    seeds.primSetAt (A.map (liftPrimOne seeds u)) 1 h1d u = A := by
  have hnode (p : P.PrimId 1) : seeds.nodeAt 1 h1d (liftPrimOne seeds u p) = u :=
    congrArg Prod.fst (primCoordAt_one_liftPrimOne seeds h1d u p)
  have hprim (p : P.PrimId 1) : prim1OfPaddedKey P (liftPrimOne seeds u p) = p := by
    rw [← primCoordAt_one_snd_eq seeds h1d, primCoordAt_one_liftPrimOne]
  have hact :
      seeds.activeAt (A.map (liftPrimOne seeds u)) 1 h1d u = A.map (liftPrimOne seeds u) := by
    ext x; simp only [TreeSchedule.SeedAssignment.mem_activeAt_iff, Finset.mem_map]
    exact ⟨And.left, fun ⟨p, hp, hpx⟩ => ⟨⟨p, hp, hpx⟩, hpx ▸ hnode p⟩⟩
  rw [primSetAt_one_eq_image, hact]
  ext p
  simp only [Finset.mem_image, Finset.mem_map]
  exact ⟨fun ⟨_, ⟨q, hq, hqx⟩, hp⟩ => by rw [← hqx, hprim] at hp; exact hp ▸ hq,
    fun hp => ⟨liftPrimOne seeds u p, ⟨p, hp, rfl⟩, hprim p⟩⟩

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
  dsimp only [prefixRoundLoad, roundSlice]
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [Finset.mem_filter] at h1 h2; omega)]
  congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_union]; grind

private theorem prefixBalanced_at (P : TreeSchedule) {θ : BridgeSeed P}
    {A : Finset (P.PrimId 1)} (hb : PrefixBalanced P θ A) {t : ℕ}
    (ht : t ≤ 2 ^ bridgeStepBits P) :
    #A * t ≤ (prefixRoundLoad P θ A t + P.delta 1 / 4) * 2 ^ bridgeStepBits P ∧
      prefixRoundLoad P θ A t * 2 ^ bridgeStepBits P ≤
        #A * t + (P.delta 1 / 4) * 2 ^ bridgeStepBits P := by
  rcases Nat.eq_zero_or_pos t with rfl | hpos
  · simp [prefixRoundLoad]
  · have hbt := hb ⟨t - 1, by omega⟩
    dsimp only at hbt
    rwa [Nat.sub_add_cancel hpos] at hbt

/-- At round `0`, `curBridgeSet` equals `Ao u`. -/
theorem curBridgeSet_zero : curBridgeSet P θ Ao An u 0 = Ao u := by
  ext p
  simp [curBridgeSet]

/-- At round `2 ^ bridgeStepBits P`, `curBridgeSet` equals `An u`. -/
theorem curBridgeSet_end : curBridgeSet P θ Ao An u (2 ^ bridgeStepBits P) = An u := by
  ext p; have := (bridgeRound P θ p).isLt
  simp only [curBridgeSet, Finset.mem_union, Finset.mem_filter]; grind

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
  dsimp only [curBridgeSet, prefixRoundLoad]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [Finset.mem_filter] at h1 h2; omega)]
  congr 1
  have hsum := Finset.card_filter_add_card_filter_not (s := Ao u)
    (p := fun p => (bridgeRound P θ p).val < t)
  rw [filter_congr (p := fun p => ¬ (bridgeRound P θ p).val < t)
    (q := fun p => t ≤ (bridgeRound P θ p).val) fun _ _ => Nat.not_lt] at hsum
  exact Nat.eq_sub_of_add_eq' hsum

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
  set T := 2 ^ bridgeStepBits P
  set q := P.delta 1 / 4
  set po := prefixRoundLoad P θ (Ao u) t
  set pn := prefixRoundLoad P θ (An u) t
  have hT_pos : 0 < T := Nat.two_pow_pos _
  have hid_t : #(Ao u) * (T - t) + #(Ao u) * t = #(Ao u) * T := by
    rw [← Nat.mul_add, Nat.sub_add_cancel ht]
  have hid_po : (#(Ao u) - po) * T + po * T = #(Ao u) * T := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hpo_le]
  have hlo_sum : P.nLow 1 * T ≤ #(Ao u) * (T - t) + #(An u) * t := by
    calc P.nLow 1 * T = P.nLow 1 * (T - t) + P.nLow 1 * t := by
          rw [← Nat.mul_add, Nat.sub_add_cancel ht]
      _ ≤ #(Ao u) * (T - t) + #(An u) * t :=
          Nat.add_le_add (Nat.mul_le_mul_right _ ho.1) (Nat.mul_le_mul_right _ hn.1)
  have hhi_sum : #(Ao u) * (T - t) + #(An u) * t ≤ P.nHigh 1 * T := by
    calc #(Ao u) * (T - t) + #(An u) * t
        ≤ P.nHigh 1 * (T - t) + P.nHigh 1 * t :=
          Nat.add_le_add (Nat.mul_le_mul_right _ ho.2) (Nat.mul_le_mul_right _ hn.2)
      _ = P.nHigh 1 * T := by rw [← Nat.mul_add, Nat.sub_add_cancel ht]
  have hmul_lo : P.nLow 1 * T ≤ ((#(Ao u) - po) + pn + 2 * q) * T := by
    rw [Nat.add_mul] at hbn_lo
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2]
    omega
  have hmul_hi : ((#(Ao u) - po) + pn) * T ≤ (P.nHigh 1 + 2 * q) * T := by
    rw [Nat.add_mul] at hbo_lo
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2]
    omega
  exact ⟨Nat.le_of_mul_le_mul_right hmul_lo hT_pos, Nat.le_of_mul_le_mul_right hmul_hi hT_pos⟩

private theorem sum_primSetAt_filter_eq (θ : BridgeSeed P) (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (pred : ℕ → Prop) [DecidablePred pred] :
    let h1d := Nat.one_le_of_lt P.two_le_depth
    (∑ v : Fin (P.numNodes 1),
      #((seeds.primSetAt S 1 h1d v).filter fun p => pred (bridgeRound P θ p).val)) =
      #(S.filter fun y => pred (bridgeRound P θ (prim1OfPaddedKey P y)).val) := by
  intro h1d
  have hpart : S.filter (fun y => pred (bridgeRound P θ (prim1OfPaddedKey P y)).val) =
      (Finset.univ : Finset (Fin (P.numNodes 1))).biUnion fun v =>
        (seeds.activeAt S 1 h1d v).filter
          fun y => pred (bridgeRound P θ (prim1OfPaddedKey P y)).val := by
    ext y
    simp [TreeSchedule.SeedAssignment.mem_activeAt_iff]
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [primSetAt_one_eq_image, Finset.filter_image]
    exact Finset.card_image_of_injOn fun x1 hx1 x2 hx2 hp =>
      injOn_prim1OfPaddedKey_nodeAt seeds h1d v (by grind) (by grind) hp
  · exact fun v1 _ v2 _ hne => Finset.disjoint_left.mpr fun y hy1 hy2 => by grind

/-- Total active keys across all level-`1` roots at round `t` never exceed `#(So ∪ S')`. -/
theorem sum_card_curBridgeSet_le (s0 g : P.SeedAssignment) (So S' : Finset (Fin P.paddedUniv))
    (t : ℕ) :
    let h1d := Nat.one_le_of_lt P.two_le_depth
    (∑ v, #(curBridgeSet P θ (s0.primSetAt So 1 h1d) (g.primSetAt S' 1 h1d) v t)) ≤
      #(So ∪ S') := by
  intro h1d
  let Ao := fun v => s0.primSetAt So 1 h1d v
  let An := fun v => g.primSetAt S' 1 h1d v
  have hsum_eq : (∑ v, #(curBridgeSet P θ Ao An v t)) =
      #(So.filter fun y => t ≤ (bridgeRound P θ (prim1OfPaddedKey P y)).val) +
        #(S'.filter fun y => (bridgeRound P θ (prim1OfPaddedKey P y)).val < t) := by
    calc (∑ v, #(curBridgeSet P θ Ao An v t))
        = ∑ v, (#((Ao v).filter fun p => t ≤ (bridgeRound P θ p).val) +
            #((An v).filter fun p => (bridgeRound P θ p).val < t)) :=
          Finset.sum_congr rfl fun v _ => Finset.card_union_of_disjoint
            (Finset.disjoint_left.mpr fun p h1 h2 => by
              simp only [Finset.mem_filter] at h1 h2; omega)
      _ = (∑ v, #((Ao v).filter fun p => t ≤ (bridgeRound P θ p).val)) +
            (∑ v, #((An v).filter fun p => (bridgeRound P θ p).val < t)) :=
          Finset.sum_add_distrib
      _ = _ := by
          rw [sum_primSetAt_filter_eq θ s0 So (fun r => t ≤ r),
            sum_primSetAt_filter_eq θ g S' (fun r => r < t)]
  rw [hsum_eq, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun y h1 h2 => by
    simp only [Finset.mem_filter] at h1 h2; omega)]
  exact Finset.card_le_card fun y hy => by
    simp only [Finset.mem_union, Finset.mem_filter] at hy ⊢; tauto

/-- Global conservation for the `2 * N₁`-bucket root value pool. -/
theorem bridge_two_bucket_pool_conservation (tL ov : Fin (P.numNodes 1) → ℕ)
    (hlo : ∀ v, P.branchFactor 1 * P.nLow 2 ≤ tL v)
    (hsum : ∑ v, (tL v + ov v) ≤ P.cap) :
    (∑ v, ((tL v - P.branchFactor 1 * P.nLow 2) + ov v)) ≤ P.rootValPoolCap := by
  have hsplit : (∑ v, ((tL v - P.branchFactor 1 * P.nLow 2) + ov v)) +
      P.numNodes 2 * P.nLow 2 = ∑ v, (tL v + ov v) := by
    calc (∑ v, ((tL v - P.branchFactor 1 * P.nLow 2) + ov v)) + P.numNodes 2 * P.nLow 2
        = (∑ v, ((tL v - P.branchFactor 1 * P.nLow 2) + ov v)) +
            ∑ _v : Fin (P.numNodes 1), P.branchFactor 1 * P.nLow 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            P.numNodes_succ 1, Nat.mul_assoc]
      _ = ∑ v, (((tL v - P.branchFactor 1 * P.nLow 2) + ov v) +
            P.branchFactor 1 * P.nLow 2) := Finset.sum_add_distrib.symm
      _ = ∑ v, (tL v + ov v) := Finset.sum_congr rfl fun v _ => by have := hlo v; omega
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
  set L := Nat.log 2 n
  set m := L / 8
  have hL_ge : 2560000 ≤ L := log_n_ge_2560000 h
  have hsq : (m - 10) ^ 2 ≤ 2 ^ (m - 10) := Nat.sq_le_two_pow (by omega)
  have hL2_pow : L ^ 2 ≤ 2 ^ m := by
    have h1 : L ^ 2 ≤ 1024 * (m - 10) ^ 2 := by
      have : L ≤ 32 * (m - 10) := by omega
      exact (Nat.pow_le_pow_left this 2).trans_eq (by ring)
    nat_log
  refine Nat.clog_le_of_le_pow (max_le (h.log_univ_le_sq_log.trans hL2_pow) ?_)
  nat_log

private theorem log_univ_ge_2560000 : 2560000 ≤ Nat.log 2 U :=
  (log_n_ge_2560000 h).trans h.log_univ_bounds.1

private theorem canonical_nFloor_one_bounds :
    (Nat.log 2 U) ^ 9 ≤ (cP).nFloor 1 ∧ (cP).nFloor 1 < 2 * (Nat.log 2 U) ^ 9 := by
  set r := redundancyRatio n R
  set k := treeDepth U r
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have h1k : 1 ≤ k := le_trans (by decide : 1 ≤ 2) (two_le_treeDepth U r)
  have ht1_eq : targetSize n U r k 1 = (Nat.log 2 U) ^ 9 := by
    rw [targetSize_eq_levelScale_pow le_rfl]
    dsimp only [levelScale]
    rw [ite_eq_left (lt_of_lt_of_le Nat.one_lt_two (two_le_treeDepth U r))]
    rfl
  rw [canonicalSchedule_nFloor_eq h 1, ← ht1_eq]
  exact targetSize_le_nFloor_and_lt (hT_pos 1 h1k) (hT_le 1 h1k)

private theorem canonical_nHigh_one_le : (cP).nHigh 1 ≤ 3 * (Nat.log 2 U) ^ 9 := by
  have := (canonical_nFloor_one_bounds h).2
  have := canonicalSchedule_two_mul_delta_le_nFloor h (Nat.one_le_of_lt (cP).two_le_depth)
  grind

/-- Lower bound `(Nat.log 2 U) ^ 6 ≤ (canonicalSchedule h).delta 1`. -/
theorem canonical_log_univ_pow_six_le_delta_one :
    (Nat.log 2 U) ^ 6 ≤ (cP).delta 1 := by
  have hnf1_lo := (canonical_nFloor_one_bounds h).1
  rw [canonicalSchedule_nFloor_eq h 1] at hnf1_lo
  rw [canonicalSchedule_delta_eq h 1]
  dsimp only [delta]
  rw [Nat.le_nthRoot_iff (by decide)]
  calc ((Nat.log 2 U) ^ 6) ^ 3 = ((Nat.log 2 U) ^ 9) ^ 2 := by ring
    _ ≤ (nFloor n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1) ^ 2 :=
      Nat.pow_le_pow_left hnf1_lo 2

/-- Tight cubic bounds on `2 ^ bridgeStepBits (cP)` in terms of `(Nat.log 2 U) ^ 3`. -/
theorem canonical_two_pow_bridgeStepBits_bounds :
    256 * (Nat.log 2 U) ^ 3 ≤ 2 ^ bridgeStepBits (cP) ∧
      2 ^ bridgeStepBits (cP) ≤ 2048 * (Nat.log 2 U) ^ 3 := by
  set s1 := Nat.log 2 U
  set cs := Nat.clog 2 (max s1 2)
  have hs1_256 : 2560000 ≤ s1 := log_univ_ge_2560000 h
  have hs_le_pow : s1 ≤ 2 ^ cs := (le_max_left s1 2).trans (Nat.le_pow_clog Nat.one_lt_two _)
  have hpow_le_2s : 2 ^ cs ≤ 2 * s1 := by
    calc 2 ^ cs ≤ 2 * max s1 2 := Nat.pow_clog_le_mul Nat.one_lt_two (by omega)
      _ = 2 * s1 := by rw [max_eq_left (by omega : 2 ≤ s1)]
  have hT_eq : 2 ^ bridgeStepBits (cP) = 256 * (2 ^ cs) ^ 3 := by
    dsimp only [bridgeStepBits, cs, s1]
    rw [canonicalSchedule_univ h, Nat.add_comm _ 8, Nat.pow_add,
      show (2 : ℕ) ^ 8 = 256 by decide, Nat.mul_comm 3 cs, Nat.pow_mul]
  rw [hT_eq]
  refine ⟨Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hs_le_pow 3), ?_⟩
  calc 256 * (2 ^ cs) ^ 3 ≤ 256 * (2 * s1) ^ 3 :=
        Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hpow_le_2s 3)
    _ = 2048 * s1 ^ 3 := by ring

/-- The bridge round bit-width is strictly smaller than `Nat.log 2 n`. -/
theorem canonical_bridgeStepBits_lt_log : bridgeStepBits (cP) < Nat.log 2 n := by
  have hL_ge : 2560000 ≤ Nat.log 2 n := log_n_ge_2560000 h
  have hcs_div := clog_log_univ_le_div_eight h
  dsimp only [bridgeStepBits]
  rw [canonicalSchedule_univ h]
  omega

/-- The bridge round count `2 ^ bridgeStepBits (cP)` is strictly less than `n`. -/
theorem canonical_two_pow_bridgeStepBits_lt_n : 2 ^ bridgeStepBits (cP) < n := by
  have := canonical_bridgeStepBits_lt_log h
  have := h.two_le_n
  nat_log

/-- The bridge round count `2 ^ bridgeStepBits (cP)` is at most `(canonicalSchedule h).delta 1`. -/
theorem canonical_two_pow_bridgeStepBits_le_delta_one :
    2 ^ bridgeStepBits (cP) ≤ (cP).delta 1 := by
  set s1 := Nat.log 2 U
  have hs1_256 : 2560000 ≤ s1 := log_univ_ge_2560000 h
  have hs1_2048 : 2048 ≤ s1 ^ 3 := (by omega : 2048 ≤ s1).trans (Nat.le_self_pow (by decide) s1)
  have hs3 : 2048 * s1 ^ 3 ≤ s1 ^ 6 := by
    calc 2048 * s1 ^ 3 ≤ s1 ^ 3 * s1 ^ 3 := Nat.mul_le_mul_right _ hs1_2048
      _ = s1 ^ 6 := by ring
  exact (canonical_two_pow_bridgeStepBits_bounds h).2.trans
    (hs3.trans (canonical_log_univ_pow_six_le_delta_one h))

/-- Level-1 upper load satisfies `(cP).nHigh 1 < ((cP).delta 1 / 4) * 2 ^ bridgeStepBits (cP)`. -/
theorem canonical_nHigh_one_lt_quarter_delta_mul_steps :
    (cP).nHigh 1 < ((cP).delta 1 / 4) * 2 ^ bridgeStepBits (cP) := by
  have hs1_256 : 2560000 ≤ Nat.log 2 U := log_univ_ge_2560000 h
  have hs6_big : 2560000 ≤ (Nat.log 2 U) ^ 6 :=
    hs1_256.trans (Nat.le_self_pow (by decide) _)
  have hd1_lo := canonical_log_univ_pow_six_le_delta_one h
  have h8q : (Nat.log 2 U) ^ 6 ≤ 8 * ((cP).delta 1 / 4) := by omega
  have hT_lo := (canonical_two_pow_bridgeStepBits_bounds h).1
  have hnh1_le := canonical_nHigh_one_le h
  have hmul : 256 * (Nat.log 2 U) ^ 9 ≤ 8 * (((cP).delta 1 / 4) * 2 ^ bridgeStepBits (cP)) := by
    calc 256 * (Nat.log 2 U) ^ 9 = (Nat.log 2 U) ^ 6 * (256 * (Nat.log 2 U) ^ 3) := by ring
      _ ≤ (8 * ((cP).delta 1 / 4)) * 2 ^ bridgeStepBits (cP) := Nat.mul_le_mul h8q hT_lo
      _ = 8 * (((cP).delta 1 / 4) * 2 ^ bridgeStepBits (cP)) := by ring
  have hs9_pos : 1 ≤ (Nat.log 2 U) ^ 9 := Nat.one_le_pow 9 (Nat.log 2 U) (by omega)
  omega

/-- Structural pool-capacity inequalities for the `2 * N₁`-bucket root value pool. -/
theorem canonical_bridge_pool_params :
    (cP).branchFactor 1 * (cP).nLow 2 + 2 * (cP).delta 1 ≤ (cP).nLow 1 ∧
      2 * (cP).delta 1 ≤ (cP).tableCap 1 := by
  have h1lt : 1 < treeDepth U (redundancyRatio n R) :=
    lt_of_lt_of_le Nat.one_lt_two (two_le_treeDepth U (redundancyRatio n R))
  have hS17 := canonical_cumBranchBits_add_seventeen_le h h1lt
  have hx_ge : 256 ^ 9 ≤ nFloor n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 2 :=
    canonical_nFloor_ge_pow_256 h h1lt
  have h10 : 10 * (cP).delta 1 ≤ (cP).branchFactor 1 * (cP).delta 2 := by
    rw [canonicalSchedule_delta_eq h 1, canonicalSchedule_branchFactor_eq h 1,
      canonicalSchedule_delta_eq h 2]
    exact ten_mul_delta_le_branchFactor_mul_delta_succ hS17
      (le_trans (by decide : 8 ≤ 256 ^ 9) hx_ge)
  have hx_div : (cP).nFloor 2 = (cP).nFloor 1 / (cP).branchFactor 1 := by
    rw [canonicalSchedule_nFloor_eq h 2, canonicalSchedule_nFloor_eq h 1,
      canonicalSchedule_branchFactor_eq h 1]
    exact nFloor_succ_eq_div (Nat.le_trans (Nat.le_add_right _ 17) hS17)
  have hBx_le : (cP).branchFactor 1 * (cP).nFloor 2 ≤ (cP).nFloor 1 :=
    hx_div ▸ Nat.mul_div_le ((cP).nFloor 1) ((cP).branchFactor 1)
  have hd2_le_x : (cP).delta 2 ≤ (cP).nFloor 2 :=
    ((cP).delta_lt_nFloor 2 (by decide) (by rw [canonicalSchedule_depth]; exact h1lt)).le
  have hmul_sub : (cP).branchFactor 1 * ((cP).nFloor 2 - (cP).delta 2) =
      (cP).branchFactor 1 * (cP).nFloor 2 - (cP).branchFactor 1 * (cP).delta 2 := Nat.mul_sub ..
  have h6d := canonicalSchedule_six_mul_delta_le_nFloor h (Nat.one_le_of_lt (cP).two_le_depth)
  have hBd2_le : (cP).branchFactor 1 * (cP).delta 2 ≤ (cP).branchFactor 1 * (cP).nFloor 2 :=
    Nat.mul_le_mul_left _ hd2_le_x
  grind

/-- The root slab size of `canonicalSchedule h` is at least `64`. -/
theorem canonical_rootSlabSize_ge_64 : 64 ≤ (cP).rootSlabSize := by
  have hL_256 : 2560000 ≤ Nat.log 2 n := log_n_ge_2560000 h
  have hlog_ge8 : 8 ≤ Nat.clog 2 ((cP).cap + 2) := by
    rw [canonicalSchedule_cap h]
    have hn256 : 256 ≤ n + 2 := by
      have hle_n : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by
        have := h.two_le_n
        omega)
      calc 256 = 2 ^ 8 := by decide
        _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right Nat.two_pos (by omega)
        _ ≤ n := hle_n
        _ ≤ n + 2 := Nat.le_add_right _ _
    calc 8 = Nat.clog 2 (2 ^ 8) := by decide
      _ ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
  dsimp only [TreeSchedule.rootSlabSize]
  calc 64 = 8 ^ 2 := by decide
    _ ≤ (Nat.clog 2 ((cP).cap + 2)) ^ 2 := Nat.pow_le_pow_left hlog_ge8 2

/-- Under `PrefixBalanced`, each round slice has strictly fewer than `3 * (delta 1 / 4)` keys. -/
theorem card_roundSlice_lt_delta {θ : BridgeSeed (cP)} {A : Finset ((cP).PrimId 1)}
    (hb : PrefixBalanced (cP) θ A) (hhi : #A ≤ (cP).nHigh 1)
    {r : ℕ} (hr : r < 2 ^ bridgeStepBits (cP)) :
    #(roundSlice (cP) θ A r) < 3 * ((cP).delta 1 / 4) := by
  have hA_lt : #A < ((cP).delta 1 / 4) * 2 ^ bridgeStepBits (cP) :=
    hhi.trans_lt (canonical_nHigh_one_lt_quarter_delta_mul_steps h)
  obtain ⟨hb0_lo, _⟩ := prefixBalanced_at (cP) hb hr.le
  obtain ⟨_, hb1_hi⟩ := prefixBalanced_at (cP) hb (Nat.succ_le_of_lt hr)
  have hsucc := prefixRoundLoad_succ (cP) θ A r
  set T := 2 ^ bridgeStepBits (cP)
  set q := (cP).delta 1 / 4
  have hmul : #(roundSlice (cP) θ A r) * T < (3 * q) * T := by
    rw [hsucc, Nat.add_mul, Nat.mul_succ] at hb1_hi
    rw [Nat.add_mul] at hb0_lo
    rw [Nat.mul_assoc 3]
    omega
  exact Nat.lt_of_mul_lt_mul_right hmul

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
  have hsdiff_eq : #(curBridgeSet (cP) θ Ao An u r \ roundSlice (cP) θ (Ao u) r) =
      (#(Ao u) - prefixRoundLoad (cP) θ (Ao u) (r + 1)) + prefixRoundLoad (cP) θ (An u) r := by
    have hsub_in : roundSlice (cP) θ (Ao u) r ⊆ curBridgeSet (cP) θ Ao An u r := fun p hp => by
      simp only [curBridgeSet, roundSlice, Finset.mem_union, Finset.mem_filter] at hp ⊢
      exact Or.inl ⟨hp.1, hp.2.ge⟩
    have hpo_le : prefixRoundLoad (cP) θ (Ao u) (r + 1) ≤ #(Ao u) := Finset.card_filter_le _ _
    rw [prefixRoundLoad_succ] at hpo_le
    rw [Finset.card_sdiff_of_subset hsub_in, card_curBridgeSet_eq,
      Nat.sub_add_comm (Nat.le_sub_of_add_le' hpo_le), Nat.sub_sub, ← prefixRoundLoad_succ]
  rw [hsdiff_eq]
  obtain ⟨_, hbo_hi⟩ := prefixBalanced_at (cP) hbo (Nat.succ_le_of_lt hr)
  dsimp only [Nat.succ_eq_add_one] at hbo_hi
  obtain ⟨hbn_lo, _⟩ := prefixBalanced_at (cP) hbn hr.le
  have hpo_le : prefixRoundLoad (cP) θ (Ao u) (r + 1) ≤ #(Ao u) :=
    Finset.card_filter_le _ _
  have hnh_lt_qT := canonical_nHigh_one_lt_quarter_delta_mul_steps h
  set T := 2 ^ bridgeStepBits (cP)
  set q := (cP).delta 1 / 4
  set po1 := prefixRoundLoad (cP) θ (Ao u) (r + 1)
  set pn := prefixRoundLoad (cP) θ (An u) r
  have hT_pos : 0 < T := Nat.two_pow_pos _
  have hlow_lt_qT : (cP).nLow 1 < q * T :=
    ((cP).nLow_le_nHigh 1).trans_lt hnh_lt_qT
  set M := min #(Ao u) (q * T)
  have hM_lo : (cP).nLow 1 ≤ M := le_min ho hlow_lt_qT.le
  have hM_hi : M ≤ q * T := min_le_right _ _
  have hM_Ao : M ≤ #(Ao u) := min_le_left _ _
  have hid_po : (#(Ao u) - po1) * T + po1 * T = #(Ao u) * T := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hpo_le]
  have hAo_split : #(Ao u) * T = #(Ao u) * (T - (r + 1)) + #(Ao u) * (r + 1) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.succ_le_of_lt hr)]
  have hM_step : M * (T - (r + 1)) ≤ #(Ao u) * (T - (r + 1)) := Nat.mul_le_mul_right _ hM_Ao
  have hM_expand : M * (T - (r + 1)) + M = M * (T - r) := by
    rw [← Nat.mul_add_one, show T - (r + 1) + 1 = T - r by omega]
  have hn_low_part : (cP).nLow 1 * (T - r) ≤ M * (T - r) := Nat.mul_le_mul_right _ hM_lo
  have hAn_part : (cP).nLow 1 * r ≤ #(An u) * r := Nat.mul_le_mul_right _ hn
  have hn_full : (cP).nLow 1 * T = (cP).nLow 1 * (T - r) + (cP).nLow 1 * r := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hr.le]
  have hmul_lo : (cP).nLow 1 * T ≤ ((#(Ao u) - po1) + pn + 3 * q) * T := by
    rw [Nat.add_mul] at hbn_lo
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 3]
    omega
  have hlo := Nat.le_of_mul_le_mul_right hmul_lo hT_pos
  omega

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
  set t1 := t.val + 1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    dsimp only [T]
    positivity
  have hsum_exp : ∑ p ∈ A, (𝔼 y : Fin T, g_ind p y) = (#A : ℝ) * (t1 : ℝ) / (T : ℝ) := by
    have hexp : ∀ p : (cP).PrimId 1, (𝔼 y : Fin T, g_ind p y) = (t1 : ℝ) / (T : ℝ) := fun _ =>
      bridgeInd_expect_eq t
    simp only [hexp, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  have hsum_g : ∑ p ∈ A, (g_ind p (bridgeRound (cP) θ p) - 𝔼 y : Fin T, g_ind p y) =
      (prefixRoundLoad (cP) θ A t1 : ℝ) - (#A : ℝ) * (t1 : ℝ) / (T : ℝ) := by
    rw [Finset.sum_sub_distrib, hsum_exp]
    congr 1
    dsimp only [g_ind, prefixRoundLoad]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsum_g] at hθ ⊢
  by_contra hlt
  push Not at hlt
  obtain ⟨h1, h2⟩ := abs_lt.mp hlt
  refine hθ ⟨?_, ?_⟩
  · have hr : (#A : ℝ) * (t1 : ℝ) ≤ ((prefixRoundLoad (cP) θ A t1 : ℝ) + (q : ℝ)) * (T : ℝ) := by
      have := (div_lt_iff₀ hT_pos).mp (by linarith :
        (#A : ℝ) * (t1 : ℝ) / (T : ℝ) < (prefixRoundLoad (cP) θ A t1 : ℝ) + (q : ℝ))
      linarith
    exact_mod_cast hr
  · have hr : (prefixRoundLoad (cP) θ A t1 : ℝ) * (T : ℝ) ≤
        (#A : ℝ) * (t1 : ℝ) + (q : ℝ) * (T : ℝ) := by
      have := (lt_div_iff₀ hT_pos).mp (by linarith :
        (prefixRoundLoad (cP) θ A t1 : ℝ) - (q : ℝ) < (#A : ℝ) * (t1 : ℝ) / (T : ℝ))
      linarith
    exact_mod_cast hr

private theorem prefixBalanced_m0_bounds :
    let s1 := Nat.log 2 U
    let q := (cP).delta 1 / 4
    let m0 := FeistelPerm.childRouterHalfInd ((cP).nHigh 0)
    1 ≤ m0 ∧ 1 ≤ q ∧ m0 ≤ 4 * s1 ∧ s1 ^ 6 ≤ 8 * q ∧ 2560000 ≤ s1 := by
  intro s1 q m0
  have hs1_256 : 2560000 ≤ Nat.log 2 U := log_univ_ge_2560000 h
  have hs6_big : 2560000 ≤ (Nat.log 2 U) ^ 6 := hs1_256.trans (Nat.le_self_pow (by decide) _)
  have hd1_lo := canonical_log_univ_pow_six_le_delta_one h
  have h8q : (Nat.log 2 U) ^ 6 ≤ 8 * q := by
    dsimp only [q]
    omega
  have hq1 : 1 ≤ q := by
    dsimp only [q]
    omega
  have hm0_le : m0 ≤ 4 * s1 := by
    have hm_n := canonicalSchedule_childRouterHalfInd_nHigh_zero_le h
    have hL := h.log_univ_bounds.1
    dsimp only [m0]
    omega
  have hm1 : 1 ≤ m0 := by
    dsimp only [m0]
    rw [FeistelPerm.childRouterHalfInd_eq]
    omega
  exact ⟨hm1, hq1, hm0_le, h8q, hs1_256⟩

private theorem prefixBalanced_ratio_le (A : Finset ((cP).PrimId 1)) (hhi : #A ≤ (cP).nHigh 1)
    (t : Fin (2 ^ bridgeStepBits (cP))) :
    let T := 2 ^ bridgeStepBits (cP)
    let q := (cP).delta 1 / 4
    let m0 := FeistelPerm.childRouterHalfInd ((cP).nHigh 0)
    let g_ind : (cP).PrimId 1 → Fin T → ℝ := fun _ y => if y.val < t.val + 1 then 1 else 0
    1 ≤ m0 ∧ 1 ≤ q ∧
      (m0 : ℝ) ^ 2 * max (∑ p ∈ A, 𝔼 y : Fin T, g_ind p y) 1 / (q : ℝ) ^ 2 ≤ (1 : ℝ) / 2 := by
  intro T q m0 g_ind
  have hnh1_le := canonical_nHigh_one_le h
  obtain ⟨hm1, hq1, hm0_le, h8q, hs1_256⟩ := prefixBalanced_m0_bounds h
  set s1 := Nat.log 2 U
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    dsimp only [T]
    positivity
  have ha_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hexp_eq : ∑ p ∈ A, (𝔼 y : Fin T, g_ind p y) =
      (#A : ℝ) * ((t.val + 1 : ℕ) : ℝ) / (T : ℝ) := by
    have hexp : ∀ p : (cP).PrimId 1, (𝔼 y : Fin T, g_ind p y) =
        ((t.val + 1 : ℕ) : ℝ) / (T : ℝ) := fun _ => bridgeInd_expect_eq t
    simp only [hexp, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  have hmax_le : max (∑ p ∈ A, 𝔼 y : Fin T, g_ind p y) 1 ≤ (3 * s1 ^ 9 : ℝ) := by
    rw [hexp_eq, mul_div_assoc]
    have ht1_r : ((t.val + 1 : ℕ) : ℝ) / (T : ℝ) ≤ 1 :=
      (div_le_one hT_pos).mpr (by exact_mod_cast t.isLt)
    have hA_3 : (#A : ℝ) ≤ (3 * s1 ^ 9 : ℝ) := by exact_mod_cast hhi.trans hnh1_le
    have h1_nat : 1 ≤ 3 * s1 ^ 9 := Nat.mul_pos (by decide) (Nat.one_le_pow 9 s1 (by omega))
    exact max_le ((mul_le_of_le_one_right (Nat.cast_nonneg _) ht1_r).trans hA_3)
      (by exact_mod_cast h1_nat)
  have h96_nat : 2 * ((4 * s1) ^ 2 * (3 * s1 ^ 9)) ≤ q ^ 2 := by
    have h96_eq : 2 * ((4 * s1) ^ 2 * (3 * s1 ^ 9)) = 96 * s1 ^ 11 := by ring
    have h64 : 64 * (96 * s1 ^ 11) ≤ 64 * q ^ 2 := by
      calc 64 * (96 * s1 ^ 11) = 6144 * s1 ^ 11 := by ring
        _ ≤ s1 * s1 ^ 11 := Nat.mul_le_mul_right _ (by omega)
        _ = (s1 ^ 6) ^ 2 := by ring
        _ ≤ (8 * q) ^ 2 := Nat.pow_le_pow_left h8q 2
        _ = 64 * q ^ 2 := by ring
    omega
  refine ⟨hm1, hq1, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos ha_pos)]
  have hm_r : (m0 : ℝ) ^ 2 ≤ ((4 * s1 : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm0_le) 2
  have hmax_nn : 0 ≤ max (∑ p ∈ A, 𝔼 y : Fin T, g_ind p y) 1 :=
    le_trans zero_le_one (le_max_right _ _)
  have hmul_hm := mul_le_mul hm_r hmax_le hmax_nn (by positivity)
  have h96_r : (2 : ℝ) * (((4 * s1 : ℕ) : ℝ) ^ 2 * (3 * s1 ^ 9 : ℝ)) ≤ (q : ℝ) ^ 2 := by
    exact_mod_cast h96_nat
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
  have ha_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hg_icc : ∀ p ∈ A, ∀ y : Fin T, g_ind p y ∈ Set.Icc 0 1 := by
    intro _ _ y
    dsimp only [g_ind]
    split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have htail :=
    (isKWiseIndependentHash_bridgeRound (cP)).dens_filter_le_abs_sum_sub_expect_of_Icc
      hm1 A g_ind hg_icc ha_pos
  have hle : (dens {θ : BridgeSeed (cP) |
      ¬ (#A * (t.val + 1) ≤ (prefixRoundLoad (cP) θ A (t.val + 1) + q) * T ∧
          prefixRoundLoad (cP) θ A (t.val + 1) * T ≤ #A * (t.val + 1) + q * T)} : ℝ) ≤
      (dens {θ : BridgeSeed (cP) |
        (q : ℝ) ≤ |∑ p ∈ A, (g_ind p (bridgeRound (cP) θ p) - 𝔼 y : Fin T, g_ind p y)|} : ℝ) :=
    NNRat.cast_le.mpr (dens_le_dens (prefixBalanced_bad_subset h A t))
  exact hle.trans (htail.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat m0) (by positivity)))

open scoped Classical in
private theorem dens_not_prefixBalanced_le (A : Finset ((cP).PrimId 1)) (hhi : #A ≤ (cP).nHigh 1) :
    let T : ℕ := 2 ^ bridgeStepBits (cP)
    let m0 := FeistelPerm.childRouterHalfInd ((cP).nHigh 0)
    (dens {θ : BridgeSeed (cP) | ¬ PrefixBalanced (cP) θ A} : ℝ) ≤
      (T : ℝ) * (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0 := by
  intro T m0
  let q := (cP).delta 1 / 4
  have hcard : #{θ : BridgeSeed (cP) | ¬ PrefixBalanced (cP) θ A} ≤
      ∑ t : Fin T, #{θ : BridgeSeed (cP) |
        ¬ (#A * (t.val + 1) ≤ (prefixRoundLoad (cP) θ A (t.val + 1) + q) * T ∧
            prefixRoundLoad (cP) θ A (t.val + 1) * T ≤ #A * (t.val + 1) + q * T)} := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun θ _ => ?_
    split_ifs with hθ
    · exact Nat.zero_le _
    · obtain ⟨t, ht⟩ := not_forall.mp hθ
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
      rw [ite_eq_left (show ¬ (#A * (t.val + 1) ≤ (prefixRoundLoad (cP) θ A (t.val + 1) + q) * T ∧
        prefixRoundLoad (cP) θ A (t.val + 1) * T ≤ #A * (t.val + 1) + q * T) from ht)]
  refine le_trans ?_ ((Finset.sum_le_sum fun t _ =>
    dens_not_prefixBalanced_step_le h A hhi t).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]))
  simp only [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simpa only [Nat.cast_sum] using Nat.cast_le (α := ℝ).mpr hcard

private theorem bridgeSeed_union_prod_le :
    let T : ℕ := 2 ^ bridgeStepBits (cP)
    let m0 := FeistelPerm.childRouterHalfInd ((cP).nHigh 0)
    ((cP).numNodes 1 : ℝ) * (2 * (T : ℝ) * (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0) ≤ 1 / 2 := by
  intro T m0
  have hbsb_lt_L := canonical_bridgeStepBits_lt_log h
  set L := Nat.log 2 n
  have hL_256 : 2560000 ≤ L := log_n_ge_2560000 h
  have hN1_le : (cP).numNodes 1 ≤ 2 * 2 ^ L := by
    have hle : (cP).numNodes 1 ≤ n :=
      ((cP).numNodes_le_cap (Nat.one_le_of_lt (cP).two_le_depth)).trans_eq
        (canonicalSchedule_cap h)
    nat_log
  have hT_le : T ≤ 2 ^ L := by nat_log
  have hm0_bounds : 3 * L + 4 ≤ m0 ∧ m0 ≤ 2 ^ L := by
    have hm_hi := canonicalSchedule_childRouterHalfInd_nHigh_zero_le h
    have hnh0 : (cP).nHigh 0 = n := by
      dsimp only [TreeSchedule.nHigh]
      rw [ite_eq_left rfl, canonicalSchedule_cap h]
    have hm_eq : m0 = 3 * Nat.clog 2 (max n 2) + 4 := by
      dsimp only [m0]
      rw [hnh0, FeistelPerm.childRouterHalfInd_eq]
    have hL_cl : L ≤ Nat.clog 2 (max n 2) := by
      have : n ≤ max n 2 := le_max_left n 2
      nat_log
    have h4L_pow : 4 * L ≤ 2 ^ L :=
      (Nat.mul_le_mul_right L (by omega : 4 ≤ L)).trans
        ((sq L).symm ▸ Nat.sq_le_two_pow (by omega))
    exact ⟨by omega, by omega⟩
  obtain ⟨hm0_lo, hm0_hi⟩ := hm0_bounds
  have hprod_nat : 4 * (cP).numNodes 1 * T * m0 ≤ 2 ^ m0 := by nat_log
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m0 := by positivity
  have heq : ((cP).numNodes 1 : ℝ) * (2 * (T : ℝ) * (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0) =
      (2 * ((cP).numNodes 1 : ℝ) * (T : ℝ) * (m0 : ℝ)) / (2 : ℝ) ^ m0 := by
    rw [one_div_pow]
    ring
  rw [heq, div_le_div_iff₀ h2pos (by norm_num)]
  have hprod_r : (4 : ℝ) * ((cP).numNodes 1 : ℝ) * (T : ℝ) * (m0 : ℝ) ≤ (2 : ℝ) ^ m0 := by
    exact_mod_cast hprod_nat
  linarith

open scoped Classical in
/-- At most half of all `BridgeSeed (cP)` fail `IsGoodBridgeSeed`. -/
theorem dens_not_isGoodBridgeSeed_le
    (Ao An : Fin ((cP).numNodes 1) → Finset ((cP).PrimId 1))
    (ho : ∀ u, #(Ao u) ≤ (cP).nHigh 1) (hn : ∀ u, #(An u) ≤ (cP).nHigh 1) :
    (dens {θ : BridgeSeed (cP) | ¬ IsGoodBridgeSeed (cP) θ Ao An} : ℝ) ≤ 1 / 2 := by
  set T := 2 ^ bridgeStepBits (cP)
  set m0 := FeistelPerm.childRouterHalfInd ((cP).nHigh 0)
  have hcard : #{θ : BridgeSeed (cP) | ¬ IsGoodBridgeSeed (cP) θ Ao An} ≤
      ∑ u : Fin ((cP).numNodes 1),
        (#{θ : BridgeSeed (cP) | ¬ PrefixBalanced (cP) θ (Ao u)} +
          #{θ : BridgeSeed (cP) | ¬ PrefixBalanced (cP) θ (An u)}) := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun θ _ => ?_
    split_ifs with hθ
    · exact Nat.zero_le _
    · obtain ⟨u, hu⟩ := not_forall.mp hθ
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))
      rcases not_and_or.mp hu with h1 | h2
      · rw [ite_eq_left h1]
        exact Nat.le_add_right _ _
      · rw [ite_eq_left h2]
        exact Nat.le_add_left _ _
  refine le_trans ?_ ((Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    (add_le_add (dens_not_prefixBalanced_le h (Ao u) (ho u))
      (dens_not_prefixBalanced_le h (An u) (hn u))).trans_eq
      (show _ = 2 * (T : ℝ) * (m0 : ℝ) * ((1 : ℝ) / 2) ^ m0 by dsimp only [T, m0]; ring)).trans ?_)
  · simp only [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast,
      ← add_div, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    simpa only [Nat.cast_sum, Nat.cast_add] using Nat.cast_le (α := ℝ).mpr hcard
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact bridgeSeed_union_prod_le h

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
    ext θ; simp, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
      (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')) (Or.inl (ENNReal.natCast_ne_top _)),
    one_div, ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)]
  have hle' : (Fintype.card (BridgeSeed (cP)) : ℝ≥0∞) ≤
      ((2 * #(goodBridgeSeeds (cP) Ao An) : ℕ) : ℝ≥0∞) := by exact_mod_cast hle
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hle'

end BridgeSets

section ReducedLvl1

open scoped Classical in
/-- Level-`1` node-seed failure density is at most `3 / (nFloor 1) ^ 2` on
`[nLow 1 - 2 * delta 1, nHigh 1]`. -/
theorem dens_not_isGoodNodeSeed_lvl1_reduced_le (S : Finset ((cP).PrimId 1))
    (hlo : (cP).nLow 1 - 2 * (cP).delta 1 ≤ #S) (hhi : #S ≤ (cP).nHigh 1) :
    (dens {g : (cP).NodeSeed 1 | ¬ (cP).IsGoodNodeSeed 1 g S} : ℝ) ≤
      3 / ((cP).nFloor 1 : ℝ) ^ 2 := by
  have hcr := canonicalSchedule_concentrationReady h
  have h1lt : 1 < (cP).depth := lt_of_lt_of_le Nat.one_lt_two (cP).two_le_depth
  have h6d := canonicalSchedule_six_mul_delta_le_nFloor h h1lt.le
  exact (cP).dens_not_isGoodNodeSeed_of_sub_le hcr le_rfl h1lt.le S hlo hhi (by grind)
    (fun _ => canonicalSchedule_conc_bound_sub h le_rfl h1lt)
    (fun _ m b hm_lo hm_hi hb_lo hb_hi =>
      canonicalSchedule_window_contained_sub h le_rfl h1lt m b hm_lo hm_hi hb_lo hb_hi)

open scoped Classical in
/-- At least half of all `NodeSeed 1` seeds satisfy `IsGoodNodeSeed 1 · S` on the reduced window. -/
theorem card_le_two_mul_card_isGoodNodeSeed_lvl1_reduced (S : Finset ((cP).PrimId 1))
    (hlo : (cP).nLow 1 - 2 * (cP).delta 1 ≤ #S) (hhi : #S ≤ (cP).nHigh 1) :
    Fintype.card ((cP).NodeSeed 1) ≤ 2 * #{g : (cP).NodeSeed 1 | (cP).IsGoodNodeSeed 1 g S} := by
  have hdens := dens_not_isGoodNodeSeed_lvl1_reduced_le h S hlo hhi
  have hn6 := (canonicalSchedule_concentrationReady h).six_le_nFloor 1
    (Nat.one_le_of_lt (cP).two_le_depth)
  have hdens_half : (dens {g : (cP).NodeSeed 1 | ¬ (cP).IsGoodNodeSeed 1 g S} : ℝ) ≤ 1 / 2 := by
    have hsq : (6 : ℝ) ≤ ((cP).nFloor 1 : ℝ) ^ 2 := by
      have : 6 ≤ ((cP).nFloor 1) ^ 2 :=
        (sq ((cP).nFloor 1)).symm ▸ hn6.trans (Nat.le_mul_of_pos_right _ (by omega))
      exact_mod_cast this
    refine hdens.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact Fintype.card_le_two_mul_card_filter_of_dens_not_le_half
    (fun g : (cP).NodeSeed 1 => (cP).IsGoodNodeSeed 1 g S)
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
    by_cases he : hd.1 = k
    · subst he; simp
    · simp [beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr (mt Fin.ext he), ih]

private theorem waitEntriesOf_removeWaitAtNode (st' : P.TreeState)
    {L : ℕ} (h2L : 2 ≤ L) (hL : L ≤ P.depth) (u : Fin (P.numNodes L))
    (k : Fin (2 ^ P.idBits L)) :
    waitEntriesOf P (st'.removeWaitAtNode L h2L hL u k) = fun ℓ v =>
      if ℓ = L ∧ v = u.val then (waitEntriesOf P st' ℓ v).filter (·.1 != k.val)
      else waitEntriesOf P st' ℓ v := by
  funext ℓ v; dsimp only [waitEntriesOf]
  split_ifs with hc hlv hlv
  · obtain ⟨rfl, rfl⟩ := hlv
    rw [st'.nodeWait_removeWaitAtNode_same h2L hL u k, WaitingList.entries_remove, List.filter_map]
    rfl
  · rw [st'.nodeWait_removeWaitAtNode_other h2L hL u k hc.1 hc.2.1 ⟨v, hc.2.2⟩ fun he hfin => by
      subst he; exact hlv ⟨rfl, congrArg Fin.val hfin⟩]
  · rfl
  · rfl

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
  funext ℓ' v'; dsimp only [waitEntriesOf]
  split_ifs with hc hlv hlv
  · obtain ⟨rfl, rfl⟩ := hlv
    rw [st'.nodeWait_replaceAtNode_same scheme h1L h2L hL u wl' old new v_new hold hnew]
  · rw [st'.nodeWait_replaceAtNode_other scheme h2L hL u wl' old new v_new hc.1 hc.2.1
      ⟨v', hc.2.2⟩ fun he hfin => by subst he; exact hlv ⟨rfl, congrArg Fin.val hfin⟩]
  · obtain ⟨rfl, rfl⟩ := hlv; exact absurd ⟨h2L, hL, u.isLt⟩ hc
  · rfl

private theorem stepWaitDeleteAt_higher (we' : WaitEntries) :
    ∀ (ℓ u zId j v : ℕ), ℓ < j → stepWaitDeleteAt P we' ℓ u zId j v = we' j v
  | 0, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _ => rfl
  | m + 2, u, zId, j, v, hlt => by
    dsimp only [stepWaitDeleteAt]
    split_ifs with hu
    · cases (we' (m + 2) u).find? (·.1 == zId) with
      | some p =>
        dsimp only; rw [ite_eq_right (by omega : ¬(j = m + 2 ∧ v = u))]
        exact stepWaitDeleteAt_higher we' (m + 1) _ _ j v (by omega)
      | none =>
        cases we' (m + 2) u with
        | nil => rfl
        | cons hd tl =>
          dsimp only; rw [ite_eq_right (by omega : ¬(j = m + 2 ∧ v = u))]
          exact stepWaitDeleteAt_higher we' (m + 1) _ _ j v (by omega)
    · rfl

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
  funext ℓ u; dsimp only [waitEntriesOf]; split_ifs <;> simp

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
  have hwe_m : wSt m (st.seeds.nodeAt m hmd x).val =
      (st.nodeWait m h2m hmd (st.seeds.nodeAt m hmd x)).entries.map
        fun p => (p.1.val, p.2.val) :=
    dite_eq_left ⟨h2m, hmd, (st.seeds.nodeAt m hmd x).isLt⟩
  have hdom : st.seeds.idAt m (by omega) hmd x ∈
      (st.nodeWait m h2m hmd (st.seeds.nodeAt m hmd x)).dom ↔ sl x < m := by
    rw [hwf.wait_dom_eq m h2m hmd _,
      st.seeds.mem_image_idAt_filter_iff hwf.goodSeeds (by omega) hmd
        (TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hx, rfl⟩)]
  rw [hwe_m, Bool.eq_false_iff, Ne, ← mem_waitDom_iff_any, hdom, not_lt]

/-- Under `WellFormedPadded`, every leaf domain equals `leafDomOfWaitEntries`. -/
theorem leafDom_eq_of_wellFormedPadded (u : Fin (P.numNodes P.depth)) :
    (st.leaves u).dom = leafDomOfWaitEntries P st.seeds wSt Sd u := by
  have h2d : 2 ≤ P.depth := P.two_le_depth
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt h2d
  rw [← st.nodeDom_depth h1d le_rfl u, hwf.dom_eq P.depth h1d le_rfl u]
  dsimp only [leafDomOfWaitEntries]
  ext id
  simp only [Finset.mem_filter, Finset.mem_image, Bool.not_eq_true']
  refine ⟨fun ⟨x, ⟨hx_a, hx_sl⟩, hid⟩ => ?_, fun ⟨⟨x, hx_a, hid⟩, hmf⟩ => ?_⟩
  · obtain ⟨hx_S, rfl⟩ := TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx_a
    exact ⟨⟨x, hx_a, hid⟩, hid ▸ (waitEntriesOf_not_any_iff_le hwf h2d le_rfl hx_S).mpr (by omega)⟩
  · obtain ⟨hx_S, rfl⟩ := TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx_a
    have := hwf.storeLvl_bounds x hx_S
    have := (waitEntriesOf_not_any_iff_le hwf h2d le_rfl hx_S).mp (hid ▸ hmf)
    exact ⟨x, ⟨hx_a, by omega⟩, hid⟩

private theorem storeLvl_filter_eq_Icc {x : Fin P.paddedUniv} (hx : x ∈ Sd) :
    ((Finset.Icc 2 P.depth).filter fun m =>
      if hm : 2 ≤ m ∧ m ≤ P.depth then
        !(wSt m (st.seeds.nodeAt m hm.2 x).val).any
          (·.1 == (st.seeds.idAt m (by omega) hm.2 x).val)
      else false) = Finset.Icc 2 (sl x) := by
  have hbd := hwf.storeLvl_bounds x hx
  ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨hm, hcond⟩ => ?_, fun ⟨h2m, hmsl⟩ => ⟨⟨h2m, hmsl.trans hbd.2⟩, ?_⟩⟩
  · rw [dite_eq_left hm, Bool.not_eq_true'] at hcond
    exact ⟨hm.1, (waitEntriesOf_not_any_iff_le hwf hm.1 hm.2 hx).mp hcond⟩
  · rw [dite_eq_left ⟨h2m, hmsl.trans hbd.2⟩, Bool.not_eq_true']
    exact (waitEntriesOf_not_any_iff_le hwf h2m (hmsl.trans hbd.2) hx).mpr hmsl

/-- Under `WellFormedPadded`, `sl x` equals `storeLvlOfWaitEntries` for every `x ∈ Sd`. -/
theorem storeLvl_eq_of_waitEntries {x : Fin P.paddedUniv} (hx : x ∈ Sd) :
    sl x = storeLvlOfWaitEntries P st.seeds wSt x := by
  have hbd := hwf.storeLvl_bounds x hx
  dsimp only [storeLvlOfWaitEntries]
  rw [storeLvl_filter_eq_Icc hwf hx, Nat.card_Icc]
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
      st.nodeWait_normalInsertFresh_self_entries hwf x v hf hg' hc.1 hc.2.1]; rfl
  · rw [st.nodeWait_normalInsertFresh_of_ne hwf x v hf hg' hc.1 hc.2.1
      fun he => hu (congrArg Fin.val he)]
  · rfl

private theorem delete_none_pop_facts {m : ℕ} (h1 : 1 ≤ m + 2) (h2 : 2 ≤ m + 2)
    (h1p : 1 ≤ m + 1) (hltp : m + 1 < P.depth) (hℓ : m + 2 ≤ P.depth)
    (u : Fin (P.numNodes (m + 2))) (z : Fin P.paddedUniv)
    (hz : z ∈ st.seeds.activeAt Sd (m + 2) hℓ u) (hsl : sl z ≤ m + 2)
    (hlk : (st.nodeWait (m + 2) h2 hℓ u).lookup (st.seeds.idAt (m + 2) h1 hℓ z) = none)
    (hne : (st.nodeWait (m + 2) h2 hℓ u).dom.Nonempty)
    {hd : Fin (2 ^ P.idBits (m + 2)) × Fin (2 ^ P.idBits (m + 1))}
    {tl : List (Fin (2 ^ P.idBits (m + 2)) × Fin (2 ^ P.idBits (m + 1)))}
    (hent : (st.nodeWait (m + 2) h2 hℓ u).entries = hd :: tl) :
    let wl := st.nodeWait (m + 2) h2 hℓ u
    let zId := st.seeds.idAt (m + 2) h1 hℓ z
    wl.pop hne = (hd, wl.remove hd.1) ∧
    (∃ y ∈ st.seeds.activeAt Sd (m + 1) hltp.le (P.parentNode (m + 1) u),
      sl y ≤ m + 1 ∧ hd.2 = st.seeds.idAt (m + 1) h1p hltp.le y) ∧
    zId ∈ st.nodeDom (m + 2) h1 hℓ u ∧
    hd.1 ∉ (st.nodeDom (m + 2) h1 hℓ u).erase zId := by
  let wl := st.nodeWait (m + 2) h2 hℓ u
  let zId := st.seeds.idAt (m + 2) h1 hℓ z
  have hpop_eq : wl.pop hne = (hd, wl.remove hd.1) := by
    rw [wl.pop_eq_head_remove hne]; simp only [wl, hent, List.head_cons]
  obtain ⟨y, _, hy_a, _, hy_sl, hy_id, hy_prev⟩ := hwf.nodeWait_pop_spec h2 hℓ u hne
  change _ = (wl.pop hne).1.1 at hy_id
  change st.seeds.idAt (m + 1) h1p hltp.le y = (wl.pop hne).1.2 at hy_prev
  rw [congrArg Prod.fst hpop_eq] at hy_id hy_prev
  have hz_eq_lvl : sl z = m + 2 := le_antisymm hsl (hwf.nodeWait_lookup_none h2 hℓ hz hlk)
  refine ⟨hpop_eq, ⟨y, by have := st.seeds.parentNode_nodeAt hltp y; grind, by omega, hy_prev.symm⟩,
    ?_, ?_⟩
  · rw [hwf.dom_eq (m + 2) h1 hℓ u, st.seeds.mem_image_idAt_filter_iff hwf.goodSeeds h1 hℓ hz]
    exact hz_eq_lvl
  · intro hm
    have hm' := Finset.mem_of_mem_erase hm
    rw [hwf.dom_eq (m + 2) h1 hℓ u, ← hy_id,
      st.seeds.mem_image_idAt_filter_iff hwf.goodSeeds h1 hℓ hy_a] at hm'
    omega

private theorem waitEntriesOf_delete_none_cons {m : ℕ} (h1 : 1 ≤ m + 2) (hℓ : m + 2 ≤ P.depth)
    (u : Fin (P.numNodes (m + 2))) (z : Fin P.paddedUniv)
    (hz : z ∈ st.seeds.activeAt Sd (m + 2) hℓ u) (hsl : sl z ≤ m + 2)
    {hd : Fin (2 ^ P.idBits (m + 2)) × Fin (2 ^ P.idBits (m + 1))}
    {tl : List (Fin (2 ^ P.idBits (m + 2)) × Fin (2 ^ P.idBits (m + 1)))}
    (hlk : (st.nodeWait (m + 2) (by omega) hℓ u).lookup (st.seeds.idAt (m + 2) h1 hℓ z) = none)
    (hne : (st.nodeWait (m + 2) (by omega) hℓ u).dom.Nonempty)
    (hent : (st.nodeWait (m + 2) (by omega) hℓ u).entries = hd :: tl)
    (hrec : ∀ y ∈ st.seeds.activeAt Sd (m + 1) (by omega) (P.parentNode (m + 1) u),
      sl y ≤ m + 1 →
      waitEntriesOf P (st.deleteAndGetQuotient scheme (m + 1) (by omega) (by omega)
        (P.parentNode (m + 1) u) (st.seeds.idAt (m + 1) (by omega) (by omega) y)).1 =
      stepWaitDeleteAt P wSt (m + 1) (P.parentNode (m + 1) u).val
        (st.seeds.idAt (m + 1) (by omega) (by omega) y).val)
    (qv : Fin (P.quotUniv (m + 2)) × Fin P.valBound) :
    let h2 : 2 ≤ m + 2 := by omega
    let h1p : 1 ≤ m + 1 := by omega
    let hltp : m + 1 < P.depth := by omega
    let zId := st.seeds.idAt (m + 2) h1 hℓ z
    let wl := st.nodeWait (m + 2) h2 hℓ u
    waitEntriesOf P ((st.deleteAndGetQuotient scheme (m + 1) h1p hltp.le
      (P.parentNode (m + 1) u) (wl.pop hne).1.2).1.replaceAtNode scheme (m + 2) h2 hℓ u
      (wl.pop hne).2 zId (wl.pop hne).1.1 qv) =
    fun ℓ' v' =>
      if ℓ' = m + 2 ∧ v' = u.val then
        (stepWaitDeleteAt P wSt (m + 1) (P.parentNode (m + 1) u).val hd.2.val ℓ' v').filter
          (·.1 != hd.1.val)
      else stepWaitDeleteAt P wSt (m + 1) (P.parentNode (m + 1) u).val hd.2.val ℓ' v' := by
  intro h2 h1p hltp zId wl
  obtain ⟨hpop_eq, ⟨y, hy_prev_a, hy_sl, hy_prev_id⟩, hold0, hnew0⟩ :=
    delete_none_pop_facts hwf h1 h2 h1p hltp hℓ u z hz hsl hlk hne hent
  have hih := hrec y hy_prev_a hy_sl
  rw [← hy_prev_id] at hih
  have hdom_pres := nodeDom_deleteAndGetQuotient_of_lt (scheme := scheme) st h1p hltp.le
    (P.parentNode (m + 1) u) hd.2 h1 hℓ (Nat.lt_succ_self _) u
  have hwe_u : wSt (m + 2) u.val = wl.entries.map fun p => (p.1.val, p.2.val) :=
    dite_eq_left ⟨h2, hℓ, u.isLt⟩
  rw [congrArg Prod.fst hpop_eq, congrArg Prod.snd hpop_eq,
    waitEntriesOf_replaceAtNode (scheme := scheme) _ h1 h2 hℓ u (wl.remove hd.1) zId hd.1 qv
      (hdom_pres.symm ▸ hold0) (hdom_pres.symm ▸ hnew0)]
  funext ℓ' v'; dsimp only
  split_ifs with hlv
  · obtain ⟨rfl, rfl⟩ := hlv
    rw [WaitingList.entries_remove,
      stepWaitDeleteAt_higher _ (m + 1) _ _ (m + 2) u.val (by omega), hwe_u, List.filter_map]; rfl
  · exact congrFun (congrFun hih ℓ') v'

/-- Exact scheme-independent `waitEntriesOf` transition for `deleteAndGetQuotient`. -/
theorem waitEntriesOf_deleteAndGetQuotient (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) (z : Fin P.paddedUniv)
    (hz : z ∈ st.seeds.activeAt Sd ℓ hℓ u) (hsl : sl z ≤ ℓ) :
    let id := st.seeds.idAt ℓ h1 hℓ z
    waitEntriesOf P (st.deleteAndGetQuotient scheme ℓ h1 hℓ u id).1 =
      stepWaitDeleteAt P wSt ℓ u.val id.val := by
  induction ℓ generalizing z with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      dsimp only [stepWaitDeleteAt]
      rw [st.deleteAndGetQuotient_one scheme h1 hℓ u]
      funext ℓ' v'; dsimp only [waitEntriesOf]; split_ifs <;> simp
    | succ m =>
      have h2 : 2 ≤ m + 2 := by omega
      have h1p : 1 ≤ m + 1 := by omega
      have hltp : m + 1 < P.depth := by omega
      let zId := st.seeds.idAt (m + 2) h1 hℓ z
      let wl := st.nodeWait (m + 2) h2 hℓ u
      have hwe_u : wSt (m + 2) u.val = wl.entries.map fun p => (p.1.val, p.2.val) :=
        dite_eq_left ⟨h2, hℓ, u.isLt⟩
      dsimp only
      rw [st.deleteAndGetQuotient_succ_succ scheme m h1 hℓ u zId]
      dsimp only [stepWaitDeleteAt]
      rw [dite_eq_left u.isLt, hwe_u, find?_waitListRaw wl zId]
      cases hlk : wl.lookup zId with
      | some zPrev =>
        obtain ⟨hz_sl, hzPrev_eq⟩ := hwf.nodeWait_lookup_some h2 hℓ hz hlk
        change st.seeds.idAt (m + 1) h1p hltp.le z = zPrev at hzPrev_eq
        dsimp only [Option.map_some]
        rw [← hzPrev_eq, waitEntriesOf_removeWaitAtNode _ h2 hℓ u zId,
          ih h1p hltp.le (P.parentNode (m + 1) u) z
            (by have := st.seeds.parentNode_nodeAt hltp z; grind) (by omega)]
      | none =>
        dsimp only [Option.map_none]
        by_cases hne : wl.dom.Nonempty
        · rw [dite_eq_left hne]
          have hne_e : wl.entries ≠ [] := mt wl.entries_eq_nil_iff_dom_empty.mp hne.ne_empty
          cases hent : wl.entries with
          | nil => exact absurd hent hne_e
          | cons hd tl =>
            rw [List.map_cons]
            exact waitEntriesOf_delete_none_cons hwf h1 hℓ u z hz hsl hlk hne hent
              (fun y hy_a hy_sl => ih h1p hltp.le (P.parentNode (m + 1) u) y hy_a hy_sl) _
        · rw [dite_eq_right hne,
            wl.entries_eq_nil_iff_dom_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)]
          rfl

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

end WaitWF

end WaitTracking

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
