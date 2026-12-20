/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Schedule
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pre-Forest Bitstream Prefix Validity, Slack, and Universe-Fit Bounds

Builds on `CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Schedule`
to certify the shared minimap layout descriptors and prove `O(R)` redundancy slack and
unconditional universe fit `< U` for the pre-forest bitstream prefix
`forestBitOffOf (canonicalSchedule h)` across `ValidRegime` toward `#5349`
([LiLiangYuZhou2024, Section 5]).

1. **Leaf minimap table widths and validity**: proves `canonical_minimap_widths_le` together
   with `canonicalMinimapEnv_valid`, `canonicalMinimapReplaceLayout_valid`, and
   `canonicalMinimapBaseSubEnv_valid` (`MinimapEnv.Valid`, `MinimapReplaceLayout.Valid`, and
   `MinimapBaseSubEnv.Valid` at `X = leafX P` whenever `U ≤ 2 ^ w`).
2. **Prefix and workspace `O(n / r)` slack**: proves `descBaseOff_slack_le`
   (`descBaseOffOf P * r ≤ 2 * n`) and `workRegion_slack_le`
   (`(forestBitOffOf P - workTmpHdrOffOf P) * r ≤ 10 * n`), verifying that the minimap tables,
   path stack, subtree radix/bridge workspace, and root-rehash workspace all use `O(n / r)` bits.
3. **Combined pre-forest slack and fit**: proves `forestBitOff_slack_and_lt`, splitting off
   `P.numNodes P.depth * (leafSubBitsOf P + leafSpillHdrBitsOf P)` from `forestBitOffOf P`,
   bounding the remainder by `1500000 * R`, and proving `forestBitOffOf P < U`. In particular, the
   intentional double/triple allocation for `3 ≤ P.depth` (primary + alternate + `sub3` level-`3+`
   hash seeds alongside `levelWaitSliceBits`, and `metaRegion` + `sub3` inner metadata) fits
   within `O(R)`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.canonical_minimap_widths_le`,
  `canonicalMinimapEnv_valid`, `canonicalMinimapReplaceLayout_valid`,
  `canonicalMinimapBaseSubEnv_valid`: leaf minimap width bounds and `Minimap*.Valid` certificates.
* `descBaseOff_slack_le`, `workRegion_slack_le`: `O(n / r)` slack bounds for the minimap/scheme
  prefix and the global-rehash workspace.
* `forestBitOff_slack_and_lt`: pre-forest bitstream prefix `O(R)` slack (minus leaf headers)
  and strict fit `forestBitOffOf (canonicalSchedule h) < U`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.Probability
open Finset
open scoped BigOperators

private theorem validRegime_param_mul_le_log {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    2560000 * (max q_min 1 + p_max + 4) ≤ Nat.log 2 n :=
  (Nat.mul_le_mul_left 2560000 (Nat.le_self_pow (by decide : 4 ≠ 0) _)).trans h.poly_le_log

private theorem sixty_mul_s_add_le {s : ℕ} (hs : 30 ≤ s) :
    60 * (s + 1) + 40 ≤ 2 ^ (s - 18) := by
  have hlt : s - 30 < 2 ^ (s - 30) := Nat.lt_two_pow_self
  have hmul : 60 * (s + 1) + 40 ≤ 2 ^ 12 * 2 ^ (s - 30) := by omega
  nat_log

private theorem exp_half_le_half_log {L s : ℕ} (hs_ge : 30 ≤ s) (hs_pow : 2 ^ (10 * s) ≤ L) :
    60 * (s + 1) * 2 ^ (9 * s + 10) ≤ L / 2 := by
  have hpow_sum : 2 ^ (s - 18) * 2 ^ (9 * s + 10) ≤ L / 2 := by nat_log
  exact (Nat.mul_le_mul_right _ ((by omega : 60 * (s + 1) ≤ 60 * (s + 1) + 40).trans
    (sixty_mul_s_add_le hs_ge))).trans hpow_sum

private theorem canonical_descFieldBits_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    descFieldBits (canonicalSchedule h) ≤ 2 * (p_max + 2) * Nat.log 2 n := by
  have hU_pad : (canonicalSchedule h).univ ≤ (canonicalSchedule h).paddedUniv := by
    have hp := (canonicalSchedule h).univ_le_padded
    dsimp only [TreeSchedule.paddedUniv, TreeSchedule.branchFactor] at hp ⊢
    omega
  exact (Nat.clog_mono_right 2 hU_pad).trans
    (Nat.clog_le_of_le_pow (paddedUniv_le_two_pow_mul_log h))

/-! ## Section 1: Leaf Minimap Widths and `Minimap*.Valid` Certificates -/

/-- Shared bit-width bounds on the leaf `Minimap` lookup, transition, relocation, spillover, and
Fisher–Yates scheme tables (`s = Nat.log 2 (Nat.log 2 n) / 10`). -/
theorem canonical_minimap_widths_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let s := Nat.log 2 (Nat.log 2 n) / 10
    leafU P ≤ 2 ^ (36 * s + 44) ∧
    leafSpillRadix P ≤ 2 * leafN P ∧
    leafHdrBits P ≤ (45 * s + 55) * leafN P + 1 ∧
    leafSubBitsOf P ≤ (36 * s + 44) * leafN P + 1 ∧
    leafSpillHdrBitsOf P ≤ (9 * s + 11) * leafN P + 1 ∧
    leafSlotBits P ≤ 9 * s + 13 ∧
    leafSubEntryBitsOf P ≤ 18 * s + 22 ∧
    schemeElemBitsOf P ≤ 36 * s + 45 := by
  intro P s
  obtain ⟨-, hnf_s, hid_k⟩ := canonical_leaf_scale_bounds h
  change P.nFloor P.depth ≤ 2 ^ (9 * s + 10) at hnf_s
  change P.idBits P.depth ≤ 36 * s + 44 at hid_k
  have hn_leaf_le : leafN P ≤ 2 ^ (9 * s + 10) :=
    (P.nLow_le (Nat.one_le_of_lt P.two_le_depth) le_rfl).1.trans hnf_s
  have hn_leaf_pos : 1 ≤ leafN P := P.nLow_pos le_rfl
  have hn_leaf_U : leafN P ≤ leafU P :=
    (P.nLow_le (Nat.one_le_of_lt P.two_le_depth) le_rfl).2
  have hu_le : leafU P ≤ 2 ^ (36 * s + 44) := Nat.pow_le_pow_right Nat.two_pos hid_k
  have hcu_le : leafChooseUn P ≤ 2 ^ ((36 * s + 44) * leafN P) :=
    ((leafU P).choose_le_pow (leafN P)).trans
      ((Nat.pow_le_pow_left hu_le _).trans_eq (Nat.pow_mul 2 _ _).symm)
  have hsp_le : leafSpillRadix P ≤ 2 * leafN P := by
    have hqt := Minimap.queryTableSize_le (U' := leafU P) (n' := leafN P) (X := leafX P)
      hn_leaf_pos
    dsimp only [Minimap.headerUniv] at hqt
    have hpos : 0 < leafU P * (leafU P).choose (leafN P) :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.choose_pos hn_leaf_U)
    rw [← Nat.mul_assoc] at hqt
    dsimp only [leafSpillRadix]
    exact (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hn_leaf_pos)).mp
      (Nat.le_of_mul_le_mul_left hqt hpos)
  have h2n_p : leafSpillRadix P ≤ 2 ^ (9 * s + 11) :=
    (hsp_le.trans (Nat.mul_le_mul_left 2 hn_leaf_le)).trans_eq (pow_succ' 2 _).symm
  have hhdrB_le : leafHdrBits P ≤ (45 * s + 55) * leafN P + 1 := by
    dsimp only [leafHdrBits, Minimap.headerBits, Minimap.headerUniv]
    refine max_le (by omega) (Nat.clog_le_of_le_pow ?_)
    calc (leafU P).choose (leafN P) * (leafSpillRadix P) ^ (leafN P)
        ≤ 2 ^ ((36 * s + 44) * leafN P) * (2 ^ (9 * s + 11)) ^ (leafN P) :=
          Nat.mul_le_mul hcu_le (Nat.pow_le_pow_left h2n_p _)
      _ = 2 ^ ((45 * s + 55) * leafN P) := by
          rw [← Nat.pow_mul, ← Nat.pow_add]
          congr 1
          ring
      _ ≤ 2 ^ ((45 * s + 55) * leafN P + 1) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hsubB_le : leafSubBitsOf P ≤ (36 * s + 44) * leafN P + 1 :=
    (Nat.clog_succ_le 2 _).trans (Nat.add_le_add_right (Nat.clog_le_of_le_pow hcu_le) 1)
  have hspB_le : leafSpillHdrBitsOf P ≤ (9 * s + 11) * leafN P + 1 := by
    dsimp only [leafSpillHdrBitsOf]
    refine max_le (by omega) ((Nat.clog_le_of_le_pow ?_).trans (Nat.le_succ _))
    exact (Nat.pow_le_pow_left h2n_p _).trans_eq (Nat.pow_mul 2 _ _).symm
  have hslB_le : leafSlotBits P ≤ 9 * s + 13 := by
    dsimp only [leafSlotBits]
    nat_log
  have hseB_le : leafSubEntryBitsOf P ≤ 18 * s + 22 := by
    dsimp only [leafSubEntryBitsOf]
    refine max_le (by omega) (Nat.clog_le_of_le_pow ?_)
    have h2 : leafN P * leafN P ≤ (2 ^ (9 * s + 10)) ^ 2 :=
      (Nat.mul_le_mul hn_leaf_le hn_leaf_le).trans_eq (sq _).symm
    nat_log
  have hschEl_le : schemeElemBitsOf P ≤ 36 * s + 45 := by
    dsimp only [schemeElemBitsOf]
    omega
  exact ⟨hu_le, hsp_le, hhdrB_le, hsubB_le, hspB_le, hslB_le, hseB_le, hschEl_le⟩

private theorem canonical_minimap_widths_le_w {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    let P := canonicalSchedule h
    leafHdrBits P ≤ w ∧ leafSubBitsOf P ≤ w ∧ 3 * leafSlotBits P ≤ w ∧
      leafSubEntryBitsOf P ≤ w ∧ P.idBits P.depth + 1 ≤ w := by
  intro P
  set L := Nat.log 2 n
  set t := Nat.log 2 L
  set s := t / 10
  have hn2 := h.two_le_n
  have ht_ge : 300 ≤ t := h.three_hundred_le_log_log
  have ht_pow : 2 ^ t ≤ L :=
    Nat.pow_log_le_self 2 (Nat.lt_of_lt_of_le (by decide) h.four_le_log).ne'
  have hL_lt_w : L < w := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    ((Nat.pow_log_le_self 2 (by omega)).trans_lt
      ((by omega : n < 2 * n).trans_le (h.two_mul_n_le_univ.trans hU)))
  obtain ⟨-, (hnf_s : P.nFloor P.depth ≤ 2 ^ (9 * s + 10)), -⟩ := canonical_leaf_scale_bounds h
  obtain ⟨-, _, (hhdrB_le : leafHdrBits P ≤ (45 * s + 55) * leafN P + 1),
    (hsubB_le : leafSubBitsOf P ≤ (36 * s + 44) * leafN P + 1), _,
    (hslB_le : leafSlotBits P ≤ 9 * s + 13),
    (hseB_le : leafSubEntryBitsOf P ≤ 18 * s + 22),
    (hschEl_le : P.idBits P.depth + 1 ≤ 36 * s + 45)⟩ := canonical_minimap_widths_le h
  have hn_leaf_le : leafN P ≤ 2 ^ (9 * s + 10) :=
    (P.nLow_le (Nat.one_le_of_lt P.two_le_depth) le_rfl).1.trans hnf_s
  have hexp : 60 * (s + 1) * 2 ^ (9 * s + 10) ≤ L / 2 :=
    exp_half_le_half_log (by omega) (by nat_log)
  have h1_9s : 1 ≤ 2 ^ (9 * s + 10) := Nat.two_pow_pos _
  have hB : ∀ {a c : ℕ}, a ≤ c * leafN P + 1 → c + 1 ≤ 60 * (s + 1) → a ≤ w := by
    intro a c ha hc
    calc a ≤ c * 2 ^ (9 * s + 10) + 2 ^ (9 * s + 10) :=
          ha.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hn_leaf_le) h1_9s)
      _ = (c + 1) * 2 ^ (9 * s + 10) := (Nat.succ_mul c _).symm
      _ ≤ 60 * (s + 1) * 2 ^ (9 * s + 10) := Nat.mul_le_mul_right _ hc
      _ ≤ w := hexp.trans (by omega)
  have hL : ∀ {a : ℕ}, a ≤ 60 * (s + 1) → a ≤ w := fun {a} ha =>
    (ha.trans (Nat.le_mul_of_pos_right _ h1_9s)).trans (hexp.trans (by omega))
  exact ⟨hB hhdrB_le (by omega), hB hsubB_le (by omega), hL (by omega),
    hL (by omega), hL (by omega)⟩

/-- `canonicalMinimapEnv (canonicalSchedule h) w streamBase` satisfies `MinimapEnv.Valid` at
`leafX (canonicalSchedule h)` whenever `U ≤ 2 ^ w`. -/
theorem canonicalMinimapEnv_valid {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (streamBase : ℕ) :
    MinimapEnv.Valid (canonicalMinimapEnv (canonicalSchedule h) w streamBase)
      (leafX (canonicalSchedule h)) := by
  let P := canonicalSchedule h
  obtain ⟨hhdr_w, -, -, hse_w, -⟩ := canonical_minimap_widths_le_w h hU
  exact
    { nLeaf_pos := P.nLow_pos le_rfl
      nLeaf_le_uLeaf := (P.nLow_le (Nat.one_le_of_lt P.two_le_depth) le_rfl).2
      spillRadix_eq := rfl
      spillRadix_pos :=
        Spillover.spillUniv_pos (Nat.mul_pos (P.quotUniv_pos P.depth) P.val_pos) _
      hdrUniv_le_pow :=
        (Nat.le_pow_clog Nat.one_lt_two _).trans
          (Nat.pow_le_pow_right Nat.two_pos (le_max_right _ _))
      hdrBits_le_w := hhdr_w
      subEntryBits_le_w := hse_w
      subTabOff_eq := rfl }

/-- `canonicalMinimapReplaceLayout (canonicalSchedule h)` satisfies `MinimapReplaceLayout.Valid`
over `canonicalMinimapEnv (canonicalSchedule h) w streamBase` whenever `U ≤ 2 ^ w`. -/
theorem canonicalMinimapReplaceLayout_valid {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (streamBase : ℕ) :
    MinimapReplaceLayout.Valid (canonicalMinimapEnv (canonicalSchedule h) w streamBase)
      (canonicalMinimapReplaceLayout (canonicalSchedule h)) := by
  obtain ⟨-, hsub_w, h3sl_w, -, -⟩ := canonical_minimap_widths_le_w h hU
  exact
    { two_nLeaf_lt_slotBits := by
        have hle := Nat.le_pow_clog Nat.one_lt_two (2 * leafN (canonicalSchedule h) + 2)
        dsimp only [canonicalMinimapEnv, canonicalMinimapReplaceLayout, leafSlotBits]
        omega
      subBits_le_w := hsub_w
      three_slotBits_le_w := h3sl_w
      transSubOff_eq := rfl
      transMetaOff_eq := rfl
      relocOff_eq := rfl }

private theorem descBaseOff_exp_half_and_10M {L s : ℕ} (hs_ge : 30 ≤ s)
    (hs_pow : 2 ^ (10 * s) ≤ L) :
    10 * (2 ^ ((36 * s + 44) * 2 ^ (9 * s + 10)) * (2 * 2 ^ (36 * s + 46)) *
      (2 * 2 ^ (36 * s + 46)) * (2 * 2 ^ (36 * s + 46)) * 2 ^ (10 * s + 20)) ≤
      2 ^ (L / 2) := by
  have hexp := exp_half_le_half_log hs_ge hs_pow
  have h1024 : 1024 ≤ 2 ^ (9 * s + 10) :=
    (by decide : 1024 ≤ 2 ^ 10).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hpow_add : 118 * s + 165 ≤ (24 * s + 16) * 2 ^ (9 * s + 10) :=
    (by omega : 118 * s + 165 ≤ (24 * s + 16) * 1024).trans (Nat.mul_le_mul_left _ h1024)
  have hsum : 4 + ((36 * s + 44) * 2 ^ (9 * s + 10) + (36 * s + 47) +
      (36 * s + 47) + (36 * s + 47) + (10 * s + 20)) ≤ L / 2 := by
    have h1 : (36 * s + 44) * 2 ^ (9 * s + 10) + (24 * s + 16) * 2 ^ (9 * s + 10) =
        60 * (s + 1) * 2 ^ (9 * s + 10) := by ring
    omega
  have h2_1 : (2 : ℕ) * 2 ^ (36 * s + 46) = 2 ^ (36 * s + 47) := (pow_succ' 2 _).symm
  rw [h2_1]
  exact (Nat.mul_le_mul_right _ (by decide : 10 ≤ 2 ^ 4)).trans (by nat_log)

private theorem descBaseOff_terms_le_ten_mul
    {base u nL cu hdrB subB slB seB idB Bcu B1 B2 : ℕ}
    (h1Bcu : 1 ≤ Bcu) (h1B1 : 1 ≤ B1) (h1B2 : 1 ≤ B2)
    (hcu : cu ≤ Bcu) (hu : u ≤ B1) (hnL : nL ≤ B1)
    (hhdr : hdrB ≤ B2) (hsub : subB ≤ B2) (hid : idB + 1 ≤ B2)
    (hse : seB ≤ B2) (h3sl : 3 * slB ≤ B2) (h2sl : 2 + 2 * slB ≤ B2) :
    ((((((((((base + u * ((u + nL) * (idB + 1))) + (nL + 1) * hdrB) + cu * u * seB) +
        cu * nL * u * subB) + cu * nL * u * (3 * slB)) +
        cu * nL * u * (2 * nL) * (2 + 2 * slB)) + (u + 1) * (nL + 1) * subB) +
        cu * nL * idB) + (u + nL)) + nL * slB) - base ≤
      10 * (Bcu * (2 * B1) * (2 * B1) * (2 * B1) * B2) := by
  let M := Bcu * (2 * B1) * (2 * B1) * (2 * B1) * B2
  have h1_2B1 : 1 ≤ 2 * B1 := by omega
  have hu2 : u ≤ 2 * B1 := by omega
  have hn2 : nL ≤ 2 * B1 := by omega
  have hm : ∀ {a b c d e}, a ≤ Bcu → b ≤ 2 * B1 → c ≤ 2 * B1 → d ≤ 2 * B1 → e ≤ B2 →
      a * b * c * d * e ≤ M := fun ha hb hc hd he =>
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd) he
  have ht1 : u * ((u + nL) * (idB + 1)) ≤ M :=
    Eq.trans_le (by ring) (hm h1Bcu hu2 (by omega : u + nL ≤ 2 * B1) h1_2B1 hid)
  have ht2 : (nL + 1) * hdrB ≤ M :=
    Eq.trans_le (by ring) (hm h1Bcu (by omega : nL + 1 ≤ 2 * B1) h1_2B1 h1_2B1 hhdr)
  have ht3 : cu * u * seB ≤ M := Eq.trans_le (by ring) (hm hcu hu2 h1_2B1 h1_2B1 hse)
  have ht4 : cu * nL * u * subB ≤ M := Eq.trans_le (by ring) (hm hcu hn2 hu2 h1_2B1 hsub)
  have ht5 : cu * nL * u * (3 * slB) ≤ M := Eq.trans_le (by ring) (hm hcu hn2 hu2 h1_2B1 h3sl)
  have ht6 : cu * nL * u * (2 * nL) * (2 + 2 * slB) ≤ M :=
    hm hcu hn2 hu2 (by omega : 2 * nL ≤ 2 * B1) h2sl
  have ht7 : (u + 1) * (nL + 1) * subB ≤ M := Eq.trans_le (by ring)
    (hm h1Bcu (by omega : u + 1 ≤ 2 * B1) (by omega : nL + 1 ≤ 2 * B1) h1_2B1 hsub)
  have ht8 : cu * nL * idB ≤ M :=
    Eq.trans_le (by ring) (hm hcu hn2 h1_2B1 h1_2B1 (by omega : idB ≤ B2))
  have ht9 : u + nL ≤ M := (by omega : u + nL ≤ 2 * B1).trans
    (Eq.trans_le (by ring) (hm h1Bcu le_rfl h1_2B1 h1_2B1 h1B2))
  have ht10 : nL * slB ≤ M :=
    Eq.trans_le (by ring) (hm h1Bcu hn2 h1_2B1 h1_2B1 (by omega : slB ≤ B2))
  omega

private theorem descBaseOff_sub_le_two_pow_half {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    descBaseOffOf P - (sentCountBitsOf P + 1) ≤ 2 ^ (Nat.log 2 n / 2) := by
  intro P
  set L := Nat.log 2 n
  set s := Nat.log 2 L / 10
  have ht_ge : 300 ≤ Nat.log 2 L := h.three_hundred_le_log_log
  obtain ⟨-, (hnf_s : P.nFloor P.depth ≤ 2 ^ (9 * s + 10)), -⟩ := canonical_leaf_scale_bounds h
  obtain ⟨(hu_le : leafU P ≤ 2 ^ (36 * s + 44)), -, (hhdrB_le : leafHdrBits P ≤ (45 * s + 55) *
      leafN P + 1), (hsubB_le : leafSubBitsOf P ≤ (36 * s + 44) * leafN P + 1), -, (hslB_le :
      leafSlotBits P ≤ 9 * s + 13), (hseB_le : leafSubEntryBitsOf P ≤ 18 * s + 22), (hschEl_le :
      P.idBits P.depth + 1 ≤ 36 * s + 45)⟩ := canonical_minimap_widths_le h
  have hn_leaf_le : leafN P ≤ 2 ^ (9 * s + 10) :=
    (P.nLow_le (Nat.one_le_of_lt P.two_le_depth) le_rfl).1.trans hnf_s
  have hcu_pow : (leafU P).choose (leafN P) ≤ 2 ^ ((36 * s + 44) * 2 ^ (9 * s + 10)) :=
    ((leafU P).choose_le_pow _).trans (((Nat.pow_le_pow_left hu_le _).trans_eq (Nat.pow_mul 2 _
      _).symm).trans (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_left _ hn_leaf_le)))
  have h10M := descBaseOff_exp_half_and_10M (by omega : 30 ≤ s) ((Nat.pow_le_pow_right Nat.two_pos
    (by omega : 10 * s ≤ Nat.log 2 L)).trans
    (Nat.pow_log_le_self 2 (Nat.lt_of_lt_of_le (by decide) h.four_le_log).ne'))
  have hp10 : 60 * s + 100 ≤ 2 ^ (s + 10) := (sixty_mul_s_add_le (by omega)).trans
    (Nat.pow_le_pow_right Nat.two_pos (by omega : s - 18 ≤ s + 10))
  have hB : ∀ {a c : ℕ}, a ≤ c * leafN P + 1 → c + 1 ≤ 2 ^ (s + 10) → a ≤ 2 ^ (10 * s + 20) :=
    fun {a c} ha hc => ((ha.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hn_leaf_le)
      (Nat.two_pow_pos _))).trans_eq (Nat.succ_mul c _).symm).trans (((Nat.mul_le_mul_right _
      hc).trans_eq (Nat.pow_add 2 _ _).symm).trans_eq (congrArg (2 ^ ·) (by ring)))
  have hB2_b : leafHdrBits P ≤ 2 ^ (10 * s + 20) ∧ leafSubBitsOf P ≤ 2 ^ (10 * s + 20) ∧
      60 * s + 100 ≤ 2 ^ (10 * s + 20) := ⟨hB hhdrB_le (by omega), hB hsubB_le (by omega),
    hp10.trans (Nat.pow_le_pow_right Nat.two_pos (by omega : s + 10 ≤ 10 * s + 20))⟩
  dsimp only [descBaseOffOf, mmBufOffOf, mmActOffOf, elemTabOffOf, chooseTabOffOf, mmTablesEndOff,
    mmRelocOff, mmTransMetaOff, mmLookupEndOff, mmSubTabOff, canonicalMinimapReplaceLayout,
    canonicalMinimapEnv, mmTabBitOffOf, schemeBitOffOf, schemeElemBitsOf, leafChooseUn]
  refine (descBaseOff_terms_le_ten_mul (B1 := 2 ^ (36 * s + 46))
    (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _) hcu_pow
    (hu_le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega : 36 * s + 44 ≤ 36 * s + 46)))
    (hn_leaf_le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega : 9 * s + 10 ≤ 36 * s + 46)))
    hB2_b.1 hB2_b.2.1 (by omega) (by omega) (by omega) (by omega)).trans h10M

/-- Shared minimap lookup/transition/relocation tables and scheme buffers up to `descBaseOffOf`
satisfy `descBaseOffOf P * r ≤ 2 * n`. -/
theorem descBaseOff_slack_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    descBaseOffOf (canonicalSchedule h) * redundancyRatio n R ≤ 2 * n := by
  let P := canonicalSchedule h
  set r := redundancyRatio n R
  set L := Nat.log 2 n
  have hn2 := h.two_le_n
  have h2M : 2560000 ≤ L :=
    (Nat.le_mul_of_pos_right 2560000 (by omega)).trans (validRegime_param_mul_le_log h)
  have hn_2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have htw := Nat.two_mul_lt_two_pow (by omega : 3 ≤ L / 2)
  have hr_half : r ≤ 2 ^ (L / 2) := h.redundancyRatio_le_log.trans (by omega)
  have hsm_r : (sentCountBitsOf P + 1) * r ≤ n := treeMeta_slack_le h
  have hsub_le : descBaseOffOf P - (sentCountBitsOf P + 1) ≤ 2 ^ (L / 2) :=
    descBaseOff_sub_le_two_pow_half h
  have hrest_r : (descBaseOffOf P - (sentCountBitsOf P + 1)) * r ≤ n := by nat_log
  have hge : sentCountBitsOf P + 1 ≤ descBaseOffOf P := by
    dsimp only [descBaseOffOf, mmBufOffOf, mmActOffOf, elemTabOffOf, chooseTabOffOf,
      mmTablesEndOff, mmRelocOff, mmTransMetaOff, mmLookupEndOff, mmSubTabOff,
      canonicalMinimapReplaceLayout, canonicalMinimapEnv, mmTabBitOffOf, schemeBitOffOf]
    omega
  rw [← Nat.add_sub_of_le hge, Nat.add_mul]
  exact (Nat.add_le_add hsm_r hrest_r).trans_eq (by ring)

/-- `canonicalMinimapBaseSubEnv (canonicalSchedule h) w streamBase` satisfies
`MinimapBaseSubEnv.Valid` at `leafX (canonicalSchedule h)` whenever `U ≤ 2 ^ w` and
`streamBase + packedWords (descBaseOffOf (canonicalSchedule h)) 1 w ≤ frontier`. -/
theorem canonicalMinimapBaseSubEnv_valid
    {U V n R p_min q_min p_max q_max w streamBase frontier : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (hfr : streamBase + packedWords (descBaseOffOf (canonicalSchedule h)) 1 w ≤ frontier) :
    (canonicalMinimapBaseSubEnv (canonicalSchedule h) w streamBase).Valid
      (leafX (canonicalSchedule h)) frontier := by
  let P := canonicalSchedule h
  let env := canonicalMinimapBaseSubEnv P w streamBase
  obtain ⟨-, -, -, -, hid_w⟩ := canonical_minimap_widths_le_w h hU
  have hfit : descBaseOffOf P < 2 ^ w := by
    have hdb : descBaseOffOf P * 256 ≤ 2 * n :=
      (Nat.mul_le_mul_left _ h.redundancyRatio_bounds.1).trans (descBaseOff_slack_le h)
    linarith [h.two_le_n, h.two_mul_n_le_univ, hU]
  have h2n_u : 2 * leafN P ≤ leafU P := by
    rw [leafU, canonicalSchedule_idBits_eq h P.depth, idBits,
      ← canonicalSchedule_nFloor_eq h P.depth, max_eq_left (P.nFloor_pos P.depth le_rfl)]
    exact ((Nat.mul_le_mul_left 2 (P.nLow_le (Nat.one_le_of_lt P.two_le_depth) le_rfl).1).trans
      (Nat.le_pow_clog Nat.one_lt_two _)).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hm : env.scan.schemeEndBit = env.mm.mmTabBitOff ∧ env.mm.mmTabBitOff ≤ mmSubTabOff env.mm ∧
      mmSubTabOff env.mm ≤ mmTablesEndOff env.mm env.rep ∧ mmTablesEndOff env.mm env.rep =
        env.scan.elem.base.chooseOff ∧ env.scan.elem.base.chooseOff ≤
        env.scan.elem.base.chooseEndBit ∧ env.scan.elem.base.chooseEndBit = env.elemOff ∧
      env.elemOff ≤ env.scan.elem.elemEndBit ∧ env.scan.elem.elemEndBit = env.actOff ∧
      env.actOff ≤ env.scan.actEndBit ∧ env.scan.actEndBit = env.bufOff ∧
      env.bufOff ≤ env.bufEndBit ∧ env.bufEndBit = descBaseOffOf P := by
    dsimp only [env, canonicalMinimapBaseSubEnv, canonicalMinimapReplaceLayout, canonicalMinimapEnv,
      MinimapScanEnv.schemeEndBit, MinimapInitEnv.chooseEndBit, MinimapElemEnv.elemEndBit,
      MinimapScanEnv.actEndBit, MinimapBaseSubEnv.bufEndBit, descBaseOffOf, mmBufOffOf, mmActOffOf,
      elemTabOffOf, chooseTabOffOf, mmTablesEndOff, mmRelocOff, mmTransMetaOff, mmLookupEndOff,
      mmSubTabOff, mmTabBitOffOf, schemeElemBitsOf]
    exact ⟨congrArg _ (Nat.mul_assoc _ _ _), by omega, by omega, rfl, Nat.le_add_right _ _, rfl,
      Nat.le_add_right _ _, rfl, Nat.le_add_right _ _, rfl, Nat.le_add_right _ _, rfl⟩
  have hweb : env.scan.elem.base.writeEndBit ≤ descBaseOffOf P ∧ env.scan.elem.writeEndBit ≤
      descBaseOffOf P ∧ env.scan.endBit ≤ descBaseOffOf P ∧ env.endBit ≤ descBaseOffOf P := by
    dsimp only [MinimapBaseSubEnv.endBit, MinimapBaseSubEnv.writeEndBit, MinimapScanEnv.endBit,
      MinimapScanEnv.writeEndBit, MinimapElemEnv.writeEndBit, MinimapInitEnv.writeEndBit,
      MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hm ⊢
    simp only [max_le_iff]
    omega
  have hfr_mono : ∀ {b : ℕ}, b ≤ descBaseOffOf P → streamBase + packedWords b 1 w ≤ frontier :=
    fun {b} hb => (Nat.add_le_add_left (BitPackedArray.packedWords_mono hb (le_refl 1)) _).trans hfr
  have hD : ∀ {a b c d : ℕ}, b ≤ c → DisjointIntervals a b c d := fun hbc => Or.inl hbc
  change env.Valid (leafX P) frontier
  refine {
      toCtxValid := ⟨canonicalMinimapEnv_valid h hU _, canonicalMinimapReplaceLayout_valid h hU _⟩,
      two_mul_nLeaf_le_uLeaf := h2n_u, chooseUn_eq := rfl, uLeaf_eq := rfl,
      uLeaf_le_pow_idBits := le_rfl, idBits_le_w := Nat.le_of_lt hid_w, idBits_succ_le_w := hid_w,
      chooseUn_lt_pow := (Nat.lt_succ_self _).trans_le (Nat.le_pow_clog Nat.one_lt_two _),
      subEntry_lt_pow := by
        dsimp only [env, canonicalMinimapBaseSubEnv, canonicalMinimapEnv, leafSubEntryBitsOf]
        rw [Nat.add_comm 1]
        exact (Nat.lt_add_one _).trans_le ((Nat.le_pow_clog Nat.one_lt_two _).trans
          (Nat.pow_le_pow_right Nat.two_pos (le_max_right 1 _))),
      writeEndBit_fits := hweb.1.trans_lt hfit, frontier_le := hfr_mono hweb.1,
      elemWriteEndBit_fits := hweb.2.1.trans_lt hfit, elemFrontier_le := hfr_mono hweb.2.1,
      scanEndBit_fits := hweb.2.2.1.trans_lt hfit, scanFrontier_le := hfr_mono hweb.2.2.1,
      baseEndBit_fits := hweb.2.2.2.trans_lt hfit, baseFrontier_le := hfr_mono hweb.2.2.2,
      tables_choose_disjoint := hD ?_, pow_elem_disjoint := hD ?_, choose_elem_disjoint := hD ?_,
      tables_act_disjoint := hD ?_, elem_act_disjoint := hD ?_, scheme_tables_disjoint := hD ?_,
      scheme_choose_disjoint := hD ?_, scheme_elem_disjoint := hD ?_, scheme_act_disjoint := hD ?_,
      scheme_buf_disjoint := hD ?_, tables_elem_disjoint := hD ?_, tables_buf_disjoint := hD ?_,
      choose_act_disjoint := hD ?_, choose_buf_disjoint := hD ?_, elem_buf_disjoint := hD ?_,
      act_buf_disjoint := hD ?_ }
  all_goals dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.elemOff,
    MinimapBaseSubEnv.actOff] at hm ⊢
  all_goals omega

/-! ## Section 2: Per-Region `O(n / r)` Slack and Workspace Bounds -/

private theorem dfsAndDesc_slack_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let r := redundancyRatio n R
    ((P.depth + 1) * (24 * descFieldBits P)) * r ≤ n ∧
    (dfsScratchBitsOf P + dfsTabBitsOf P) * r ≤ 2 * n := by
  intro P r
  set L := Nat.log 2 n
  have hn2 := h.two_le_n
  have hr_le_L : r ≤ L := h.redundancyRatio_le_log
  have hdepth_le_r : P.depth ≤ r :=
    (canonicalSchedule_depth h).symm ▸ h.treeDepth_le_redundancyRatio
  have hpm := validRegime_param_mul_le_log h
  change 2560000 * (max q_min 1 + p_max + 4) ≤ L at hpm
  have h2M : 2560000 ≤ L := (Nat.le_mul_of_pos_right 2560000 (by omega)).trans hpm
  have hn_2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hdfB_le : descFieldBits P ≤ 2 * (p_max + 2) * L := canonical_descFieldBits_le h
  have hdesc_r : ((P.depth + 1) * (24 * descFieldBits P)) * r ≤ n := by
    have h96 : 96 * (p_max + 2) ≤ L := by omega
    have h24 : 24 * descFieldBits P ≤ 48 * (p_max + 2) * L :=
      (Nat.mul_le_mul_left 24 hdfB_le).trans_eq (by ring)
    calc ((P.depth + 1) * (24 * descFieldBits P)) * r
        ≤ ((2 * L) * (48 * (p_max + 2) * L)) * L :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) h24) hr_le_L
      _ = (96 * (p_max + 2)) * L ^ 3 := by ring
      _ ≤ L * L ^ 3 := Nat.mul_le_mul_right _ h96
      _ = L ^ 4 := (pow_succ' L 3).symm
      _ ≤ 2 ^ L := Nat.pow_le_two_pow (by decide) (by omega)
      _ ≤ n := hn_2L
  have hdfs_r : (dfsScratchBitsOf P + dfsTabBitsOf P) * r ≤ 2 * n := by
    dsimp only [dfsScratchBitsOf, dfsTabBitsOf]
    by_cases h3 : 3 ≤ P.depth
    · rw [ite_eq_left h3, ite_eq_left h3]
      have hsub_q : sub3TotalBits P (leafSubBitsOf P) + P.idBits 3 ≤ L / 4 :=
        canonical_sub3TotalBits_add_idBits3_le h h3
      have hscr : sub3TotalBits P (leafSubBitsOf P) * r ≤ n :=
        ((Nat.mul_le_mul (by omega : sub3TotalBits P (leafSubBitsOf P) ≤ L) hr_le_L).trans_eq
          (sq L).symm).trans ((Nat.sq_le_two_pow (by omega)).trans hn_2L)
      have hcl_cap : Nat.clog 2 (P.cap + P.depth + 2) ≤ L + 2 := by
        rw [canonicalSchedule_cap h]
        have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
        have hk_n : P.depth + 2 ≤ n := (by omega : P.depth + 2 ≤ L + 2).trans
          ((Nat.add_two_le_two_pow (by omega)).trans hn_2L)
        nat_log
      have hmul_half : (Nat.clog 2 (P.cap + P.depth + 2) + P.idBits 3) * r ≤ 2 ^ (L / 2) := by
        have hsum3 : Nat.clog 2 (P.cap + P.depth + 2) + P.idBits 3 ≤ 3 * L := by omega
        have hhL3 : (L / 2) ^ 3 ≤ 2 ^ (L / 2) := Nat.pow_le_two_pow (by decide) (by omega)
        have h3L2 : 3 * L ^ 2 ≤ (L / 2) ^ 3 :=
          ((Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega : L ≤ 3 * (L / 2)) 2)).trans_eq
            (by ring)).trans ((Nat.mul_le_mul_right _ (by omega : 27 ≤ L / 2)).trans_eq
            (pow_succ' (L / 2) 2).symm)
        exact ((Nat.mul_le_mul hsum3 hr_le_L).trans_eq (by ring : 3 * L * L = 3 * L ^ 2)).trans
          (h3L2.trans hhL3)
      have htab : 2 ^ (sub3TotalBits P (leafSubBitsOf P) + P.idBits 3) *
          (Nat.clog 2 (P.cap + P.depth + 2) + P.idBits 3) * r ≤ n := by
        have hpow_sub : 2 ^ (sub3TotalBits P (leafSubBitsOf P) + P.idBits 3) ≤ 2 ^ (L / 2) :=
          Nat.pow_le_pow_right Nat.two_pos (by omega)
        rw [Nat.mul_assoc]
        nat_log
      rw [Nat.add_mul]
      omega
    · rw [ite_eq_right h3, ite_eq_right h3]
      omega
  exact ⟨hdesc_r, hdfs_r⟩

private theorem seedsAndWait_slack_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    (2 * (∑ j ∈ Finset.range (P.depth + 1), levelSeedSliceBits P j) +
      (if 3 ≤ P.depth then ∑ j ∈ Finset.Icc 3 P.depth, P.numNodes j * P.nodeHashSeedBits j
       else 0) +
      (∑ j ∈ Finset.range (P.depth + 1), levelWaitSliceBits P j)) *
        redundancyRatio n R ≤ 5100 * n := by
  intro P
  set r := redundancyRatio n R
  have hwait_le2 : (∑ j ∈ Finset.range (P.depth + 1), levelWaitSliceBits P j) ≤
      2 * P.allWaitingListsBits := by
    have hsub_eq : ∑ j ∈ Finset.range (P.depth + 1), levelWaitSliceBits P j =
        ∑ j ∈ Finset.Icc 2 P.depth, levelWaitSliceBits P j :=
      (Finset.sum_subset (fun x hx => Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.mem_Icc.mp hx).2))
        fun x _ hx => ite_eq_right fun h => hx (Finset.mem_Icc.mpr h)).symm
    rw [hsub_eq]
    dsimp only [TreeSchedule.allWaitingListsBits]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    obtain ⟨h2, hld⟩ := Finset.mem_Icc.mp hℓ
    dsimp only [levelWaitSliceBits, nodeWaitSliceBits, waitingListBits]
    rw [ite_eq_left ⟨h2, hld⟩, ← Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have hid4 : 4 ≤ P.idBits ℓ := by
      rw [canonicalSchedule_idBits_eq h ℓ]
      dsimp only [idBits]
      exact Nat.le_mul_of_pos_right 4 ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr
        (by omega : 1 < 2 * max _ 1))
    have hinner : P.waitCap ℓ * (P.idBits ℓ + P.idBits (ℓ - 1) + 4) ≤
        2 * (P.waitCap ℓ * (P.idBits ℓ + P.idBits (ℓ - 1))) :=
      (Nat.mul_le_mul_left _ (by omega : P.idBits ℓ + P.idBits (ℓ - 1) + 4 ≤
        2 * (P.idBits ℓ + P.idBits (ℓ - 1)))).trans_eq (by ring)
    have heq_w : Nat.clog 2 (P.waitCap ℓ + 1) + P.waitCap ℓ * (P.idBits ℓ + 4) +
        P.waitCap ℓ * P.idBits (ℓ - 1) =
        Nat.clog 2 (P.waitCap ℓ + 1) + P.waitCap ℓ * (P.idBits ℓ + P.idBits (ℓ - 1) + 4) := by
      ring
    rw [heq_w]
    omega
  rw [sum_levelSeedSliceBits_eq]
  have hsub3_seed : (if 3 ≤ P.depth then
      ∑ j ∈ Finset.Icc 3 P.depth, P.numNodes j * P.nodeHashSeedBits j else 0) ≤
      P.allHashSeedsBits := by
    split_ifs with h3
    · dsimp only [TreeSchedule.allHashSeedsBits]
      refine le_trans (Finset.sum_le_sum_of_subset ?_) (Nat.le_add_left _ _)
      intro x hx
      simp only [Finset.mem_Icc] at hx ⊢
      omega
    · exact Nat.zero_le _
  have hws := waitingLists_and_hashSeeds_slack_le h
  change (P.allWaitingListsBits + P.allHashSeedsBits) * r ≤ 1700 * n at hws
  calc _ ≤ (3 * (P.allWaitingListsBits + P.allHashSeedsBits)) * r :=
        Nat.mul_le_mul_right r (by omega)
    _ = 3 * ((P.allWaitingListsBits + P.allHashSeedsBits) * r) := Nat.mul_assoc 3 _ r
    _ ≤ 3 * (1700 * n) := Nat.mul_le_mul_left 3 hws
    _ = 5100 * n := by ring

private theorem innerMeta_slack_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    ((∑ j ∈ Finset.range P.depth, levelInnerMetaSliceBits P j) +
      (if 3 ≤ P.depth then ∑ j ∈ Finset.Ico 3 P.depth, P.numNodes j * nodeInnerMetaBits P j
       else 0)) * redundancyRatio n R ≤ 720000 * n := by
  intro P
  set r := redundancyRatio n R
  set S := ∑ ℓ ∈ Finset.Ico 2 P.depth, P.numNodes ℓ *
    (succinctTableMetaBits (P.idBits ℓ) (P.tableCap ℓ) +
      P.tableCap ℓ * Nat.clog 2 (2 * (P.nFloor ℓ + 1)))
  have hsum1 : (∑ j ∈ Finset.range P.depth, levelInnerMetaSliceBits P j) ≤ 5 * S := by
    have hsub_eq : ∑ j ∈ Finset.range P.depth, levelInnerMetaSliceBits P j =
        ∑ j ∈ Finset.Ico 2 P.depth, levelInnerMetaSliceBits P j :=
      (Finset.sum_subset (fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
        fun x _ hx => ite_eq_right fun h => hx (Finset.mem_Ico.mpr h)).symm
    rw [hsub_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    obtain ⟨h2, hlt⟩ := Finset.mem_Ico.mp hℓ
    dsimp only [levelInnerMetaSliceBits, nodeInnerMetaBits]
    rw [ite_eq_left ⟨h2, hlt⟩]
    have hnf8 : 8 ≤ P.nFloor ℓ :=
      (by decide : 8 ≤ 256 ^ 9).trans (nFloor_ge_pow_256 h hlt.le)
    have hcl_ge4 : 4 ≤ Nat.clog 2 (2 * (P.nFloor ℓ + 1)) :=
      (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)
    have hid_le4 : P.idBits ℓ ≤ 4 * Nat.clog 2 (2 * (P.nFloor ℓ + 1)) := by
      rw [canonicalSchedule_idBits_eq h ℓ]
      dsimp only [idBits]
      rw [← canonicalSchedule_nFloor_eq h ℓ, max_eq_left (by omega : 1 ≤ P.nFloor ℓ)]
      exact Nat.mul_le_mul_left 4 (Nat.clog_mono_right 2 (by omega))
    have hid5 : P.idBits ℓ + 4 ≤ 5 * Nat.clog 2 (2 * (P.nFloor ℓ + 1)) := by omega
    have h5_le : P.tableCap ℓ * (P.idBits ℓ + 4) ≤
        5 * (succinctTableMetaBits (P.idBits ℓ) (P.tableCap ℓ) +
          P.tableCap ℓ * Nat.clog 2 (2 * (P.nFloor ℓ + 1))) :=
      ((Nat.mul_le_mul_left (P.tableCap ℓ) hid5).trans_eq (by ring)).trans
        (Nat.mul_le_mul_left 5 (Nat.le_add_left _ _))
    exact (Nat.mul_le_mul_left _ h5_le).trans_eq (by ring)
  have hsub3_m : (if 3 ≤ P.depth then
      ∑ j ∈ Finset.Ico 3 P.depth, P.numNodes j * nodeInnerMetaBits P j else 0) ≤
      ∑ j ∈ Finset.range P.depth, levelInnerMetaSliceBits P j := by
    split_ifs with h3
    · refine le_trans ?_ (Finset.sum_le_sum_of_subset (f := levelInnerMetaSliceBits P)
        (s := Finset.Ico 3 P.depth) (t := Finset.range P.depth)
        fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hj3, hlt⟩ := Finset.mem_Ico.mp hj
      dsimp only [levelInnerMetaSliceBits]
      rw [ite_eq_left ⟨by omega, hlt⟩]
    · exact Nat.zero_le _
  have hnl2 : S * r ≤ 72000 * n :=
    (Nat.mul_le_mul_right r (Nat.le_add_right _ _)).trans (nonLeaf_tables_slack_le h)
  calc _ ≤ (10 * S) * r := Nat.mul_le_mul_right r (by omega)
    _ = 10 * (S * r) := Nat.mul_assoc 10 S r
    _ ≤ 10 * (72000 * n) := Nat.mul_le_mul_left 10 hnl2
    _ = 720000 * n := by ring

private theorem canonical_bridgeSeedBits_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    bridgeSeedBitsOf (canonicalSchedule h) ≤ 400 * (2 * (p_max + 2) * Nat.log 2 n) ^ 2 := by
  let P := canonicalSchedule h
  set L := Nat.log 2 n
  set P1 := 2 * (p_max + 2) * L
  have hn2 := h.two_le_n
  have hL4 : 4 ≤ L := h.four_le_log
  have hLP1 : L ≤ P1 := Nat.le_mul_of_pos_left L (by omega)
  dsimp only [bridgeSeedBitsOf]
  have hnh0 : P.nHigh 0 = n := by
    dsimp only [TreeSchedule.nHigh]
    rw [ite_eq_left rfl, canonicalSchedule_cap h]
  rw [hnh0]
  have hhi_eq : 2 * FeistelPerm.childRouterHalfInd n ≤ 8 * P1 := by
    rw [FeistelPerm.childRouterHalfInd_eq, max_eq_left hn2]
    have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    have hcl : Nat.clog 2 n ≤ L + 1 := Nat.clog_le_of_le_pow hn_lt.le
    have h4L : 4 * L ≤ P1 := Nat.mul_le_mul_right L (by omega : 4 ≤ 2 * (p_max + 2))
    omega
  have hstep_b : bridgeStepBits P ≤ 4 * P1 :=
    (canonical_bridgeStepBits_lt_log h).le.trans (by omega)
  have hcl_T0 : Nat.clog 2 (max (P.routerRightUniv 0) 2) ≤ P1 := by
    refine Nat.clog_le_of_le_pow (max_le ?_ ?_)
    · exact (routerRightUniv_le_paddedUniv P (Nat.zero_le _)).trans
        (paddedUniv_le_two_pow_mul_log h)
    · have : 1 ≤ P1 := Nat.mul_pos (by omega) (by omega)
      nat_log
  have hdeg_le : trinomialDeg (P.routerRightUniv 0) (bridgeStepBits P) ≤ 12 * P1 :=
    (trinomialDeg_le_three_mul _ _).trans
      ((Nat.mul_le_mul_left 3 (max_le (hcl_T0.trans (by omega))
        (max_le hstep_b (by omega : 1 ≤ 4 * P1)))).trans_eq
        (by ring : 3 * (4 * P1) = 12 * P1))
  exact (Nat.mul_le_mul hhi_eq hdeg_le).trans (by nlinarith)

private theorem canonical_workBuffer_bounds {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let L := Nat.log 2 n
    let P1 := 2 * (p_max + 2) * L
    ptrBitsOf P ≤ 2 * L ∧
    workMaxSubtreeItems P ≤ 8 * P1 ^ 9 ∧
    2 ^ maxRadBitsOf P ≤ 8 * P1 ^ 9 ∧
    P.idBits 1 ≤ 2 * P1 ∧
    Nat.clog 2 (P.quotUniv 1) ≤ P1 ∧
    P.numNodes 1 * L ^ 9 ≤ n := by
  intro P L P1
  have hn2 := h.two_le_n
  have hL4 : 4 ≤ L := h.four_le_log
  have h1_lt_k : 1 < treeDepth U (redundancyRatio n R) :=
    Nat.lt_of_lt_of_le (by decide) (two_le_treeDepth U (redundancyRatio n R))
  have h1_lt_d : 1 < P.depth := by rwa [canonicalSchedule_depth]
  obtain ⟨hL_s1, hs1_le⟩ := h.log_univ_bounds
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have hptr_2L : ptrBitsOf P ≤ 2 * L := by
    dsimp only [ptrBitsOf]
    rw [canonicalSchedule_cap h]
    have := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    nat_log
  obtain ⟨hNT1, _⟩ := numNodes_mul_targetSize_bounds (hT_pos 1 h1_lt_k.le) (hT_le 1 h1_lt_k.le)
  have hT1_eq : targetSize n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1 =
      (Nat.log 2 U) ^ 9 := by
    rw [targetSize_eq_levelScale_pow le_rfl]
    dsimp only [levelScale]
    rw [ite_eq_left h1_lt_k]
    rfl
  have hN1_L9 : P.numNodes 1 * L ^ 9 ≤ n :=
    (canonicalSchedule_numNodes_eq h h1_lt_d.le).symm ▸
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL_s1 9)).trans (hT1_eq ▸ hNT1))
  have hnf1_le : P.nFloor 1 ≤ 2 * (Nat.log 2 U) ^ 9 :=
    (canonicalSchedule_nFloor_eq h 1).symm ▸
      hT1_eq ▸ (targetSize_le_nFloor_and_lt (hT_pos 1 h1_lt_k.le) (hT_le 1 h1_lt_k.le)).2.le
  have hs1_pL : Nat.log 2 U ≤ P1 := hs1_le.trans (Nat.mul_le_mul_right L (by omega))
  have hwm_le : workMaxSubtreeItems P ≤ 8 * P1 ^ 9 := by
    have hd1 : P.delta 1 ≤ P.nFloor 1 := (P.delta_lt_nFloor 1 le_rfl h1_lt_d.le).le
    have hnh1 : P.nHigh 1 = P.nFloor 1 + P.delta 1 := ite_eq_right one_ne_zero
    dsimp only [workMaxSubtreeItems]
    exact (by omega : P.nHigh 1 + 2 * P.delta 1 ≤ 8 * (Nat.log 2 U) ^ 9).trans
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hs1_pL 9))
  have hrad_pow : 2 ^ maxRadBitsOf P ≤ 8 * P1 ^ 9 := by
    have hid1_eq := canonicalSchedule_idBits_eq h 1
    dsimp only [idBits] at hid1_eq
    rw [← canonicalSchedule_nFloor_eq h 1, max_eq_left (P.nFloor_pos 1 h1_lt_d.le)] at hid1_eq
    have hdiv4 : maxRadBitsOf P = Nat.clog 2 (2 * P.nFloor 1) := by
      dsimp only [maxRadBitsOf]
      rw [hid1_eq]
      omega
    have hnf_pos : 2 * P.nFloor 1 ≠ 0 :=
      Nat.ne_of_gt (Nat.mul_pos Nat.two_pos (P.nFloor_pos 1 h1_lt_d.le))
    rw [hdiv4]
    exact ((Nat.pow_clog_le_mul Nat.one_lt_two hnf_pos).trans
      (by omega : 2 * (2 * P.nFloor 1) ≤ 8 * (Nat.log 2 U) ^ 9)).trans
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hs1_pL 9))
  have hid1_le : P.idBits 1 ≤ 2 * P1 := by
    have hid1_b : P.idBits 1 ≤ 8 * L := canonical_idBits_le_mul_log h h1_lt_d.le
    have h4L : 4 * L ≤ P1 := Nat.mul_le_mul_right L (by omega : 4 ≤ 2 * (p_max + 2))
    omega
  have hq1_le : Nat.clog 2 (P.quotUniv 1) ≤ P1 := by
    refine Nat.clog_le_of_le_pow ?_
    have heq := P.numNodes_mul_idUniv_mul_quotUniv le_rfl h1_lt_d.le
    exact ((Nat.le_mul_of_pos_left _
      (Nat.mul_pos (P.numNodes_pos 1) (Nat.two_pow_pos _))).trans heq.le).trans
      (paddedUniv_le_two_pow_mul_log h)
  exact ⟨hptr_2L, hwm_le, hrad_pow, hid1_le, hq1_le, hN1_L9⟩

private theorem canonical_workPreamble {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let L := Nat.log 2 n
    let P1 := 2 * (p_max + 2) * L
    2560000 * (max q_min 1 + p_max + 4) ≤ L ∧
    P1 ≤ L ^ 2 ∧ descFieldBits (canonicalSchedule h) ≤ P1 ∧ L ≤ P1 := by
  have hpm := validRegime_param_mul_le_log h
  exact ⟨hpm, (Nat.mul_le_mul_right _ (by omega : 2 * (p_max + 2) ≤ Nat.log 2 n)).trans
    (sq _).symm.le, canonical_descFieldBits_le h,
    Nat.le_mul_of_pos_left _ (by omega : 1 ≤ 2 * (p_max + 2))⟩

private theorem canonical_workRoot_slack_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let r := redundancyRatio n R
    (3 * P.numNodes 1 * ptrBitsOf P + P.numNodes 1 * (2 * descFieldBits P + 1)) * r ≤ n ∧
    (P.numNodes 1 * (2 * P.delta 1) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1))) * r ≤ n := by
  intro P r
  set L := Nat.log 2 n
  set P1 := 2 * (p_max + 2) * L
  have hr_le_L : r ≤ L := h.redundancyRatio_le_log
  obtain ⟨(hpm : 2560000 * (max q_min 1 + p_max + 4) ≤ L), (hP1_L2 : P1 ≤ L ^ 2),
    (hdfB_le : descFieldBits P ≤ P1), (hL_P1 : L ≤ P1)⟩ := canonical_workPreamble h
  obtain ⟨(hptr : ptrBitsOf P ≤ 2 * L), -, -, (hid1 : P.idBits 1 ≤ 2 * P1),
    (hq1 : Nat.clog 2 (P.quotUniv 1) ≤ P1), (hN1_L9 : P.numNodes 1 * L ^ 9 ≤ n)⟩ :=
    canonical_workBuffer_bounds h
  have hN1_part_r :
      (3 * P.numNodes 1 * ptrBitsOf P + P.numNodes 1 * (2 * descFieldBits P + 1)) * r ≤ n := by
    have h9 : 9 * P1 ≤ L ^ 3 :=
      ((Nat.mul_le_mul_left 9 hP1_L2).trans (Nat.mul_le_mul_right _ (by omega : 9 ≤ L))).trans_eq
        (pow_succ' L 2).symm
    have h9P1_L9 : (9 * P1) * L ≤ L ^ 9 :=
      ((Nat.mul_le_mul_right L h9).trans_eq (pow_succ L 3).symm).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
    calc (3 * P.numNodes 1 * ptrBitsOf P + P.numNodes 1 * (2 * descFieldBits P + 1)) * r
        = P.numNodes 1 * ((3 * ptrBitsOf P + (2 * descFieldBits P + 1)) * r) := by ring
      _ ≤ P.numNodes 1 * ((9 * P1) * L) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hr_le_L)
      _ ≤ P.numNodes 1 * L ^ 9 := Nat.mul_le_mul_left _ h9P1_L9
      _ ≤ n := hN1_L9
  have hovf_r :
      (P.numNodes 1 * (2 * P.delta 1) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1))) * r ≤ n := by
    have h1_lt_k : 1 < treeDepth U r :=
      Nat.lt_of_lt_of_le (by decide) (two_le_treeDepth U r)
    have h1_lt_d : 1 < P.depth := by rwa [canonicalSchedule_depth]
    obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
    have hcub1 := numNodes_mul_delta_mul_levelScale_cubed_le le_rfl
      (hT_pos 1 h1_lt_k.le) (hT_le 1 h1_lt_k.le)
    rw [← canonicalSchedule_numNodes_eq h h1_lt_d.le, ← canonicalSchedule_delta_eq h 1] at hcub1
    have hls1 : levelScale U r (treeDepth U r) 1 = Nat.log 2 U := by
      dsimp only [levelScale]
      rw [ite_eq_left h1_lt_k]
      rfl
    rw [hls1] at hcub1
    have h6P1_L3 : 2 * (3 * P1) * L ≤ (Nat.log 2 U) ^ 3 := by
      have h12 : 12 * (p_max + 2) ≤ L := by omega
      have hL3 : (12 * (p_max + 2)) * L ^ 2 ≤ L ^ 3 :=
        (Nat.mul_le_mul_right _ h12).trans_eq (pow_succ' L 2).symm
      have heq_p : 2 * (3 * P1) * L = 12 * (p_max + 2) * L ^ 2 := by
        dsimp only [P1]
        ring
      exact heq_p.le.trans (hL3.trans (Nat.pow_le_pow_left h.log_univ_bounds.1 3))
    calc (P.numNodes 1 * (2 * P.delta 1) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1))) * r
        ≤ (P.numNodes 1 * (2 * P.delta 1) * (3 * P1)) * L :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hr_le_L
      _ = P.numNodes 1 * P.delta 1 * (2 * (3 * P1) * L) := by ring
      _ ≤ P.numNodes 1 * P.delta 1 * (Nat.log 2 U) ^ 3 := Nat.mul_le_mul_left _ h6P1_L3
      _ ≤ n := hcub1
  exact ⟨hN1_part_r, hovf_r⟩

private theorem canonical_workSubtree_slack_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    (3 * workMaxSubtreeItems P * (P.idBits 1 + ptrBitsOf P) +
      2 ^ maxRadBitsOf P * ptrBitsOf P +
      workMaxSubtreeItems P * (6 * descFieldBits P + 1) +
      ptrBitsOf P + bridgeSeedBitsOf P) * redundancyRatio n R ≤ n := by
  intro P
  set r := redundancyRatio n R
  set L := Nat.log 2 n
  set P1 := 2 * (p_max + 2) * L
  have hn2 := h.two_le_n
  have hr_le_L : r ≤ L := h.redundancyRatio_le_log
  have hn_2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  obtain ⟨(hpm : 2560000 * (max q_min 1 + p_max + 4) ≤ L), (hP1_L2 : P1 ≤ L ^ 2),
    (hdfB_le : descFieldBits P ≤ P1), (hL_P1 : L ≤ P1)⟩ := canonical_workPreamble h
  obtain ⟨(hptr : ptrBitsOf P ≤ 2 * L), (hwm : workMaxSubtreeItems P ≤ 8 * P1 ^ 9),
    (hrad : 2 ^ maxRadBitsOf P ≤ 8 * P1 ^ 9), (hid1 : P.idBits 1 ≤ 2 * P1), -, -⟩ :=
    canonical_workBuffer_bounds h
  have hbr : bridgeSeedBitsOf P ≤ 400 * P1 ^ 2 := canonical_bridgeSeedBits_le h
  have h1_P1 : 1 ≤ P1 := by omega
  have ht1 : 3 * workMaxSubtreeItems P * (P.idBits 1 + ptrBitsOf P) ≤ 96 * P1 ^ 10 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hwm)
      (by omega : P.idBits 1 + ptrBitsOf P ≤ 4 * P1)).trans_eq (by ring)
  have ht2 : 2 ^ maxRadBitsOf P * ptrBitsOf P ≤ 16 * P1 ^ 10 :=
    (Nat.mul_le_mul hrad (by omega : ptrBitsOf P ≤ 2 * P1)).trans_eq (by ring)
  have ht3 : workMaxSubtreeItems P * (6 * descFieldBits P + 1) ≤ 56 * P1 ^ 10 :=
    (Nat.mul_le_mul hwm (by omega : 6 * descFieldBits P + 1 ≤ 7 * P1)).trans_eq (by ring)
  have hbr_10 : bridgeSeedBitsOf P ≤ 400 * P1 ^ 10 :=
    hbr.trans (Nat.mul_le_mul_left 400 (Nat.pow_le_pow_right h1_P1 (by decide)))
  have hptr_10 : ptrBitsOf P ≤ 2 * P1 ^ 10 :=
    (hptr.trans (by omega : 2 * L ≤ 2 * P1)).trans
      (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide) P1))
  calc _ ≤ (600 * P1 ^ 10) * P1 := Nat.mul_le_mul (by omega) (hr_le_L.trans hL_P1)
    _ = 600 * P1 ^ 11 := by ring
    _ ≤ 600 * (L ^ 2) ^ 11 := Nat.mul_le_mul_left 600 (Nat.pow_le_pow_left hP1_L2 11)
    _ = 600 * L ^ 22 := by rw [← Nat.pow_mul]
    _ ≤ L ^ 23 := (Nat.mul_le_mul_right _ (by omega : 600 ≤ L)).trans_eq (pow_succ' L 22).symm
    _ ≤ 2 ^ L := Nat.pow_le_two_pow (by decide) (by omega)
    _ ≤ n := hn_2L

/-- Global-rehash workspace (`workTmpHdrOffOf P` to `forestBitOffOf P`) takes at most
`10 * n / r` bits across `ValidRegime`. -/
theorem workRegion_slack_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    (forestBitOffOf (canonicalSchedule h) - workTmpHdrOffOf (canonicalSchedule h)) *
      redundancyRatio n R ≤ 10 * n := by
  let P := canonicalSchedule h
  set r := redundancyRatio n R
  change (forestBitOffOf P - workTmpHdrOffOf P) * r ≤ 10 * n
  have hpoly_part_r : (3 * workMaxSubtreeItems P * (P.idBits 1 + ptrBitsOf P) +
      2 ^ maxRadBitsOf P * ptrBitsOf P + workMaxSubtreeItems P * (6 * descFieldBits P + 1) +
      ptrBitsOf P + bridgeSeedBitsOf P) * r ≤ n := canonical_workSubtree_slack_le h
  obtain ⟨(hN1_part_r : (3 * P.numNodes 1 * ptrBitsOf P +
      P.numNodes 1 * (2 * descFieldBits P + 1)) * r ≤ n),
    (hovf_r : (P.numNodes 1 * (2 * P.delta 1) *
      (P.idBits 1 + Nat.clog 2 (P.quotUniv 1))) * r ≤ n)⟩ := canonical_workRoot_slack_le h
  have hhdr_r : leafHdrBits P * r ≤ 2 * n := by
    have hhdr_fbo : leafHdrBits P ≤ descBaseOffOf P := by
      dsimp only [descBaseOffOf, mmBufOffOf, mmActOffOf, elemTabOffOf, chooseTabOffOf,
        mmTablesEndOff, mmRelocOff, mmTransMetaOff, mmLookupEndOff, mmSubTabOff,
        canonicalMinimapReplaceLayout, canonicalMinimapEnv]
      rw [Nat.succ_mul]
      omega
    exact (Nat.mul_le_mul_right r hhdr_fbo).trans (descBaseOff_slack_le h)
  have hd1 : ((P.depth + 1) * (24 * descFieldBits P)) * r ≤ n := (dfsAndDesc_slack_le h).1
  have hpath_r : ((P.depth + 1) * (4 * descFieldBits P)) * r ≤ n :=
    (Nat.mul_le_mul_right r (Nat.mul_le_mul_left (P.depth + 1)
      (Nat.mul_le_mul_right (descFieldBits P) (by decide : 4 ≤ 24)))).trans hd1
  have hdiff_le : forestBitOffOf P - workTmpHdrOffOf P ≤
      leafHdrBits P + (P.depth + 1) * (4 * descFieldBits P) +
      (3 * workMaxSubtreeItems P * (P.idBits 1 + ptrBitsOf P) +
        2 ^ maxRadBitsOf P * ptrBitsOf P +
        workMaxSubtreeItems P * (6 * descFieldBits P + 1) +
        ptrBitsOf P + bridgeSeedBitsOf P) +
      (3 * P.numNodes 1 * ptrBitsOf P + P.numNodes 1 * (2 * descFieldBits P + 1)) +
      P.numNodes 1 * (2 * P.delta 1) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) := by
    dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf,
      workRootOverflowCntOffOf, workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf,
      workSubtreeItemsOffOf, workRadixCntOffOf, workRadixTmpOffOf, workRadixArrOffOf,
      workPathOffOf]
    have hmax_cnt : workBucketCntLenOf P ≤ P.numNodes 1 + workMaxSubtreeItems P := by
      dsimp only [workBucketCntLenOf]
      exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hm := (Nat.mul_le_mul_right (ptrBitsOf P) hmax_cnt).trans_eq (Nat.add_mul ..)
    have hwm_ptr : workMaxSubtreeItems P * ptrBitsOf P ≤
        workMaxSubtreeItems P * (P.idBits 1 + ptrBitsOf P) :=
      Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have hsucc_N1 : (P.numNodes 1 + 1) * ptrBitsOf P = P.numNodes 1 * ptrBitsOf P + ptrBitsOf P :=
      by ring
    have h3wm : 3 * (workMaxSubtreeItems P * (P.idBits 1 + ptrBitsOf P)) =
        3 * workMaxSubtreeItems P * (P.idBits 1 + ptrBitsOf P) := by ring
    have h3N1 : 3 * (P.numNodes 1 * ptrBitsOf P) = 3 * P.numNodes 1 * ptrBitsOf P := by ring
    rw [hsucc_N1, ← h3wm, ← h3N1]
    omega
  exact (Nat.mul_le_mul_right r hdiff_le).trans (by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega)

/-! ## Section 3: Combined Pre-Forest Slack and Universe Fit -/

private theorem forestBitOff_slack_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let leafHdrPart := P.numNodes P.depth * (leafSubBitsOf P + leafSpillHdrBitsOf P)
    leafHdrPart ≤ forestBitOffOf P ∧
    (forestBitOffOf P - leafHdrPart) ≤ 1500000 * R := by
  intro P leafHdrPart
  let r := redundancyRatio n R
  have hr1 : 1 ≤ r := h.one_le_redundancyRatio
  have hsub_leaf_decomp : sub3RegionBitsOf P + leafSub2BitsOf P =
      (if 3 ≤ P.depth then ∑ j ∈ Finset.Icc 3 P.depth, P.numNodes j * P.nodeHashSeedBits j
       else 0) + (if 3 ≤ P.depth then
        ∑ j ∈ Finset.Ico 3 P.depth, P.numNodes j * nodeInnerMetaBits P j else 0) +
      P.numNodes P.depth * leafSubBitsOf P := by
    dsimp only [sub3RegionBitsOf, leafSub2BitsOf]
    by_cases h3 : 3 ≤ P.depth
    · rw [ite_eq_left h3, ite_eq_left h3, ite_eq_left h3, ite_eq_right (by omega), add_zero,
        sub3_region_decomp P h3]
    · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right h3, ite_eq_left (by omega), zero_add,
        zero_add, zero_add]
  have hw_le : workTmpHdrOffOf P ≤ forestBitOffOf P := by
    dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf,
      workRootOverflowCntOffOf, workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf,
      workSubtreeItemsOffOf, workRadixCntOffOf, workRadixTmpOffOf, workRadixArrOffOf, workPathOffOf]
    omega
  have hexp_wt : workTmpHdrOffOf P = descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) +
      dfsScratchBitsOf P + dfsTabBitsOf P +
      2 * (∑ j ∈ Finset.range (P.depth + 1), levelSeedSliceBits P j) +
      (∑ j ∈ Finset.range (P.depth + 1), levelWaitSliceBits P j) +
      (∑ j ∈ Finset.range P.depth, levelInnerMetaSliceBits P j) +
      (sub3RegionBitsOf P + leafSub2BitsOf P) + P.numNodes P.depth * leafSpillHdrBitsOf P := by
    dsimp only [workTmpHdrOffOf, leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3BaseOffOf,
      metaRegionOffOf, waitRegionOffOf, altSeedRegionOffOf, seedRegionOffOf, dfsTabOffOf,
      dfsScratchOffOf]
    ring
  rw [hsub_leaf_decomp] at hexp_wt
  have hadd_fbo : forestBitOffOf P = (descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) +
      (dfsScratchBitsOf P + dfsTabBitsOf P) +
      (2 * (∑ j ∈ Finset.range (P.depth + 1), levelSeedSliceBits P j) +
        (if 3 ≤ P.depth then ∑ j ∈ Finset.Icc 3 P.depth, P.numNodes j * P.nodeHashSeedBits j
         else 0) + (∑ j ∈ Finset.range (P.depth + 1), levelWaitSliceBits P j)) +
      ((∑ j ∈ Finset.range P.depth, levelInnerMetaSliceBits P j) +
        (if 3 ≤ P.depth then ∑ j ∈ Finset.Ico 3 P.depth, P.numNodes j * nodeInnerMetaBits P j
         else 0)) + (forestBitOffOf P - workTmpHdrOffOf P)) + leafHdrPart := by
    dsimp only [leafHdrPart]
    rw [Nat.mul_add]
    omega
  have htot_r : (forestBitOffOf P - leafHdrPart) * r ≤ 730000 * n := by
    rw [hadd_fbo, Nat.add_sub_cancel, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
      Nat.add_mul]
    have h1 : descBaseOffOf P * r ≤ 2 * n := descBaseOff_slack_le h
    obtain ⟨h2, h3⟩ := dfsAndDesc_slack_le h
    have h4 := seedsAndWait_slack_le h
    have h5 := innerMeta_slack_le h
    have h6 := workRegion_slack_le h
    dsimp only [P, r] at h1 ⊢
    omega
  exact ⟨hadd_fbo.symm ▸ Nat.le_add_left _ _,
    (le_two_mul_effRedundancy_of_mul_ratio_le h.redundancy_pos hr1 htot_r).trans
      ((Nat.mul_le_mul_right _ (by decide : 2 * 730000 ≤ 1500000)).trans
        (Nat.mul_le_mul_left 1500000 (effRedundancy_le n R)))⟩

private theorem forestBitOff_lt_univ {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    forestBitOffOf (canonicalSchedule h) < U := by
  let P := canonicalSchedule h
  set L := Nat.log 2 n
  set t := Nat.log 2 L
  set s := t / 10
  set leafHdrPart := P.numNodes P.depth * (leafSubBitsOf P + leafSpillHdrBitsOf P)
  have hn2 := h.two_le_n
  have ht_ge : 300 ≤ t := h.three_hundred_le_log_log
  obtain ⟨hleaf_le, hslack_R⟩ := forestBitOff_slack_le h
  obtain ⟨-, _, _, hsubB_le, hspB_le, _, _, _⟩ := canonical_minimap_widths_le h
  change leafSubBitsOf P ≤ (36 * s + 44) * leafN P + 1 at hsubB_le
  change leafSpillHdrBitsOf P ≤ (9 * s + 11) * leafN P + 1 at hspB_le
  have hNk_le_n : P.numNodes P.depth ≤ n :=
    (P.numNodes_le_cap le_rfl).trans_eq (canonicalSchedule_cap h)
  have hNl_le_n : P.numNodes P.depth * leafN P ≤ n :=
    (Nat.mul_le_mul_left _ (P.nLow_le (Nat.one_le_of_lt P.two_le_depth) le_rfl).1).trans
      ((P.numNodes_mul_nFloor_le_cap le_rfl).trans_eq (canonicalSchedule_cap h))
  have ht_pow : 2 ^ t ≤ L :=
    Nat.pow_log_le_self 2 (Nat.lt_of_lt_of_le (by decide) h.four_le_log).ne'
  have hs_L : 45 * s + 57 ≤ L := by
    have ht_sq_L : t ^ 2 ≤ L := (Nat.sq_le_two_pow (by omega)).trans ht_pow
    calc 45 * s + 57 ≤ 5 * t := by omega
      _ ≤ t * t := Nat.mul_le_mul_right t (by omega)
      _ = t ^ 2 := (sq t).symm
      _ ≤ L := ht_sq_L
  have hlhdr_le : leafHdrPart ≤ 2 * n * L := by
    have hhdr_sum : leafSubBitsOf P + leafSpillHdrBitsOf P ≤ (45 * s + 55) * leafN P + 2 :=
      (Nat.add_le_add hsubB_le hspB_le).trans_eq (by ring)
    calc P.numNodes P.depth * (leafSubBitsOf P + leafSpillHdrBitsOf P)
        ≤ P.numNodes P.depth * ((45 * s + 55) * leafN P + 2) := Nat.mul_le_mul_left _ hhdr_sum
      _ = (45 * s + 55) * (P.numNodes P.depth * leafN P) + 2 * P.numNodes P.depth := by ring
      _ ≤ (45 * s + 55) * n + 2 * n :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hNl_le_n) (Nat.mul_le_mul_left 2 hNk_le_n)
      _ = (45 * s + 57) * n := by ring
      _ ≤ L * n := Nat.mul_le_mul_right n hs_L
      _ ≤ 2 * n * L := by nlinarith
  have hpm := validRegime_param_mul_le_log h
  change 2560000 * (max q_min 1 + p_max + 4) ≤ L at hpm
  have h2M : 2560000 ≤ L := (Nat.le_mul_of_pos_right 2560000 (by omega)).trans hpm
  have hL_10 : L ≤ L ^ 10 := Nat.le_self_pow (by decide) L
  have h10 : 1500000 + 2 * L < 32 * L ^ 10 := by
    have : 2560000 ≤ L ^ 10 := h2M.trans hL_10
    omega
  have hL10_big : 1500000 * n + 2 * n * L < 16 * (p_max + 2) * n * L ^ 10 := by
    calc 1500000 * n + 2 * n * L = (1500000 + 2 * L) * n := by ring
      _ < (32 * L ^ 10) * n := Nat.mul_lt_mul_of_pos_right h10 (by omega)
      _ ≤ (16 * (p_max + 2) * L ^ 10) * n :=
          Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ (by omega))
      _ = 16 * (p_max + 2) * n * L ^ 10 := by ring
  calc forestBitOffOf P = (forestBitOffOf P - leafHdrPart) + leafHdrPart :=
        (Nat.sub_add_cancel hleaf_le).symm
    _ ≤ 1500000 * n + 2 * n * L :=
        Nat.add_le_add (hslack_R.trans (Nat.mul_le_mul_left _ h.redundancy_le)) hlhdr_le
    _ < 16 * (p_max + 2) * n * L ^ 10 := hL10_big
    _ ≤ U := validRegime_poly_mul_n_le_univ h

/-- Pre-forest bitstream prefix `forestBitOffOf P` (minus
`P.numNodes P.depth * (leafSubBitsOf P + leafSpillHdrBitsOf P)`) has `≤ 1500000 * R` bit slack
and satisfies `forestBitOffOf P < U` across `ValidRegime`. -/
theorem forestBitOff_slack_and_lt {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let leafHdrPart := P.numNodes P.depth * (leafSubBitsOf P + leafSpillHdrBitsOf P)
    leafHdrPart ≤ forestBitOffOf P ∧
    (forestBitOffOf P - leafHdrPart) ≤ 1500000 * R ∧
    forestBitOffOf P < U := by
  obtain ⟨hle, hslack⟩ := forestBitOff_slack_le h
  exact ⟨hle, hslack, forestBitOff_lt_univ h⟩

/-! ## Section 4: Non-Vacuity Witness -/

private example :
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      U ≤ 2 ^ w ∧
      (canonicalMinimapBaseSubEnv (canonicalSchedule h) w 0).Valid
        (leafX (canonicalSchedule h)) (packedWords (descBaseOffOf (canonicalSchedule h)) 1 w) ∧
      descBaseOffOf (canonicalSchedule h) * redundancyRatio n R ≤ 2 * n ∧
      (forestBitOffOf (canonicalSchedule h) -
        (canonicalSchedule h).numNodes (canonicalSchedule h).depth *
          (leafSubBitsOf (canonicalSchedule h) + leafSpillHdrBitsOf (canonicalSchedule h))) ≤
        1500000 * R ∧
      forestBitOffOf (canonicalSchedule h) < U := by
  let L := thresholdLogN 1 1
  let n := 2 ^ L
  let U := 2 ^ (2 * L)
  have hL4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 1
  have hn_pos : 0 < n := Nat.two_pow_pos L
  have hlog : Nat.log 2 n = L := Nat.log_pow Nat.one_lt_two L
  have hU_eq : n ^ (1 + 1) = U ^ 1 := by
    dsimp only [n, U]
    rw [pow_one, ← Nat.pow_mul, Nat.mul_comm L 2]
  have hR_low : n ^ 10 ≤ n ^ 10 * Nat.log 2 n := by
    rw [hlog]
    exact Nat.le_mul_of_pos_right _ (by omega)
  let h : ValidRegime U 1 n n 1 1 1 1 :=
    { p_min_pos := le_rfl
      q_min_pos := le_rfl
      q_max_pos := le_rfl
      val_pos := le_rfl
      n_ge_threshold := le_rfl
      univ_lower := hU_eq.le
      univ_upper := hU_eq.symm.le
      redundancy_pos := hn_pos
      redundancy_le := le_rfl
      redundancy_lower := hR_low }
  obtain ⟨_, hslack, hlt⟩ := forestBitOff_slack_and_lt h
  exact ⟨U, 1, n, n, 2 * L, h, le_rfl,
    canonicalMinimapBaseSubEnv_valid h le_rfl (Nat.zero_add _).le,
    descBaseOff_slack_le h, hslack, hlt⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
end
