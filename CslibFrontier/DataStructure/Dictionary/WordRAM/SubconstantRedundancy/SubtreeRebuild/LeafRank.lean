/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.PairRadix.Env
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.Layout
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ItemBuf
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.SlotDecode
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.PairRadix
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Base
import CslibFrontier.Foundations.Data.BitString.Combination.RankSum
import CslibFrontier.Tactic.StrideOmega

/-!
# In-Bitstream Leaf Pair Sort, Subset Ranking, and Slot-Code Assignment

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5). Provides two layout-agnostic, `TreeLayout`-free
in-bitstream building blocks for finalizing a leaf's placed items during Pass 1 of subtree
rebuilding (consumed by `SubtreeRebuild.Pass1Leaf`):

1. `leafSortRankProg`: given `env.re.len` packed `(key, val)` pairs with distinct keys forming a
   subset `S : Finset (Fin env.uLeaf)` at `env.re.arrBitOff`, sorts them in place using
   `LeafSort.pairRadixSortProg` and folds over the sorted keys with `forRangeFoldProg` and the
   persistent Pascal table `ChooseTabRep` at `env.chooseOff` to return
   `(Cslib.BitString.subsetEquiv env.uLeaf env.re.len ⟨S, hS⟩).val` in at most
   `40 * 2 ^ env.re.radBits + 108 * env.re.len` memory operations. Unlike `MinimapBuildSubidx`,
   all radix-sort scratch lives at arbitrary bit offsets in the same bitstream as `chooseTab`, and
   no `MinimapTablesRep` is required.
2. `leafAssignLoopProg`: given `e.nLeaf` packed `(idOf k, k)` pairs (any permutation of
   `LP.orderEmbOfFin hLP_card`) at `e.arrBitOff` and the leaf's `subIdx`, reads each item's
   `DynamicMatching.matching` slot from `subTab` and writes `packSlotCode e.qB e.depth e.rLeaf slot`
   into field `f1` of item record `k` via `writeItemNewCodeGenProg` in `10 * e.nLeaf` memory
   operations.

## Main definitions

* `SubtreeRebuild.LeafSortRankEnv`, `SubtreeRebuild.encLeafSortRankEnv`: `13`-word runtime
  environment bundling `PairRadixEnv` with `(uLeaf, subBits, chooseOff)`, and its faithful register
  encoding.
* `SubtreeRebuild.leafSortRankProg`, `SubtreeRebuild.LeafSortRankPre`: parameter-free in-bitstream
  sort-and-rank program and its non-exposed safety domain.
* `SubtreeRebuild.LeafAssignEnv`, `SubtreeRebuild.encLeafAssignEnv`: `16`-word runtime environment
  for writing matched leaf slot codes back into an `ItemBufEnv`, and its faithful register encoding.
* `SubtreeRebuild.leafAssignLoopProg`, `SubtreeRebuild.LeafAssignLoopPre`,
  `SubtreeRebuild.LeafAssignLoopPost`: parameter-free slot-code assignment loop, its non-exposed
  safety domain, and its postcondition record.

## Main results

* `SubtreeRebuild.realizes_leafSortRank`, `SubtreeRebuild.leafSortRank_spec`: uniform
  parameter-free `Realizes .exact` certificate (`work = 0`) and `Memory.FramedTriple`
  (`≤ 40 * 2 ^ env.re.radBits + 108 * env.re.len` calls) for `leafSortRankProg`.
* `SubtreeRebuild.realizes_leafAssignLoop`, `SubtreeRebuild.leafAssignLoop_spec`: uniform
  parameter-free `Realizes .exact` certificate (`work = 0`) and `Memory.FramedTriple`
  (`10 * mm.nLeaf` calls) for `leafAssignLoopProg`.

## Implementation notes

`leafSortRank_spec` derives `1 ≤ env.subBits` and `env.uLeaf.choose env.re.len < 2 ^ env.subBits`
directly from `ChooseTabRep`, and `leafAssignLoop_spec` derives `1 ≤ mm.subEntryBits` directly from
`MinimapTablesRep.subTab_eq`. Two closing unconditional `private example`s at `w = 16` exercise
`leafSortRank_spec` (unsorted `[(3, 1), (1, 0)]` for `S = {1, 3} ⊆ Fin 4` returning `subIdx = 1`,
plus the empty `uLeaf = 0, len = 0` boundary) and `leafAssignLoop_spec` (`uLeaf = nLeaf = 1`,
`len = 2`, `LP = {0}`, covering both a placed and an unplaced item record).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

/-! ## Section 1: In-Bitstream Pair Sort and `chooseTab` Subset Ranking -/

/-- `13`-word runtime environment for in-bitstream leaf pair sorting and `chooseTab` subset
ranking. -/
structure LeafSortRankEnv where
  /-- In-bitstream 4-pass pair radix-sort environment (`10` words). -/
  re : PairRadixEnv
  /-- Leaf key-ID universe size `uLeaf`. -/
  uLeaf : ℕ
  /-- Entry bit width of the persistent `chooseTab` Pascal table. -/
  subBits : ℕ
  /-- Starting bit offset of `chooseTab` inside `re.streamBase`. -/
  chooseOff : ℕ
  deriving DecidableEq

/-- Faithful `13`-word register encoding of `LeafSortRankEnv`. -/
word_enc_structure encLeafSortRankEnv : LeafSortRankEnv where
  re : encPairRadixEnv, uLeaf : wordWords, subBits : wordWords, chooseOff : wordWords

instance : WordEncoding LeafSortRankEnv := ⟨13, encLeafSortRankEnv⟩

private def leafRankStepProg : (LeafSortRankEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, r), acc) => do
    let a ← readBitsAtGenProg
      ⟨env.re.streamBase, env.re.arrBitOff + r * (env.re.keyBits + env.re.valBits),
        env.re.keyBits, env.re.w⟩
    let cOff := env.chooseOff +
      ((env.uLeaf - 1 - a) * (env.re.len + 1) + (env.re.len - r)) * env.subBits
    let c ← readBitsAtGenProg ⟨env.re.streamBase, cOff, env.subBits, env.re.w⟩
    pure (acc + c)

private def LeafRankStepPre (w : ℕ) : (LeafSortRankEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, r), acc), s =>
    let kOff := env.re.arrBitOff + r * (env.re.keyBits + env.re.valBits)
    let a := readBitsAt env.re.streamBase kOff env.re.keyBits env.re.w s.mem
    let cIdx := (env.uLeaf - 1 - a) * (env.re.len + 1) + (env.re.len - r)
    let cOff := env.chooseOff + cIdx * env.subBits
    let c := readBitsAt env.re.streamBase cOff env.subBits env.re.w s.mem
    Fits w (env.re.keyBits + env.re.valBits) ∧ Fits w kOff ∧
    BitAccessPre w ⟨env.re.streamBase, kOff, env.re.keyBits, env.re.w⟩ s ∧
    1 ≤ env.uLeaf ∧ a ≤ env.uLeaf - 1 ∧ r ≤ env.re.len ∧
    Fits w (env.re.len + 1) ∧ Fits w cIdx ∧ Fits w cOff ∧
    BitAccessPre w ⟨env.re.streamBase, cOff, env.subBits, env.re.w⟩ s ∧
    Fits w (acc + c)

private theorem realizes_leafRankStep :
    Realizes .exact leafRankStepProg WordEncoding.encode WordEncoding.encode
      LeafRankStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨⟨env, r⟩, acc⟩
    obtain ⟨hkv, hko, hkp, hu1, ha, hr, hn1, hci, hco, hcp, hacc⟩ := h
    repeat rw [clientState_readBitsAtGenProg]
    repeat rw [clientResult_readBitsAtGenProg]
    assumption

/-- Sort `env.re.len` packed `(key, val)` pairs at `env.re.arrBitOff` via
`LeafSort.pairRadixSortProg` and compute their combinatorial subset rank from `chooseTab` at
`env.chooseOff` (`≤ 40 * 2 ^ env.re.radBits + 108 * env.re.len` memory calls). -/
def leafSortRankProg (env : LeafSortRankEnv) : Memory.Prog ℕ := do
  pairRadixSortProg env.re
  forRangeFoldProg leafRankStepProg env env.re.len 0

/-- Non-exposed safety domain for `leafSortRankProg`, discharged by `leafSortRank_spec`. -/
def LeafSortRankPre (w : ℕ) (env : LeafSortRankEnv) (s : Memory.State) : Prop :=
  PairRadixSortPre w env.re s ∧
  forRangeFoldSafe leafRankStepProg LeafRankStepPre w env env.re.len 0
    ((Memory.spec 0).clientState s (pairRadixSortProg env.re))

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for `leafSortRankProg`. -/
theorem realizes_leafSortRank :
    Realizes .exact leafSortRankProg WordEncoding.encode WordEncoding.encode
      LeafSortRankPre (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg realizes_leafRankStep fun ⟨⟨_, _⟩, _⟩ _ => by
    dsimp only [leafRankStepProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega
  realize [realizes_pairRadixSort, hloop]
  all_goals
    obtain ⟨hsort, hrk⟩ := h
    first | exact hsort | exact hrk

private theorem leafRankLoop_spec {w totalBits : ℕ} {env : LeafSortRankEnv}
    {s : Memory.State} {S : Finset (Fin env.uLeaf)} (hS : S.card = env.re.len)
    (hv : PairRadixValid w totalBits env.re s)
    (hsb_pos : 1 ≤ env.subBits) (hsb_w : env.subBits ≤ w)
    (hch_bd : env.chooseOff + (env.uLeaf + 1) * (env.re.len + 1) * env.subBits ≤ totalBits)
    (hch_eq : ∀ m ≤ env.uLeaf, ∀ j ≤ env.re.len,
      readBitsAt env.re.streamBase (env.chooseOff + (m * (env.re.len + 1) + j) * env.subBits)
        env.subBits w s.mem = m.choose j)
    (hsorted : ∀ r : Fin env.re.len,
      readBitsAt env.re.streamBase
        (env.re.arrBitOff + r.val * (env.re.keyBits + env.re.valBits))
        env.re.keyBits w s.mem = (S.orderEmbOfFin hS r).val) :
    forRangeFoldSafe leafRankStepProg LeafRankStepPre w env env.re.len 0 s ∧
    Memory.FramedTriple w s (forRangeFoldProg leafRankStepProg env env.re.len 0)
      (4 * env.re.len) ∅ fun subIdx t =>
      t = s ∧ subIdx = (Cslib.BitString.subsetEquiv env.uLeaf env.re.len ⟨S, hS⟩).val := by
  let term (j : ℕ) := if hj : j < env.re.len then
    (env.uLeaf - 1 - (S.orderEmbOfFin hS ⟨j, hj⟩).val).choose (env.re.len - j) else 0
  have hrank : (Cslib.BitString.subsetEquiv env.uLeaf env.re.len ⟨S, hS⟩).val =
      ∑ j ∈ Finset.range env.re.len, term j :=
    (Cslib.BitString.subsetEquiv_val_eq_sum S hS).trans (Finset.sum_fin_eq_sum_range _)
  have hcu_lt : env.uLeaf.choose env.re.len < 2 ^ w :=
    ((hch_eq _ le_rfl _ le_rfl).symm.trans_lt (readBitsAt_lt _ _ _ _ _)).trans_le
      (Nat.pow_le_pow_right Nat.two_pos hsb_w)
  have hw_pos : 0 < w := lt_of_lt_of_le hsb_pos hsb_w
  have harr_lt : env.re.arrBitOff + env.re.len * (env.re.keyBits + env.re.valBits) < totalBits :=
    (hv.arr_le_tmp.trans ((Nat.le_add_right _ _).trans hv.tmp_le_cnt)).trans_lt
      ((Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos _) hv.cntBits_pos)).trans_le
        hv.cnt_le_totalBits)
  have hn1_le : env.re.len + 1 ≤ totalBits :=
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos env.uLeaf)).trans
      (Nat.le_mul_of_pos_right _ hsb_pos)).trans ((Nat.le_add_left _ _).trans hch_bd)
  refine forRangeFoldProg_framed (fun k acc t => t = s ∧ acc = ∑ j ∈ Finset.range k, term j)
    ⟨rfl, by simp only [Finset.range_zero, Finset.sum_empty]⟩
    (fun r hr acc t ⟨ht, hacc⟩ _ => ?_) (fun _ _ ⟨ht, hacc⟩ _ => ⟨ht, hacc.trans hrank.symm⟩)
  subst t
  let a := (S.orderEmbOfFin hS ⟨r, hr⟩).val
  have ha_lt : a < env.uLeaf := (S.orderEmbOfFin hS ⟨r, hr⟩).isLt
  have ha_rd : readBitsAt env.re.streamBase
      (env.re.arrBitOff + r * (env.re.keyBits + env.re.valBits))
      env.re.keyBits w s.mem = a := hsorted ⟨r, hr⟩
  have hk_end : env.re.arrBitOff + r * (env.re.keyBits + env.re.valBits) +
      (env.re.keyBits + env.re.valBits) < totalBits := by stride_omega
  have hc_idx : (env.uLeaf - 1 - a) * (env.re.len + 1) + (env.re.len - r) <
      (env.uLeaf + 1) * (env.re.len + 1) := by stride_omega
  have hc_end : env.chooseOff + ((env.uLeaf - 1 - a) * (env.re.len + 1) + (env.re.len - r)) *
      env.subBits + env.subBits ≤ totalBits := by stride_omega
  have hc_le := Nat.le_mul_of_pos_right
    ((env.uLeaf - 1 - a) * (env.re.len + 1) + (env.re.len - r)) hsb_pos
  have hc_rd := hch_eq (env.uLeaf - 1 - a) (by omega) (env.re.len - r) (by omega)
  have hsum_eq : acc + (env.uLeaf - 1 - a).choose (env.re.len - r) =
      ∑ j ∈ Finset.range (r + 1), term j := by
    rw [hacc, Finset.sum_range_succ, show term r = _ from dite_eq_left hr]
  have hsum_lt : Fits w (acc + (env.uLeaf - 1 - a).choose (env.re.len - r)) :=
    ((hsum_eq.trans_le (Finset.sum_le_sum_of_subset (Finset.range_mono hr))).trans_eq
      hrank.symm).trans_lt
        ((Cslib.BitString.subsetEquiv env.uLeaf env.re.len ⟨S, hS⟩).isLt.trans hcu_lt)
  have hfr := hv.stream_le_frontier
  refine ⟨?_, ?_⟩
  · dsimp only [LeafRankStepPre, BitAccessPre]
    rw [hv.w_eq, ha_rd, hc_rd]
    have hft := hv.fits_totalBits
    exact ⟨by fits, by fits,
      ⟨totalBits, rfl, hw_pos, hv.keyBits_le, by omega, hfr⟩,
      by omega, by omega, hr.le, by fits, by fits, by fits,
      ⟨totalBits, rfl, hw_pos, hsb_w, by omega, hfr⟩, hsum_lt⟩
  · dsimp only [leafRankStepProg]
    rw [hv.w_eq]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 2) hw_pos _ _ _ (by omega) hfr ?_
    rw [ha_rd]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 0) hw_pos _ _ _ (by omega) hfr ?_
    rw [hc_rd]
    exact Memory.FramedTriple.pure ⟨rfl, hsum_eq⟩

/-- Framed specification for `leafSortRankProg`: sorts `env.re.len` packed `(key, val)` pairs whose
distinct keys lie in `S` (`S.card = env.re.len`) in nondecreasing key order and returns
`(Cslib.BitString.subsetEquiv env.uLeaf env.re.len ⟨S, hS⟩).val` together with
`PairRadixSortPost`, in at most `40 * 2 ^ env.re.radBits + 108 * env.re.len` memory operations.
Both `1 ≤ env.subBits` and `env.uLeaf.choose env.re.len < 2 ^ env.subBits` are derived from
`hch`. -/
theorem leafSortRank_spec {w totalBits : ℕ} {env : LeafSortRankEnv}
    {mm : MinimapEnv} {l : MinimapReplaceLayout} {s₀ : Memory.State}
    {S : Finset (Fin env.uLeaf)} (hS : S.card = env.re.len)
    (hv : PairRadixValid w totalBits env.re s₀) (hwf₀ : Memory.WellFormed w s₀)
    (hmm_w : mm.w = w) (hmm_sb : mm.streamBase = env.re.streamBase)
    (hmm_u : mm.uLeaf = env.uLeaf) (hmm_n : mm.nLeaf = env.re.len)
    (hsb_eq : l.subBits = env.subBits) (hsb_w : env.subBits ≤ w)
    (hch : ChooseTabRep mm l env.chooseOff s₀.mem)
    (hch_bd : env.chooseOff + (env.uLeaf + 1) * (env.re.len + 1) * env.subBits ≤ totalBits)
    (hch_disj : env.chooseOff + (env.uLeaf + 1) * (env.re.len + 1) * env.subBits ≤
        env.re.arrBitOff ∨
      env.re.cntBitOff + 2 ^ env.re.radBits * env.re.cntBits ≤ env.chooseOff)
    (keys : Fin env.re.len → Fin env.uLeaf) (vals : Fin env.re.len → ℕ)
    (hkeys_inj : Function.Injective keys) (hkeys_mem : ∀ i, keys i ∈ S)
    (horig : ∀ i : Fin env.re.len,
      readPairAt env.re.streamBase env.re.arrBitOff env.re.keyBits env.re.valBits w s₀.mem
        i.val = ((keys i).val, vals i)) :
    LeafSortRankPre w env s₀ ∧
    Memory.FramedTriple w s₀ (leafSortRankProg env)
      (40 * 2 ^ env.re.radBits + 108 * env.re.len)
      (Set.Ico env.re.streamBase (env.re.streamBase + packedWords totalBits 1 w))
      fun subIdx s' =>
        subIdx = (Cslib.BitString.subsetEquiv env.uLeaf env.re.len ⟨S, hS⟩).val ∧
        PairRadixSortPost w env.re s₀ (fun i => ((keys i).val, vals i)) s' := by
  obtain ⟨hsort_pre, hsort_ft⟩ := pairRadixSort_spec (w := w) hv hwf₀
    (fun i => ((keys i).val, vals i)) horig
  obtain ⟨⟨⟩, s₁, -, hs₁, hsort_eq, -, hp₁⟩ := hsort_ft.exists_eq
  obtain ⟨τ, hmem₁, hmono₁⟩ := hp₁.perm_sorted
  have hch₁ : ChooseTabRep mm l env.chooseOff s₁.mem :=
    hch.congr fun off wd hlo hhi => by
      rw [hmm_w, hmm_sb]
      rw [hmm_u, hmm_n, hsb_eq] at hhi
      exact hp₁.outside_eq off wd (by omega)
  have hord : (fun r => keys (τ r)) = S.orderEmbOfFin hS :=
    Finset.orderEmbOfFin_unique hS (fun r => hkeys_mem (τ r)) fun a b hab =>
      lt_of_le_of_ne (show keys (τ a) ≤ keys (τ b) from hmono₁ a b hab.le)
        fun heq => hab.ne (τ.injective (hkeys_inj heq))
  obtain ⟨hrk_pre, hrk_ft⟩ := leafRankLoop_spec (w := w) hS
    (hv.of_frontier hp₁.frontier_eq.symm.le) (hsb_eq ▸ hch.subBits_pos) hsb_w hch_bd
    (fun m hm j hj => by
      have hc := hch₁.choose_eq m (hmm_u.symm ▸ hm) j (hmm_n.symm ▸ hj)
      rwa [hmm_sb, hmm_n, hsb_eq, hmm_w] at hc)
    (fun r => (congrArg Prod.fst (hmem₁ r)).trans (congrArg Fin.val (congrFun hord r)))
  refine ⟨⟨hsort_pre, hs₁.symm ▸ hrk_pre⟩, ?_⟩
  dsimp only [leafSortRankProg]
  exact (hsort_eq.call_eq subset_rfl (hrk_ft.frame_mono (Set.empty_subset _))).mono
    (by omega) fun _ _ ⟨ht, hsub⟩ => ⟨hsub, ht.symm ▸ hp₁⟩

/-! ## Section 2: Matched Leaf Slot-Code Assignment Loop -/

/-- `16`-word runtime environment for `leafAssignLoopProg`, bundling the target `ItemBufEnv` with
the `subTab` lookup geometry, packed `(id, itemIdx)` pair array, and slot-code prefix fields. -/
structure LeafAssignEnv where
  /-- Target packed subtree-item buffer (`5` words). -/
  buf : ItemBufEnv
  /-- Leaf key-ID universe size `uLeaf`. -/
  uLeaf : ℕ
  /-- Leaf slot capacity `nLeaf` (number of packed pairs to process). -/
  nLeaf : ℕ
  /-- Entry bit width of `subTab`. -/
  subEntryBits : ℕ
  /-- Starting bit offset of `subTab` inside `buf.streamBase`. -/
  subTabOff : ℕ
  /-- Starting bit offset of the packed `(id, itemIdx)` pair array inside `buf.streamBase`. -/
  arrBitOff : ℕ
  /-- Bit width of each packed leaf ID key. -/
  idBits : ℕ
  /-- Bit width of each packed item-index value. -/
  ptrBits : ℕ
  /-- Per-component slot-code shift width `qB`. -/
  qB : ℕ
  /-- Leaf level component stored in each packed slot code. -/
  depth : ℕ
  /-- Relative leaf index component stored in each packed slot code. -/
  rLeaf : ℕ
  /-- Combinatorial `subsetEquiv` rank of the leaf's active ID subset. -/
  subIdx : ℕ
  deriving DecidableEq

/-- Faithful `16`-word register encoding of `LeafAssignEnv`. -/
word_enc_structure encLeafAssignEnv : LeafAssignEnv where
  buf : encItemBufEnv, uLeaf : wordWords, nLeaf : wordWords, subEntryBits : wordWords,
  subTabOff : wordWords, arrBitOff : wordWords, idBits : wordWords, ptrBits : wordWords,
  qB : wordWords, depth : wordWords, rLeaf : wordWords, subIdx : wordWords

instance : WordEncoding LeafAssignEnv := ⟨16, encLeafAssignEnv⟩

private def leafAssignStepProg : LeafAssignEnv × ℕ → Memory.Prog Unit
  | (e, i) => do
    let pOff := e.arrBitOff + i * (e.idBits + e.ptrBits)
    let idK ← readBitsAtGenProg ⟨e.buf.streamBase, pOff, e.idBits, e.buf.w⟩
    let k ← readBitsAtGenProg ⟨e.buf.streamBase, pOff + e.idBits, e.ptrBits, e.buf.w⟩
    let sOff := e.subTabOff + (e.subIdx * e.uLeaf + idK) * e.subEntryBits
    let entry ← readBitsAtGenProg ⟨e.buf.streamBase, sOff, e.subEntryBits, e.buf.w⟩
    let code ← packSlotCodeGenProg ⟨e.qB, e.depth, e.rLeaf, (entry - 1) / e.nLeaf⟩
    writeItemNewCodeGenProg ((e.buf, k), code)

private def LeafAssignStepPre (w : ℕ) : LeafAssignEnv × ℕ → Memory.State → Prop
  | (e, i), s =>
    let pOff := e.arrBitOff + i * (e.idBits + e.ptrBits)
    let idK := readBitsAt e.buf.streamBase pOff e.idBits e.buf.w s.mem
    let k := readBitsAt e.buf.streamBase (pOff + e.idBits) e.ptrBits e.buf.w s.mem
    let sIdx := e.subIdx * e.uLeaf + idK
    let sOff := e.subTabOff + sIdx * e.subEntryBits
    let entry := readBitsAt e.buf.streamBase sOff e.subEntryBits e.buf.w s.mem
    Fits w (e.idBits + e.ptrBits) ∧ Fits w (pOff + e.idBits) ∧
    BitAccessPre w ⟨e.buf.streamBase, pOff, e.idBits, e.buf.w⟩ s ∧
    BitAccessPre w ⟨e.buf.streamBase, pOff + e.idBits, e.ptrBits, e.buf.w⟩ s ∧
    Fits w sIdx ∧ Fits w sOff ∧
    BitAccessPre w ⟨e.buf.streamBase, sOff, e.subEntryBits, e.buf.w⟩ s ∧
    1 ≤ entry ∧ e.nLeaf ≠ 0 ∧
    Fits w (packSlotCode e.qB e.depth e.rLeaf ((entry - 1) / e.nLeaf)) ∧
    ReadItemTuplePre w (e.buf, k) s

private theorem realizes_leafAssignStep :
    Realizes .exact leafAssignStepProg WordEncoding.encode WordEncoding.encode
      LeafAssignStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_packSlotCodeGen, realizes_writeItemNewCodeGen]
  all_goals
    rcases d with ⟨e, i⟩
    obtain ⟨hip, hvo, hkp, hvp, hsi, hso, hsp, hent1, hnl, hcode, hwr⟩ := h
    try rw [packSlotCodeGenProg_eq_pure, StateTransitionSpec.clientState_pure]
    repeat rw [clientState_readBitsAtGenProg]
    repeat rw [clientResult_readBitsAtGenProg]
    have hpo : Fits w (e.arrBitOff + i * (e.idBits + e.ptrBits)) := by fits
    assumption

/-- For each `i < e.nLeaf`, read the packed `(idK, k)` pair at `e.arrBitOff`, look up `idK`'s
matched slot in `subTab` at row `e.subIdx`, and write `packSlotCode e.qB e.depth e.rLeaf slot`
into field `f1` of item record `k` in `e.buf` (`10 * e.nLeaf` memory calls). -/
def leafAssignLoopProg (e : LeafAssignEnv) : Memory.Prog Unit :=
  forRangeProg leafAssignStepProg e e.nLeaf

/-- Non-exposed safety domain for `leafAssignLoopProg`, discharged by `leafAssignLoop_spec`. -/
def LeafAssignLoopPre (w : ℕ) (e : LeafAssignEnv) (s : Memory.State) : Prop :=
  forRangeSafe leafAssignStepProg LeafAssignStepPre w e e.nLeaf s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for `leafAssignLoopProg`. -/
theorem realizes_leafAssignLoop :
    Realizes .exact leafAssignLoopProg WordEncoding.encode WordEncoding.encode
      LeafAssignLoopPre (fun _ _ => 0) := by
  have hloop := realizes_forRangeProg realizes_leafAssignStep fun ⟨_, _⟩ _ => by
    dsimp only [leafAssignStepProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega
  realize [hloop]
  exact h

private structure LeafAssignInv {len : ℕ} (w : ℕ) (e : LeafAssignEnv)
    (kOf : Fin e.nLeaf → Fin len) (slotOf : Fin e.nLeaf → ℕ)
    (s₀ : Memory.State) (m : ℕ) (t : Memory.State) : Prop where
  frontier_eq : t.frontier = s₀.frontier
  wf : Memory.WellFormed w t
  done : ∀ i : Fin e.nLeaf, i.val < m →
    readItemTuple e.buf t.mem (kOf i).val =
      { readItemTuple e.buf s₀.mem (kOf i).val with
        f1 := packSlotCode e.qB e.depth e.rLeaf (slotOf i) }
  untouched : ∀ k : Fin len, (∀ i : Fin e.nLeaf, i.val < m → kOf i ≠ k) →
    readItemTuple e.buf t.mem k.val = readItemTuple e.buf s₀.mem k.val
  outside_eq : ∀ off wd,
    (off + wd ≤ e.buf.itemsBitOff ∨ e.buf.itemsBitOff + len * e.buf.stride ≤ off) →
    readBitsAt e.buf.streamBase off wd w t.mem = readBitsAt e.buf.streamBase off wd w s₀.mem

private theorem leafAssignLoop_raw {w totalBits len : ℕ} {e : LeafAssignEnv}
    {s₀ : Memory.State} (hval : ItemBufValid w totalBits len e.buf s₀)
    (hwf₀ : Memory.WellFormed w s₀)
    (hseb_pos : 1 ≤ e.subEntryBits)
    (hid_w : e.idBits ≤ w) (hpb_w : e.ptrBits ≤ w) (hseb_w : e.subEntryBits ≤ w)
    (harr_bd : e.arrBitOff + e.nLeaf * (e.idBits + e.ptrBits) ≤ e.buf.itemsBitOff)
    (hsub_bd : e.subTabOff + (e.subIdx + 1) * e.uLeaf * e.subEntryBits ≤ e.buf.itemsBitOff)
    (kOf : Fin e.nLeaf → Fin len) (idOf : Fin len → Fin e.uLeaf) (slotOf : Fin e.nLeaf → ℕ)
    (hk_inj : Function.Injective kOf)
    (hpair : ∀ i : Fin e.nLeaf,
      readPairAt e.buf.streamBase e.arrBitOff e.idBits e.ptrBits w s₀.mem i.val =
        ((idOf (kOf i)).val, (kOf i).val))
    (hsub : ∀ i : Fin e.nLeaf,
      let ent := readBitsAt e.buf.streamBase
        (e.subTabOff + (e.subIdx * e.uLeaf + (idOf (kOf i)).val) * e.subEntryBits)
        e.subEntryBits w s₀.mem
      1 ≤ ent ∧ (ent - 1) / e.nLeaf = slotOf i)
    (hcode : ∀ i : Fin e.nLeaf,
      packSlotCode e.qB e.depth e.rLeaf (slotOf i) < 2 ^ e.buf.fieldBits) :
    LeafAssignLoopPre w e s₀ ∧
    Memory.FramedTriple w s₀ (leafAssignLoopProg e) (10 * e.nLeaf)
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w))
      fun _ t => LeafAssignInv w e kOf slotOf s₀ e.nLeaf t := by
  obtain ⟨hew, hfb_pos, hfb_w, hst, hbd, hfit, hfr⟩ := hval
  have hw_pos : 0 < w := lt_of_lt_of_le hfb_pos hfb_w
  refine forRangeProg_framed (LeafAssignInv w e kOf slotOf s₀)
    ⟨rfl, hwf₀, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ _ => rfl⟩
    (fun i hi t hinv _ => ?_) (fun _ hinv _ => hinv)
  let iF : Fin e.nLeaf := ⟨i, hi⟩
  have hk_lt := (kOf iF).isLt
  have hit_lt : e.buf.itemsBitOff < totalBits :=
    (Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.zero_lt_of_lt hk_lt) (by omega))).trans_le hbd
  have hfrt := hfr.trans_eq hinv.frontier_eq.symm
  have hp_end : e.arrBitOff + i * (e.idBits + e.ptrBits) + (e.idBits + e.ptrBits) ≤
      e.buf.itemsBitOff := by stride_omega
  have hid_lt := (idOf (kOf iF)).isLt
  have hs_idx : e.subIdx * e.uLeaf + (idOf (kOf iF)).val < (e.subIdx + 1) * e.uLeaf := by
    stride_omega
  have hs_end : e.subTabOff + (e.subIdx * e.uLeaf + (idOf (kOf iF)).val) * e.subEntryBits +
      e.subEntryBits ≤ e.buf.itemsBitOff := by stride_omega
  have hs_le := Nat.le_mul_of_pos_right (e.subIdx * e.uLeaf + (idOf (kOf iF)).val) hseb_pos
  have hid_rd := (hinv.outside_eq (e.arrBitOff + i * (e.idBits + e.ptrBits)) e.idBits
    (Or.inl (by omega))).trans (congrArg Prod.fst (hpair iF))
  have hk_rd := (hinv.outside_eq (e.arrBitOff + i * (e.idBits + e.ptrBits) + e.idBits) e.ptrBits
    (Or.inl (by omega))).trans (congrArg Prod.snd (hpair iF))
  dsimp only at hid_rd hk_rd
  have he_eq := hinv.outside_eq _ e.subEntryBits (Or.inl hs_end)
  obtain ⟨hent1, hent_div⟩ := hsub iF
  obtain ⟨hwr_pre, hwr_ft⟩ := writeItemNewCode_framedTriple (w := w)
    ⟨hew, hfb_pos, hfb_w, hst, hbd, hfit, hfrt⟩ (kOf iF).isLt hinv.wf (hcode iF)
  refine ⟨?_, ?_⟩
  · dsimp only [LeafAssignStepPre, BitAccessPre]
    rw [hew, hid_rd, hk_rd, he_eq, hent_div]
    exact ⟨by fits, by fits,
      ⟨totalBits, rfl, hw_pos, hid_w, by omega, hfrt⟩,
      ⟨totalBits, rfl, hw_pos, hpb_w, by omega, hfrt⟩,
      by fits, by fits,
      ⟨totalBits, rfl, hw_pos, hseb_w, by omega, hfrt⟩, hent1, by omega,
      (hcode iF).trans_le (Nat.pow_le_pow_right Nat.two_pos hfb_w), hwr_pre⟩
  · dsimp only [leafAssignStepProg]
    rw [hew]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 8) hw_pos _ _ _ (by omega) hfrt ?_
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 6) hw_pos _ _ _ (by omega) hfrt ?_
    rw [hid_rd, hk_rd]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hw_pos _ _ _ (by omega) hfrt ?_
    rw [he_eq, hent_div, packSlotCodeGenProg_eq_pure, pure_bind]
    refine hwr_ft.mono le_rfl fun _ t' hp => ⟨hp.frontier_eq.trans hinv.frontier_eq, hp.wf,
      fun j hj => ?_, fun k hne => (hp.other_eq _ fun he =>
        hne iF (Nat.lt_succ_self i) (Fin.ext he.symm)).trans
        (hinv.untouched k fun j hj => hne j (Nat.lt_succ_of_lt hj)), fun off wd hd => ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
      · exact (hp.other_eq _ fun he => hlt.ne (congrArg Fin.val (hk_inj (Fin.ext he)))).trans
          (hinv.done j hlt)
      · obtain rfl : j = iF := Fin.ext heq
        exact hp.self_eq.trans (by
          rw [hinv.untouched (kOf iF) fun q hq he => hq.ne (congrArg Fin.val (hk_inj he))])
    · refine (hp.outside_eq off wd ?_).trans (hinv.outside_eq off wd hd)
      dsimp only [itemSlotBitOff]
      stride_omega

/-- Postcondition of `leafAssignLoop_spec` after assigning packed `DynamicMatching.matching` slot
codes into field `f1` for every placed item `k ∈ LP`. -/
structure LeafAssignLoopPost {len : ℕ} (w : ℕ) (buf : ItemBufEnv) (mm : MinimapEnv)
    (qB depth rLeaf : ℕ) (scheme : DynamicMatching.Scheme mm.uLeaf mm.nLeaf)
    (LP : Finset (Fin len)) (idOf : Fin len → Fin mm.uLeaf)
    (hS : (LP.image idOf).card = mm.nLeaf) (s₀ t : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s₀`. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- Every placed item `k ∈ LP` has field `f1` updated to its packed matched slot code. -/
  placed_eq : ∀ (k : Fin len) (hk : k ∈ LP),
    let b := DynamicMatching.matching scheme (LP.image idOf) hS.le
      ⟨idOf k, Finset.mem_image_of_mem idOf hk⟩
    readItemTuple buf t.mem k.val =
      { readItemTuple buf s₀.mem k.val with f1 := packSlotCode qB depth rLeaf b.val }
  /-- Every unplaced item `k ∉ LP` in `[0, len)` is unchanged. -/
  unplaced_eq : ∀ k : Fin len, k ∉ LP →
    readItemTuple buf t.mem k.val = readItemTuple buf s₀.mem k.val
  /-- Every bitstream slice disjoint from `[buf.itemsBitOff, buf.itemsBitOff + len * buf.stride)`
  is unchanged from `s₀.mem`. -/
  outside_eq : ∀ off wd,
    (off + wd ≤ buf.itemsBitOff ∨ buf.itemsBitOff + len * buf.stride ≤ off) →
    readBitsAt buf.streamBase off wd w t.mem = readBitsAt buf.streamBase off wd w s₀.mem

/-- Framed specification for `leafAssignLoopProg` (`10 * mm.nLeaf` memory calls) over any
permutation `τ` of `LP.orderEmbOfFin hLP_card` packed at `arrBitOff`, with both `mmLookupEndOff mm`
and the pair array ending at or before `buf.itemsBitOff`. Derives `1 ≤ mm.subEntryBits` and
`mm.subEntryBits ≤ w` directly from `htab`. -/
theorem leafAssignLoop_spec {w totalBits len X arrBitOff idBits ptrBits qB depth rLeaf : ℕ}
    {buf : ItemBufEnv} {mm : MinimapEnv} {scheme : DynamicMatching.Scheme mm.uLeaf mm.nLeaf}
    {s₀ : Memory.State} {LP : Finset (Fin len)} {idOf : Fin len → Fin mm.uLeaf}
    (hval : ItemBufValid w totalBits len buf s₀) (hwf₀ : Memory.WellFormed w s₀)
    (hmm_w : mm.w = w) (hmm_sb : mm.streamBase = buf.streamBase)
    (htab : MinimapTablesRep mm X scheme s₀.mem)
    (hid_w : idBits ≤ w) (hpb_w : ptrBits ≤ w)
    (harr_bd : arrBitOff + mm.nLeaf * (idBits + ptrBits) ≤ buf.itemsBitOff)
    (hlkp_bd : mmLookupEndOff mm ≤ buf.itemsBitOff)
    (hLP_card : LP.card = mm.nLeaf) (hS : (LP.image idOf).card = mm.nLeaf)
    (τ : Equiv.Perm (Fin mm.nLeaf))
    (hpair : ∀ i : Fin mm.nLeaf,
      let k := LP.orderEmbOfFin hLP_card (τ i)
      readPairAt buf.streamBase arrBitOff idBits ptrBits w s₀.mem i.val = ((idOf k).val, k.val))
    (hcode : ∀ sl < mm.nLeaf, packSlotCode qB depth rLeaf sl < 2 ^ buf.fieldBits) :
    let subF := Cslib.BitString.subsetEquiv mm.uLeaf mm.nLeaf ⟨LP.image idOf, hS⟩
    let e : LeafAssignEnv := ⟨buf, mm.uLeaf, mm.nLeaf, mm.subEntryBits, mm.subTabOff,
      arrBitOff, idBits, ptrBits, qB, depth, rLeaf, subF.val⟩
    LeafAssignLoopPre w e s₀ ∧
    Memory.FramedTriple w s₀ (leafAssignLoopProg e) (10 * mm.nLeaf)
      (Set.Ico buf.streamBase (buf.streamBase + packedWords totalBits 1 w))
      fun _ t => LeafAssignLoopPost w buf mm qB depth rLeaf scheme LP idOf hS s₀ t := by
  intro subF e
  let kOf (i : Fin mm.nLeaf) : Fin len := LP.orderEmbOfFin hLP_card (τ i)
  let slotOf (i : Fin mm.nLeaf) : ℕ := (DynamicMatching.matching scheme (LP.image idOf) hS.le
    ⟨idOf (kOf i), Finset.mem_image_of_mem idOf (LP.orderEmbOfFin_mem hLP_card (τ i))⟩).val
  have hsub (i : Fin mm.nLeaf) :
      let ent := readBitsAt buf.streamBase (mm.subTabOff +
        (subF.val * mm.uLeaf + (idOf (kOf i)).val) * mm.subEntryBits) mm.subEntryBits w s₀.mem
      1 ≤ ent ∧ (ent - 1) / mm.nLeaf = slotOf i := by
    have hst := htab.subTab_eq (Cslib.BitString.subsetEquiv mm.uLeaf mm.nLeaf ⟨LP.image idOf, hS⟩)
      (idOf (kOf i))
    dsimp only at hst
    rw [Equiv.symm_apply_apply, dite_eq_left (Finset.mem_image_of_mem idOf
      (LP.orderEmbOfFin_mem hLP_card (τ i))), hmm_sb, hmm_w] at hst
    dsimp only [subF, slotOf] at hst ⊢
    rw [hst]
    refine ⟨Nat.le_add_right_of_le (Nat.le_add_right 1 _), ?_⟩
    rw [Nat.add_assoc 1, Nat.add_sub_cancel_left]
    stride_omega
  have hseb_pos : 1 ≤ mm.subEntryBits := Nat.pos_of_ne_zero fun h0 => by
    have hlt := (hsub ⟨0, htab.nLeaf_pos⟩).1.trans_lt (readBitsAt_lt _ _ _ _ _)
    exact Nat.lt_irrefl 1 (by rwa [h0, pow_zero] at hlt)
  have hsub_bd : mm.subTabOff + (subF.val + 1) * mm.uLeaf * mm.subEntryBits ≤ buf.itemsBitOff :=
    htab.subTabOff_eq.symm ▸ (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ subF.isLt)) _).trans hlkp_bd
  obtain ⟨hpre, hft⟩ := leafAssignLoop_raw (w := w) (e := e) hval hwf₀ hseb_pos hid_w hpb_w
    (hmm_w ▸ htab.subEntryBits_le_w) harr_bd hsub_bd kOf idOf slotOf
    ((LP.orderEmbOfFin hLP_card).injective.comp τ.injective) hpair hsub
    (fun _ => hcode _ (Fin.isLt _))
  refine ⟨hpre, hft.mono le_rfl fun _ _ hp => ⟨hp.frontier_eq, hp.wf, fun k hk => ?_,
    fun k hk => hp.untouched k fun i _ he => hk (he ▸ LP.orderEmbOfFin_mem hLP_card (τ i)),
    hp.outside_eq⟩⟩
  let j := (LP.orderIsoOfFin hLP_card).symm ⟨k, hk⟩
  have hkj : kOf (τ.symm j) = k := by
    rw [show kOf (τ.symm j) = LP.orderEmbOfFin hLP_card (τ (τ.symm j)) from rfl,
      τ.apply_symm_apply, ← Finset.coe_orderIsoOfFin_apply,
      (LP.orderIsoOfFin hLP_card).apply_symm_apply]
  have hsl : slotOf (τ.symm j) = (DynamicMatching.matching scheme (LP.image idOf) hS.le
      ⟨idOf k, Finset.mem_image_of_mem idOf hk⟩).val :=
    congrArg (fun x => (DynamicMatching.matching scheme (LP.image idOf) hS.le x).val)
      (Subtype.ext (congrArg idOf hkj))
  simpa only [hkj, hsl] using hp.done (τ.symm j) (τ.symm j).isLt

/-! ## Section 3: Non-Vacuity Witnesses -/

/-- Unconditional concrete witness at `w = 16` exercising `leafSortRank_spec` on unsorted pairs
`[(3, 1), (1, 0)]` for `S = {1, 3} ⊆ Fin 4` (returning `subIdx = 1`) and on the empty
`uLeaf = 0, len = 0` boundary (returning `subIdx = 0`). -/
private example :
    let mem : ℕ → ℕ := fun a =>
      if a = 0 then 4097 else if a = 1 then 8449 else if a = 2 then 13073
      else if a = 3 then 1601 else if a = 4 then 15 else 0
    let s : Memory.State := ⟨mem, 16⟩
    let env : LeafSortRankEnv := ⟨⟨16, 0, 2, 2, 1, 1, 2, 64, 70, 76⟩, 4, 4, 0⟩
    let env0 : LeafSortRankEnv := ⟨⟨16, 0, 0, 2, 1, 1, 2, 64, 70, 76⟩, 0, 4, 0⟩
    let keys : Fin 2 → Fin 4 := fun i => if i.val = 0 then 3 else 1
    let vals : Fin 2 → ℕ := fun i => if i.val = 0 then 1 else 0
    LeafSortRankPre 16 env s ∧
    Memory.FramedTriple 16 s (leafSortRankProg env) 296
      (Set.Ico 0 (0 + packedWords 80 1 16))
      (fun subIdx s' => subIdx = 1 ∧
        PairRadixSortPost 16 env.re s (fun i => ((keys i).val, vals i)) s') ∧
    LeafSortRankPre 16 env0 s ∧
    Memory.FramedTriple 16 s (leafSortRankProg env0) 80
      (Set.Ico 0 (0 + packedWords 80 1 16))
      (fun subIdx _ => subIdx = 0) := by
  intro mem s env env0 keys vals
  let S : Finset (Fin 4) := {1, 3}
  have hwf : Memory.WellFormed 16 s := ⟨by decide, fun a => by
    dsimp only [s, mem]
    split_ifs <;> decide⟩
  let l : MinimapReplaceLayout := ⟨4, 2, 0, 0, 0⟩
  let mm : MinimapEnv := ⟨16, 0, 4, 2, 1, 4, 4, 0, 0⟩
  let mm0 : MinimapEnv := ⟨16, 0, 0, 0, 1, 4, 4, 0, 0⟩
  have hch : ChooseTabRep mm l 0 s.mem := ⟨fun m hm j hj =>
    (by decide : ∀ (m : Fin 5) (j : Fin 3),
      readBitsAt 0 (0 + (m.val * 3 + j.val) * 4) 4 16 mem = m.val.choose j.val)
      ⟨m, Nat.lt_succ_of_le hm⟩ ⟨j, Nat.lt_succ_of_le hj⟩⟩
  have hS : S.card = 2 := by decide
  have hemb : (fun r : Fin 2 => if r.val = 0 then (1 : Fin 4) else 3) = S.orderEmbOfFin hS :=
    Finset.orderEmbOfFin_unique hS (by decide) fun a b hab =>
      (by decide : ∀ x y : Fin 2, x < y →
        (if x.val = 0 then (1 : Fin 4) else 3) < (if y.val = 0 then 1 else 3)) a b hab
  have hrk1 : (Cslib.BitString.subsetEquiv 4 2 ⟨S, hS⟩).val = 1 := by
    rw [Cslib.BitString.subsetEquiv_val_eq_sum, Fin.sum_univ_two,
      ← congrFun hemb 0, ← congrFun hemb 1]
    decide
  obtain ⟨hpre, hft⟩ := leafSortRank_spec (w := 16) (totalBits := 80) (env := env)
    (mm := mm) (l := l) hS
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩
    hwf rfl rfl rfl rfl rfl (by decide) hch (by decide) (Or.inl (by decide))
    keys vals (fun a b hab => (by decide : ∀ x y : Fin 2, keys x = keys y → x = y) a b hab)
    (by decide) (by decide)
  have hch0 : ChooseTabRep mm0 l 0 s.mem := ⟨fun m hm j hj => by
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    decide⟩
  obtain ⟨hpre0, hft0⟩ := leafSortRank_spec (w := 16) (totalBits := 80) (env := env0)
    (mm := mm0) (l := l) (S := ∅) Finset.card_empty
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩
    hwf rfl rfl rfl rfl rfl (by decide) hch0 (by decide) (Or.inl (by decide))
    Fin.elim0 Fin.elim0 (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0)
  exact ⟨hpre, hft.mono le_rfl fun _ _ ⟨hr, hp⟩ => ⟨hr.trans hrk1, hp⟩,
    hpre0, hft0.mono le_rfl fun _ _ ⟨hr, _⟩ =>
      hr.trans (Nat.lt_one_iff.mp (Nat.choose_zero_right 0 ▸
        (Cslib.BitString.subsetEquiv 0 0 ⟨∅, Finset.card_empty⟩).isLt))⟩

/-- Unconditional concrete witness at `w = 16` exercising `leafAssignLoop_spec` at
`uLeaf = nLeaf = 1`, `len = 2`, `LP = {0}` (one placed item and one unplaced item). -/
private example :
    let mem : ℕ → ℕ := fun a => if a = 0 then 273 else 0
    let s : Memory.State := ⟨mem, 16⟩
    let buf : ItemBufEnv := ⟨16, 0, 32, 4, 25⟩
    let mm : MinimapEnv := ⟨16, 0, 1, 1, 1, 4, 4, 0, 8⟩
    let scheme : DynamicMatching.Scheme 1 1 := fun _ => Equiv.refl _
    let LP : Finset (Fin 2) := {0}
    let idOf : Fin 2 → Fin 1 := fun _ => 0
    let hS : (LP.image idOf).card = 1 := by decide
    let e : LeafAssignEnv := ⟨buf, 1, 1, 4, 8, 16, 1, 1, 1, 1, 0,
      (Cslib.BitString.subsetEquiv 1 1 ⟨LP.image idOf, hS⟩).val⟩
    LeafAssignLoopPre 16 e s ∧
    Memory.FramedTriple 16 s (leafAssignLoopProg e) 10
      (Set.Ico 0 (0 + packedWords 96 1 16))
      (fun _ t => LeafAssignLoopPost 16 buf mm 1 1 0 scheme LP idOf hS s t) := by
  intro mem s _ mm scheme LP idOf hS _
  have hwf : Memory.WellFormed 16 s := ⟨by decide, fun a => by
    dsimp only [s, mem]
    split_ifs <;> decide⟩
  have hsp : Spillover.spillUniv 1 1 = 1 := by
    dsimp only [Spillover.spillUniv]
    rw [Nat.add_sub_cancel_left, Nat.div_self (Nat.two_pow_pos _)]
  have htab : MinimapTablesRep mm 1 scheme s.mem :=
    ⟨⟨le_rfl, le_rfl, hsp.symm, le_rfl, by
        dsimp only [mm, Minimap.headerUniv]
        rw [hsp]
        decide,
      by decide, by decide, rfl⟩,
     fun r hr => (by decide : ∀ r : Fin 2, readBitsAt 0 (0 + r.val * 4) 4 16 mem = 1 ^ r.val)
       ⟨r, Nat.lt_succ_of_le hr⟩,
     fun subIdx u => by
       intro S
       have hu : u ∈ S.val :=
         Finset.eq_univ_of_card S.val (S.property.trans (Fintype.card_fin 1).symm) ▸
           Finset.mem_univ u
       have hs0 : subIdx.val = 0 := Nat.lt_one_iff.mp (Nat.choose_self 1 ▸ subIdx.isLt)
       have hu0 : u.val = 0 := Nat.lt_one_iff.mp u.isLt
       have hr0 : ((S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩).val = 0 :=
         Nat.lt_one_iff.mp (Fin.isLt _)
       have hm0 : (DynamicMatching.matching scheme S.val S.property.le ⟨u, hu⟩).val = 0 :=
         Nat.lt_one_iff.mp (Fin.isLt _)
       rw [dite_eq_left hu, hs0, hu0, hr0, hm0]
       decide⟩
  have hLP : LP.card = 1 := by decide
  exact leafAssignLoop_spec (w := 16) (totalBits := 96) (arrBitOff := 16) (idBits := 1)
    (ptrBits := 1) (qB := 1) (depth := 1) (rLeaf := 0)
    ⟨rfl, by decide, by decide, rfl, by decide, by decide, by decide⟩ hwf rfl rfl htab
    (by decide) (by decide) (by decide) (by decide) hLP hS (Equiv.refl _)
    (fun i => by
      dsimp only [Equiv.refl_apply, idOf]
      have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      have hk0 : LP.orderEmbOfFin hLP i = 0 :=
        Finset.mem_singleton.mp (LP.orderEmbOfFin_mem hLP i)
      rw [hi0, hk0]
      decide)
    (fun sl hsl => by
      obtain rfl : sl = 0 := Nat.lt_one_iff.mp hsl
      decide)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
