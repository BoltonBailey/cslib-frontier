/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Pop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Level-1 Root Storage Forest: Amortized Swap-with-Last Deletion

Word-RAM realization step extending `...RootStorage.Query` toward `#5349` ([LiLiangYuZhou2024],
[arXiv:2310.20536v1, Sections 5.2, 5.3, and 5.6](https://arxiv.org/html/2310.20536v1#S5)).

## Main definitions

* `RootStorage.rootDeleteGenProg`: parameter-free (`¬ReadsWidth`) `O(1)`-amortized level-1 root
  swap-with-last deletion program (`⟨1, qDel, vDel⟩` on hit, `⟨0, 0, 0⟩` on miss).

## Main results

* `RootStorage.rootDeleteGenProg_framedTriple`, `RootStorage.realizes_rootDeleteGen`:
  amortized `Memory.FramedTriple` (`cost ≤ 36 * fe.slabSize + 852`, `memoryCost` potential
  bound `+ 1044`) and `Realizes .exact` certificates, lifting the `memoryCost` bounds to
  `O(memoryCost + 1)` native Word-RAM instructions via `realizes_rootDeleteGen`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool Finset

/-! ## Section 1: Abstract `ValidRootSlice` Update and Deletion Preservation -/

section SliceVars
variable {U V n R p_min q_min p_max q_max insCount u₁ : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
  {sl sl' : BTreeSlice} {mapFn : ℕ → Option ℕ}

private theorem validRootSlice_step {mapFn' : ℕ → Option ℕ}
    {op : ℕ → ℕ → ℕ → BTreeSlice → BTreeSlice}
    (hfe : fe = canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff)
    (hins : insCount ≤ 2 * (canonicalSchedule h).tableCap 1)
    (hv : ValidRootSlice (canonicalSchedule h) insCount sl mapFn) (hsl' : sl' = op
      (rootSliceEnv fe u₁).fpBits (rootSliceEnv fe u₁).valLaneBits (rootSliceEnv fe u₁).tMin sl)
    (hempty : sl.alloc = 0 → mapFn = (fun _ => none) → op (rootBTreeFpBits (canonicalSchedule h))
      (rootBTreeValLaneBits (canonicalSchedule h)) (rootBTreeTMin (canonicalSchedule h)) sl = sl ∧
      mapFn' = fun _ => none)
    (hsub : ∀ {T : BTreeTree}, 1 ≤ sl.alloc → T.rootIdx = sl.root →
      let S := canonicalSchedule h
      T.height ≤ hMaxBTree → 2 * rootBTreeTMin S < 2 ^ (rootBTreeFpBits S + 2) →
      8 ≤ rootBTreeTMin S → ValidSubtree true (rootBTreeFpBits S) (rootBTreeValLaneBits S)
        (rootBTreeTMin S) sl.alloc sl.nodes 0 (2 ^ rootBTreeFpBits S - 1) mapFn T →
      ∃ T', let sl'' := op (rootBTreeFpBits S) (rootBTreeValLaneBits S) (rootBTreeTMin S) sl
        sl''.alloc = sl.alloc ∧ T'.rootIdx = sl''.root ∧ T'.potential (rootBTreeTMin S) ≤
          T.potential (rootBTreeTMin S) ∧ ValidSubtree true (rootBTreeFpBits S)
          (rootBTreeValLaneBits S) (rootBTreeTMin S) sl''.alloc sl''.nodes 0
          (2 ^ rootBTreeFpBits S - 1) mapFn' T') :
    ValidRootSlice (canonicalSchedule h) insCount sl' mapFn' := by
  rw [hsl', (hfe ▸ rfl : (rootSliceEnv fe u₁).fpBits = rootBTreeFpBits (canonicalSchedule h)),
    (hfe ▸ rfl : (rootSliceEnv fe u₁).valLaneBits = rootBTreeValLaneBits (canonicalSchedule h)),
    (hfe ▸ rfl : (rootSliceEnv fe u₁).tMin = rootBTreeTMin (canonicalSchedule h))]
  obtain ⟨h8, -, -, -, -, -, -, hkey_lt, -, -, -, -, -⟩ :=
    canonical_rootBTree_bounds (w := U) h Nat.lt_two_pow_self.le
  obtain ⟨_, ⟨h0, rfl⟩ | ⟨ha_pos, T, hrt, hht_lt, hpot, hT⟩⟩ := hv.alloc_and_height_lt h hins
  · exact Or.inl ⟨(hempty h0 rfl).1.symm ▸ h0, (hempty h0 rfl).2⟩
  · obtain ⟨T', ha_eq, hrt', hpot', hT'⟩ := hsub ha_pos hrt hht_lt.le hkey_lt h8 hT
    exact Or.inr ⟨ha_eq ▸ ha_pos, T', hrt',
      ha_eq ▸ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hpot') _).trans hpot, hT'⟩

private theorem validRootSlice_update_spec {q newVal : ℕ}
    (hfe : fe = canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff)
    (hins : insCount ≤ 2 * (canonicalSchedule h).tableCap 1)
    (hv : ValidRootSlice (canonicalSchedule h) insCount sl mapFn)
    (hq : q < 2 ^ (rootSliceEnv fe u₁).fpBits)
    (hval : newVal < 2 ^ (rootSliceEnv fe u₁).valLaneBits)
    (hsl' : sl' = btreeUpdate (rootSliceEnv fe u₁).fpBits (rootSliceEnv fe u₁).valLaneBits
      (rootSliceEnv fe u₁).tMin sl q newVal) : ValidRootSlice (canonicalSchedule h) insCount sl'
      (if (mapFn q).isSome then Function.update mapFn q (some newVal) else mapFn) :=
  validRootSlice_step (u₁ := u₁) (op := fun a b c s => btreeUpdate a b c s q newVal) hfe hins hv
    hsl' (fun h0 hm => ⟨by rw [btreeUpdate, ite_eq_left h0],
      by simp only [hm, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]⟩)
    fun ha hrt hht hkey h8 hT =>
      let ⟨ha_eq, T', hrt', _, hpot', hT'⟩ := btreeUpdate_subtree_spec ((by decide : 2 ≤ 8).trans
        h8) hkey ha hrt hT hht (congrArg (2 ^ RootForestEnv.fpBits ·) hfe ▸ hq)
        (congrArg (2 ^ RootForestEnv.valLaneBits ·) hfe ▸ hval)
      ⟨T', ha_eq, hrt', hpot', hT'⟩

private theorem validRootSlice_delete_spec {q : ℕ}
    (hfe : fe = canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff)
    (hins : insCount ≤ 2 * (canonicalSchedule h).tableCap 1)
    (hv : ValidRootSlice (canonicalSchedule h) insCount sl mapFn)
    (hq : q < 2 ^ (rootSliceEnv fe u₁).fpBits) (hsl' : sl' = btreeDelete
      (rootSliceEnv fe u₁).fpBits (rootSliceEnv fe u₁).valLaneBits (rootSliceEnv fe u₁).tMin sl q) :
    ValidRootSlice (canonicalSchedule h) insCount sl' (Function.update mapFn q none) :=
  validRootSlice_step (u₁ := u₁) (op := fun a b c s => btreeDelete a b c s q) hfe hins hv hsl'
    (fun h0 hm => ⟨by rw [btreeDelete, ite_eq_left h0], funext fun x => hm ▸
      if hx : x = q then hx ▸ Function.update_self .. else Function.update_of_ne hx _ _⟩)
    fun ha hrt hht hkey h8 hT =>
      let ⟨ha_eq, T', hrt', _, hpot', hT'⟩ := btreeDelete_subtree_spec ((by decide : 2 ≤ 8).trans
        h8) hkey ha hrt hT hht (congrArg (2 ^ RootForestEnv.fpBits ·) hfe ▸ hq)
      ⟨T', ha_eq, hrt', hpot', hT'⟩

private theorem validRootSlice_toBTreeSliceRep (u₁ : ℕ)
    (hfe : fe = canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff)
    (hins : insCount ≤ 2 * fe.tableCap1)
    (hsl : ValidRootSlice (canonicalSchedule h) insCount sl mapFn) :
    BTreeSliceRep (rootSliceEnv fe u₁) fe.nSlice sl mapFn :=
  have hse : rootSliceEnv fe u₁ =
      rootBTreeEnv (canonicalSchedule h) fe.w fe.streamBase (rootSliceOff fe u₁) :=
    congrArg (fun e : RootForestEnv => BTreeSliceEnv.mk fe.w fe.streamBase
      (rootSliceOff fe u₁) e.fpBits e.valLaneBits (e.fpBits + 8) e.tMin) hfe
  hse.symm ▸ (congrArg RootForestEnv.nSlice hfe).symm ▸ (hsl.toBTreeSliceRep h (w := fe.w)
    (streamBase := fe.streamBase) (sliceBitOff := rootSliceOff fe u₁)
    (congrArg (2 * ·) (congrArg RootForestEnv.tableCap1 hfe) ▸ hins)).2

end SliceVars

/-! ## Section 2: Slot Access, Middle Slot Swap, and Hit-Branch Subroutines -/

private abbrev forestRegion (fe : RootForestEnv) (totalBits w : ℕ) : Set ℕ :=
  Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)

private theorem rootCountsOf_eq_of {fe : RootForestEnv} {mem : ℕ → ℕ} {u : ℕ}
    (hu : u < fe.numRoots) : rootCountsOf fe mem u = readRootCount fe mem u := ite_eq_left hu

private abbrev forestDisj (fe : RootForestEnv) (w : ℕ) (mem₁ mem₂ : ℕ → ℕ) : Prop :=
  ∀ off width, (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
    readBitsAt fe.streamBase off width w mem₂ = readBitsAt fe.streamBase off width w mem₁

private theorem slice_disj_forest {fe : RootForestEnv} {w u₁ : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hu : u₁ < fe.numRoots) (hdis : ∀ off width, (off + width ≤ rootSliceOff fe u₁ ∨
      rootSliceOff fe u₁ + oneSliceBits fe ≤ off) → readBitsAt fe.streamBase off width w mem₂ =
      readBitsAt fe.streamBase off width w mem₁) : forestDisj fe w mem₁ mem₂ :=
  let ⟨_, _, hkq, hqp, hppv, hsum, _⟩ := rootOff_le fe
  fun _ _ hd => hdis _ _ (hd.imp (·.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    (((Nat.add_assoc (rootSlicesOff fe) _ _ ▸ Nat.add_le_add_left
      (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := oneSliceBits fe) hu)
      (rootSlicesOff fe)).trans (hkq.trans (hqp.trans (hppv.trans
        ((Nat.le_add_right _ _).trans hsum.le))))).trans ·))

private theorem pool_disj_forest {fe : RootForestEnv} {w : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hdis : ∀ off width, (off + width ≤ rootPoolOff fe ∨ rootPoolValOff fe +
      poolValBits (rootPoolEnv fe) ≤ off) → readBitsAt fe.streamBase off width w mem₂ =
      readBitsAt fe.streamBase off width w mem₁) : forestDisj fe w mem₁ mem₂ :=
  let ⟨hfs, hsk, hkq, hqp, _, hsum, _⟩ := rootOff_le fe
  fun _ _ hd => hdis _ _ (hd.imp (·.trans (hfs.trans (hsk.trans (hkq.trans hqp))))
    (hsum.symm ▸ ·))

private theorem slice_disj_pool_pot {V w u₁ : ℕ} {fe : RootForestEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {mem₁ mem₂ : ℕ → ℕ} (hew : w = fe.w) (hu : u₁ < fe.numRoots)
    (hdis : ∀ off width, (off + width ≤ rootSliceOff fe u₁ ∨ rootSliceOff fe u₁ +
      oneSliceBits fe ≤ off) → readBitsAt fe.streamBase off width w mem₂ = readBitsAt fe.streamBase
      off width w mem₁) (hpool : RootPoolRep V (rootPoolEnv fe) counts vals mem₁) :
    RootPoolRep V (rootPoolEnv fe) counts vals mem₂ ∧
    rootPoolPot (rootPoolEnv fe) counts mem₂ = rootPoolPot (rootPoolEnv fe) counts mem₁ :=
  have hf := rootPool_frame_of_ge (V := V) fun _ _ ho => hew ▸ hdis _ _ (Or.inr <|
    ((Nat.add_assoc (rootSlicesOff fe) _ _ ▸ Nat.add_le_add_left
      (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := oneSliceBits fe) hu)
      (rootSlicesOff fe)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).trans ho)
  ⟨hf.1 _ _ hpool, hf.2 _⟩

private def rootKeyQuotOffProg : RootForestEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (fe, (u₁, idx)) => do
    let kArr ← pure (rootKeyArrOff fe)
    let lin ← pure (u₁ * fe.tableCap1 + idx)
    let qArr ← pure (kArr + fe.numRoots * fe.tableCap1 * fe.fpBits)
    pure (kArr + lin * fe.fpBits, qArr + lin * fe.quot1Bits)

private theorem rootKeyQuotOffProg_eq (fe : RootForestEnv) (u₁ idx : ℕ) :
    rootKeyQuotOffProg (fe, (u₁, idx)) =
      pure (rootKeySlotOff fe u₁ idx, rootQuotSlotOff fe u₁ idx) := by
  simp only [rootKeyQuotOffProg, pure_bind]
  rfl

private theorem clientState_rootKeyQuotOffProg (d : RootForestEnv × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (rootKeyQuotOffProg d) = s := rootKeyQuotOffProg_eq .. ▸ rfl

private theorem clientResult_rootKeyQuotOffProg (fe : RootForestEnv) (u₁ idx : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (rootKeyQuotOffProg (fe, (u₁, idx))) =
      (rootKeySlotOff fe u₁ idx, rootQuotSlotOff fe u₁ idx) := rootKeyQuotOffProg_eq .. ▸ rfl

private theorem realizes_rootKeyQuotOff :
    Realizes .exact rootKeyQuotOffProg encode encode RootLocalSlotPre (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨fe, ⟨u₁, idx⟩⟩
    obtain ⟨_, _, hv, hu, hidx⟩ := h
    have ha := (rootForestEnvValid_arith hv).2.2.2.1
    have hsub := rootForest_subterms_lt_pow hv
    have hlin :=
      (Nat.add_lt_add_left hidx _).trans_le (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hu)
    have hmk := Nat.mul_le_mul_right fe.fpBits hlin.le
    have hmq := Nat.mul_le_mul_right fe.quot1Bits hlin.le
    rcases hv.w_eq with rfl
    dsimp only [oneSliceBits, rootKeyArrOff, rootSlicesOff, rootHdrBits, Fits] at *
    omega

private def readRootKeyQuotGenProg : RootForestEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (fe, (u₁, idx)) => do
    let (kOff, qOff) ← rootKeyQuotOffProg (fe, (u₁, idx))
    let k ← readBitsAtGenProg ⟨fe.streamBase, kOff, fe.fpBits, fe.w⟩
    let q ← readBitsAtGenProg ⟨fe.streamBase, qOff, fe.quot1Bits, fe.w⟩
    pure (k, q)

private def writeRootKeyQuotGenProg : RootForestEnv × (ℕ × ℕ × ℕ × ℕ) → Memory.Prog Unit
  | (fe, (u₁, idx, k, q)) => do
    let (kOff, qOff) ← rootKeyQuotOffProg (fe, (u₁, idx))
    writeBitsAtGenProg (⟨fe.streamBase, kOff, fe.fpBits, fe.w⟩, k)
    writeBitsAtGenProg (⟨fe.streamBase, qOff, fe.quot1Bits, fe.w⟩, q)

private def WriteRootKeyQuotPre (w : ℕ) : RootForestEnv × (ℕ × ℕ × ℕ × ℕ) → Memory.State → Prop
  | (fe, (u₁, idx, _, _)), s => RootLocalSlotPre w (fe, (u₁, idx)) s

private theorem clientState_readRootKeyQuotGenProg (d : RootForestEnv × (ℕ × ℕ))
    (s : Memory.State) : (Memory.spec 0).clientState s (readRootKeyQuotGenProg d) = s := by
  simp only [readRootKeyQuotGenProg, rootKeyQuotOffProg_eq, pure_bind,
    StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg,
    StateTransitionSpec.clientState_pure]

private theorem clientResult_readRootKeyQuotGenProg (fe : RootForestEnv) (u₁ idx : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (readRootKeyQuotGenProg (fe, (u₁, idx))) =
      (readRootKey fe s.mem u₁ idx, readRootQuot fe s.mem u₁ idx) := by
  simp only [readRootKeyQuotGenProg, rootKeyQuotOffProg_eq, pure_bind,
    StateTransitionSpec.clientResult_bind, clientState_readBitsAtGenProg,
    clientResult_readBitsAtGenProg, StateTransitionSpec.clientResult_pure, readRootKey,
    readRootQuot]

private theorem clientState_writeRootKeyQuotGenProg (fe : RootForestEnv) (u₁ idx k q : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (writeRootKeyQuotGenProg (fe, (u₁, idx, k, q))) =
      { mem := writeBitsAt fe.streamBase (rootQuotSlotOff fe u₁ idx) fe.quot1Bits fe.w
          (writeBitsAt fe.streamBase (rootKeySlotOff fe u₁ idx) fe.fpBits fe.w s.mem k) q,
        frontier := s.frontier } := by
  simp only [writeRootKeyQuotGenProg, rootKeyQuotOffProg_eq, pure_bind,
    StateTransitionSpec.clientState_bind, clientState_writeBitsAtGenProg]

private theorem realizes_readRootKeyQuotGen :
    Realizes .exact readRootKeyQuotGenProg encode encode RootLocalSlotPre (fun _ _ => 0) := by
  realize [realizes_rootKeyQuotOff, realizes_readBitsAtGen] <;>
    try rw [clientState_rootKeyQuotOffProg, clientResult_rootKeyQuotOffProg]
  · exact h
  · exact match h with | ⟨_, _, hv, hu, hidx⟩ => (rootKeyQuotSlot_bounds hv hu hidx).2.2.1
  · rw [clientState_readBitsAtGenProg]
    exact match h with | ⟨_, _, hv, hu, hidx⟩ => (rootKeyQuotSlot_bounds hv hu hidx).2.2.2

private theorem realizes_writeRootKeyQuotGen :
    Realizes .exact writeRootKeyQuotGenProg encode encode WriteRootKeyQuotPre (fun _ _ => 0) := by
  realize [realizes_rootKeyQuotOff, realizes_writeBitsAtGen] <;>
    try rw [clientState_rootKeyQuotOffProg, clientResult_rootKeyQuotOffProg]
  · exact h
  · exact match h with | ⟨_, _, hv, hu, hidx⟩ => (rootKeyQuotSlot_bounds hv hu hidx).2.2.1
  · rw [clientState_writeBitsAtGenProg]
    exact match h with
      | ⟨_, _, hv, hu, hidx⟩ => (rootKeyQuotSlot_bounds (hv.of_frontier le_rfl) hu hidx).2.2.2

private theorem readRootKeyQuot_framedTriple {w totalBits V u₁ idx : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s) (hu : u₁ < fe.numRoots)
    (hidx : idx < fe.tableCap1) :
    Memory.FramedTriple w s (readRootKeyQuotGenProg (fe, (u₁, idx))) 4 ∅ fun r t =>
      r = (readRootKey fe s.mem u₁ idx, readRootQuot fe s.mem u₁ idx) ∧ t = s := by
  obtain ⟨⟨_, hk_lt⟩, ⟨_, hq_lt⟩, _, _⟩ := rootKeyQuotSlot_bounds hv hu hidx
  have hw := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 95) hv.w_ge
  rcases hv.w_eq with rfl
  rw [readRootKeyQuotGenProg, rootKeyQuotOffProg_eq, pure_bind]
  refine ((readBitsAtGenProg_framedTriple rfl hw (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hk_lt)
    hv.frontier_le).mono le_rfl fun _ t₁ ⟨hk, hs1⟩ => ?_).bind_same (c₁ := 2) (c₂ := 2)
  rw [hs1]
  have hq_ft := readBitsAtGenProg_framedTriple (totalBits := totalBits) (s := s)
    (a := ⟨fe.streamBase, rootQuotSlotOff fe u₁ idx, fe.quot1Bits, fe.w⟩) rfl hw
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hq_lt) hv.frontier_le
  exact (hq_ft.mono le_rfl fun _ _ ⟨hq, hs2⟩ =>
    Memory.FramedTriple.pure ⟨Prod.ext hk hq, hs2⟩).bind_same (c₁ := 2) (c₂ := 0)

private theorem writeRootKeyQuot_framedTriple {w totalBits V u₁ idx k q : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s) (hwf : Memory.WellFormed w s)
    (hu : u₁ < fe.numRoots) (hidx : idx < fe.tableCap1) (hk : k < 2 ^ fe.fpBits)
    (hq : q < 2 ^ fe.quot1Bits) :
    Memory.FramedTriple w s (writeRootKeyQuotGenProg (fe, (u₁, idx, k, q))) 8
      (forestRegion fe totalBits w) fun _ t => Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      readRootKey fe t.mem u₁ idx = k ∧ readRootQuot fe t.mem u₁ idx = q ∧
      (∀ u' < fe.numRoots, ∀ i' < fe.tableCap1, (u' ≠ u₁ ∨ i' ≠ idx) →
        readRootKey fe t.mem u' i' = readRootKey fe s.mem u' i' ∧
        readRootQuot fe t.mem u' i' = readRootQuot fe s.mem u' i') ∧
      (∀ off width, (off + width ≤ rootKeyArrOff fe ∨ rootPoolOff fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s.mem) := by
  obtain ⟨⟨_, hk_lt⟩, ⟨_, hq_lt⟩, _, _⟩ := rootKeyQuotSlot_bounds hv hu hidx
  have hfp_le : fe.fpBits ≤ w := (Nat.le_add_right _ 8).trans hv.nodeMetaBits_le
  rcases hv.w_eq with rfl
  rw [writeRootKeyQuotGenProg, rootKeyQuotOffProg_eq, pure_bind]
  refine ((writeBitsAtGenProg_framedTriple rfl hfp_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
    hk_lt) hwf hv.frontier_le).mono le_rfl fun _ s1 ht1 => ?_).bind_same (c₁ := 4) (c₂ := 4)
  subst ht1
  dsimp only
  have hwf1 := hwf.writeBitsAt (base := fe.streamBase) (bitPos := rootKeySlotOff fe u₁ idx) hfp_le k
  refine (writeBitsAtGenProg_framedTriple rfl hv.quot1Bits_le (Nat.lt_of_le_of_lt
    (Nat.le_add_right _ _) hq_lt) hwf1 hv.frontier_le).mono le_rfl fun _ t ht2 => ?_
  subst ht2
  have c := writeRootKeyQuot_congr (mem := s.mem) rfl
    (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 95) hv.w_ge) hu hidx hk hq
  exact ⟨hwf1.writeBitsAt hv.quot1Bits_le q, rfl, c.1, c.2.1, c.2.2.2, c.2.2.1⟩

private def swapMidPoolGenProg : RootForestEnv × (ℕ × ℕ × ℕ) → Memory.Prog ℕ
  | (fe, (u₁, idx, vLast)) => do
    let pe ← mkRootPoolEnvGenProg fe
    let vDel ← poolReadValGenProg (pe, (u₁, idx))
    poolWriteValGenProg (pe, (u₁, (idx, vLast)))
    pure vDel

private def SwapMidPoolPre (w : ℕ) : RootForestEnv × (ℕ × ℕ × ℕ) → Memory.State → Prop
  | (fe, (u₁, idx, vLast)), s =>
    ∃ totalBits V counts vals, RootForestEnvValid w totalBits V fe s ∧
      RootPoolRep V (rootPoolEnv fe) counts vals s.mem ∧
      u₁ < fe.numRoots ∧ idx < counts u₁ ∧ vLast < V

private theorem realizes_swapMidPoolGen :
    Realizes .exact swapMidPoolGenProg encode encode SwapMidPoolPre (fun _ _ => 0) := by
  realize [realizes_mkRootPoolEnvGen, realizes_poolReadValGen, realizes_poolWriteValGen] <;>
    try rw [clientState_mkRootPoolEnvGenProg, clientResult_mkRootPoolEnvGenProg]
  · exact match h with | ⟨t, V, _, _, hv, _⟩ => ⟨t, V, hv⟩
  · exact match h with
      | ⟨t, V, c, vs, hv, hp, hu, hi, _⟩ => ⟨t, V, c, vs, hv.pool, hv.frontier_le, hp, hu, hi⟩
  · obtain ⟨t, V, c, vs, hv, hp, hu, hi, hvL⟩ := h
    have hpr : _ = s := clientState_width w _ _ ▸
      (poolReadVal_framedTriple hv.pool hv.frontier_le hp hu hi).post.2
    exact hpr.symm ▸ ⟨t, V, c, vs, hv.pool, hv.frontier_le, hp, hu, hi, hvL⟩

private theorem swapMidPool_framedTriple {w totalBits V u₁ idx vLast : ℕ} {fe : RootForestEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootForestEnvValid w totalBits V fe s) (hwf : Memory.WellFormed w s)
    (hpool : RootPoolRep V (rootPoolEnv fe) counts vals s.mem) (hu : u₁ < fe.numRoots)
    (hidx : idx < counts u₁) (hvLast : vLast < V) :
    Memory.FramedTriple w s (swapMidPoolGenProg (fe, (u₁, idx, vLast))) 14
      (forestRegion fe totalBits w) fun r t => r = vals u₁ idx ∧ Memory.WellFormed w t ∧
      t.frontier = s.frontier ∧ RootPoolRep V (rootPoolEnv fe) counts
        (Function.update vals u₁ (Function.update (vals u₁) idx vLast)) t.mem ∧
      rootPoolPot (rootPoolEnv fe) counts t.mem = rootPoolPot (rootPoolEnv fe) counts s.mem ∧
      (∀ off width, (off + width ≤ (rootPoolEnv fe).valPoolBitOff ∨
        (rootPoolEnv fe).valPoolBitOff + poolValBits (rootPoolEnv fe) ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s.mem) := by
  rcases hv.w_eq with rfl
  rw [swapMidPoolGenProg, mkRootPoolEnvGenProg_eq, pure_bind]
  refine (((poolReadVal_framedTriple hv.pool hv.frontier_le hpool hu hidx).mono le_rfl
    fun _ _ ⟨hvDel, hs0⟩ => ?_).bind (c₁ := 6) (c₂ := 8)).frame_mono (Set.empty_union _).subset
  rw [hs0]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h2n_df⟩ := rootOff_le fe
  exact (((poolWriteVal_framedTriple hv.pool hwf hv.frontier_le hpool hu hidx hvLast).wellFormed
    hwf).mono le_rfl fun _ s1 ⟨⟨hfr1, hpool1, hdis1⟩, hwf1⟩ => Memory.FramedTriple.pure
      ⟨hvDel, hwf1, hfr1, hpool1, Finset.sum_congr rfl fun _ hu' => congrArg (rootSlabPot _ _) <|
        hdis1 _ _ <| Or.inl <| Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left
          (Cslib.Tactic.StrideOmega.mul_add_le_of_lt
            ((Nat.add_lt_add_left (mem_range.mp hu') 2).trans_le h2n_df)) _,
        hdis1⟩).bind_same (c₁ := 8) (c₂ := 0)

private def rootDeleteSwapMidGenProg : RootForestEnv × (ℕ × ℕ × ℕ × ℕ) → Memory.Prog ℕ
  | (fe, (u₁, idx, lastIdx, vLast)) => do
    let vDel ← swapMidPoolGenProg (fe, (u₁, idx, vLast))
    let (kLast, qLast) ← readRootKeyQuotGenProg (fe, (u₁, lastIdx))
    writeRootKeyQuotGenProg (fe, (u₁, idx, kLast, qLast))
    let se ← mkRootSliceEnvGenProg (fe, u₁)
    btreeUpdateGenProg (se, (kLast, idx))
    pure vDel

private def RootDeleteSwapMidPre (w : ℕ) : RootForestEnv × (ℕ × ℕ × ℕ × ℕ) → Memory.State → Prop
  | (fe, (u₁, idx, lastIdx, vLast)), s =>
    ∃ totalBits V counts vals, RootForestEnvValid w totalBits V fe s ∧
      RootPoolRep V (rootPoolEnv fe) counts vals s.mem ∧ u₁ < fe.numRoots ∧ idx < lastIdx ∧
      lastIdx < fe.tableCap1 ∧ counts u₁ = lastIdx ∧ vLast < V ∧
      readRootKey fe s.mem u₁ lastIdx < 2 ^ fe.fpBits ∧
      readRootQuot fe s.mem u₁ lastIdx < 2 ^ fe.quot1Bits ∧
      ∃ U n R p_min q_min p_max q_max mapFn, ∃ (h : ValidRegime U V n R p_min q_min p_max q_max),
        fe = canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff ∧
        readRootInsCount fe s.mem u₁ ≤ 2 * fe.tableCap1 ∧
        ValidRootSlice (canonicalSchedule h) (readRootInsCount fe s.mem u₁)
          (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s.mem) mapFn

section SwapVars
variable {U V n R p_min q_min p_max q_max : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}

private theorem rootDeleteSwapMid_framedTriple {w totalBits u₁ idx lastIdx vLast : ℕ}
    {fe : RootForestEnv} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mapFn : ℕ → Option ℕ}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s) (hwf : Memory.WellFormed w s)
    (hfe : fe = canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff)
    (hpool : RootPoolRep V (rootPoolEnv fe) counts vals s.mem) (hu : u₁ < fe.numRoots)
    (hidx_lt : idx < lastIdx) (hlast_tc : lastIdx < fe.tableCap1) (hc_u : counts u₁ = lastIdx)
    (hvLast : vLast < V) (hkLast : readRootKey fe s.mem u₁ lastIdx < 2 ^ fe.fpBits)
    (hqLast : readRootQuot fe s.mem u₁ lastIdx < 2 ^ fe.quot1Bits)
    (hins_le : readRootInsCount fe s.mem u₁ ≤ 2 * fe.tableCap1)
    (hv_sl : ValidRootSlice (canonicalSchedule h) (readRootInsCount fe s.mem u₁)
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s.mem) mapFn) :
    let prog := rootDeleteSwapMidGenProg (fe, (u₁, idx, lastIdx, vLast))
    let kLast := readRootKey fe s.mem u₁ lastIdx
    let vals' := Function.update vals u₁ (Function.update (vals u₁) idx vLast)
    let mapFn' := if (mapFn kLast).isSome then Function.update mapFn kLast (some idx) else mapFn
    Memory.FramedTriple w s prog 300 (forestRegion fe totalBits w) fun r t => r = vals u₁ idx ∧
      Memory.WellFormed w t ∧ t.frontier = s.frontier ∧ RootPoolRep V (rootPoolEnv fe) counts
        vals' t.mem ∧ rootPoolPot (rootPoolEnv fe) counts t.mem = rootPoolPot (rootPoolEnv fe)
        counts s.mem ∧ (∀ u < fe.numRoots, readRootCount fe t.mem u = readRootCount fe s.mem u ∧
        readRootInsCount fe t.mem u = readRootInsCount fe s.mem u) ∧ readRootKey fe t.mem u₁ idx =
        kLast ∧ readRootQuot fe t.mem u₁ idx = readRootQuot fe s.mem u₁ lastIdx ∧ (∀ u <
        fe.numRoots, ∀ i < fe.tableCap1, (u ≠ u₁ ∨ i ≠ idx) → readRootKey fe t.mem u i =
        readRootKey fe s.mem u i ∧ readRootQuot fe t.mem u i = readRootQuot fe s.mem u i) ∧
      ValidRootSlice (canonicalSchedule h) (readRootInsCount fe s.mem u₁)
        (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice t.mem) mapFn' ∧
      (∀ u < fe.numRoots, u ≠ u₁ → extractBTreeSlice (rootSliceEnv fe u) fe.nSlice t.mem =
        extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s.mem) ∧ forestDisj fe w s.mem t.mem := by
  intro prog kLast vals' mapFn'
  rcases hv.w_eq with rfl
  dsimp only [prog]
  rw [rootDeleteSwapMidGenProg]
  refine ((swapMidPool_framedTriple hv hwf hpool hu (hc_u.symm ▸ hidx_lt) hvLast).mono le_rfl
    fun _ s1 ⟨hvDel, hwf1, hfr1, hpool1, hpot1, hdis1⟩ => ?_).bind_same (c₁ := 14) (c₂ := 286)
  have hv1 := hv.of_frontier hfr1.ge
  have hP := pool_write_frame rfl fun _ _ h => hdis1 _ _ (Or.inl (h.trans (Nat.le_add_right _ _)))
  have hkq1 := hP.2.2.2 u₁ hu lastIdx hlast_tc
  refine (((readRootKeyQuot_framedTriple hv1 hu hlast_tc).mono le_rfl fun _ t₁ ⟨hkq_r, hs1⟩ =>
    ?_).bind (c₁ := 4) (c₂ := 282)).frame_mono (Set.empty_union _).subset
  rw [hs1, hkq_r, hkq1.1, hkq1.2]
  have hidx_tc := hidx_lt.trans hlast_tc
  refine ((writeRootKeyQuot_framedTriple hv1 hwf1 hu hidx_tc hkLast hqLast).mono le_rfl
    fun _ s2 ⟨hwf2, hfr2, hk2, hq2, hkq2_oth, hdis2⟩ => ?_).bind_same (c₁ := 8) (c₂ := 274)
  obtain ⟨_, hhdr2', hsl2', hpool2', hpot2'⟩ := rootKeyQuot_frame (V := V) rfl hdis2
  have hpool2 := hpool2' _ _ hpool1
  have hsl2_all := fun u hu' => (hsl2' u hu').trans (hP.2.2.1 u hu')
  have hidx_vl : idx < 2 ^ (rootSliceEnv fe u₁).valLaneBits :=
    hidx_tc.trans ((Nat.lt_succ_self _).trans hv.tableCap1_add_one_lt_pow)
  rw [mkRootSliceEnvGenProg_eq, pure_bind]
  refine (((btreeUpdateGenProg_framedTriple ((hv1.of_frontier hfr2.ge).slice hu) hwf2
    (validRootSlice_toBTreeSliceRep u₁ hfe hins_le (hsl2_all u₁ hu ▸ hv_sl)) hkLast
    hidx_vl).frame_mono fun _ ha => ha).mono le_rfl
    fun _ s3 ⟨hwf3, hfr3, hbu_eq, _, hdis3, _⟩ => ?_).bind_same (c₁ := 274) (c₂ := 0)
  have hS := slice_write_frame (V := V) rfl hu hdis3
  obtain ⟨hpool3, hpot3⟩ := slice_disj_pool_pot rfl hu hdis3 hpool2
  obtain ⟨_, _, _, _, hppv, hsum, _⟩ := rootOff_le fe
  exact Memory.FramedTriple.pure ⟨hvDel, hwf3, hfr3.trans (hfr2.trans hfr1), hpool3,
    hpot3.trans ((hpot2' _).trans hpot1), fun u hu' =>
      ⟨(hS.2.1 u hu').1.trans ((hhdr2' u hu').1.trans (hP.2.1 u hu').1),
        (hS.2.1 u hu').2.trans ((hhdr2' u hu').2.trans (hP.2.1 u hu').2)⟩,
    (hS.2.2.1 u₁ hu idx hidx_tc).1.trans hk2, (hS.2.2.1 u₁ hu idx hidx_tc).2.trans hq2,
    fun u hu' i hi' hne =>
      ⟨(hS.2.2.1 u hu' i hi').1.trans ((hkq2_oth u hu' i hi' hne).1.trans (hP.2.2.2 u hu' i hi').1),
        (hS.2.2.1 u hu' i hi').2.trans
          ((hkq2_oth u hu' i hi' hne).2.trans (hP.2.2.2 u hu' i hi').2)⟩,
    validRootSlice_update_spec hfe (congrArg (2 * ·) (congrArg RootForestEnv.tableCap1 hfe) ▸
      hins_le) hv_sl hkLast hidx_vl (hsl2_all u₁ hu ▸ hbu_eq),
    fun u hu' hne => (hS.2.2.2.2.1 u hu' hne).trans (hsl2_all u hu'), fun _ _ hd =>
      (slice_disj_forest hu hdis3 _ _ hd).trans <| (hdis2 _ _ (hd.imp
        (·.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
        ((hppv.trans ((Nat.le_add_right _ _).trans hsum.le)).trans ·))).trans <|
          pool_disj_forest (fun _ _ hd' =>
            hdis1 _ _ (hd'.imp (·.trans (Nat.le_add_right _ _)) id)) _ _ hd⟩

end SwapVars

private theorem swapMidPool_hv {w totalBits V u₁ idx vLast : ℕ} {fe : RootForestEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootForestEnvValid w totalBits V fe s) (hwf : Memory.WellFormed w s)
    (hpool : RootPoolRep V (rootPoolEnv fe) counts vals s.mem) (hu : u₁ < fe.numRoots)
    (hidx : idx < counts u₁) (hvLast : vLast < V) :
    RootForestEnvValid w totalBits V fe
      ((Memory.spec 0).clientState s (swapMidPoolGenProg (fe, (u₁, idx, vLast)))) :=
  hv.of_frontier (clientState_width w _ _ ▸
    (swapMidPool_framedTriple hv hwf hpool hu hidx hvLast).frontier_le)

private theorem realizes_rootDeleteSwapMidGen :
    Realizes .exact rootDeleteSwapMidGenProg encode encode RootDeleteSwapMidPre (fun _ _ => 0) := by
  realize [realizes_swapMidPoolGen, realizes_readRootKeyQuotGen, realizes_writeRootKeyQuotGen,
    realizes_mkRootSliceEnvGen, realizes_btreeUpdateGen]
  · exact match h with
      | ⟨t, V, c, vs, hv, hp, hu, hi, _, hc_u, hvL, _⟩ => ⟨t, V, c, vs, hv, hp, hu, hc_u ▸ hi, hvL⟩
  · exact match h with
      | ⟨t, V, _, _, hv, hp, hu, hi, hlast, hc_u, hvL, _⟩ =>
        ⟨t, V, swapMidPool_hv hv hmem hp hu (hc_u.symm ▸ hi) hvL, hu, hlast⟩
  · rw [clientState_readRootKeyQuotGenProg]
    exact match h with
      | ⟨t, V, _, _, hv, hp, hu, hi, hlast, hc_u, hvL, _⟩ =>
        ⟨t, V, swapMidPool_hv hv hmem hp hu (hc_u.symm ▸ hi) hvL, hu, hi.trans hlast⟩
  · rw [clientState_readRootKeyQuotGenProg, clientState_writeRootKeyQuotGenProg]
    exact match h with
      | ⟨t, V, _, _, hv, hp, hu, hi, _, hc_u, hvL, _⟩ =>
        ⟨t, V, (swapMidPool_hv hv hmem hp hu (hc_u.symm ▸ hi) hvL).of_frontier le_rfl, hu⟩
  · obtain ⟨t, V, c, vs, hv, hp, hu, hi, hlast, hc_u, hvL, hkL, hqL, _, _, _, _, _, _, _, mapFn, _,
      hfe, hins_le, hv_sl⟩ := h
    rcases hv.w_eq with rfl
    obtain ⟨_, _, hfr1, _, _, hdis1⟩ := clientState_width _ _ _ ▸
      (swapMidPool_framedTriple hv hmem hp hu (hc_u.symm ▸ hi) hvL).post
    have hv1 := hv.of_frontier hfr1.ge
    have hP := pool_write_frame rfl fun _ _ h => hdis1 _ _ (Or.inl (h.trans (Nat.le_add_right _ _)))
    have hkq1 := hP.2.2.2 _ hu _ hlast
    rw [clientState_readRootKeyQuotGenProg, clientResult_readRootKeyQuotGenProg,
      clientState_writeRootKeyQuotGenProg, clientState_mkRootSliceEnvGenProg,
      clientResult_mkRootSliceEnvGenProg, hkq1.1, hkq1.2]
    let m1 := ((Memory.spec 0).clientState s
      (swapMidPoolGenProg (d.1, (d.2.1, d.2.2.1, d.2.2.2.2)))).mem
    have hsl2 := (rootKeyQuot_frame (V := V) rfl
      (writeRootKeyQuot_congr (mem := m1) rfl (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 95) hv1.w_ge)
        hu (hi.trans hlast) hkL hqL).2.2.1).2.2.1 _ hu
    refine ⟨t, d.1.nSlice, mapFn, ?_,
      validRootSlice_toBTreeSliceRep _ hfe hins_le ((hsl2.trans (hP.2.2.1 _ hu)) ▸ hv_sl),
      hkL, (hi.trans hlast).trans ((Nat.lt_succ_self _).trans hv.tableCap1_add_one_lt_pow)⟩
    refine RootForestEnvValid.slice (V := V) ?_ hu
    exact hv1.of_frontier le_rfl

private def hitMidGenProg : RootForestEnv × (ℕ × ℕ × ℕ × ℕ) → Memory.Prog ℕ
  | (fe, (u₁, idx, count, vLast)) =>
    if idx + 1 < count then rootDeleteSwapMidGenProg (fe, (u₁, idx, count - 1, vLast))
    else pure vLast

private def HitMidPre (w : ℕ) : RootForestEnv × (ℕ × ℕ × ℕ × ℕ) → Memory.State → Prop
  | (fe, (u₁, idx, count, vLast)), s =>
    ∃ totalBits V, RootForestEnvValid w totalBits V fe s ∧ idx < count ∧ count ≤ fe.tableCap1 ∧
      (idx + 1 < count → RootDeleteSwapMidPre w (fe, (u₁, idx, count - 1, vLast)) s)

private theorem realizes_hitMidGen :
    Realizes .exact hitMidGenProg encode encode HitMidPre (fun _ _ => 0) := by
  realize [realizes_rootDeleteSwapMidGen]
  · obtain ⟨_, _, hv, hidx, hc_tc, _⟩ := h
    rcases hv.w_eq with rfl
    exact (Nat.add_le_add_right (hidx.trans_le hc_tc).le 1).trans_lt
      (rootForest_subterms_lt_pow hv).2.2.2.2.2.2.2.2.2.2.1
  · exact match h with | ⟨_, _, _, hidx, _, _⟩ => Nat.zero_lt_of_lt hidx
  · exact match h with | ⟨_, _, _, _, _, hsw⟩ => hsw hc

private def hitReadPrefixGenProg : RootForestEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (fe, (u₁, idx)) => do
    let count ← readRootHdrGenProg (fe, 2 * u₁)
    let (_, qOff) ← rootKeyQuotOffProg (fe, (u₁, idx))
    let qDel ← readBitsAtGenProg ⟨fe.streamBase, qOff, fe.quot1Bits, fe.w⟩
    pure (count, qDel)

private theorem hitReadPrefix_framedTriple {w totalBits V u₁ idx : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s) (hu : u₁ < fe.numRoots)
    (hidx : idx < fe.tableCap1) :
    Memory.FramedTriple w s (hitReadPrefixGenProg (fe, (u₁, idx))) 4 ∅ fun r t =>
      r = (readRootCount fe s.mem u₁, readRootQuot fe s.mem u₁ idx) ∧ t = s := by
  rcases hv.w_eq with rfl
  rw [hitReadPrefixGenProg]
  refine ((readRootHdr_framedTriple hv (by omega)).mono le_rfl fun _ _ ⟨hrc, hs0⟩ =>
    ?_).bind_same (c₁ := 2) (c₂ := 2)
  rw [hs0, rootKeyQuotOffProg_eq, pure_bind]
  have hq := readBitsAtGenProg_framedTriple (totalBits := totalBits) (s := s)
    (a := ⟨fe.streamBase, rootQuotSlotOff fe u₁ idx, fe.quot1Bits, fe.w⟩) rfl
    (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 95) hv.w_ge)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (rootKeyQuotSlot_bounds hv hu hidx).2.1.2)
    hv.frontier_le
  exact (hq.mono le_rfl fun _ _ ⟨hq', hs1⟩ =>
    Memory.FramedTriple.pure ⟨Prod.ext hrc hq', hs1⟩).bind_same (c₁ := 2) (c₂ := 0)

private theorem realizes_hitReadPrefixGen :
    Realizes .exact hitReadPrefixGenProg encode encode RootLocalSlotPre (fun _ _ => 0) := by
  realize [realizes_readRootHdrGen, realizes_rootKeyQuotOff, realizes_readBitsAtGen]
  · obtain ⟨_, _, hv, hu, _⟩ := h
    rcases hv.w_eq with rfl
    exact (Nat.mul_lt_mul_of_pos_left hu Nat.two_pos).trans (rootForest_subterms_lt_pow hv).2.1
  · exact match h with
      | ⟨t, V, hv, hu, _⟩ => ⟨t, V, hv, Nat.mul_lt_mul_of_pos_left hu Nat.two_pos⟩
  · obtain ⟨t, V, hv, hu, hidx⟩ := h
    have hst : _ = s := clientState_width w _ _ ▸
      (readRootHdr_framedTriple hv (Nat.mul_lt_mul_of_pos_left hu Nat.two_pos)).post.2
    exact hst.symm ▸ ⟨t, V, hv, hu, hidx⟩
  · obtain ⟨_, _, hv, hu, hidx⟩ := h
    have hst : _ = s := clientState_width w _ _ ▸
      (readRootHdr_framedTriple hv (Nat.mul_lt_mul_of_pos_left hu Nat.two_pos)).post.2
    rw [hst, clientState_rootKeyQuotOffProg, clientResult_rootKeyQuotOffProg]
    exact (rootKeyQuotSlot_bounds hv hu hidx).2.2.2

private def hitPopGenProg : RootForestEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (fe, (u₁, count)) => do
    let pe ← mkRootPoolEnvGenProg fe
    poolPopBackGenProg (pe, (u₁, count))

private def HitPopPre (w : ℕ) : RootForestEnv × (ℕ × ℕ) → Memory.State → Prop
  | (fe, (u₁, count)), s =>
    ∃ totalBits V vals, RootForestEnvValid w totalBits V fe s ∧
      RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s.mem) vals s.mem ∧
      u₁ < fe.numRoots ∧ count = readRootCount fe s.mem u₁ ∧ 1 ≤ count

private theorem hitPopGenProg_eq (fe : RootForestEnv) (u₁ count : ℕ) :
    hitPopGenProg (fe, (u₁, count)) = poolPopBackGenProg (rootPoolEnv fe, (u₁, count)) := by
  rw [hitPopGenProg, mkRootPoolEnvGenProg_eq, pure_bind]

private theorem realizes_hitPopGen :
    Realizes .exact hitPopGenProg encode encode HitPopPre (fun _ _ => 0) := by
  realize [realizes_mkRootPoolEnvGen, realizes_poolPopBackGen] <;>
    try rw [clientState_mkRootPoolEnvGenProg, clientResult_mkRootPoolEnvGenProg]
  · exact match h with | ⟨t, V, _, hv, _⟩ => ⟨t, V, hv⟩
  · exact match h with
      | ⟨t, V, vals, hv, hp, hu, hc, hc1⟩ =>
        ⟨t, V, _, vals, hv.pool, hv.frontier_le, rootPoolPtrBounds_of_valid hv, hp, hu,
          hc.trans (rootCountsOf_eq_of hu).symm, hc1⟩

private def hitTailGenProg : RootForestEnv × (ℕ × ℕ × ℕ) → Memory.Prog Unit
  | (fe, (u₁, k, newCnt)) => do
    let se ← mkRootSliceEnvGenProg (fe, u₁)
    btreeDeleteGenProg (se, k)
    writeRootHdrGenProg (fe, (2 * u₁, newCnt))

private def HitTailPre (w : ℕ) : RootForestEnv × (ℕ × ℕ × ℕ) → Memory.State → Prop
  | (fe, (u₁, k, newCnt)), s =>
    ∃ totalBits V mapFn, RootForestEnvValid w totalBits V fe s ∧
      BTreeSliceRep (rootSliceEnv fe u₁) fe.nSlice
        (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s.mem) mapFn ∧
      u₁ < fe.numRoots ∧ k < 2 ^ fe.fpBits ∧ newCnt < 2 ^ fe.ptrBits

private theorem realizes_hitTailGen :
    Realizes .exact hitTailGenProg encode encode HitTailPre (fun _ _ => 0) := by
  realize [realizes_mkRootSliceEnvGen, realizes_btreeDeleteGen, realizes_writeRootHdrGen] <;>
    try rw [clientState_mkRootSliceEnvGenProg, clientResult_mkRootSliceEnvGenProg]
  · exact match h with | ⟨t, V, _, hv, _, hu, _⟩ => ⟨t, V, hv, hu⟩
  · exact match h with | ⟨t, _, m, hv, hb, hu, hk, _⟩ => ⟨t, d.1.nSlice, m, hv.slice hu, hb, hk⟩
  · obtain ⟨_, _, _, hv, _, hu, _⟩ := h
    rcases hv.w_eq with rfl
    exact (Nat.mul_lt_mul_of_pos_left hu Nat.two_pos).trans (rootForest_subterms_lt_pow hv).2.1
  · obtain ⟨t, V, _, hv, hb, hu, hk, hnc⟩ := h
    exact ⟨t, V, hv.of_frontier (clientState_width w _ _ ▸
      (btreeDeleteGenProg_framedTriple (hv.slice hu) hmem hb hk).frontier_le),
      Nat.mul_lt_mul_of_pos_left hu Nat.two_pos, hnc⟩

private def rootDeleteHitGenProg : RootForestEnv × (ℕ × ℕ × ℕ) → Memory.Prog RootQueryResult
  | (fe, (u₁, k, idx)) => do
    let (count, qDel) ← hitReadPrefixGenProg (fe, (u₁, idx))
    let vLast ← hitPopGenProg (fe, (u₁, count))
    let vDel ← hitMidGenProg (fe, (u₁, idx, count, vLast))
    hitTailGenProg (fe, (u₁, k, count - 1))
    pure ⟨1, qDel, vDel⟩

private def RootDeleteHitPre (w : ℕ) : RootForestEnv × (ℕ × ℕ × ℕ) → Memory.State → Prop
  | (fe, (u₁, k, idx)), s =>
    ∃ totalBits V vals, RootForestEnvValid w totalBits V fe s ∧ u₁ < fe.numRoots ∧
      k < 2 ^ fe.fpBits ∧ rootMapOf fe s.mem u₁ k = some idx ∧
      ∃ U n R p_min q_min p_max q_max, ∃ (h : ValidRegime U V n R p_min q_min p_max q_max),
        RootForestCoreRep h fe vals s.mem

private abbrev hitVals (vals : ℕ → ℕ → ℕ) (u₁ idx count : ℕ) : ℕ → ℕ → ℕ :=
  if idx + 1 < count then Function.update vals u₁ (Function.update (vals u₁) idx
    (vals u₁ (count - 1))) else vals

private abbrev hitMap2 (fe : RootForestEnv) (mem : ℕ → ℕ) (u₁ idx count : ℕ) : ℕ → Option ℕ :=
  if idx + 1 < count then Function.update (rootMapOf fe mem u₁) (readRootKey fe mem u₁ (count - 1))
    (some idx) else rootMapOf fe mem u₁

private abbrev hitCounts (fe : RootForestEnv) (mem : ℕ → ℕ) (u₁ count : ℕ) : ℕ → ℕ :=
  Function.update (rootCountsOf fe mem) u₁ (count - 1)

private theorem hitMap2_eq_of_ne {fe : RootForestEnv} {mem : ℕ → ℕ} {u₁ idx count k' : ℕ}
    (h : ¬(idx + 1 < count ∧ k' = readRootKey fe mem u₁ (count - 1))) :
    hitMap2 fe mem u₁ idx count k' = rootMapOf fe mem u₁ k' := by
  by_cases hlt : idx + 1 < count
  · exact (congrFun (ite_eq_left hlt) k').trans (Function.update_of_ne (fun e => h ⟨hlt, e⟩) _ _)
  · exact congrFun (ite_eq_right hlt) k'

private theorem rootDeleteHit_inj_u {fe : RootForestEnv} {mem₀ mem₄ : ℕ → ℕ} {u₁ idx count : ℕ}
    (hcnt : count = readRootCount fe mem₀ u₁) (hc_tc : count ≤ fe.tableCap1)
    (hinj : ∀ i < readRootCount fe mem₀ u₁, ∀ j < readRootCount fe mem₀ u₁,
      readRootKey fe mem₀ u₁ i = readRootKey fe mem₀ u₁ j → i = j)
    (hkq4_u : ∀ i < fe.tableCap1, readRootKey fe mem₄ u₁ i =
      if i = idx ∧ idx + 1 < count then readRootKey fe mem₀ u₁ (count - 1)
      else readRootKey fe mem₀ u₁ i) :
    ∀ i < count - 1, ∀ j < count - 1,
      readRootKey fe mem₄ u₁ i = readRootKey fe mem₄ u₁ j → i = j := by
  intro i hi j hj heq
  rw [hkq4_u i (by omega), hkq4_u j (by omega)] at heq
  split_ifs at heq <;> have := hinj _ (by omega) _ (by omega) heq <;> omega

private theorem rootDeleteHit_map_u {fe : RootForestEnv} {mem₀ mem₄ : ℕ → ℕ} {u₁ k idx count : ℕ}
    (hcnt : count = readRootCount fe mem₀ u₁) (hidx_cnt : idx < count) (hc_tc : count ≤
      fe.tableCap1) (hinj_u : ∀ i < readRootCount fe mem₀ u₁, ∀ j < readRootCount fe mem₀ u₁,
      readRootKey fe mem₀ u₁ i = readRootKey fe mem₀ u₁ j → i = j) (hmap : rootMapOf fe mem₀ u₁ k =
      some idx) (hrc4_u : readRootCount fe mem₄ u₁ = count - 1) (hkq4_u : ∀ i < fe.tableCap1,
      readRootKey fe mem₄ u₁ i = if i = idx ∧ idx + 1 < count then readRootKey fe mem₀ u₁
      (count - 1) else readRootKey fe mem₀ u₁ i) : (∀ i < count - 1, ∀ j < count - 1,
      readRootKey fe mem₄ u₁ i = readRootKey fe mem₄ u₁ j → i = j) ∧ rootMapOf fe mem₄ u₁ =
      Function.update (hitMap2 fe mem₀ u₁ idx count) k none := by
  obtain ⟨_, hk_idx⟩ := (rootMapPrefix_eq_some_iff hinj_u).mp hmap
  have hinj4_u := rootDeleteHit_inj_u hcnt hc_tc hinj_u hkq4_u
  refine ⟨hinj4_u, funext fun k' => ?_⟩
  rw [rootMapOf, hrc4_u]
  rcases eq_or_ne k' k with rfl | hkk
  · rw [Function.update_self]
    simp only [rootMapPrefix, List.find?_eq_none, List.mem_range, beq_iff_eq]
    intro j hj heq
    rw [hkq4_u j (by omega)] at heq
    split_ifs at heq <;>
      exact absurd (hinj_u _ (by omega) idx (hcnt ▸ hidx_cnt) (heq.trans hk_idx.symm)) (by omega)
  · rw [Function.update_of_ne hkk]
    by_cases hkl : idx + 1 < count ∧ k' = readRootKey fe mem₀ u₁ (count - 1)
    · rcases hkl with ⟨hlt, rfl⟩
      simp only [hitMap2, ite_eq_left hlt, Function.update_self]
      exact (rootMapPrefix_eq_some_iff hinj4_u).mpr ⟨Nat.lt_sub_of_add_lt hlt,
        (hkq4_u idx (hidx_cnt.trans_le hc_tc)).trans (ite_eq_left ⟨rfl, hlt⟩)⟩
    · rw [hitMap2_eq_of_ne hkl]
      rcases hm0 : rootMapOf fe mem₀ u₁ k' with _ | j
      · simp only [rootMapOf, rootMapPrefix, List.find?_eq_none, List.mem_range,
          beq_iff_eq] at hm0 ⊢
        intro j hj
        rw [hkq4_u j (by omega)]
        split_ifs <;> exact hm0 _ (by omega)
      · obtain ⟨hj_cnt, hkj⟩ := (rootMapPrefix_eq_some_iff hinj_u).mp hm0
        have hj_ne : j ≠ idx := fun h => hkk (hkj.symm.trans (h ▸ hk_idx))
        exact (rootMapPrefix_eq_some_iff hinj4_u).mpr
          ⟨Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt (hcnt ▸ hj_cnt)) fun hjl =>
              if hlt : idx + 1 < count then hkl ⟨hlt, hkj.symm.trans (hjl ▸ rfl)⟩
              else hj_ne (by omega),
            (hkq4_u j ((hcnt ▸ hj_cnt).trans_le hc_tc)).trans
              ((ite_eq_right fun h => hj_ne h.1).trans hkj)⟩

section HitVars
variable {U V n R p_min q_min p_max q_max : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}

private theorem rootDeleteHit_core_rep {u₁ k idx count : ℕ} {fe : RootForestEnv}
    {vals vals' : ℕ → ℕ → ℕ} {mem₀ mem₄ : ℕ → ℕ} (hcore : RootForestCoreRep h fe vals mem₀)
    (hu : u₁ < fe.numRoots) (hmap : rootMapOf fe mem₀ u₁ k = some idx)
    (hcnt : count = readRootCount fe mem₀ u₁) (hidx_cnt : idx < count) (hc_tc : count ≤
      fe.tableCap1) (hrc4_u : readRootCount fe mem₄ u₁ = count - 1)
    (hrc4_oth : ∀ u < fe.numRoots, u ≠ u₁ → readRootCount fe mem₄ u = readRootCount fe mem₀ u)
    (hri4 : ∀ u < fe.numRoots, readRootInsCount fe mem₄ u = readRootInsCount fe mem₀ u)
    (hpool4 : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe mem₄) vals' mem₄)
    (hkq4 : ∀ u < fe.numRoots, ∀ i < fe.tableCap1,
      readRootKey fe mem₄ u i = (if u = u₁ ∧ i = idx ∧ idx + 1 < count then
        readRootKey fe mem₀ u₁ (count - 1) else readRootKey fe mem₀ u i) ∧
      readRootQuot fe mem₄ u i = (if u = u₁ ∧ i = idx ∧ idx + 1 < count then
        readRootQuot fe mem₀ u₁ (count - 1) else readRootQuot fe mem₀ u i))
    (hsl4_u : ValidRootSlice (canonicalSchedule h) (readRootInsCount fe mem₀ u₁)
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice mem₄)
      (Function.update (hitMap2 fe mem₀ u₁ idx count) k none))
    (hsl4_oth : ∀ u < fe.numRoots, u ≠ u₁ → extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem₄ =
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem₀) :
    RootForestCoreRep h fe vals' mem₄ ∧ (∀ u < fe.numRoots, u ≠ u₁ → rootMapOf fe mem₄ u =
      rootMapOf fe mem₀ u) ∧ rootMapOf fe mem₄ u₁ = Function.update (hitMap2 fe mem₀ u₁ idx count)
      k none ∧ (∀ u < fe.numRoots, ∀ j < readRootCount fe mem₄ u, readRootQuot fe mem₄ u j =
      if u = u₁ ∧ j = idx ∧ idx + 1 < count then readRootQuot fe mem₀ u₁ (count - 1) else
      readRootQuot fe mem₀ u j) := by
  obtain ⟨hinj4_u, hmap4_u⟩ := rootDeleteHit_map_u hcnt hidx_cnt hc_tc (hcore.key_inj u₁ hu)
    hmap hrc4_u fun i hi => by simpa only [true_and] using (hkq4 u₁ hu i hi).1
  have hmap4_oth (u : ℕ) (hu' : u < fe.numRoots) (hne : u ≠ u₁) :
      rootMapOf fe mem₄ u = rootMapOf fe mem₀ u :=
    (congrArg (rootMapPrefix fe mem₄ u) (hrc4_oth u hu' hne)).trans (rootMapPrefix_congr fun i hi =>
      (hkq4 u hu' i (hi.trans_le (rootCount_le_tc hcore hu'))).1.trans
      (ite_eq_right fun h => hne h.1))
  have hrc4_le (u : ℕ) (hu' : u < fe.numRoots) :
      readRootCount fe mem₄ u ≤ readRootCount fe mem₀ u :=
    (eq_or_ne u u₁).elim (fun e => e ▸ hrc4_u ▸ hcnt ▸ Nat.sub_le count 1)
      fun hne => (hrc4_oth u hu' hne).le
  have hquot4 (u : ℕ) (hu' : u < fe.numRoots) (j : ℕ) (hj : j < readRootCount fe mem₄ u) :=
    (hkq4 u hu' j ((hj.trans_le (hrc4_le u hu')).trans_le (rootCount_le_tc hcore hu'))).2
  refine ⟨⟨hcore.fe_eq, hpool4, fun u hu' => (hri4 u hu').symm ▸ hcore.insCount_le u hu',
    fun u hu' j hj => ?_, fun u hu' => ?_, fun u hu' => ?_⟩, hmap4_oth, hmap4_u, hquot4⟩
  · rw [hquot4 u hu' j hj]
    split_ifs
    · exact hcore.quot_lt u₁ hu (count - 1) (by omega)
    · exact hcore.quot_lt u hu' j (hj.trans_le (hrc4_le u hu'))
  · rcases eq_or_ne u u₁ with rfl | hne
    · exact fun i hi j hj => hinj4_u i (hrc4_u ▸ hi) j (hrc4_u ▸ hj)
    · have hcc := hrc4_oth u hu' hne
      have hq (i : ℕ) (hi : i < readRootCount fe mem₄ u) :=
        (hkq4 u hu' i ((hcc ▸ hi).trans_le (rootCount_le_tc hcore hu'))).1.trans
          (ite_eq_right fun h => hne h.1)
      exact fun i hi j hj heq => hcore.key_inj u hu' i (hcc ▸ hi) j (hcc ▸ hj)
        ((hq i hi).symm.trans (heq.trans (hq j hj)))
  · exact (eq_or_ne u u₁).elim (fun e => e ▸ (hri4 u₁ hu).symm ▸ hmap4_u.symm ▸ hsl4_u)
      fun hne => (hri4 u hu').symm ▸ (hmap4_oth u hu' hne).symm ▸ (hsl4_oth u hu' hne).symm ▸
        hcore.slice_valid u hu'

private theorem hitMid_framedTriple {w totalBits u₁ idx : ℕ} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s s1 : Memory.State} (hcore : RootForestCoreRep h fe vals s.mem)
    (hv1 : RootForestEnvValid w totalBits V fe s1) (hwf1 : Memory.WellFormed w s1)
    (hu : u₁ < fe.numRoots) (hidx_cnt : idx < readRootCount fe s.mem u₁)
    (hpool1 : RootPoolRep V (rootPoolEnv fe)
      (hitCounts fe s.mem u₁ (readRootCount fe s.mem u₁)) vals s1.mem)
    (hhdr1 : ∀ u < fe.numRoots, readRootCount fe s1.mem u = readRootCount fe s.mem u ∧
      readRootInsCount fe s1.mem u = readRootInsCount fe s.mem u)
    (hsl1_all : ∀ u < fe.numRoots, extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s1.mem =
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s.mem)
    (hkq1_all : ∀ u < fe.numRoots, ∀ i < fe.tableCap1, readRootKey fe s1.mem u i =
      readRootKey fe s.mem u i ∧ readRootQuot fe s1.mem u i = readRootQuot fe s.mem u i) :
    let count := readRootCount fe s.mem u₁
    Memory.FramedTriple w s1 (hitMidGenProg (fe, (u₁, idx, count, vals u₁ (count - 1)))) 300
      (forestRegion fe totalBits w) fun r t => r = vals u₁ idx ∧ Memory.WellFormed w t ∧
      t.frontier = s1.frontier ∧ rootPoolPot (rootPoolEnv fe) (hitCounts fe s.mem u₁ count) t.mem =
        rootPoolPot (rootPoolEnv fe) (hitCounts fe s.mem u₁ count) s1.mem ∧
      RootPoolRep V (rootPoolEnv fe) (hitCounts fe s.mem u₁ count) (hitVals vals u₁ idx count)
        t.mem ∧
      (∀ u < fe.numRoots, readRootCount fe t.mem u = readRootCount fe s.mem u ∧
        readRootInsCount fe t.mem u = readRootInsCount fe s.mem u) ∧
      (∀ u < fe.numRoots, ∀ i < fe.tableCap1,
        readRootKey fe t.mem u i = (if u = u₁ ∧ i = idx ∧ idx + 1 < count then
          readRootKey fe s.mem u₁ (count - 1) else readRootKey fe s.mem u i) ∧
        readRootQuot fe t.mem u i = (if u = u₁ ∧ i = idx ∧ idx + 1 < count then
          readRootQuot fe s.mem u₁ (count - 1) else readRootQuot fe s.mem u i)) ∧
      ValidRootSlice (canonicalSchedule h) (readRootInsCount fe s.mem u₁)
        (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice t.mem)
        (hitMap2 fe s.mem u₁ idx count) ∧
      (∀ u < fe.numRoots, u ≠ u₁ → extractBTreeSlice (rootSliceEnv fe u) fe.nSlice t.mem =
        extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s.mem) ∧
      forestDisj fe w s1.mem t.mem := by
  intro count
  have hlast_lt : count - 1 < count := Nat.sub_lt (Nat.zero_lt_of_lt hidx_cnt) Nat.one_pos
  have hlast_tc : count - 1 < fe.tableCap1 := hlast_lt.trans_le (rootCount_le_tc hcore hu)
  by_cases hlt : idx + 1 < count
  · rw [hitMidGenProg, ite_eq_left hlt]
    have hkq1_l := hkq1_all u₁ hu (count - 1) hlast_tc
    refine (rootDeleteSwapMid_framedTriple hv1 hwf1 hcore.fe_eq hpool1 hu (by omega) hlast_tc
      (Function.update_self ..) ((hcore.pool.root_bounds u₁ hu).2.2.2 _
        ((rootCountsOf_eq_of hu).symm ▸ hlast_lt)) (readBitsAt_lt ..)
      (hkq1_l.2 ▸ congrArg RootForestEnv.quot1Bits hcore.fe_eq ▸
        (hcore.quot_lt u₁ hu _ hlast_lt).trans_le (Nat.le_pow_clog Nat.one_lt_two _))
      ((hhdr1 u₁ hu).2 ▸ hcore.insCount_le u₁ hu)
      ((hhdr1 u₁ hu).2 ▸ hsl1_all u₁ hu ▸ hcore.slice_valid u₁ hu)).mono le_rfl
      fun r t ⟨hr, hwf2, hfr2, hpool2, hpot2, hhdr2, hk2, hq2, hkq2_oth, hsl2, hsl2_oth,
        hdis2⟩ => ?_
    have hrm := (rootMapPrefix_eq_some_iff (hcore.key_inj u₁ hu)).mpr ⟨hlast_lt, rfl⟩
    refine ⟨hr, hwf2, hfr2, hpot2, by simpa only [hitVals, ite_eq_left hlt] using hpool2,
      fun u hu' => ⟨(hhdr2 u hu').1.trans (hhdr1 u hu').1, (hhdr2 u hu').2.trans (hhdr1 u hu').2⟩,
      fun u hu' i hi' => ?_, by simpa only [hitMap2, ite_eq_left hlt, (hhdr1 u₁ hu).2, hkq1_l.1,
        rootMapOf, hrm, Option.isSome_some, ↓reduceIte] using hsl2,
      fun u hu' hne => (hsl2_oth u hu' hne).trans (hsl1_all u hu'), hdis2⟩
    by_cases hs : u = u₁ ∧ i = idx
    · rcases hs with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl, hlt⟩, ite_eq_left ⟨rfl, rfl, hlt⟩]
      exact ⟨hk2.trans hkq1_l.1, hq2.trans hkq1_l.2⟩
    · rw [ite_eq_right fun h => hs ⟨h.1, h.2.1⟩, ite_eq_right fun h => hs ⟨h.1, h.2.1⟩]
      have hne := not_and_or.mp hs
      exact ⟨(hkq2_oth u hu' i hi' hne).1.trans (hkq1_all u hu' i hi').1,
        (hkq2_oth u hu' i hi' hne).2.trans (hkq1_all u hu' i hi').2⟩
  · rw [hitMidGenProg, ite_eq_right hlt]
    exact Memory.FramedTriple.pure ⟨congrArg (vals u₁) (by omega), hwf1, rfl, rfl,
      by simpa only [hitVals, ite_eq_right hlt] using hpool1, hhdr1,
      fun u hu' i hi' => by simpa only [hlt, and_false, ↓reduceIte] using hkq1_all u hu' i hi',
      by simpa only [hitMap2, ite_eq_right hlt, hsl1_all u₁ hu] using hcore.slice_valid u₁ hu,
      fun u hu' _ => hsl1_all u hu', fun _ _ _ => rfl⟩

private theorem rootCount_pred_lt_pow {w totalBits V c : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s) (hc : c ≤ fe.tableCap1) :
    c - 1 < 2 ^ fe.ptrBits :=
  ((Nat.sub_le c 1).trans hc).trans_lt ((Nat.le_mul_of_pos_left _ Nat.two_pos).trans_lt
    ((Nat.lt_add_of_pos_right Nat.two_pos).trans hv.two_tableCap1_add_two_lt_pow))

private theorem ftBind {w c₁ c₂ : ℕ} {S₁ S : Set ℕ} {α β : Type} {s : Memory.State}
    {p : Memory.Prog α} {k : α → Memory.Prog β} {P : α → Memory.State → Prop}
    {Q : β → Memory.State → Prop}
    (hp : Memory.FramedTriple w s p c₁ S₁ P) (hS : S₁ ⊆ S)
    (hk : ∀ a t, P a t → memoryCost p s ≤ c₁ →
      memoryCost (p >>= k) s = memoryCost p s + memoryCost (k a) t →
      Memory.FramedTriple w t (k a) c₂ S Q) :
    Memory.FramedTriple w s (p >>= k) (c₁ + c₂) S Q :=
  ((framedTriple_with_realization (hp.frame_mono hS)).mono le_rfl fun _ _ ⟨hr, hs, hP⟩ =>
    hk _ _ hP (memoryCost_eq_totalCost w p s ▸ hp.cost_le)
      (by rw [memoryCost_bind', ← hs, ← hr])).bind_same

private theorem rootDeleteHit_framedTriple {w totalBits u₁ k idx : ℕ} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s) (hcore : RootForestCoreRep h fe vals s.mem)
    (hu : u₁ < fe.numRoots) (hk : k < 2 ^ fe.fpBits) (hmap : rootMapOf fe s.mem u₁ k = some idx) :
    let count := readRootCount fe s.mem u₁
    let prog := rootDeleteHitGenProg (fe, (u₁, k, idx))
    Memory.FramedTriple w s prog (36 * fe.slabSize + 590) (forestRegion fe totalBits w)
      fun res t => Memory.WellFormed w t ∧ t.frontier = s.frontier ∧ res = ⟨1, readRootQuot fe
        s.mem u₁ idx, vals u₁ idx⟩ ∧ memoryCost prog s + rootForestPot fe t.mem ≤ rootForestPot
        fe s.mem + 782 ∧ RootForestCoreRep h fe (hitVals vals u₁ idx count) t.mem ∧ (∀ u <
        fe.numRoots, u ≠ u₁ → rootMapOf fe t.mem u = rootMapOf fe s.mem u) ∧ rootMapOf fe t.mem u₁
        = Function.update (hitMap2 fe s.mem u₁ idx count) k none ∧ (∀ u < fe.numRoots, ∀ j <
        readRootCount fe t.mem u, readRootQuot fe t.mem u j = if u = u₁ ∧ j = idx ∧ idx + 1 < count
        then readRootQuot fe s.mem u₁ (count - 1) else readRootQuot fe s.mem u j) ∧ forestDisj fe
        w s.mem t.mem := by
  intro count prog
  rcases hv.w_eq with rfl
  obtain ⟨hidx_cnt, _⟩ := (rootMapPrefix_eq_some_iff (hcore.key_inj u₁ hu)).mp hmap
  refine (ftBind (c₂ := 36 * (rootPoolEnv fe).slabSize + 8 + 578)
    (hitReadPrefix_framedTriple hv hu (hidx_cnt.trans_le (rootCount_le_tc hcore hu)))
    (Set.empty_subset _) fun _ _ ⟨hrcq, hs0⟩ hm0 hmc0 => ?_).mono
    (show 4 + (36 * fe.slabSize + 8 + 578) ≤ _ from by omega) fun _ _ h => h
  simp only [hs0, hrcq] at hmc0 ⊢
  rw [hitPopGenProg_eq]
  refine ftBind (c₂ := 578) (poolPopBack_framedTriple hv.pool hwf hv.frontier_le
    (rootPoolPtrBounds_of_valid hv) hcore.pool hu (rootCountsOf_eq_of hu).symm
    (Nat.zero_lt_of_lt hidx_cnt)) Set.Subset.rfl
    fun _ s1 ⟨hvL, hfr1, hwf1, hpot1, hpool1, hdis1⟩ _ hmc1 => ?_
  have hv1 := hv.of_frontier hfr1.ge
  have hP := pool_write_frame rfl fun _ _ h => hdis1 _ _ (Or.inl h)
  rw [hvL] at hmc1 ⊢
  refine ftBind (c₂ := 278)
    (hitMid_framedTriple hcore hv1 hwf1 hu hidx_cnt hpool1 hP.2.1 hP.2.2.1 hP.2.2.2) Set.Subset.rfl
    fun _ s2 ⟨hvDel, hwf2, hf2, hpot2, hpool2, hhdr2, hkq2, hsl2, hsl2_oth, hdis2⟩ hm2 hmc2 => ?_
  rw [hitTailGenProg, mkRootSliceEnvGenProg_eq, pure_bind, bind_assoc]
  refine ftBind (c₂ := 4) (btreeDeleteGenProg_framedTriple ((hv1.of_frontier hf2.ge).slice hu) hwf2
    (validRootSlice_toBTreeSliceRep u₁ hcore.fe_eq (hcore.insCount_le u₁ hu) hsl2) hk)
    (fun _ ha => ha) fun _ s3 ⟨hwf3, hf3, hdel_sl, _, hdis3, _⟩ hm3 hmc3 => ?_
  refine ftBind (c₂ := 0) (writeRootHdr_framedTriple ((hv1.of_frontier hf2.ge).of_frontier hf3.ge)
    hwf3 (by omega) (rootCount_pred_lt_pow hv (rootCount_le_tc hcore hu))) Set.Subset.rfl
    fun _ s4 ⟨hwf4, hfr4, hrc4, hoth4, hdis4⟩ hm4 hmc4 => ?_
  have hD := slice_write_frame (V := V) rfl hu hdis3
  obtain ⟨hpool3, hpot3⟩ := slice_disj_pool_pot rfl hu hdis3 hpool2
  have hH := hdr_write_frame (V := V) rfl fun _ _ h => hdis4 _ _ (Or.inr h)
  have hrc4_oth u (hu' : u < fe.numRoots) (hne : u ≠ u₁) :=
    (hoth4 (2 * u) (by omega) (by omega)).trans ((hD.2.1 u hu').1.trans (hhdr2 u hu').1)
  have hri4 u (h : u < fe.numRoots) : readRootInsCount fe s4.mem u = readRootInsCount fe s.mem u :=
    (hoth4 (2 * u + 1) (by omega) (by omega)).trans ((hD.2.1 u h).2.trans (hhdr2 u h).2)
  have hcnt4 : rootCountsOf fe s4.mem = hitCounts fe s.mem u₁ count := funext fun u => by
    rcases eq_or_ne u u₁ with rfl | hne
    · simpa only [rootCountsOf, hu, ↓reduceIte, readRootCount, rootCountOff, hitCounts,
        Function.update_self, count] using hrc4
    · simpa only [rootCountsOf, readRootCount, rootCountOff, hitCounts,
        Function.update_of_ne hne] using ite_congr rfl (fun hu' => hrc4_oth u hu' hne) fun _ => rfl
  have := rootOff_le fe
  obtain ⟨hcore4, hmap4_oth, hmap4_u, hquot4⟩ := rootDeleteHit_core_rep hcore hu hmap rfl hidx_cnt
    (rootCount_le_tc hcore hu) hrc4 hrc4_oth hri4 (hcnt4 ▸ hH.2.2.1 _ _ hpool3) (fun u hu' i hi' =>
      ⟨(hH.2.1 u hu' i).1.trans ((hD.2.2.1 u hu' i hi').1.trans (hkq2 u hu' i hi').1),
       (hH.2.1 u hu' i).2.trans ((hD.2.2.1 u hu' i hi').2.trans (hkq2 u hu' i hi').2)⟩)
    (validRootSlice_delete_spec (u₁ := u₁) hcore.fe_eq (hcore.fe_eq ▸ hcore.insCount_le u₁ hu)
      hsl2 hk ((hH.1 u₁ hu).trans hdel_sl))
    fun u hu' hne => (hH.1 u hu').trans ((hD.2.2.2.2.1 u hu' hne).trans (hsl2_oth u hu' hne))
  refine Memory.FramedTriple.pure ⟨hwf4, hfr4.trans (hf3.trans (hf2.trans hfr1)),
    congrArg (RootQueryResult.mk 1 _) hvDel, ?_, hcore4, hmap4_oth, hmap4_u, hquot4,
    fun _ _ hd => (hdis4 _ _ (hd.imp id fun _ => by omega)).trans <|
      (slice_disj_forest hu hdis3 _ _ hd).trans <| (hdis2 _ _ hd).trans <|
      pool_disj_forest (fun _ _ h => hdis1 _ _ (h.imp id .inr)) _ _ hd⟩
  dsimp only [prog, rootDeleteHitGenProg, rootForestPot]
  rw [hmc0, hitPopGenProg_eq, hmc1, hmc2, hitTailGenProg, mkRootSliceEnvGenProg_eq, pure_bind,
    bind_assoc, hmc3, hmc4, memoryCost_pure, hcnt4, hH.2.2.2, hpot3, hpot2,
    sum_congr rfl (g := fun u => readRootInsCount fe s.mem u) fun u h => hri4 u (mem_range.mp h)]
  dsimp only [hitCounts, count]
  omega

private theorem hit_mid_post {w totalBits u₁ k idx : ℕ} {fe : RootForestEnv} {vals : ℕ → ℕ → ℕ}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s) (hwf : Memory.WellFormed w s)
    (hcore : RootForestCoreRep h fe vals s.mem) (hu : u₁ < fe.numRoots)
    (hmap : rootMapOf fe s.mem u₁ k = some idx) :
    let count := readRootCount fe s.mem u₁
    let s1 := (Memory.spec 0).clientState s (poolPopBackGenProg (rootPoolEnv fe, (u₁, count)))
    let s2 := (Memory.spec 0).clientState s1 (hitMidGenProg (fe, (u₁, idx, count,
      (Memory.spec 0).clientResult s (poolPopBackGenProg (rootPoolEnv fe, (u₁, count))))))
    RootForestEnvValid w totalBits V fe s2 ∧ BTreeSliceRep (rootSliceEnv fe u₁) fe.nSlice
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s2.mem)
      (hitMap2 fe s.mem u₁ idx count) := by
  intro count s1 s2
  obtain ⟨hidx_cnt, _⟩ := (rootMapPrefix_eq_some_iff (hcore.key_inj u₁ hu)).mp hmap
  obtain ⟨hvLast, hfr1, hwf1, _, hpool1, hdis1⟩ := clientResult_width w _ _ ▸
    clientState_width w _ _ ▸ (poolPopBack_framedTriple hv.pool hwf hv.frontier_le
      (rootPoolPtrBounds_of_valid hv) hcore.pool hu (rootCountsOf_eq_of hu).symm
      (Nat.zero_lt_of_lt hidx_cnt)).post
  have hv1 := hv.of_frontier hfr1.ge
  have hP := pool_write_frame hv.w_eq fun _ _ h => hdis1 _ _ (Or.inl h)
  obtain ⟨_, _, hfr2, _, _, _, _, hsl2, _, _⟩ := clientState_width w _ _ ▸
    (hitMid_framedTriple hcore hv1 hwf1 hu hidx_cnt hpool1 hP.2.1 hP.2.2.1 hP.2.2.2).post
  dsimp only [s2]
  rw [hvLast]
  exact ⟨hv1.of_frontier hfr2.ge,
    validRootSlice_toBTreeSliceRep u₁ hcore.fe_eq (hcore.insCount_le u₁ hu) hsl2⟩

end HitVars

private theorem hitReadPrefix_post {U V n R p_min q_min p_max q_max w totalBits u₁ k idx : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {vals : ℕ → ℕ → ℕ}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hcore : RootForestCoreRep h fe vals s.mem) (hu : u₁ < fe.numRoots)
    (hmap : rootMapOf fe s.mem u₁ k = some idx) :
    idx < readRootCount fe s.mem u₁ ∧
    (Memory.spec 0).clientResult s (hitReadPrefixGenProg (fe, (u₁, idx))) =
      (readRootCount fe s.mem u₁, readRootQuot fe s.mem u₁ idx) ∧
    (Memory.spec 0).clientState s (hitReadPrefixGenProg (fe, (u₁, idx))) = s :=
  have hidx := ((rootMapPrefix_eq_some_iff (hcore.key_inj u₁ hu)).mp hmap).1
  ⟨hidx, clientResult_width w _ _ ▸ clientState_width w _ _ ▸
    (hitReadPrefix_framedTriple hv hu (hidx.trans_le (rootCount_le_tc hcore hu))).post⟩

private theorem realizes_rootDeleteHitGen : Realizes .exact rootDeleteHitGenProg encode encode
    RootDeleteHitPre (fun _ _ => 0) := by
  realize [realizes_hitReadPrefixGen, realizes_hitPopGen, realizes_hitMidGen, realizes_hitTailGen]
  · obtain ⟨t, V, _, hv, hu, _, hmap, _, _, _, _, _, _, _, _, hcore⟩ := h
    exact ⟨t, V, hv, hu,
      (hitReadPrefix_post hv hcore hu hmap).1.trans_le (rootCount_le_tc hcore hu)⟩
  · obtain ⟨t, V, vals, hv, hu, _, hmap, _, _, _, _, _, _, _, _, hcore⟩ := h
    obtain ⟨hidx, hr, hs⟩ := hitReadPrefix_post hv hcore hu hmap
    rw [hs, hr]
    exact ⟨t, V, vals, hv, hcore.pool, hu, rfl, Nat.zero_lt_of_lt hidx⟩
  · obtain ⟨t, V, vals, hv, hu, _, hmap, U, n, R, p_min, q_min, p_max, q_max, hreg, hcore⟩ := h
    rcases hv.w_eq with rfl
    obtain ⟨hidx, hr, hs⟩ := hitReadPrefix_post hv hcore hu hmap
    have hc_tc := rootCount_le_tc hcore hu
    rw [hs, hr, hitPopGenProg_eq]
    obtain ⟨hvL, hfr1, _, _, hpool1, hdis1⟩ := clientResult_width _ _ _ ▸
      clientState_width _ _ _ ▸ (poolPopBack_framedTriple hv.pool hmem hv.frontier_le
        (rootPoolPtrBounds_of_valid hv) hcore.pool hu (rootCountsOf_eq_of hu).symm
        (Nat.zero_lt_of_lt hidx)).post
    have hv1 := hv.of_frontier hfr1.ge
    have hP := pool_write_frame rfl fun _ _ h => hdis1 _ _ (Or.inl h)
    have hlast := Nat.sub_lt (Nat.zero_lt_of_lt hidx) Nat.one_pos
    exact ⟨t, V, hv1, hidx, hc_tc, fun hlt => ⟨t, V, _, vals, hv1, hpool1, hu, by omega,
      hlast.trans_le hc_tc, Function.update_self .., hvL ▸ (hcore.pool.root_bounds _ hu).2.2.2 _
        ((rootCountsOf_eq_of hu).symm ▸ hlast), readBitsAt_lt ..,
      (hP.2.2.2 _ hu _ (hlast.trans_le hc_tc)).2 ▸ congrArg RootForestEnv.quot1Bits hcore.fe_eq ▸
        (hcore.quot_lt _ hu _ hlast).trans_le (Nat.le_pow_clog Nat.one_lt_two _),
      U, n, R, p_min, q_min, p_max, q_max, rootMapOf d.1 s.mem d.2.1, hreg, hcore.fe_eq,
      (hP.2.1 _ hu).2 ▸ hcore.insCount_le _ hu,
      (hP.2.1 _ hu).2 ▸ hP.2.2.1 _ hu ▸ hcore.slice_valid _ hu⟩⟩
  · obtain ⟨_, _, _, hv, hu, _, hmap, _, _, _, _, _, _, _, _, hcore⟩ := h
    obtain ⟨hidx, hr, _⟩ := hitReadPrefix_post hv hcore hu hmap
    rw [hr]
    exact Nat.zero_lt_of_lt hidx
  · obtain ⟨t, V, _, hv, hu, hk, hmap, _, _, _, _, _, _, _, _, hcore⟩ := h
    obtain ⟨_, hr, hs⟩ := hitReadPrefix_post hv hcore hu hmap
    rw [hs, hr, hitPopGenProg_eq]
    obtain ⟨hv2, hbrep2⟩ := hit_mid_post hv hmem hcore hu hmap
    exact ⟨t, V, _, hv2, hbrep2, hu, hk, rootCount_pred_lt_pow hv (rootCount_le_tc hcore hu)⟩
  · exact match h with
      | ⟨_, _, _, hv, _⟩ =>
        Nat.one_lt_two_pow (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 95) hv.w_ge).ne'

/-! ## Section 3: Top-Level `rootDeleteGenProg` and Public Certificates -/

/-- Amortized `O(1)` deletion in root `u₁`: deletes `k` if present, returning `⟨1, qDel, vDel⟩` on
hit and `⟨0, 0, 0⟩` on miss, with `memoryCost prog s + rootForestPot fe t.mem ≤
rootForestPot fe s.mem + 1044` (lifting to `O(memoryCost + 1)` native Word-RAM instructions via
`realizes_rootDeleteGen`). -/
def rootDeleteGenProg : RootForestEnv × (ℕ × ℕ) → Memory.Prog RootQueryResult
  | (fe, (u₁, k)) => do
    let se ← mkRootSliceEnvGenProg (fe, u₁)
    let (hit, idx) ← btreeLookupGenProg (se, k)
    if hit = 1 then rootDeleteHitGenProg (fe, ⟨u₁, k, idx⟩) else pure ⟨0, 0, 0⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `rootDeleteGenProg` over
`RootPointOpPre`. -/
theorem realizes_rootDeleteGen :
    Realizes .exact rootDeleteGenProg encode encode RootPointOpPre (fun _ _ => 0) := by
  realize [realizes_mkRootSliceEnvGen, realizes_btreeLookupGen, realizes_rootDeleteHitGen] <;>
    try rw [clientState_mkRootSliceEnvGenProg, clientResult_mkRootSliceEnvGenProg]
  · exact match h with | ⟨_, V, _, _, _, _, _, _, t, _, _, hv, _, hu, _⟩ => ⟨t, V, hv, hu⟩
  · exact match h with
      | ⟨_, _, _, _, _, _, _, _, t, _, _, hv, hcore, hu, hk⟩ =>
        ⟨t, d.1.nSlice, _, hv.slice hu, validRootSlice_toBTreeSliceRep _ hcore.fe_eq
          (hcore.insCount_le _ hu) (hcore.slice_valid _ hu), hk⟩
  · exact match h with
      | ⟨_, _, _, _, _, _, _, _, _, _, _, hv, _⟩ =>
        Nat.one_lt_two_pow (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 95) hv.w_ge).ne'
  · obtain ⟨U, V, n, R, p_min, q_min, p_max, q_max, t, vals, hreg, hv, hcore, hu, hk⟩ := h
    obtain ⟨hst, hres⟩ := clientResult_width w _ _ ▸ clientState_width w _ _ ▸
      (btreeLookupGenProg_framedTriple (hv.slice hu) (validRootSlice_toBTreeSliceRep _ hcore.fe_eq
        (hcore.insCount_le _ hu) (hcore.slice_valid _ hu)) hk).post
    rcases hmap : rootMapOf d.1 s.mem d.2.1 d.2.2 with _ | idx <;> rw [hmap] at hres
    · rw [clientState_mkRootSliceEnvGenProg, clientResult_mkRootSliceEnvGenProg] at hc
      exact absurd ((congrArg Prod.fst hres).symm.trans hc) Nat.zero_ne_one
    · rw [hst, hres]
      exact ⟨t, V, vals, hv, hu, hk, hmap, U, n, R, p_min, q_min, p_max, q_max, hreg, hcore⟩

section StorageRepVars
variable {U V n R p_min q_min p_max q_max : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
  {fe : RootForestEnv} {vals : ℕ → ℕ → ℕ}
  {rootsTbl : Fin ((canonicalSchedule h).numNodes 1) →
    StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
      ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
  (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (k : Fin (2 ^ (canonicalSchedule h).idBits 1))

private theorem rootDelete_hit_storageRep {idx : ℕ} {mem₀ mem' : ℕ → ℕ}
    (hcore : RootForestCoreRep h fe vals mem₀) (hq_tbl : ∀ u' k', ((rootsTbl u').query k').map
      (fun qv => (qv.1.val, qv.2.val)) = (rootMapOf fe mem₀ u'.val k'.val).map fun i =>
      (readRootQuot fe mem₀ u'.val i, vals u'.val i)) (hmap : rootMapOf fe mem₀ u₁.val k.val =
      some idx) (hcore' : RootForestCoreRep h fe (hitVals vals u₁.val idx (readRootCount fe mem₀
      u₁.val)) mem') (hmap'_oth : ∀ u < fe.numRoots, u ≠ u₁.val → rootMapOf fe mem' u = rootMapOf
      fe mem₀ u) (hmap'_u : rootMapOf fe mem' u₁.val = Function.update (hitMap2 fe mem₀ u₁.val idx
      (readRootCount fe mem₀ u₁.val)) k.val none) (hquot' : ∀ u < fe.numRoots, ∀ j < readRootCount
      fe mem' u, readRootQuot fe mem' u j = if u = u₁.val ∧ j = idx ∧ idx + 1 < readRootCount fe
      mem₀ u₁.val then readRootQuot fe mem₀ u₁.val (readRootCount fe mem₀ u₁.val - 1) else
      readRootQuot fe mem₀ u j) : RootStorageRep h fe (Function.update rootsTbl u₁ ((rootsTbl
      u₁).delete k)) mem' := by
  have hu : u₁.val < fe.numRoots := hcore.fe_eq ▸ u₁.isLt
  have hq_of {u k' j : ℕ} (hu' : u < fe.numRoots) (hm' : rootMapOf fe mem' u k' = some j) :=
    hquot' u hu' j ((rootMapPrefix_eq_some_iff (hcore'.key_inj u hu')).mp hm').1
  refine ⟨_, hcore', fun u' k' => ?_⟩
  have hu' : u'.val < fe.numRoots := hcore.fe_eq ▸ u'.isLt
  rcases eq_or_ne u' u₁ with rfl | hu_ne
  · rw [Function.update_self, StorageTable.query_delete, hmap'_u]
    rcases eq_or_ne k' k with rfl | hk_ne
    · simp only [Function.update_self, Option.map_none]
    · have hne_k : k'.val ≠ k.val := Fin.val_ne_of_ne hk_ne
      rw [Function.update_of_ne hk_ne, Function.update_of_ne hne_k]
      set count := readRootCount fe mem₀ u'.val
      by_cases hsw : idx + 1 < count ∧ k'.val = readRootKey fe mem₀ u'.val (count - 1)
      · rcases hsw with ⟨hlt, hkl⟩
        have hm0 := (rootMapPrefix_eq_some_iff (hcore.key_inj u'.val hu)).mpr ⟨by omega, hkl.symm⟩
        have hm' : rootMapOf fe mem' u'.val k'.val = some idx := by
          rw [hmap'_u, Function.update_of_ne hne_k, hitMap2, ite_eq_left hlt, hkl,
            Function.update_self]
        rw [hitMap2, ite_eq_left hlt, hkl, Function.update_self, Option.map_some, hq_tbl u' k',
          show rootMapOf fe mem₀ u'.val k'.val = some (count - 1) from hm0, Option.map_some,
          hq_of hu hm', ite_eq_left ⟨rfl, rfl, hlt⟩, hitVals, ite_eq_left hlt, Function.update_self,
          Function.update_self]
      · have hm2 := hitMap2_eq_of_ne hsw
        rw [hm2, hq_tbl u' k']
        rcases hm0 : rootMapOf fe mem₀ u'.val k'.val with _ | j
        · rfl
        · have hj_ne : j ≠ idx := fun hji => hne_k (((rootMapPrefix_eq_some_iff
            (hcore.key_inj u'.val hu)).mp hm0).2.symm.trans (hji ▸ ((rootMapPrefix_eq_some_iff
            (hcore.key_inj u'.val hu)).mp hmap).2))
          rw [Option.map_some, Option.map_some, hq_of hu (by rw [hmap'_u,
            Function.update_of_ne hne_k, hm2, hm0]), ite_eq_right fun h => hj_ne h.2.1, hitVals]
          split_ifs <;> first | rw [Function.update_self, Function.update_of_ne hj_ne] | rfl
  · have hne_u : u'.val ≠ u₁.val := Fin.val_ne_of_ne hu_ne
    rw [Function.update_of_ne hu_ne, hmap'_oth u'.val hu' hne_u, hq_tbl u' k']
    rcases hm0 : rootMapOf fe mem₀ u'.val k'.val with _ | j
    · rfl
    · rw [Option.map_some, Option.map_some, hq_of hu' ((congrFun (hmap'_oth u'.val hu' hne_u)
        k'.val).trans hm0), ite_eq_right fun h => hne_u h.1, hitVals]
      split_ifs <;> first | rw [Function.update_of_ne hne_u] | rfl

end StorageRepVars

/-- `Memory.FramedTriple` specification (`cost ≤ 36 * fe.slabSize + 852`, amortized
`memoryCost prog s + rootForestPot fe t.mem ≤ rootForestPot fe s.mem + 1044`) for
`rootDeleteGenProg`, matching `StorageTable.delete` inside `RootStorageRep` while framing disjoint
bitstream bits, and `realizes_rootDeleteGen` lifts the cost bounds to `O(memoryCost + 1)` native
Word-RAM instructions. -/
theorem rootDeleteGenProg_framedTriple {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {rootsTbl : Fin ((canonicalSchedule h).numNodes 1) → StorageTable
      ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
      ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s) (hwf : Memory.WellFormed w s)
    (hrep : RootStorageRep h fe rootsTbl s.mem) (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (k : Fin (2 ^ (canonicalSchedule h).idBits 1)) :
    let prog := rootDeleteGenProg (fe, (u₁.val, k.val))
    let tbl' := (rootsTbl u₁).delete k
    Memory.FramedTriple w s prog (36 * fe.slabSize + 852) (Set.Ico fe.streamBase (fe.streamBase +
      packedWords totalBits 1 w)) fun res t => Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      res = (match (rootsTbl u₁).query k with | none => ⟨0, 0, 0⟩ | some (q, v) => ⟨1, q.val,
      v.val⟩) ∧ memoryCost prog s + rootForestPot fe t.mem ≤ rootForestPot fe s.mem + 1044 ∧
      RootStorageRep h fe (Function.update rootsTbl u₁ tbl') t.mem ∧ (∀ off width, (off + width ≤
      fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) → readBitsAt fe.streamBase off
      width w t.mem = readBitsAt fe.streamBase off width w s.mem) := by
  intro prog tbl'
  obtain ⟨vals, hcore, hq_tbl⟩ := hrep
  have hu : u₁.val < fe.numRoots := hcore.fe_eq ▸ u₁.isLt
  have hk : k.val < 2 ^ fe.fpBits := hcore.fe_eq ▸ k.isLt
  have hlk := framedTriple_with_realization (btreeLookupGenProg_framedTriple (hv.slice hu)
    (validRootSlice_toBTreeSliceRep u₁.val hcore.fe_eq (hcore.insCount_le u₁.val hu)
      (hcore.slice_valid u₁.val hu)) hk)
  have hm_lk := memoryCost_eq_totalCost w _ s ▸ hlk.cost_le
  dsimp only [prog]
  rw [rootDeleteGenProg, mkRootSliceEnvGenProg_eq, pure_bind]
  refine (((hlk.mono le_rfl fun _ t ⟨hr_eq, hs_eq, ht, hres⟩ => ?_).bind (c₁ := 262)
    (c₂ := 36 * fe.slabSize + 590)).mono (by omega) fun _ _ h => h).frame_mono
    (Set.empty_union _).subset
  rw [ht] at hs_eq ⊢
  have hq_map := hq_tbl u₁ k
  rcases hmap : rootMapOf fe s.mem u₁.val k.val with _ | idx <;> rw [hmap] at hres hq_map
  · rw [hres]
    dsimp only
    rw [ite_eq_right Nat.zero_ne_one, Option.map_eq_none_iff.mp hq_map]
    refine (Memory.FramedTriple.pure ⟨hwf, rfl, rfl, ?_, ⟨vals, hcore, fun u' k' => ?_⟩,
      fun _ _ _ => rfl⟩).mono (Nat.zero_le _) fun _ _ h => h
    · rw [memoryCost_bind', ← hs_eq, ← hr_eq, hres]
      simp only [Nat.zero_ne_one, ↓reduceIte, memoryCost_pure]
      omega
    · rcases eq_or_ne u' u₁ with rfl | hu_ne
      · rw [Function.update_self, StorageTable.query_delete]
        rcases eq_or_ne k' k with rfl | hk_ne
        · simp only [Function.update_self, hmap, Option.map_none]
        · rw [Function.update_of_ne hk_ne, hq_tbl u' k']
      · rw [Function.update_of_ne hu_ne, hq_tbl u' k']
  · rw [hres]
    dsimp only
    rw [ite_eq_left rfl]
    refine (rootDeleteHit_framedTriple hv hwf hcore hu hk hmap).mono le_rfl
      fun res t ⟨hwf_h, hfr_h, hr_h, hpot_h, hcore_h, hmap_oth, hmap_u, hquot_h, hdisj_h⟩ =>
        ⟨hwf_h, hfr_h, ?_, ?_,
          rootDelete_hit_storageRep u₁ k hcore hq_tbl hmap hcore_h hmap_oth hmap_u hquot_h, hdisj_h⟩
    · rcases hqk : (rootsTbl u₁).query k with _ | ⟨qf, vf⟩ <;> rw [hqk] at hq_map
      · cases hq_map
      · obtain ⟨hq_e, hv_e⟩ := Prod.mk.inj (Option.some.inj hq_map)
        exact hr_h.trans (congrArg₂ (RootQueryResult.mk 1) hq_e.symm hv_e.symm)
    · rw [memoryCost_bind', ← hs_eq, ← hr_eq, hres]
      simp only [↓reduceIte]
      omega

attribute [irreducible] rootDeleteGenProg

/-! ## Section 4: Closed Non-Vacuity Witness -/

private example : ∃ (U V n R p_min q_min p_max q_max w totalBits : ℕ) (hreg : ValidRegime U V n R
    p_min q_min p_max q_max) (s : Memory.State), 1 < V ∧
    let fe := canonicalRootForestEnv hreg w 0 0
    0 < fe.numRoots ∧
    let emptyTbls := fun (_ : Fin ((canonicalSchedule hreg).numNodes 1)) => StorageTable.empty _ _
      ((canonicalSchedule hreg).quotUniv_pos 1) (canonicalSchedule hreg).val_pos
    let u0 : Fin ((canonicalSchedule hreg).numNodes 1) := ⟨0, (canonicalSchedule hreg).numNodes_pos
      1⟩
    let k0 : Fin (2 ^ (canonicalSchedule hreg).idBits 1) := ⟨0, Nat.two_pow_pos _⟩
    Memory.FramedTriple w s (rootInitAllGenProg fe) (20 * fe.numRoots + 8) (forestRegion fe
      totalBits w) fun () t₁ => RootStorageRep hreg fe emptyTbls t₁.mem ∧ Memory.FramedTriple w t₁
      (rootDeleteGenProg (fe, (u0.val, k0.val))) (36 * fe.slabSize + 852) (forestRegion fe
      totalBits w) fun res t₂ => Memory.WellFormed w t₂ ∧ t₂.frontier = s.frontier ∧ res = ⟨0, 0,
      0⟩ ∧ memoryCost (rootDeleteGenProg (fe, (u0.val, k0.val))) t₁ + rootForestPot fe t₂.mem ≤
      rootForestPot fe t₁.mem + 1044 ∧ RootStorageRep hreg fe (Function.update emptyTbls u0
      ((emptyTbls u0).delete k0)) t₂.mem := by
  generalize htb : rootForestBits (canonicalRootForestEnv witnessRegime3 0 0 0) + 1 = totalBits
  generalize hw : max (2 * thresholdLogN 1 1) (Nat.clog 2 totalBits + 2) = w
  let s : Memory.State := { mem := fun _ => 0, frontier := packedWords totalBits 1 w }
  have hv := canonicalRootForestEnv_valid witnessRegime3 (totalBits := totalBits) (streamBase := 0)
    (forestBitOff := 0) (s := s)
    (by rw [← hw, thresholdN_eq 1 1, ← Nat.pow_mul, mul_comm]
        exact Nat.pow_le_pow_right Nat.two_pos (le_max_left _ _))
    ((Nat.le_succ 3).trans (Nat.pow_le_pow_right Nat.two_pos
      (hw ▸ (Nat.le_add_left 2 _).trans (le_max_right _ _))))
    (Nat.zero_add _ ▸ htb ▸ Nat.lt_succ_self _)
    ((Nat.le_pow_clog Nat.one_lt_two totalBits).trans
      (Nat.pow_le_pow_right Nat.two_pos (hw ▸ le_trans (Nat.le_add_right _ 2) (le_max_right _ _))))
    (Nat.zero_add _).le
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 95) hv.w_ge
  have hwf : Memory.WellFormed w s :=
    have hdiv : (totalBits * 1 + w - 1) / w ≤ totalBits := Nat.lt_succ_iff.mp <|
      Nat.div_lt_of_lt_mul <| Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.add_pos_right _ hw_pos)
        Nat.one_pos) (le_of_eq_of_le (congrArg (· + w) (Nat.mul_one totalBits))
          (Nat.mul_succ w totalBits ▸
            Nat.add_le_add_right (Nat.le_mul_of_pos_left totalBits hw_pos) w))
    have hc := Nat.le_pow_clog Nat.one_lt_two totalBits
    have h4 : 2 ^ Nat.clog 2 totalBits * 4 ≤ 2 ^ w :=
      Nat.pow_add 2 _ 2 ▸ Nat.pow_le_pow_right Nat.two_pos (hw ▸ le_max_right _ _)
    ⟨(Nat.add_le_add_right hdiv 2).trans_lt <|
        (Nat.add_lt_add_of_le_of_lt hc (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2)
          (Nat.le_mul_of_pos_left 3 (Nat.two_pow_pos _)))).trans_le <|
        (Nat.mul_one _ ▸ (Nat.mul_add (2 ^ Nat.clog 2 totalBits) 1 3).symm) ▸ h4,
      fun _ => Nat.two_pow_pos _⟩
  exact ⟨_, _, _, _, _, _, _, _, w, totalBits, witnessRegime3, s, by decide, hv.numRoots_pos,
    (rootInitAllGenProg_framedTriple hv hwf rfl).mono le_rfl fun _ t₁ ⟨hwf1, hfr1, _, hrep1, _⟩ =>
      ⟨hrep1, (rootDeleteGenProg_framedTriple (hv.of_frontier hfr1.ge) hwf1 hrep1 ⟨0,
        (canonicalSchedule witnessRegime3).numNodes_pos 1⟩ ⟨0, Nat.two_pow_pos _⟩).mono le_rfl
        fun res t₂ ⟨hwf2, hfr2, hres, hpot2, hrep2, _⟩ => ⟨hwf2, hfr2.trans hfr1, by simpa only
          [StorageTable.query_empty] using hres, hpot2, hrep2⟩⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
end
