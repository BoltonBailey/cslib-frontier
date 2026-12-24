/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochRemRelocBTreeProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochRemFrameProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTrySaltBaseProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.CheckSlot

/-!
# Large-Epoch Swap-Pop Slot Relocation (`LargeEpochRemRelocProg`)

Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 5–6) implementing
`fastSwapLastDownProg`, the swap-down and tier-aware index relocation step executed after
unindexing `(b, delLoc)` and before popping the bucket tail slot `(b, lastLoc)`. When
`delLoc < lastLoc`, it reads `(qLast, vLast)` from `(b, lastLoc)`, reconstructs `uLast`, overwrites
`(b, delLoc)` via `fastBpWriteAtProg`, and relocates `uLast`'s index entry across `BufCur`,
`BufOld` (during `subStep < qEpochWhp N / 2`), or Tier-3 B+-trees via `fastRelocBTreeProg`. When
`delLoc = lastLoc`, it acts as a no-op and its `Memory.FramedTriple` flips `TierInvHole`'s
`usePopCnt` flag to `true`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastSwapLastDownArgs`,
  `encFastSwapLastDownArgs`: flat 4-word argument record `(pBase, b, delLoc, lastLoc)` and its
  register encoding.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastLastSlotRef`: tail-slot key-value
  and intra-bucket uniqueness witness for `(b, lastLoc)`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastSwapLastDownFrame`: static memory
  footprint modified by `fastSwapLastDownProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastSwapLastDownPre`: parameter-free
  Word-RAM safety precondition on post-unindex `TierInvHole` states.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastSwapLastDownOut`: named `Prop`
  postcondition extending `FastRelocCoreOut` with the `(b, delLoc) ↦ bpPairAt b lastLoc` payload
  transfer and paged partner preservation.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastSwapLastDownProg`:
  `@[irreducible]` swap-down and relocation program (`¬ReadsWidth`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastSwapLastDownProg_framedTriple`:
  `Memory.FramedTriple` specification advancing `TierInvHole` from `(b, delLoc, false)` to
  `(b, lastLoc, true)`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_fastSwapLastDown`:
  parameter-free `RealizesBounded .exact` certificate (`¬ReadsWidth`, `work = 0`).

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.HashFamily Cslib.DataStructure.HashFamily.WordRAM

/-! ## Section 1: Argument Record, Frame, Precondition, Postcondition, and Programs -/

/-- Four-word argument record `(pBase, b, delLoc, lastLoc)` for `fastSwapLastDownProg`. -/
structure FastSwapLastDownArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Bucket index `b < numBucketsWhp N`. -/
  b : ℕ
  /-- Unindexed hole slot index (`delLoc ≤ lastLoc` in `fastSwapLastDownProg_framedTriple`). -/
  delLoc : ℕ
  /-- Bucket tail slot index `lastLoc = bp.bktCount b - 1`. -/
  lastLoc : ℕ
  deriving DecidableEq

/-- Faithful 4-word register encoding of `FastSwapLastDownArgs`. -/
word_enc_structure encFastSwapLastDownArgs : FastSwapLastDownArgs where
  pBase : wordWords, b : wordWords, delLoc : wordWords, lastLoc : wordWords

instance : WordEncoding FastSwapLastDownArgs := ⟨4, encFastSwapLastDownArgs⟩

/-- Tail-slot refinement witness for `(b, lastLoc)`: valid key `uLast < U`, value `vLast < V`,
quotient consistency, and key distinctness from every slot `loc' < lastLoc` with `loc' ≠ delLoc`
in bucket `b`. -/
@[expose] def FastLastSlotRef (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (mem : ℕ → ℕ) (b delLoc lastLoc : ℕ) : Prop :=
  ∃ (uLast : Fin fl.U) (vLast : Fin fl.V),
    uLast.val = fastKeyAt fl bp θ_bkt mem b lastLoc ∧
    vLast.val = (fl.sysL.bpPairAt bp mem b lastLoc).2 ∧
    keyQuotient (bWhp fl.N) uLast.val = (fl.sysL.bpPairAt bp mem b lastLoc).1 ∧
    ∀ loc' < lastLoc, loc' ≠ delLoc → fastKeyAt fl bp θ_bkt mem b loc' ≠ uLast.val

private abbrev fastRelocLastFrame (fl : FastEpochLayout) : Set ℕ :=
  fastRelocBTreeFrame fl ∪ (fl.trieL.toBufRt 0).ownedSet ∪ (fl.trieL.toBufRt 1).ownedSet

/-- Static memory footprint modified by `fastSwapLastDownProg`. -/
@[expose] def fastSwapLastDownFrame (fl : FastEpochLayout) : Set ℕ :=
  fl.io.ownedSet ∪
    (fastRelocBTreeFrame fl ∪ (fl.trieL.toBufRt 0).ownedSet ∪ (fl.trieL.toBufRt 1).ownedSet)

/-- Parameter-free Word-RAM safety precondition for `fastSwapLastDownProg` on a post-unindex
hole state (`TierInvHole ... b delLoc false`) for arbitrary `slackCur`, requiring a tail-slot
key/value/quotient witness only when `args.delLoc < args.lastLoc` (no `delLoc ≤ lastLoc` bound is
needed because `fastSwapLastDownProg` returns `pure ()` when `args.delLoc ≥ args.lastLoc`). -/
@[expose] def FastSwapLastDownPre (w : ℕ) (args : FastSwapLastDownArgs)
    (s : Memory.State) : Prop :=
  ∃ (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N),
    fl.pBase = args.pBase ∧
    FastLayoutReady w fl s ∧ fl.sysL.StateInv bp slack s.mem ∧
    BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt s.mem ∧
    BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp s.mem ∧
    args.b < numBucketsWhp fl.N ∧ bp.bktCount args.b ≤ capMaxWhp fl.N ∧
    bp.bktCount args.b = args.lastLoc + 1 ∧
    (args.delLoc < args.lastLoc →
      ∃ (uLast : Fin fl.U) (vLast : Fin fl.V),
        uLast.val = fastKeyAt fl bp θ_bkt s.mem args.b args.lastLoc ∧
        vLast.val = (fl.sysL.bpPairAt bp s.mem args.b args.lastLoc).2 ∧
        keyQuotient (bWhp fl.N) uLast.val = (fl.sysL.bpPairAt bp s.mem args.b args.lastLoc).1) ∧
    TierInvHole slackCur fl bp θ_bkt θ_fp s.mem args.b args.delLoc false

/-- Postcondition for swap-pop slot relocation `fastSwapLastDownProg`, extending
`FastRelocCoreOut` with the `pair_at` payload transfer and paged partner preservation. -/
structure FastSwapLastDownOut (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (w slack b delLoc lastLoc : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N)
    (θ_fp : FpSeed fl.c fl.U fl.N) (s₀ t : Memory.State) : Prop
    extends FastRelocCoreOut slackCur fl bp w slack b delLoc lastLoc θ_bkt θ_fp s₀ t where
  /-- Logical `(q, v)` pairs agree except `(b, delLoc) ↦ bpPairAt b lastLoc` when
  `delLoc < lastLoc`. -/
  pair_at : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
    fl.sysL.bpPairAt bp t.mem b' loc' =
      if b' = b ∧ loc' = delLoc ∧ delLoc < lastLoc then fl.sysL.bpPairAt bp s₀.mem b lastLoc
      else fl.sysL.bpPairAt bp s₀.mem b' loc'
  /-- When paged, `PageUnpermState` and all partner-side virtual pairs are unchanged. -/
  paged : fl.io.usePaged ≠ 0 →
    extractPageUnperm fl.io.pgL t.mem = extractPageUnperm fl.io.pgL s₀.mem ∧
    ∀ idx < (extractPagePair fl.io.pgL s₀.mem).virtLen fl.io.partner.side,
      slotIoPairAt fl.io.partner t.mem idx = slotIoPairAt fl.io.partner s₀.mem idx

@[irreducible] private def fastRelocLastProg (args : FastRelocLastArgs) : Memory.Prog Unit := do
  let rk ← fastRKeyProg (args.pBase, args.uLast)
  let curR ← fastReadMetaProg (args.pBase, 3)
  if curR < 2 then do
    let hc ← fastBufLookupProg ⟨args.pBase, curR, rk⟩
    if hc.hit = 1 ∧ hc.b = args.b ∧ hc.loc = args.lastLoc then
      fastBufInsertProg ⟨args.pBase, curR, rk, args.b, args.delLoc⟩
    else do
      let ss ← fastReadMetaProg (args.pBase, 4)
      let qMax ← Memory.read (args.pBase + 23)
      if ss < qMax / 2 then do
        let ho ← fastBufLookupProg ⟨args.pBase, 1 - curR, rk⟩
        if ho.hit = 1 ∧ ho.b = args.b ∧ ho.loc = args.lastLoc then
          fastBufInsertProg ⟨args.pBase, 1 - curR, rk, args.b, args.delLoc⟩
        else fastRelocBTreeProg args
      else fastRelocBTreeProg args
  else pure ()

/-- Swap-down bucket tail slot `(args.b, args.lastLoc)` into unindexed hole `(args.b, args.delLoc)`
and relocate its 3-tier index entry
(`cost ≤ 5708 + 24 * cTabWhp c + 6 * dTabWhp c * (cTabWhp c + 2)`, `S = fastSwapLastDownFrame fl`,
`¬ReadsWidth`). No-op when `args.delLoc ≥ args.lastLoc`. -/
@[irreducible] def fastSwapLastDownProg (args : FastSwapLastDownArgs) : Memory.Prog Unit :=
  if args.delLoc < args.lastLoc then do
    let (qLast, vLast) ← fastBpReadAtProg (args.pBase, (args.b, args.lastLoc))
    let uLast ← fastFeistelReconProg (args.pBase, (args.b, qLast))
    fastBpWriteAtProg ⟨args.pBase, args.b, args.delLoc, qLast, vLast⟩
    fastRelocLastProg ⟨args.pBase, args.b, args.delLoc, args.lastLoc, uLast⟩
  else pure ()

/-! ## Section 2: Buffer-Tier Relocation and `fastSwapLastDownProg_framedTriple` -/

private theorem param_Q {fl : FastEpochLayout} {w : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) : s.mem (fl.pBase + 23) = qEpochWhp fl.N :=
  let ⟨_, hpt, _⟩ := hr
  hpt 23 (by decide)

private theorem b_delLoc_lt_ptrBits {fl : FastEpochLayout} {bp : BlockPoolState} {w fr b delLoc : ℕ}
    (hv : fl.Valid w fr) (hb : b < numBucketsWhp fl.N)
    (hcnt : bp.bktCount b ≤ capMaxWhp fl.N) (hdel : delLoc < bp.bktCount b) :
    b < 2 ^ globalPtrBits fl.N ∧ delLoc < 2 ^ globalPtrBits fl.N := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h16M, _⟩ :=
    largeEpoch_param_bounds hv.thresh_le (hv.fits_U.of_le hv.N_le_U)
  obtain ⟨_, _, _, h8, _⟩ := large_bounds_lt_n_max hv.thresh_le
  have hN : fl.N < 2 ^ globalPtrBits fl.N :=
    lt_of_lt_of_le (Nat.lt_succ_self fl.N) (Nat.le_pow_clog Nat.one_lt_two (fl.N + 1))
  unfold capMaxWhp at hcnt
  exact ⟨by omega, by omega⟩

private theorem nodeAlloc_slack_of_q {fl : FastEpochLayout} {w fr : ℕ} {tr : BufTrie}
    (hv : fl.Valid w fr) (hna : tr.nodeAlloc ≤ 1 + cTabWhp fl.c * qEpochWhp fl.N) :
    tr.nodeAlloc + cTabWhp fl.c ≤ maxTrieNodesWhp fl.c fl.N :=
  (Nat.add_le_add_right hna _).trans (cTab_add_one_mul_le_maxTrieNodes hv.thresh_le)

private theorem nodeAlloc_slack_of_memRep {fl : FastEpochLayout} {w fr role : ℕ} {m : ℕ → ℕ}
    {tr : BufTrie} (hv : fl.Valid w fr) (hrep : (fl.trieL.toBufRt role).MemRep tr m)
    (hna : tr.nodeAlloc ≤ 1 + cTabWhp fl.c * tr.itemAlloc) :
    tr.nodeAlloc + cTabWhp fl.c ≤ maxTrieNodesWhp fl.c fl.N :=
  let ⟨_, hia, _⟩ := hrep
  nodeAlloc_slack_of_q hv (hna.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hia) 1))

private theorem bufLookup_some_of_hit {cTab bChar rk : ℕ} {tr : BufTrie}
    {mapFn : ℕ → Option (ℕ × ℕ)} (hvb : ValidBufTrie cTab bChar tr mapFn)
    (hrk : rk < 2 ^ (cTab * bChar))
    (h : ((bufLookup cTab bChar tr rk).elim (⟨0, 0, 0⟩ : FastBufLookupResult)
      fun p => ⟨1, p.1, p.2⟩).hit = 1) : mapFn rk ≠ none := by
  rw [hvb.lookup_eq hrk] at h
  intro hn
  rw [hn] at h
  exact Nat.zero_ne_one h

private theorem slot_prov_of_bufInsert {rt : BufRt} {cTab bChar rk b delLoc lastLoc : ℕ}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {m₀ m₁ : ℕ → ℕ}
    (hrep0 : rt.MemRep tr m₀) (hvb : ValidBufTrie cTab bChar tr mapFn)
    (hhit : mapFn rk = some (b, lastLoc)) (hdel : delLoc < lastLoc)
    (hrep1 : rt.MemRep (bufInsert cTab bChar tr rk b delLoc) m₁) :
    BufRelocProv rt b delLoc lastLoc m₀ m₁ := fun _ _ h0 h1 hz0 hz1 => by
  have hact := bufInsert_active_props (b := b) (loc := delLoc) hvb hhit
  obtain ⟨_, hzb0, _⟩ := hvb.bounds
  obtain ⟨_, hzb1, _⟩ := hact.valid.bounds
  have hcs0 := bufCheckSlot_eq_of_memRep h0 hrep0 hz0 hzb0
  have hcs1 := bufCheckSlot_eq_of_memRep h1 hrep1 hz1 hzb1
  obtain ⟨_, _, _, hia0, _⟩ := h0
  obtain ⟨_, _, _, hia1, _⟩ := h1
  obtain ⟨_, _, _, hiar0, _⟩ := hrep0
  obtain ⟨_, _, _, hiar1, _⟩ := hrep1
  obtain ⟨id₀, h_old, h_new, h_ne⟩ := hact.unique_slot
  refine ⟨(hia1.symm.trans hiar1).trans (hact.itemAlloc_eq.trans (hiar0.symm.trans hia0)),
    fun id b' loc' h => ?_⟩
  rw [hcs1 id] at h
  rw [hcs0 id]
  by_cases he : id = id₀
  · subst he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans h_new))
    exact Or.inr ⟨rfl, rfl, hdel, h_old⟩
  · exact Or.inl ((h_ne id he).symm.trans h)

private theorem bufRelocProv_precomp {rt₀ rt₁ : BufRt} {b delLoc lastLoc : ℕ} {m₀ m₁ m₂ : ℕ → ℕ}
    (hrt : rt₁ = rt₀) (hpres : ∀ tr, rt₀.MemRep tr m₀ → rt₀.MemRep tr m₁)
    (hp : BufRelocProv rt₁ b delLoc lastLoc m₁ m₂) :
    BufRelocProv rt₀ b delLoc lastLoc m₀ m₂ := fun tr₀ tr₁ h0 h1 =>
  (hrt ▸ hp) tr₀ tr₁ (hpres tr₀ h0) h1

private theorem upd_pres_of_ne {α γ : Type*} [DecidableEq α] {f : α → γ} {k k' : α}
    {v₀ v₁ v' : γ} (hhit : f k = v₀) (hne : v' ≠ v₀) (h : f k' = v') :
    Function.update f k v₁ k' = v' :=
  (Function.update_of_ne (fun he => hne (h.symm.trans ((congrArg f he).trans hhit))) ..).trans h

section RelocCtx

variable {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
  {w slack b delLoc lastLoc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
  {θ_fp : FpSeed fl.c fl.U fl.N} {curTr oldTr : BufTrie}
  {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}

private structure RelocEnv (fl : FastEpochLayout) (bp : BlockPoolState)
    (w slack b delLoc lastLoc : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N)
    (θ_fp : FpSeed fl.c fl.U fl.N) (uLast : Fin fl.U) (s₀ : Memory.State) : Prop where
  wf : Memory.WellFormed w s₀
  ready : FastLayoutReady w fl s₀
  sys : fl.sysL.StateInv bp slack s₀.mem
  sb : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt s₀.mem
  sf : BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp s₀.mem
  hb : b < numBucketsWhp fl.N
  cnt : bp.bktCount b ≤ capMaxWhp fl.N
  last_eq : bp.bktCount b = lastLoc + 1
  del_lt : delLoc < lastLoc
  key_del : fastKeyAt fl bp θ_bkt s₀.mem b delLoc = uLast.val
  key_last : fastKeyAt fl bp θ_bkt s₀.mem b lastLoc = uLast.val

private theorem reloc_buf_map_sound {m₀ : ℕ → ℕ} {mapFn : ℕ → Option (ℕ × ℕ)} (uLast : Fin fl.U)
    (hb : b < numBucketsWhp fl.N) (hdel_lt : delLoc < lastLoc) (hlast_lt : lastLoc < bp.bktCount b)
    (hkey_del : fastKeyAt fl bp θ_bkt m₀ b delLoc = uLast.val)
    (hkey_last : fastKeyAt fl bp θ_bkt m₀ b lastLoc = uLast.val)
    (hsnd : HoleBufSound fl bp θ_bkt θ_fp m₀ b delLoc mapFn) :
    HoleBufSound fl bp θ_bkt θ_fp m₀ b lastLoc
      (Function.update mapFn (fpReducedKey fl.c fl.U fl.N θ_fp uLast) (some (b, delLoc))) :=
  fun rk' b' l' hm => by
    by_cases he : rk' = fpReducedKey fl.c fl.U fl.N θ_fp uLast
    · rw [he, Function.update_self] at hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      exact ⟨hb, hdel_lt.trans hlast_lt, fun h => hdel_lt.ne h.2, uLast, he.symm, hkey_del⟩
    · obtain ⟨hb', hl', _, u', hrk', hk'⟩ :=
        hsnd rk' b' l' (by rwa [Function.update_of_ne he] at hm)
      refine ⟨hb', hl', ?_, u', hrk', hk'⟩
      rintro ⟨rfl, rfl⟩
      exact he (hrk'.symm.trans (congrArg _ (Fin.ext (hk'.symm.trans hkey_last))))

private theorem reloc_buf_bt_disj_upd {m₀ : ℕ → ℕ} {mapFn : ℕ → Option (ℕ × ℕ)} (uLast : Fin fl.U)
    {u' : Fin fl.U} (hhit : mapFn (fpReducedKey fl.c fl.U fl.N θ_fp uLast) = some (b, lastLoc))
    (hkey_del : fastKeyAt fl bp θ_bkt m₀ b delLoc = uLast.val)
    (hkey_last : fastKeyAt fl bp θ_bkt m₀ b lastLoc = uLast.val)
    (hd : ∀ b₁ l₁, mapFn (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b₁, l₁) →
      fastKeyAt fl bp θ_bkt m₀ b₁ l₁ ≠ u'.val) :
    ∀ b₁ l₁, Function.update mapFn (fpReducedKey fl.c fl.U fl.N θ_fp uLast) (some (b, delLoc))
        (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b₁, l₁) →
      fastKeyAt fl bp θ_bkt m₀ b₁ l₁ ≠ u'.val := fun b₁ l₁ hm₁ => by
  by_cases he : fpReducedKey fl.c fl.U fl.N θ_fp u' = fpReducedKey fl.c fl.U fl.N θ_fp uLast
  · rw [he, Function.update_self] at hm₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm₁)
    exact hkey_del.symm ▸ hkey_last ▸ hd b lastLoc (he.symm ▸ hhit)
  · exact hd b₁ l₁ (by rwa [Function.update_of_ne he] at hm₁)

private theorem reloc_shadow_unchanged {m₀ m₁ : ℕ → ℕ} (hb : b < numBucketsWhp fl.N)
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₀ (extractFastMeta fl m₀) b delLoc false
      curTr oldTr mapCur mapOld mapBTree)
    (hbt : ∀ b' < numBucketsWhp fl.N, ∀ sl,
      (fl.btL.toSliceRef b' (shadowRoleOf ((extractFastMeta fl m₀).curRole b'))).MemRep
        fl.btL.nSlice sl m₀ →
      (fl.btL.toSliceRef b' (shadowRoleOf ((extractFastMeta fl m₀).curRole b'))).MemRep
        fl.btL.nSlice sl m₁) :
    HoleShadowInv fl bp m₁ (extractFastMeta fl m₀) b true mapBTree :=
  reloc_shadow_to_popCnt ht (.of_eq rfl) (fun _ _ => rfl) (Nat.le_succ _) (fun _ _ => rfl)
    (fun b' hb' _ => hbt b' hb') fun hsc =>
      let ⟨_, _, _, _, slS, sm, hrS, hvS, heq⟩ := ht.shadow b hb hsc
      ⟨slS, sm, hbt b hb slS hrS, hvS, heq⟩

private theorem coreOut_of_fm_eq {s₀ t : Memory.State}
    (hwf : Memory.WellFormed w t) (hfr : t.frontier = s₀.frontier) (hr : FastLayoutReady w fl t)
    (hsys : fl.sysL.StateInv bp slack t.mem)
    (hN : t.mem fl.metaBase = s₀.mem fl.metaBase)
    (hm1 : t.mem (fl.metaBase + 1) = s₀.mem (fl.metaBase + 1))
    (hsb : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt t.mem)
    (hsf : BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp t.mem)
    (hout : ∀ a < s₀.frontier, ¬fl.OwnsFastAddr a → t.mem a = s₀.mem a)
    (hcsp : BufRelocProv (fl.trieL.toBufRt (extractFastMeta fl s₀.mem).curBufRole)
      b delLoc lastLoc s₀.mem t.mem)
    (hosp : BufRelocProv (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole))
      b delLoc lastLoc s₀.mem t.mem)
    (hfm : extractFastMeta fl t.mem = extractFastMeta fl s₀.mem)
    (hhole : TierInvHole slackCur fl bp θ_bkt θ_fp t.mem b lastLoc true) :
    FastRelocCoreOut slackCur fl bp w slack b delLoc lastLoc θ_bkt θ_fp s₀ t :=
  ⟨hwf, hfr, hr, hsys, hN, hm1, hsb, hsf, hout, hcsp, hosp, .of_eq hfm,
    ⟨fun _ _ => congrFun (congrArg FastEpochMeta.shadowIns hfm) _,
      (congrFun (congrArg FastEpochMeta.shadowIns hfm) b).trans_le (Nat.le_succ _),
      fun _ => congrFun (congrArg FastEpochMeta.shadowIns hfm) _⟩,
    Or.inl ⟨congrArg FastEpochMeta.trySalt hfm, congrArg FastEpochMeta.tryPos hfm⟩, hhole⟩

private abbrev BufDisjPres (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N) (m₀ : ℕ → ℕ)
    (f₀ f₁ : ℕ → Option (ℕ × ℕ)) : Prop :=
  ∀ (u' : Fin fl.U),
    (∀ b₁ l₁, f₀ (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b₁, l₁) →
      fastKeyAt fl bp θ_bkt m₀ b₁ l₁ ≠ u'.val) →
    ∀ b₁ l₁, f₁ (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b₁, l₁) →
      fastKeyAt fl bp θ_bkt m₀ b₁ l₁ ≠ u'.val

private structure BufTierUpd (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (role b delLoc lastLoc : ℕ) (uLast : Fin fl.U) (tr tr' : BufTrie)
    (mapFn mapFn' : ℕ → Option (ℕ × ℕ)) (m₀ m₁ : ℕ → ℕ) : Prop where
  mem_rep : (fl.trieL.toBufRt role).MemRep tr' m₁
  other : ∀ tr₀, (fl.trieL.toBufRt (1 - role)).MemRep tr₀ m₀ →
    (fl.trieL.toBufRt (1 - role)).MemRep tr₀ m₁
  valid : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr' mapFn'
  ia_eq : tr'.itemAlloc = tr.itemAlloc
  na_eq : tr'.nodeAlloc = tr.nodeAlloc
  clr : ∀ id, bufCheckSlot tr id = none → bufCheckSlot tr' id = none
  prov : BufRelocProv (fl.trieL.toBufRt role) b delLoc lastLoc m₀ m₁
  sound : HoleBufSound fl bp θ_bkt θ_fp m₀ b lastLoc mapFn'
  disj : BufDisjPres fl bp θ_bkt θ_fp m₀ mapFn mapFn'
  pres : ∀ k' b' l', ¬(b' = b ∧ l' = lastLoc) → mapFn k' = some (b', l') →
    mapFn' k' = some (b', l')
  self : mapFn' (fpReducedKey fl.c fl.U fl.N θ_fp uLast) = some (b, delLoc)
  none_of_none : ∀ k', mapFn k' = none → mapFn' k' = none
  dom : ∀ {k' p}, mapFn' k' = some p → ∃ p₀, mapFn k' = some p₀

private structure BufPairSpec (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (m₀ m₁ : ℕ → ℕ) (b delLoc lastLoc : ℕ) (uLast : Fin fl.U)
    (mapCur mapOld : ℕ → Option (ℕ × ℕ)) (curTr₁ oldTr₁ : BufTrie)
    (mapCur₁ mapOld₁ : ℕ → Option (ℕ × ℕ)) : Prop where
  csp : BufRelocProv (fl.trieL.toBufRt (extractFastMeta fl m₀).curBufRole)
    b delLoc lastLoc m₀ m₁
  osp : BufRelocProv (fl.trieL.toBufRt (1 - (extractFastMeta fl m₀).curBufRole))
    b delLoc lastLoc m₀ m₁
  cm : (fl.trieL.toBufRt (extractFastMeta fl m₀).curBufRole).MemRep curTr₁ m₁
  cv : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) curTr₁ mapCur₁
  ci : curTr₁.itemAlloc ≤ (extractFastMeta fl m₀).subStep + slackCur
  cn : curTr₁.nodeAlloc ≤ 1 + cTabWhp fl.c * curTr₁.itemAlloc
  cs : HoleBufSound fl bp θ_bkt θ_fp m₀ b lastLoc mapCur₁
  om : (fl.trieL.toBufRt (1 - (extractFastMeta fl m₀).curBufRole)).MemRep oldTr₁ m₁
  ov : RelocOldValidCore fl bp θ_bkt θ_fp m₀ (extractFastMeta fl m₀) b lastLoc
    oldTr₁ mapCur₁ mapOld₁
  oc : RelocOldClearCore fl (extractFastMeta fl m₀) oldTr₁ mapOld₁
  dc : BufDisjPres fl bp θ_bkt θ_fp m₀ mapCur mapCur₁
  do_ : BufDisjPres fl bp θ_bkt θ_fp m₀ mapOld mapOld₁
  del_in : mapCur₁ (fpReducedKey fl.c fl.U fl.N θ_fp uLast) = some (b, delLoc) ∨
    mapOld₁ (fpReducedKey fl.c fl.U fl.N θ_fp uLast) = some (b, delLoc)
  pc : ∀ k' b' l', ¬(b' = b ∧ l' = lastLoc) → mapCur k' = some (b', l') →
    mapCur₁ k' = some (b', l')
  po : ∀ k' b' l', ¬(b' = b ∧ l' = lastLoc) → mapOld k' = some (b', l') →
    mapOld₁ k' = some (b', l')

private theorem tierInvHole_of_fm_eq {m : ℕ → ℕ} {fm₀ fm₁ : FastEpochMeta}
    (h : fm₁ = fm₀)
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp m fm₀ b lastLoc true
      curTr oldTr mapCur mapOld mapBTree) :
    TierInvHoleWith slackCur fl bp θ_bkt θ_fp m fm₁ b lastLoc true
      curTr oldTr mapCur mapOld mapBTree :=
  h ▸ ht

private theorem other_trie_of_sub {r : ℕ} {m₀ m₁ : ℕ → ℕ} (hr : r < 2)
    (h : ∀ tr', (fl.trieL.toBufRt (1 - (1 - r))).MemRep tr' m₀ →
      (fl.trieL.toBufRt (1 - (1 - r))).MemRep tr' m₁) :
    ∀ tr', (fl.trieL.toBufRt r).MemRep tr' m₀ → (fl.trieL.toBufRt r).MemRep tr' m₁ :=
  Nat.sub_sub_self (Nat.le_of_lt_succ hr) ▸ h

private theorem reloc_buf_out_of_update {role : ℕ} {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)}
    {s₀ : Memory.State} (uLast : Fin fl.U)
    (E : RelocEnv fl bp w slack b delLoc lastLoc θ_bkt θ_fp uLast s₀)
    (hrole : role < 2) (hrep : (fl.trieL.toBufRt role).MemRep tr s₀.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn)
    (hna : tr.nodeAlloc + cTabWhp fl.c ≤ maxTrieNodesWhp fl.c fl.N)
    (hhit : mapFn (fpReducedKey fl.c fl.U fl.N θ_fp uLast) = some (b, lastLoc))
    (hsnd : HoleBufSound fl bp θ_bkt θ_fp s₀.mem b delLoc mapFn)
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp s₀.mem (extractFastMeta fl s₀.mem) b delLoc
      false curTr oldTr mapCur mapOld mapBTree)
    (hbt_disj : mapCur (fpReducedKey fl.c fl.U fl.N θ_fp uLast) = some (b, lastLoc) ∨
      mapOld (fpReducedKey fl.c fl.U fl.N θ_fp uLast) = some (b, lastLoc))
    (hbuild : ∀ (m₁ : ℕ → ℕ) (tr' : BufTrie) (mapFn' : ℕ → Option (ℕ × ℕ)),
      BufTierUpd fl bp θ_bkt θ_fp role b delLoc lastLoc uLast tr tr' mapFn mapFn' s₀.mem m₁ →
      ∃ curTr₁ oldTr₁ mapCur₁ mapOld₁,
        BufPairSpec slackCur fl bp θ_bkt θ_fp s₀.mem m₁ b delLoc lastLoc uLast
          mapCur mapOld curTr₁ oldTr₁ mapCur₁ mapOld₁) :
    Memory.FramedTriple w s₀
      (fastBufInsertProg ⟨fl.pBase, role, fpReducedKey fl.c fl.U fl.N θ_fp uLast, b, delLoc⟩)
      (20 * cTabWhp fl.c + 34) (fastRelocLastFrame fl) fun _ t =>
        FastRelocLastOut slackCur fl bp w slack b delLoc lastLoc θ_bkt θ_fp s₀ t := by
  set rk := fpReducedKey fl.c fl.U fl.N θ_fp uLast
  have hbt_ne : ∀ b' < numBucketsWhp fl.N, ∀ fp l', mapBTree b' fp = some l' →
      ¬(b' = b ∧ l' = lastLoc) := fun b' hb' fp l' hm => by
    rintro ⟨rfl, rfl⟩
    obtain ⟨_, _, u', _, hk', hd1, hd2⟩ := ht.bt_sound _ hb' fp _ hm
    have hu : u' = uLast := Fin.ext (hk'.symm.trans E.key_last)
    exact hbt_disj.elim (fun hc => hd1 _ _ (hu ▸ hc) (hu ▸ E.key_last))
      (fun ho => hd2 _ _ (hu ▸ ho) (hu ▸ E.key_last))
  have hll : lastLoc < bp.bktCount b := E.last_eq ▸ Nat.lt_succ_self lastLoc
  obtain ⟨hb_p, hdl_p⟩ := b_delLoc_lt_ptrBits E.ready.1 E.hb E.cnt (E.del_lt.trans hll)
  have hS : (fl.trieL.toBufRt role).ownedSet ⊆ fastRelocLastFrame fl := by
    rcases (by omega : role = 0 ∨ role = 1) with rfl | rfl
    · exact fun _ ha => Or.inl (Or.inr ha)
    · exact fun _ ha => Or.inr ha
  refine (fastBufInsertProg_update_framedTriple (args := ⟨fl.pBase, role, rk, b, delLoc⟩)
    E.wf E.ready rfl hrole hrep hvb hna (fun hn => Option.some_ne_none _ (hhit.symm.trans hn))
    hb_p hdl_p).weaken hS fun _ t hp _ => ?_
  obtain ⟨hsys', hsb', hsf', hpair', hkey'⟩ :=
    reloc_fixed_pool_of_io_out E.ready.1 E.sys (hp.bp_rep bp) E.sb E.sf hp.io_eq hp.outside_fast
  have hact := bufInsert_active_props (b := b) (loc := delLoc) hvb hhit
  obtain ⟨cTr₁, oTr₁, mC₁, mO₁, P⟩ := hbuild t.mem
    (bufInsert (cTabWhp fl.c) (bCharWhp fl.N) tr rk b delLoc)
    (Function.update mapFn rk (some (b, delLoc)))
    ⟨hp.mem_rep, hp.other_trie, hact.valid, hact.itemAlloc_eq, hact.nodeAlloc_eq,
      hact.checkSlot_none, slot_prov_of_bufInsert hrep hvb hhit E.del_lt hp.mem_rep,
      reloc_buf_map_sound uLast E.hb E.del_lt hll E.key_del E.key_last hsnd,
      fun u' => reloc_buf_bt_disj_upd uLast (u' := u') hhit E.key_del E.key_last,
      fun _ _ _ hne => upd_pres_of_ne hhit (fun h => hne (Prod.mk.inj (Option.some.inj h))),
      Function.update_self rk _ mapFn, fun _ => upd_pres_of_ne hhit (Option.some_ne_none _).symm,
      fun {k' p} hm => if he : k' = rk then ⟨(b, lastLoc), (congrArg mapFn he).trans hhit⟩
        else ⟨p, (Function.update_of_ne he _ mapFn).symm.trans hm⟩⟩
  exact ⟨coreOut_of_fm_eq hp.wellFormed hp.frontier_eq hp.ready hsys' hp.hdr_N hp.hdr_mode
    hsb' hsf' hp.outside_fast P.csp P.osp hp.fast_meta ⟨cTr₁, oTr₁, mC₁, mO₁, mapBTree,
      tierInvHole_of_fm_eq hp.fast_meta (tierInvHole_reloc_update uLast ht hkey' E.key_del
        (.of_eq rfl) P.cm P.cv P.ci P.cn P.cs P.om P.ov P.oc
        (fun b' hb' => let ⟨sl, hr0, hv0⟩ := ht.bt_valid b' hb'
          ⟨sl, hp.bt_memRep hb' (ht.bkt_meta_bounds b' hb').curRole_lt hr0, hv0⟩)
        (fun b' hb' fp l' hm => let ⟨hl, _, u', hf, hk, d1, d2⟩ := ht.bt_sound b' hb' fp l' hm
          ⟨hl, hbt_ne b' hb' fp l' hm, u', hf, hk, P.dc u' d1, P.do_ u' d2⟩)
        (P.del_in.imp id Or.inl)
        (fun _ _ _ _ hne => Or.imp (P.pc _ _ _ hne) (Or.imp (P.po _ _ _ hne) id))
        (reloc_shadow_unchanged E.hb ht fun _ hb' _ =>
          hp.bt_memRep hb' (shadowRoleOf_lt_and_ne _).1)
        (reloc_tryInvPop_of_unchanged ht
          (fun _ hb_t _ => hp.bt_memRep hb_t (tryRoleOf_lt_and_ne _).1)
          (fun _ hb_t fp l' _ _ hmb => ⟨hbt_ne _ hb_t fp l' hmb, hmb⟩)
          (fun _ hb_t fp l' _ _ hmb => let ⟨_, hnd, _⟩ := ht.bt_sound _ hb_t fp l' hmb
            ⟨hnd, hmb⟩)))⟩, hp.io_eq, hpair'⟩

private theorem reloc_buf_dispatch {c role : ℕ} {tr : BufTrie}
    {mapFn : ℕ → Option (ℕ × ℕ)} {s₀ : Memory.State} {k : Memory.Prog Unit}
    (uLast : Fin fl.U) (hr : FastLayoutReady w fl s₀) (hrole : role < 2)
    (hrep : (fl.trieL.toBufRt role).MemRep tr s₀.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn)
    (hhit : mapFn (fpReducedKey fl.c fl.U fl.N θ_fp uLast) = some (b, lastLoc) →
      Memory.FramedTriple w s₀
        (fastBufInsertProg ⟨fl.pBase, role, fpReducedKey fl.c fl.U fl.N θ_fp uLast, b, delLoc⟩)
        (20 * cTabWhp fl.c + 34) (fastRelocLastFrame fl) fun _ t =>
          FastRelocLastOut slackCur fl bp w slack b delLoc lastLoc θ_bkt θ_fp s₀ t)
    (hc : 20 * cTabWhp fl.c + 34 ≤ c)
    (hmiss : mapFn (fpReducedKey fl.c fl.U fl.N θ_fp uLast) ≠ some (b, lastLoc) →
      Memory.FramedTriple w s₀ k c (fastRelocLastFrame fl) fun _ t =>
        FastRelocLastOut slackCur fl bp w slack b delLoc lastLoc θ_bkt θ_fp s₀ t) :
    Memory.FramedTriple w s₀
      (do
        let h ← fastBufLookupProg ⟨fl.pBase, role, fpReducedKey fl.c fl.U fl.N θ_fp uLast⟩
        if h.hit = 1 ∧ h.b = b ∧ h.loc = lastLoc then
          fastBufInsertProg ⟨fl.pBase, role, fpReducedKey fl.c fl.U fl.N θ_fp uLast, b, delLoc⟩
        else k)
      ((2 * cTabWhp fl.c + 18) + c) (fastRelocLastFrame fl) fun _ t =>
        FastRelocLastOut slackCur fl bp w slack b delLoc lastLoc θ_bkt θ_fp s₀ t := by
  refine ((fastBufLookupProg_framedTriple
    (args := ⟨fl.pBase, role, fpReducedKey fl.c fl.U fl.N θ_fp uLast⟩) hr rfl hrole hrep
    hvb).mono le_rfl fun _ _ p => p.symm).call_eq (Set.empty_subset _) ?_
  simp only [hvb.lookup_eq (fpReducedKey_lt fl.c fl.U fl.N θ_fp uLast)]
  rcases h : mapFn (fpReducedKey fl.c fl.U fl.N θ_fp uLast) with _ | ⟨b₁, l₁⟩
  · simp only [Option.elim_none, Nat.zero_ne_one, false_and, ↓reduceIte]
    exact hmiss fun hs => Option.some_ne_none _ (hs.symm.trans h)
  · by_cases he : b₁ = b ∧ l₁ = lastLoc
    · rcases he with ⟨rfl, rfl⟩
      simp only [Option.elim_some, and_self, ↓reduceIte]
      exact (hhit h).mono hc fun _ _ => id
    · simp only [Option.elim_some, true_and, he, ↓reduceIte]
      exact hmiss fun hs => he (Prod.mk.inj (Option.some.inj (h.symm.trans hs)))

private theorem fastRelocLastProg_ft {s₀ : Memory.State} (uLast : Fin fl.U)
    (E : RelocEnv fl bp w slack b delLoc lastLoc θ_bkt θ_fp uLast s₀)
    (htw : TierInvHoleWith slackCur fl bp θ_bkt θ_fp s₀.mem (extractFastMeta fl s₀.mem) b delLoc
      false curTr oldTr mapCur mapOld mapBTree)
    (hkey_ne : ∀ loc' < lastLoc, loc' ≠ delLoc → fastKeyAt fl bp θ_bkt s₀.mem b loc' ≠ uLast.val) :
    Memory.FramedTriple w s₀ (fastRelocLastProg ⟨fl.pBase, b, delLoc, lastLoc, uLast.val⟩)
      (5578 + 24 * cTabWhp fl.c + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2))
      (fastRelocLastFrame fl) fun _ t =>
        FastRelocLastOut slackCur fl bp w slack b delLoc lastLoc θ_bkt θ_fp s₀ t := by
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, E.ready⟩).2
  have hrk_ft := fastRKeyProg_framedTriple E.ready E.sf uLast
  have hm3 := fastReadMetaProg_framedTriple E.ready (by decide : 3 < 18)
  have hm4 := fastReadMetaProg_framedTriple E.ready (by decide : 4 < 18)
  unfold fastRelocLastProg
  dsimp only
  refine Memory.FramedTriple.mono (c := 5 + (2 + ((2 * cTabWhp fl.c + 18) + (2 +
    (((2 * cTabWhp fl.c + 18) + (5532 + 20 * cTabWhp fl.c +
      4 * dTabWhp fl.c * (cTabWhp fl.c + 2))) + 1))))) ?_ (by omega) fun _ _ => id
  iterate 2 framed_triple_step
  rw [ite_eq_left (show s₀.mem (fl.metaBase + 3) < 2 from htw.role_lt)]
  refine reloc_buf_dispatch (role := s₀.mem (fl.metaBase + 3)) uLast E.ready htw.role_lt
    htw.cur_mem_rep htw.cur_valid (fun hch => reloc_buf_out_of_update uLast E htw.role_lt
      htw.cur_mem_rep htw.cur_valid (nodeAlloc_slack_of_memRep E.ready.1 htw.cur_mem_rep
        htw.cur_node_le) hch htw.cur_sound htw (.inl hch) fun _ tr' m' U =>
      let ⟨hov, hoc⟩ := reloc_old_unchanged uLast htw E.key_last rfl rfl U.none_of_none
        (fun hs hm => let ⟨_, _, _, _, _, hso⟩ := htw.old_valid_half hs
          Option.some_ne_none _ (hch.symm.trans (hso _ _ _ hm).1))
      ⟨tr', oldTr, m', mapOld, U.prov, .of_memRep U.other, U.mem_rep, U.valid,
        U.ia_eq.trans_le htw.cur_item_le, U.na_eq.trans_le (U.ia_eq.symm ▸ htw.cur_node_le),
        U.sound, U.other _ htw.old_mem_rep, hov, hoc, U.disj, fun _ => id, .inl U.self, U.pres,
        fun _ _ _ _ => id⟩) (by omega) fun hch => ?_
  iterate 2 framed_triple_step
  rw [param_Q E.ready]
  have hbt (hne) := (fastRelocBTreeProg_framedTriple uLast E.wf E.ready E.sys E.sb E.sf E.hb E.cnt
    E.last_eq E.del_lt E.key_del E.key_last htw hch hne hkey_ne).frame_mono
    (S' := fastRelocLastFrame fl) fun _ ha => Or.inl (Or.inl ha)
  by_cases hsub : s₀.mem (fl.metaBase + 4) < qEpochWhp fl.N / 2
  · rw [ite_eq_left hsub]
    obtain ⟨hvo, hia, hna, _, hclr, hso⟩ := htw.old_valid_half hsub
    have hro : 1 - s₀.mem (fl.metaBase + 3) < 2 := (Nat.sub_le 1 _).trans_lt (by decide)
    exact reloc_buf_dispatch (role := 1 - s₀.mem (fl.metaBase + 3)) uLast E.ready hro
      htw.old_mem_rep hvo (fun hoh => reloc_buf_out_of_update uLast E hro htw.old_mem_rep hvo
        (nodeAlloc_slack_of_q E.ready.1 hna) hoh (fun _ _ _ h => (hso _ _ _ h).2) htw (.inr hoh)
        fun _ tr' m' U =>
        let htc := other_trie_of_sub htw.role_lt U.other
        ⟨curTr, tr', mapCur, m', .of_memRep htc, U.prov, htc _ htw.cur_mem_rep, htw.cur_valid,
          htw.cur_item_le, htw.cur_node_le,
          reloc_bufSound_unchanged uLast htw.cur_sound E.key_last hch, U.mem_rep,
          fun _ => ⟨U.valid, U.ia_eq.trans_le hia, U.na_eq.trans_le hna,
            fun i h => U.clr i (hclr i (h.trans_eq (congrArg _ U.ia_eq))),
            fun _ _ _ hm => (U.dom hm).elim fun ⟨b₀, l₀⟩ h0 => (hso _ b₀ l₀ h0).1, U.sound⟩,
          (absurd hsub ·), fun _ => id, U.disj, .inr U.self, fun _ _ _ _ => id, U.pres⟩)
      (by omega) fun hoh => (hbt hoh).mono (by omega) fun _ _ => id
  · rw [ite_eq_right hsub]
    exact (hbt fun h => Option.some_ne_none _
      (h.symm.trans (congrFun (htw.old_clear_half hsub).1 _))).mono (by omega) fun _ _ => id

private theorem fastKeyAt_of_pair_ne {q v : ℕ} {m₀ m₁ : ℕ → ℕ}
    (hpair : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fl.sysL.bpPairAt bp m₁ b' loc' =
        if b' = b ∧ loc' = delLoc then (q, v) else fl.sysL.bpPairAt bp m₀ b' loc')
    (b' : ℕ) (hb' : b' < numBucketsWhp fl.N) (l' : ℕ) (hl' : l' < bp.bktCount b')
    (hne : ¬(b' = b ∧ l' = delLoc)) :
    fastKeyAt fl bp θ_bkt m₁ b' l' = fastKeyAt fl bp θ_bkt m₀ b' l' := by
  unfold fastKeyAt
  rw [hpair b' hb' l' hl', ite_eq_right hne]

private theorem tierInvHole_of_bpWriteAt {q v : ℕ} {s₀ t : Memory.State}
    (hfr : FastBpModFrame fl s₀.frontier s₀.mem t.mem)
    (hpair : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fl.sysL.bpPairAt bp t.mem b' loc' =
        if b' = b ∧ loc' = delLoc then (q, v) else fl.sysL.bpPairAt bp s₀.mem b' loc')
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp s₀.mem (extractFastMeta fl s₀.mem) b delLoc
      false curTr oldTr mapCur mapOld mapBTree) :
    TierInvHoleWith slackCur fl bp θ_bkt θ_fp t.mem (extractFastMeta fl t.mem) b delLoc false
      curTr oldTr mapCur mapOld mapBTree := by
  have hk := fastKeyAt_of_pair_ne (θ_bkt := θ_bkt) hpair
  rw [hfr.fast_meta]
  refine ⟨ht.role_lt, ht.subStep_lt, ht.bkt_meta_bounds, hfr.trie_memRep _ _ ht.cur_mem_rep,
    ht.cur_valid, ht.cur_item_le, ht.cur_node_le,
    ht.cur_sound.congr_key hk,
    hfr.trie_memRep _ _ ht.old_mem_rep,
    fun hsub => let ⟨h1, h2, h3, h4, h5, hsnd⟩ := ht.old_valid_half hsub
      ⟨h1, h2, h3, h4, h5, fun rk b' l' hm => ⟨(hsnd rk b' l' hm).1,
        HoleBufSound.congr_key (mapFn := mapOld) (fun _ _ _ h => (hsnd _ _ _ h).2) hk
          rk b' l' hm⟩⟩,
    ht.old_clear_half,
    fun b' hb' => let ⟨sl, hr0, hv0⟩ := ht.bt_valid b' hb'
      ⟨sl, hfr.bt_memRep hb' (ht.bkt_meta_bounds b' hb').curRole_lt hr0, hv0⟩,
    fun b' hb' fp' l' hm => by
      obtain ⟨hl', hne, u', hf', hk', hd1, hd2⟩ := ht.bt_sound b' hb' fp' l' hm
      refine ⟨hl', hne, u', hf', (hk b' hb' l' hl' hne).trans hk',
        fun b₁ l₁ hm₁ => let ⟨hb₁, hl₁, hn₁, _⟩ := ht.cur_sound _ b₁ l₁ hm₁
          (hk b₁ hb₁ l₁ hl₁ hn₁).symm ▸ hd1 b₁ l₁ hm₁, fun b₂ l₂ hm₂ => ?_⟩
      have hsub : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2 :=
        by_contra fun hn => Option.some_ne_none _
          (hm₂.symm.trans (congrFun (ht.old_clear_half hn).1 _))
      obtain ⟨_, _, _, _, _, hsnd⟩ := ht.old_valid_half hsub
      obtain ⟨_, hb₂, hl₂, hn₂, _⟩ := hsnd _ b₂ l₂ hm₂
      exact (hk b₂ hb₂ l₂ hl₂ hn₂).symm ▸ hd2 b₂ l₂ hm₂,
    fun b' hb' l' hl' hne => let ⟨u', hk', htier⟩ := ht.complete b' hb' l' hl' hne
      ⟨u', (hk b' hb' l' hl' hne).trans hk', htier⟩,
    fun b' hb' hsc => let ⟨h1, h2, h3, h4, slS, sm, hr0, hv0, heq⟩ := ht.shadow b' hb' hsc
      ⟨h1, h2, h3, h4, slS, sm, hfr.bt_memRep hb' (shadowRoleOf_lt_and_ne _).1 hr0, hv0, heq⟩,
    ht.tryAct_le, fun hta => by
      obtain ⟨hsub, hb_t, hs_t, htp, hsc, hbd, slT, tm, hrT, hvT, hmap⟩ := ht.try_ok hta
      exact ⟨hsub, hb_t, hs_t, htp, hsc, hbd, slT, tm,
        hfr.bt_memRep hb_t (tryRoleOf_lt_and_ne _).1 hrT, hvT,
        hmap.congr_key fun l' hlt hne => hk _ hb_t l' (hlt.trans_le htp) hne⟩⟩

private theorem bpWriteAt_last_ft {s₀ : Memory.State} {uLast : Fin fl.U} {vLast : Fin fl.V}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hsys : fl.sysL.StateInv bp slack s₀.mem)
    (hsb : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt s₀.mem)
    (hsf : BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp s₀.mem)
    (hb : b < numBucketsWhp fl.N) (hcnt : bp.bktCount b ≤ capMaxWhp fl.N)
    (hlast_eq : bp.bktCount b = lastLoc + 1) (hlt : delLoc < lastLoc)
    (huL : uLast.val = fastKeyAt fl bp θ_bkt s₀.mem b lastLoc)
    (hvL : vLast.val = (fl.sysL.bpPairAt bp s₀.mem b lastLoc).2)
    (hq_lt : (fl.sysL.bpPairAt bp s₀.mem b lastLoc).1 < 2 ^ quotBitsWhp fl.U fl.N)
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp s₀.mem (extractFastMeta fl s₀.mem) b delLoc
      false curTr oldTr mapCur mapOld mapBTree) :
    Memory.FramedTriple w s₀ (fastBpWriteAtProg ⟨fl.pBase, b, delLoc,
      (fl.sysL.bpPairAt bp s₀.mem b lastLoc).1, (fl.sysL.bpPairAt bp s₀.mem b lastLoc).2⟩)
      62 fl.io.ownedSet fun _ t =>
        FastBpWriteAtPost fl w slack bp ⟨fl.pBase, b, delLoc,
          (fl.sysL.bpPairAt bp s₀.mem b lastLoc).1, (fl.sysL.bpPairAt bp s₀.mem b lastLoc).2⟩
          s₀ t ∧
        RelocEnv fl bp w slack b delLoc lastLoc θ_bkt θ_fp uLast t ∧
        TierInvHoleWith slackCur fl bp θ_bkt θ_fp t.mem (extractFastMeta fl t.mem) b delLoc
          false curTr oldTr mapCur mapOld mapBTree :=
  (fastBpWriteAtProg_fastFramedTriple (args := ⟨fl.pBase, b, delLoc, _, _⟩) hwf hr hsys rfl hb
    (hlt.trans (hlast_eq ▸ Nat.lt_succ_self lastLoc))
    (hq_lt.trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le hr.1.qBits_le))
    (hvL.symm.trans_lt (vLast.isLt.trans_le
      ((Nat.le_pow_clog (by decide) fl.V).trans_eq (congrArg (2 ^ ·) hr.1.vBits_eq.symm))))).mono
    le_rfl fun _ _ hp =>
      let ⟨hsb₁, hsf₁⟩ := hp.frame.seeds hr.1 hsb hsf
      ⟨hp, ⟨hp.wellFormed, hp.ready, hp.bp_inv, hsb₁, hsf₁, hb, hcnt, hlast_eq, hlt,
        by simpa only [fastKeyAt, hp.pair_at b hb delLoc (by omega), and_self, ↓reduceIte]
          using huL.symm,
        (fastKeyAt_of_pair_ne (θ_bkt := θ_bkt) hp.pair_at b hb lastLoc (by omega)
          (fun h => hlt.ne' h.2)).trans huL.symm⟩,
        tierInvHole_of_bpWriteAt hp.frame hp.pair_at ht⟩

/-- `Memory.FramedTriple` specification for `fastSwapLastDownProg`
(`cost ≤ 5708 + 24 * cTabWhp fl.c + 6 * dTabWhp fl.c * (cTabWhp fl.c + 2)`,
`S = fastSwapLastDownFrame fl`): for arbitrary `slackCur`, establishes `FastSwapLastDownOut`,
copying `(b, lastLoc)`'s `bpPairAt` into `(b, delLoc)` when `delLoc < lastLoc` (requiring
`FastLastSlotRef` only in that branch, and leaving live pairs unchanged when `delLoc = lastLoc`)
and advancing `TierInvHole` from `(b, delLoc, false)` to `(b, lastLoc, true)`. -/
theorem fastSwapLastDownProg_framedTriple {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hsys : fl.sysL.StateInv bp slack s₀.mem)
    (hsb : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt s₀.mem)
    (hsf : BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp s₀.mem)
    (hb : b < numBucketsWhp fl.N) (hcnt : bp.bktCount b ≤ capMaxWhp fl.N)
    (hlast_eq : bp.bktCount b = lastLoc + 1) (hdel_le : delLoc ≤ lastLoc)
    (hlast_ref : delLoc < lastLoc → FastLastSlotRef fl bp θ_bkt s₀.mem b delLoc lastLoc)
    (ht : TierInvHole slackCur fl bp θ_bkt θ_fp s₀.mem b delLoc false) :
    Memory.FramedTriple w s₀ (fastSwapLastDownProg ⟨fl.pBase, b, delLoc, lastLoc⟩)
      (5708 + 24 * cTabWhp fl.c + 6 * dTabWhp fl.c * (cTabWhp fl.c + 2))
      (fastSwapLastDownFrame fl) fun _ t =>
        FastSwapLastDownOut slackCur fl bp w slack b delLoc lastLoc θ_bkt θ_fp s₀ t := by
  unfold fastSwapLastDownProg
  dsimp only
  obtain ⟨curTr, oldTr, mapCur, mapOld, mapBTree, htw⟩ := ht
  by_cases hlt : delLoc < lastLoc
  · rw [ite_eq_left hlt]
    obtain ⟨uLast, vLast, huL, hvL, hqL, hne_o⟩ := hlast_ref hlt
    have hq_lt := hqL.symm.trans_lt (keyQuotient_lt_two_pow_quotBitsWhp hr.1.N_le_U uLast)
    have hrd := fastBpReadAtProg_framedTriple (loc := lastLoc) hr hsys hb (by omega)
    have hrec := (fastFeistelReconProg_framedTriple hr hq_lt hsb (bkt := b)).mono le_rfl
      fun _ _ h => And.intro (h.1.trans huL.symm) h.2
    refine Memory.FramedTriple.mono (c := 58 + ((10 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) +
      (62 + (5578 + 24 * cTabWhp fl.c + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2))))) ?_ (by
      simp only [Nat.mul_assoc]
      omega) fun _ _ => id
    iterate 2 framed_triple_step
    refine (bpWriteAt_last_ft hwf hr hsys hsb hsf hb hcnt hlast_eq hlt huL hvL hq_lt htw).call
      Set.subset_union_left fun _ s₁ ⟨hp, E, ht₁⟩ _ => ?_
    have hk := fastKeyAt_of_pair_ne (θ_bkt := θ_bkt) hp.pair_at b hb
    refine (fastRelocLastProg_ft uLast E ht₁ fun l' hl' hn =>
      (hk l' (by omega) fun h => hn h.2).symm ▸ hne_o l' hl' hn).weaken
      Set.subset_union_right fun _ t ho _ => ?_
    have hfm1 := hp.frame.fast_meta
    have htd := ho.try_delta
    rw [hfm1] at htd
    obtain ⟨_, _, hio1⟩ := hp.bp_inv
    exact ⟨⟨ho.wf, ho.frontier_eq.trans hp.frontier_eq, ho.ready, ho.bp_inv,
      ho.hdr_N.trans hp.frame.hdr_N, ho.hdr_mode.trans hp.frame.hdr_mode, ho.seed_bkt, ho.seed_fp,
      fun a ha hn => (ho.outside_pres a (hp.frontier_eq.symm ▸ ha) hn).trans
        (hp.frame.outside_fast a ha hn),
      bufRelocProv_precomp (by rw [hfm1]) (hp.frame.trie_memRep _) ho.cur_slot_prov,
      bufRelocProv_precomp (by rw [hfm1]) (hp.frame.trie_memRep _) ho.old_slot_prov,
      (RelocMetaCore.of_eq hfm1).trans ho.meta_core, by simpa only [hfm1] using ho.shadowIns_delta,
      htd.imp id fun ⟨a, c, d, e, f, g, i, hs, wl, wk, uL, h1, h2, h3, hwk, hkl, hfe⟩ =>
        ⟨a, c, d, e, f, g, i, hs, wl, wk, uL, h1, h2, h3,
          (hk wl (by omega) fun h => h2 h.2).symm.trans hwk,
          (hk lastLoc (by omega) fun h => hlt.ne' h.2).symm.trans hkl, hfe⟩, ho.hole⟩,
      fun _ h1 _ h2 => by simp only [ho.pair_eq _ h1 _ h2, hp.pair_at _ h1 _ h2, hlt, and_true],
      fun hup => SlotIoLayout.partner_trans (hp.paged hup) (fl.io.partner_congr_of_outside
        (hr.1.w_eq_io ▸ hr.1.w_eq ▸ hr.1.io_valid.hw) hio1 ho.io_pres hup)⟩
  · rw [ite_eq_right hlt]
    obtain rfl : delLoc = lastLoc := by omega
    exact (Memory.FramedTriple.pure ⟨coreOut_of_fm_eq hwf rfl hr hsys rfl rfl hsb hsf
      (fun _ _ _ => rfl) (.of_memRep fun _ => id) (.of_memRep fun _ => id) rfl
      ⟨curTr, oldTr, mapCur, mapOld, mapBTree, { htw with
        shadow := reloc_shadow_unchanged hb htw fun _ _ _ => id
        try_ok := reloc_tryInvPop_of_unchanged htw (fun _ _ _ => id)
          (fun _ _ _ _ _ h1 h2 => ⟨h1, h2⟩) (fun _ _ _ _ _ h1 h2 => ⟨h1, h2⟩) }⟩,
      fun _ _ _ _ => by rw [ite_eq_right fun ⟨_, _, h⟩ => hlt h],
      fun _ => ⟨rfl, fun _ _ => rfl⟩⟩).mono (Nat.zero_le _) fun _ _ => id

end RelocCtx

/-! ## Section 3: Parameter-Free `RealizesBounded .exact` Certificate -/

private theorem realizesBounded_fastRelocLast :
    RealizesBounded .exact fastRelocLastProg (WordEncoding.encode (α := FastRelocLastArgs))
      (WordEncoding.encode (α := Unit)) FastRelocLastPre (fun _ _ => 0) := by
  unfold fastRelocLastProg
  realize [realizesBounded_fastRKey, realizesBounded_fastReadMeta, realizesBounded_fastBufLookup,
    realizesBounded_fastBufInsert_update, realizesBounded_fastRelocBTree]
  all_goals
    rcases d with ⟨pBase, b, delLoc, lastLoc, uLast⟩
    have hpre := h
    obtain ⟨_, fl, _, _, θ_fp, rfl, hr, hsf, _, _, _, _, hu,
      curTr, oldTr, mapCur, mapOld, _, ht⟩ := h
    dsimp only at hu ⊢
    have hpp : FastProgPre w fl.pBase s := ⟨fl, rfl, hr⟩
    first
    | exact hr.1.fits_of_lt_2048 (by decide)
    | exact hmem.fits_of_lt_frontier (lt_of_lt_of_le (by omega) hpp.pBase_bound.2)
    | with_reducible exact hpp
    | (have hrk_lt := fpReducedKey_lt fl.c fl.U fl.N θ_fp ⟨uLast, hu⟩
       have hrk' := client_of_load_framedTriple (fastRKeyProg_framedTriple hr hsf ⟨uLast, hu⟩)
       have hm (i) (hi : i < 18) :=
         client_of_load_framedTriple (fastReadMetaProg_framedTriple hr hi)
       have hlc := client_of_load_framedTriple ((fastBufLookupProg_framedTriple
         (args := ⟨fl.pBase, s.mem (fl.metaBase + 3), fpReducedKey fl.c fl.U fl.N θ_fp ⟨uLast, hu⟩⟩)
         hr rfl ht.role_lt ht.cur_mem_rep ht.cur_valid).mono le_rfl fun _ _ p => p.symm)
       simp only [StateTransitionSpec.clientResult, hrk'.1, hrk'.2, (hm 3 (by decide)).1,
         (hm 3 (by decide)).2, hlc.1, hlc.2] at *
       first
       | omega
       | (with_reducible change FastBufReadPre _ _ s
          exact ⟨fl, curTr, mapCur, rfl, hr, ht.cur_mem_rep, ht.cur_valid⟩)
       | (with_reducible change FastBufUpdatePre _ _ s
          exact ⟨fl, curTr, mapCur, rfl, hr, ht.cur_mem_rep, ht.cur_valid,
            nodeAlloc_slack_of_memRep hr.1 ht.cur_mem_rep ht.cur_node_le,
            bufLookup_some_of_hit ht.cur_valid hrk_lt (by omega)⟩)
       | (simp only [(hm 4 (by decide)).1, (hm 4 (by decide)).2, param_Q hr] at *
          first
          | (with_reducible change FastRelocLastPre _ _ s
             exact hpre)
          | (obtain ⟨hv_o, _, hna_o, _⟩ :=
               ht.old_valid_half (show s.mem (fl.metaBase + 4) < qEpochWhp fl.N / 2 by omega)
             have hlo := client_of_load_framedTriple ((fastBufLookupProg_framedTriple
               (args := ⟨fl.pBase, 1 - s.mem (fl.metaBase + 3),
                 fpReducedKey fl.c fl.U fl.N θ_fp ⟨uLast, hu⟩⟩) hr rfl
               ((Nat.sub_le 1 _).trans_lt (by decide)) ht.old_mem_rep hv_o).mono
               le_rfl fun _ _ p => p.symm)
             simp only [hlo.1, hlo.2] at *
             first
             | (with_reducible change FastBufReadPre _ _ s
                exact ⟨fl, oldTr, mapOld, rfl, hr, ht.old_mem_rep, hv_o⟩)
             | (with_reducible change FastBufUpdatePre _ _ s
                exact ⟨fl, oldTr, mapOld, rfl, hr, ht.old_mem_rep, hv_o,
                  nodeAlloc_slack_of_q hr.1 hna_o,
                  bufLookup_some_of_hit hv_o hrk_lt (by omega)⟩)
             | exact hpre)))

/-- Parameter-free `RealizesBounded .exact` certificate for `fastSwapLastDownProg` (`¬ReadsWidth`,
`work = 0`) under `FastSwapLastDownPre`. -/
theorem realizesBounded_fastSwapLastDown :
    RealizesBounded .exact fastSwapLastDownProg
      (WordEncoding.encode (α := FastSwapLastDownArgs)) (WordEncoding.encode (α := Unit))
      FastSwapLastDownPre (fun _ _ => 0) := by
  unfold fastSwapLastDownProg
  realize [realizesBounded_fastBpReadAt, realizesBounded_fastFeistelRecon,
    realizesBounded_fastBpWriteAt, realizesBounded_fastRelocLast]
    cases ⟨pBase, b, delLoc, lastLoc⟩
  all_goals
    obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, rfl, hr, hsys, hsb, hsf, hb, hcnt,
      hlast, href, curTr, oldTr, mapCur, mapOld, mapBTree, ht⟩ := h
    dsimp only at hb hcnt hlast href ht
    obtain ⟨uLast, vLast, huL, hvL, hqL⟩ := href (by assumption)
    obtain ⟨hrep, hbal, hio⟩ := hsys
    have hq_lt := hqL.symm.trans_lt (keyQuotient_lt_two_pow_quotBitsWhp hr.1.N_le_U uLast)
    have hrd := client_of_load_framedTriple
      (fastBpReadAtProg_framedTriple (loc := lastLoc) hr ⟨hrep, hbal, hio⟩ hb (by omega))
    have hrec := client_of_load_framedTriple
      (fastFeistelReconProg_framedTriple hr hq_lt hsb (bkt := b))
    simp only [StateTransitionSpec.clientResult, hrd.1, hrd.2, hrec.1, hrec.2] at *
    first
    | exact ⟨fl, bp, rfl, hr, hrep, hbal.core, hb, show lastLoc < bp.bktCount b by omega⟩
    | exact ⟨fl, bp, rfl, hr, hrep, hbal.core, hb, show delLoc < bp.bktCount b by omega⟩
    | exact ⟨fl, rfl, hr⟩
    | (obtain ⟨_, s₁, -, hs₁, -, -, -, E, ht₁⟩ :=
         (bpWriteAt_last_ft (delLoc := delLoc) hmem hr ⟨hrep, hbal, hio⟩ hsb hsf hb hcnt hlast
           (by assumption) huL hvL hq_lt ht).exists_eq
       rw [hs₁]
       exact ⟨slackCur, fl, bp, θ_bkt, θ_fp, rfl, E.ready, E.sf, E.hb, E.cnt, E.last_eq, E.del_lt,
         huL.symm.trans_lt uLast.isLt, curTr, oldTr, mapCur, mapOld, mapBTree, ht₁⟩)

/-! ## Section 4: Unconditional Non-Vacuity & Execution Witness -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
      (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
      (b₀ : ℕ) (s₁ t : Memory.State),
      FastSwapLastDownPre w ⟨fl.pBase, b₀, 0, 0⟩ s₁ ∧
      FastLastSlotRef fl bp θ_bkt s₁.mem b₀ 0 0 ∧
      t = (Memory.spec 0).clientState s₁ (fastSwapLastDownProg ⟨fl.pBase, b₀, 0, 0⟩) ∧
      TierInvHole 0 fl bp θ_bkt θ_fp t.mem b₀ 0 true := by
  obtain ⟨w, fl, bp₁, θ_bkt, θ_fp, s₀, u₀, _, hv₀, hwf₀, _, hinv₀, hb₀, hbc1, -, -, -⟩ :=
    FastEpochInv.exists_one_slot_witness
  set b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
  obtain ⟨u₁, v₁, hu1, hv1, _, hq1, hs1⟩ := hinv₀.bktSlot_refines hb₀ (hbc1 ▸ zero_lt_one)
  have hu_eq : u₁ = u₀ := by_contra fun hne =>
    Option.some_ne_none _ (hs1.symm.trans (Function.update_of_ne hne ..))
  obtain ⟨_, s₁, -, -, -, -, ho₁⟩ := (fastUnindexAtProg_framedTriple u₀ hwf₀ hv₀ hinv₀ hb₀
    (hbc1 ▸ zero_lt_one) (hu_eq ▸ hu1).symm).exists_eq
  obtain ⟨hbp1, hbal1, hio1⟩ := hinv₀.bp_inv
  have hpair1 : fl.sysL.bpPairAt bp₁ s₁.mem b₀ 0 = fl.sysL.bpPairAt bp₁ s₀.mem b₀ 0 :=
    (fl.io.congr_of_outside (hv₀.w_eq_io ▸ hv₀.w_eq ▸ hv₀.io_valid.hw) hio1
      ho₁.io_pres).2 _ (hbal1.core.toPhys_lt (hbp1.M_eq.symm ▸ hb₀) (hbc1 ▸ zero_lt_one))
  have href₁ : FastLastSlotRef fl bp₁ θ_bkt s₁.mem b₀ 0 0 :=
    ⟨u₁, v₁, hu1.trans (ho₁.key_eq b₀ hb₀ 0 (hbc1 ▸ zero_lt_one)).symm,
      hv1.trans (congrArg Prod.snd hpair1).symm, hq1.trans (congrArg Prod.fst hpair1).symm,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨_, t, -, hs_t, -, -, ho₂⟩ := (fastSwapLastDownProg_framedTriple ho₁.wf
    ho₁.ready ho₁.bp_inv ho₁.seed_bkt ho₁.seed_fp hb₀ (hinv₀.bkt_le_capMax b₀ hb₀) hbc1 le_rfl
    (fun _ => href₁) ho₁.hole).exists_eq
  exact ⟨w, fl, bp₁, θ_bkt, θ_fp, b₀, s₁, t,
    ⟨0, fl, bp₁, 0, θ_bkt, θ_fp, rfl, ho₁.ready,
      ho₁.bp_inv, ho₁.seed_bkt, ho₁.seed_fp, hb₀, hinv₀.bkt_le_capMax b₀ hb₀, hbc1,
      fun h => absurd h (Nat.lt_irrefl 0), ho₁.hole⟩, href₁, hs_t.symm, ho₂.hole⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
