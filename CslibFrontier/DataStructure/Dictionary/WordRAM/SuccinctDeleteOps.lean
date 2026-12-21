/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctBucketOps
import CslibFrontier.Tactic.WramOmega

/-!
# Bucket-Level Dictionary Deletion (`deletePrepProg`, `deleteFinishProg`) in `Memory.Prog`

This module realizes the two-phase bucket-level deletion of the fixed-capacity succinct dictionary
in `Memory.Prog` via `realize`:
* `deletePrepProg` and `realizes_deletePrepGen`: Phase 1 of `delete` (search bucket `b` for
  `q_target` and, if found, read the quotient `q_last` of the last slot in the bucket so that the
  Word-RAM wrapper can compute `m_last`);
* `DeleteSwapArgs`, `DeleteFoundArgs`, `DeleteFinishArgs` and their `word_enc_structure` register
  encodings (`deleteSwapArgsWords`, `deleteFoundArgsWords`, `deleteFinishArgsWords`): named
  argument records for Phase 2 of `delete`;
* `deleteSwapProg`, `deleteFoundProg`, `deleteFinishProg`, and `realizes_deleteFinishGen`: Phase 2
  of `delete` (unlink the deleted slot, swap the last slot into the deleted slot and relink into
  `m_last` when `j_del < j_last`, and pop the last slot from the bucket).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.deletePrepProg`: Phase 1 of `delete` in
  `Memory.Prog` (searches bucket `b` and reads `q_last` when found).
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.DeleteSwapArgs`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.DeleteFoundArgs`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.DeleteFinishArgs`:
  argument records and `word_enc_structure` register encodings (`deleteSwapArgsWords`,
  `deleteFoundArgsWords`, `deleteFinishArgsWords`) for Phase 2 of `delete`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.deleteSwapProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.deleteFoundProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.deleteFinishProg`: Phase 2 of `delete` in
  `Memory.Prog` (unlinks `j_del`, relocates `j_last` into `j_del` when `j_del < j_last`, and calls
  `popBackSlotProg`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_deletePrepGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.deletePrepProg_bucket_spec`: `Realizes`
  certificate and bucket-level specification for `deletePrepProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_deleteFinishGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.deleteFinishProg_bucket_spec`: `Realizes`
  certificate, `BucketStateInv` preservation, and amortized `memoryCost` bound for
  `deleteFinishProg`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.Succinct

open Cslib.WordRAM Cslib.WordRAM.ExactLog Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM Cslib.DataStructure.WordRAM.Randomized
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: `deletePrepProg` via `realize` -/

/-- Parameter-free Phase 1 of `delete` (`d = (dp, (((base, b), q_target), m))`):
searches bucket `b` for `q_target`; if found (`searchResFound res = 1`), resolves the last slot
`phys_last` of bucket `b`, reads its quotient `q_last`, and returns `(res, q_last)`; otherwise
returns `(((0, 0), 0), 0)`. -/
@[expose]
def deletePrepGenProg
    (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) : Memory.Prog (((ℕ × ℕ) × ℕ) × ℕ) := do
  let res ← searchBucketGenProg d
  let z1 ← pure 1
  if searchResFound res = z1 then do
    let phys_last ← gmLastSlotOfProg
      ((dpToGmParams d.1, bucketCallBase d.2), bucketCallBucket d.2)
    let q_last ← readQuotGenProg (d.1, (bucketCallBase d.2, phys_last))
    pure (res, q_last)
  else do
    let z0 ← pure 0
    pure (((z0, z0), z0), z0)

/-- Phase 1 of `delete` (`d = (((base, b), q_target), m)`):
searches bucket `b` for `q_target`; if found (`searchResFound res = 1`), resolves the last slot
`phys_last` of bucket `b`, reads its quotient `q_last`, and returns `(res, q_last)`; otherwise
returns `(((0, 0), 0), 0)`. -/
@[expose]
def deletePrepProg (U V w n_max h_space : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog (((ℕ × ℕ) × ℕ) × ℕ) :=
  deletePrepGenProg (mkDictParams U V w n_max h_space, d)

@[simp]
theorem deletePrepGenProg_mk (U V w n_max h_space : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) :
    deletePrepGenProg (mkDictParams U V w n_max h_space, d) =
      deletePrepProg U V w n_max h_space d := rfl

/-- When `searchBucketProg` reports `found = 1`, the returned logical index is `< bCount`, so
`1 ≤ bCount`. -/
theorem searchBucketProg_found_imp_pos_bCount {U V w₀ n_max h_space w : ℕ}
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (h : SearchMicroChainPre U V w₀ n_max h_space w d s)
    (hfound :
      searchResFound
        ((Memory.spec 0).clientResult s (searchBucketProg U V w₀ n_max h_space d)) = 1) :
    1 ≤ bCount n_max (gmAt (ovfQueryBase d) U V w₀ n_max h_space s.mem) (ovfQueryBucket d) := by
  obtain ⟨L, hchain, hc_lt⟩ := h.chain_exists
  have hres := (searchBucketProg_spec h.env h.bucket_lt h.micro_lt h.slotStoreInv hchain hc_lt).2.2
  split_ifs at hres <;> grind

theorem realizes_deletePrepGen :
    Realizes .exact deletePrepGenProg
      (WordEncoding.encode (α := DictParams × (((ℕ × ℕ) × ℕ) × ℕ)))
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      SearchMicroChainGenPre
      (fun _ _ => 0) := by
  realizeDictWith [searchMicroChainGenPre_mk, lmEntryBase, lmEntryBucket, searchBucketGenProg_mk,
    searchResFound, bucketCallBase, bucketCallBucket] using
    [realizes_searchBucketGen, realizesBounded_gmLastSlotOf.toRealizes, realizes_readQuotGen]
  all_goals
    obtain ⟨L, hchain, hc_lt⟩ := h.chain_exists
    try rw [(searchBucketProg_spec h.env h.bucket_lt h.micro_lt h.slotStoreInv hchain hc_lt).1]
    try first
      | exact h | exact h.env | exact h.env.toGmEnv | exact h.slotStoreInv | exact h.bucket_lt
      | exact fits_const_of_dictEnv h.env (by decide)
      | exact searchBucketProg_found_imp_pos_bCount h hc
  have hbc := searchBucketProg_found_imp_pos_bCount h hc
  exact (clientResult_gmLastSlotOfProg s h.slotStoreInv h.bucket_lt hbc).symm ▸
    (slotOf_lt_and_injective h.slotStoreInv).1 _ h.bucket_lt _ (Nat.sub_lt hbc Nat.one_pos)

section

attribute [local irreducible] mkDictParams

/-- Specification of `deletePrepProg` under `BucketStateInv` when `m = mOf q_target`. -/
theorem deletePrepProg_bucket_spec {U V w₀ n_max h_space w base b q_target m : ℕ}
    {mOf : ℕ → ℕ} {L : ℕ → ℕ → List ℕ} {B : ℕ → ℕ → Option ℕ} {s : Memory.State}
    (hinv : BucketStateInv U V w₀ n_max h_space base mOf L B s)
    (henv : DictEnvGen w (mkDictParams U V w₀ n_max h_space) base)
    (hb : b < numBuckets n_max) (hm_eq : m = mOf q_target)
    (hm_lt : m < numMicroPerBucket n_max) :
    let gm := gmAt base U V w₀ n_max h_space s.mem
    let d := (((base, b), q_target), m)
    let prog := deletePrepProg U V w₀ n_max h_space d
    ∃ found j_del phys_del q_last : ℕ,
      (Memory.spec 0).clientResult s prog = (((found, j_del), phys_del), q_last) ∧
      (Memory.spec 0).clientState s prog = s ∧
      memoryCost prog s ≤
        16 + 8 * (L b m).length + 6 * (bCount n_max gm b - effBucketCap n_max) ∧
      q_last < 2 ^ quotientBits U n_max ∧
      (if ∃ j < bCount n_max gm b,
           quotAt base U w₀ n_max h_space s.mem (slotOf n_max gm b j) = q_target then
         found = 1 ∧
         j_del < bCount n_max gm b ∧
         quotAt base U w₀ n_max h_space s.mem (slotOf n_max gm b j_del) = q_target ∧
         phys_del = slotOf n_max gm b j_del ∧
         q_last = quotAt base U w₀ n_max h_space s.mem (slotOf n_max gm b (bCount n_max gm b - 1))
       else
         found = 0 ∧ q_last = 0) := by
  intro gm d prog
  obtain ⟨hsb_st, hsb_cost, hres⟩ :=
    searchBucketProg_bucket_spec hinv henv hb hm_eq hm_lt (q_target := q_target)
  rcases hsb_val : (Memory.spec 0).clientResult s
      (searchBucketProg U V w₀ n_max h_space (((base, b), q_target), m)) with
    ⟨⟨found, j_del⟩, phys_del⟩
  by_cases hex : ∃ j < bCount n_max gm b,
      quotAt base U w₀ n_max h_space s.mem (slotOf n_max gm b j) = q_target
  · obtain ⟨rfl, hj_lt, hq_match, hphys_eq⟩ := ite_eq_left hex ▸ hsb_val ▸ hres
    dsimp only [searchResIdx] at hj_lt hq_match hphys_eq
    have hbc : 1 ≤ bCount n_max gm b := Nat.zero_lt_of_lt hj_lt
    have := memoryCost_gmLastSlotOfProg_le (s := s)
      ((mkGmParams w₀ n_max (offGM U V w₀ n_max h_space), base), b)
    refine ⟨1, j_del, phys_del,
      quotAt base U w₀ n_max h_space s.mem (slotOf n_max gm b (bCount n_max gm b - 1)), ?_⟩
    simp [prog, d, gm, deletePrepProg, deletePrepGenProg, bucketCallBase, bucketCallBucket,
      hsb_st, hsb_val, searchResFound, client_simps, clientState_gmLastSlotOfProg,
      clientResult_gmLastSlotOfProg s hinv.hslot hb hbc, gmSliceAt_dict_eq, readQuotGenProg_mk,
      clientState_readQuotProg, memoryCost_readQuotProg, hex, hj_lt, hq_match, hphys_eq, quotAt_lt,
      clientResult_readQuotProg s
        ((slotOf_lt_and_injective hinv.hslot).1 b hb _ (Nat.sub_lt hbc Nat.one_pos))]
    omega
  · rcases (ite_eq_right hex ▸ hsb_val ▸ hres) with rfl
    refine ⟨0, 0, 0, 0, ?_⟩
    simp [prog, d, gm, deletePrepProg, deletePrepGenProg, hsb_st, hsb_val, searchResFound,
      client_simps, hex]
    omega

end

/-! ## Section 2: `deleteSwapProg`, `deleteFoundProg`, and `deleteFinishProg` via `realize` -/

/-- Input arguments for `deleteSwapProg`: relocates the last slot `(microLast, lastIdx)` of bucket
`bucket` into the deleted slot `(idx, phys)`. -/
structure DeleteSwapArgs where
  /-- Dictionary base address in memory. -/
  base : ℕ
  /-- Target bucket index `b < numBuckets n_max`. -/
  bucket : ℕ
  /-- Bucket-local logical index `j_del` of the deleted slot. -/
  idx : ℕ
  /-- Physical slot index `phys_del` of the deleted slot. -/
  phys : ℕ
  /-- Micro-bucket index `m_last` of the bucket's last slot. -/
  microLast : ℕ
  /-- Bucket-local logical index `j_last` of the bucket's last slot. -/
  lastIdx : ℕ

/-- 6-word register encoding `[base, bucket, idx, phys, microLast, lastIdx]` of `DeleteSwapArgs`,
preserving the former `(((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)` word layout. -/
word_enc_structure deleteSwapArgsWords : DeleteSwapArgs where
  base : wordWords,
  bucket : wordWords,
  idx : wordWords,
  phys : wordWords,
  microLast : wordWords,
  lastIdx : wordWords

/-- Parameter-free swap helper for `delete` when `j_del < j_last`. -/
@[expose]
def deleteSwapGenProg (d : DictParams × DeleteSwapArgs) : Memory.Prog Unit := do
  unlinkIfIndexedGenProg ((d.1, ((d.2.base, d.2.bucket), d.2.microLast)), d.2.lastIdx)
  copyLastPayloadGenProg (d.1, ((d.2.base, d.2.bucket), d.2.phys))
  prependIfIndexedGenProg ((d.1, ((d.2.base, d.2.bucket), d.2.microLast)), d.2.idx)

/-- Swap helper for `delete` when `j_del < j_last`:
unlinks `d.lastIdx` from `(d.bucket, d.microLast)` (if indexed), copies `(q_last, v_last)` into
`d.phys`, and prepends `d.idx` to `(d.bucket, d.microLast)` (if indexed). -/
@[expose]
def deleteSwapProg (U V w n_max h_space : ℕ) (d : DeleteSwapArgs) : Memory.Prog Unit :=
  deleteSwapGenProg (mkDictParams U V w n_max h_space, d)

@[simp]
theorem deleteSwapGenProg_mk (U V w n_max h_space : ℕ) (d : DeleteSwapArgs) :
    deleteSwapGenProg (mkDictParams U V w n_max h_space, d) =
      deleteSwapProg U V w n_max h_space d := rfl

theorem memoryCost_deleteSwapProg_le (U V w n_max h_space : ℕ)
    (d : DeleteSwapArgs) (s : Memory.State) :
    memoryCost (deleteSwapProg U V w n_max h_space d) s ≤ 50 := by
  simp only [deleteSwapProg, deleteSwapGenProg, unlinkIfIndexedGenProg_mk,
    copyLastPayloadGenProg_mk, prependIfIndexedGenProg_mk, memoryCost_bind']
  exact (add_le_add (memoryCost_unlinkIfIndexedProg_le ..)
    (add_le_add (memoryCost_copyLastPayloadProg_le ..)
      (memoryCost_prependIfIndexedProg_le ..))).trans (by decide)

/-- Precondition for `deleteSwapProg` in `Realizes`. -/
@[expose]
def DeleteSwapPre (U V w₀ n_max h_space w : ℕ)
    (d : DeleteSwapArgs) (s : Memory.State) : Prop :=
  let gm := gmAt d.base U V w₀ n_max h_space s.mem
  let lm := lmAt d.base U V w₀ n_max h_space s.mem
  DictEnvGen w (mkDictParams U V w₀ n_max h_space) d.base ∧
  SlotStoreInv n_max gm ∧
  d.bucket < numBuckets n_max ∧
  d.microLast < numMicroPerBucket n_max ∧
  1 ≤ bCount n_max gm d.bucket ∧
  d.phys < n_max ∧
  d.lastIdx < n_max ∧
  ∃ L : ℕ → ℕ → List ℕ,
    AllChainsValid n_max lm L ∧
    (d.lastIdx < effBucketCap n_max → d.lastIdx ∈ L d.bucket d.microLast)

/-- Parameter-free precondition for `deleteSwapGenProg` in `Realizes`. -/
@[expose]
def DeleteSwapGenPre (w : ℕ)
    (d : DictParams × DeleteSwapArgs) (s : Memory.State) : Prop :=
  DictEnvGen w d.1 d.2.base ∧
  DeleteSwapPre (dpU d.1) (dpV d.1) (dpW d.1) (dpNMax d.1) (dpHSpace d.1) w d.2 s

@[simp]
theorem deleteSwapGenPre_mk (U V w₀ n_max h_space w : ℕ)
    (d : DeleteSwapArgs) (s : Memory.State) :
    DeleteSwapGenPre w (mkDictParams U V w₀ n_max h_space, d) s ↔
      DeleteSwapPre U V w₀ n_max h_space w d s :=
  ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- `AllChainsValid` gives the `UnlinkIfIndexedPre` neighbour bounds for an indexed member `j`. -/
theorem unlinkIfIndexedPre_of_allChainsValid {U V w₀ n_max h_space w base b m j : ℕ}
    {L : ℕ → ℕ → List ℕ} {s : Memory.State}
    (henv : DictEnvGen w (mkDictParams U V w₀ n_max h_space) base)
    (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max)
    (hval : AllChainsValid n_max (lmAt base U V w₀ n_max h_space s.mem) L)
    (hmem_if : j < effBucketCap n_max → j ∈ L b m) :
    UnlinkIfIndexedPre U V w₀ n_max h_space w (((base, b), m), j) s :=
  ⟨henv, hb, hm, fun hj =>
    ⟨(hval.1 b hb m hm).prev_le_cap (hmem_if hj), (hval.1 b hb m hm).next_le_cap (hmem_if hj)⟩⟩

/-- Subprogram preconditions of `deleteSwapProg` derived from `DeleteSwapPre`:
`UnlinkIfIndexedPre` on `s`, `CopyLastPayloadPre` after unlinking `lastIdx`, and
`PrependIfIndexedPre` after copying the last payload into `phys`. -/
theorem deleteSwapPre_steps {U V w₀ n_max h_space w : ℕ} {d : DeleteSwapArgs} {s : Memory.State}
    (hpre : DeleteSwapPre U V w₀ n_max h_space w d s) :
    let s₁ := (Memory.spec 0).clientState s
      (unlinkIfIndexedProg U V w₀ n_max h_space (((d.base, d.bucket), d.microLast), d.lastIdx))
    let s₂ := (Memory.spec 0).clientState s₁
      (copyLastPayloadProg U V w₀ n_max h_space ((d.base, d.bucket), d.phys))
    UnlinkIfIndexedPre U V w₀ n_max h_space w (((d.base, d.bucket), d.microLast), d.lastIdx) s ∧
    CopyLastPayloadPre U V w₀ n_max h_space w ((d.base, d.bucket), d.phys) s₁ ∧
    PrependIfIndexedPre U V w₀ n_max h_space w (((d.base, d.bucket), d.microLast), d.idx) s₂ := by
  rcases hpre with ⟨hdenv, hslot, hb, hm_last, hbc, hphys, hj_last, L, hval, hmem_if⟩
  have ⟨_, _, _, _, hgm_u, L₁, hval₁, _⟩ := unlinkIfIndexedProg_allChainsValid
    (dictEnvGen_mk_bounds hdenv).1 hb hm_last hj_last hval hmem_if
  have ⟨_, _, _, _, hlm_c, _⟩ := copyLastPayloadProg_effect (phys_del := d.phys)
    (dictEnvGen_mk_bounds hdenv).1 (hgm_u.symm ▸ hslot) hb (hgm_u.symm ▸ hbc) hphys
  exact ⟨unlinkIfIndexedPre_of_allChainsValid hdenv hb hm_last hval hmem_if,
    ⟨hdenv, hgm_u.symm ▸ hslot, hb, hgm_u.symm ▸ hbc, hphys⟩,
    ⟨hdenv, hb, hm_last, hlm_c.symm ▸ (hval₁.1 d.bucket hb d.microLast hm_last).head_le_cap⟩⟩

theorem realizes_deleteSwapGen :
    Realizes .exact deleteSwapGenProg
      (appendWords (WordEncoding.encode (α := DictParams)) deleteSwapArgsWords)
      (WordEncoding.encode (α := Unit))
      DeleteSwapGenPre
      (fun _ _ => 0) := by
  realizeDictWith [deleteSwapGenPre_mk, unlinkIfIndexedGenPre_mk, unlinkIfIndexedGenProg_mk,
    copyLastPayloadGenPre_mk, copyLastPayloadGenProg_mk, prependIfIndexedGenPre_mk,
    prependIfIndexedGenProg_mk] using
    [realizes_unlinkIfIndexedGen, realizes_copyLastPayloadGen, realizes_prependIfIndexedGen]
  exacts [(deleteSwapPre_steps h).1, (deleteSwapPre_steps h).2.1, (deleteSwapPre_steps h).2.2]

section

attribute [local irreducible] mkDictParams

/-- Pure state effect and `AllChainsValid` update of `deleteSwapProg`: unlinks `j_last`, copies the
last slot's payload into `phys_del`, and prepends `j_del` into `(b, m_last)`. -/
theorem deleteSwapProg_effect
    {U V w₀ n_max h_space base b j_del phys_del m_last j_last : ℕ}
    {L : ℕ → ℕ → List ℕ} {s : Memory.State} (hw : 0 < w₀)
    (hslot : SlotStoreInv n_max (gmAt base U V w₀ n_max h_space s.mem))
    (hb : b < numBuckets n_max) (hm_last : m_last < numMicroPerBucket n_max)
    (hbc : 1 ≤ bCount n_max (gmAt base U V w₀ n_max h_space s.mem) b)
    (hphys_del : phys_del < n_max) (hj_del : j_del < n_max) (hj_last : j_last < n_max)
    (hval : AllChainsValid n_max (lmAt base U V w₀ n_max h_space s.mem) L)
    (hmem_last : j_last < effBucketCap n_max → j_last ∈ L b m_last)
    (hj_not : ∀ m' < numMicroPerBucket n_max, j_del ∉ L b m') :
    let gm := gmAt base U V w₀ n_max h_space s.mem
    let s' := (Memory.spec 0).clientState s
      (deleteSwapProg U V w₀ n_max h_space
        { base := base, bucket := b, idx := j_del, phys := phys_del,
          microLast := m_last, lastIdx := j_last })
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offQuot h_space ≤ a ∧ a < base + totalSpace U V w₀ n_max h_space) →
      s'.mem a = s.mem a) ∧
    gmAt base U V w₀ n_max h_space s'.mem = gm ∧
    quotAt base U w₀ n_max h_space s'.mem =
      Function.update (quotAt base U w₀ n_max h_space s.mem) phys_del
        (quotAt base U w₀ n_max h_space s.mem (slotOf n_max gm b (bCount n_max gm b - 1))) ∧
    valAt base U V w₀ n_max h_space s'.mem =
      Function.update (valAt base U V w₀ n_max h_space s.mem) phys_del
        (valAt base U V w₀ n_max h_space s.mem (slotOf n_max gm b (bCount n_max gm b - 1))) ∧
    ∃ L' : ℕ → ℕ → List ℕ,
      AllChainsValid n_max (lmAt base U V w₀ n_max h_space s'.mem) L' ∧
      (∀ b' < numBuckets n_max, ∀ m' < numMicroPerBucket n_max, ∀ j,
        j ∈ L' b' m' ↔
          (j ∈ L b' m' ∧ ¬(b' = b ∧ j = j_last)) ∨
          (b' = b ∧ m' = m_last ∧ j = j_del ∧ j_del < effBucketCap n_max)) := by
  have ⟨hf_u, hout_u, hq_u, hv_u, hgm_u, L₁, hval₁, hmem₁⟩ :=
    unlinkIfIndexedProg_allChainsValid hw hb hm_last hj_last hval hmem_last
  have ⟨hf_c, hout_c, hq_c, hv_c, hlm_c, hgm_c⟩ := copyLastPayloadProg_effect (phys_del := phys_del)
    hw (hgm_u.symm ▸ hslot) hb (hgm_u.symm ▸ hbc) hphys_del
  have ⟨hf_p, hout_p, hq_p, hv_p, hgm_p, L₂, hval₂, hmem₂⟩ := prependIfIndexedProg_allChainsValid hw
    hb hm_last hj_del (hval₁.of_lm_eq hlm_c)
    fun m' hm' h => hj_not m' hm' ((hmem₁ b hb m' hm' _).mp h).1
  simp only [deleteSwapProg, deleteSwapGenProg, unlinkIfIndexedGenProg_mk,
    copyLastPayloadGenProg_mk, prependIfIndexedGenProg_mk, StateTransitionSpec.clientState_bind]
  exact ⟨by rw [hf_p, hf_c, hf_u],
    fun a ha => by rw [hout_p a (by wram_omega [ha]), hout_c a ha, hout_u a (by wram_omega [ha])],
    by rw [hgm_p, hgm_c, hgm_u], by rw [hq_p, hq_c, hgm_u, hq_u], by rw [hv_p, hv_c, hgm_u, hv_u],
    L₂, hval₂, fun b' hb' m' hm' j => by rw [hmem₂ b' hb' m' hm' j, hmem₁ b' hb' m' hm' j]⟩

end

/-- Input arguments for `deleteFoundProg`: deletes a found slot `(idx, phys)` in bucket `bucket`
whose micro-bucket is `micro` and whose bucket's last slot lies in `microLast`. -/
structure DeleteFoundArgs where
  /-- Dictionary base address in memory. -/
  base : ℕ
  /-- Target bucket index `b < numBuckets n_max`. -/
  bucket : ℕ
  /-- Bucket-local logical index `j_del` of the deleted slot. -/
  idx : ℕ
  /-- Physical slot index `phys_del` of the deleted slot. -/
  phys : ℕ
  /-- Micro-bucket index `m` of the deleted slot. -/
  micro : ℕ
  /-- Micro-bucket index `m_last` of the bucket's last slot. -/
  microLast : ℕ

/-- 6-word register encoding `[base, bucket, idx, phys, micro, microLast]` of `DeleteFoundArgs`,
preserving the former `(((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)` word layout. -/
word_enc_structure deleteFoundArgsWords : DeleteFoundArgs where
  base : wordWords,
  bucket : wordWords,
  idx : wordWords,
  phys : wordWords,
  micro : wordWords,
  microLast : wordWords

/-- Parameter-free found-branch helper for `delete`. -/
@[expose]
def deleteFoundGenProg (d : DictParams × DeleteFoundArgs) : Memory.Prog Unit := do
  unlinkIfIndexedGenProg ((d.1, ((d.2.base, d.2.bucket), d.2.micro)), d.2.idx)
  let c_b ← gmReadBucketCountProg ((dpToGmParams d.1, d.2.base), d.2.bucket)
  let j_last ← pure (c_b - 1)
  if d.2.idx < j_last then do
    deleteSwapGenProg (d.1,
      { base := d.2.base, bucket := d.2.bucket, idx := d.2.idx,
        phys := d.2.phys, microLast := d.2.microLast, lastIdx := j_last })
    popBackSlotGenProg (d.1, (d.2.base, d.2.bucket))
  else
    popBackSlotGenProg (d.1, (d.2.base, d.2.bucket))

/-- Found-branch helper for `delete`:
unlinks `d.idx` from `(d.bucket, d.micro)`, reads `c_b`, runs `deleteSwapProg` if
`d.idx < c_b - 1`, and calls `popBackSlotProg`. -/
@[expose]
def deleteFoundProg (U V w n_max h_space : ℕ) (d : DeleteFoundArgs) : Memory.Prog Unit :=
  deleteFoundGenProg (mkDictParams U V w n_max h_space, d)

@[simp]
theorem deleteFoundGenProg_mk (U V w n_max h_space : ℕ) (d : DeleteFoundArgs) :
    deleteFoundGenProg (mkDictParams U V w n_max h_space, d) =
      deleteFoundProg U V w n_max h_space d := rfl

/-- Precondition for `deleteFoundProg` in `Realizes`. -/
@[expose]
def DeleteFoundPre (U V w₀ n_max h_space w : ℕ)
    (d : DeleteFoundArgs) (s : Memory.State) : Prop :=
  let gm := gmAt d.base U V w₀ n_max h_space s.mem
  let lm := lmAt d.base U V w₀ n_max h_space s.mem
  DictEnvGen w (mkDictParams U V w₀ n_max h_space) d.base ∧
  SlotStoreInv n_max gm ∧
  d.bucket < numBuckets n_max ∧
  d.micro < numMicroPerBucket n_max ∧
  d.microLast < numMicroPerBucket n_max ∧
  d.idx < bCount n_max gm d.bucket ∧
  d.phys < n_max ∧
  ∃ L : ℕ → ℕ → List ℕ,
    AllChainsValid n_max lm L ∧
    (d.idx < effBucketCap n_max → d.idx ∈ L d.bucket d.micro) ∧
    (bCount n_max gm d.bucket - 1 < effBucketCap n_max →
      bCount n_max gm d.bucket - 1 ∈ L d.bucket d.microLast)

/-- Parameter-free precondition for `deleteFoundGenProg` in `Realizes`. -/
@[expose]
def DeleteFoundGenPre (w : ℕ)
    (d : DictParams × DeleteFoundArgs) (s : Memory.State) : Prop :=
  DictEnvGen w d.1 d.2.base ∧
  DeleteFoundPre (dpU d.1) (dpV d.1) (dpW d.1) (dpNMax d.1) (dpHSpace d.1) w d.2 s

@[simp]
theorem deleteFoundGenPre_mk (U V w₀ n_max h_space w : ℕ)
    (d : DeleteFoundArgs) (s : Memory.State) :
    DeleteFoundGenPre w (mkDictParams U V w₀ n_max h_space, d) s ↔
      DeleteFoundPre U V w₀ n_max h_space w d s :=
  ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Subprogram preconditions of `deleteFoundProg` derived from `DeleteFoundPre`:
`UnlinkIfIndexedPre` on `s`, `gmAt` preservation after unlinking `idx`,
`PopBackSlotPre` for the no-swap branch, and when `d.idx < c_b - 1`, `DeleteSwapPre` followed by
`PopBackSlotPre` after swapping. -/
theorem deleteFoundPre_steps {U V w₀ n_max h_space w : ℕ} {d : DeleteFoundArgs}
    {s : Memory.State} (hpre : DeleteFoundPre U V w₀ n_max h_space w d s) :
    let s₁ := (Memory.spec 0).clientState s
      (unlinkIfIndexedProg U V w₀ n_max h_space (((d.base, d.bucket), d.micro), d.idx))
    let c_b := bCount n_max (gmAt d.base U V w₀ n_max h_space s.mem) d.bucket
    let j_last := c_b - 1
    let d_swap : DeleteSwapArgs :=
      { base := d.base, bucket := d.bucket, idx := d.idx, phys := d.phys,
        microLast := d.microLast, lastIdx := j_last }
    UnlinkIfIndexedPre U V w₀ n_max h_space w (((d.base, d.bucket), d.micro), d.idx) s ∧
    gmAt d.base U V w₀ n_max h_space s₁.mem = gmAt d.base U V w₀ n_max h_space s.mem ∧
    PopBackSlotPre U V w₀ n_max h_space w (d.base, d.bucket) s₁ ∧
    (d.idx < j_last →
      DeleteSwapPre U V w₀ n_max h_space w d_swap s₁ ∧
      PopBackSlotPre U V w₀ n_max h_space w (d.base, d.bucket)
        ((Memory.spec 0).clientState s₁ (deleteSwapProg U V w₀ n_max h_space d_swap))) := by
  intro s₁ c_b j_last d_swap
  rcases hpre with ⟨hdenv, hslot, hb, hm, hm_last, hj_bc, hphys, L, hval, hmem_del, hmem_last⟩
  have hcb_le := bCount_le_n_max hslot d.bucket
  have hbc := Nat.zero_lt_of_lt hj_bc
  have ⟨_, _, _, _, hgm_u, L₁, hval₁, hmem₁⟩ := unlinkIfIndexedProg_allChainsValid
    (dictEnvGen_mk_bounds hdenv).1 hb hm (hj_bc.trans_le hcb_le) hval hmem_del
  refine ⟨unlinkIfIndexedPre_of_allChainsValid hdenv hb hm hval hmem_del, hgm_u,
    ⟨hdenv, hgm_u.symm ▸ hslot, hb, hgm_u.symm ▸ hbc⟩, fun hc => ?_⟩
  have hmem_last₁ h := (hmem₁ d.bucket hb d.microLast hm_last j_last).mpr ⟨hmem_last h, by grind⟩
  have hgm_sw := (deleteSwapProg_effect (phys_del := d.phys) (dictEnvGen_mk_bounds hdenv).1
    (hgm_u.symm ▸ hslot) hb hm_last (hgm_u.symm ▸ hbc) hphys (by omega) (by grind) hval₁ hmem_last₁
    fun m' hm' hin => ((hmem₁ d.bucket hb m' hm' d.idx).mp hin).2 ⟨rfl, rfl⟩).2.2.1.trans hgm_u
  exact ⟨⟨hdenv, hgm_u.symm ▸ hslot, hb, hm_last, hgm_u.symm ▸ hbc, hphys, by grind, L₁, hval₁,
      hmem_last₁⟩, ⟨hdenv, hgm_sw.symm ▸ hslot, hb, hgm_sw.symm ▸ hbc⟩⟩

theorem realizes_deleteFoundGen :
    Realizes .exact deleteFoundGenProg
      (appendWords (WordEncoding.encode (α := DictParams)) deleteFoundArgsWords)
      (WordEncoding.encode (α := Unit))
      DeleteFoundGenPre
      (fun _ _ => 0) := by
  realizeDictWith [deleteFoundGenPre_mk, unlinkIfIndexedGenPre_mk, unlinkIfIndexedGenProg_mk,
    deleteSwapGenPre_mk, deleteSwapGenProg_mk, popBackSlotGenPre_mk, popBackSlotGenProg_mk] using
    [realizes_unlinkIfIndexedGen, realizesBounded_gmReadBucketCount.toRealizes,
      realizes_deleteSwapGen, realizes_popBackSlotGen]
  all_goals
    obtain ⟨hu, hgm_u, hpop_no, hswap_branch⟩ := deleteFoundPre_steps h
    try rw [clientState_gmReadBucketCountProg]
    try rw [clientResult_gmReadBucketCountProg _ h.2.2.1, gmSliceAt_dict_eq]
    try rw [clientResult_gmReadBucketCountProg _ h.2.2.1, gmSliceAt_dict_eq, hgm_u] at hc
    try rw [hgm_u]
  exacts [hu, h.1.toGmEnv, hpop_no.2.1, h.2.2.1, hgm_u ▸ hpop_no.2.2.2,
    (hswap_branch hc).1, (hswap_branch hc).2, hpop_no]

/-- Input arguments for Phase 2 (`deleteFinishProg`) of bucket-level deletion. -/
structure DeleteFinishArgs where
  /-- Dictionary base address in memory. -/
  base : ℕ
  /-- Target bucket index `b < numBuckets n_max`. -/
  bucket : ℕ
  /-- Presence flag (`1` if the target key was found in Phase 1, `0` otherwise). -/
  found : ℕ
  /-- Bucket-local logical index `j_del` of the deleted slot when `found = 1`. -/
  idx : ℕ
  /-- Physical slot index `phys_del` of the deleted slot when `found = 1`. -/
  phys : ℕ
  /-- Micro-bucket index `m` of the target quotient. -/
  micro : ℕ
  /-- Micro-bucket index `m_last` of the bucket's last slot. -/
  microLast : ℕ

/-- 7-word register encoding `[base, bucket, found, idx, phys, micro, microLast]` of
`DeleteFinishArgs`, preserving the former `((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ` word layout. -/
word_enc_structure deleteFinishArgsWords : DeleteFinishArgs where
  base : wordWords,
  bucket : wordWords,
  found : wordWords,
  idx : wordWords,
  phys : wordWords,
  micro : wordWords,
  microLast : wordWords

/-- Extract the `DeleteFoundArgs` payload from a `DeleteFinishArgs` record (dropping `found`). -/
abbrev DeleteFinishArgs.toFound (d : DeleteFinishArgs) : DeleteFoundArgs :=
  { base := d.base, bucket := d.bucket, idx := d.idx, phys := d.phys,
    micro := d.micro, microLast := d.microLast }

/-- Parameter-free Phase 2 of `delete`. -/
@[expose]
def deleteFinishGenProg (d : DictParams × DeleteFinishArgs) : Memory.Prog Unit := do
  let z1 ← pure 1
  if d.2.found = z1 then
    deleteFoundGenProg (d.1, d.2.toFound)
  else
    pure ()

/-- Phase 2 of `delete`:
if `d.found = 1`, calls `deleteFoundProg` on `d.toFound`; otherwise returns `()`. -/
@[expose]
def deleteFinishProg (U V w n_max h_space : ℕ) (d : DeleteFinishArgs) : Memory.Prog Unit :=
  deleteFinishGenProg (mkDictParams U V w n_max h_space, d)

@[simp]
theorem deleteFinishGenProg_mk (U V w n_max h_space : ℕ) (d : DeleteFinishArgs) :
    deleteFinishGenProg (mkDictParams U V w n_max h_space, d) =
      deleteFinishProg U V w n_max h_space d := rfl

/-- Precondition for `deleteFinishProg` in `Realizes`. -/
@[expose]
def DeleteFinishPre (U V w₀ n_max h_space w : ℕ)
    (d : DeleteFinishArgs) (s : Memory.State) : Prop :=
  DictEnvGen w (mkDictParams U V w₀ n_max h_space) d.base ∧
  (d.found = 1 → DeleteFoundPre U V w₀ n_max h_space w d.toFound s)

/-- Parameter-free precondition for `deleteFinishGenProg` in `Realizes`. -/
@[expose]
def DeleteFinishGenPre (w : ℕ)
    (d : DictParams × DeleteFinishArgs) (s : Memory.State) : Prop :=
  DictEnvGen w d.1 d.2.base ∧
  DeleteFinishPre (dpU d.1) (dpV d.1) (dpW d.1) (dpNMax d.1) (dpHSpace d.1) w d.2 s

@[simp]
theorem deleteFinishGenPre_mk (U V w₀ n_max h_space w : ℕ)
    (d : DeleteFinishArgs) (s : Memory.State) :
    DeleteFinishGenPre w (mkDictParams U V w₀ n_max h_space, d) s ↔
      DeleteFinishPre U V w₀ n_max h_space w d s :=
  ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem realizes_deleteFinishGen :
    Realizes .exact deleteFinishGenProg
      (appendWords (WordEncoding.encode (α := DictParams)) deleteFinishArgsWords)
      (WordEncoding.encode (α := Unit))
      DeleteFinishGenPre
      (fun _ _ => 0) := by
  realizeDictWith [deleteFinishGenPre_mk, DeleteFinishPre,
    deleteFoundGenPre_mk, deleteFoundGenProg_mk] using [realizes_deleteFoundGen]
  · exact fits_const_of_dictEnv h.1 (by decide)
  · exact h.2 hc

section

-- All parameter projections in this section are transported by the existing specialization
-- lemmas. Keep the packed parameter constructor opaque to definitional equality: comparing
-- intermediate client states must not expand its 36-way layout-parameter match.
attribute [local irreducible] mkDictParams

/-- `deleteFoundProg` reduces to `popBackSlotProg` on an intermediate state `s_mid` whose
`GlobalMeta` agrees with `s`, whose payload in bucket `b` is remapped via
`idxMap j = if j = j_del then j_last else j`, and whose micro-chains reflect `idxMap`. -/
private theorem deleteFoundProg_prePop_spec
    {U V w₀ n_max h_space base b q_target j_del m m_last : ℕ}
    {mOf : ℕ → ℕ} {L : ℕ → ℕ → List ℕ} {B : ℕ → ℕ → Option ℕ} {s : Memory.State}
    (hw : 0 < w₀)
    (hinv : BucketStateInv U V w₀ n_max h_space base mOf L B s)
    (hb : b < numBuckets n_max)
    (hm_eq : m = mOf q_target) (hm_lt : m < numMicroPerBucket n_max)
    (hm_last_lt : m_last < numMicroPerBucket n_max)
    (hj_del_lt : j_del < bCount n_max (gmAt base U V w₀ n_max h_space s.mem) b)
    (hq_del : quotAt base U w₀ n_max h_space s.mem
      (slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b j_del) = q_target)
    (hm_last_eq : m_last = mOf (quotAt base U w₀ n_max h_space s.mem
      (slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b
        (bCount n_max (gmAt base U V w₀ n_max h_space s.mem) b - 1)))) :
    let gm₀ := gmAt base U V w₀ n_max h_space s.mem
    let phys_del := slotOf n_max gm₀ b j_del
    let j_last := bCount n_max gm₀ b - 1
    let idxMap : ℕ → ℕ := fun j => if j = j_del then j_last else j
    let prog := deleteFoundProg U V w₀ n_max h_space
      { base := base, bucket := b, idx := j_del, phys := phys_del,
        micro := m, microLast := m_last }
    ∃ s_mid : Memory.State, ∃ L_mid : ℕ → ℕ → List ℕ,
      (Memory.spec 0).clientState s prog =
        (Memory.spec 0).clientState s_mid (popBackSlotProg U V w₀ n_max h_space (base, b)) ∧
      memoryCost prog s ≤
        66 + memoryCost (popBackSlotProg U V w₀ n_max h_space (base, b)) s_mid ∧
      s_mid.frontier = s.frontier ∧
      (∀ a, ¬(base + offQuot h_space ≤ a ∧
          a < base + totalSpace U V w₀ n_max h_space) → s_mid.mem a = s.mem a) ∧
      gmAt base U V w₀ n_max h_space s_mid.mem = gm₀ ∧
      (∀ b' < numBuckets n_max, b' ≠ b → ∀ j < bCount n_max gm₀ b',
        quotAt base U w₀ n_max h_space s_mid.mem (slotOf n_max gm₀ b' j) =
          quotAt base U w₀ n_max h_space s.mem (slotOf n_max gm₀ b' j) ∧
        valAt base U V w₀ n_max h_space s_mid.mem (slotOf n_max gm₀ b' j) =
          valAt base U V w₀ n_max h_space s.mem (slotOf n_max gm₀ b' j)) ∧
      (∀ j < j_last,
        quotAt base U w₀ n_max h_space s_mid.mem (slotOf n_max gm₀ b j) =
          quotAt base U w₀ n_max h_space s.mem (slotOf n_max gm₀ b (idxMap j)) ∧
        valAt base U V w₀ n_max h_space s_mid.mem (slotOf n_max gm₀ b j) =
          valAt base U V w₀ n_max h_space s.mem (slotOf n_max gm₀ b (idxMap j))) ∧
      AllChainsValid n_max (lmAt base U V w₀ n_max h_space s_mid.mem) L_mid ∧
      (∀ b' < numBuckets n_max, b' ≠ b → ∀ m' < numMicroPerBucket n_max, ∀ j,
        j ∈ L_mid b' m' ↔ j ∈ L b' m') ∧
      (∀ m' < numMicroPerBucket n_max, ∀ j,
        j ∈ L_mid b m' ↔
          j < j_last ∧ j < effBucketCap n_max ∧
          mOf (quotAt base U w₀ n_max h_space s.mem (slotOf n_max gm₀ b (idxMap j))) = m') := by
  intro gm₀ phys_del j_last idxMap prog
  have hcb_le := bCount_le_n_max hinv.hslot b
  have hbc_pos : 1 ≤ bCount n_max gm₀ b := Nat.zero_lt_of_lt hj_del_lt
  have hj_last_lt : j_last < bCount n_max gm₀ b := Nat.sub_lt hbc_pos Nat.one_pos
  obtain ⟨hslot_lt, hinj⟩ := slotOf_lt_and_injective hinv.hslot
  let s₁ :=
    (Memory.spec 0).clientState s (unlinkIfIndexedProg U V w₀ n_max h_space (((base, b), m), j_del))
  have ⟨hf_u1, hout_u1, hq_u1, hv_u1, hgm_u1, L₁, hval₁, hmem₁⟩ :=
    unlinkIfIndexedProg_allChainsValid hw hb hm_lt (hj_del_lt.trans_le hcb_le) hinv.hchains
      (fun hcap => (hinv.hchain_mem b hb m hm_lt j_del).mpr ⟨hj_del_lt, hcap, hq_del ▸ hm_eq.symm⟩)
  simp only [prog, deleteFoundProg, deleteFoundGenProg, unlinkIfIndexedGenProg_mk, dpToGmParams_mk,
    deleteSwapGenProg_mk, popBackSlotGenProg_mk, pure_bind, client_simps,
    clientState_gmReadBucketCountProg, clientResult_gmReadBucketCountProg _ hb,
    gmSliceAt_dict_eq, hgm_u1]
  by_cases hlt : j_del < j_last
  · have ⟨hf_sw, hout_sw, hgm_sw, hq_sw, hv_sw, L_mid, hval_mid, hmem_mid⟩ :=
      deleteSwapProg_effect (phys_del := phys_del) (s := s₁) hw (hgm_u1.symm ▸ hinv.hslot) hb
        hm_last_lt (hgm_u1.symm ▸ hbc_pos) (hslot_lt _ hb _ hj_del_lt) (hj_del_lt.trans_le hcb_le)
        (hj_last_lt.trans_le hcb_le) hval₁ (fun hc => (hmem₁ b hb m_last hm_last_lt _).mpr
          ⟨(hinv.hchain_mem b hb m_last hm_last_lt _).mpr ⟨hj_last_lt, hc, hm_last_eq.symm⟩,
            by grind⟩)
        (fun m' hm' hin => ((hmem₁ b hb m' hm' j_del).mp hin).2 ⟨rfl, rfl⟩)
    simp only [s₁, hgm_u1, hq_u1, hv_u1] at hq_sw hv_sw
    rw [ite_eq_left hlt, ite_eq_left hlt]
    simp only [client_simps]
    refine ⟨(Memory.spec 0).clientState s₁
        (deleteSwapProg U V w₀ n_max h_space ⟨base, b, j_del, phys_del, m_last, j_last⟩),
      L_mid, rfl, (add_le_add (memoryCost_unlinkIfIndexedProg_le ..) (add_le_add
        (memoryCost_gmReadBucketCountProg_le ..) (add_le_add (memoryCost_deleteSwapProg_le ..)
          le_rfl))).trans (by simpa only [← Nat.add_assoc] using
            Nat.add_le_add_right (by decide : 12 + 4 + 50 ≤ 66) _),
      hf_sw.trans hf_u1, fun a ha => (hout_sw a ha).trans (hout_u1 a (by wram_omega [ha])),
      hgm_sw.trans hgm_u1,
      fun b' hb' hne j hj => by simp [s₁, hq_sw, hv_sw, phys_del, gm₀,
        Function.update_of_ne fun h => hne (hinj _ hb' _ hj _ hb _ hj_del_lt h).1],
      fun j hj => by
        have heq : slotOf n_max gm₀ b j = phys_del ↔ j = j_del :=
          ⟨fun h => (hinj _ hb _ (hj.trans hj_last_lt) _ hb _ hj_del_lt h).2, fun h => h ▸ rfl⟩
        simp only [s₁, idxMap, hq_sw, hv_sw, j_last, gm₀, Function.update_apply, heq]
        split_ifs <;> exact ⟨rfl, rfl⟩,
      hval_mid,
      fun b' hb' hne m' hm' j => by simp [hmem_mid b' hb' m' hm' j, hmem₁ b' hb' m' hm' j, hne],
      fun m' hm' j => by
        simp only [hmem_mid b hb m' hm' j, hmem₁ b hb m' hm' j,
          hinv.hchain_mem b hb m' hm' j, idxMap]
        split_ifs <;> grind⟩
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    refine ⟨s₁, L₁, rfl, (add_le_add (memoryCost_unlinkIfIndexedProg_le ..) (add_le_add
        (memoryCost_gmReadBucketCountProg_le ..) le_rfl)).trans
        (by simpa only [← Nat.add_assoc] using
          Nat.add_le_add_right (by decide : 12 + 4 ≤ 66) _),
      hf_u1, fun a ha => hout_u1 a (by wram_omega [ha]), hgm_u1,
      fun _ _ _ _ _ => ⟨by rw [hq_u1], by rw [hv_u1]⟩,
      fun j hj => by simp [s₁, idxMap, show j ≠ j_del by omega, hq_u1, hv_u1],
      hval₁, fun b' hb' hne m' hm' j => by simp [hmem₁ b' hb' m' hm' j, hne],
      fun m' hm' j => by
        simp only [hmem₁ b hb m' hm' j, hinv.hchain_mem b hb m' hm' j, idxMap]
        split_ifs <;> grind⟩

/-- Transport `BucketStateInv` across removing slot `j_del` (quotient `q_target`) from bucket `b`,
where surviving indices in `b` are mapped by `idxMap j = if j = j_del then j_last else j`. -/
private theorem bucketStateInv_deleteAt
    {U V w₀ n_max h_space base b q_target j_del : ℕ}
    {mOf : ℕ → ℕ} {L L' : ℕ → ℕ → List ℕ} {B : ℕ → ℕ → Option ℕ} {s s' : Memory.State}
    (hinv : BucketStateInv U V w₀ n_max h_space base mOf L B s)
    (hb : b < numBuckets n_max)
    (hj_del_lt : j_del < bCount n_max (gmAt base U V w₀ n_max h_space s.mem) b)
    (hq_del : quotAt base U w₀ n_max h_space s.mem
      (slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b j_del) = q_target)
    (hslot' : SlotStoreInv n_max (gmAt base U V w₀ n_max h_space s'.mem))
    (hchains' : AllChainsValid n_max (lmAt base U V w₀ n_max h_space s'.mem) L')
    (hbc_b' : bCount n_max (gmAt base U V w₀ n_max h_space s'.mem) b =
      bCount n_max (gmAt base U V w₀ n_max h_space s.mem) b - 1)
    (hbc_other' : ∀ b' < numBuckets n_max, b' ≠ b →
      bCount n_max (gmAt base U V w₀ n_max h_space s'.mem) b' =
        bCount n_max (gmAt base U V w₀ n_max h_space s.mem) b')
    (hold_other' : ∀ b' < numBuckets n_max, b' ≠ b →
      ∀ j < bCount n_max (gmAt base U V w₀ n_max h_space s.mem) b',
      quotAt base U w₀ n_max h_space s'.mem
        (slotOf n_max (gmAt base U V w₀ n_max h_space s'.mem) b' j) =
      quotAt base U w₀ n_max h_space s.mem
        (slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b' j) ∧
      valAt base U V w₀ n_max h_space s'.mem
        (slotOf n_max (gmAt base U V w₀ n_max h_space s'.mem) b' j) =
      valAt base U V w₀ n_max h_space s.mem
        (slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b' j))
    (hold_b' : ∀ j < bCount n_max (gmAt base U V w₀ n_max h_space s.mem) b - 1,
      let idx := if j = j_del then bCount n_max (gmAt base U V w₀ n_max h_space s.mem) b - 1 else j
      quotAt base U w₀ n_max h_space s'.mem
        (slotOf n_max (gmAt base U V w₀ n_max h_space s'.mem) b j) =
      quotAt base U w₀ n_max h_space s.mem
        (slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b idx) ∧
      valAt base U V w₀ n_max h_space s'.mem
        (slotOf n_max (gmAt base U V w₀ n_max h_space s'.mem) b j) =
      valAt base U V w₀ n_max h_space s.mem
        (slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b idx))
    (hmem_other' : ∀ b' < numBuckets n_max, b' ≠ b → ∀ m' < numMicroPerBucket n_max, ∀ j,
      j ∈ L' b' m' ↔ j ∈ L b' m')
    (hmem_b' : ∀ m' < numMicroPerBucket n_max, ∀ j,
      j ∈ L' b m' ↔
        j < bCount n_max (gmAt base U V w₀ n_max h_space s.mem) b - 1 ∧
        j < effBucketCap n_max ∧
        mOf (quotAt base U w₀ n_max h_space s.mem
          (slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b
            (if j = j_del then bCount n_max (gmAt base U V w₀ n_max h_space s.mem) b - 1
              else j))) = m') :
    BucketStateInv U V w₀ n_max h_space base mOf L'
      (Function.update B b (Function.update (B b) q_target none)) s' := by
  let gm₀ := gmAt base U V w₀ n_max h_space s.mem
  let j_last := bCount n_max gm₀ b - 1
  let idxMap : ℕ → ℕ := fun j => if j = j_del then j_last else j
  have hidx : ∀ j < j_last, idxMap j < bCount n_max gm₀ b ∧ idxMap j ≠ j_del ∧
      ∀ j₂ < j_last, idxMap j = idxMap j₂ → j = j₂ := by grind
  have hq_ne_target {j} (hj : j < j_last) :
      quotAt base U w₀ n_max h_space s.mem (slotOf n_max gm₀ b (idxMap j)) ≠ q_target :=
    fun heq => (hidx j hj).2.1
      (hinv.hnodup_q b hb _ (hidx j hj).1 j_del hj_del_lt (heq.trans hq_del.symm))
  refine ⟨hslot', hchains', fun b' hb' m' hm' j => ?_, fun b' hb' j₁ hj₁ j₂ hj₂ hq_eq => ?_,
    fun b' hb' j hj => ?_, fun b' hb' q => ?_⟩
  · rcases eq_or_ne b' b with rfl | hbeq
    · rw [hmem_b' m' hm' j, hbc_b']
      exact and_congr_right fun hj => by simp [(hold_b' j hj).1]
    · rw [hmem_other' _ hb' hbeq m' hm' j, hinv.hchain_mem _ hb' m' hm' j, hbc_other' _ hb' hbeq]
      exact and_congr_right fun hj => by simp [(hold_other' b' hb' hbeq j hj).1]
  · rcases eq_or_ne b' b with rfl | hbeq
    · rw [hbc_b'] at hj₁ hj₂
      exact (hidx j₁ hj₁).2.2 j₂ hj₂ (hinv.hnodup_q b' hb' _ (hidx j₁ hj₁).1 _
        (hidx j₂ hj₂).1 (by rwa [← (hold_b' j₁ hj₁).1, ← (hold_b' j₂ hj₂).1]))
    · rw [hbc_other' b' hb' hbeq] at hj₁ hj₂
      exact hinv.hnodup_q b' hb' j₁ hj₁ j₂ hj₂
        (by rwa [← (hold_other' b' hb' hbeq j₁ hj₁).1, ← (hold_other' b' hb' hbeq j₂ hj₂).1])
  · rcases eq_or_ne b' b with rfl | hbeq
    · rw [hbc_b'] at hj
      simpa [idxMap, j_last, gm₀, (hold_b' j hj).1, (hold_b' j hj).2, hq_ne_target hj] using
        hinv.hmap_some b' hb' _ (hidx j hj).1
    · rw [hbc_other' b' hb' hbeq] at hj
      simpa [(hold_other' b' hb' hbeq j hj).1, (hold_other' b' hb' hbeq j hj).2, hbeq] using
        hinv.hmap_some b' hb' j hj
  · rcases eq_or_ne b' b with rfl | hbeq
    · rcases eq_or_ne q q_target with rfl | hqeq
      · simpa [hbc_b'] using fun j hj hq => hq_ne_target hj ((hold_b' j hj).1 ▸ hq)
      · rw [Function.update_self, Function.update_of_ne hqeq, hbc_b', hinv.hmap_dom b' hb' q]
        refine ⟨fun ⟨k, hk, hq_k⟩ => ?_,
          fun ⟨j, hj, hq_j⟩ => ⟨idxMap j, (hidx j hj).1, (hold_b' j hj).1 ▸ hq_j⟩⟩
        have hk_ne : k ≠ j_del := fun heq => hqeq (hq_k.symm.trans (heq ▸ hq_del))
        refine ⟨if k = j_last then j_del else k, by grind, ?_⟩
        rw [(hold_b' _ (by grind)).1]
        convert hq_k using 2
        grind
    · rw [Function.update_of_ne hbeq, hbc_other' b' hb' hbeq, hinv.hmap_dom b' hb' q]
      exact exists_congr fun j =>
        and_congr_right fun hj => by simp [(hold_other' b' hb' hbeq j hj).1]

/-- Pure state effect, `BucketStateInv` preservation, and amortized `memoryCost` bound of
`deleteFinishProg` following `deletePrepProg` under `BucketStateInv`. -/
theorem deleteFinishProg_bucket_spec {U V w₀ n_max h_space w base b q_target m
    found j_del phys_del q_last : ℕ}
    {mOf : ℕ → ℕ} {L : ℕ → ℕ → List ℕ} {B : ℕ → ℕ → Option ℕ} {s : Memory.State}
    (hinv : BucketStateInv U V w₀ n_max h_space base mOf L B s)
    (henv : DictEnvGen w (mkDictParams U V w₀ n_max h_space) base)
    (hb : b < numBuckets n_max) (hm_eq : m = mOf q_target)
    (hm_lt : m < numMicroPerBucket n_max)
    (hmOf_lt : ∀ q < 2 ^ quotientBits U n_max, mOf q < numMicroPerBucket n_max)
    (hprep_eq : (Memory.spec 0).clientResult s
      (deletePrepProg U V w₀ n_max h_space (((base, b), q_target), m)) =
        (((found, j_del), phys_del), q_last)) :
    let gm₀ := gmAt base U V w₀ n_max h_space s.mem
    let m_last := mOf q_last
    let d_fin : DeleteFinishArgs :=
      { base := base, bucket := b, found := found, idx := j_del, phys := phys_del,
        micro := m, microLast := m_last }
    let s' := (Memory.spec 0).clientState s (deleteFinishProg U V w₀ n_max h_space d_fin)
    let gm' := gmAt base U V w₀ n_max h_space s'.mem
    let B' := Function.update B b (Function.update (B b) q_target none)
    DeleteFinishPre U V w₀ n_max h_space w d_fin s ∧
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offQuot h_space ≤ a ∧
        a < base + totalSpace U V w₀ n_max h_space) → s'.mem a = s.mem a) ∧
    (∃ L', BucketStateInv U V w₀ n_max h_space base mOf L' B' s') ∧
    totalSlots n_max gm' =
      (if (B b q_target).isSome then totalSlots n_max gm₀ - 1 else totalSlots n_max gm₀) ∧
    memoryCost (deleteFinishProg U V w₀ n_max h_space d_fin) s + 66 * slotPotential n_max gm' ≤
      66 * slotPotential n_max gm₀ + 240 := by
  intro gm₀ m_last d_fin s' gm' B'
  obtain ⟨found', j_del', phys_del', q_last', hprep_eq', _, _, hq_lt, hprep⟩ :=
    deletePrepProg_bucket_spec hinv henv hb hm_eq hm_lt (q_target := q_target)
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hprep_eq'.symm.trans hprep_eq
  have hm_last_lt := hmOf_lt q_last hq_lt
  by_cases hex : ∃ j < bCount n_max gm₀ b,
      quotAt base U w₀ n_max h_space s.mem (slotOf n_max gm₀ b j) = q_target
  · rcases (ite_eq_left hex ▸ hprep) with ⟨hf1, hj_del_lt, hq_del, hphys_del_eq, hq_last_eq⟩
    obtain ⟨s_mid, L_mid, hst_mid, hcost_mid, hf_mid, hout_mid, hgm_mid,
        hold_other_mid, hold_b_mid, hval_mid, hmem_other_mid, hmem_b_mid⟩ :=
      deleteFoundProg_prePop_spec (dictEnvGen_mk_bounds henv).1 hinv hb hm_eq hm_lt hm_last_lt
        hj_del_lt hq_del (congrArg mOf hq_last_eq)
    obtain ⟨hf_pop, hout_pop, hlm_pop, hslot', htot', hbc_b', hbc_other', hold_pop, hcost_pop⟩ :=
      popBackSlotProg_effect (dictEnvGen_mk_bounds henv).1 s_mid (hgm_mid.symm ▸ hinv.hslot) hb
        (hgm_mid.symm ▸ Nat.zero_lt_of_lt hj_del_lt)
    have hfin : deleteFinishProg U V w₀ n_max h_space d_fin =
        deleteFoundProg U V w₀ n_max h_space
          ⟨base, b, j_del, slotOf n_max gm₀ b j_del, m, mOf q_last⟩ := by
      simp [d_fin, m_last, gm₀, deleteFinishProg, deleteFinishGenProg, hf1, hphys_del_eq]
    rw [hgm_mid] at htot' hbc_b' hbc_other' hold_pop hcost_pop
    simp only [s', gm', hfin, hst_mid, ite_eq_left ((hinv.hmap_dom b hb q_target).mpr hex),
      DeleteFinishPre, DeleteFoundPre, d_fin, gm₀, m_last]
    refine ⟨⟨henv, fun _ => ⟨henv, hinv.hslot, hb, hm_lt, hm_last_lt, hj_del_lt,
        hphys_del_eq ▸ (slotOf_lt_and_injective hinv.hslot).1 b hb _ hj_del_lt, L, hinv.hchains,
        fun hc => (hinv.hchain_mem b hb m hm_lt _).mpr ⟨hj_del_lt, hc, hq_del ▸ hm_eq.symm⟩,
        fun hc => (hinv.hchain_mem b hb m_last hm_last_lt _).mpr
          ⟨by omega, hc, (congrArg mOf hq_last_eq).symm⟩⟩⟩,
      hf_pop.trans hf_mid, fun a ha => (hout_pop a ha).trans (hout_mid a ha),
      ⟨L_mid, bucketStateInv_deleteAt hinv hb hj_del_lt hq_del hslot' (hval_mid.of_lm_eq hlm_pop)
        hbc_b' hbc_other'
        (fun b' hb' hne j hj => let hp := hold_pop b' hb' j (by rwa [hbc_other' b' hb' hne])
          ⟨hp.1.trans (hold_other_mid b' hb' hne j hj).1,
            hp.2.trans (hold_other_mid b' hb' hne j hj).2⟩)
        (fun j hj => let hp := hold_pop b hb j (by rwa [hbc_b'])
          ⟨hp.1.trans (hold_b_mid j hj).1, hp.2.trans (hold_b_mid j hj).2⟩)
        hmem_other_mid hmem_b_mid⟩, by omega, by omega⟩
  · rcases (ite_eq_right hex ▸ hprep) with ⟨hf0, _⟩
    have hnot : ¬(B b q_target).isSome := mt (hinv.hmap_dom b hb q_target).mp hex
    have hB_eq : B' = B := by simp [B', Option.not_isSome_iff_eq_none.mp hnot]
    simpa [s', gm', gm₀, hB_eq, d_fin, deleteFinishProg, deleteFinishGenProg, hf0, client_simps,
      hnot, DeleteFinishPre, henv] using ⟨L, hinv⟩

end

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
