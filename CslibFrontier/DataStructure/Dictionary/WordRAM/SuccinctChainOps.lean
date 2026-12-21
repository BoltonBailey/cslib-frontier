/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctMicroChain
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# Micro-Chain Update Helpers and Bucket Metadata Readers in `Memory.Prog`

This module defines and verifies the `Memory.Prog` building blocks used by the bucket-level
dictionary operations (`insertBodyProg`, `deletePrepProg`, `deleteFinishProg`):
* `AllChainsValid`: global doubly-linked chain invariant across all `(b, m)` pairs;
* `prependIfIndexedProg` and `unlinkIfIndexedProg`: conditional micro-chain updates when a logical
  slot index `j` is in the indexed prefix `j < effBucketCap n_max`;
* `readTotalSlotsProg`: `O(1)` reader for `totalSlots` (`gmReadBucketCountProg` for `bCount` lives
  in `SuccinctGmOps.lean`);
* `copyLastPayloadProg`: `O(1)` payload copy from the last logical slot of bucket `b` to `phys_del`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.AllChainsValid`: global doubly-linked chain
  invariant across all `(b, m)` pairs.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.prependIfIndexedProg`: conditional `Memory.Prog`
  prepending `j_new` to micro-chain `(b, m)` when `j_new < effBucketCap n_max`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.unlinkIfIndexedProg`: conditional `Memory.Prog`
  unlinking `j_del` from micro-chain `(b, m)` when `j_del < effBucketCap n_max`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.readTotalSlotsProg`: `Memory.Prog` operation
  reading `totalSlots`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.copyLastPayloadProg`: `Memory.Prog` operation
  copying `(Quotients, Values)` from the last slot of bucket `b` to `phys_del`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.lmPrependProg_allChainsValid`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.lmUnlinkProg_allChainsValid`: preservation of
  `AllChainsValid` under prepend and unlink.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.prependIfIndexedProg_allChainsValid`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_prependIfIndexedGen`: effect and
  `Realizes` certificate for `prependIfIndexedProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.unlinkIfIndexedProg_allChainsValid`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_unlinkIfIndexedGen`: effect and
  `Realizes` certificate for `unlinkIfIndexedProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.clientResult_readTotalSlotsProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_readTotalSlotsGen`: specification and
  `Realizes` certificate for `readTotalSlotsProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.copyLastPayloadProg_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_copyLastPayloadGen`: effect and
  `Realizes` certificate for `copyLastPayloadProg`.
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

/-! ## Section 1: `AllChainsValid` and micro-chain update preservation -/

/-- Global doubly-linked micro-bucket chain invariant across all buckets `b < numBuckets n_max`
and local micro-buckets `m < numMicroPerBucket n_max`, together with pairwise disjointness of
chains within each bucket `b`. -/
@[expose]
def AllChainsValid (n_max : ℕ) (lm : ℕ × ℕ → ℕ) (L : ℕ → ℕ → List ℕ) : Prop :=
  (∀ b < numBuckets n_max, ∀ m < numMicroPerBucket n_max,
    IsDLChain n_max (lmHead n_max lm b m) (lmPrev n_max lm b) (lmNext n_max lm b) (L b m)) ∧
  (∀ b < numBuckets n_max, ∀ m₁ < numMicroPerBucket n_max, ∀ m₂ < numMicroPerBucket n_max,
    ∀ j, j ∈ L b m₁ → j ∈ L b m₂ → m₁ = m₂)

/-- An all-zero `LocalMeta` array satisfies `AllChainsValid` with empty chains `L b m = []`. -/
theorem allChainsValid_of_zero (n_max : ℕ) {lm : ℕ × ℕ → ℕ} (hzero : ∀ p, lm p = 0) :
    AllChainsValid n_max lm (fun _ _ => []) :=
  ⟨fun b _ m _ => (show lmHead n_max lm b m = 0 from hzero _) ▸ isDLChain_nil n_max _ _,
    fun _ _ _ _ _ _ _ h => nomatch h⟩

/-- `AllChainsValid` depends only on `lm`. -/
theorem AllChainsValid.of_lm_eq {n_max : ℕ} {lm lm' : ℕ × ℕ → ℕ} {L : ℕ → ℕ → List ℕ}
    (h : AllChainsValid n_max lm L) (heq : lm' = lm) :
    AllChainsValid n_max lm' L :=
  heq ▸ h

/-- Shared `AllChainsValid` update lemma for an effect that modifies only micro-chain `(b, m)`. -/
private theorem allChainsValid_of_chain_effect {n_max b m new_head : ℕ} {lm lm' : ℕ × ℕ → ℕ}
    {L : ℕ → ℕ → List ℕ} {new_prev new_next : ℕ → ℕ} {L_new : List ℕ}
    (hvalid : AllChainsValid n_max lm L)
    (hhead : ∀ b' < numBuckets n_max, ∀ m' < numMicroPerBucket n_max,
      lmHead n_max lm' b' m' =
        if b' = b ∧ m' = m then new_head else lmHead n_max lm b' m')
    (hprev : ∀ b' < numBuckets n_max, ∀ j' < effBucketCap n_max,
      lmPrev n_max lm' b' j' = if b' = b then new_prev j' else lmPrev n_max lm b' j')
    (hnext : ∀ b' < numBuckets n_max, ∀ j' < effBucketCap n_max,
      lmNext n_max lm' b' j' = if b' = b then new_next j' else lmNext n_max lm b' j')
    (hnew : IsDLChain n_max new_head new_prev new_next L_new)
    (hsame : ∀ m' < numMicroPerBucket n_max, m' ≠ m → ∀ x ∈ L b m',
      new_prev x = lmPrev n_max lm b x ∧ new_next x = lmNext n_max lm b x)
    (hdisj : ∀ m' < numMicroPerBucket n_max, m' ≠ m → ∀ x ∈ L_new, x ∉ L b m') :
    AllChainsValid n_max lm' (fun b' m' => if b' = b ∧ m' = m then L_new else L b' m') := by
  refine ⟨fun b' hb' m' hm' => ?_, fun b' hb' m₁ hm₁ m₂ hm₂ j hj₁ hj₂ => ?_⟩
  · dsimp only
    split_ifs with hbm
    · exact hnew.congr (by grind)
        (fun x hx => by grind [hnew.lt_cap_of_mem]) (fun x hx => by grind [hnew.lt_cap_of_mem])
    · have hc := hvalid.1 b' hb' m' hm'
      exact hc.congr (by grind)
        (fun x hx => by grind [hc.lt_cap_of_mem]) (fun x hx => by grind [hc.lt_cap_of_mem])
  · dsimp only at hj₁ hj₂
    split_ifs at hj₁ hj₂ <;> grind [hvalid.2]

/-- Prepending `j_new < effBucketCap n_max` (with `j_new ∉ L b m'` for all `m'`) preserves
`AllChainsValid`. -/
theorem lmPrependProg_allChainsValid {U V w n_max h_space base b m j_new : ℕ}
    {L : ℕ → ℕ → List ℕ} {s : Memory.State}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max)
    (hj_cap : j_new < effBucketCap n_max) (hj_n : j_new < n_max)
    (hvalid : AllChainsValid n_max (lmAt base U V w n_max h_space s.mem) L)
    (hj_not : ∀ m' < numMicroPerBucket n_max, j_new ∉ L b m') :
    let s' := (Memory.spec 0).clientState s
      (lmPrependProg U V w n_max h_space (((base, b), m), j_new))
    let L' := fun b' m' => if b' = b ∧ m' = m then j_new :: L b m else L b' m'
    AllChainsValid n_max (lmAt base U V w n_max h_space s'.mem) L' := by
  rcases lmPrependProg_effect hw hb hm hj_cap hj_n (hvalid.1 b hb m hm).head_le_cap
    with ⟨-, -, -, -, -, hhead, hnext, hprev⟩
  refine allChainsValid_of_chain_effect hvalid hhead hprev hnext
    (isDLChain_prepend (hvalid.1 b hb m hm) hj_cap (hj_not m hm)) (fun m' hm' hm_ne x hx => ?_)
    fun m' hm' hm_ne x hx hxm => by grind [hvalid.2]
  have := (hvalid.1 b hb m hm).head_sub_one_mem
  split_ifs <;> grind [Function.update_of_ne, hvalid.2]

/-- Unlinking `j_del ∈ L b m` preserves `AllChainsValid` and removes `(b, j_del)` from the
chain family. -/
theorem lmUnlinkProg_allChainsValid {U V w n_max h_space base b m j_del : ℕ}
    {L : ℕ → ℕ → List ℕ} {s : Memory.State}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max)
    (hvalid : AllChainsValid n_max (lmAt base U V w n_max h_space s.mem) L)
    (hmem : j_del ∈ L b m) :
    let s' := (Memory.spec 0).clientState s
      (lmUnlinkProg U V w n_max h_space (((base, b), m), j_del))
    let L' := fun b' m' => if b' = b ∧ m' = m then (L b m).erase j_del else L b' m'
    AllChainsValid n_max (lmAt base U V w n_max h_space s'.mem) L' ∧
    (∀ b' < numBuckets n_max, ∀ m' < numMicroPerBucket n_max, ∀ j,
      j ∈ L' b' m' ↔ j ∈ L b' m' ∧ ¬(b' = b ∧ j = j_del)) := by
  have hbm := hvalid.1 b hb m hm
  rcases lmUnlinkProg_effect hw hb hm (hbm.lt_cap_of_mem hmem)
      (hbm.prev_le_cap hmem) (hbm.next_le_cap hmem) with ⟨-, -, -, -, -, hhead, hnext, hprev⟩
  refine ⟨allChainsValid_of_chain_effect hvalid hhead hprev hnext (isDLChain_unlink hbm hmem)
    (fun m' hm' hm_ne x hx => ?_)
    (fun m' hm' hm_ne x hx hxm => by grind [hvalid.2, List.mem_of_mem_erase]),
    fun b' hb' m' hm' j => ?_⟩
  · have := hbm.aux.next_sub_one_mem hmem
    have := hbm.aux.prev_sub_one_mem hmem
    refine ⟨?_, ?_⟩ <;> split_ifs <;> grind [Function.update_of_ne, hvalid.2]
  · dsimp only
    split_ifs <;> grind [hbm.nodup.mem_erase_iff, hvalid.2]

/-! ## Section 2: `prependIfIndexedProg`, `unlinkIfIndexedProg`, and bucket readers -/

/-- Parameter-free `Memory.Prog` operation prepending `j_new` to micro-bucket chain `(b, m)` at
`base` when `j_new < min n_max (effBucketCap n_max)`. -/
@[expose]
def prependIfIndexedGenProg : (DictParams × ((ℕ × ℕ) × ℕ)) × ℕ → Memory.Prog Unit
  | ((dp, arg), j_new) => do
    let cap ← pure (dpMinCap dp)
    if j_new < cap then
      lmPrependGenProg (dp, (arg, j_new))
    else
      pure ()

/-- `Memory.Prog` operation prepending `j_new = d.2` to micro-bucket chain
`(b, m) = (lmEntryBucket d, lmEntryIdx d)` at `base = lmEntryBase d` when
`j_new < min n_max (effBucketCap n_max)`. -/
@[expose]
def prependIfIndexedProg (U V w n_max h_space : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog Unit :=
  prependIfIndexedGenProg ((mkDictParams U V w n_max h_space, d.1), d.2)

@[simp]
theorem prependIfIndexedGenProg_mk (U V w n_max h_space : ℕ)
    (d1 : (ℕ × ℕ) × ℕ) (d2 : ℕ) :
    prependIfIndexedGenProg ((mkDictParams U V w n_max h_space, d1), d2) =
      prependIfIndexedProg U V w n_max h_space (d1, d2) := rfl

theorem memoryCost_prependIfIndexedProg_le (U V w n_max h_space : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (prependIfIndexedProg U V w n_max h_space d) s ≤ 18 := by
  simp only [prependIfIndexedProg, prependIfIndexedGenProg, p_minCap_mk, lmPrependGenProg_mk]
  prog_cost [memoryCost_lmPrependProg_le]

/-- Precondition for `prependIfIndexedProg` in `Realizes`. -/
@[expose]
def PrependIfIndexedPre (U V w₀ n_max h_space w : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  DictEnvGen w (mkDictParams U V w₀ n_max h_space) (lmEntryBase d) ∧
  lmEntryBucket d < numBuckets n_max ∧
  lmEntryIdx d < numMicroPerBucket n_max ∧
  lmHead n_max (lmAt (lmEntryBase d) U V w₀ n_max h_space s.mem)
    (lmEntryBucket d) (lmEntryIdx d) ≤ effBucketCap n_max

/-- Parameter-free precondition for `prependIfIndexedGenProg`. -/
@[expose]
def PrependIfIndexedGenPre (w : ℕ) :
    (DictParams × ((ℕ × ℕ) × ℕ)) × ℕ → Memory.State → Prop
  | ((dp, arg), j_new), s =>
    DictEnvGen w dp (dictArgBase arg) ∧
    PrependIfIndexedPre (dpU dp) (dpV dp) (dpW dp) (dpNMax dp) (dpHSpace dp) w (arg, j_new) s

@[simp]
theorem prependIfIndexedGenPre_mk (U V w₀ n_max h_space w : ℕ)
    (d1 : (ℕ × ℕ) × ℕ) (d2 : ℕ) (s : Memory.State) :
    PrependIfIndexedGenPre w ((mkDictParams U V w₀ n_max h_space, d1), d2) s ↔
      PrependIfIndexedPre U V w₀ n_max h_space w (d1, d2) s :=
  ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem realizes_prependIfIndexedGen :
    Realizes .exact prependIfIndexedGenProg
      (WordEncoding.encode (α := (DictParams × ((ℕ × ℕ) × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      PrependIfIndexedGenPre
      (fun _ _ => 0) := by
  realizeDictWith [prependIfIndexedGenPre_mk, PrependIfIndexedPre, prependIfIndexedGenProg_mk,
    lmPrependGenPre_mk, lmPrependGenProg_mk]
    using [realizes_lmPrependGen] cases ⟨⟨dp, ⟨base, b⟩, m⟩, d2⟩ from h.1
  · exact ⟨h.1, h.2.1, h.2.2.1, by omega, by omega, h.2.2.2⟩

/-- Pure state effect and `AllChainsValid` preservation of `prependIfIndexedProg`. -/
theorem prependIfIndexedProg_allChainsValid {U V w n_max h_space base b m j_new : ℕ}
    {L : ℕ → ℕ → List ℕ} {s : Memory.State}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max)
    (hj_n : j_new < n_max)
    (hvalid : AllChainsValid n_max (lmAt base U V w n_max h_space s.mem) L)
    (hj_not : ∀ m' < numMicroPerBucket n_max, j_new ∉ L b m') :
    let d := (((base, b), m), j_new)
    let s' := (Memory.spec 0).clientState s (prependIfIndexedProg U V w n_max h_space d)
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offLM U V w n_max h_space ≤ a ∧ a < base + offGM U V w n_max h_space) →
      s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem = gmAt base U V w n_max h_space s.mem ∧
    ∃ L' : ℕ → ℕ → List ℕ,
      AllChainsValid n_max (lmAt base U V w n_max h_space s'.mem) L' ∧
      (∀ b' < numBuckets n_max, ∀ m' < numMicroPerBucket n_max, ∀ j,
        j ∈ L' b' m' ↔
          j ∈ L b' m' ∨ (b' = b ∧ m' = m ∧ j = j_new ∧ j_new < effBucketCap n_max)) := by
  simp only [prependIfIndexedProg, prependIfIndexedGenProg, p_minCap_mk, lmPrependGenProg_mk,
    pure_bind]
  split_ifs with hj_min
  · have hj_cap : j_new < effBucketCap n_max := (lt_min_iff.mp hj_min).2
    rcases lmPrependProg_effect hw hb hm hj_cap hj_n (hvalid.1 b hb m hm).head_le_cap
      with ⟨hf, ho, hq, hv, hg, -⟩
    exact ⟨hf, ho, hq, hv, hg, _, lmPrependProg_allChainsValid hw hb hm hj_cap hj_n hvalid hj_not,
      fun _ _ _ _ _ => by split_ifs <;> grind⟩
  · have hj_not_cap : ¬j_new < effBucketCap n_max := fun hc => hj_min (lt_min hj_n hc)
    exact ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, L, hvalid, fun _ _ _ _ _ => by simp [hj_not_cap]⟩

/-- Parameter-free `Memory.Prog` operation unlinking `j_del` from micro-bucket chain `(b, m)` at
`base` when `j_del < min n_max (effBucketCap n_max)`. -/
@[expose]
def unlinkIfIndexedGenProg : (DictParams × ((ℕ × ℕ) × ℕ)) × ℕ → Memory.Prog Unit
  | ((dp, arg), j_del) => do
    let cap ← pure (dpMinCap dp)
    if j_del < cap then
      lmUnlinkGenProg (dp, (arg, j_del))
    else
      pure ()

/-- `Memory.Prog` operation unlinking `j_del = d.2` from micro-bucket chain
`(b, m) = (lmEntryBucket d, lmEntryIdx d)` at `base = lmEntryBase d` when
`j_del < min n_max (effBucketCap n_max)`. -/
@[expose]
def unlinkIfIndexedProg (U V w n_max h_space : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog Unit :=
  unlinkIfIndexedGenProg ((mkDictParams U V w n_max h_space, d.1), d.2)

@[simp]
theorem unlinkIfIndexedGenProg_mk (U V w n_max h_space : ℕ)
    (d1 : (ℕ × ℕ) × ℕ) (d2 : ℕ) :
    unlinkIfIndexedGenProg ((mkDictParams U V w n_max h_space, d1), d2) =
      unlinkIfIndexedProg U V w n_max h_space (d1, d2) := rfl

theorem memoryCost_unlinkIfIndexedProg_le (U V w n_max h_space : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (unlinkIfIndexedProg U V w n_max h_space d) s ≤ 12 := by
  simp only [unlinkIfIndexedProg, unlinkIfIndexedGenProg, p_minCap_mk, lmUnlinkGenProg_mk]
  prog_cost [memoryCost_lmUnlinkProg_le]

/-- Precondition for `unlinkIfIndexedProg` in `Realizes`. -/
@[expose]
def UnlinkIfIndexedPre (U V w₀ n_max h_space w : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  DictEnvGen w (mkDictParams U V w₀ n_max h_space) (lmEntryBase d) ∧
  lmEntryBucket d < numBuckets n_max ∧
  lmEntryIdx d < numMicroPerBucket n_max ∧
  (d.2 < effBucketCap n_max →
    lmPrev n_max (lmAt (lmEntryBase d) U V w₀ n_max h_space s.mem) (lmEntryBucket d) d.2 ≤
      effBucketCap n_max ∧
    lmNext n_max (lmAt (lmEntryBase d) U V w₀ n_max h_space s.mem) (lmEntryBucket d) d.2 ≤
      effBucketCap n_max)

/-- Parameter-free precondition for `unlinkIfIndexedGenProg`. -/
@[expose]
def UnlinkIfIndexedGenPre (w : ℕ) :
    (DictParams × ((ℕ × ℕ) × ℕ)) × ℕ → Memory.State → Prop
  | ((dp, arg), j_del), s =>
    DictEnvGen w dp (dictArgBase arg) ∧
    UnlinkIfIndexedPre (dpU dp) (dpV dp) (dpW dp) (dpNMax dp) (dpHSpace dp) w (arg, j_del) s

@[simp]
theorem unlinkIfIndexedGenPre_mk (U V w₀ n_max h_space w : ℕ)
    (d1 : (ℕ × ℕ) × ℕ) (d2 : ℕ) (s : Memory.State) :
    UnlinkIfIndexedGenPre w ((mkDictParams U V w₀ n_max h_space, d1), d2) s ↔
      UnlinkIfIndexedPre U V w₀ n_max h_space w (d1, d2) s :=
  ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem realizes_unlinkIfIndexedGen :
    Realizes .exact unlinkIfIndexedGenProg
      (WordEncoding.encode (α := (DictParams × ((ℕ × ℕ) × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      UnlinkIfIndexedGenPre
      (fun _ _ => 0) := by
  realizeDictWith [unlinkIfIndexedGenPre_mk, UnlinkIfIndexedPre, unlinkIfIndexedGenProg_mk,
    lmUnlinkGenPre_mk, lmUnlinkGenProg_mk]
    using [realizes_lmUnlinkGen] cases ⟨⟨dp, ⟨base, b⟩, m⟩, d2⟩ from h.1
  · have hj_cap : d2 < effBucketCap n_max := by omega
    exact ⟨h.1, h.2.1, h.2.2.1, hj_cap, (h.2.2.2 hj_cap).1, (h.2.2.2 hj_cap).2⟩

/-- Pure state effect and `AllChainsValid` preservation of `unlinkIfIndexedProg`. -/
theorem unlinkIfIndexedProg_allChainsValid {U V w n_max h_space base b m j_del : ℕ}
    {L : ℕ → ℕ → List ℕ} {s : Memory.State}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max)
    (hj_n : j_del < n_max)
    (hvalid : AllChainsValid n_max (lmAt base U V w n_max h_space s.mem) L)
    (hmem_if : j_del < effBucketCap n_max → j_del ∈ L b m) :
    let d := (((base, b), m), j_del)
    let s' := (Memory.spec 0).clientState s (unlinkIfIndexedProg U V w n_max h_space d)
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offLM U V w n_max h_space ≤ a ∧ a < base + offGM U V w n_max h_space) →
      s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem = gmAt base U V w n_max h_space s.mem ∧
    ∃ L' : ℕ → ℕ → List ℕ,
      AllChainsValid n_max (lmAt base U V w n_max h_space s'.mem) L' ∧
      (∀ b' < numBuckets n_max, ∀ m' < numMicroPerBucket n_max, ∀ j,
        j ∈ L' b' m' ↔ j ∈ L b' m' ∧ ¬(b' = b ∧ j = j_del)) := by
  simp only [unlinkIfIndexedProg, unlinkIfIndexedGenProg, p_minCap_mk, lmUnlinkGenProg_mk,
    pure_bind]
  split_ifs with hj_min
  · have hj_cap : j_del < effBucketCap n_max := (lt_min_iff.mp hj_min).2
    have hmem := hmem_if hj_cap
    rcases lmUnlinkProg_effect hw hb hm hj_cap ((hvalid.1 b hb m hm).prev_le_cap hmem)
      ((hvalid.1 b hb m hm).next_le_cap hmem) with ⟨hf, ho, hq, hv, hg, -⟩
    exact ⟨hf, ho, hq, hv, hg, _, lmUnlinkProg_allChainsValid hw hb hm hvalid hmem⟩
  · have hj_not_cap : ¬j_del < effBucketCap n_max := fun hc => hj_min (lt_min hj_n hc)
    exact ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, L, hvalid, fun b' hb' m' hm' j => by
      grind [(hvalid.1 b' hb' m' hm').lt_cap_of_mem]⟩

/-- Parameter-free `Memory.Prog` reader returning `totalSlots n_max gm` at `base = d.2`. -/
@[expose]
def readTotalSlotsGenProg (d : DictParams × ℕ) : Memory.Prog ℕ :=
  if dpBucketBits d.1 = 0 then do
    let i0 ← pure 0
    readGMGenProg (d.1, (d.2, i0))
  else do
    let i0 ← pure 0
    let i1 ← pure 1
    let n_slabs ← readGMGenProg (d.1, (d.2, i0))
    let n_tails ← readGMGenProg (d.1, (d.2, i1))
    pure (n_slabs * dpSlabSize d.1 + n_tails)

/-- `Memory.Prog` reader returning `totalSlots n_max gm` at `base`. -/
@[expose]
def readTotalSlotsProg (U V w n_max h_space : ℕ) (base : ℕ) : Memory.Prog ℕ :=
  readTotalSlotsGenProg (mkDictParams U V w n_max h_space, base)

@[simp]
theorem readTotalSlotsGenProg_mk (U V w n_max h_space base : ℕ) :
    readTotalSlotsGenProg (mkDictParams U V w n_max h_space, base) =
      readTotalSlotsProg U V w n_max h_space base := rfl

theorem clientState_readTotalSlotsProg (U V w n_max h_space : ℕ) (base : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readTotalSlotsProg U V w n_max h_space base) = s := by
  simp only [readTotalSlotsProg, readTotalSlotsGenProg, ite_bucketBits_mk, readGMGenProg_mk,
    p_slabSize_mk]
  split_ifs <;> rfl

theorem memoryCost_readTotalSlotsProg_le (U V w n_max h_space : ℕ) (base : ℕ) (s : Memory.State) :
    memoryCost (readTotalSlotsProg U V w n_max h_space base) s ≤ 4 := by
  simp only [readTotalSlotsProg, readTotalSlotsGenProg, ite_bucketBits_mk, readGMGenProg_mk,
    p_slabSize_mk]
  prog_cost [memoryCost_readGMProg]

theorem clientResult_readTotalSlotsProg (U V w n_max h_space : ℕ) (base : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (readTotalSlotsProg U V w n_max h_space base) =
      totalSlots n_max (gmAt base U V w n_max h_space s.mem) := by
  simp only [readTotalSlotsProg, totalSlots, readTotalSlotsGenProg, readGMGenProg_mk,
    ite_bucketBits_mk, p_slabSize_mk, pure_bind]
  split_ifs
  · exact clientResult_readGMProg s (by wram_omega)
  · simp only [StateTransitionSpec.clientResult_bind, clientState_readGMProg,
      clientResult_readGMProg s (by wram_omega : 0 < globalMetaLen n_max),
      clientResult_readGMProg s (by wram_omega : 1 < globalMetaLen n_max),
      StateTransitionSpec.clientResult_pure]

theorem realizes_readTotalSlotsGen :
    Realizes .exact readTotalSlotsGenProg
      (WordEncoding.encode (α := DictParams × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w d s => DictEnvGen w d.1 d.2 ∧
        SlotStoreInv (dpNMax d.1)
          (gmAt d.2 (dpU d.1) (dpV d.1) (dpW d.1) (dpNMax d.1) (dpHSpace d.1) s.mem))
      (fun _ _ => 0) := by
  realizeDict using [realizes_readGMGen]
  all_goals try first | exact h.1 | exact fits_const_of_dictEnv h.1 (by decide) | wram_omega
  rw [clientState_readGMProg, clientResult_readGMProg s (by wram_omega),
    clientResult_readGMProg s (by wram_omega)]
  exact fits_of_le_max_n_one h.1
    ((h.2.multi_total_le (Nat.pos_of_ne_zero hc)).trans (le_max_left _ _))

/-- Parameter-free `Memory.Prog` helper copying `(quotAt, valAt)` from the last logical slot
`gmLastSlotOfProg ((dpToGmParams dp, base), b)` of bucket `b = dictWriteIdx d`
(`base = dictWriteBase d`) into `phys_del = dictWriteVal d`. -/
@[expose]
def copyLastPayloadGenProg (d : DictParams × ((ℕ × ℕ) × ℕ)) : Memory.Prog Unit := do
  let base := dictWriteBase d
  let b := dictWriteIdx d
  let phys_del := dictWriteVal d
  let phys_last ← gmLastSlotOfProg ((dpToGmParams d.1, base), b)
  let q_last ← readQuotGenProg (d.1, (base, phys_last))
  let v_last ← readValGenProg (d.1, (base, phys_last))
  writeQuotGenProg (d.1, ((base, phys_del), q_last))
  writeValGenProg (d.1, ((base, phys_del), v_last))

/-- `Memory.Prog` helper copying `(quotAt, valAt)` from the last logical slot
`gmLastSlotOfProg` of bucket `b = dictArgIdx d` (`base = dictArgBase d`) into
`phys_del = d.2`. -/
@[expose]
def copyLastPayloadProg (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit :=
  copyLastPayloadGenProg (mkDictParams U V w n_max h_space, d)

@[simp]
theorem copyLastPayloadGenProg_mk (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) :
    copyLastPayloadGenProg (mkDictParams U V w n_max h_space, d) =
      copyLastPayloadProg U V w n_max h_space d := rfl

theorem memoryCost_copyLastPayloadProg_le (U V w n_max h_space : ℕ)
    (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (copyLastPayloadProg U V w n_max h_space d) s ≤ 20 := by
  simp only [copyLastPayloadProg, copyLastPayloadGenProg, succinct_param_simps,
    readQuotGenProg_mk, readValGenProg_mk, writeQuotGenProg_mk, writeValGenProg_mk]
  have := memoryCost_gmLastSlotOfProg_le
    ((mkGmParams w n_max (offGM U V w n_max h_space), d.1.1), d.1.2) s
  prog_cost [memoryCost_readQuotProg, memoryCost_readValProg,
    memoryCost_writeQuotProg, memoryCost_writeValProg]

/-- Precondition for `copyLastPayloadProg` in `Realizes`. -/
@[expose]
def CopyLastPayloadPre (U V w₀ n_max h_space w : ℕ)
    (d : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  DictEnvGen w (mkDictParams U V w₀ n_max h_space) (dictArgBase d) ∧
  SlotStoreInv n_max (gmAt (dictArgBase d) U V w₀ n_max h_space s.mem) ∧
  dictArgIdx d < numBuckets n_max ∧
  1 ≤ bCount n_max (gmAt (dictArgBase d) U V w₀ n_max h_space s.mem) (dictArgIdx d) ∧
  d.2 < n_max

/-- Parameter-free precondition for `copyLastPayloadGenProg`. -/
@[expose]
def CopyLastPayloadGenPre (w : ℕ)
    (d : DictParams × ((ℕ × ℕ) × ℕ)) (s : Memory.State) : Prop :=
  DictEnvGen w d.1 (dictWriteBase d) ∧
  CopyLastPayloadPre (dpU d.1) (dpV d.1) (dpW d.1) (dpNMax d.1) (dpHSpace d.1) w d.2 s

@[simp]
theorem copyLastPayloadGenPre_mk (U V w₀ n_max h_space w : ℕ)
    (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    CopyLastPayloadGenPre w (mkDictParams U V w₀ n_max h_space, d) s ↔
      CopyLastPayloadPre U V w₀ n_max h_space w d s :=
  ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem realizes_copyLastPayloadGen :
    Realizes .exact copyLastPayloadGenProg
      (WordEncoding.encode (α := DictParams × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := Unit))
      CopyLastPayloadGenPre
      (fun _ _ => 0) := by
  realizeDictWith [copyLastPayloadGenPre_mk, CopyLastPayloadPre] using
    [realizesBounded_gmLastSlotOf.toRealizes, realizes_readQuotGen, realizes_readValGen,
      realizes_writeQuotGen, realizes_writeValGen]
  all_goals obtain ⟨hdict, hinv, hb, hbc, hdel⟩ := h
  all_goals try first | exact hdict.toGmEnv | assumption
  rw [clientResult_gmLastSlotOfProg s hinv hb hbc]
  exact (slotOf_lt_and_injective hinv).1 d.1.2 hb _ (Nat.sub_lt hbc Nat.one_pos)

/-- Pure state effect of `copyLastPayloadProg`. -/
theorem copyLastPayloadProg_effect {U V w n_max h_space base b phys_del : ℕ}
    (hw : 0 < w) {s : Memory.State}
    (hinv : SlotStoreInv n_max (gmAt base U V w n_max h_space s.mem))
    (hb : b < numBuckets n_max)
    (hbc : 1 ≤ bCount n_max (gmAt base U V w n_max h_space s.mem) b)
    (hphys_del : phys_del < n_max) :
    let gm := gmAt base U V w n_max h_space s.mem
    let phys_last := slotOf n_max gm b (bCount n_max gm b - 1)
    let q_last := quotAt base U w n_max h_space s.mem phys_last
    let v_last := valAt base U V w n_max h_space s.mem phys_last
    let s' := (Memory.spec 0).clientState s
      (copyLastPayloadProg U V w n_max h_space ((base, b), phys_del))
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offQuot h_space ≤ a ∧ a < base + totalSpace U V w n_max h_space) →
      s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem =
      Function.update (quotAt base U w n_max h_space s.mem) phys_del q_last ∧
    valAt base U V w n_max h_space s'.mem =
      Function.update (valAt base U V w n_max h_space s.mem) phys_del v_last ∧
    lmAt base U V w n_max h_space s'.mem = lmAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem = gmAt base U V w n_max h_space s.mem := by
  have hphys_last := (slotOf_lt_and_injective hinv).1 b hb _ (Nat.sub_lt hbc Nat.one_pos)
  simp only [copyLastPayloadProg, copyLastPayloadGenProg, succinct_param_simps,
    readQuotGenProg_mk, readValGenProg_mk, writeQuotGenProg_mk, writeValGenProg_mk,
    StateTransitionSpec.clientState_bind, clientState_gmLastSlotOfProg,
    clientResult_gmLastSlotOfProg s hinv hb hbc, gmSliceAt_dict_eq,
    clientState_readQuotProg, clientResult_readQuotProg s hphys_last,
    clientState_readValProg, clientResult_readValProg s hphys_last]
  rcases writeQuotProg_effect (V := V) hw hphys_del (quotAt_lt ..) s
    with ⟨hf₁, ho₁, hq₁, hv₁, hl₁, hg₁⟩
  rcases writeValProg_effect (U := U) hw hphys_del (valAt_lt ..) _
    with ⟨hf₂, ho₂, hq₂, hv₂, hl₂, hg₂⟩
  exact ⟨hf₂.trans hf₁,
    fun a ha => (ho₂ a (by wram_omega [ha])).trans (ho₁ a (by wram_omega [ha])),
    hq₂.trans hq₁, hv₂.trans (congrArg (Function.update · phys_del _) hv₁),
    hl₂.trans hl₁, hg₂.trans hg₁⟩

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
