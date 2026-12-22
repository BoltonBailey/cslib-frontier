/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochAccessProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.CheckSlot
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Clear
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Delete
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Insert
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Lookup

/-!
# Large-Epoch Buffer-Trie Operations (`LargeEpochBufOpsProg`)

Intermediate Word-RAM realization building block toward `#5356`
([BenderFarachColtonKuszmaulKuszmaul2024], Sections 4–6) built on `LargeEpochAccessProg`.
Wraps the `pBase`-addressed `BufRt` operations (`fastBufInitEmptyProg`, `fastBufLookupProg`,
`fastBufInsertProg`, `fastBufDeleteProg`, `fastBufCheckSlotProg`, and `fastBufClearStepsProg`)
with named `word_enc_structure` inputs/outputs, `Memory.FramedTriple` specs preserving
`FastLayoutReady`, and parameter-free `RealizesBounded .exact` certificates (`¬ReadsWidth`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastBufKeyArgs`,
  `FastBufLookupResult`, `FastBufInsertArgs`, `FastBufCheckSlotArgs`: word-encoded argument and
  result records for the `pBase`-addressed buffer-trie operations.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufInitEmptyProg`: `O(1)`
  zeroed-region buffer-trie header initializer (`cost ≤ 12`, `S = (fl.trieL.toBufRt role).hdrSet`;
  no-op for `role ≥ 2`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufLookupProg`,
  `FastBufReadPre`: read-only buffer-trie lookup via `pBase` (`S = ∅`; returns miss `⟨0, 0, 0⟩` for
  `role ≥ 2`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufInsertProg`,
  `FastBufInsertPre`, `FastBufUpdatePre`: buffer-trie insertion/upsert via `pBase`
  (`FastBufInsertPre` permits fresh or already-allocated keys with `tr.itemAlloc < qEpochWhp fl.N`;
  `FastBufUpdatePre` covers active-key overwrites `mapFn args.rKey ≠ none` even at
  `tr.itemAlloc = qEpochWhp fl.N`; `S = (fl.trieL.toBufRt role).ownedSet`; no-op for `role ≥ 2`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufDeleteProg`: lazy
  buffer-trie deletion via `pBase` (`S = (fl.trieL.toBufRt role).metaSet`; no-op for `role ≥ 2`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufCheckSlotProg`,
  `FastBufCheckSlotPre`: `O(1)` read-only item-slot activity check via `pBase` (`S = ∅`; returns
  miss `⟨0, 0, 0⟩` for `role ≥ 2`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufClearStepsProg`,
  `FastBufClearPre`: bounded incremental clear (`4 * (cTabWhp fl.c + 2)` steps) via `pBase`
  (no-op for `role ≥ 2`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufInitEmptyProg_framedTriple`,
  `fastBufInitEmptyProg_writes_framedTriple`, `realizesBounded_fastBufInitEmpty`: zeroed-region
  and raw two-write `Memory.FramedTriple` and `RealizesBounded .exact` certificates for
  `fastBufInitEmptyProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufLookupProg_framedTriple`,
  `realizesBounded_fastBufLookup`: `Memory.FramedTriple` (`S = ∅`) and
  `RealizesBounded .exact` certificates for `fastBufLookupProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufInsertProg_framedTriple`,
  `fastBufInsertProg_active_framedTriple`, `realizesBounded_fastBufInsert`,
  `realizesBounded_fastBufInsert_update`: `Memory.FramedTriple` and `RealizesBounded .exact`
  certificates for `fastBufInsertProg` (both item-slack and active-key overwrite modes).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufDeleteProg_framedTriple`,
  `realizesBounded_fastBufDelete`: `Memory.FramedTriple` and `RealizesBounded .exact`
  certificates for `fastBufDeleteProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufCheckSlotProg_framedTriple`,
  `realizesBounded_fastBufCheckSlot`: `Memory.FramedTriple` (`S = ∅`) and
  `RealizesBounded .exact` certificates for `fastBufCheckSlotProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufClearStepsProg_framedTriple`,
  `realizesBounded_fastBufClearSteps`: `Memory.FramedTriple` and `RealizesBounded .exact`
  certificates for `fastBufClearStepsProg`.

## Implementation notes

The unguarded lower lookup helper `fastBufLookupRawProg` (with `fastBufLookupRawProg_framedTriple`
and `realizesBounded_fastBufLookupRaw`, mapping every nonzero `role` to trie `1` via
`loadTrieRtProg`) factors the `loadTrieRtProg → bufLookupRtProg` stage shared between
`fastBufLookupProg` (which adds the `role ≥ 2` miss guard) and downstream tier lookup
`fastCheckTrieRoleProg` in `LargeEpochTierProg`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

/-! ## Section 1: Argument / Result Records and Shared `BufRt` Helpers -/

/-- Three-word arguments `(pBase, role, rKey)` for `fastBufLookupProg` and
`fastBufDeleteProg`. -/
structure FastBufKeyArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Buffer-trie role index (`0` or `1`). -/
  role : ℕ
  /-- Reduced fingerprint key `rKey < 2 ^ (cTabWhp fl.c * bCharWhp fl.N)`. -/
  rKey : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `FastBufKeyArgs`. -/
word_enc_structure encFastBufKeyArgs : FastBufKeyArgs where
  pBase : wordWords, role : wordWords, rKey : wordWords

instance : WordEncoding FastBufKeyArgs := ⟨3, encFastBufKeyArgs⟩

/-- Three-word result `(hit, b, loc)` returned by `fastBufLookupProg` and
`fastBufCheckSlotProg`. -/
structure FastBufLookupResult where
  /-- Hit flag (`1` when active entry found, `0` otherwise). -/
  hit : ℕ
  /-- Stored bucket index `b` (`0` when `hit = 0`). -/
  b : ℕ
  /-- Stored bucket-local slot index `loc` (`0` when `hit = 0`). -/
  loc : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `FastBufLookupResult`. -/
word_enc_structure encFastBufLookupResult : FastBufLookupResult where
  hit : wordWords, b : wordWords, loc : wordWords

instance : WordEncoding FastBufLookupResult := ⟨3, encFastBufLookupResult⟩

/-- Five-word arguments `(pBase, role, rKey, b, loc)` for `fastBufInsertProg`. -/
structure FastBufInsertArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Buffer-trie role index (`0` or `1`). -/
  role : ℕ
  /-- Reduced fingerprint key `rKey < 2 ^ (cTabWhp fl.c * bCharWhp fl.N)`. -/
  rKey : ℕ
  /-- Bucket index `b < 2 ^ globalPtrBits fl.N`. -/
  b : ℕ
  /-- Bucket-local slot index `loc < 2 ^ globalPtrBits fl.N`. -/
  loc : ℕ
  deriving DecidableEq

/-- Faithful 5-word register encoding of `FastBufInsertArgs`. -/
word_enc_structure encFastBufInsertArgs : FastBufInsertArgs where
  pBase : wordWords, role : wordWords, rKey : wordWords, b : wordWords, loc : wordWords

instance : WordEncoding FastBufInsertArgs := ⟨5, encFastBufInsertArgs⟩

/-- Three-word arguments `(pBase, role, id)` for `fastBufCheckSlotProg`. -/
structure FastBufCheckSlotArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Buffer-trie role index (`0` or `1`). -/
  role : ℕ
  /-- Item-log slot index `id`. -/
  id : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `FastBufCheckSlotArgs`. -/
word_enc_structure encFastBufCheckSlotArgs : FastBufCheckSlotArgs where
  pBase : wordWords, role : wordWords, id : wordWords

instance : WordEncoding FastBufCheckSlotArgs := ⟨3, encFastBufCheckSlotArgs⟩

private theorem fast_trie_read_res {fl : FastEpochLayout} {w role c₂ cOut : ℕ}
    {s₀ : Memory.State} (hr : FastLayoutReady w fl s₀)
    (k : BufRt → Memory.Prog (ℕ × (ℕ × ℕ))) (opt : Option (ℕ × ℕ))
    (hk : Memory.FramedTriple w s₀ (k (fl.trieL.toBufRt role)) c₂ ∅ fun r t =>
      t = s₀ ∧ r = match opt with | none => (0, (0, 0)) | some (b, loc) => (1, (b, loc)))
    (hc : 10 + c₂ ≤ cOut) :
    Memory.FramedTriple w s₀ (do
      let rt ← loadTrieRtProg (fl.pBase, role)
      let (hit', (b', loc')) ← k rt
      pure (⟨hit', b', loc'⟩ : FastBufLookupResult)) cOut ∅ fun r t =>
        t = s₀ ∧ r = opt.elim ⟨0, 0, 0⟩ fun p => ⟨1, p.1, p.2⟩ := by
  have hl := loadTrieRtProg_framedTriple (role := role) hr
  refine Memory.Triple.mono
    (Memory.FramedTriple.bind_same (c₂ := c₂) (hl.mono le_rfl fun _ _ ⟨hrt, ht⟩ => ?_))
    hc fun _ _ h => h
  rw [hrt, ht]
  refine Memory.FramedTriple.bind_same (c₂ := 0) (hk.mono le_rfl fun res _ ⟨ht', hres⟩ => ?_)
  subst ht' hres
  rcases opt with _ | ⟨b, loc⟩
  · exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-! ## Section 2: `BufTrie` Initialization, Lookup, Insertion, Deletion, Slot Check, and Clear -/

/-- Initialize buffer-trie `role < 2` on a zeroed region via `pBase` (`cost ≤ 12`,
`S = (fl.trieL.toBufRt role).hdrSet`, `¬ReadsWidth`). Leaves memory unchanged for `role ≥ 2`. -/
def fastBufInitEmptyProg : ℕ × ℕ → Memory.Prog Unit
  | (pBase, role) =>
    if role < 2 then do
      let rt ← loadTrieRtProg (pBase, role)
      bufInitEmptyRtProg rt
    else
      pure ()

/-- Zero-free raw `Memory.FramedTriple` for `fastBufInitEmptyProg` (`cost ≤ 12`,
`S = (fl.trieL.toBufRt role).hdrSet`), writing `nodeAlloc := 1` and `itemAlloc := 0` without
requiring zeroed child or metadata regions. -/
theorem fastBufInitEmptyProg_writes_framedTriple {fl : FastEpochLayout} {w role : ℕ}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hrole : role < 2) :
    Memory.FramedTriple w s₀ (fastBufInitEmptyProg (fl.pBase, role)) 12
      (fl.trieL.toBufRt role).hdrSet fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        t.mem = Function.update (Function.update s₀.mem
            ((fl.trieL.toBufRt role).base + (fl.trieL.toBufRt role).hdrNA) 1)
          ((fl.trieL.toBufRt role).base + (fl.trieL.toBufRt role).hdrIA) 0 := by
  have hv := hr.1
  have hbi := (bufInitEmptyRtProg_writes_framedTriple
    (hv.trie_valid_w role) (trie_inFrontier hv role)).wellFormed hwf
  have hbi' : Memory.FramedTriple w s₀ (bufInitEmptyRtProg (fl.trieL.toBufRt role)) 2
      (fl.trieL.toBufRt role).hdrSet fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        t.mem = Function.update (Function.update s₀.mem
            ((fl.trieL.toBufRt role).base + (fl.trieL.toBufRt role).hdrNA) 1)
          ((fl.trieL.toBufRt role).base + (fl.trieL.toBufRt role).hdrIA) 0 :=
    Memory.Triple.mono hbi le_rfl fun _ _ ⟨hm, ⟨ft, hmem⟩, hwt⟩ => ⟨hm, hwt, ft, hmem⟩
  unfold fastBufInitEmptyProg
  dsimp only
  rw [ite_eq_left hrole]
  exact fast_load_call_ready hr (loadTrieRtProg_framedTriple (role := role) hr)
    bufInitEmptyRtProg hbi' fun a ha => fl.trie_owns role a (Or.inl (Or.inl (Or.inl ha)))

/-- `Memory.FramedTriple` for `fastBufInitEmptyProg` (`cost ≤ 12`,
`S = (fl.trieL.toBufRt role).hdrSet`). -/
theorem fastBufInitEmptyProg_framedTriple {fl : FastEpochLayout} {w role : ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀) (hrole : role < 2)
    (hzeroC : ∀ a ∈ (fl.trieL.toBufRt role).childSet, s₀.mem a = 0)
    (hzeroM : ∀ a ∈ (fl.trieL.toBufRt role).metaSet, s₀.mem a = 0) :
    Memory.FramedTriple w s₀ (fastBufInitEmptyProg (fl.pBase, role)) 12
      (fl.trieL.toBufRt role).hdrSet fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        t.mem = Function.update (Function.update s₀.mem
            ((fl.trieL.toBufRt role).base + (fl.trieL.toBufRt role).hdrNA) 1)
          ((fl.trieL.toBufRt role).base + (fl.trieL.toBufRt role).hdrIA) 0 ∧
        (fl.trieL.toBufRt role).MemRep emptyBufTrie t.mem := by
  have hv := hr.1
  obtain ⟨_, hmem', hrep⟩ := (bufInitEmptyRtProg_framedTriple
    (hv.trie_valid_w role) (trie_inFrontier hv role) hzeroC hzeroM).post
  exact (fastBufInitEmptyProg_writes_framedTriple hwf hr hrole).mono le_rfl
    fun _ t ⟨hwf', hfr', hr', hmem⟩ => ⟨hwf', hfr', hr', hmem, (hmem.trans hmem'.symm) ▸ hrep⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBufInitEmptyProg`. -/
theorem realizesBounded_fastBufInitEmpty :
    RealizesBounded .exact fastBufInitEmptyProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := Unit)) (fun w (pBase, _) s => FastProgPre w pBase s)
      (fun _ _ => 0) := by
  have hlt := realizesBounded_loadTrieRt
  have hbi := realizesBounded_bufInitEmptyRt
  realize
  all_goals
    rcases d with ⟨pBase, role⟩
    obtain ⟨fl, rfl, hr⟩ := h
    have hv := hr.1
    have htv := hv.trie_valid_w role
    have h2_fit : Fits w 2 := hv.fits_of_lt_2048 (by decide)
    obtain ⟨hl_res, hl_st⟩ :=
      client_of_load_framedTriple (loadTrieRtProg_framedTriple (role := role) hr)
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hl_res hl_st
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      hl_res, hl_st] at *
    first
    | exact h2_fit
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨Nat.one_le_of_lt hv.w_ge_eleven, htv.fits_hdrNA, htv.fits_hdrIA⟩

/-- Shared Word-RAM safety precondition for `fastBufLookupProg` and `fastBufDeleteProg`. -/
@[expose] def FastBufReadPre (w : ℕ) (args : FastBufKeyArgs) (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (tr : BufTrie) (mapFn : ℕ → Option (ℕ × ℕ)),
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧
    (fl.trieL.toBufRt args.role).MemRep tr s.mem ∧
    ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn

/-- Unguarded lower read-only buffer-trie lookup via `pBase` (`cost ≤ 2 * cTabWhp fl.c + 18`,
`S = ∅`, `¬ReadsWidth`), mapping nonzero `role` to trie `1`. -/
def fastBufLookupRawProg (args : FastBufKeyArgs) : Memory.Prog FastBufLookupResult := do
  let rt ← loadTrieRtProg (args.pBase, args.role)
  let (hit, (b, loc)) ← bufLookupRtProg (rt, args.rKey)
  pure (⟨hit, b, loc⟩ : FastBufLookupResult)

/-- Read-only `Memory.FramedTriple` for `fastBufLookupRawProg` (`cost ≤ 2 * cTabWhp fl.c + 18`,
`S = ∅`). -/
theorem fastBufLookupRawProg_framedTriple {fl : FastEpochLayout} {w : ℕ} {args : FastBufKeyArgs}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s₀ : Memory.State}
    (hr : FastLayoutReady w fl s₀) (hp : args.pBase = fl.pBase)
    (hrep : (fl.trieL.toBufRt args.role).MemRep tr s₀.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn) :
    Memory.FramedTriple w s₀ (fastBufLookupRawProg args) (2 * cTabWhp fl.c + 18) ∅ fun r t =>
      t = s₀ ∧ r = (bufLookup (cTabWhp fl.c) (bCharWhp fl.N) tr args.rKey).elim ⟨0, 0, 0⟩
        fun p => ⟨1, p.1, p.2⟩ := by
  have hv := hr.1
  have hlu := bufLookupRtProg_framedTriple (rKey := args.rKey) (hv.trie_valid_w args.role)
    (trie_inFrontier hv args.role) hrep hvb
  unfold fastBufLookupRawProg
  rw [hp]
  exact fast_trie_read_res (role := args.role)
    (opt := bufLookup (cTabWhp fl.c) (bCharWhp fl.N) tr args.rKey)
    (cOut := 2 * cTabWhp fl.c + 18) hr (fun rt => bufLookupRtProg (rt, args.rKey)) hlu
    (by
      change 10 + (2 * cTabWhp fl.c + 8) ≤ 2 * cTabWhp fl.c + 18
      omega)

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBufLookupRawProg`. -/
theorem realizesBounded_fastBufLookupRaw :
    RealizesBounded .exact fastBufLookupRawProg (WordEncoding.encode (α := FastBufKeyArgs))
      (WordEncoding.encode (α := FastBufLookupResult)) FastBufReadPre (fun _ _ => 0) := by
  have hlt := realizesBounded_loadTrieRt
  have hbl := realizesBounded_bufLookupRt
  realize
  all_goals
    rcases d with ⟨pBase, role, rKey⟩
    obtain ⟨fl, tr, mapFn, rfl, hr, hrep, hvb⟩ := h
    have hv := hr.1
    obtain ⟨hl_res, hl_st⟩ :=
      client_of_load_framedTriple (loadTrieRtProg_framedTriple (role := role) hr)
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hl_res hl_st
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      hl_res, hl_st] at *
    first
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨hv.trie_valid_w role, tr, mapFn, hrep, hvb⟩

/-- Read-only buffer-trie lookup on role `role < 2` via `pBase` (`cost ≤ 2 * cTabWhp fl.c + 18`,
`S = ∅`, `¬ReadsWidth`). Returns miss `⟨0, 0, 0⟩` and leaves memory unchanged for `role ≥ 2`. -/
def fastBufLookupProg : FastBufKeyArgs → Memory.Prog FastBufLookupResult
  | args =>
    if args.role < 2 then
      fastBufLookupRawProg args
    else
      pure ⟨0, 0, 0⟩

/-- Read-only `Memory.FramedTriple` for `fastBufLookupProg` (`cost ≤ 2 * cTabWhp fl.c + 18`,
`S = ∅`). -/
theorem fastBufLookupProg_framedTriple {fl : FastEpochLayout} {w : ℕ} {args : FastBufKeyArgs}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s₀ : Memory.State}
    (hr : FastLayoutReady w fl s₀) (hp : args.pBase = fl.pBase) (hrole : args.role < 2)
    (hrep : (fl.trieL.toBufRt args.role).MemRep tr s₀.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn) :
    Memory.FramedTriple w s₀ (fastBufLookupProg args) (2 * cTabWhp fl.c + 18) ∅ fun r t =>
      t = s₀ ∧ r = (bufLookup (cTabWhp fl.c) (bCharWhp fl.N) tr args.rKey).elim ⟨0, 0, 0⟩
        fun p => ⟨1, p.1, p.2⟩ := by
  unfold fastBufLookupProg
  dsimp only
  rw [ite_eq_left hrole]
  exact fastBufLookupRawProg_framedTriple hr hp hrep hvb

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBufLookupProg`. -/
theorem realizesBounded_fastBufLookup :
    RealizesBounded .exact fastBufLookupProg (WordEncoding.encode (α := FastBufKeyArgs))
      (WordEncoding.encode (α := FastBufLookupResult)) FastBufReadPre (fun _ _ => 0) := by
  have hraw := realizesBounded_fastBufLookupRaw
  realize
  all_goals
    rcases d with ⟨pBase, role, rKey⟩
    obtain ⟨fl, tr, mapFn, rfl, hr, hrep, hvb⟩ := h
    first
    | exact hr.1.fits_of_lt_2048 (by decide)
    | exact ⟨fl, tr, mapFn, rfl, hr, hrep, hvb⟩

/-- Buffer-trie insertion/upsert on `role < 2` via `pBase` (`cost ≤ 20 * cTabWhp fl.c + 34`,
`S = (fl.trieL.toBufRt role).ownedSet`, `¬ReadsWidth`). Permits both fresh and already-allocated
keys (`bufInsert` overwrites or reactivates that slot) and leaves memory unchanged for
`role ≥ 2`. -/
def fastBufInsertProg : FastBufInsertArgs → Memory.Prog Unit
  | args =>
    if args.role < 2 then do
      let rt ← loadTrieRtProg (args.pBase, args.role)
      bufInsertRtProg ((rt, args.rKey), (args.b, args.loc))
    else
      pure ()

/-- Word-RAM safety precondition for `fastBufInsertProg`. Permits both fresh and
already-allocated keys (`bufInsert` overwrites or reactivates that slot), while still requiring
node slack (`tr.nodeAlloc + cTabWhp fl.c ≤ maxTrieNodesWhp fl.c fl.N`) and item-log slack
(`tr.itemAlloc < qEpochWhp fl.N`) in both cases. -/
@[expose] def FastBufInsertPre (w : ℕ) (args : FastBufInsertArgs) (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (tr : BufTrie) (mapFn : ℕ → Option (ℕ × ℕ)),
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧
    (fl.trieL.toBufRt args.role).MemRep tr s.mem ∧
    ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn ∧
    tr.nodeAlloc + cTabWhp fl.c ≤ maxTrieNodesWhp fl.c fl.N ∧
    tr.itemAlloc < qEpochWhp fl.N

/-- Overwrite-safe Word-RAM precondition for `fastBufInsertProg` when `mapFn args.rKey ≠ none`
(valid even at `tr.itemAlloc = qEpochWhp fl.N`). -/
@[expose] def FastBufUpdatePre (w : ℕ) (args : FastBufInsertArgs) (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (tr : BufTrie) (mapFn : ℕ → Option (ℕ × ℕ)),
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧
    (fl.trieL.toBufRt args.role).MemRep tr s.mem ∧
    ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn ∧
    tr.nodeAlloc + cTabWhp fl.c ≤ maxTrieNodesWhp fl.c fl.N ∧
    mapFn args.rKey ≠ none

private theorem fastBufInsertProg_framedTriple_of {fl : FastEpochLayout} {w : ℕ}
    {args : FastBufInsertArgs} {tr : BufTrie} {s₀ : Memory.State}
    (hr : FastLayoutReady w fl s₀) (hp : args.pBase = fl.pBase) (hrole : args.role < 2)
    (hbi : Memory.FramedTriple w s₀
      (bufInsertRtProg ((fl.trieL.toBufRt args.role, args.rKey), (args.b, args.loc)))
      (20 * (fl.trieL.toBufRt args.role).cTab + 24) (fl.trieL.toBufRt args.role).ownedSet
      fun _ t => t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        (fl.trieL.toBufRt args.role).MemRep
          (bufInsert (fl.trieL.toBufRt args.role).cTab (fl.trieL.toBufRt args.role).bChar
            tr args.rKey args.b args.loc) t.mem ∧
        (fl.trieL.toBufRt args.role).ItemsTailFrame s₀.mem t.mem) :
    Memory.FramedTriple w s₀ (fastBufInsertProg args) (20 * cTabWhp fl.c + 34)
      (fl.trieL.toBufRt args.role).ownedSet fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        (fl.trieL.toBufRt args.role).MemRep
          (bufInsert (cTabWhp fl.c) (bCharWhp fl.N) tr args.rKey args.b args.loc) t.mem ∧
        (fl.trieL.toBufRt args.role).ItemsTailFrame s₀.mem t.mem := by
  unfold fastBufInsertProg
  dsimp only
  rw [hp, ite_eq_left hrole]
  exact fast_load_call_ready hr (loadTrieRtProg_framedTriple (role := args.role) hr)
    (fun rt => bufInsertRtProg ((rt, args.rKey), (args.b, args.loc)))
    (hbi.mono le_rfl fun _ _ ⟨ft, hwt, hq⟩ => ⟨hwt, ft, hq⟩)
    (fun a ha => fl.trie_owns args.role a ha)
    (by
      dsimp only [EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout]
      omega)

/-- `Memory.FramedTriple` for `fastBufInsertProg` (`cost ≤ 20 * cTabWhp fl.c + 34`,
`S = (fl.trieL.toBufRt role).ownedSet`). Permits already-allocated keys (`bufInsert` overwrites
or reactivates that slot) while requiring node and item-log slack in all cases. -/
theorem fastBufInsertProg_framedTriple {fl : FastEpochLayout} {w : ℕ} {args : FastBufInsertArgs}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hp : args.pBase = fl.pBase) (hrole : args.role < 2)
    (hrep : (fl.trieL.toBufRt args.role).MemRep tr s₀.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn)
    (hna : tr.nodeAlloc + cTabWhp fl.c ≤ maxTrieNodesWhp fl.c fl.N)
    (hia : tr.itemAlloc < qEpochWhp fl.N)
    (hb : args.b < 2 ^ globalPtrBits fl.N) (hloc : args.loc < 2 ^ globalPtrBits fl.N) :
    Memory.FramedTriple w s₀ (fastBufInsertProg args) (20 * cTabWhp fl.c + 34)
      (fl.trieL.toBufRt args.role).ownedSet fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        (fl.trieL.toBufRt args.role).MemRep
          (bufInsert (cTabWhp fl.c) (bCharWhp fl.N) tr args.rKey args.b args.loc) t.mem ∧
        (fl.trieL.toBufRt args.role).ItemsTailFrame s₀.mem t.mem :=
  fastBufInsertProg_framedTriple_of hr hp hrole
    (bufInsertRtProg_framedTriple hwf (trie_inFrontier hr.1 args.role)
      (hr.1.trie_valid_w args.role) hrep hvb hna hia hb hloc (rKey := args.rKey))

/-- Overwrite-safe `Memory.FramedTriple` for `fastBufInsertProg` when `mapFn args.rKey ≠ none`
(valid even at `tr.itemAlloc = qEpochWhp fl.N`; `cost ≤ 20 * cTabWhp fl.c + 34`,
`S = (fl.trieL.toBufRt role).ownedSet`). -/
theorem fastBufInsertProg_active_framedTriple {fl : FastEpochLayout} {w : ℕ}
    {args : FastBufInsertArgs} {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hp : args.pBase = fl.pBase) (hrole : args.role < 2)
    (hrep : (fl.trieL.toBufRt args.role).MemRep tr s₀.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn)
    (hna : tr.nodeAlloc + cTabWhp fl.c ≤ maxTrieNodesWhp fl.c fl.N)
    (hact : mapFn args.rKey ≠ none)
    (hb : args.b < 2 ^ globalPtrBits fl.N) (hloc : args.loc < 2 ^ globalPtrBits fl.N) :
    Memory.FramedTriple w s₀ (fastBufInsertProg args) (20 * cTabWhp fl.c + 34)
      (fl.trieL.toBufRt args.role).ownedSet fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        (fl.trieL.toBufRt args.role).MemRep
          (bufInsert (cTabWhp fl.c) (bCharWhp fl.N) tr args.rKey args.b args.loc) t.mem ∧
        (fl.trieL.toBufRt args.role).ItemsTailFrame s₀.mem t.mem :=
  fastBufInsertProg_framedTriple_of hr hp hrole
    (bufInsertRtProg_update_framedTriple hwf (trie_inFrontier hr.1 args.role)
      (hr.1.trie_valid_w args.role) hrep hvb hna hact hb hloc (rKey := args.rKey))

private theorem realizesBounded_fastBufInsert_of
    (Pre : ℕ → FastBufInsertArgs → Memory.State → Prop)
    (RtPre : ℕ → (BufRt × ℕ) × (ℕ × ℕ) → Memory.State → Prop)
    (hbi : RealizesBounded .exact bufInsertRtProg
      (WordEncoding.encode (α := (BufRt × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit)) RtPre (fun _ _ => 0))
    (hpre : ∀ w args s, Pre w args s →
      ∃ fl : FastEpochLayout, fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧
        RtPre w ((fl.trieL.toBufRt args.role, args.rKey), (args.b, args.loc)) s) :
    RealizesBounded .exact fastBufInsertProg (WordEncoding.encode (α := FastBufInsertArgs))
      (WordEncoding.encode (α := Unit)) Pre (fun _ _ => 0) := by
  have hlt := realizesBounded_loadTrieRt
  realize
  all_goals
    rcases d with ⟨pBase, role, rKey, b, loc⟩
    obtain ⟨fl, rfl, hr, hrt⟩ := hpre w ⟨pBase, role, rKey, b, loc⟩ s h
    have hv := hr.1
    have h2_fit : Fits w 2 := hv.fits_of_lt_2048 (by decide)
    obtain ⟨hl_res, hl_st⟩ :=
      client_of_load_framedTriple (loadTrieRtProg_framedTriple (role := role) hr)
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hl_res hl_st
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      hl_res, hl_st] at *
    first
    | exact h2_fit
    | exact ⟨fl, rfl, hr⟩
    | exact hrt

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBufInsertProg`. -/
theorem realizesBounded_fastBufInsert :
    RealizesBounded .exact fastBufInsertProg (WordEncoding.encode (α := FastBufInsertArgs))
      (WordEncoding.encode (α := Unit)) FastBufInsertPre (fun _ _ => 0) :=
  realizesBounded_fastBufInsert_of FastBufInsertPre BufRtInsertPre realizesBounded_bufInsertRt
    fun _ _ _ ⟨fl, tr, mapFn, hp, hr, hrep, hvb, hna, hia⟩ =>
      ⟨fl, hp, hr, hr.1.trie_valid_w _, tr, mapFn, hrep, hvb, hna, hia⟩

/-- Overwrite-safe `RealizesBounded .exact` certificate for `fastBufInsertProg` when
`mapFn args.rKey ≠ none` (valid even at `tr.itemAlloc = qEpochWhp fl.N`). -/
theorem realizesBounded_fastBufInsert_update :
    RealizesBounded .exact fastBufInsertProg (WordEncoding.encode (α := FastBufInsertArgs))
      (WordEncoding.encode (α := Unit)) FastBufUpdatePre (fun _ _ => 0) :=
  realizesBounded_fastBufInsert_of FastBufUpdatePre BufRtInsertUpdatePre
    realizesBounded_bufInsertRt_update
    fun _ _ _ ⟨fl, tr, mapFn, hp, hr, hrep, hvb, hna, hact⟩ =>
      ⟨fl, hp, hr, hr.1.trie_valid_w _, tr, mapFn, hrep, hvb, hna, hact⟩

/-- Lazy buffer-trie deletion on `role < 2` via `pBase` (`cost ≤ 2 * cTabWhp fl.c + 18`,
`S = (fl.trieL.toBufRt role).metaSet`, `¬ReadsWidth`). Leaves memory unchanged for `role ≥ 2`. -/
def fastBufDeleteProg : FastBufKeyArgs → Memory.Prog Unit
  | args =>
    if args.role < 2 then do
      let rt ← loadTrieRtProg (args.pBase, args.role)
      bufDeleteRtProg (rt, args.rKey)
    else
      pure ()

/-- `Memory.FramedTriple` for `fastBufDeleteProg` (`cost ≤ 2 * cTabWhp fl.c + 18`,
`S = (fl.trieL.toBufRt role).metaSet`). -/
theorem fastBufDeleteProg_framedTriple {fl : FastEpochLayout} {w : ℕ} {args : FastBufKeyArgs}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hp : args.pBase = fl.pBase) (hrole : args.role < 2)
    (hrep : (fl.trieL.toBufRt args.role).MemRep tr s₀.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn) :
    Memory.FramedTriple w s₀ (fastBufDeleteProg args) (2 * cTabWhp fl.c + 18)
      (fl.trieL.toBufRt args.role).metaSet fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        (fl.trieL.toBufRt args.role).MemRep
          (bufDelete (cTabWhp fl.c) (bCharWhp fl.N) tr args.rKey) t.mem := by
  have hv := hr.1
  have hbd := bufDeleteRtProg_framedTriple hwf (trie_inFrontier hv args.role)
    (hv.trie_valid_w args.role) hrep hvb (rKey := args.rKey)
  unfold fastBufDeleteProg
  dsimp only
  rw [hp, ite_eq_left hrole]
  exact fast_load_call_ready hr (loadTrieRtProg_framedTriple (role := args.role) hr)
    (fun rt => bufDeleteRtProg (rt, args.rKey))
    (hbd.mono le_rfl fun _ _ ⟨ft, hwt, hq⟩ => ⟨hwt, ft, hq⟩)
    (fun a ha => fl.trie_owns args.role a (Or.inl (Or.inr ha)))
    (by
      dsimp only [EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout]
      omega)

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBufDeleteProg`. -/
theorem realizesBounded_fastBufDelete :
    RealizesBounded .exact fastBufDeleteProg (WordEncoding.encode (α := FastBufKeyArgs))
      (WordEncoding.encode (α := Unit)) FastBufReadPre (fun _ _ => 0) := by
  have hlt := realizesBounded_loadTrieRt
  have hbd := realizesBounded_bufDeleteRt
  realize
  all_goals
    rcases d with ⟨pBase, role, rKey⟩
    obtain ⟨fl, tr, mapFn, rfl, hr, hrep, hvb⟩ := h
    have hv := hr.1
    have h2_fit : Fits w 2 := hv.fits_of_lt_2048 (by decide)
    obtain ⟨hl_res, hl_st⟩ :=
      client_of_load_framedTriple (loadTrieRtProg_framedTriple (role := role) hr)
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hl_res hl_st
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      hl_res, hl_st] at *
    first
    | exact h2_fit
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨hv.trie_valid_w role, tr, mapFn, hrep, hvb⟩

/-- Word-RAM safety precondition for `fastBufCheckSlotProg`. -/
@[expose] def FastBufCheckSlotPre (w : ℕ) (args : FastBufCheckSlotArgs)
    (s : Memory.State) : Prop :=
  ∃ fl : FastEpochLayout,
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧
    s.mem ((fl.trieL.toBufRt args.role).base + (fl.trieL.toBufRt args.role).hdrNA) ≤
      maxTrieNodesWhp fl.c fl.N ∧
    s.mem ((fl.trieL.toBufRt args.role).base + (fl.trieL.toBufRt args.role).hdrIA) ≤
      qEpochWhp fl.N

/-- Read-only item-slot activity check on role `role < 2` via `pBase` (`cost ≤ 22`, `S = ∅`,
`¬ReadsWidth`). Returns miss `⟨0, 0, 0⟩` and leaves memory unchanged for `role ≥ 2`. -/
def fastBufCheckSlotProg (args : FastBufCheckSlotArgs) : Memory.Prog FastBufLookupResult :=
  if args.role < 2 then do
    let rt ← loadTrieRtProg (args.pBase, args.role)
    let (hit, (b, loc)) ← bufCheckSlotRtProg (rt, args.id)
    pure (⟨hit, b, loc⟩ : FastBufLookupResult)
  else
    pure ⟨0, 0, 0⟩

/-- Read-only `Memory.FramedTriple` for `fastBufCheckSlotProg` (`cost ≤ 22`, `S = ∅`). -/
theorem fastBufCheckSlotProg_framedTriple {fl : FastEpochLayout} {w : ℕ}
    {args : FastBufCheckSlotArgs} {tr : BufTrie} {s₀ : Memory.State}
    (hr : FastLayoutReady w fl s₀) (hp : args.pBase = fl.pBase) (hrole : args.role < 2)
    (hrep : (fl.trieL.toBufRt args.role).MemRep tr s₀.mem)
    (hzero : ∀ u, tr.nodeAlloc ≤ u → tr.nodeLeafItem u = 0) :
    Memory.FramedTriple w s₀ (fastBufCheckSlotProg args) 22 ∅ fun r t =>
      t = s₀ ∧ r = (bufCheckSlot tr args.id).elim ⟨0, 0, 0⟩ fun p => ⟨1, p.1, p.2⟩ := by
  have hv := hr.1
  have hcs := bufCheckSlotRtProg_framedTriple (id := args.id) (hv.trie_valid_w args.role)
    (trie_inFrontier hv args.role) hrep hzero
  unfold fastBufCheckSlotProg
  rw [hp, ite_eq_left hrole]
  exact fast_trie_read_res (role := args.role) (opt := bufCheckSlot tr args.id)
    (cOut := 22) hr (fun rt => bufCheckSlotRtProg (rt, args.id)) hcs (by omega)

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBufCheckSlotProg`. -/
theorem realizesBounded_fastBufCheckSlot :
    RealizesBounded .exact fastBufCheckSlotProg
      (WordEncoding.encode (α := FastBufCheckSlotArgs))
      (WordEncoding.encode (α := FastBufLookupResult)) FastBufCheckSlotPre (fun _ _ => 0) := by
  have hlt := realizesBounded_loadTrieRt
  have hcs := realizesBounded_bufCheckSlotRt
  realize
  all_goals
    rcases d with ⟨pBase, role, id⟩
    obtain ⟨fl, rfl, hr, hna_le, hia_le⟩ := h
    have hv := hr.1
    have h2_fit : Fits w 2 := hv.fits_of_lt_2048 (by decide)
    obtain ⟨hl_res, hl_st⟩ :=
      client_of_load_framedTriple (loadTrieRtProg_framedTriple (role := role) hr)
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hl_res hl_st
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      hl_res, hl_st] at *
    first
    | exact h2_fit
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨hv.trie_valid_w role, hna_le, hia_le⟩

/-- Word-RAM safety precondition for `fastBufClearStepsProg`. -/
@[expose] def FastBufClearPre (w : ℕ) : ℕ × ℕ → Memory.State → Prop
  | (pBase, role), s =>
    ∃ (fl : FastEpochLayout) (tr : BufTrie),
      fl.pBase = pBase ∧ FastLayoutReady w fl s ∧
      (fl.trieL.toBufRt role).MemRep tr s.mem ∧ ClearableBufTrie tr

/-- Run `4 * (cTabWhp fl.c + 2)` incremental clear steps on buffer-trie `role < 2` via `pBase`
(`cost ≤ 60 * (cTabWhp fl.c + 2) + 11`, `S = rt.hdrSet ∪ rt.childSet ∪ rt.metaSet`,
`¬ReadsWidth`). Leaves memory unchanged for `role ≥ 2`. -/
def fastBufClearStepsProg : ℕ × ℕ → Memory.Prog Unit
  | (pBase, role) =>
    if role < 2 then do
      let k ← Memory.read (pBase + 28)
      let rt ← loadTrieRtProg (pBase, role)
      bufClearStepsRtProg (rt, k)
    else
      pure ()

/-- `Memory.FramedTriple` for `fastBufClearStepsProg` (`cost ≤ 60 * (cTabWhp fl.c + 2) + 11`,
`S = rt.hdrSet ∪ rt.childSet ∪ rt.metaSet`). -/
theorem fastBufClearStepsProg_framedTriple {fl : FastEpochLayout} {w role : ℕ} {tr : BufTrie}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hrole : role < 2) (hrep : (fl.trieL.toBufRt role).MemRep tr s₀.mem)
    (hclr : ClearableBufTrie tr) :
    let rt := fl.trieL.toBufRt role
    Memory.FramedTriple w s₀ (fastBufClearStepsProg (fl.pBase, role))
      (60 * (cTabWhp fl.c + 2) + 11) (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        rt.MemRep (bufClearSteps (4 * (cTabWhp fl.c + 2)) tr) t.mem := by
  have hv := hr.1
  have hp28_lt : fl.pBase + 28 < s₀.frontier := lt_of_lt_of_le (by omega)
    (hv.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hv.meta_frontier))
  have h28 : s₀.mem (fl.pBase + 28) = 4 * (cTabWhp fl.c + 2) := by
    obtain ⟨_, hpt, _⟩ := hr
    exact hpt 28 (by decide)
  have hbc := bufClearStepsRtProg_framedTriple hwf (trie_inFrontier hv role)
    (hv.trie_valid_w role) hrep hclr (k := 4 * (cTabWhp fl.c + 2))
  unfold fastBufClearStepsProg
  dsimp only
  rw [ite_eq_left hrole]
  refine Memory.FramedTriple.mono (c := (10 + 15 * (4 * (cTabWhp fl.c + 2))) + 1) ?_
    (by omega) fun _ _ h => h
  refine Memory.FramedTriple.read_bind hp28_lt ?_
  rw [h28]
  exact fast_load_call_ready hr (loadTrieRtProg_framedTriple (role := role) hr)
    (fun rt => bufClearStepsRtProg (rt, 4 * (cTabWhp fl.c + 2)))
    (Q := fun _ t => (fl.trieL.toBufRt role).MemRep
      (bufClearSteps (4 * (cTabWhp fl.c + 2)) tr) t.mem)
    (cOut := 10 + 15 * (4 * (cTabWhp fl.c + 2)))
    (hbc.mono le_rfl fun _ _ ⟨ft, hwt, hq⟩ => ⟨hwt, ft, hq⟩)
    (fun a ha => fl.trie_owns role a (Or.inl ha)) le_rfl

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBufClearStepsProg`. -/
theorem realizesBounded_fastBufClearSteps :
    RealizesBounded .exact fastBufClearStepsProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := Unit)) FastBufClearPre (fun _ _ => 0) := by
  have hlt := realizesBounded_loadTrieRt
  have hbc := realizesBounded_bufClearStepsRt
  realize
  all_goals
    rcases d with ⟨pBase, role⟩
    obtain ⟨fl, tr, rfl, hr, hrep, hclr⟩ := h
    have hp := FastProgPre.pBase_bound ⟨fl, rfl, hr⟩
    have hv := hr.1
    have h2_fit : Fits w 2 := hv.fits_of_lt_2048 (by decide)
    obtain ⟨hl_res, hl_st⟩ :=
      client_of_load_framedTriple (loadTrieRtProg_framedTriple (role := role) hr)
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hl_res hl_st
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      hl_res, hl_st] at *
    first
    | exact h2_fit
    | exact hmem.fits_of_lt_frontier (by omega)
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨hv.trie_valid_w role, tr, hrep, hclr⟩

/-! ## Section 3: Unconditional Non-Vacuity and Role-Guard Witnesses -/

private theorem witness_init_insert (role : ℕ) (hrole : role < 2)
    {P : (w : ℕ) → (fl : FastEpochLayout) → Memory.State → Prop}
    (hP : ∀ {w : ℕ} {fl : FastEpochLayout} {map₁ : ℕ → Option (ℕ × ℕ)} (s : Memory.State),
      Memory.WellFormed w s → FastLayoutReady w fl s →
      (fl.trieL.toBufRt role).MemRep
        (bufInsert (cTabWhp fl.c) (bCharWhp fl.N) emptyBufTrie 0 0 0) s.mem →
      ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N)
        (bufInsert (cTabWhp fl.c) (bCharWhp fl.N) emptyBufTrie 0 0 0) map₁ →
      bufLookup (cTabWhp fl.c) (bCharWhp fl.N)
        (bufInsert (cTabWhp fl.c) (bCharWhp fl.N) emptyBufTrie 0 0 0) 0 = some (0, 0) →
      P w fl s) :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₀ : Memory.State),
      Memory.FramedTriple w s₀ (fastBufInitEmptyProg (fl.pBase, role)) 12
        (fl.trieL.toBufRt role).hdrSet fun _ s₁ =>
        Memory.FramedTriple w s₁ (fastBufInsertProg ⟨fl.pBase, role, 0, 0, 0⟩)
          (20 * cTabWhp fl.c + 34) (fl.trieL.toBufRt role).ownedSet fun _ s₂ =>
          P w fl s₂ := by
  obtain ⟨w, fl, s₀, _, hmb, _, hwf₀, hr₀, hm64, _⟩ :=
    FastEpochLayout.exists_ready_wellFormed_witness
  have hz (a : ℕ)
      (ha : a ∈ (fl.trieL.toBufRt role).childSet ∨ a ∈ (fl.trieL.toBufRt role).metaSet) :
      s₀.mem a = 0 := by
    rcases (by omega : role = 0 ∨ role = 1) with rfl | rfl
    all_goals
      rcases ha with ha | ha
      all_goals
        simp only [BufRt.childSet, BufRt.metaSet, BufRt.seg, EpochTrieLayout.toBufRt,
          FastEpochLayout.trieL, epochTrieLayout, Set.mem_Ico, Nat.one_ne_zero, ↓reduceIte,
          hmb] at ha
        exact hm64 a (by omega)
  have hvb₀ : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) emptyBufTrie (fun _ => none) :=
    validBufTrie_empty _ _
  have hk0 : 0 < 2 ^ (cTabWhp fl.c * bCharWhp fl.N) := Nat.two_pow_pos _
  have hq_pos : 0 < qEpochWhp fl.N :=
    Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) (two_le_slabScale fl.N))
  have hna : emptyBufTrie.nodeAlloc + cTabWhp fl.c ≤ maxTrieNodesWhp fl.c fl.N := by
    have hm := Nat.le_mul_of_pos_right (cTabWhp fl.c + 1) hq_pos
    dsimp only [emptyBufTrie, maxTrieNodesWhp] at hm ⊢
    omega
  refine ⟨w, fl, s₀,
    (fastBufInitEmptyProg_framedTriple hwf₀ hr₀ hrole
      (fun a ha => hz a (Or.inl ha)) (fun a ha => hz a (Or.inr ha))).mono le_rfl
      fun _ s₁ ⟨hwf₁, _, hr₁, _, hrep₁⟩ => ?_⟩
  refine (fastBufInsertProg_framedTriple (args := ⟨fl.pBase, role, 0, 0, 0⟩) hwf₁ hr₁ rfl
    hrole hrep₁ hvb₀ hna hq_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)).mono le_rfl
    fun _ s₂ ⟨hwf₂, _, hr₂, hrep₂, _⟩ => ?_
  obtain ⟨hvb₁, -⟩ := hvb₀.insert_spec hk0 (b := 0) (loc := 0)
  exact hP s₂ hwf₂ hr₂ hrep₂ hvb₁ ((hvb₁.lookup_eq hk0).trans (Function.update_self _ _ _))

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₀ : Memory.State),
      Memory.FramedTriple w s₀ (fastBufInitEmptyProg (fl.pBase, 0)) 12
        (fl.trieL.toBufRt 0).hdrSet fun _ s₁ =>
        Memory.FramedTriple w s₁ (fastBufInsertProg ⟨fl.pBase, 0, 0, 0, 0⟩)
          (20 * cTabWhp fl.c + 34) (fl.trieL.toBufRt 0).ownedSet fun _ s₂ =>
          Memory.FramedTriple w s₂ (fastBufLookupProg ⟨fl.pBase, 0, 0⟩)
            (2 * cTabWhp fl.c + 18) ∅ (fun res t₂ => t₂ = s₂ ∧ res = ⟨1, 0, 0⟩) ∧
          Memory.FramedTriple w s₂ (fastBufDeleteProg ⟨fl.pBase, 0, 0⟩)
            (2 * cTabWhp fl.c + 18) (fl.trieL.toBufRt 0).metaSet fun _ s₃ =>
            Memory.FramedTriple w s₃ (fastBufLookupProg ⟨fl.pBase, 0, 0⟩)
              (2 * cTabWhp fl.c + 18) ∅ (fun res t₃ => t₃ = s₃ ∧ res = ⟨0, 0, 0⟩) := by
  refine witness_init_insert 0 (by decide) ?_
  intro _ _ _ _ hwf₂ hr₂ hrep₂ hvb₁ hlu₁
  refine ⟨(fastBufLookupProg_framedTriple hr₂ rfl (by decide : 0 < 2) hrep₂ hvb₁).mono le_rfl
      fun _ _ ⟨ht, hres⟩ => ⟨ht, by rw [hres, hlu₁, Option.elim_some]⟩,
    (fastBufDeleteProg_framedTriple (args := ⟨_, 0, 0⟩) hwf₂ hr₂ rfl (by decide : 0 < 2)
      hrep₂ hvb₁).mono le_rfl fun _ s₃ ⟨_, _, hr₃, hrep₃⟩ => ?_⟩
  obtain ⟨hvb₂, -⟩ := hvb₁.delete_spec (Nat.two_pow_pos _)
  have hlu₂ := (hvb₂.lookup_eq (Nat.two_pow_pos _)).trans (Function.update_self _ _ _)
  exact (fastBufLookupProg_framedTriple hr₃ rfl (by decide : 0 < 2) hrep₃ hvb₂).mono le_rfl
    fun _ _ ⟨ht, hres⟩ => ⟨ht, by rw [hres, hlu₂, Option.elim_none]⟩

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₀ : Memory.State),
      Memory.FramedTriple w s₀ (fastBufInitEmptyProg (fl.pBase, 1)) 12
        (fl.trieL.toBufRt 1).hdrSet fun _ s₁ =>
        Memory.FramedTriple w s₁ (fastBufInsertProg ⟨fl.pBase, 1, 0, 0, 0⟩)
          (20 * cTabWhp fl.c + 34) (fl.trieL.toBufRt 1).ownedSet fun _ s₂ =>
          Memory.FramedTriple w s₂ (fastBufLookupProg ⟨fl.pBase, 1, 0⟩)
            (2 * cTabWhp fl.c + 18) ∅ (fun res t => t = s₂ ∧ res = ⟨1, 0, 0⟩) ∧
          Memory.FramedTriple w s₂ (fastBufLookupProg ⟨fl.pBase, 2, 0⟩)
            (2 * cTabWhp fl.c + 18) ∅ (fun res t => t = s₂ ∧ res = ⟨0, 0, 0⟩) ∧
          Memory.FramedTriple w s₂ (fastBufCheckSlotProg ⟨fl.pBase, 2, 0⟩)
            22 ∅ (fun res t => t = s₂ ∧ res = ⟨0, 0, 0⟩) ∧
          Memory.FramedTriple w s₂ (fastBufInitEmptyProg (fl.pBase, 2)) 12 ∅ (fun _ t => t = s₂) ∧
          Memory.FramedTriple w s₂ (fastBufInsertProg ⟨fl.pBase, 2, 1, 0, 0⟩)
            (20 * cTabWhp fl.c + 34) ∅ (fun _ t => t = s₂) ∧
          Memory.FramedTriple w s₂ (fastBufDeleteProg ⟨fl.pBase, 2, 0⟩)
            (2 * cTabWhp fl.c + 18) ∅ (fun _ t => t = s₂) ∧
          Memory.FramedTriple w s₂ (fastBufClearStepsProg (fl.pBase, 2))
            (60 * (cTabWhp fl.c + 2) + 11) ∅ (fun _ t => t = s₂) := by
  refine witness_init_insert 1 (by decide) ?_
  intro _ _ _ s₂ _ hr₂ hrep₂ hvb₁ hlu₁
  refine ⟨(fastBufLookupProg_framedTriple hr₂ rfl (by decide : 1 < 2) hrep₂ hvb₁).mono le_rfl
      fun _ _ ⟨ht, hres⟩ => ⟨ht, by rw [hres, hlu₁, Option.elim_some]⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold fastBufLookupProg
    dsimp only
    simp only [Nat.lt_irrefl, ↓reduceIte]
    exact (Memory.FramedTriple.pure ⟨rfl, rfl⟩).mono (Nat.zero_le _) fun _ _ h => h
  · unfold fastBufCheckSlotProg
    dsimp only
    simp only [Nat.lt_irrefl, ↓reduceIte]
    exact (Memory.FramedTriple.pure ⟨rfl, rfl⟩).mono (Nat.zero_le _) fun _ _ h => h
  · unfold fastBufInitEmptyProg
    dsimp only
    simp only [Nat.lt_irrefl, ↓reduceIte]
    exact (Memory.FramedTriple.pure (Q := fun (_ : Unit) t => t = s₂) rfl).mono (Nat.zero_le _)
      fun _ _ h => h
  · unfold fastBufInsertProg
    dsimp only
    simp only [Nat.lt_irrefl, ↓reduceIte]
    exact (Memory.FramedTriple.pure (Q := fun (_ : Unit) t => t = s₂) rfl).mono (Nat.zero_le _)
      fun _ _ h => h
  · unfold fastBufDeleteProg
    dsimp only
    simp only [Nat.lt_irrefl, ↓reduceIte]
    exact (Memory.FramedTriple.pure (Q := fun (_ : Unit) t => t = s₂) rfl).mono (Nat.zero_le _)
      fun _ _ h => h
  · unfold fastBufClearStepsProg
    dsimp only
    simp only [Nat.lt_irrefl, ↓reduceIte]
    exact (Memory.FramedTriple.pure (Q := fun (_ : Unit) t => t = s₂) rfl).mono (Nat.zero_le _)
      fun _ _ h => h

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
