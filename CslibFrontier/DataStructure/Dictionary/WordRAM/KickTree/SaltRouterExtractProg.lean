/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltRouterBaseProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Zone-1 Salted Preferred-Slot Router Slot Extraction (`SaltRouterExtractProg`)

This module implements `extractSPrefSlotsProg`, the deterministic Word-RAM subroutine that extracts
all resident global Zone-1 slot indices `fc * cubbySize n_max + r` (excluding an optional
intra-cubby slot `skipR`) from a `(fc, sPref)` bucket of the Zone-1 preferred-slot router
(`sPrefVBAParams`, `instIdx = 1`, `AuxRegions 20..22`, `Seed 25`) into the `AuxRegion 27` staging
slice `[z2PageCells n_max, z2PageCells n_max + cnt)` of the large-capacity quotiented `k`-kick tree
(`kickThreshold c ≤ n_max`, [BenderFarachColtonKuszmaulKuszmaulLiu2022], `arXiv:2111.00602v2`,
Sections 4.2–4.3 and 5.1–5.3).

Reading the `(fc, sPref)` router word via `srReadSPrefEntryProg` (without decoding stored keys or
evaluating `Seed 25`):

* Mode 0 (`wEntry = 0`): returns `0` without writing.
* Mode 1 (`wEntry &&& 1 = 1`): recovers `r` from `wEntry >>> 1` by masking to `cubbySize n_max` and
  XORing with `sPref`, staging `fc * cubbySize n_max + r` at `z2PageCells n_max` and returning `1`
  unless `r = skipR` (in which case it returns `0`).
* Mode 2 (positive even `wEntry`): unpacks the mini-array via `unpackMode2WordsProg` and scans all
  `T = bktTableCells #items` cells `h + 2` via `readSubChunkGenProg`, appending each occupied
  non-`skipR` slot to `AuxRegion 27[z2PageCells n_max + cnt]`.

The total memory cost is at most `9 * bktTableCells #items + 14` (`O(1 + #items ^ 3)`, since
`bktTableCells 0 = 32` and `bktTableCells m ≤ 32 * m ^ 3` for `1 ≤ m`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.ExtractSPrefInput`, `extractSPrefInputWords`:
  flat `29`-word input record `(fc, sPref, skipR, pcx)` (with `WordEncoding` instance).
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.ExtractSPrefPre`: representation-invariant-free
  frontier-bounded realization safety precondition for `extractSPrefSlotsProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.ExtractSPrefPost`: named postcondition
  parameterized by the extracted item set `S`, recording `Memory.WellFormed`, unchanged frontier,
  unbounded equality outside `Aux27Footprint`, `cnt = #S`, and a bijection `Fin #S ≃ S` matching
  the staged global slot indices in `AuxRegion 27`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.extractSPrefSlotsProg`: non-exposed irreducible
  Zone-1 bucket slot-extraction subroutine returning the staged count `cnt`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.extractSPrefPre_mkSlotPayloadCtx`: constructor
  for `ExtractSPrefPre` on `mkSlotPayloadCtx` from large-regime bounds and arena fit/frontier.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizesBounded_extractSPrefSlots`:
  frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`, zero auxiliary local work) certificate
  for `extractSPrefSlotsProg` under `ExtractSPrefPre`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.extractSPrefSlotsProg_framedTriple`:
  `Memory.FramedTriple` specification (`cost ≤ 9 * bktTableCells #items + 14` over
  `Aux27Footprint`) establishing `ExtractSPrefPost` for `items.filter (fun p => p.1 ≠ skipR)`.

## Implementation notes

* Mode 1 and Mode 2 share a private irreducible `maybeAppendSlotProg` helper (`cost ≤ 4`) that
  masks, XOR-decodes, filters against `skipR`, and writes `fc * cubSz + r` via `writePackedGenProg`
  using `d.pcx.frp.w` (avoiding a separate `pcx.rc.w = w` field in `ExtractSPrefPre`).
* `extractSPrefSlotsProg` uses `RealizesBounded.iterate₀` (rather than `forRangeFoldProg`, which
  only exposes `Realizes .exact`) so the full subroutine achieves frontier-bounded
  `RealizesBounded .exact` (`¬ReadsWidth`, zero auxiliary local work). Each Mode-2 step begins with
  a single `Memory.read d.pcx.frp.base` to discharge the per-iteration query-cost premise of
  `RealizesBounded.iterate₀` because `readSubChunkGenProg` is non-exposed and guarded.
* `ExtractSPrefPre` omits all representation invariants (`FRTablesRep`, `VarBitArrayRep`,
  `SPrefEntryRep`) and any equality tying `pcx` to `mkSlotPayloadCtx`. In
  `extractSPrefSlotsProg_framedTriple`, address fit follows from `hwf.frontier_fits` and `hfr_tot`,
  `0 < w` follows from `VBAEnv.w_pos`, and `sPref < cubbySize n_max` follows from `hent.sPref_lt`;
  `SeedPrefixRep` and universe bounds on `U` and `V` are not required.
* `ExtractSPrefPost.outside` records unbounded equality outside `Aux27Footprint` (not gated by
  `a < s₀.frontier`) so `FramedTriple.call` continuations can pass it directly to
  `slotDecodeInvs_of_outside_aux27` and `sPrefActivePageCount_congr_outside_aux27` from
  `SaltBuildBaseProg`.
* A closed source-level `private example` builds on `SaltBuildEnv.exists_init_witness` with an
  all-zero initial memory: it checks `ExtractSPrefPre` (via `extractSPrefPre_mkSlotPayloadCtx`),
  exercises `extractSPrefSlotsProg_framedTriple` on the empty Mode-0 bucket at slot `0`
  (`cnt = 0`), writes the Mode-1 singleton `{(1, 0)}` (word `3`) at slot `0` via
  `srWriteSPrefEntryProg_framedTriple` while preserving `FRTablesRep`, and on the resulting state
  exercises both the Mode-1 kept branch (`skipR = 0`, yielding `cnt = 1`, staged cell `1`, and
  unchanged `vbaActivePageCount` via `sPrefActivePageCount_congr_outside_aux27` from
  `SaltBuildBaseProg`) and the Mode-1 skipped branch (`skipR = 1`, yielding `cnt = 0`). It does not
  invoke native compiled execution, out-of-bounds guard-failure branches, or a collision-free
  multi-key (`m ≥ 2`) Mode-2 bucket under `Seed 25`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open Cslib.DataStructure.Dictionary.WordRAM.MiniArraySlice
open Finset

attribute [local wram_arith] offAuxRegion headerWords

/-! ### 1. Input encoding and safety precondition -/

/-- Flat input record `(fc, sPref, skipR, pcx)` for `extractSPrefSlotsProg`. -/
structure ExtractSPrefInput where
  /-- Flat cubby index `fc < totalCubbies n_max`. -/
  fc : ℕ
  /-- Preferred intra-cubby slot `sPref < cubbySize n_max`. -/
  sPref : ℕ
  /-- Intra-cubby slot to omit (pass `≥ cubbySize n_max` to keep every resident slot). -/
  skipR : ℕ
  /-- Runtime slot-payload context providing `sPrefVBAParams` and `AuxRegion 27` coordinates. -/
  pcx : SlotPayloadCtx
  deriving DecidableEq

/-- Explicit `29`-word register encoding of `ExtractSPrefInput`. -/
word_enc_structure extractSPrefInputWords : ExtractSPrefInput where
  fc : wordWords,
  sPref : wordWords,
  skipR : wordWords,
  pcx : slotPayloadCtxWords

instance : WordEncoding ExtractSPrefInput := ⟨29, extractSPrefInputWords⟩

/-- Representation-invariant-free frontier-bounded safety precondition for
`extractSPrefSlotsProg`. -/
structure ExtractSPrefPre (w : ℕ) (pcx : SlotPayloadCtx) (s : Memory.State) : Prop where
  /-- Frontier-bounded `sPrefVBAParams` precondition (including `VBAEnv` and `pcx.frp.Valid`). -/
  vba : VBAPre w (sPrefVBAParams pcx) s
  /-- Physical-slot pointer bit-width fits in one machine word. -/
  ptrB_le : pcx.rc.ptrB ≤ w
  /-- The `AuxRegion 27` staging prefix of `2 ^ (6 * ell + 2) + (4 * ell + 4)` pointers fits in
  `w`-bit addresses. -/
  fits_aux27 : Fits w (pcx.rc.base + pcx.rc.offReg 27 +
    packedWords (2 ^ (6 * pcx.rc.ell + 2) + (4 * pcx.rc.ell + 4)) pcx.rc.ptrB w)

private theorem aux27_stage_bounds {c U V w k n_max base : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max))) :
    let cap := z2PageCells n_max + bktCapKick n_max
    packedWords cap (ptrBits n_max) w ≤ auxRegionWords w n_max ∧
      Fits w (base + (mkSlotRouterCtx c w n_max base).offReg 27 +
        packedWords cap (ptrBits n_max) w) := by
  obtain ⟨hpw, hfit27, _, _⟩ := aux27_cap_fit hth hn (fits_hSpace_of_totalSpace hfit)
  have hmono := packedWords_mono (w := w) ((Nat.add_le_add_left (bktCapKick_le_z2CapKick hth)
    (z2PageCells n_max)).trans (Nat.le_add_right _ 2)) (Nat.le_refl (ptrBits n_max))
  dsimp only [mkSlotRouterCtx, SlotRouterCtx.offReg] at hfit27 ⊢
  exact ⟨hmono.trans hpw, by fits⟩

/-- Construct `ExtractSPrefPre w (mkSlotPayloadCtx ...) s` whenever
`base + totalSpace (largeParams ...)` fits in `w` bits and lies at or below `s.frontier`. -/
theorem extractSPrefPre_mkSlotPayloadCtx {c U V w k n_max base : ℕ} {s : Memory.State}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
    (hfr : base + totalSpace (largeParams c U V w k n_max) ≤ s.frontier) :
    ExtractSPrefPre w (mkSlotPayloadCtx c U V w k n_max base) s := by
  have hvba := sPrefVBAPre_mkSlotPayloadCtx (U := U) (V := V) (k := k) hth hn hfit hfr
  exact ⟨hvba, ptrBits_le_w hvba.1.w_pos hn, (aux27_stage_bounds hth hn hfit).2⟩

private theorem ExtractSPrefPre.mono {w : ℕ} {pcx : SlotPayloadCtx} {s t : Memory.State}
    (h : ExtractSPrefPre w pcx s) (hle : s.frontier ≤ t.frontier) :
    ExtractSPrefPre w pcx t :=
  ⟨h.vba.mono hle, h.ptrB_le, h.fits_aux27⟩

private theorem ExtractSPrefPre.arith {w : ℕ} {pcx : SlotPayloadCtx} {s : Memory.State}
    (h : ExtractSPrefPre w pcx s) :
    pcx.frp.w = w ∧ 65 ≤ pcx.rc.ell ∧ 27 < w ∧ 6 * pcx.rc.ell + 3 < w ∧
      pcx.frp.b + 2 < w ∧ w < 2 ^ w ∧ 1 ≤ 2 ^ (6 * pcx.rc.ell) ∧
      2 ^ (6 * pcx.rc.ell + 2) + (4 * pcx.rc.ell + 4) < 2 ^ w ∧
      2 ^ (6 * pcx.rc.ell) < 2 ^ w ∧
      (∀ fc r, fc < pcx.rc.numCubbies → r < 2 ^ (6 * pcx.rc.ell) →
        fc * 2 ^ (6 * pcx.rc.ell) + r < 2 ^ w) := by
  have henv := h.vba.1
  have hell : 65 ≤ pcx.rc.ell := henv.ell_ge
  have hb : 64 * pcx.rc.ell < pcx.frp.b := henv.ell_mul_lt_b
  have hw : 64 * pcx.frp.b < w := henv.ptrBits_lt_w
  have hp3 : 2 ^ (6 * pcx.rc.ell + 2 + 1) ≤ 2 ^ w := Nat.pow_le_pow_right two_pos (by omega)
  rw [Nat.pow_succ] at hp3
  have hlt_p2 : 6 * pcx.rc.ell + 2 < 2 ^ (6 * pcx.rc.ell + 2) := Nat.lt_two_pow_self
  refine ⟨henv.w_eq, hell, by omega, by omega, by omega, Nat.lt_two_pow_self,
    Nat.one_le_two_pow, by omega, henv.sixEll_lt_two_pow_w, fun fc r hfc hr => ?_⟩
  rw [Nat.mul_comm fc]
  exact (Nat.mul_add_lt_mul_of_lt_of_lt (Nat.lt_succ_of_lt hfc) hr).trans henv.cubby_mul_lt_w

/-! ### 2. Word-RAM programs and `RealizesBounded .exact` compilation -/

private def maybeAppendSlotProg : ExtractSPrefInput × (ℕ × ℕ) → Memory.Prog ℕ
  | (d, (raw, cnt)) => do
    let rc := d.pcx.rc
    let e6 ← pure (6 * rc.ell)
    let e6p2 ← pure (e6 + 2)
    if d.fc < rc.numCubbies then
      let cubSz ← pure (1 <<< e6)
      let maskCub ← pure (cubSz - 1)
      let bktCap ← pure (4 * rc.ell + 4)
      if d.sPref < cubSz ∧ cnt < bktCap then
        let vLo ← pure (raw &&& maskCub)
        let r ← pure (vLo ^^^ d.sPref)
        if r = d.skipR then
          pure cnt
        else
          let gSlot ← pure (d.fc * cubSz + r)
          let pCells ← pure (1 <<< e6p2)
          let scrIdx ← pure (pCells + cnt)
          let off27 ← pure (rc.offAux0 + 27 * rc.regWords)
          writePackedGenProg ((((rc.base, off27), (rc.ptrB, d.pcx.frp.w)), scrIdx), gSlot)
          pure (cnt + 1)
      else pure cnt
    else pure cnt

private theorem realizesBounded_maybeAppendSlot :
    RealizesBounded .exact maybeAppendSlotProg
      (appendWords extractSPrefInputWords (WordEncoding.encode (α := ℕ × ℕ))) wordWords
      (fun w (d, _) s => ExtractSPrefPre w d.pcx s) (fun _ _ => 0) := by
  unfold maybeAppendSlotProg
  realize [realizesBounded_writePackedGen]
  all_goals
    rcases d with ⟨⟨fc, sPref, skipR, pcx⟩, ⟨raw, cnt⟩⟩
    dsimp only at *
    obtain ⟨hwEq, _, _, _, _, _, _, _, _, hidx⟩ := h.arith
    have hfit27 : pcx.rc.base + (pcx.rc.offAux0 + 27 * pcx.rc.regWords) +
        packedWords (2 ^ (6 * pcx.rc.ell + 2) + (4 * pcx.rc.ell + 4)) pcx.rc.ptrB w < 2 ^ w :=
      h.fits_aux27
    try simp only [Nat.one_shiftLeft] at *
    try unfold Fits
  all_goals first
    | exact ⟨2 ^ (6 * pcx.rc.ell + 2) + (4 * pcx.rc.ell + 4), hwEq.symm, by omega, h.ptrB_le,
        by omega, hfit27⟩
    | omega
    | (have hxor : (raw &&& (2 ^ (6 * pcx.rc.ell) - 1)) ^^^ sPref < 2 ^ (6 * pcx.rc.ell) :=
         Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _) (by omega)
       have := hidx fc _ (by omega) hxor
       omega)

private def extractMode2StepProg (x : (ExtractSPrefInput × Mode2UnpackOut) × (ℕ × ℕ)) :
    Memory.Prog (ℕ × ℕ) := do
  let ((d, u), (h, cnt)) := x
  let _ ← Memory.read d.pcx.frp.base
  if h < d.pcx.frp.b then
    let h2 ← pure (h + 2)
    let cell ← readSubChunkGenProg ⟨d.pcx.frp, u.delim, u.data, h2⟩
    if cell = 0 then
      let h1 ← pure (h + 1)
      pure (h1, cnt)
    else
      let raw ← pure (cell - 1)
      let cnt' ← maybeAppendSlotProg (d, (raw, cnt))
      let h1 ← pure (h + 1)
      pure (h1, cnt')
  else pure (h, cnt)

private theorem realizesBounded_extractMode2Step :
    RealizesBounded .exact extractMode2StepProg
      (appendWords (appendWords extractSPrefInputWords mode2UnpackOutWords)
        (WordEncoding.encode (α := ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((inp, _), _) s => ExtractSPrefPre w inp.pcx s) (fun _ _ => 0) := by
  unfold extractMode2StepProg
  realize [realizesBounded_readSubChunkGen, realizesBounded_maybeAppendSlot]
  all_goals
    rcases d with ⟨⟨inp, u⟩, ⟨hIdx, cnt⟩⟩
    dsimp only at *
    have ⟨_, hv, _, _⟩ := h.vba
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := h.arith
    try unfold Fits
  all_goals first
    | refine hv.mono ?_
    | refine h.mono ?_
    | omega
  all_goals
    repeat refine le_trans ?_ (Memory.frontier_le_clientState _ _)
    exact le_rfl

private def extractMode2IterProg :
    ((ExtractSPrefInput × Mode2UnpackOut) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((ctx, st), fuel) => iterate extractMode2StepProg ctx fuel st

private theorem realizesBounded_extractMode2Iter :
    RealizesBounded .exact extractMode2IterProg
      ((((appendWords extractSPrefInputWords mode2UnpackOutWords).prodMap
        (WordEncoding.encode (α := ℕ × ℕ))).trans
          (Fin.appendEquiv 33 2).toEmbedding).prodMap
        (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding |>.trans
          (Fin.appendEquiv (33 + 2) 1).toEmbedding)
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((ctx, st), fuel) s =>
        iterationSafe extractMode2StepProg
          (fun w' ((inp, _), _) s' => ExtractSPrefPre w' inp.pcx s') w ctx fuel st s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ (appendWords extractSPrefInputWords mode2UnpackOutWords)
    (WordEncoding.encode (α := ℕ × ℕ)) realizesBounded_extractMode2Step
    fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ s => one_le_memoryCost_liftBind _ _ s

/-- Deterministic Word-RAM subroutine extracting all global Zone-1 slot indices `fc * cubSz + r`
with `r ≠ skipR` from the `(fc, sPref)` bucket of `sPrefVBAParams` into
`AuxRegion 27[z2PageCells .. z2PageCells + cnt)` and returning `cnt` (returning `0` when `fc` or
`sPref` fails its bounds guard). -/
def extractSPrefSlotsProg (d : ExtractSPrefInput) : Memory.Prog ℕ := do
  let rc := d.pcx.rc
  let e6 ← pure (6 * rc.ell)
  if d.fc < rc.numCubbies then
    let cubSz ← pure (1 <<< e6)
    if d.sPref < cubSz then
      let idx ← pure (d.fc * cubSz + d.sPref)
      let wEntry ← srReadSPrefEntryProg (d.pcx, idx)
      if wEntry = 0 then
        pure 0
      else if (wEntry &&& 1) = 1 then
        let raw ← pure (wEntry >>> 1)
        let c0 ← pure 0
        maybeAppendSlotProg (d, (raw, c0))
      else
        let u ← unpackMode2WordsProg (d.pcx.frp, wEntry)
        let c0 ← pure 0
        let out ← extractMode2IterProg (((d, u), (c0, c0)), u.T)
        pure out.2
    else pure 0
  else pure 0

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`, zero auxiliary local work) certificate
for `extractSPrefSlotsProg`. -/
theorem realizesBounded_extractSPrefSlots :
    RealizesBounded .exact extractSPrefSlotsProg extractSPrefInputWords wordWords
      (fun w d s => ExtractSPrefPre w d.pcx s) (fun _ _ => 0) := by
  unfold extractSPrefSlotsProg
  realize [realizesBounded_srReadSPrefEntry, realizesBounded_maybeAppendSlot,
    realizesBounded_unpackMode2Words, realizesBounded_extractMode2Iter]
  all_goals
    dsimp only at *
    have ⟨_, hv, _, _⟩ := h.vba
    obtain ⟨_, _, _, _, _, _, _, _, _, hidx⟩ := h.arith
    try simp only [Nat.one_shiftLeft] at *
    try unfold Fits
  all_goals first
    | exact h.vba
    | refine h.mono ?_
    | refine hv.mono ?_
    | refine iterationSafe_of_invariant (fun _ _ t => s.frontier ≤ t.frontier) ?_
        fun _ _ ⟨_, _⟩ _ hle => ⟨h.mono hle, hle.trans (Memory.frontier_le_clientState _ _)⟩
    | omega
    | (have := hidx d.fc d.sPref (by omega) (by omega)
       omega)
  all_goals
    repeat refine le_trans ?_ (Memory.frontier_le_clientState _ _)
    exact le_rfl

/-! ### 3. `Memory.FramedTriple` specification -/

/-- Named postcondition for `extractSPrefSlotsProg` parameterized by the extracted item set `S`:
preserves `Memory.WellFormed`, the allocation frontier, and every word outside `Aux27Footprint`
(including above `s₀.frontier`), returns `#S`, and stages the global Zone-1 slot indices
`fc * cubbySize n_max + p.1` of `S` bijectively in
`AuxRegion 27[z2PageCells n_max .. z2PageCells n_max + #S)`. -/
structure ExtractSPrefPost (c U w n_max base fc : ℕ) (S : Finset (ℕ × Fin U))
    (s₀ : Memory.State) (cnt : ℕ) (t : Memory.State) : Prop where
  /-- Final memory state remains word-bounded. -/
  wf : Memory.WellFormed w t
  /-- Allocation frontier is unchanged. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Every word outside `Aux27Footprint` is unchanged (including above `s₀.frontier`). -/
  outside : ∀ a ∉ Aux27Footprint (mkSlotRouterCtx c w n_max base), t.mem a = s₀.mem a
  /-- Returned count equals `#S`. -/
  cnt_eq : cnt = #S
  /-- Some bijection `Fin #S ≃ S` matches each staged cell `z2PageCells n_max + j` to its global
  Zone-1 slot index `fc * cubbySize n_max + (enum j).val.1`. -/
  staged : ∃ enum : Fin #S ≃ S, ∀ j : Fin #S,
    readPacked (base + offAuxRegion c w n_max 27) (ptrBits n_max) w t.mem
      (z2PageCells n_max + j.val) = fc * cubbySize n_max + (enum j).val.1

private theorem ExtractSPrefPost.of_eq {c U w n_max base fc cnt : ℕ}
    {S₁ S₂ : Finset (ℕ × Fin U)} {s₀ t : Memory.State} (h : S₁ = S₂)
    (hp : ExtractSPrefPost c U w n_max base fc S₁ s₀ cnt t) :
    ExtractSPrefPost c U w n_max base fc S₂ s₀ cnt t :=
  h ▸ hp

private abbrev mode2Pref {c U n_max : ℕ} (skipR minS : ℕ) (θ : KickSeedPrefix c U n_max 32)
    (items : Finset (ℕ × Fin U)) (i : ℕ) : Finset (ℕ × Fin U) :=
  (items.filter fun p => p.1 ≠ skipR).filter fun p =>
    evalSingleSeed c U n_max 25 θ minS p.2.val (bktTableExp #items) < i

private theorem maybeAppendSlot_framedTriple {c U V w k n_max base fc sPref skipR cnt : ℕ}
    {S : Finset (ℕ × Fin U)} {p : ℕ × Fin U} {s₀ t : Memory.State}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfr_tot : base + totalSpace (largeParams c U V w k n_max) ≤ s₀.frontier)
    (hfc : fc < totalCubbies n_max) (hsPref : sPref < cubbySize n_max)
    (hp_lt : p.1 < cubbySize n_max) (hp_not : p ∉ S) (hcnt_lt : cnt < bktCapKick n_max)
    (hpost : ExtractSPrefPost c U w n_max base fc S s₀ cnt t) :
    Memory.FramedTriple w t
      (maybeAppendSlotProg
        (⟨fc, sPref, skipR, mkSlotPayloadCtx c U V w k n_max base⟩, (sPref ^^^ p.1, cnt)))
      4 (Aux27Footprint (mkSlotRouterCtx c w n_max base))
      (ExtractSPrefPost c U w n_max base fc (if p.1 = skipR then S else insert p S) s₀) := by
  have hrec : ((sPref ^^^ p.1) &&& (cubbySize n_max - 1)) ^^^ sPref = p.1 := by
    change ((sPref ^^^ p.1) &&& (2 ^ cubbyExp n_max - 1)) ^^^ sPref = p.1
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hsPref hp_lt),
      Nat.xor_comm (sPref ^^^ p.1) sPref, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hsh6 : 1 <<< (6 * Dynamic.logLogFactor n_max) = cubbySize n_max := Nat.one_shiftLeft _
  have hsh8 : 1 <<< (6 * Dynamic.logLogFactor n_max + 2) = z2PageCells n_max := Nat.one_shiftLeft _
  have hoff : offAuxRegion c w n_max 0 + 27 * auxRegionWords w n_max = offAuxRegion c w n_max 27 :=
    by wram_omega
  unfold maybeAppendSlotProg
  conv =>
    arg 3
    simp only [pure_bind, mkSlotPayloadCtx, mkSlotRouterCtx, mkFRTablesParams, hfc, hsh6, hsh8,
      hsPref, show cnt < 4 * Dynamic.logLogFactor n_max + 4 from hcnt_lt, and_self, hrec, hoff,
      ↓reduceIte]
  by_cases hsk : p.1 = skipR
  · simp only [hsk, ↓reduceIte]
    exact FramedTriple.pure hpost
  simp only [hsk, ↓reduceIte]
  have hfr_t := hfr_tot.trans_eq hpost.frontier_eq.symm
  have hfit := hpost.wf.frontier_fits.of_le hfr_t
  have hw : 0 < w := (sPrefVBAEnv_mkSlotPayloadCtx hth hn hfit).w_pos
  have ⟨hpB, hpw⟩ := And.intro (ptrBits_le_w hw hn) (aux27_stage_bounds hth hn hfit).1
  have h32 := offAuxRegion_32_le_totalSpace c U V w k n_max
  have hcap := Nat.add_lt_add_left hcnt_lt (z2PageCells n_max)
  have hsub : Set.Ico (base + offAuxRegion c w n_max 27) (base + offAuxRegion c w n_max 27 +
      packedWords (z2PageCells n_max + bktCapKick n_max) (ptrBits n_max) w) ⊆
      Aux27Footprint (mkSlotRouterCtx c w n_max base) := fun _ ⟨h1, h2⟩ => by
    simp only [Aux27Footprint, Set.mem_Ico, mkSlotRouterCtx, SlotRouterCtx.offReg, hoff]
    omega
  refine FramedTriple.call_eq (framedTriple_writePackedGen (val := fc * cubbySize n_max + p.1) hw
    hpB hcap hpost.wf (by wram_omega) hsub) subset_rfl (c₂ := 0) (FramedTriple.pure ?_)
  have ⟨hcard, hcnt_eq⟩ := And.intro (Finset.card_insert_of_notMem hp_not) hpost.cnt_eq
  obtain ⟨enum, hread⟩ := hpost.staged
  let toF (j : Fin #(insert p S)) : ↥(insert p S) :=
    if hj : j.val < #S then ⟨(enum ⟨j.val, hj⟩).val, mem_insert_of_mem (enum ⟨j.val, hj⟩).property⟩
    else ⟨p, Finset.mem_insert_self p S⟩
  have hinj : Function.Injective toF := fun i j hij => by
    have ⟨hi_lt, hj_lt, hv⟩ := And.intro i.isLt (And.intro j.isLt (congrArg Subtype.val hij))
    dsimp only [toF] at hv
    split_ifs at hv with hi hj hj <;> dsimp only at hv
    · exact Fin.ext (Fin.mk.inj (enum.injective (Subtype.ext hv)))
    · exact (hp_not (hv ▸ (enum ⟨i.val, hi⟩).property)).elim
    · exact (hp_not (hv.symm ▸ (enum ⟨j.val, hj⟩).property)).elim
    · exact Fin.ext (by omega)
  have hgSlot : fc * cubbySize n_max + p.1 < 2 ^ ptrBits n_max :=
    ((congrArg (· + p.1) (Nat.mul_comm fc _)).trans_lt (Nat.mul_add_lt_mul_of_lt_of_lt hfc hp_lt))
      |>.trans_le (numFac_mul_cubbies_mul_cubbySize_le n_max)
      |>.trans (nMax_lt_two_pow_ptrBits n_max)
  refine ⟨wellFormed_writePacked hpB hpost.wf, hpost.frontier_eq,
    fun a ha => (writePacked_outside hw t.mem hcap _ fun hin => ha (hsub hin)).trans
      (hpost.outside a ha), by rw [hcard, hcnt_eq],
    Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr
      ⟨hinj, (Fintype.card_fin _).trans (Fintype.card_coe _).symm⟩), fun j => ?_⟩
  have hj_lt := j.isLt
  rw [Equiv.ofBijective_apply]
  dsimp only [toF]
  split_ifs with hj
  · exact (readPacked_writePacked_of_ne hw t.mem (by omega) _).trans (hread ⟨j.val, hj⟩)
  · rw [show j.val = cnt by omega]
    exact readPacked_writePacked_self _ _ _ _ _ hgSlot

attribute [irreducible] maybeAppendSlotProg

private theorem extractMode2Step_framedTriple
    {c U V w k n_max base fc sPref skipR wEntry minS h cnt : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {s₀ t : Memory.State}
    {items : Finset (ℕ × Fin U)} {A : MiniArray ℕ (bktTableCells #items + 2)}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfr_tot : base + totalSpace (largeParams c U V w k n_max) ≤ s₀.frontier)
    (hv : (mkFRTablesParams c w n_max base).Valid s₀.frontier)
    (hfr_rep : FRTablesRep (mkFRTablesParams c w n_max base) s₀.mem)
    (hfc : fc < totalCubbies n_max)
    (hent : SPrefEntryRep c U n_max θ sPref items wEntry)
    (hA : SPrefMode2Array c U n_max θ sPref items minS wEntry A)
    (hfitA : (bktTableCells #items + 2) + nibblePref A (bktTableCells #items + 2) ≤ bfr n_max)
    (hh : h < bktTableCells #items)
    (hpost : ExtractSPrefPost c U w n_max base fc (mode2Pref skipR minS θ items h) s₀ cnt t) :
    Memory.FramedTriple w t
      (extractMode2StepProg
        ((⟨fc, sPref, skipR, mkSlotPayloadCtx c U V w k n_max base⟩,
          ⟨Nat.clog 2 #items, bktTableCells #items, packDelim4 A, packData4 A⟩), (h, cnt)))
      9 (Aux27Footprint (mkSlotRouterCtx c w n_max base))
      fun st' t' => st'.1 = h + 1 ∧ ExtractSPrefPost c U w n_max base fc
        (mode2Pref skipR minS θ items (h + 1)) s₀ st'.2 t' := by
  let hOf (p : ℕ × Fin U) := evalSingleSeed c U n_max 25 θ minS p.2.val (bktTableExp #items)
  let P := mode2Pref skipR minS θ items
  have hfr_t := hfr_tot.trans_eq hpost.frontier_eq.symm
  have h32 := offAuxRegion_32_le_totalSpace c U V w k n_max
  obtain ⟨_, hfr', _⟩ := slotDecodeInvs_of_outside_aux27 (θ := θ) (coArr := fun _ => .init 0)
    (offArr := fun _ => .init 0) (spArr := fun _ => .init 0) hth hn
    (hpost.wf.frontier_fits.of_le hfr_t) hpost.outside
  set pcx := mkSlotPayloadCtx c U V w k n_max base
  set frp := mkFRTablesParams c w n_max base
  let iFin : Fin (bktTableCells #items + 2) := ⟨h + 2, Nat.add_lt_add_right hh 2⟩
  have hrd := (framedTriple_readSubChunkGen (hv.mono hpost.frontier_eq.ge) (hfr' hfr_rep) A hfitA
    iFin).mono (Q' := fun r t' => r = A.data iFin ∧ t' = t) le_rfl fun _ _ x => ⟨x.2, x.1⟩
  simp only [extractMode2StepProg, pure_bind, show pcx.frp = frp from rfl,
    show frp.base = base from rfl, show h < frp.b from show h < bfr n_max by omega, ↓reduceIte]
  refine FramedTriple.read_bind (c := 4 + 4) (by wram_omega) ?_
  framed_triple_step
  have hsame (f : ∀ q ∈ items, q.1 ≠ skipR → hOf q ≠ h) : P h = P (h + 1) := Finset.ext fun q => by
    simp only [P, mode2Pref, mem_filter]
    exact ⟨fun ⟨hq, hl⟩ => ⟨hq, Nat.lt_succ_of_lt hl⟩, fun ⟨⟨hq, hn'⟩, hl⟩ =>
      ⟨⟨hq, hn'⟩, (eq_or_lt_of_le (Nat.le_of_lt_succ hl)).resolve_left (f q hq hn')⟩⟩
  by_cases hex : ∃ p ∈ items, hOf p = h
  · obtain ⟨p₀, hp₀, hp₀h⟩ := hex
    have hc (q) (hq : q ∈ items) (hqh : hOf q = h) : A.data iFin = 1 + (sPref ^^^ q.1) :=
      Eq.trans (b := A.data ⟨hOf q + 2, Nat.add_lt_add_right (Nat.and_two_pow_sub_one_lt _ _) 2⟩)
        (congrArg A.data (Fin.ext (congrArg (· + 2) hqh.symm))) (hA.cell_hit q hq)
    have huniq (q) (hq : q ∈ items) (hqh : hOf q = h) : q = p₀ := hent.slot_inj q hq p₀ hp₀ (by
      simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using
        congrArg (sPref ^^^ ·) (Nat.add_left_cancel ((hc q hq hqh).symm.trans (hc p₀ hp₀ hp₀h))))
    have hnot : p₀ ∉ P h := fun hm => (mem_filter.mp hm).2.ne hp₀h
    have hcnt : cnt < bktCapKick n_max := hpost.cnt_eq.trans_lt ((card_lt_card
      ⟨(filter_subset _ _).trans (filter_subset _ _), fun hs => hnot (hs hp₀)⟩).trans_le
      hent.card_le)
    have hpref : (if p₀.1 = skipR then P h else insert p₀ (P h)) = P (h + 1) := by
      split_ifs with hsk
      · exact hsame fun q hq hn' he => hn' ((congrArg Prod.fst (huniq q hq he)).trans hsk)
      · refine Finset.ext fun q => ?_
        simp only [P, mode2Pref, mem_insert, mem_filter]
        exact ⟨fun x => x.elim (fun he => ⟨⟨he.symm ▸ hp₀, he.symm ▸ hsk⟩,
            (congrArg hOf he).trans_lt (hp₀h.trans_lt (Nat.lt_succ_self h))⟩)
            fun ⟨a, b⟩ => ⟨a, Nat.lt_succ_of_lt b⟩,
          fun ⟨⟨hq, hn'⟩, hl⟩ => (eq_or_lt_of_le (Nat.le_of_lt_succ hl)).elim
            (fun he => .inl (huniq q hq he)) fun hl' => .inr ⟨⟨hq, hn'⟩, hl'⟩⟩
    simp only [hc p₀ hp₀ hp₀h, show 1 + (sPref ^^^ p₀.1) ≠ 0 by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
    exact FramedTriple.call (maybeAppendSlot_framedTriple hth hn hfr_tot hfc hent.sPref_lt
      (hent.slot_lt p₀ hp₀) hnot hcnt hpost) subset_rfl (c₂ := 0)
      fun _ _ hp _ => .pure ⟨rfl, hp.of_eq hpref⟩
  · simp only [show A.data iFin = 0 from hA.cell_zero h hh fun p a b => hex ⟨p, a, b⟩, ↓reduceIte]
    exact .pure ⟨rfl, hpost.of_eq (hsame fun p hp _ he => hex ⟨p, hp, he⟩)⟩

/-- `Memory.FramedTriple` specification (`cost ≤ 9 * bktTableCells #items + 14`, frame
`Aux27Footprint`) for `extractSPrefSlotsProg`: extracts the filtered resident set
`items.filter (fun p => p.1 ≠ skipR)` into `AuxRegion 27[z2PageCells n_max .. z2PageCells n_max +
cnt)` and returns `cnt`. -/
theorem extractSPrefSlotsProg_framedTriple {c U V w k n_max base fc sPref skipR : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {s₀ : Memory.State}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfr_tot : base + totalSpace (largeParams c U V w k n_max) ≤ s₀.frontier)
    (hwf : Memory.WellFormed w s₀)
    (hfr_rep : FRTablesRep (mkFRTablesParams c w n_max base) s₀.mem)
    {sPrefArr : ℕ → MiniArray ℕ (baseSubChunk n_max)}
    (hvba_rep : VarBitArrayRep (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base))
      sPrefArr s₀.mem)
    (hfc : fc < totalCubbies n_max)
    {items : Finset (ℕ × Fin U)}
    (hent : SPrefEntryRep c U n_max θ sPref items
      ((sPrefArr ((fc * cubbySize n_max + sPref) / baseSubChunk n_max)).read
        ⟨(fc * cubbySize n_max + sPref) % baseSubChunk n_max,
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩)) :
    Memory.FramedTriple w s₀
      (extractSPrefSlotsProg ⟨fc, sPref, skipR, mkSlotPayloadCtx c U V w k n_max base⟩)
      (9 * bktTableCells #items + 14)
      (Aux27Footprint (mkSlotRouterCtx c w n_max base))
      (ExtractSPrefPost c U w n_max base fc (items.filter fun p => p.1 ≠ skipR) s₀) := by
  have ⟨hsPref, hfit⟩ := And.intro hent.sPref_lt (hwf.frontier_fits.of_le hfr_tot)
  obtain ⟨_, hv, _, _⟩ := sPrefVBAPre_mkSlotPayloadCtx hth hn hfit hfr_tot
  have hemp : ExtractSPrefPost c U w n_max base fc ∅ s₀ 0 s₀ :=
    ⟨hwf, rfl, fun _ _ => rfl, rfl, Equiv.equivOfIsEmpty (Fin 0) _, fun j => Fin.elim0 j⟩
  set pcx := mkSlotPayloadCtx c U V w k n_max base
  set wE := (sPrefArr ((fc * cubbySize n_max + sPref) / baseSubChunk n_max)).read
    ⟨(fc * cubbySize n_max + sPref) % baseSubChunk n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have hrd := (srReadSPrefEntryProg_framedTriple hth hn hfit hfr_tot hfr_rep hvba_rep hfc
    hsPref).mono (Q' := fun r t => r = wE ∧ t = s₀) le_rfl fun _ _ x => ⟨x.2, x.1⟩
  simp only [extractSPrefSlotsProg, pure_bind, show fc < pcx.rc.numCubbies from hfc,
    show 1 <<< (6 * pcx.rc.ell) = cubbySize n_max from Nat.one_shiftLeft _, hsPref,
    show pcx.frp = mkFRTablesParams c w n_max base from rfl, ↓reduceIte]
  rw [show 9 * bktTableCells #items + 14 = 10 + (4 + 9 * bktTableCells #items) by omega]
  framed_triple_step
  by_cases hc0 : #items = 0
  · simp only [hent.mode0 hc0, card_eq_zero.mp hc0, filter_empty, ↓reduceIte]
    exact .pure hemp
  by_cases hc1 : #items = 1
  · obtain ⟨⟨r₀, u₀⟩, hsing⟩ := card_eq_one.mp hc1
    have ⟨hne0, hand1, hsh1⟩ : 1 + 2 * (sPref ^^^ r₀) ≠ 0 ∧ (1 + 2 * (sPref ^^^ r₀)) &&& 1 = 1 ∧
        (1 + 2 * (sPref ^^^ r₀)) >>> 1 = sPref ^^^ r₀ := by
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, pow_one]
      omega
    simp only [hent.mode1 r₀ u₀ hsing, hne0, hand1, hsh1, ↓reduceIte]
    exact (maybeAppendSlot_framedTriple (p := (r₀, u₀)) hth hn hfr_tot hfc hsPref
      (hent.slot_lt _ (hsing ▸ mem_singleton_self _)) (notMem_empty _)
      (Nat.add_pos_right _ (by decide)) hemp).mono (Nat.le_add_right _ _) fun _ _ hp =>
      hp.of_eq (by simp only [hsing, filter_singleton, insert_empty, ne_eq, ite_not])
  obtain ⟨hcl1, _, hT_eq, _, _, A, hA, _, hfit5⟩ := sPrefMode2_extract hth hent (by omega)
  have hfitA : bktTableCells #items + 2 + nibblePref A (bktTableCells #items + 2) ≤ bfr n_max := by
    omega
  let u : Mode2UnpackOut := ⟨Nat.clog 2 #items, bktTableCells #items, packDelim4 A, packData4 A⟩
  have hu := (unpackMode2WordsProg_framedTriple (frp := mkFRTablesParams c w n_max base) hv hfr_rep
    hcl1 hT_eq A hfitA).mono (Q' := fun r t => r = u ∧ t = s₀) le_rfl fun _ _ x => ⟨x.2, x.1⟩
  simp only [hA.word_eq, (packMode2Word_pos _ A).ne', packMode2Word_and_one, Nat.zero_ne_one,
    ↓reduceIte]
  framed_triple_step
  let P := mode2Pref skipR (kickMinValidSalt c U n_max 25 θ (items.image Prod.snd)) θ items
  unfold extractMode2IterProg
  refine FramedTriple.call (Memory.FramedTriple.iterate (w := w) (s := s₀) (c := 9) (a₀ := (0, 0))
    (n := bktTableCells #items) (S := Aux27Footprint (mkSlotRouterCtx c w n_max base))
    (body := extractMode2StepProg) (safe := fun _ _ _ => True) (d := (⟨fc, sPref, skipR, pcx⟩, u))
    (Q := fun st t => ExtractSPrefPost c U w n_max base fc (P (bktTableCells #items)) s₀ st.2 t)
    (fun i st t => st.1 = i ∧ ExtractSPrefPost c U w n_max base fc (P i) s₀ st.2 t)
    ⟨rfl, hemp.of_eq (Eq.symm (filter_false_of_mem fun _ _ => Nat.not_lt_zero _))⟩
    (fun i hi ⟨h, cnt⟩ t ⟨hh, hp⟩ _ => ⟨trivial, by
      obtain rfl : h = i := hh
      exact extractMode2Step_framedTriple hth hn hfr_tot hv hfr_rep hfc hent hA hfitA hi hp⟩)
    fun _ _ ⟨_, hp⟩ _ => hp).2 subset_rfl (c₂ := 0) fun _ _ hp _ =>
    .pure (hp.of_eq (filter_true_of_mem fun _ _ => Nat.and_two_pow_sub_one_lt _ _))

attribute [irreducible] extractSPrefSlotsProg

/-! ### 4. Closed source-level non-vacuity witness -/

/-- Closed source-level non-vacuity witness on the all-zero `SaltBuildEnv.exists_init_witness`
arena: checks `ExtractSPrefPre` (via `extractSPrefPre_mkSlotPayloadCtx`), exercises
`extractSPrefSlotsProg_framedTriple` on the empty Mode-0 bucket at slot `0`, writes the Mode-1
singleton `{(1, 0)}` (word `3`) at slot `0` via `srWriteSPrefEntryProg_framedTriple` while
preserving `FRTablesRep`, and on the resulting state exercises both the Mode-1 kept branch
(`skipR = 0`, verifying `cnt = 1`, staged cell `1`, and unchanged `vbaActivePageCount` via
`sPrefActivePageCount_congr_outside_aux27`) and the Mode-1 skipped branch (`skipR = 1`, verifying
`cnt = 0`). Does not invoke native compiled execution, out-of-bounds guard-failure branches, or a
collision-free multi-key (`m ≥ 2`) Mode-2 bucket under `Seed 25`. -/
private example :
    let n_max := kickThreshold 1
    let w := 2 * bMinKick 1 + 100
    let pcx := mkSlotPayloadCtx 1 n_max n_max w 1 n_max 0
    let vp := sPrefVBAParams pcx
    let u₀ : Fin n_max := ⟨0, Nat.two_pow_pos _⟩
    ∃ s₀ s₁ : Memory.State,
      ExtractSPrefPre w pcx s₀ ∧ ExtractSPrefPre w pcx s₁ ∧
      Memory.FramedTriple w s₀ (extractSPrefSlotsProg ⟨0, 0, 0, pcx⟩) (9 * bktTableCells 0 + 14)
        (Aux27Footprint (mkSlotRouterCtx 1 w n_max 0))
        (fun cnt t => ExtractSPrefPost 1 n_max w n_max 0 0 ∅ s₀ cnt t ∧ cnt = 0) ∧
      Memory.FramedTriple w s₁ (extractSPrefSlotsProg ⟨0, 0, 0, pcx⟩) (9 * bktTableCells 1 + 14)
        (Aux27Footprint (mkSlotRouterCtx 1 w n_max 0))
        (fun cnt t => ExtractSPrefPost 1 n_max w n_max 0 0 {(1, u₀)} s₁ cnt t ∧ cnt = 1 ∧
          readPacked (0 + offAuxRegion 1 w n_max 27) (ptrBits n_max) w t.mem (z2PageCells n_max) =
            1 ∧ vbaActivePageCount vp t.mem = vbaActivePageCount vp s₁.mem) ∧
      Memory.FramedTriple w s₁ (extractSPrefSlotsProg ⟨0, 0, 1, pcx⟩) (9 * bktTableCells 1 + 14)
        (Aux27Footprint (mkSlotRouterCtx 1 w n_max 0))
        (fun cnt t => ExtractSPrefPost 1 n_max w n_max 0 0 ∅ s₁ cnt t ∧ cnt = 0) := by
  intro n w pcx vp u₀
  let θ := extractSeedPrefix 0 1 n w n 32 (fun _ => 0)
  have hth : kickThreshold 1 ≤ n := le_rfl
  have hn : n < 2 ^ w :=
    Nat.pow_lt_pow_right Nat.one_lt_two (show bMinKick 1 < 2 * bMinKick 1 + 100 by omega)
  obtain ⟨s₀, hwf₀, hfr, hfr_r, _, _, _, hsp, _, _⟩ :=
    SaltBuildEnv.exists_init_witness (fun _ => 0) (fun _ => Nat.two_pow_pos _) (fun _ _ => rfl)
  have hfr0 : 0 + totalSpace (largeParams 1 n n w 1 n) ≤ s₀.frontier :=
    ((Nat.zero_add _).trans hfr.symm).le
  have hpre₀ := extractSPrefPre_mkSlotPayloadCtx hth hn (hwf₀.frontier_fits.of_le hfr0) hfr0
  have hell : 65 ≤ Dynamic.logLogFactor n := sixtyFive_le_logLogFactor hth
  obtain ⟨_, hG8, _, _⟩ := baseSubChunk_bounds hell
  have hq : vbaActivePageCount vp s₀.mem + 2 * Dynamic.logLogFactor n + 64 ≤ vp.maxPages :=
    vbaActivePages_add_two_ell_le_slicePages (U := n) (V := n) (k := 1) hth hpre₀.vba.1 hsp rfl
      le_rfl (show 6 * Dynamic.logLogFactor n + 40 ≤ baseSubChunk n by omega)
      (by simp only [nibblePref_init_zero, sum_const_zero, Nat.mul_zero, Nat.zero_le])
  have hfc0 : 0 < totalCubbies n :=
    Nat.mul_pos (Nat.two_pow_pos _) (cubbiesPerFac_bounds hth).bot_lt
  have h1c : 1 < cubbySize n := Nat.one_lt_two_pow (show 6 * Dynamic.logLogFactor n ≠ 0 by omega)
  have hm1 : SPrefEntryRep 1 n n θ 0 {(1, u₀)} 3 := by
    rw [show (3 : ℕ) = 1 + 2 * (0 ^^^ 1) by decide]
    exact sPrefEntryRep_singleton θ u₀ (Nat.two_pow_pos _) h1c
  let arr₀ : ℕ → MiniArray ℕ (baseSubChunk n) := fun _ => MiniArray.init 0
  let arr₁ := Function.update arr₀ 0 ((arr₀ 0).write ⟨0, Nat.two_pow_pos _⟩ 3)
  have hwr := srWriteSPrefEntryProg_framedTriple (sPrefArr := arr₀) (newVal := 3) hth hn
    hfr0 hwf₀ hfr_r hsp hfc0 (Nat.two_pow_pos _) (show vbaActivePageCount vp s₀.mem + 1 ≤
      vp.maxPages by omega) (sPrefSubChunk_write_fit hth _ _ (fun _ _ => Nat.zero_le _)
      (sPrefEntry_nibbleSize_le hth hm1))
  simp only [Nat.zero_mul, Nat.zero_add, Nat.zero_div, Nat.zero_mod] at hwr
  obtain ⟨_, s₁, _, _, _, _, hpost⟩ := hwr.exists_eq
  obtain ⟨hfr_eq, hmem1, _⟩ := hpost.mod
  have hfr_r1 : FRTablesRep pcx.frp s₁.mem := FRTablesRep.congr hpre₀.vba.1.w_pos hfr_r fun a ha =>
    (hmem1 a fun hin => by
      have hb := frp_allRegion_bounds_mkSlotPayloadCtx hth hn ha
      have hph : (largeParams 1 n n w 1 n).hSpace = offAuxRegion 1 w n 32 := rfl
      simp only [vbaOwnedWords, sPrefVBAParams, mkSlotPayloadCtx, mkFRTablesParams,
        mkSlotRouterCtx, SlotRouterCtx.offReg, Set.mem_union, Set.mem_Ico] at hin
      wram_omega).symm
  have hex1 (sk : ℕ) := extractSPrefSlotsProg_framedTriple (sPref := 0) (skipR := sk) (θ := θ)
    (items := {(1, u₀)}) hth hn (hfr0.trans_eq hfr_eq.symm) hpost.wf hfr_r1 (sPrefArr := arr₁)
    hpost.rep hfc0 (by
      simp only [Nat.zero_mul, Nat.zero_add, Nat.zero_div, Nat.zero_mod]
      simpa only [arr₁, Function.update_self, MiniArray.read_write_same] using hm1)
  have hex0 := extractSPrefSlotsProg_framedTriple (skipR := 0) hth hn hfr0 hwf₀ hfr_r hsp hfc0
    (sPrefEntryRep_empty θ (Nat.two_pow_pos _))
  have ⟨hk, hs⟩ := And.intro (hex1 0) (hex1 1)
  rw [card_empty, filter_empty] at hex0
  rw [card_singleton, filter_singleton, ite_eq_left (show (1, u₀).1 ≠ 0 from Nat.one_ne_zero)] at hk
  rw [card_singleton, filter_singleton,
    ite_eq_right (show ¬(1, u₀).1 ≠ 1 from fun h => h rfl)] at hs
  refine ⟨s₀, s₁, hpre₀, hpre₀.mono hfr_eq.symm.le,
    hex0.mono le_rfl fun _ _ hp => ⟨hp, hp.cnt_eq.trans card_empty⟩,
    hk.mono le_rfl fun _ _ hp => ⟨hp, hp.cnt_eq.trans (card_singleton _), ?_,
      sPrefActivePageCount_congr_outside_aux27 hth hn (hwf₀.frontier_fits.of_le hfr0) hp.outside⟩,
    hs.mono le_rfl fun _ _ hp => ⟨hp, hp.cnt_eq.trans card_empty⟩⟩
  obtain ⟨e, he⟩ := hp.staged
  let j : Fin #({(1, u₀)} : Finset (ℕ × Fin n)) := ⟨0, (card_singleton (1, u₀)).symm ▸ Nat.one_pos⟩
  simpa only [show j.val = 0 from rfl, Nat.add_zero, Nat.zero_mul, Nat.zero_add,
    mem_singleton.mp (e j).property] using he j

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
