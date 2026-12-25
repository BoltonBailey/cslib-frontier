/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltBuildProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltRouterBaseProg
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Zone-1 Salted Preferred-Slot Router Mode-2 Builder and Packer (`SaltRouterPackProg`)

This module implements `packAndWriteMode2Prog`, the deterministic Word-RAM subroutine that builds,
packs, and installs a canonical Mode-2 salted mini-table entry for a multi-item `(fc, sPref)` bucket
(`2 ≤ m ≤ bktCapKick n_max`) of the Zone-1 preferred-slot router (`sPrefVBAParams`, `instIdx = 1`,
`AuxRegions 20..22`, `Seed 25`) in the large-capacity quotiented `k`-kick tree
(`kickThreshold c ≤ n_max`, [BenderFarachColtonKuszmaulKuszmaulLiu2022], `arXiv:2111.00602v2`,
Sections 4.2–4.3 and 5.1–5.3).

Given `m` global Zone-1 slot indices staged in
`AuxRegion 27[z2PageCells n_max, z2PageCells n_max + m)`:

* Computes `lg = Nat.log 2 (m - 1)` via `log2SmallGenProg` (`cost ≤ 4`), checks the power-of-two
  bracket `2 ^ lg < m ≤ 2 ^ (lg + 1)` together with `lg < ell` and `T + 2 < bfr n_max` to recover
  `cLog = Nat.clog 2 m`, `tExp = bktTableExp m`, and `T = bktTableCells m`.
* Runs `buildSaltedTableGenProg` at `Seed 25` to find `minS = kickMinValidSalt` and populate
  `AuxRegion 27[0, T)` with `0` (empty) or `1 + (fc * cubbySize n_max + r)` (occupied).
* Initializes the all-zero `(T + 2)`-entry `MiniArray`, splices header `(m, minS)` at indices `0`
  and `1` (`cost ≤ 16`), and folds over `h ∈ [0, T)` via `forRangeFoldProg` (`cost ≤ 10 * T`),
  reading `AuxRegion 27[h]` and splicing `1 + (sPref ^^^ ((raw - 1) &&& (cubbySize n_max - 1)))` at
  `h + 2` whenever `raw ≠ 0`.
* Repacks `(delim, data)` into `packMode2Word cLog A` via `repackMode2WordProg` (`cost ≤ 2`) and
  writes it to `sPrefVBAParams` at `fc * cubbySize n_max + sPref` via `srWriteSPrefEntryProg`
  (`cost ≤ 94`).

The total memory cost is at most
`(minS + 1) * (4 * bktTableCells m + m * (29 * singleEvalCost c + 73) + 1) + 10 * bktTableCells m
+ 116` over `Aux27Footprint ∪ vbaOwnedWords (sPrefVBAParams pcx)`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SPrefOrAux27Modifies`: two-phase modification
  predicate composing an `AuxRegion 27` scratch transition with `VBAModifiesOnly` on
  `sPrefVBAParams`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.Mode2BuildWriteInput`,
  `mode2BuildWriteInputWords`: flat `60`-word input record `(fc, sPref, m, sMax, pcx, qenv)` (with
  `WordEncoding` instance).
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.Mode2BuildWriteEnv`: static large-regime
  parameter envelope tying `(pcx, qenv, sMax)` to a canonical `largeParams` arena.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.Mode2BuildWritePost`: named postcondition
  recording `Memory.WellFormed`, `SPrefOrAux27Modifies`, the updated `VarBitArrayRep` and
  `SPrefEntryRep` witness, and the `+ 1` `vbaActivePageCount` bound.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.packAndWriteMode2Prog`: non-exposed irreducible
  Mode-2 salted-table builder, `MiniArray` packer, and `sPrefVBAParams` writer.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizes_packAndWriteMode2`: uniform
  parameter-free `Realizes .exact` (`¬ReadsWidth`, zero auxiliary local work) certificate for
  `packAndWriteMode2Prog` under `Mode2BuildWriteEnv` and `SlotPayloadPre`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.packAndWriteMode2Prog_framedTriple`:
  `Memory.FramedTriple` specification over `Aux27Footprint ∪ vbaOwnedWords (sPrefVBAParams pcx)`
  establishing `Mode2BuildWritePost` when `2 ≤ #items ≤ bktCapKick n_max` and a collision-free
  `Seed 25` salt exists below `sMaxKick c n_max`.

## Implementation notes

* `packAndWriteMode2Prog` provides `Realizes .exact` (rather than `RealizesBounded .exact`) because
  `realizes_buildSaltedTableGen` provides `Realizes .exact`. The private cell-packing loop therefore
  uses `forRangeFoldProg` directly; each iteration opens unconditionally with `readPackedGenProg`
  (`memoryCost = 2`), discharging the per-step query-cost premise without a dummy `Memory.read`.
* `Mode2BuildWriteEnv` and `SlotPayloadPre` omit all representation invariants (`FRTablesRep`,
  `SeedPrefixRep`, `VarBitArrayRep`, `SPrefEntryRep`); the runtime bracket guard on
  `log2SmallGenProg` certifies `tExp = bktTableExp d.m` for `SaltBuildEnv` without assuming
  `FRTablesRep`, and `VBAPre w (sPrefVBAParams d.pcx) s ∧ d.pcx.frp.base + 32 ≤ s.frontier` is
  derived from `SlotPayloadPre` and `sPrefVBAEnv_mkSlotPayloadCtx`.
* `packAndWriteMode2Prog_framedTriple` reuses `SaltBuildPre` directly (callers satisfy `hpre.hmCap`
  from `hmCap.trans (bktCapKick_le_z2CapKick hth)`), derives arena address fit from
  `hpre.hwf.frontier_fits` and `hpre.hfr_tot`, derives intra-cubby slot injectivity from
  `hpre.hscr` and `decodeKey_encodeKey`, takes key injectivity from `hpre.hkeys_inj`, and restricts
  `hsub_nib` to sibling entries `j ≠ inSc`.
* A closed source-level `private example` builds on `SaltBuildEnv.exists_init_witness` with an
  all-zero initial memory: it checks `Mode2BuildWriteEnv` and `SlotPayloadPre`, writes raw cell `2`
  (encoding global slot `1`) at `AuxRegion 27[0]` to form `s₁`, preserves `FRTablesRep`,
  `VarBitArrayRep`, and `vbaActivePageCount` via `slotDecodeInvs_of_outside_aux27` and
  `sPrefActivePageCount_congr_outside_aux27`, exercises the private `packMode2WordsProg` framed
  triple at `m = 2, minS = 0, sPref = 0` on `s₁` (checking header cell `0` holds `2`, occupied cell
  `2` holds `2`, and empty cell `3` holds `0`), and writes the Mode-1 singleton `{(1, 0)}` (word
  `1 + 2 * (0 ^^^ 1) = 3`) on `s₁` via `srWriteSPrefEntryProg_framedTriple` to witness
  `Mode2BuildWritePost` (including `SPrefOrAux27Modifies`). It does not invoke native compiled
  execution, guard-failure branches, or `packAndWriteMode2Prog_framedTriple` end-to-end on a
  collision-free multi-key (`m ≥ 2`) bucket under `Seed 25` (since `exists_init_witness` zeroes
  `Seed 25`).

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

/-! ### 1. Framing predicate, input encoding, and safety envelope -/

/-- Two-phase modification predicate for Zone-1 preferred-slot router updates: an initial
`AuxRegion 27` scratch phase reaching a well-formed intermediate state `s₁` with unchanged frontier
and unbounded equality outside `Aux27Footprint pcx.rc`, followed by a
`VBAModifiesOnly (sPrefVBAParams pcx)` update from `s₁` to `s'`. -/
@[expose] def SPrefOrAux27Modifies (w : ℕ) (pcx : SlotPayloadCtx)
    (s s' : Memory.State) : Prop :=
  ∃ s₁ : Memory.State,
    Memory.WellFormed w s₁ ∧
    s₁.frontier = s.frontier ∧
    (∀ a ∉ Aux27Footprint pcx.rc, s₁.mem a = s.mem a) ∧
    VBAModifiesOnly (sPrefVBAParams pcx) s₁ s'

/-- Flat input record `(fc, sPref, m, sMax, pcx, qenv)` for `packAndWriteMode2Prog`. -/
structure Mode2BuildWriteInput where
  /-- Flat cubby index `fc < totalCubbies n_max`. -/
  fc : ℕ
  /-- Preferred intra-cubby slot `sPref < cubbySize n_max`. -/
  sPref : ℕ
  /-- Staged bucket cardinality `m` (`2 ≤ m ≤ bktCapKick n_max`). -/
  m : ℕ
  /-- Salt search limit `sMax = sMaxKick c n_max`. -/
  sMax : ℕ
  /-- Slot-payload runtime context. -/
  pcx : SlotPayloadCtx
  /-- Quotienting runtime environment (`Seeds 0..31`). -/
  qenv : QEnv

/-- Explicit `60`-word register encoding of `Mode2BuildWriteInput`. -/
word_enc_structure mode2BuildWriteInputWords : Mode2BuildWriteInput where
  fc : wordWords,
  sPref : wordWords,
  m : wordWords,
  sMax : wordWords,
  pcx : slotPayloadCtxWords,
  qenv : encQEnv

instance : WordEncoding Mode2BuildWriteInput := ⟨60, mode2BuildWriteInputWords⟩

/-- Static large-regime parameter envelope tying `(pcx, qenv, sMax)` to a canonical `largeParams`
arena whose `base + totalSpace` fits in `w` bits. Parameterized independently of
`Mode2BuildWriteInput` so callers wrapping `packAndWriteMode2Prog` can share it directly. -/
inductive Mode2BuildWriteEnv (w : ℕ) (pcx : SlotPayloadCtx) (qenv : QEnv) (sMax : ℕ) : Prop
  /-- Construct a `Mode2BuildWriteEnv` witness from valid large-regime parameters. -/
  | mk (c U V k n_max base : ℕ)
      (hth : kickThreshold c ≤ n_max)
      (hn : n_max < 2 ^ w)
      (hnU : n_max ≤ U)
      (hU : U ≤ 2 ^ w)
      (hV : V ≤ 2 ^ w)
      (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
      (hpcx : pcx = mkSlotPayloadCtx c U V w k n_max base)
      (hqenv : qenv = mkQEnv c U w k n_max base)
      (hsm : sMax = sMaxKick c n_max)

private theorem bktTableExp_of_pow_bracket {m lg : ℕ} (hm2 : 2 ≤ m)
    (hlo : 2 ^ lg < m) (hhi : m ≤ 2 ^ (lg + 1)) :
    lg + 1 = Nat.clog 2 m ∧ 3 * (lg + 1) + 2 = bktTableExp m ∧
      2 ^ (3 * (lg + 1) + 2) = bktTableCells m := by
  have hcl : lg + 1 = Nat.clog 2 m := le_antisymm
    ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hlo)
    ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hhi)
  have hte : 3 * (lg + 1) + 2 = bktTableExp m := by rw [hcl, bktTableExp, max_eq_left hm2]
  exact ⟨hcl, hte, congrArg (2 ^ ·) hte⟩

private theorem sPrefWritePre_of_payload {w : ℕ} {pcx : SlotPayloadCtx} {s : Memory.State}
    (henv : VBAEnv w (sPrefVBAParams pcx)) (hpay : SlotPayloadPre w pcx s) :
    VBAPre w (sPrefVBAParams pcx) s ∧ pcx.frp.base + 32 ≤ s.frontier := by
  obtain ⟨⟨hrc, _, _, hbase, _, _, _⟩, hv, haAux, _, _, _, haMeta⟩ := hpay
  have hoff := hrc.offAux0_ge
  have hdiv := Nat.div_le_div_right (c := w) (show (1 + 1) * pcx.dims.maxPages *
      vbaPageBits pcx.rc.ell ≤ 3 * pcx.dims.maxPages * vbaPageBits pcx.rc.ell by
    rw [Nat.mul_assoc, Nat.mul_assoc]
    omega)
  refine ⟨⟨henv, hv, ?_, ?_⟩, by omega⟩
  · simp only [sPrefVBAParams, SlotRouterCtx.offReg]
    omega
  · simp only [sPrefVBAParams]
    omega

/-! ### 2. Word-RAM programs and `Realizes .exact` compilation -/

private def PackCellsPre (w : ℕ) (pcx : SlotPayloadCtx) (sPref : ℕ) (s : Memory.State) : Prop :=
  VBAEnv w (sPrefVBAParams pcx) ∧ pcx.frp.Valid s.frontier ∧ pcx.rc.ptrB ≤ w ∧
    sPref < 2 ^ (6 * pcx.rc.ell) ∧
    ∃ N, 2 ^ (6 * pcx.rc.ell + 2) ≤ N ∧
      Fits w (pcx.rc.base + pcx.rc.offReg 27 + packedWords N pcx.rc.ptrB w)

private def spliceMode2CellBody :
    ((SlotPayloadCtx × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((pcx, sPref), h), (delim, data)) => do
    let rc := pcx.rc
    let off27 ← pure (rc.offAux0 + 27 * rc.regWords)
    let raw ← readPackedGenProg (((rc.base, off27), (rc.ptrB, pcx.frp.w)), h)
    if raw = 0 then
      pure (delim, data)
    else
      let e6 ← pure (6 * rc.ell)
      let cubSz ← pure (1 <<< e6)
      let maskCub ← pure (cubSz - 1)
      let raw1 ← pure (raw - 1)
      let r ← pure (raw1 &&& maskCub)
      let xVal ← pure (sPref ^^^ r)
      let entry ← pure (1 + xVal)
      let h2 ← pure (h + 2)
      spliceSubChunkGenProg ⟨⟨pcx.frp, delim, data, h2⟩, entry⟩

private theorem realizes_spliceMode2CellBody :
    Realizes .exact spliceMode2CellBody WordEncoding.encode WordEncoding.encode
      (fun w (((pcx, sPref), hIdx), _) s =>
        PackCellsPre w pcx sPref s ∧ hIdx < 2 ^ (6 * pcx.rc.ell + 2))
      (fun _ _ => 0) := by
  unfold spliceMode2CellBody
  realize [realizes_readPackedGen, realizesBounded_spliceSubChunkGen.toRealizes]
  all_goals
    rcases d with ⟨⟨⟨pcx, sPref⟩, hIdx⟩, ⟨delim, data⟩⟩
    dsimp only at *
    obtain ⟨⟨henv, hv, hptr, hsp, N, hN, hfit27⟩, hh⟩ := h
    obtain ⟨hwEq, _, _, _, _, _, _, _, _⟩ := sPref_arith_of_env henv
    have hf27 : pcx.rc.base + (pcx.rc.offAux0 + 27 * pcx.rc.regWords) +
        packedWords N pcx.rc.ptrB w < 2 ^ w := hfit27
    try simp only [Nat.one_shiftLeft] at *
    try unfold Fits
  all_goals first
    | exact ⟨N, hwEq.symm, by omega, hptr, by omega, hf27⟩
    | exact hv
    | omega
    | exact (Nat.xor_lt_two_pow hsp (Nat.and_two_pow_sub_one_lt _ _)).trans (by omega)
    | exact (Nat.add_lt_add_left (Nat.xor_lt_two_pow hsp (Nat.and_two_pow_sub_one_lt _ _))
        1).trans_le (by omega)

private def packMode2WordsProg :
    (SlotPayloadCtx × ℕ) × ((ℕ × ℕ) × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((pcx, sPref), ((m, minS), T)) => do
    let G_A ← pure (T + 2)
    let powG ← pure (1 <<< G_A)
    let delim0 ← pure (powG - 1)
    let c0 ← pure 0
    let c1 ← pure 1
    let w1 ← spliceSubChunkGenProg ⟨⟨pcx.frp, delim0, c0, c0⟩, m⟩
    let w2 ← spliceSubChunkGenProg ⟨⟨pcx.frp, w1.1, w1.2, c1⟩, minS⟩
    forRangeFoldProg spliceMode2CellBody (pcx, sPref) T w2

private theorem realizes_packMode2Words :
    Realizes .exact packMode2WordsProg WordEncoding.encode WordEncoding.encode
      (fun w ((pcx, sPref), ((_, _), T)) s =>
        PackCellsPre w pcx sPref s ∧ T + 2 < pcx.frp.b ∧ T ≤ 2 ^ (6 * pcx.rc.ell + 2))
      (fun _ _ => 0) := by
  have hfold := realizes_forRangeFoldProg realizes_spliceMode2CellBody
    fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ _ => by
      simp only [spliceMode2CellBody, pure_bind]
      rw [memoryCost_bind', memoryCost_readPackedGen]
      omega
  unfold packMode2WordsProg
  realize [realizesBounded_spliceSubChunkGen.toRealizes, hfold]
  all_goals
    rcases d with ⟨⟨pcx, sPref⟩, ⟨⟨m, minS⟩, T⟩⟩
    dsimp only at *
    obtain ⟨⟨henv, hv, hptr, hsp, hfit27⟩, hGA, hT⟩ := h
    obtain ⟨_, _, _, _, _, _, _, _, _⟩ := sPref_arith_of_env henv
    try simp only [Nat.one_shiftLeft] at *
    try unfold Fits
  all_goals first
    | refine hv.mono ?_
    | refine forRangeFoldSafe_of_inv (fun _ _ t => s.frontier ≤ t.frontier) ?_
        fun _ hk ⟨_, _⟩ _ hle => ⟨⟨⟨henv, hv.mono hle, hptr, hsp, hfit27⟩, hk.trans_le hT⟩,
          hle.trans (Memory.frontier_le_clientState (w := 0) _ _)⟩
    | exact Nat.one_le_two_pow
    | exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    | omega
  all_goals
    repeat refine le_trans ?_ (Memory.frontier_le_clientState _ _)
    exact le_rfl

/-- Deterministic Word-RAM subroutine that builds the canonical `Seed 25` Mode-2 salted mini-table
for `d.m` (`2 ≤ d.m ≤ bktCapKick n_max`) global Zone-1 slot indices staged in
`AuxRegion 27[z2PageCells .. z2PageCells + d.m)`, packs the resulting `MiniArray` into a Mode-2
router word, and writes it into `sPrefVBAParams` at `d.fc * cubbySize n_max + d.sPref` (returning
`()` without modifying memory when any runtime bounds or `log2SmallGenProg` bracket guard fails). -/
def packAndWriteMode2Prog (d : Mode2BuildWriteInput) : Memory.Prog Unit := do
  let rc := d.pcx.rc
  let bktCap ← pure (4 * rc.ell + 4)
  let e6 ← pure (6 * rc.ell)
  if d.fc < rc.numCubbies ∧ 2 ≤ d.m ∧ d.m ≤ bktCap then
    let cubSz ← pure (1 <<< e6)
    if d.sPref < cubSz then
      let mSub1 ← pure (d.m - 1)
      let lg ← log2SmallGenProg (d.pcx.frp, mSub1)
      if lg < rc.ell then
        let cLog ← pure (lg + 1)
        let tExp ← pure (3 * cLog + 2)
        let loP ← pure (1 <<< lg)
        let hiP ← pure (1 <<< cLog)
        let T ← pure (1 <<< tExp)
        let G_A ← pure (T + 2)
        if G_A < d.pcx.frp.b ∧ loP < d.m ∧ d.m ≤ hiP then
          let c25 ← pure 25
          let minS ← buildSaltedTableGenProg
            ⟨d.pcx, d.qenv, SaltBuildDims.mk d.m tExp T c25 d.sMax⟩
          let wordsT ← packMode2WordsProg ((d.pcx, d.sPref), ((d.m, minS), T))
          let wNew ← repackMode2WordProg ⟨d.pcx.frp, cLog, T, wordsT.1, wordsT.2⟩
          let idx ← pure (d.fc * cubSz + d.sPref)
          srWriteSPrefEntryProg ⟨d.pcx, idx, wNew⟩
        else pure ()
      else pure ()
    else pure ()
  else pure ()

/-- Uniform parameter-free `Realizes .exact` (`¬ReadsWidth`, zero auxiliary local work) certificate
for `packAndWriteMode2Prog` under `Mode2BuildWriteEnv` and `SlotPayloadPre`. -/
theorem realizes_packAndWriteMode2 :
    Realizes .exact packAndWriteMode2Prog mode2BuildWriteInputWords
      (WordEncoding.encode (α := Unit))
      (fun w d s => Mode2BuildWriteEnv w d.pcx d.qenv d.sMax ∧ SlotPayloadPre w d.pcx s)
      (fun _ _ => 0) := by
  unfold packAndWriteMode2Prog
  realize [realizesBounded_log2SmallGen.toRealizes, realizes_buildSaltedTableGen,
    realizes_packMode2Words, realizesBounded_repackMode2Word.toRealizes,
    realizesBounded_srWriteSPrefEntry.toRealizes]
  all_goals
    rcases d with ⟨fc, sPref, m, sMax, pcx, qenv⟩
    dsimp only at *
    obtain ⟨⟨c, U, V, k, n_max, base, hth, hn, hnU, hU, hV, hfit, hpcx, hqenv, hsm⟩, hpay⟩ := h
    have ⟨hspEnv, hbkt, hfit27⟩ : VBAEnv w (sPrefVBAParams pcx) ∧
        4 * pcx.rc.ell + 4 ≤ z2CapKick c n_max ∧ ∃ N, 2 ^ (6 * pcx.rc.ell + 2) ≤ N ∧
          Fits w (pcx.rc.base + pcx.rc.offReg 27 + packedWords N pcx.rc.ptrB w) := by
      rw [hpcx]
      obtain ⟨_, hf27, _, _⟩ := aux27_cap_fit hth hn (fits_hSpace_of_totalSpace hfit)
      exact ⟨sPrefVBAEnv_mkSlotPayloadCtx hth hn hfit, bktCapKick_le_z2CapKick hth,
        _, (Nat.le_add_right _ _).trans (Nat.le_add_right _ _), hf27⟩
    obtain ⟨hvba, hfr32⟩ := sPrefWritePre_of_payload hspEnv hpay
    obtain ⟨_, _, _, _, _, _, _, _, hidx⟩ := sPref_arith_of_env hspEnv
    try simp only [Nat.one_shiftLeft] at *
    try unfold Fits
  all_goals first
    | refine hpay.frpValid.mono ?_
    | refine slotPayloadPre_mono ?_ hpay
    | refine ⟨hspEnv, hpay.frpValid.mono ?_, hpay.env.rcEnv.ptrB_le, by omega, hfit27⟩
    | refine hvba.mono ?_
    | omega
    | refine hfr32.trans ?_
    | (obtain ⟨_, hte, htc⟩ := bktTableExp_of_pow_bracket (m := m)
         (lg := (Memory.spec 0).clientResult s (log2SmallGenProg (pcx.frp, m - 1)))
         (by omega) (by omega) (by omega)
       exact SaltBuildEnv.mk c U V k n_max base hth hn hnU hU hV hfit hpcx hqenv
         (show 2 ≤ m by omega) (show m ≤ z2CapKick c n_max by omega) hte htc
         (show 25 < 32 by decide) hsm)
    | exact Nat.pow_le_pow_right two_pos (by omega)
    | exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    | exact lt_of_le_of_lt (b := 2 ^ (6 * pcx.rc.ell + 2) + 2)
        (Nat.add_le_add_right (Nat.pow_le_pow_right two_pos (by omega)) 2) (by omega)
    | (have := hidx fc (by omega)
       omega)
  all_goals
    repeat refine le_trans ?_ (Memory.frontier_le_clientState _ _)
    exact le_rfl

/-! ### 3. `Memory.FramedTriple` specification -/

/-- Named postcondition for `packAndWriteMode2Prog_framedTriple`: the final state `s'` is
word-bounded, satisfies the two-phase `SPrefOrAux27Modifies` frame relative to `s₀`, stores a new
router word `wNew` at `(fc, sPref)` satisfying `SPrefEntryRep` for `items` while preserving all
other `sPrefArr` entries, and increases `vbaActivePageCount` by at most `1`. -/
structure Mode2BuildWritePost (c U V w k n_max base fc sPref : ℕ)
    (θ : KickSeedPrefix c U n_max 32) (items : Finset (ℕ × Fin U))
    (sPrefArr : ℕ → MiniArray ℕ (baseSubChunk n_max))
    (s₀ : Memory.State) (_ : Unit) (s' : Memory.State) : Prop where
  /-- Output memory state remains word-bounded. -/
  wf : Memory.WellFormed w s'
  /-- Two-phase modification frame: `AuxRegion 27` scratch followed by `sPrefVBAParams` update. -/
  mod : SPrefOrAux27Modifies w (mkSlotPayloadCtx c U V w k n_max base) s₀ s'
  /-- Updated `sPrefVBAParams` representation and `SPrefEntryRep` witness for the new word. -/
  entry :
    let idx := fc * cubbySize n_max + sPref
    let G := baseSubChunk n_max
    let inSc : Fin G := ⟨idx % G, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    ∃ wNew,
      let arr' : ℕ → MiniArray ℕ G :=
        Function.update sPrefArr (idx / G) ((sPrefArr (idx / G)).write inSc wNew)
      VarBitArrayRep (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base)) arr' s'.mem ∧
      SPrefEntryRep c U n_max θ sPref items wNew
  /-- Active `SlotMeta` page count of `sPrefVBAParams` increases by at most one page. -/
  activePageCount_le :
    let vp := sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base)
    vbaActivePageCount vp s'.mem ≤ vbaActivePageCount vp s₀.mem + 1

private def mode2CellAt (c w n_max base sPref : ℕ) (mem : ℕ → ℕ) (h : ℕ) : ℕ :=
  let raw := readPacked (base + offAuxRegion c w n_max 27) (ptrBits n_max) w mem h
  if raw = 0 then 0 else 1 + (sPref ^^^ ((raw - 1) &&& (cubbySize n_max - 1)))

private theorem buildMode2MiniArray_cell {m minS h : ℕ} {cellFn : ℕ → ℕ}
    (hh : h + 2 < bktTableCells m + 2) :
    (buildMode2MiniArray m minS cellFn).data ⟨h + 2, hh⟩ = cellFn h := by
  dsimp only [buildMode2MiniArray]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]

private def prefArray {G : ℕ} (A : MiniArray ℕ G) (k : ℕ) : MiniArray ℕ G :=
  ⟨fun j => if j.val < k then A.data j else 0⟩

private theorem prefArray_splice_ft {frp : FRTablesParams} {s : Memory.State} {G k : ℕ}
    (hv : frp.Valid s.frontier) (hrep : FRTablesRep frp s.mem)
    (A : MiniArray ℕ G) (hfit : G + nibblePref A G ≤ frp.b) (hk : k < G) :
    Memory.FramedTriple frp.w s
      (spliceSubChunkGenProg
        ⟨⟨frp, packDelim4 (prefArray A k), packData4 (prefArray A k), k⟩, A.data ⟨k, hk⟩⟩)
      8 ∅ fun res t =>
        res = (packDelim4 (prefArray A (k + 1)), packData4 (prefArray A (k + 1))) ∧ t = s := by
  have hpf (t : ℕ) : G + nibblePref (prefArray A t) G ≤ frp.b := by
    refine (Nat.add_le_add_left ?_ G).trans hfit
    rw [nibblePref_full_eq_sum, nibblePref_full_eq_sum]
    refine sum_le_sum fun j _ => ?_
    dsimp only [prefArray]
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have hwr : (prefArray A k).write ⟨k, hk⟩ (A.data ⟨k, hk⟩) = prefArray A (k + 1) := by
    dsimp only [prefArray, MiniArray.write]
    refine congrArg MiniArray.mk (funext fun j => ?_)
    rw [Function.update_apply]
    by_cases hj : j = ⟨k, hk⟩
    · subst hj
      simp only [↓reduceIte, Nat.lt_succ_self]
    · have hne : j.val ≠ k := fun h => hj (Fin.ext h)
      rw [ite_eq_right hj]
      split_ifs <;> first | rfl | omega
  have hft := framedTriple_spliceSubChunkGen hv hrep (prefArray A k) ⟨k, hk⟩ (A.data ⟨k, hk⟩)
    (hpf k) (hwr.symm ▸ hpf (k + 1))
  rw [hwr] at hft
  exact hft.mono le_rfl fun _ _ ⟨ht, hr⟩ => ⟨hr, ht⟩

private theorem packMode2Words_framedTriple {c U V w k n_max base sPref m minS : ℕ}
    {s : Memory.State}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
    (hfr_tot : base + totalSpace (largeParams c U V w k n_max) ≤ s.frontier)
    (hv : (mkFRTablesParams c w n_max base).Valid s.frontier)
    (hfr_rep : FRTablesRep (mkFRTablesParams c w n_max base) s.mem)
    (hm_z2 : m ≤ z2CapKick c n_max)
    (hfitA : (bktTableCells m + 2) +
      nibblePref (buildMode2MiniArray m minS (mode2CellAt c w n_max base sPref s.mem))
        (bktTableCells m + 2) ≤ bfr n_max) :
    let A := buildMode2MiniArray m minS (mode2CellAt c w n_max base sPref s.mem)
    Memory.FramedTriple w s
      (packMode2WordsProg ((mkSlotPayloadCtx c U V w k n_max base, sPref),
        ((m, minS), bktTableCells m)))
      (10 * bktTableCells m + 16) ∅
      fun res t => res = (packDelim4 A, packData4 A) ∧ t = s := by
  intro A
  obtain ⟨hpw, _, _, _⟩ := aux27_cap_fit hth hn (fits_hSpace_of_totalSpace hfit)
  have h32 := offAuxRegion_32_le_totalSpace c U V w k n_max
  have ha27 : base + offAuxRegion c w n_max 27 +
      packedWords (z2PageCells n_max + z2CapKick c n_max + 2) (ptrBits n_max) w ≤ s.frontier := by
    change packedWords _ (ptrBits n_max) w ≤ auxRegionWords w n_max at hpw
    wram_omega
  have hT_le := (bktTableCells_le_z2PageCells hth hm_z2).2
  have hA0 : prefArray A 0 = MiniArray.init 0 :=
    congrArg MiniArray.mk (funext fun j => ite_eq_right (Nat.not_lt_zero j.val))
  have hsp0 := prefArray_splice_ft (frp := mkFRTablesParams c w n_max base) hv hfr_rep A hfitA
    (Nat.succ_pos (bktTableCells m + 1))
  rw [hA0, packDelim4_init_zero, packData4_init_zero] at hsp0
  have hsp1 := prefArray_splice_ft (frp := mkFRTablesParams c w n_max base) hv hfr_rep A hfitA
    (Nat.succ_lt_succ (Nat.succ_pos (bktTableCells m)))
  simp only [packMode2WordsProg, pure_bind, Nat.one_shiftLeft]
  rw [show 10 * bktTableCells m + 16 = 8 + (8 + 10 * bktTableCells m) by omega]
  iterate 2 framed_triple_step
  refine forRangeFoldProg_framed_triple
    (fun h acc t => acc = (packDelim4 (prefArray A (h + 2)), packData4 (prefArray A (h + 2))) ∧
      t = s) ⟨rfl, rfl⟩ ?_ ?_
  · rintro h hh _ t ⟨rfl, ht⟩ _
    subst t
    have hrd := framedTriple_readPackedGen (w := w) hv.w_pos
      (show h < z2PageCells n_max + z2CapKick c n_max + 2 by omega) ha27
    have hcell : A.data ⟨h + 2, Nat.add_lt_add_right hh 2⟩ =
        mode2CellAt c w n_max base sPref s.mem h := buildMode2MiniArray_cell _
    simp only [spliceMode2CellBody, pure_bind, Nat.one_shiftLeft,
      show (mkSlotPayloadCtx c U V w k n_max base).rc = mkSlotRouterCtx c w n_max base from rfl,
      mkSlotRouterCtx, offAuxRegion_add, Nat.zero_add]
    rw [show (10 : ℕ) = 2 + 8 by decide]
    framed_triple_step
    dsimp only [mode2CellAt] at hcell ⊢
    split_ifs with hr0
    · have heq : prefArray A (h + 2) = prefArray A (h + 1 + 2) :=
        congrArg MiniArray.mk (funext fun (j : Fin (bktTableCells m + 2)) =>
          show (if j.val < h + 2 then A.data j else 0) =
              (if j.val < h + 1 + 2 then A.data j else 0) by
            split_ifs <;> first
              | rfl
              | omega
              | rw [show j = ⟨h + 2, Nat.add_lt_add_right hh 2⟩ from
                  Fin.ext (show j.val = h + 2 by omega), hcell, ite_eq_left hr0])
      exact .pure ⟨by rw [heq], rfl⟩
    · have hsp := prefArray_splice_ft (frp := mkFRTablesParams c w n_max base) hv hfr_rep A hfitA
        (Nat.add_lt_add_right hh 2)
      rw [hcell, ite_eq_right hr0] at hsp
      exact hsp
  · rintro _ _ ⟨rfl, rfl⟩ _
    have hAT : prefArray A (bktTableCells m + 2) = A :=
      congrArg MiniArray.mk (funext fun j => ite_eq_left j.isLt)
    exact ⟨by rw [hAT], rfl⟩

attribute [irreducible] packMode2WordsProg

private theorem mode2_entry_of_build {c U V w k n_max base fc sPref res : ℕ}
    {θ : KickSeedPrefix c U n_max 32}
    {coArr : ℕ → MiniArray ℕ (cubbyCoDepthG (Dynamic.logLogFactor n_max))}
    {offArr : ℕ → MiniArray ℕ (baseSubChunk n_max)}
    {items : Finset (ℕ × Fin U)} {enum : Fin #items ≃ items} {s₀ s₁ : Memory.State}
    (hpre : SaltBuildPre c U V w k n_max base #items θ coArr offArr
      (fun j => fc * cubbySize n_max + (enum j).val.1) (fun j => (enum j).val.2) s₀)
    (hsPref : sPref < cubbySize n_max) (hslot : ∀ p ∈ items, p.1 < cubbySize n_max)
    (hm2 : 2 ≤ #items) (hmCap : #items ≤ bktCapKick n_max)
    (hex_salt : ∃ salt < sMaxKick c n_max,
      kickSaltCollisionFree c U n_max 25 θ (items.image Prod.snd) salt)
    (hres : res = kickMinValidSalt c U n_max 25 θ (items.image Prod.snd))
    (hp : SaltBuildPost c U w n_max base #items 25 θ
      (fun j => fc * cubbySize n_max + (enum j).val.1) (fun j => (enum j).val.2) s₀ res s₁) :
    let A := buildMode2MiniArray #items res (mode2CellAt c w n_max base sPref s₁.mem)
    SPrefEntryRep c U n_max θ sPref items (packMode2Word (Nat.clog 2 #items) A) ∧
      (bktTableCells #items + 2) + nibblePref A (bktTableCells #items + 2) ≤ bfr n_max := by
  classical
  subst hres
  intro A
  have hlt : kickMinValidSalt c U n_max 25 θ (items.image Prod.snd) < sMaxKick c n_max := by
    dsimp only [kickMinValidSalt, Probability.minValidSalt]
    split_ifs with hex
    · exact (Nat.find_spec hex).1
    · exact (hex hex_salt).elim
  have hA : SPrefMode2Array c U n_max θ sPref items
      (kickMinValidSalt c U n_max 25 θ (items.image Prod.snd))
      (packMode2Word (Nat.clog 2 #items) A) A := by
    refine ⟨rfl, rfl, rfl, fun p hp_m => ?_, fun h hh hno => ?_⟩
    · have hhit := hp.cell_hit hlt (enum.symm ⟨p, hp_m⟩)
      simp only [Equiv.apply_symm_apply] at hhit
      dsimp only [A]
      refine Eq.trans (buildMode2MiniArray_cell _) ?_
      dsimp only [mode2CellAt]
      rw [hhit, ite_eq_right (by omega), Nat.add_sub_cancel_left, cubbySize,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm fc, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (show p.1 < 2 ^ cubbyExp n_max from hslot p hp_m)]
    · simp only [A, buildMode2MiniArray_cell, mode2CellAt]
      rw [hp.cell_zero hlt h hh (fun j => hno (enum j).val (enum j).property), ite_eq_left rfl]
  have hfit5 := (hA.fit hpre.hth hsPref hslot hmCap hlt).2
  refine ⟨⟨hsPref, hslot, fun p₁ h1 p₂ h2 hr => ?_, hmCap, fun h0 => by omega,
    fun _ _ hs => absurd ((congrArg Finset.card hs).trans (card_singleton _)) (by omega),
    fun _ => ⟨hlt, A, hA⟩⟩, by omega⟩
  obtain ⟨_, _, hs1⟩ := hpre.hscr (enum.symm ⟨p₁, h1⟩)
  obtain ⟨_, _, hs2⟩ := hpre.hscr (enum.symm ⟨p₂, h2⟩)
  simp only [Equiv.apply_symm_apply] at hs1 hs2
  rw [hr, hs2] at hs1
  have henc := congrArg (decodeKey c U n_max θ) (congrArg Prod.fst (Option.some.inj hs1))
  rw [decodeKey_encodeKey, decodeKey_encodeKey] at henc
  exact Prod.ext hr (Fin.ext henc.symm)

private theorem writeMode2Post_of_aux27 {c U V w k n_max base fc sPref wNew : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {items : Finset (ℕ × Fin U)}
    {sPrefArr : ℕ → MiniArray ℕ (baseSubChunk n_max)} {s₀ s₁ : Memory.State}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
    (hfr_tot : base + totalSpace (largeParams c U V w k n_max) ≤ s₀.frontier)
    (hfr_rep : FRTablesRep (mkFRTablesParams c w n_max base) s₀.mem)
    (hvba_rep : VarBitArrayRep (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base))
      sPrefArr s₀.mem)
    (hsub_nib : ∀ j : Fin (baseSubChunk n_max),
      j ≠ ⟨(fc * cubbySize n_max + sPref) % baseSubChunk n_max,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ →
      nibbleSize ((sPrefArr ((fc * cubbySize n_max + sPref) / baseSubChunk n_max)).data j) ≤
        1030 * (Dynamic.logLogFactor n_max) ^ 3)
    (hbudget : vbaActivePageCount (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base))
      s₀.mem + 1 ≤ (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base)).maxPages)
    (hfc : fc < totalCubbies n_max) (hent : SPrefEntryRep c U n_max θ sPref items wNew)
    (hwf₁ : Memory.WellFormed w s₁) (hfr_eq : s₁.frontier = s₀.frontier)
    (hout : ∀ a ∉ Aux27Footprint (mkSlotRouterCtx c w n_max base), s₁.mem a = s₀.mem a) :
    let pcx := mkSlotPayloadCtx c U V w k n_max base
    FRTablesRep (mkFRTablesParams c w n_max base) s₁.mem ∧
      Memory.FramedTriple w s₁
        (srWriteSPrefEntryProg ⟨pcx, fc * cubbySize n_max + sPref, wNew⟩) 94
        (vbaOwnedWords (sPrefVBAParams pcx))
        (Mode2BuildWritePost c U V w k n_max base fc sPref θ items sPrefArr s₀) := by
  obtain ⟨_, hfr_p, _, _, _, hsp_p, _⟩ := slotDecodeInvs_of_outside_aux27 (θ := θ)
    (coArr := fun _ => MiniArray.init 0) (offArr := fun _ => MiniArray.init 0)
    (spArr := sPrefArr) hth hn hfit hout
  have hact := sPrefActivePageCount_congr_outside_aux27 hth hn hfit hout
  refine ⟨hfr_p hfr_rep, (srWriteSPrefEntryProg_framedTriple hth hn (hfr_tot.trans_eq hfr_eq.symm)
    hwf₁ (hfr_p hfr_rep) (hsp_p hvba_rep) hfc hent.sPref_lt
    ((congrArg (· + 1) hact).trans_le hbudget)
    (sPrefSubChunk_write_fit hth _ _ hsub_nib (sPrefEntry_nibbleSize_le hth hent))).mono le_rfl
    fun _ _ hwr => ⟨hwr.wf, ⟨s₁, hwf₁, hfr_eq, hout, hwr.mod⟩, ⟨wNew, hwr.rep, hent⟩,
      hwr.activePageCount_le.trans_eq (congrArg (· + 1) hact)⟩⟩

/-- `Memory.FramedTriple` specification for `packAndWriteMode2Prog` on a multi-item Zone-1 bucket
(`2 ≤ #items ≤ bktCapKick n_max`) staged in `AuxRegion 27[z2PageCells .. z2PageCells + #items)` with
at least one collision-free `Seed 25` salt below `sMaxKick c n_max`. -/
theorem packAndWriteMode2Prog_framedTriple {c U V w k n_max base fc sPref : ℕ}
    {θ : KickSeedPrefix c U n_max 32}
    {coArr : ℕ → MiniArray ℕ (cubbyCoDepthG (Dynamic.logLogFactor n_max))}
    {offArr sPrefArr : ℕ → MiniArray ℕ (baseSubChunk n_max)}
    {items : Finset (ℕ × Fin U)} (enum : Fin #items ≃ items) {s₀ : Memory.State}
    (hpre : SaltBuildPre c U V w k n_max base #items θ coArr offArr
      (fun j => fc * cubbySize n_max + (enum j).val.1) (fun j => (enum j).val.2) s₀)
    (hvba_rep : VarBitArrayRep (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base))
      sPrefArr s₀.mem)
    (hsub_nib : ∀ j : Fin (baseSubChunk n_max),
      j ≠ ⟨(fc * cubbySize n_max + sPref) % baseSubChunk n_max,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ →
      nibbleSize ((sPrefArr ((fc * cubbySize n_max + sPref) / baseSubChunk n_max)).data j) ≤
        1030 * (Dynamic.logLogFactor n_max) ^ 3)
    (hbudget : vbaActivePageCount (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base))
      s₀.mem + 1 ≤ (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base)).maxPages)
    (hfc : fc < totalCubbies n_max) (hsPref : sPref < cubbySize n_max)
    (hslot : ∀ p ∈ items, p.1 < cubbySize n_max)
    (hm2 : 2 ≤ #items) (hmCap : #items ≤ bktCapKick n_max)
    (hex_salt : ∃ salt < sMaxKick c n_max,
      kickSaltCollisionFree c U n_max 25 θ (items.image Prod.snd) salt) :
    let pcx := mkSlotPayloadCtx c U V w k n_max base
    let m := #items
    let minS := kickMinValidSalt c U n_max 25 θ (items.image Prod.snd)
    Memory.FramedTriple w s₀
      (packAndWriteMode2Prog ⟨fc, sPref, m, sMaxKick c n_max, pcx, mkQEnv c U w k n_max base⟩)
      ((minS + 1) * (4 * bktTableCells m + m * (29 * singleEvalCost c + 73) + 1) +
        10 * bktTableCells m + 116)
      (Aux27Footprint (mkSlotRouterCtx c w n_max base) ∪ vbaOwnedWords (sPrefVBAParams pcx))
      (Mode2BuildWritePost c U V w k n_max base fc sPref θ items sPrefArr s₀) := by
  dsimp only
  have hfit := hpre.hwf.frontier_fits.of_le hpre.hfr_tot
  have ⟨hspEnv, hv, _, _⟩ := sPrefVBAPre_mkSlotPayloadCtx hpre.hth hpre.hn hfit hpre.hfr_tot
  have h64e : 64 * Dynamic.logLogFactor n_max < bfr n_max := hspEnv.ell_mul_lt_b
  have h64b : 64 * bfr n_max < w := hspEnv.ptrBits_lt_w
  obtain ⟨_, hcap_pow, _⟩ := bktCapKick_lt_eight_ell hpre.hth
  have hGA0 := (mode2Inner_fit hpre.hth hmCap (MiniArray.init 0) ∅ (Nat.zero_le _)
    (fun _ _ => rfl) (fun _ h => (notMem_empty _ h).elim)).2
  have hlo : 2 ^ Nat.log 2 (#items - 1) < #items :=
    (Nat.pow_log_le_self 2 (by omega)).trans_lt (by omega)
  have hhi : #items ≤ 2 ^ (Nat.log 2 (#items - 1) + 1) := (Nat.sub_add_cancel
    (by omega : 1 ≤ #items)).symm.trans_le (Nat.lt_pow_succ_log_self Nat.one_lt_two (#items - 1))
  obtain ⟨hcl_eq, hte_eq, _⟩ := bktTableExp_of_pow_bracket hm2 hlo hhi
  rw [hcl_eq] at hte_eq hhi
  have hcl_ell := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (hmCap.trans hcap_pow.le)
  have himg : univ.image (fun j : Fin #items => (enum j).val.2) = items.image Prod.snd := by
    ext u
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ => ⟨(enum j).val, (enum j).property, hj⟩, fun ⟨p, hp, hu⟩ =>
      ⟨enum.symm ⟨p, hp⟩, by simpa only [Equiv.apply_symm_apply] using hu⟩⟩
  have hbld := buildSaltedTableGenProg_framedTriple (idx := 25) hpre
  rw [himg] at hbld
  have hm_powB : #items - 1 < (mkFRTablesParams c w n_max base).powB := (Nat.sub_le _ 1).trans_lt
    ((hmCap.trans_lt hcap_pow).trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)))
  simp only [packAndWriteMode2Prog, pure_bind, Nat.one_shiftLeft,
    show (mkSlotPayloadCtx c U V w k n_max base).rc.ell = Dynamic.logLogFactor n_max from rfl,
    show (mkSlotPayloadCtx c U V w k n_max base).rc.numCubbies = totalCubbies n_max from rfl,
    show (mkSlotPayloadCtx c U V w k n_max base).frp = mkFRTablesParams c w n_max base from rfl,
    show 4 * Dynamic.logLogFactor n_max + 4 = bktCapKick n_max from rfl,
    show 2 ^ (6 * Dynamic.logLogFactor n_max) = cubbySize n_max from rfl,
    hfc, hm2, hmCap, hsPref, and_self, ↓reduceIte]
  rw [show ∀ B T : ℕ, B + 10 * T + 116 = 4 + (B + ((10 * T + 16) + (2 + 94))) from
    fun _ _ => by omega]
  refine FramedTriple.call (framedTriple_log2SmallGen (p := mkFRTablesParams c w n_max base) hv
    hpre.hfr_rep hm_powB) (Set.empty_subset _) ?_
  rintro _ _ ⟨rfl, rfl⟩ _
  simp only [show Nat.log 2 (#items - 1) < Dynamic.logLogFactor n_max by omega, hcl_eq, hte_eq,
    show 2 ^ bktTableExp #items = bktTableCells #items from rfl,
    show (mkFRTablesParams c w n_max base).b = bfr n_max from rfl,
    show bktTableCells #items + 2 < bfr n_max by omega, hlo, hhi, and_self, ↓reduceIte]
  refine FramedTriple.call hbld Set.subset_union_left fun res s₁ hp _ => ?_
  have hv1 : (mkFRTablesParams c w n_max base).Valid s₁.frontier := hv.mono hp.frontier_eq.symm.le
  obtain ⟨hent, hfitA⟩ := mode2_entry_of_build hpre hsPref hslot hm2 hmCap hex_salt
    (hp.res_eq.trans (congrArg (kickMinValidSalt c U n_max 25 θ) himg)) hp
  obtain ⟨hfr_r1, hwr_ft⟩ := writeMode2Post_of_aux27 hpre.hth hpre.hn hfit hpre.hfr_tot
    hpre.hfr_rep hvba_rep hsub_nib hbudget hfc hent hp.wf hp.frontier_eq hp.outside
  have hpk := packMode2Words_framedTriple hpre.hth hpre.hn hfit
    (hpre.hfr_tot.trans_eq hp.frontier_eq.symm) hv1 hfr_r1 hpre.hmCap hfitA
  framed_triple_step
  refine FramedTriple.call (repackMode2WordProg_framedTriple hv1 hfr_r1 (by omega)
    (show Nat.clog 2 #items < bfr n_max by omega) _ hfitA
    (show _ + 4 * bfr n_max + Nat.clog 2 #items + 3 ≤ w by omega)) (Set.empty_subset _) ?_
  rintro _ _ ⟨rfl, rfl⟩ _
  exact hwr_ft.frame_mono Set.subset_union_right

attribute [irreducible] packAndWriteMode2Prog

/-! ### 4. Closed source-level non-vacuity witness -/

private theorem pack_witness_one_cell {w n_max : ℕ} {mem : ℕ → ℕ}
    (hth : kickThreshold 1 ≤ n_max) (hw : 0 < w)
    (h1c : 1 < cubbySize n_max) (h2_ptr : 2 < 2 ^ ptrBits n_max)
    (hpw : packedWords (z2PageCells n_max + z2CapKick 1 n_max + 2) (ptrBits n_max) w ≤
      auxRegionWords w n_max)
    (h32 : offAuxRegion 1 w n_max 32 ≤ totalSpace (largeParams 1 n_max n_max w 1 n_max))
    (hz₀ : ∀ x < totalSpace (largeParams 1 n_max n_max w 1 n_max),
      x < offAuxRegion 1 w n_max 0 ∨ offAuxRegion 1 w n_max 4 ≤ x → mem x = 0) :
    let m₁ := writePacked (0 + offAuxRegion 1 w n_max 27) (ptrBits n_max) w mem 0 2
    let A := buildMode2MiniArray 2 0 (mode2CellAt 1 w n_max 0 0 m₁)
    (∀ a ∉ Aux27Footprint (mkSlotRouterCtx 1 w n_max 0), m₁ a = mem a) ∧
      A.data ⟨2, Nat.add_lt_add_right (Nat.two_pow_pos _) 2⟩ = 2 ∧
      A.data ⟨3, Nat.add_lt_add_right (Nat.one_lt_two_pow (Nat.succ_ne_zero _)) 2⟩ = 0 ∧
      (bktTableCells 2 + 2) + nibblePref A (bktTableCells 2 + 2) ≤ bfr n_max := by
  intro m₁ A
  have hell := sixtyFive_le_logLogFactor hth
  have hm2Cap : 2 ≤ bktCapKick n_max := (by decide : 2 ≤ 4).trans (Nat.le_add_left 4 _)
  have hT2_le := (bktTableCells_le_z2PageCells hth (hm2Cap.trans (bktCapKick_le_z2CapKick hth))).2
  have hA2 : A.data ⟨2, Nat.add_lt_add_right (Nat.two_pow_pos _) 2⟩ = 2 := by
    refine Eq.trans (buildMode2MiniArray_cell (h := 0) _) ?_
    dsimp only [mode2CellAt, m₁]
    rw [readPacked_writePacked_self _ _ _ _ _ h2_ptr, ite_eq_right (show (2 : ℕ) ≠ 0 by decide),
      cubbySize, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (show 2 - 1 < 2 ^ cubbyExp n_max from h1c), Nat.zero_xor]
  have hA_ne (h : ℕ) (hh : h < bktTableCells 2) (hne : h ≠ 0) :
      A.data ⟨h + 2, Nat.add_lt_add_right hh 2⟩ = 0 := by
    simp only [A, buildMode2MiniArray_cell, mode2CellAt, m₁]
    rw [readPacked_writePacked_of_ne hw mem hne 2,
      readPacked_eq_zero_of_zero_range hw
        (show h < z2PageCells n_max + z2CapKick 1 n_max + 2 by omega)
        (fun a _ _ => hz₀ a (by wram_omega) (Or.inr (by wram_omega))), ite_eq_left rfl]
  have h2lt : 2 < 2 ^ (6 * Dynamic.logLogFactor n_max + 1) :=
    show 2 ^ 1 < _ from Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  have h5 := (mode2Inner_fit hth hm2Cap A
    {⟨0, Nat.succ_pos _⟩, ⟨2, Nat.add_lt_add_right (Nat.two_pow_pos _) 2⟩}
    (card_le_two.trans (by decide)) (fun ⟨v, hv⟩ hj => match v, hv, hj with
      | 0, _, hj => (hj (mem_insert_self _ _)).elim
      | 1, _, _ => rfl
      | 2, _, hj => (hj (mem_insert_of_mem (mem_singleton_self _))).elim
      | h + 3, _, _ => hA_ne (h + 1) (by omega) (Nat.succ_ne_zero h)) (fun _ hj =>
      (mem_insert.mp hj).elim (fun h => (congrArg A.data h).trans_lt h2lt) fun h =>
        (congrArg A.data (mem_singleton.mp h)).trans_lt (hA2.trans_lt h2lt))).2
  refine ⟨fun a ha => writePacked_outside (N := z2PageCells n_max + z2CapKick 1 n_max + 2) hw mem
      (Nat.succ_pos _) 2 fun ⟨_, _⟩ => ha (by
        simp only [Aux27Footprint, Set.mem_Ico, mkSlotRouterCtx, SlotRouterCtx.offReg]
        wram_omega),
    hA2, hA_ne 1 (Nat.one_lt_two_pow (Nat.succ_ne_zero _)) Nat.one_ne_zero, by omega⟩

/-- Closed source-level non-vacuity witness on the all-zero `SaltBuildEnv.exists_init_witness`
arena: checks `Mode2BuildWriteEnv` and `SlotPayloadPre`, writes raw cell `2` (encoding global slot
`1`) at `AuxRegion 27[0]` to form `s₁`, preserves `FRTablesRep`, `VarBitArrayRep`, and
`vbaActivePageCount` via `slotDecodeInvs_of_outside_aux27` and
`sPrefActivePageCount_congr_outside_aux27`, exercises `packMode2Words_framedTriple` at
`m = 2, minS = 0, sPref = 0` on `s₁` (verifying header cell `0` holds `2`, occupied cell `2` holds
`2`, and empty cell `3` holds `0`), and writes the Mode-1 singleton `{(1, 0)}` (word
`1 + 2 * (0 ^^^ 1) = 3`) on `s₁` via `srWriteSPrefEntryProg_framedTriple` to witness
`Mode2BuildWritePost` (including `SPrefOrAux27Modifies`). Does not invoke native compiled
execution, guard-failure branches, or `packAndWriteMode2Prog_framedTriple` end-to-end on a
collision-free multi-key (`m ≥ 2`) bucket under `Seed 25` (since `SaltBuildEnv.exists_init_witness`
zeroes `Seed 25`). -/
private example :
    let n_max := kickThreshold 1
    let w := 2 * bMinKick 1 + 100
    let pcx := mkSlotPayloadCtx 1 n_max n_max w 1 n_max 0
    let θ := extractSeedPrefix 0 1 n_max w n_max 32 (fun _ => 0)
    let u₀ : Fin n_max := ⟨0, Nat.two_pow_pos _⟩
    ∃ s₀ s₁ s₂ : Memory.State,
      let A := buildMode2MiniArray 2 0 (mode2CellAt 1 w n_max 0 0 s₁.mem)
      Mode2BuildWriteEnv w pcx (mkQEnv 1 n_max w 1 n_max 0) (sMaxKick 1 n_max) ∧
      SlotPayloadPre w pcx s₀ ∧
      A.data ⟨0, Nat.succ_pos _⟩ = 2 ∧
      A.data ⟨2, Nat.add_lt_add_right (Nat.two_pow_pos _) 2⟩ = 2 ∧
      A.data ⟨3, Nat.add_lt_add_right (Nat.one_lt_two_pow (Nat.succ_ne_zero _)) 2⟩ = 0 ∧
      Memory.FramedTriple w s₁ (packMode2WordsProg ((pcx, 0), ((2, 0), bktTableCells 2)))
        (10 * bktTableCells 2 + 16) ∅
        (fun res t => res = (packDelim4 A, packData4 A) ∧ t = s₁) ∧
      Mode2BuildWritePost 1 n_max n_max w 1 n_max 0 0 0 θ {(1, u₀)}
        (fun _ => MiniArray.init 0) s₀ () s₂ := by
  intro n w pcx θ u₀
  have hth : kickThreshold 1 ≤ n := le_rfl
  have hn : n < 2 ^ w :=
    Nat.pow_lt_pow_right Nat.one_lt_two (show bMinKick 1 < 2 * bMinKick 1 + 100 by omega)
  obtain ⟨s₀, hwf₀, hfr, hfr_r, _, _, _, hsp, _, hz₀⟩ :=
    SaltBuildEnv.exists_init_witness (fun _ => 0) (fun _ => Nat.two_pow_pos _) (fun _ _ => rfl)
  have hfr0 : 0 + totalSpace (largeParams 1 n n w 1 n) ≤ s₀.frontier :=
    ((Nat.zero_add _).trans hfr.symm).le
  have hfit := hwf₀.frontier_fits.of_le hfr0
  have hpay := slotPayloadPre_mkSlotPayloadCtx hth hn hn.le hn.le hfit hfr0
  have hspEnv := sPrefVBAEnv_mkSlotPayloadCtx hth hn hfit
  have hell : 65 ≤ Dynamic.logLogFactor n := sixtyFive_le_logLogFactor hth
  have h1c : 1 < cubbySize n := Nat.one_lt_two_pow (show 6 * Dynamic.logLogFactor n ≠ 0 by omega)
  have h2_ptr : 2 < 2 ^ ptrBits n := ((by decide : 2 ≤ 26224640).trans (le_bMinKick 1)).trans_lt
    ((Nat.lt_two_pow_self (n := bMinKick 1)).trans (nMax_lt_two_pow_ptrBits n))
  let s₁ : Memory.State :=
    ⟨writePacked (0 + offAuxRegion 1 w n 27) (ptrBits n) w s₀.mem 0 2, s₀.frontier⟩
  obtain ⟨hout, hA2, hA3, hfitA⟩ := pack_witness_one_cell hth hspEnv.w_pos h1c h2_ptr
    (aux27_cap_fit hth hn (fits_hSpace_of_totalSpace hfit)).1
    (offAuxRegion_32_le_totalSpace 1 n n w 1 n) hz₀
  obtain ⟨_, _, _, _⟩ := baseSubChunk_bounds hell
  have hq : vbaActivePageCount (sPrefVBAParams pcx) s₀.mem + 2 * Dynamic.logLogFactor n + 64 ≤
      (sPrefVBAParams pcx).maxPages :=
    vbaActivePages_add_two_ell_le_slicePages (U := n) (V := n) (k := 1) hth hspEnv hsp rfl le_rfl
      (show 6 * Dynamic.logLogFactor n + 40 ≤ baseSubChunk n by omega)
      (by simp only [nibblePref_init_zero, sum_const_zero, Nat.mul_zero, Nat.zero_le])
  obtain ⟨hfr_r1, hwr_ft⟩ := writeMode2Post_of_aux27 (s₁ := s₁) hth hn hfit hfr0 hfr_r hsp
    (fun _ _ => Nat.zero_le _) (show vbaActivePageCount (sPrefVBAParams pcx) s₀.mem + 1 ≤
      (sPrefVBAParams pcx).maxPages by omega)
    (Nat.mul_pos (Nat.two_pow_pos _) (cubbiesPerFac_bounds hth).bot_lt)
    (sPrefEntryRep_singleton θ u₀ (Nat.two_pow_pos _) h1c)
    (wellFormed_writePacked (ptrBits_le_w hspEnv.w_pos hn) hwf₀) rfl hout
  obtain ⟨_, s₂, _, _, _, _, hpost⟩ := hwr_ft.exists_eq
  have hm2Cap : 2 ≤ bktCapKick n := (by decide : 2 ≤ 4).trans (Nat.le_add_left 4 _)
  exact ⟨s₀, s₁, s₂, ⟨1, n, n, 1, n, 0, hth, hn, le_rfl, hn.le, hn.le, hfit, rfl, rfl, rfl⟩,
    hpay, rfl, hA2, hA3, packMode2Words_framedTriple (s := s₁) hth hn hfit hfr0 hpay.frpValid
      hfr_r1 (hm2Cap.trans (bktCapKick_le_z2CapKick hth)) hfitA, hpost⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
