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
# Zone-1 Salted Preferred-Slot Router Lookup and Kick-Update (`SaltRouterCoreProg`)

This module implements the `O_c(1)` deterministic Word-RAM probe and in-place kick-relocation
subroutines for the Zone-1 intra-cubby preferred-slot router (`sPrefVBAParams`, `instIdx = 1`,
`AuxRegions 20..22`, `Seed 25`) of the large-capacity quotiented `k`-kick tree
(`kickThreshold c ≤ n_max`, [BenderFarachColtonKuszmaulKuszmaulLiu2022], `arXiv:2111.00602v2`,
Sections 4.2–4.3 and 5.1–5.3):

1. **Candidate-Slot Lookup (`sPrefRouterLookupGenProg`)**: reads the `(fc, sPref)` router word from
   `sPrefVBAParams` without decoding stored keys. Returns `none` in Mode 0, recovers the XOR-masked
   intra-cubby slot in Mode 1, and in Mode 2 unpacks the mini-array, reads the stored salt `A[1]`,
   hashes `uVal` under `Seed 25` via `evalSaltedAtProg`, and probes cell `A[h + 2]`.
2. **In-Place Kick-Update (`sPrefRouterKickUpdateGenProg`)**: relocates a resident `(rOld, u)` at
   `(fc, sPref)` to a fresh intra-cubby slot `(rNew, u)` without changing the bucket's key set or
   re-searching for `kickMinValidSalt`. Rewrites `1 + 2 * (sPref ^^^ rNew)` in Mode 1, and in
   Mode 2 splices `1 + (sPref ^^^ rNew)` into cell `h + 2`, repacks with `repackMode2WordProg`, and
   writes back through `srWriteSPrefEntryProg`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SPrefLookupInput`, `sPrefLookupInputWords`,
  `sPrefRouterLookupGenProg`: flat `59`-word lookup input record (with `WordEncoding` instance) and
  non-exposed irreducible `O_c(1)` Zone-1 router probe returning `Option ℕ`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SPrefKickInput`, `sPrefKickInputWords`,
  `sPrefRouterKickUpdateGenProg`: flat `60`-word kick-update input record (with `WordEncoding`
  instance) and non-exposed irreducible `O_c(1)` in-place slot-relocation subroutine.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizesBounded_sPrefRouterLookupGen`,
  `sPrefRouterLookupGenProg_framedTriple`: frontier-bounded `RealizesBounded .exact` certificate and
  read-only `∅`-frame `Memory.FramedTriple` specification (`cost ≤ singleEvalCost c + 23`).
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizesBounded_sPrefRouterKickUpdateGen`,
  `sPrefRouterKickUpdateGenProg_framedTriple`: frontier-bounded `RealizesBounded .exact` certificate
  and `Memory.FramedTriple` specification (`cost ≤ singleEvalCost c + 123` over `vbaOwnedWords`).

## Implementation notes

* Both exported subroutines share a private irreducible Mode-2 cell locator (`locateMode2CellProg`,
  `cost ≤ singleEvalCost c + 9`) that unpacks the Mode-2 word, reads header cell `1` (the salt),
  evaluates `Seed 25`, and returns the cell index `h + 2` directly.
* Both achieve frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`, zero auxiliary local work)
  with representation-invariant-free safety preconditions (`VBAPre` and `SaltedEvalEnv`, plus
  `d.pcx.frp.base + 32 ≤ s.frontier` for kick-update), omitting `FRTablesRep`, `SeedPrefixRep`,
  `VarBitArrayRep`, and `SPrefEntryRep` as well as any equality tying `d.pcx` to
  `mkSlotPayloadCtx`.
* In `sPrefRouterKickUpdateGenProg_framedTriple`, address fit follows from `hwf.frontier_fits` and
  `hfr_tot`, `sPref < cubbySize n_max` follows from `hent.sPref_lt`, and the sub-chunk nibble bound
  is required only on indices `j ≠ inSc` (matching `sPrefSubChunk_write_fit`).
* A closed source-level `private example` builds on `SaltBuildEnv.exists_init_witness` with an
  all-zero initial memory: it checks the realization safety preconditions (`VBAPre`, the header
  frontier bound, and `SaltedEvalEnv`), runs `sPrefRouterLookupGenProg_framedTriple` on the empty
  Mode-0 bucket at slot `0`, writes the Mode-1 singleton `{(1, 0)}` (word `3`) at slot `0` via
  `srWriteSPrefEntryProg_framedTriple` while preserving `FRTablesRep` and `SeedPrefixRep`, and on
  the resulting state checks both `sPrefRouterLookupGenProg_framedTriple` (yielding `some 1`) and
  `sPrefRouterKickUpdateGenProg_framedTriple` relocating `(1, 0)` to `(2, 0)`. It does not invoke
  native compiled execution or exercise a collision-free multi-key (`m ≥ 2`) Mode-2 bucket under
  `Seed 25`.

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
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open Cslib.DataStructure.Dictionary.WordRAM.MiniArraySlice
open Finset
open scoped BigOperators

attribute [local wram_arith] offAuxRegion headerWords

/-! ### 1. Shared arithmetic, tag, and framing helpers -/

private theorem first32Seeds_le_offAux0 (c w n_max : ℕ) :
    headerWords + 32 * seedSpace c w n_max ≤ offAuxRegion c w n_max 0 :=
  (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ ((by decide : 32 ≤ 64).trans (sixtyFour_le_numHashSeeds c))) _).trans
    (Nat.le_add_right _ _)

private theorem vbaPre_mono {w : ℕ} {vp : VBAParams} {s t : Memory.State}
    (h : VBAPre w vp s) (hle : s.frontier ≤ t.frontier) : VBAPre w vp t :=
  let ⟨henv, hv, hA, hM⟩ := h
  ⟨henv, hv.mono hle, hA.trans hle, hM.trans hle⟩

private theorem framedTriple_eq_comm {w c : ℕ} {α : Type} {s : Memory.State}
    {p : Memory.Prog α} {S : Set ℕ} {r r' : α}
    (h : Memory.FramedTriple w s p c S fun res t => t = s ∧ res = r) (hr : r = r') :
    Memory.FramedTriple w s p c S fun res t => res = r' ∧ t = s :=
  h.mono le_rfl fun _ _ ⟨ht, hres⟩ => ⟨hres.trans hr, ht⟩

private theorem sPref_arith_of_env {w : ℕ} {pcx : SlotPayloadCtx}
    (henv : VBAEnv w (sPrefVBAParams pcx)) :
    pcx.frp.w = w ∧ 6 < w ∧ 6 * pcx.rc.ell + 2 < w ∧ w < 2 ^ w ∧
      1 ≤ 2 ^ (6 * pcx.rc.ell) ∧ 4 * 2 ^ (6 * pcx.rc.ell) ≤ 2 ^ w ∧
      (∀ fc, fc < pcx.rc.numCubbies →
        fc * 2 ^ (6 * pcx.rc.ell) + 2 ^ (6 * pcx.rc.ell) < 2 ^ w) := by
  have hell : 65 ≤ pcx.rc.ell := henv.ell_ge
  have hb : 64 * pcx.rc.ell < pcx.frp.b := henv.ell_mul_lt_b
  have hw : 64 * pcx.frp.b < w := henv.ptrBits_lt_w
  have hpow : 2 ^ (6 * pcx.rc.ell + 2) ≤ 2 ^ w := Nat.pow_le_pow_right two_pos (by omega)
  rw [Nat.pow_succ, Nat.pow_succ] at hpow
  refine ⟨henv.w_eq, by omega, by omega, Nat.lt_two_pow_self, Nat.one_le_two_pow, by omega,
    fun fc hfc => ?_⟩
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ hfc.le)).trans_lt henv.cubby_mul_lt_w

private theorem mode1_word_tags (x : ℕ) : 1 + 2 * x ≠ 0 ∧ (1 + 2 * x) &&& 1 = 1 := by
  rw [Nat.and_one_is_mod]
  omega

private theorem sPrefEntryRep_singleton {c U n_max sPref r : ℕ}
    (θ : KickSeedPrefix c U n_max 32) (u : Fin U)
    (hs : sPref < cubbySize n_max) (hr : r < cubbySize n_max) :
    SPrefEntryRep c U n_max θ sPref {(r, u)} (1 + 2 * (sPref ^^^ r)) :=
  ⟨hs, fun _ hp => (congrArg Prod.fst (Finset.mem_singleton.mp hp)).trans_lt hr,
    fun _ h1 _ h2 _ => (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm,
    (Finset.card_singleton _).le.trans ((by decide : 1 ≤ 4).trans (Nat.le_add_left 4 _)),
    fun h => absurd ((Finset.card_singleton _).symm.trans h) Nat.one_ne_zero,
    fun r' _ h => by rw [← show r = r' from congrArg Prod.fst (Finset.singleton_injective h)],
    fun h => absurd ((Finset.card_singleton _) ▸ h) (by decide)⟩

private theorem sPref_read_setup {c U V w k n_max base fc sPref : ℕ} {s : Memory.State}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
    (hfr_tot : base + totalSpace (largeParams c U V w k n_max) ≤ s.frontier)
    (hfr_rep : FRTablesRep (mkFRTablesParams c w n_max base) s.mem)
    {sPrefArr : ℕ → MiniArray ℕ (baseSubChunk n_max)}
    (hvba_rep : VarBitArrayRep (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base))
      sPrefArr s.mem)
    (hfc : fc < totalCubbies n_max) (hsPref : sPref < cubbySize n_max) :
    let pcx := mkSlotPayloadCtx c U V w k n_max base
    let idx := fc * cubbySize n_max + sPref
    (mkFRTablesParams c w n_max base).Valid s.frontier ∧
      64 * Dynamic.logLogFactor n_max < bfr n_max ∧ 64 * bfr n_max < w ∧
      1 <<< (6 * pcx.rc.ell) = cubbySize n_max ∧ fc < pcx.rc.numCubbies ∧
      pcx.frp = mkFRTablesParams c w n_max base ∧
      Memory.FramedTriple w s (srReadSPrefEntryProg (pcx, idx)) 10 ∅ fun r t =>
        r = (sPrefArr (idx / baseSubChunk n_max)).read
          ⟨idx % baseSubChunk n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ ∧ t = s := by
  obtain ⟨henv, hv, _, _⟩ :=
    sPrefVBAPre_mkSlotPayloadCtx (U := U) (V := V) (k := k) hth hn hfit hfr_tot
  exact ⟨hv, henv.ell_mul_lt_b, henv.ptrBits_lt_w, Nat.one_shiftLeft _, hfc, rfl,
    framedTriple_eq_comm
      (srReadSPrefEntryProg_framedTriple hth hn hfit hfr_tot hfr_rep hvba_rep hfc hsPref) rfl⟩

private theorem sPref_write_entry_ft {c U V w k n_max base fc sPref newVal : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State} {items : Finset (ℕ × Fin U)}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfr_tot : base + totalSpace (largeParams c U V w k n_max) ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hfr_rep : FRTablesRep (mkFRTablesParams c w n_max base) s.mem)
    {sPrefArr : ℕ → MiniArray ℕ (baseSubChunk n_max)}
    (hvba_rep : VarBitArrayRep (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base))
      sPrefArr s.mem)
    (hsub_nib : ∀ j : Fin (baseSubChunk n_max),
      j ≠ ⟨(fc * cubbySize n_max + sPref) % baseSubChunk n_max,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ →
      nibbleSize ((sPrefArr ((fc * cubbySize n_max + sPref) / baseSubChunk n_max)).data j) ≤
        1030 * (Dynamic.logLogFactor n_max) ^ 3)
    (hbudget : vbaActivePageCount (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base)) s.mem +
      1 ≤ (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base)).maxPages)
    (hfc : fc < totalCubbies n_max)
    (hent : SPrefEntryRep c U n_max θ sPref items newVal) :
    let pcx := mkSlotPayloadCtx c U V w k n_max base
    let vp := sPrefVBAParams pcx
    let idx := fc * cubbySize n_max + sPref
    let G := baseSubChunk n_max
    let inSc : Fin G := ⟨idx % G, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    Memory.FramedTriple w s (srWriteSPrefEntryProg ⟨pcx, idx, newVal⟩) 94 (vbaOwnedWords vp)
      (VBAWritePost vp
        (Function.update sPrefArr (idx / G) ((sPrefArr (idx / G)).write inSc newVal)) s) :=
  srWriteSPrefEntryProg_framedTriple hth hn hfr_tot hwf hfr_rep hvba_rep hfc hent.sPref_lt hbudget
    (sPrefSubChunk_write_fit hth _ _ hsub_nib (sPrefEntry_nibbleSize_le hth hent))

/-! ### 2. Shared Mode-2 cell locator -/

private structure Mode2LocateInput where
  frp : FRTablesParams
  qenv : QEnv
  wEntry : ℕ
  uVal : ℕ

private word_enc_structure mode2LocateInputWords : Mode2LocateInput where
  frp : frTablesParamsWords,
  qenv : encQEnv,
  wEntry : wordWords,
  uVal : wordWords

private structure Mode2LocateOut where
  found : ℕ
  cLog : ℕ
  T : ℕ
  delim : ℕ
  data : ℕ
  hIdx : ℕ
  deriving DecidableEq

private word_enc_structure mode2LocateOutWords : Mode2LocateOut where
  found : wordWords,
  cLog : wordWords,
  T : wordWords,
  delim : wordWords,
  data : wordWords,
  hIdx : wordWords

private def locateMode2CellProg (d : Mode2LocateInput) : Memory.Prog Mode2LocateOut := do
  let z0 ← pure 0
  let c1 ← pure 1
  let c25 ← pure 25
  let u ← unpackMode2WordsProg (d.frp, d.wEntry)
  if 1 ≤ u.T ∧ u.T < d.frp.b then
    let salt ← readSubChunkGenProg ⟨d.frp, u.delim, u.data, c1⟩
    let raw ← evalSaltedAtProg ⟨d.qenv, c25, salt, d.uVal⟩
    let maskT ← pure (u.T - 1)
    let h ← pure (raw &&& maskT)
    let hIdx ← pure (h + 2)
    pure (Mode2LocateOut.mk c1 u.cLog u.T u.delim u.data hIdx)
  else pure (Mode2LocateOut.mk z0 z0 z0 z0 z0 z0)

private theorem realizesBounded_locateMode2Cell :
    RealizesBounded .exact locateMode2CellProg mode2LocateInputWords mode2LocateOutWords
      (fun w d s => d.frp.w = w ∧ d.frp.Valid s.frontier ∧ SaltedEvalEnv w d.qenv)
      (fun _ _ => 0) := by
  unfold locateMode2CellProg
  realize [realizesBounded_unpackMode2Words, realizesBounded_readSubChunkGen,
    realizesBounded_evalSaltedAt]
  all_goals
    rcases d with ⟨frp, qenv, wEntry, uVal⟩
    dsimp only at *
    obtain ⟨hEq, hv, hq⟩ := h
    subst hEq
    have hb2 := hv.two_le_b
    have h4b := hv.four_b_lt_w
    have : frp.w < 2 ^ frp.w := Nat.lt_two_pow_self
    have : 25 < 2 ^ frp.w :=
      (by decide : 25 < 2 ^ 5).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    try unfold Fits
  all_goals first
    | exact hq
    | refine hv.mono ?_
    | omega
    | exact (Nat.add_le_add_right Nat.and_le_right 2).trans_lt (by omega)
  all_goals
    repeat refine le_trans ?_ (Memory.frontier_le_clientState _ _)
    exact le_rfl

private theorem locateMode2CellProg_framedTriple {c U V w k n_max base sPref wEntry : ℕ}
    {u : Fin U} {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    {items : Finset (ℕ × Fin U)}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
    (hfr_tot : base + totalSpace (largeParams c U V w k n_max) ≤ s.frontier)
    (hv : (mkFRTablesParams c w n_max base).Valid s.frontier)
    (hseeds : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr_rep : FRTablesRep (mkFRTablesParams c w n_max base) s.mem)
    (hent : SPrefEntryRep c U n_max θ sPref items wEntry) (hm2 : 2 ≤ #items) :
    let minS := kickMinValidSalt c U n_max 25 θ (items.image Prod.snd)
    let h := evalSingleSeed c U n_max 25 θ minS u.val (bktTableExp #items)
    1 ≤ Nat.clog 2 #items ∧ Nat.clog 2 #items < bfr n_max ∧ minS < sMaxKick c n_max ∧
      ∃ A : MiniArray ℕ (bktTableCells #items + 2),
        SPrefMode2Array c U n_max θ sPref items minS wEntry A ∧
        (bktTableCells #items + 2) + 5 * nibblePref A (bktTableCells #items + 2) < bfr n_max / 2 ∧
        (bktTableCells #items + 2) + nibblePref A (bktTableCells #items + 2) ≤ bfr n_max ∧
        Memory.FramedTriple w s
          (locateMode2CellProg ⟨mkFRTablesParams c w n_max base, mkQEnv c U w k n_max base,
            packMode2Word (Nat.clog 2 #items) A, u.val⟩)
          (singleEvalCost c + 9) ∅ fun r t =>
            r = ⟨1, Nat.clog 2 #items, bktTableCells #items, packDelim4 A, packData4 A, h + 2⟩ ∧
              t = s := by
  dsimp only
  obtain ⟨hcl1, hcl_b, hT_eq, hminS_lt, _, A, hA, _, hfit5⟩ := sPrefMode2_extract hth hent hm2
  have hfitA : (bktTableCells #items + 2) + nibblePref A (bktTableCells #items + 2) ≤ bfr n_max :=
    by omega
  refine ⟨hcl1, hcl_b, hminS_lt, A, hA, hfit5, hfitA, ?_⟩
  have hT_ge1 : 1 ≤ bktTableCells #items := Nat.two_pow_pos _
  have hT_lt_b : bktTableCells #items < (mkFRTablesParams c w n_max base).b :=
    show bktTableCells #items < bfr n_max by omega
  have hfr_seeds : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier :=
    (Nat.add_assoc base _ _).trans_le ((Nat.add_le_add_left
      ((first32Seeds_le_offAux0 c w n_max).trans
        ((offAuxRegion_mono (by decide : 0 ≤ 32)).trans
          (offAuxRegion_32_le_totalSpace c U V w k n_max))) base).trans hfr_tot)
  have hqw := quotientWitness_of_seedPrefixRep (k := k) (s := s) hth hn hnU hU
    (fits_first32Seeds_of_totalSpace hfit) hseeds
  have hunp := framedTriple_eq_comm (w := w)
    (unpackMode2WordsProg_framedTriple hv hfr_rep hcl1 hT_eq A hfitA) rfl
  have hr1 := framedTriple_eq_comm (w := w)
    (framedTriple_readSubChunkGen hv hfr_rep A hfitA ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩)
    hA.salt_eq
  have hev := evalSaltedAtProg_framedTriple (idx := 25) hqw hseeds hfr_seeds
    (hminS_lt.trans (sMaxKick_lt_two_pow_bCharWhp hth))
    (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U))
  unfold locateMode2CellProg
  dsimp only
  simp only [pure_bind]
  rw [show singleEvalCost c + 9 = 4 + (singleEvalCost c + 5) by omega]
  framed_triple_step
  simp only [hT_ge1, hT_lt_b, and_self, ↓reduceIte]
  framed_walk
  exact ⟨congrArg (fun x => Mode2LocateOut.mk 1 _ _ _ _ (x + 2))
    (evalSingleSeed_and_mask_self (sOut := bktTableExp #items)), rfl⟩

attribute [irreducible] locateMode2CellProg

/-! ### 3. Zone-1 router lookup (`sPrefRouterLookupGenProg`) -/

/-- Flat input record `(pcx, qenv, fc, sPref, uVal)` for `sPrefRouterLookupGenProg`. -/
structure SPrefLookupInput where
  /-- Runtime slot-payload context providing `sPrefVBAParams`. -/
  pcx : SlotPayloadCtx
  /-- Quotienting runtime environment (`Seeds 0..31`). -/
  qenv : QEnv
  /-- Flat cubby index `fc < totalCubbies n_max`. -/
  fc : ℕ
  /-- Preferred intra-cubby slot `sPref < cubbySize n_max`. -/
  sPref : ℕ
  /-- Raw queried key word `uVal < U`. -/
  uVal : ℕ

/-- Explicit `59`-word register encoding of `SPrefLookupInput`. -/
word_enc_structure sPrefLookupInputWords : SPrefLookupInput where
  pcx : slotPayloadCtxWords,
  qenv : encQEnv,
  fc : wordWords,
  sPref : wordWords,
  uVal : wordWords

instance : WordEncoding SPrefLookupInput := ⟨59, sPrefLookupInputWords⟩

/-- `O_c(1)` deterministic Word-RAM subroutine probing the Zone-1 `sPrefVBAParams` router at
`(fc, sPref)` for key `uVal` without decoding stored keys, returning `some r` (with
`r < cubbySize n_max`) or `none`. -/
def sPrefRouterLookupGenProg (d : SPrefLookupInput) : Memory.Prog (Option ℕ) := do
  let rc := d.pcx.rc
  let e6 ← pure (6 * rc.ell)
  if d.fc < rc.numCubbies then
    let cubSz ← pure (1 <<< e6)
    let maskCub ← pure (cubSz - 1)
    if d.sPref < cubSz then
      let idx ← pure (d.fc * cubSz + d.sPref)
      let wEntry ← srReadSPrefEntryProg (d.pcx, idx)
      if wEntry = 0 then
        pure none
      else if (wEntry &&& 1) = 1 then
        let vLo ← pure ((wEntry >>> 1) &&& maskCub)
        let r ← pure (vLo ^^^ d.sPref)
        pure (some r)
      else
        let loc ← locateMode2CellProg ⟨d.pcx.frp, d.qenv, wEntry, d.uVal⟩
        if loc.found = 1 then
          let cell ← readSubChunkGenProg ⟨d.pcx.frp, loc.delim, loc.data, loc.hIdx⟩
          if cell = 0 then
            pure none
          else
            let vLo ← pure ((cell - 1) &&& maskCub)
            let r ← pure (vLo ^^^ d.sPref)
            pure (some r)
        else pure none
    else pure none
  else pure none

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`sPrefRouterLookupGenProg`. -/
theorem realizesBounded_sPrefRouterLookupGen :
    RealizesBounded .exact sPrefRouterLookupGenProg
      sPrefLookupInputWords (WordEncoding.encode (α := Option ℕ))
      (fun w d s => VBAPre w (sPrefVBAParams d.pcx) s ∧ SaltedEvalEnv w d.qenv)
      (fun _ _ => 0) := by
  unfold sPrefRouterLookupGenProg
  realize [realizesBounded_srReadSPrefEntry, realizesBounded_locateMode2Cell,
    realizesBounded_readSubChunkGen]
  all_goals
    rcases d with ⟨pcx, qenv, fc, sPref, uVal⟩
    dsimp only at *
    obtain ⟨hpre, hq⟩ := h
    have ⟨henv, hv, _, _⟩ := hpre
    obtain ⟨_, _, _, _, _, _, hidx⟩ := sPref_arith_of_env henv
    try simp only [Nat.one_shiftLeft] at *
    try unfold Fits
  all_goals first
    | exact hpre
    | exact hq
    | refine hv.mono ?_
    | omega
    | (have := hidx fc (by omega)
       omega)
    | exact Nat.xor_lt_two_pow (Nat.and_le_right.trans_lt (by omega)) (by omega)
  all_goals
    repeat refine le_trans ?_ (Memory.frontier_le_clientState _ _)
    exact le_rfl

/-- Read-only `Memory.FramedTriple` specification (`cost ≤ singleEvalCost c + 23`, frame `∅`) for
`sPrefRouterLookupGenProg`: preserves memory, always returns `none` or `some r` with
`r < cubbySize n_max`, and returns `some r` whenever `(r, u) ∈ items`. -/
theorem sPrefRouterLookupGenProg_framedTriple {c U V w k n_max base fc sPref : ℕ} {u : Fin U}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
    (hfr_tot : base + totalSpace (largeParams c U V w k n_max) ≤ s.frontier)
    (hseeds : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr_rep : FRTablesRep (mkFRTablesParams c w n_max base) s.mem)
    {sPrefArr : ℕ → MiniArray ℕ (baseSubChunk n_max)}
    (hvba_rep : VarBitArrayRep (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base))
      sPrefArr s.mem)
    (hfc : fc < totalCubbies n_max)
    {items : Finset (ℕ × Fin U)}
    (hent : SPrefEntryRep c U n_max θ sPref items
      ((sPrefArr ((fc * cubbySize n_max + sPref) / baseSubChunk n_max)).read
        ⟨(fc * cubbySize n_max + sPref) % baseSubChunk n_max,
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩)) :
    Memory.FramedTriple w s
      (sPrefRouterLookupGenProg
        ⟨mkSlotPayloadCtx c U V w k n_max base, mkQEnv c U w k n_max base, fc, sPref, u.val⟩)
      (singleEvalCost c + 23) ∅ fun out t =>
        t = s ∧ (∀ r, out = some r → r < cubbySize n_max) ∧
          (∀ r, (r, u) ∈ items → out = some r) := by
  have hsPref := hent.sPref_lt
  obtain ⟨hv, _, _, hsh, hfc', hfrp, hrd⟩ :=
    sPref_read_setup hth hn hfit hfr_tot hfr_rep hvba_rep hfc hsPref
  have hlt_cub : ∀ x, (x &&& (cubbySize n_max - 1)) ^^^ sPref < cubbySize n_max := fun _ =>
    Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _) hsPref
  have hrec : ∀ {r}, r < cubbySize n_max →
      ((sPref ^^^ r) &&& (cubbySize n_max - 1)) ^^^ sPref = r := fun hr => by
    change ((sPref ^^^ _) &&& (2 ^ cubbyExp n_max - 1)) ^^^ sPref = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hsPref hr),
      Nat.xor_comm (sPref ^^^ _) sPref, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  simp only [sPrefRouterLookupGenProg, pure_bind, hfc', hsh, hsPref, hfrp, ↓reduceIte]
  rw [show singleEvalCost c + 23 = 10 + (singleEvalCost c + 13) by omega]
  framed_triple_step
  by_cases hc0 : #items = 0
  · simp only [hent.mode0 hc0, ↓reduceIte]
    exact FramedTriple.pure ⟨rfl, (fun _ h => nomatch h),
      fun _ h => (Finset.notMem_empty _ (Finset.card_eq_zero.mp hc0 ▸ h)).elim⟩
  · by_cases hc1 : #items = 1
    · obtain ⟨⟨r₀, u₀⟩, hsing⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨hne0, hand1⟩ := mode1_word_tags (sPref ^^^ r₀)
      simp only [hent.mode1 r₀ u₀ hsing, hne0, hand1, ↓reduceIte]
      refine FramedTriple.pure ⟨rfl, fun _ h => (Option.some.inj h).symm.trans_lt (hlt_cub _),
        fun r hr => ?_⟩
      have hr_eq : r₀ = r := (congrArg Prod.fst (Finset.mem_singleton.mp (hsing ▸ hr))).symm
      rw [hr_eq, Nat.shiftRight_eq_div_pow, pow_one,
        show (1 + 2 * (sPref ^^^ r)) / 2 = sPref ^^^ r by omega, hrec (hent.slot_lt _ hr)]
    · obtain ⟨_, _, _, A, hA, _, hfitA, hloc⟩ := locateMode2CellProg_framedTriple (u := u)
        hth hn hnU hU hfit hfr_tot hv hseeds hfr_rep hent (by omega)
      let hFin : Fin (bktTableCells #items + 2) :=
        ⟨evalSingleSeed c U n_max 25 θ (kickMinValidSalt c U n_max 25 θ (items.image Prod.snd))
          u.val (bktTableExp #items) + 2, Nat.add_lt_add_right (Nat.and_two_pow_sub_one_lt _ _) 2⟩
      have hrc := framedTriple_eq_comm (w := w)
        (framedTriple_readSubChunkGen hv hfr_rep A hfitA hFin) rfl
      simp only [hA.word_eq, (packMode2Word_pos _ A).ne', packMode2Word_and_one, ↓reduceIte]
      rw [show singleEvalCost c + 13 = singleEvalCost c + 9 + (4 + 0) by omega]
      framed_triple_step
      simp only [↓reduceIte]
      framed_triple_step
      by_cases hcz : A.read hFin = 0
      · simp only [hcz, ↓reduceIte]
        refine FramedTriple.pure ⟨rfl, (fun _ h => nomatch h), fun r hr => ?_⟩
        have hhit : A.read hFin = 1 + (sPref ^^^ r) := hA.cell_hit (r, u) hr
        exact absurd (hcz.symm.trans hhit) (by omega)
      · simp only [hcz, ↓reduceIte]
        refine FramedTriple.pure ⟨rfl, fun _ h => (Option.some.inj h).symm.trans_lt (hlt_cub _),
          fun r hr => ?_⟩
        rw [show A.read hFin = 1 + (sPref ^^^ r) from hA.cell_hit (r, u) hr,
          Nat.add_sub_cancel_left, hrec (hent.slot_lt _ hr)]

attribute [irreducible] sPrefRouterLookupGenProg

/-! ### 4. In-place Zone-1 router kick-update (`sPrefRouterKickUpdateGenProg`) -/

/-- Flat input record `(pcx, qenv, fc, sPref, rNew, uVal)` for `sPrefRouterKickUpdateGenProg`. -/
structure SPrefKickInput where
  /-- Runtime slot-payload context providing `sPrefVBAParams`. -/
  pcx : SlotPayloadCtx
  /-- Quotienting runtime environment (`Seeds 0..31`). -/
  qenv : QEnv
  /-- Flat cubby index `fc < totalCubbies n_max`. -/
  fc : ℕ
  /-- Preferred intra-cubby slot `sPref < cubbySize n_max`. -/
  sPref : ℕ
  /-- New resident intra-cubby slot `rNew < cubbySize n_max`. -/
  rNew : ℕ
  /-- Raw key word `uVal < U` of the relocated resident. -/
  uVal : ℕ

/-- Explicit `60`-word register encoding of `SPrefKickInput`. -/
word_enc_structure sPrefKickInputWords : SPrefKickInput where
  pcx : slotPayloadCtxWords,
  qenv : encQEnv,
  fc : wordWords,
  sPref : wordWords,
  rNew : wordWords,
  uVal : wordWords

instance : WordEncoding SPrefKickInput := ⟨60, sPrefKickInputWords⟩

/-- `O_c(1)` deterministic Word-RAM subroutine updating the resident intra-cubby slot of key `uVal`
at `(fc, sPref)` to `rNew` in place, preserving the Mode-2 salt `kickMinValidSalt`. -/
def sPrefRouterKickUpdateGenProg (d : SPrefKickInput) : Memory.Prog Unit := do
  let rc := d.pcx.rc
  let e6 ← pure (6 * rc.ell)
  if d.fc < rc.numCubbies then
    let cubSz ← pure (1 <<< e6)
    if d.sPref < cubSz ∧ d.rNew < cubSz then
      let idx ← pure (d.fc * cubSz + d.sPref)
      let xVal ← pure (d.sPref ^^^ d.rNew)
      let wEntry ← srReadSPrefEntryProg (d.pcx, idx)
      if wEntry = 0 then
        pure ()
      else if (wEntry &&& 1) = 1 then
        let wNew ← pure (1 + 2 * xVal)
        srWriteSPrefEntryProg ⟨d.pcx, idx, wNew⟩
      else
        let loc ← locateMode2CellProg ⟨d.pcx.frp, d.qenv, wEntry, d.uVal⟩
        if loc.found = 1 then
          let newCell ← pure (1 + xVal)
          let words' ← spliceSubChunkGenProg
            ⟨⟨d.pcx.frp, loc.delim, loc.data, loc.hIdx⟩, newCell⟩
          let wNew ← repackMode2WordProg ⟨d.pcx.frp, loc.cLog, loc.T, words'.1, words'.2⟩
          srWriteSPrefEntryProg ⟨d.pcx, idx, wNew⟩
        else pure ()
    else pure ()
  else pure ()

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`sPrefRouterKickUpdateGenProg`. -/
theorem realizesBounded_sPrefRouterKickUpdateGen :
    RealizesBounded .exact sPrefRouterKickUpdateGenProg
      sPrefKickInputWords (WordEncoding.encode (α := Unit))
      (fun w d s => VBAPre w (sPrefVBAParams d.pcx) s ∧ d.pcx.frp.base + 32 ≤ s.frontier ∧
        SaltedEvalEnv w d.qenv)
      (fun _ _ => 0) := by
  unfold sPrefRouterKickUpdateGenProg
  realize [realizesBounded_srReadSPrefEntry, realizesBounded_srWriteSPrefEntry,
    realizesBounded_locateMode2Cell, realizesBounded_spliceSubChunkGen,
    realizesBounded_repackMode2Word]
  all_goals
    rcases d with ⟨pcx, qenv, fc, sPref, rNew, uVal⟩
    dsimp only at *
    obtain ⟨hpre, hfr32, hq⟩ := h
    have ⟨henv, hv, _, _⟩ := hpre
    obtain ⟨_, _, _, _, _, _, hidx⟩ := sPref_arith_of_env henv
    try simp only [Nat.one_shiftLeft] at *
    try unfold Fits
  all_goals first
    | exact hq
    | refine vbaPre_mono hpre ?_
    | refine hv.mono ?_
    | refine hfr32.trans ?_
    | omega
    | (have := hidx fc (by omega)
       have : sPref ^^^ rNew < 2 ^ (6 * pcx.rc.ell) := Nat.xor_lt_two_pow (by omega) (by omega)
       omega)
  all_goals
    repeat refine le_trans ?_ (Memory.frontier_le_clientState _ _)
    exact le_rfl

private theorem mode2_write_fit {n_max G sPref rNew : ℕ}
    (h64e : 64 * Dynamic.logLogFactor n_max < bfr n_max)
    (hsPref : sPref < cubbySize n_max) (hrNew : rNew < cubbySize n_max)
    {A : MiniArray ℕ G} (hfit5 : G + 5 * nibblePref A G < bfr n_max / 2) (i : Fin G) :
    G + nibblePref (A.write i (1 + (sPref ^^^ rNew))) G ≤ bfr n_max := by
  set v := 1 + (sPref ^^^ rNew)
  rw [nibblePref_full_eq_sum, ← add_sum_erase _ _ (mem_univ i)] at hfit5
  rw [nibblePref_full_eq_sum, ← add_sum_erase _ _ (mem_univ i),
    show (A.write i v).data i = v from A.read_write_same i v,
    sum_congr rfl fun j hj => show nibbleSize ((A.write i v).data j) = nibbleSize (A.data j) from
      congrArg nibbleSize (A.read_write_of_ne (ne_of_mem_erase hj) v)]
  have hnib := nibbleSize_le_of_lt_two_pow (v := v) ((Nat.add_lt_add_of_le_of_lt
    Nat.one_le_two_pow (Nat.xor_lt_two_pow hsPref hrNew)).trans_eq
    ((Nat.mul_two _).symm.trans (Nat.pow_succ 2 (6 * Dynamic.logLogFactor n_max)).symm))
  omega

private theorem sPrefEntryRep_kickUpdate_mode2 {c U n_max sPref rOld rNew wEntry : ℕ}
    {u : Fin U} {θ : KickSeedPrefix c U n_max 32} {items : Finset (ℕ × Fin U)}
    (h64e : 64 * Dynamic.logLogFactor n_max < bfr n_max) (hrNew : rNew < cubbySize n_max)
    (hmem_old : (rOld, u) ∈ items) (hr_fresh : ∀ p ∈ items.erase (rOld, u), p.1 ≠ rNew)
    (hm2 : 2 ≤ #items) (hent : SPrefEntryRep c U n_max θ sPref items wEntry)
    (hminS_lt : kickMinValidSalt c U n_max 25 θ (items.image Prod.snd) < sMaxKick c n_max)
    {A : MiniArray ℕ (bktTableCells #items + 2)}
    (hA : SPrefMode2Array c U n_max θ sPref items
      (kickMinValidSalt c U n_max 25 θ (items.image Prod.snd)) wEntry A)
    (hfit5 : (bktTableCells #items + 2) + 5 * nibblePref A (bktTableCells #items + 2) <
      bfr n_max / 2) :
    let minS := kickMinValidSalt c U n_max 25 θ (items.image Prod.snd)
    let h := evalSingleSeed c U n_max 25 θ minS u.val (bktTableExp #items)
    let hFin : Fin (bktTableCells #items + 2) :=
      ⟨h + 2, Nat.add_lt_add_right (Nat.and_two_pow_sub_one_lt _ _) 2⟩
    let A' := A.write hFin (1 + (sPref ^^^ rNew))
    let items' := insert (rNew, u) (items.erase (rOld, u))
    SPrefEntryRep c U n_max θ sPref items' (packMode2Word (Nat.clog 2 #items) A') ∧
      (bktTableCells #items + 2) + nibblePref A' (bktTableCells #items + 2) ≤ bfr n_max := by
  intro minS h hFin A' items'
  have hcard : #items' = #items := by
    rw [card_insert_of_notMem fun m => hr_fresh _ m rfl, card_erase_of_mem hmem_old]
    omega
  have himg : items'.image Prod.snd = items.image Prod.snd := Finset.ext fun _ => by
    simp only [items', mem_image, mem_insert, mem_erase]
    exact ⟨fun ⟨p, hp, hx⟩ => hp.elim (fun e => ⟨_, hmem_old, (congrArg Prod.snd e).symm.trans hx⟩)
        fun ⟨_, hm⟩ => ⟨p, hm, hx⟩,
      fun ⟨p, hp, hx⟩ => if hpu : p.2 = u then ⟨_, Or.inl rfl, hpu.symm.trans hx⟩
        else ⟨p, Or.inr ⟨fun e => hpu (congrArg Prod.snd e), hp⟩, hx⟩⟩
  refine ⟨⟨hent.sPref_lt, fun p hp => (mem_insert.mp hp).elim (fun e =>
      (congrArg Prod.fst e).trans_lt hrNew) fun hm => hent.slot_lt p (mem_of_mem_erase hm),
    fun p₁ h1 p₂ h2 he => match mem_insert.mp h1, mem_insert.mp h2 with
      | .inl e1, .inl e2 => e1.trans e2.symm
      | .inl e1, .inr m2 => (hr_fresh p₂ m2 (he.symm.trans (congrArg Prod.fst e1))).elim
      | .inr m1, .inl e2 => (hr_fresh p₁ m1 (he.trans (congrArg Prod.fst e2))).elim
      | .inr m1, .inr m2 => hent.slot_inj p₁ (mem_of_mem_erase m1) p₂ (mem_of_mem_erase m2) he,
    hcard.trans_le hent.card_le, fun _ => by omega,
    fun _ _ hs => absurd ((congrArg Finset.card hs).trans (card_singleton _)) (by omega),
    fun _ => ?_⟩, mode2_write_fit h64e hent.sPref_lt hrNew hfit5 hFin⟩
  simp only [himg]
  have hcast : ∀ m (hm : #items = m), ∃ B : MiniArray ℕ (bktTableCells m + 2),
      packMode2Word (Nat.clog 2 #items) A' = packMode2Word (Nat.clog 2 m) B ∧
      ∀ j (hj : j < bktTableCells m + 2), B.data ⟨j, hj⟩ = A'.read ⟨j, hm ▸ hj⟩ := by
    rintro _ rfl
    exact ⟨A', rfl, fun _ _ => rfl⟩
  obtain ⟨B, hB_pk, hB_d⟩ := hcast _ hcard.symm
  have hne {j} (hj : j < bktTableCells #items' + 2) (hjn : j ≠ h + 2) :
      B.data ⟨j, hj⟩ = A.data ⟨j, hcard ▸ hj⟩ :=
    (hB_d j hj).trans (A.read_write_of_ne (fun he => hjn (congrArg Fin.val he)) _)
  have hidx (v : ℕ) : evalSingleSeed c U n_max 25 θ minS v (bktTableExp #items') =
      evalSingleSeed c U n_max 25 θ minS v (bktTableExp #items) := by rw [hcard]
  refine ⟨hminS_lt, B, hB_pk,
    (hne _ (Nat.ne_of_lt (Nat.succ_pos _))).trans (hA.card_eq.trans hcard.symm),
    (hne _ (Nat.ne_of_lt (Nat.succ_lt_succ (Nat.succ_pos _)))).trans hA.salt_eq, ?_, ?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp'
    · exact (hB_d _ _).trans ((congrArg A'.read (Fin.ext (congrArg (· + 2) (hidx u.val)))).trans
        (A.read_write_same hFin _))
    · obtain ⟨hp_ne, hp_it⟩ := mem_erase.mp hp'
      have hfe := congrArg (· + 2) (hidx p.2.val)
      refine (hne _ fun he => hp_ne (hent.slot_inj p hp_it (rOld, u) hmem_old ?_)).trans
        ((congrArg A.data (Fin.ext hfe)).trans (hA.cell_hit p hp_it))
      have hx := congrArg (sPref ^^^ ·) (Nat.add_left_cancel ((hA.cell_hit p hp_it).symm.trans
        ((congrArg A.data (Fin.ext (hfe.symm.trans he))).trans (hA.cell_hit (rOld, u) hmem_old))))
      simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using hx
  · intro h' hh' hno'
    have hh'_ne : h' ≠ h := fun e => hno' _ (mem_insert_self _ _) ((hidx u.val).trans e.symm)
    exact (hne _ fun he => hh'_ne (Nat.add_right_cancel he)).trans
      (hA.cell_zero h' (hh'.trans_eq (congrArg bktTableCells hcard)) fun p hp heq =>
        if hpu : p.2 = u then hh'_ne (heq.symm.trans (by rw [hpu]))
        else hno' p (mem_insert_of_mem (mem_erase.mpr
          ⟨fun e => hpu (congrArg Prod.snd e), hp⟩)) ((hidx p.2.val).trans heq))

/-- `Memory.FramedTriple` specification (`cost ≤ singleEvalCost c + 123`, frame `vbaOwnedWords`) for
`sPrefRouterKickUpdateGenProg`: relocates `(rOld, u) ∈ items` to `(rNew, u)` in place, preserving
`SPrefEntryRep` on `insert (rNew, u) (items.erase (rOld, u))` and satisfying `VBAWritePost`. -/
theorem sPrefRouterKickUpdateGenProg_framedTriple {c U V w k n_max base fc sPref rOld rNew : ℕ}
    {u : Fin U} {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w)
    (hfr_tot : base + totalSpace (largeParams c U V w k n_max) ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hseeds : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr_rep : FRTablesRep (mkFRTablesParams c w n_max base) s.mem)
    {sPrefArr : ℕ → MiniArray ℕ (baseSubChunk n_max)}
    (hvba_rep : VarBitArrayRep (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base))
      sPrefArr s.mem)
    (hsub_nib : ∀ j : Fin (baseSubChunk n_max),
      j ≠ ⟨(fc * cubbySize n_max + sPref) % baseSubChunk n_max,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ →
      nibbleSize ((sPrefArr ((fc * cubbySize n_max + sPref) / baseSubChunk n_max)).data j) ≤
        1030 * (Dynamic.logLogFactor n_max) ^ 3)
    (hbudget : vbaActivePageCount (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base)) s.mem +
      1 ≤ (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base)).maxPages)
    (hfc : fc < totalCubbies n_max) (hrNew : rNew < cubbySize n_max)
    {items : Finset (ℕ × Fin U)} (hmem_old : (rOld, u) ∈ items)
    (hr_fresh : ∀ p ∈ items.erase (rOld, u), p.1 ≠ rNew)
    (hent : SPrefEntryRep c U n_max θ sPref items
      ((sPrefArr ((fc * cubbySize n_max + sPref) / baseSubChunk n_max)).read
        ⟨(fc * cubbySize n_max + sPref) % baseSubChunk n_max,
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩)) :
    let pcx := mkSlotPayloadCtx c U V w k n_max base
    let vp := sPrefVBAParams pcx
    let idx := fc * cubbySize n_max + sPref
    let G := baseSubChunk n_max
    let inSc : Fin G := ⟨idx % G, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    let items' := insert (rNew, u) (items.erase (rOld, u))
    Memory.FramedTriple w s
      (sPrefRouterKickUpdateGenProg ⟨pcx, mkQEnv c U w k n_max base, fc, sPref, rNew, u.val⟩)
      (singleEvalCost c + 123) (vbaOwnedWords vp) fun _ s' =>
        ∃ wNew,
          VBAWritePost vp
            (Function.update sPrefArr (idx / G) ((sPrefArr (idx / G)).write inSc wNew)) s () s' ∧
          SPrefEntryRep c U n_max θ sPref items' wNew := by
  have hfit := hwf.frontier_fits.of_le hfr_tot
  obtain ⟨hv, h64e, h64b, hsh, hfc', hfrp, hrd⟩ :=
    sPref_read_setup hth hn hfit hfr_tot hfr_rep hvba_rep hfc hent.sPref_lt
  have hwr {S : Finset (ℕ × Fin U)} {wNew : ℕ} (he : SPrefEntryRep c U n_max θ sPref S wNew) :=
    sPref_write_entry_ft hth hn hfr_tot hwf hfr_rep hvba_rep hsub_nib hbudget hfc he
  simp only [sPrefRouterKickUpdateGenProg, pure_bind, hfc', hsh, hent.sPref_lt, hrNew, and_self,
    hfrp, ↓reduceIte]
  rw [show singleEvalCost c + 123 = 10 + (singleEvalCost c + 113) by omega]
  framed_triple_step
  have hpos : 1 ≤ #items := Finset.card_pos.mpr ⟨(rOld, u), hmem_old⟩
  by_cases hc1 : #items = 1
  · obtain ⟨p₀, hsing⟩ := Finset.card_eq_one.mp hc1
    rw [hsing, Finset.mem_singleton] at hmem_old
    rw [← hmem_old] at hsing
    obtain ⟨hne0, hand1⟩ := mode1_word_tags (sPref ^^^ rOld)
    have he := sPrefEntryRep_singleton θ u hent.sPref_lt hrNew
    simp only [hent.mode1 rOld u hsing, hne0, hand1, ↓reduceIte]
    simp only [hsing, Finset.erase_singleton, Finset.insert_empty]
    exact (hwr he).mono (by omega) fun _ _ hp => ⟨_, hp, he⟩
  · obtain ⟨hcl1, hcl_b, hminS_lt, A, hA, hfit5, hfitA, hloc⟩ := locateMode2CellProg_framedTriple
      (u := u) hth hn hnU hU hfit hfr_tot hv hseeds hfr_rep hent (by omega)
    obtain ⟨hent', hfitA'⟩ := sPrefEntryRep_kickUpdate_mode2 h64e hrNew hmem_old hr_fresh
      (by omega) hent hminS_lt hA hfit5
    have hspl := framedTriple_eq_comm (w := w) (framedTriple_spliceSubChunkGen hv hfr_rep A _
      (1 + (sPref ^^^ rNew)) hfitA hfitA') rfl
    have hrep := framedTriple_eq_comm (w := w) (repackMode2WordProg_framedTriple hv hfr_rep hcl1
      hcl_b _ hfitA' (show _ + 4 * bfr n_max + _ + 3 ≤ w by omega)) rfl
    simp only [hA.word_eq, (packMode2Word_pos _ A).ne', packMode2Word_and_one, ↓reduceIte]
    rw [show singleEvalCost c + 113 = singleEvalCost c + 9 + (8 + (2 + 94)) by omega]
    framed_triple_step
    simp only [↓reduceIte]
    iterate 2 framed_triple_step
    exact (hwr hent').mono le_rfl fun _ _ hp => ⟨_, hp, hent'⟩

attribute [irreducible] sPrefRouterKickUpdateGenProg

/-! ### 5. Closed source-level non-vacuity witness -/

private theorem sPref_witness_mode1 :
    let n := kickThreshold 1
    let w := 2 * bMinKick 1 + 100
    let pcx := mkSlotPayloadCtx 1 n n w 1 n 0
    let vp := sPrefVBAParams pcx
    let θ := extractSeedPrefix 0 1 n w n 32 (fun _ => 0)
    let u₀ : Fin n := ⟨0, Nat.two_pow_pos _⟩
    let arr₀ : ℕ → MiniArray ℕ (baseSubChunk n) := fun _ => MiniArray.init 0
    let arr₁ := Function.update arr₀ 0 ((arr₀ 0).write ⟨0, Nat.two_pow_pos _⟩ 3)
    ∃ s₀ s₁ : Memory.State,
      n < 2 ^ w ∧ Fits w (0 + totalSpace (largeParams 1 n n w 1 n)) ∧
      0 + totalSpace (largeParams 1 n n w 1 n) ≤ s₀.frontier ∧
      0 + totalSpace (largeParams 1 n n w 1 n) ≤ s₁.frontier ∧
      VBAPre w vp s₁ ∧ pcx.frp.base + 32 ≤ s₁.frontier ∧ Memory.WellFormed w s₁ ∧
      FRTablesRep pcx.frp s₀.mem ∧ FRTablesRep pcx.frp s₁.mem ∧
      SeedPrefixRep 0 1 n w n 32 θ s₀.mem ∧ SeedPrefixRep 0 1 n w n 32 θ s₁.mem ∧
      VarBitArrayRep vp arr₀ s₀.mem ∧ VarBitArrayRep vp arr₁ s₁.mem ∧
      vbaActivePageCount vp s₁.mem + 1 ≤ vp.maxPages ∧
      0 < totalCubbies n ∧ 2 < cubbySize n ∧ SPrefEntryRep 1 n n θ 0 {(1, u₀)} 3 := by
  intro n w pcx vp θ u₀ arr₀ arr₁
  have hn : n < 2 ^ w :=
    Nat.pow_lt_pow_right Nat.one_lt_two (show bMinKick 1 < 2 * bMinKick 1 + 100 by omega)
  obtain ⟨s₀, hwf, hfr, hfr_r, _, _, _, hsp, hseeds, _⟩ :=
    SaltBuildEnv.exists_init_witness (fun _ => 0) (fun _ => Nat.two_pow_pos _) (fun _ _ => rfl)
  have hfr0 : 0 + totalSpace (largeParams 1 n n w 1 n) ≤ s₀.frontier :=
    ((Nat.zero_add _).trans hfr.symm).le
  have hfit : Fits w (0 + totalSpace (largeParams 1 n n w 1 n)) := hwf.frontier_fits.of_le hfr0
  have hpre := sPrefVBAPre_mkSlotPayloadCtx (c := 1) (U := n) (V := n) (k := 1) (n_max := n)
    le_rfl hn hfit hfr0
  have ⟨henv, _, haA, _⟩ := hpre
  have hell : 65 ≤ Dynamic.logLogFactor n := sixtyFive_le_logLogFactor (c := 1) le_rfl
  obtain ⟨_, hG8, _, _⟩ := baseSubChunk_bounds hell
  have hquota : vbaActivePageCount vp s₀.mem + 2 * Dynamic.logLogFactor n + 64 ≤ vp.maxPages :=
    vbaActivePages_add_two_ell_le_slicePages (c := 1) (U := n) (V := n) (k := 1) le_rfl henv hsp
      rfl le_rfl (show 6 * Dynamic.logLogFactor n + 40 ≤ baseSubChunk n by omega)
      (by simp only [nibblePref_init_zero, Finset.sum_const_zero, Nat.mul_zero, Nat.zero_le])
  have hfc0 : 0 < totalCubbies n :=
    Nat.mul_pos (Nat.two_pow_pos _) (cubbiesPerFac_bounds (c := 1) le_rfl).bot_lt
  have h2_cub : 2 < cubbySize n := (by decide : 2 < 2 ^ 2).trans_le
    (Nat.pow_le_pow_right two_pos (show 2 ≤ 6 * Dynamic.logLogFactor n by omega))
  have hm1 : SPrefEntryRep 1 n n θ 0 {(1, u₀)} 3 := by
    rw [show (3 : ℕ) = 1 + 2 * (0 ^^^ 1) by decide]
    exact sPrefEntryRep_singleton θ u₀ (Nat.two_pow_pos _) (by omega)
  have hwr := sPref_write_entry_ft (c := 1) (n_max := n) (sPrefArr := arr₀) le_rfl hn hfr0 hwf
    hfr_r hsp (fun _ _ => Nat.zero_le _)
    (show vbaActivePageCount vp s₀.mem + 1 ≤ vp.maxPages by omega) hfc0 hm1
  simp only [Nat.zero_mul, Nat.zero_add, Nat.zero_div, Nat.zero_mod] at hwr
  obtain ⟨_, s₁, _, _, _, _, hpost⟩ := hwr.exists_eq
  obtain ⟨hfr_eq1, hmem1, _⟩ := hpost.mod
  have hout : ∀ a, headerWords ≤ a → a < offAuxRegion 1 w n 20 → s₁.mem a = s₀.mem a :=
    fun a hlo hhi => hmem1 a fun hin => by
      have hph : (largeParams 1 n n w 1 n).hSpace = offAuxRegion 1 w n 32 := rfl
      simp only [vbaOwnedWords, sPrefVBAParams, mkSlotPayloadCtx, mkFRTablesParams,
        mkSlotRouterCtx, SlotRouterCtx.offReg, Set.mem_union, Set.mem_Ico] at hin
      wram_omega
  have hfr_r1 : FRTablesRep pcx.frp s₁.mem := FRTablesRep.congr henv.w_pos hfr_r fun a ha => by
    have hb := frp_allRegion_bounds_mkSlotPayloadCtx (c := 1) le_rfl hn ha
    exact (hout a (by wram_omega) (by wram_omega)).symm
  have hseeds1 : SeedPrefixRep 0 1 n w n 32 θ s₁.mem :=
    SeedPrefixRep.congr_mem henv.w_pos hseeds fun a ha1 ha2 => hout a (by omega) (ha2.trans_le (by
      have hs0 := first32Seeds_le_offAux0 1 w n
      wram_omega))
  have hpg : vbaActivePageCount vp s₁.mem ≤ vbaActivePageCount vp s₀.mem + 1 :=
    hpost.activePageCount_le
  have h32_fr : pcx.frp.base + 32 ≤ s₁.frontier :=
    (Nat.add_le_add_left (vbaDisjoint_sPrefVBA (c := 1) (U := n) (V := n) (w := w) (k := 1)
      (n_max := n) (base := 0)).1 _).trans
      ((Nat.le_add_right _ _).trans (haA.trans_eq hfr_eq1.symm))
  exact ⟨s₀, s₁, hn, hfit, hfr0, hfr0.trans_eq hfr_eq1.symm, vbaPre_mono hpre hfr_eq1.symm.le,
    h32_fr, hpost.wf, hfr_r, hfr_r1, hseeds, hseeds1, hsp, hpost.rep, by omega, hfc0, h2_cub, hm1⟩

/-- Closed source-level non-vacuity witness on the all-zero `SaltBuildEnv.exists_init_witness`
arena: checks the realization safety preconditions (`VBAPre`, `pcx.frp.base + 32 ≤ s₁.frontier`,
and `SaltedEvalEnv`), exercises `sPrefRouterLookupGenProg_framedTriple` on the empty Mode-0 bucket
at slot `0`, writes the Mode-1 singleton `{(1, 0)}` (word `3`) at slot `0` while preserving
`FRTablesRep` and `SeedPrefixRep`, and on the resulting state exercises both
`sPrefRouterLookupGenProg_framedTriple` (yielding `some 1`) and
`sPrefRouterKickUpdateGenProg_framedTriple` relocating `(1, 0)` to `(2, 0)`. Does not invoke native
compiled execution or exercise a collision-free multi-key (`m ≥ 2`) Mode-2 bucket under
`Seed 25`. -/
private example :
    let n_max := kickThreshold 1
    let w := 2 * bMinKick 1 + 100
    let pcx := mkSlotPayloadCtx 1 n_max n_max w 1 n_max 0
    let qenv := mkQEnv 1 n_max w 1 n_max 0
    let vp := sPrefVBAParams pcx
    let θ := extractSeedPrefix 0 1 n_max w n_max 32 (fun _ => 0)
    let u₀ : Fin n_max := ⟨0, Nat.two_pow_pos _⟩
    let arr₀ : ℕ → MiniArray ℕ (baseSubChunk n_max) := fun _ => MiniArray.init 0
    let arr₁ := Function.update arr₀ 0 ((arr₀ 0).write ⟨0, Nat.two_pow_pos _⟩ 3)
    ∃ s₀ s₁ : Memory.State,
      VBAPre w vp s₁ ∧ pcx.frp.base + 32 ≤ s₁.frontier ∧ SaltedEvalEnv w qenv ∧
      Memory.FramedTriple w s₀ (sPrefRouterLookupGenProg ⟨pcx, qenv, 0, 0, 0⟩)
        (singleEvalCost 1 + 23) ∅
        (fun out t => t = s₀ ∧ ∀ r, out = some r → r < cubbySize n_max) ∧
      Memory.FramedTriple w s₁ (sPrefRouterLookupGenProg ⟨pcx, qenv, 0, 0, 0⟩)
        (singleEvalCost 1 + 23) ∅ (fun out t => t = s₁ ∧ out = some 1) ∧
      Memory.FramedTriple w s₁ (sPrefRouterKickUpdateGenProg ⟨pcx, qenv, 0, 0, 2, 0⟩)
        (singleEvalCost 1 + 123) (vbaOwnedWords vp) (fun _ s₂ => ∃ wNew,
          VBAWritePost vp (Function.update arr₁ 0
            ((arr₁ 0).write ⟨0, Nat.two_pow_pos _⟩ wNew)) s₁ () s₂ ∧
          SPrefEntryRep 1 n_max n_max θ 0 {(2, u₀)} wNew) := by
  intro n w pcx qenv vp θ u₀ arr₀ arr₁
  obtain ⟨s₀, s₁, hn, hfit, hfr0, hfr1, hpre1, h32_fr, hwf1, hfr_r, hfr_r1, hseeds, hseeds1,
    hsp, hsp1, hbud1, hfc0, h2_cub, hm1⟩ := sPref_witness_mode1
  have harr1 : arr₁ ((0 * cubbySize n + 0) / baseSubChunk n) =
      (arr₀ 0).write ⟨0, Nat.two_pow_pos _⟩ 3 := by
    simp only [arr₁, Nat.zero_mul, Nat.zero_add, Nat.zero_div, Function.update_self]
  have hent1 : SPrefEntryRep 1 n n θ 0 {(1, u₀)}
      ((arr₁ ((0 * cubbySize n + 0) / baseSubChunk n)).read
        ⟨(0 * cubbySize n + 0) % baseSubChunk n, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) := by
    rw [harr1]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.zero_mod, MiniArray.read_write_same]
    exact hm1
  refine ⟨s₀, s₁, hpre1, h32_fr,
    SaltedEvalEnv.mk 1 n 1 n 0 le_rfl hn le_rfl hn.le (fits_first32Seeds_of_totalSpace hfit) rfl,
    (sPrefRouterLookupGenProg_framedTriple (c := 1) (n_max := n) (u := u₀) le_rfl hn le_rfl hn.le
      hfit hfr0 hseeds hfr_r hsp hfc0 (sPrefEntryRep_empty θ (Nat.two_pow_pos _))).mono le_rfl
      fun _ _ ⟨ht, hlt, _⟩ => ⟨ht, hlt⟩,
    (sPrefRouterLookupGenProg_framedTriple (c := 1) (n_max := n) (u := u₀) (sPrefArr := arr₁)
      le_rfl hn le_rfl hn.le hfit hfr1 hseeds1 hfr_r1 hsp1 hfc0 hent1).mono
      le_rfl fun _ _ ⟨ht, _, hhit⟩ => ⟨ht, hhit 1 (Finset.mem_singleton_self _)⟩, ?_⟩
  have hku := sPrefRouterKickUpdateGenProg_framedTriple (c := 1) (n_max := n) (rOld := 1)
    (rNew := 2) (u := u₀) (sPrefArr := arr₁) le_rfl hn le_rfl hn.le hfr1 hwf1 hseeds1 hfr_r1
    hsp1 (fun j hj => by
      rw [harr1]
      change nibbleSize (((arr₀ 0).write ⟨0, Nat.two_pow_pos _⟩ 3).read j) ≤ _
      rw [MiniArray.read_write_of_ne _
        (by simpa only [Nat.zero_mul, Nat.zero_add, Nat.zero_mod] using hj)]
      exact Nat.zero_le _)
    hbud1 hfc0 h2_cub (Finset.mem_singleton_self _)
    (fun _ hp => (Finset.notMem_empty _ (Finset.erase_singleton (1, u₀) ▸ hp)).elim) hent1
  simp only [Nat.zero_mul, Nat.zero_add, Nat.zero_div, Nat.zero_mod, Finset.erase_singleton,
    Finset.insert_empty] at hku
  exact hku

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
