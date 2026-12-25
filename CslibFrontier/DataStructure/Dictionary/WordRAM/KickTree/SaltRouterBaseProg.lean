/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltBuildBaseProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayWrite
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb

/-!
# Zone-1 Salted Preferred-Slot Router Base Layer (`SaltRouterBaseProg`)

This module defines the Mode-0 / Mode-1 / Mode-2 representation invariants, deterministic sub-chunk
fit and global `SlotMeta` page-quota bounds, and `O(1)` Word-RAM entry-access and Mode-2
packing/unpacking subroutines for the Zone-1 intra-cubby preferred-slot router (`sPrefVBAParams`,
`instIdx = 1`, `AuxRegions 20..22`, `Seed 25`) of the large-capacity quotiented `k`-kick tree
(`kickThreshold c ≤ n_max`, [BenderFarachColtonKuszmaulKuszmaulLiu2022], `arXiv:2111.00602v2`,
Sections 4.2–4.3 and 5.1–5.3):

1. **Mode-0 / Mode-1 / Mode-2 Router Words**:
   - Mode 0 (`m = 0`): `0`.
   - Mode 1 (`m = 1`, singleton `(r, u)`): `1 + 2 * (sPref ^^^ r)` (odd, encoding the XOR
     displacement between preferred slot `sPref` and resident intra-cubby slot `r`).
   - Mode 2 (`2 ≤ m ≤ bktCapKick n_max`): `packMode2Word (Nat.clog 2 m) A` (positive even word with
     a unary `cLog` prefix, a terminating `0` bit, and `1 + packCombined4 A` for
     `A : MiniArray ℕ (bktTableCells m + 2)` storing `A[0] = m`, `A[1] = kickMinValidSalt`, and
     `A[h + 2] = 1 + (sPref ^^^ r)` for each resident `(r, u)`).
2. **Deterministic Fit and Page-Quota Bounds**: proves `sMaxKick c n_max < 2 ^ (2 * ell)`,
   `bktCapKick` and `bktTableCells` bounds, Mode-2 inner fit (`≤ 4100 * ell ^ 3 < bfr n_max / 2`),
   per-entry nibble bound (`≤ 1030 * ell ^ 3`), outer `baseSubChunk` sub-chunk fit, and the
   `7800 * n_max * metaBits` global `VarBitArray` page-headroom bound against `vbaSlicePages`.
3. **Entry-Access and Mode-2 Pack/Unpack Subroutines**: provides `srReadSPrefEntryProg`,
   `srWriteSPrefEntryProg`, `unpackMode2WordsProg`, and `repackMode2WordProg` with flat
   `word_enc_structure` records, frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`)
   certificates, and `Memory.FramedTriple` specifications.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.packMode2Word`, `buildMode2MiniArray`: pure
  Mode-2 single-word encoder and canonical `(bktTableCells m + 2)`-entry `MiniArray` builder.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SPrefMode2Array`, `SPrefEntryRep`,
  `SPrefRouterRep`: Mode-2 mini-array layout, per-bucket entry invariant, and global Zone-1
  `sPrefVBAParams` router invariant.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SPrefWriteInput`, `sPrefWriteInputWords`,
  `srReadSPrefEntryProg`, `srWriteSPrefEntryProg`: flat `28`-word write input record and
  non-exposed irreducible `sPrefVBAParams` entry reader and writer.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.Mode2UnpackOut`, `mode2UnpackOutWords`,
  `Mode2RepackInput`, `mode2RepackInputWords`, `unpackMode2WordsProg`, `repackMode2WordProg`: flat
  `4`-word unpack output and `12`-word repack input records and non-exposed irreducible `O(1)`
  Mode-2 word unpacker and repacker.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.packMode2Word_pos`, `packMode2Word_and_one`,
  `packMode2Word_lt`: positivity, evenness, and bit-width bound for `packMode2Word`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SPrefEntryRep.key_inj`, `sPrefEntryRep_empty`,
  `sPrefEntryRep_singleton`: derived key-injectivity of `SPrefEntryRep` and the empty-bucket
  Mode-0 and singleton Mode-1 constructors.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.sMaxKick_lt_two_pow_two_ell`,
  `bktCapKick_lt_eight_ell`, `bktTableCells_mono`: large-regime salt-cap, bucket-capacity, and
  mini-table monotonicity bounds.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.mode2Inner_fit`, `SPrefMode2Array.fit`,
  `sPrefMode2_extract`, `sPrefEntry_nibbleSize_le`, `sPrefSubChunk_fit`,
  `sPrefSubChunk_write_fit`: deterministic Mode-2 inner fit, Mode-2 extraction (recovering
  `kickSaltCollisionFree` and fit bounds), per-entry nibble bound, and outer `baseSubChunk` fit
  bounds.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.vbaActivePages_add_two_ell_le_slicePages`:
  global `VarBitArray` page-headroom bound (`+ 2 * logLogFactor n_max + 64 ≤ vbaSlicePages`) under
  `5 * ∑ nibblePref ≤ 7800 * n_max * metaBits`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.vbaDisjoint_sPrefVBA`,
  `fits_first32Seeds_of_totalSpace`, `sPrefVBAPre_mkSlotPayloadCtx`, `sPref_arith_of_env`: layout
  disjointness, first-`32`-seed address-fit, `VBAPre` constructor, and shared word-width
  arithmetic bounds for `sPrefVBAParams`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizesBounded_srReadSPrefEntry`,
  `srReadSPrefEntryProg_framedTriple`, `realizesBounded_srWriteSPrefEntry`,
  `srWriteSPrefEntryProg_framedTriple`: frontier-bounded `RealizesBounded .exact` certificates and
  `Memory.FramedTriple` specifications (`cost ≤ 10` over `∅` and `cost ≤ 94` over `vbaOwnedWords`).
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizesBounded_unpackMode2Words`,
  `unpackMode2WordsProg_framedTriple`, `realizesBounded_repackMode2Word`,
  `repackMode2WordProg_framedTriple`: frontier-bounded `RealizesBounded .exact` certificates and
  `∅`-frame `Memory.FramedTriple` specifications (`cost ≤ 4` and `cost ≤ 2`).

## Implementation notes

* All four subroutines achieve frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`, zero
  auxiliary local work) because `vbaReadGenProg`, `vbaWriteGenProg`, `lookupFirstZeroSliceProg`,
  and `lookupSelect1Prog` all provide `RealizesBounded .exact`. Their safety preconditions omit
  all representation invariants (`FRTablesRep`, `VarBitArrayRep`, `SPrefEntryRep`).
* `SPrefEntryRep` omits `kickSaltCollisionFree` and key-injectivity as stored fields: the former
  follows from `minS < sMaxKick c n_max` via `Probability.saltCollisionFree_minValidSalt` (returned
  by `sPrefMode2_extract`), and the latter follows from `SPrefMode2Array.cell_hit` by XOR
  cancellation (`SPrefEntryRep.key_inj`).
* `unpackMode2WordsProg_framedTriple` requires only `(T + 2) + nibblePref A (T + 2) ≤ frp.b`
  (because `select1Entry` reduces modulo `2 ^ frp.b`) and derives `cLog < frp.b` from `T`;
  `repackMode2WordProg_framedTriple` uses the exact runtime width guard
  `(T + 2) + nibblePref A (T + 2) + 4 * frp.b + cLog + 3 ≤ frp.w`.
* A closed source-level `private example` builds on `SaltBuildEnv.exists_init_witness` with an
  all-zero initial memory, checking `fits_first32Seeds_of_totalSpace`,
  `sPrefVBAPre_mkSlotPayloadCtx`, `SPrefRouterRep` on empty buckets,
  `vbaActivePages_add_two_ell_le_slicePages`, `srReadSPrefEntryProg_framedTriple` at slot `0`,
  a Mode-1 `SPrefEntryRep` and `srWriteSPrefEntryProg_framedTriple` at slot `0`, and
  `repackMode2WordProg_framedTriple` / `unpackMode2WordsProg_framedTriple` (via `mode2Inner_fit`)
  on `buildMode2MiniArray 2 0 (fun _ => 0)`. It does not invoke native compiled execution or
  construct a collision-free multi-key (`m ≥ 2`) `SPrefEntryRep` bucket under `Seed 25`.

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
open scoped BigOperators

attribute [local wram_arith] offAuxRegion headerWords qTabKick SuccinctWhp.qTabWhp SuccinctWhp.cEff

/-! ### 1. Mode-2 word packing and `SPrefRouterRep` -/

/-- Mode-2 router word packing `cLog` in unary (`2 ^ cLog - 1` followed by a `0` bit) together with
`1 + packCombined4 A`, shifted left by `1` so the encoded word is positive and even. -/
@[expose] def packMode2Word {G : ℕ} (cLog : ℕ) (A : MiniArray ℕ G) : ℕ :=
  2 * ((2 ^ cLog - 1) + 2 ^ (cLog + 1) * (1 + packCombined4 A))

/-- Every Mode-2 router word is strictly positive (distinguishing it from Mode 0). -/
theorem packMode2Word_pos {G : ℕ} (cLog : ℕ) (A : MiniArray ℕ G) :
    0 < packMode2Word cLog A :=
  Nat.mul_pos two_pos
    (Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.add_pos_left one_pos _)))

/-- Every Mode-2 router word has least-significant bit `0` (distinguishing it from Mode 1). -/
theorem packMode2Word_and_one {G : ℕ} (cLog : ℕ) (A : MiniArray ℕ G) :
    packMode2Word cLog A &&& 1 = 0 :=
  (Nat.and_one_is_mod _).trans (Nat.mul_mod_right 2 _)

private theorem two_pow_pred_lt_succ (n : ℕ) : 2 ^ n - 1 < 2 ^ (n + 1) :=
  (Nat.sub_lt (Nat.two_pow_pos n) one_pos).trans
    (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self n))

private theorem packMode2Word_shiftRight_one {G : ℕ} (cLog : ℕ) (A : MiniArray ℕ G) :
    packMode2Word cLog A >>> 1 = (2 ^ cLog - 1) + 2 ^ (cLog + 1) * (1 + packCombined4 A) := by
  rw [Nat.shiftRight_eq_div_pow, pow_one, packMode2Word, Nat.mul_div_right _ two_pos]

private theorem packMode2Inner_firstZero {G b cLog : ℕ} (A : MiniArray ℕ G) (hlt : cLog < b) :
    firstZeroSliceEntry b b (packMode2Word cLog A >>> 1) = cLog := by
  rw [firstZeroSliceEntry_eq_select1 le_rfl]
  set x := packMode2Word cLog A >>> 1
  set inv := (x &&& (2 ^ b - 1)) ^^^ (2 ^ b - 1)
  have hinv_lt : inv < 2 ^ b := Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _)
    (Nat.sub_lt (Nat.two_pow_pos b) one_pos)
  have hm : x % 2 ^ (cLog + 1) = 2 ^ cLog - 1 := by
    rw [show x = _ from packMode2Word_shiftRight_one cLog A, Nat.mul_comm (2 ^ (cLog + 1)),
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (two_pow_pred_lt_succ cLog)]
  have htb : ∀ j ≤ cLog, inv.testBit j = !decide (j < cLog) := fun j hj => by
    have ht := congrArg (Nat.testBit · j) hm
    simp only [Nat.testBit_mod_two_pow, decide_eq_true (Nat.lt_succ_of_le hj), Bool.true_and,
      Nat.testBit_two_pow_sub_one] at ht
    simp only [inv, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      decide_eq_true (lt_of_le_of_lt hj hlt), Bool.and_true, ht, Bool.bne_true]
  have hrk : FourRussians.rank1 b ⟨inv, hinv_lt⟩ ⟨cLog, hlt.trans (Nat.lt_succ_self b)⟩ = 0 := by
    rw [FourRussians.rank1_eq_sum_testBit]
    exact Finset.sum_eq_zero fun i hi => by
      rw [htb i (Finset.mem_range.mp hi).le, decide_eq_true (Finset.mem_range.mp hi)]
      rfl
  simpa only [hrk] using select1Entry_rank1_of_testBit hinv_lt hlt
    (by rw [htb cLog le_rfl, decide_eq_false (Nat.lt_irrefl cLog), Bool.not_false])

/-- Bit-width upper bound for a packed Mode-2 router word. -/
theorem packMode2Word_lt {G : ℕ} (cLog : ℕ) (A : MiniArray ℕ G) :
    packMode2Word cLog A < 2 ^ (cLog + 3 + G + 5 * nibblePref A G) := by
  have hpk : 1 + packCombined4 A ≤ 2 ^ (G + 5 * nibblePref A G) := by
    have := packCombined4_lt A
    omega
  have hmul : 2 ^ (cLog + 1) * (1 + packCombined4 A) ≤ 2 ^ (cLog + 1 + (G + 5 * nibblePref A G)) :=
    (Nat.mul_le_mul_left _ hpk).trans_eq (Nat.pow_add 2 _ _).symm
  have hlo : 2 ^ cLog - 1 < 2 ^ (cLog + 1 + (G + 5 * nibblePref A G)) :=
    (two_pow_pred_lt_succ cLog).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _))
  set E := cLog + 1 + (G + 5 * nibblePref A G) with hE
  have hexp : cLog + 3 + G + 5 * nibblePref A G = E + 1 + 1 := by omega
  rw [packMode2Word, hexp, Nat.pow_succ 2 (E + 1), Nat.pow_succ 2 E]
  omega

/-- Pure canonical Mode-2 `MiniArray ℕ (bktTableCells m + 2)` with header `(m, minS)` and cell map
`cellFn : ℕ → ℕ` (`0` for an empty cell, `1 + (sPref ^^^ r)` for an occupied cell). -/
@[expose] def buildMode2MiniArray (m minS : ℕ) (cellFn : ℕ → ℕ) :
    MiniArray ℕ (bktTableCells m + 2) :=
  ⟨fun i =>
    if i.val = 0 then m
    else if i.val = 1 then minS
    else cellFn (i.val - 2)⟩

/-- Mode-2 mini-array layout invariant tying `wEntry` and
`A : MiniArray ℕ (bktTableCells #items + 2)` to the resident `(r, u)` pairs `items` under `Seed 25`
at salt `minS`. -/
structure SPrefMode2Array (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32)
    (sPref : ℕ) (items : Finset (ℕ × Fin U)) (minS wEntry : ℕ)
    (A : MiniArray ℕ (bktTableCells #items + 2)) : Prop where
  /-- Encoded router word equals `packMode2Word (Nat.clog 2 #items) A`. -/
  word_eq : wEntry = packMode2Word (Nat.clog 2 #items) A
  /-- Header cell `0` stores the bucket cardinality `#items`. -/
  card_eq : A.data ⟨0, Nat.succ_pos _⟩ = #items
  /-- Header cell `1` stores the salt `minS`. -/
  salt_eq : A.data ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩ = minS
  /-- Each resident `(r, u)` stores `1 + (sPref ^^^ r)` at its hashed cell `h + 2`. -/
  cell_hit : ∀ p ∈ items,
    let h := evalSingleSeed c U n_max 25 θ minS p.2.val (bktTableExp #items)
    A.data ⟨h + 2, Nat.add_lt_add_right (Nat.and_two_pow_sub_one_lt _ _) 2⟩ = 1 + (sPref ^^^ p.1)
  /-- Every unhit mini-table cell stores `0`. -/
  cell_zero : ∀ h (hh : h < bktTableCells #items),
    (∀ p ∈ items, evalSingleSeed c U n_max 25 θ minS p.2.val (bktTableExp #items) ≠ h) →
    A.data ⟨h + 2, Nat.add_lt_add_right hh 2⟩ = 0

/-- Representation invariant for a single Zone-1 `(fc, sPref)` bucket entry `wEntry` of
`sPrefVBAParams`, tracking the finite set `items : Finset (ℕ × Fin U)` of `(r, u)` pairs residing
in cubby `fc` with preferred intra-cubby slot `sPref`. -/
structure SPrefEntryRep (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32)
    (sPref : ℕ) (items : Finset (ℕ × Fin U)) (wEntry : ℕ) : Prop where
  /-- Preferred intra-cubby slot lies inside `[0, cubbySize n_max)`. -/
  sPref_lt : sPref < cubbySize n_max
  /-- Every resident intra-cubby slot lies inside `[0, cubbySize n_max)`. -/
  slot_lt : ∀ p ∈ items, p.1 < cubbySize n_max
  /-- Distinct resident entries occupy distinct intra-cubby slots. -/
  slot_inj : ∀ p₁ ∈ items, ∀ p₂ ∈ items, p₁.1 = p₂.1 → p₁ = p₂
  /-- Bucket cardinality does not exceed `bktCapKick n_max`. -/
  card_le : #items ≤ bktCapKick n_max
  /-- Mode 0: an empty bucket encodes as `0`. -/
  mode0 : #items = 0 → wEntry = 0
  /-- Mode 1: a singleton bucket `{(r, u)}` encodes as `1 + 2 * (sPref ^^^ r)`. -/
  mode1 : ∀ r u, items = {(r, u)} → wEntry = 1 + 2 * (sPref ^^^ r)
  /-- Mode 2: a multi-item bucket stores a valid salted mini-table at `kickMinValidSalt`. -/
  mode2 : 2 ≤ #items →
    let minS := kickMinValidSalt c U n_max 25 θ (items.image Prod.snd)
    minS < sMaxKick c n_max ∧
      ∃ A : MiniArray ℕ (bktTableCells #items + 2),
        SPrefMode2Array c U n_max θ sPref items minS wEntry A

/-- Distinct resident entries in an `SPrefEntryRep`-valid bucket carry distinct keys. -/
theorem SPrefEntryRep.key_inj {c U n_max sPref wEntry : ℕ} {θ : KickSeedPrefix c U n_max 32}
    {items : Finset (ℕ × Fin U)} (h : SPrefEntryRep c U n_max θ sPref items wEntry)
    {p₁ p₂ : ℕ × Fin U} (hp₁ : p₁ ∈ items) (hp₂ : p₂ ∈ items) (hk : p₁.2 = p₂.2) :
    p₁ = p₂ := by
  by_contra hne
  obtain ⟨_, _, hA⟩ := h.mode2 (Finset.one_lt_card.mpr ⟨p₁, hp₁, p₂, hp₂, hne⟩)
  have h1 := hA.cell_hit p₁ hp₁
  have h2 := hA.cell_hit p₂ hp₂
  dsimp only at h1 h2
  simp only [hk] at h1
  have hxor := congrArg (sPref ^^^ ·) (Nat.add_left_cancel (h1.symm.trans h2))
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hxor
  exact hne (Prod.ext hxor hk)

/-- The empty bucket with router word `0` satisfies `SPrefEntryRep`. -/
theorem sPrefEntryRep_empty {c U n_max sPref : ℕ} (θ : KickSeedPrefix c U n_max 32)
    (hs : sPref < cubbySize n_max) :
    SPrefEntryRep c U n_max θ sPref ∅ 0 :=
  ⟨hs, fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim,
    Nat.zero_le _, fun _ => rfl,
    fun r u h => (Finset.notMem_empty (r, u) (h ▸ Finset.mem_singleton_self _)).elim,
    fun h => absurd (Finset.card_empty ▸ h) (by decide)⟩

/-- A singleton bucket `{(r, u)}` with `sPref, r < cubbySize n_max` and router word
`1 + 2 * (sPref ^^^ r)` satisfies `SPrefEntryRep`. -/
theorem sPrefEntryRep_singleton {c U n_max sPref r : ℕ}
    (θ : KickSeedPrefix c U n_max 32) (u : Fin U)
    (hs : sPref < cubbySize n_max) (hr : r < cubbySize n_max) :
    SPrefEntryRep c U n_max θ sPref {(r, u)} (1 + 2 * (sPref ^^^ r)) :=
  ⟨hs, fun _ hp => (congrArg Prod.fst (Finset.mem_singleton.mp hp)).trans_lt hr,
    fun _ h1 _ h2 _ => (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm,
    (Finset.card_singleton _).le.trans ((by decide : 1 ≤ 4).trans (Nat.le_add_left 4 _)),
    fun h => absurd ((Finset.card_singleton _).symm.trans h) Nat.one_ne_zero,
    fun r' _ h => by rw [← show r = r' from congrArg Prod.fst (Finset.singleton_injective h)],
    fun h => absurd ((Finset.card_singleton _) ▸ h) (by decide)⟩

/-- Global Zone-1 `sPrefVBAParams` invariant across all `(fc, sPref)` with `fc < totalCubbies n_max`
and `sPref < cubbySize n_max`. -/
structure SPrefRouterRep (c U V w k n_max base : ℕ) (θ : KickSeedPrefix c U n_max 32)
    (bktItems : ℕ → ℕ → Finset (ℕ × Fin U))
    (sPrefArr : ℕ → MiniArray ℕ (baseSubChunk n_max)) (mem : ℕ → ℕ) : Prop where
  /-- Backing `VarBitArray` invariant for `sPrefVBAParams`. -/
  vba_rep : VarBitArrayRep (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base)) sPrefArr mem
  /-- Every Zone-1 `(fc, sPref)` entry satisfies `SPrefEntryRep`. -/
  entry_rep : ∀ fc < totalCubbies n_max, ∀ sPref < cubbySize n_max,
    let idx := fc * cubbySize n_max + sPref
    let G := baseSubChunk n_max
    SPrefEntryRep c U n_max θ sPref (bktItems fc sPref)
      ((sPrefArr (idx / G)).read ⟨idx % G, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)

/-! ### 2. Deterministic sizing, sub-chunk fit, and global page-quota bounds -/

/-- Above `kickThreshold c`, the salt cap `sMaxKick c n_max` fits strictly below
`2 ^ (2 * Dynamic.logLogFactor n_max)`. -/
theorem sMaxKick_lt_two_pow_two_ell {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    sMaxKick c n_max < 2 ^ (2 * Dynamic.logLogFactor n_max) := by
  have hQ : 4 * (SuccinctWhp.cEff c + 8) < qTabKick c := by wram_omega
  have hbm : qTabKick c ≤ bMinKick c := by
    rw [bMinKick_eq]
    have hq : qTabKick c ≤ (cTabKick c + 4) ^ 2 * qTabKick c :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))
    rw [Nat.mul_assoc 16]
    omega
  have hm_le : Nat.log 2 n_max ≤ slabScale n_max := SuccinctWhp.log_le_scaleWhp n_max
  have h1 : 4 * (SuccinctWhp.cEff c + 8) < slabScale n_max :=
    hQ.trans_le (hbm.trans ((Nat.le_log_of_pow_le Nat.one_lt_two hth).trans hm_le))
  have hlt : sMaxKick c n_max < slabScale n_max * slabScale n_max :=
    (Nat.mul_le_mul_left _ hm_le).trans_lt (Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _))
  simpa only [slabScale, ← Nat.pow_add, ← Nat.two_mul] using hlt

/-- Large-regime bounds on `bktCapKick n_max` and `bktTableCells (bktCapKick n_max)`. -/
theorem bktCapKick_lt_eight_ell {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    bktCapKick n_max < 8 * Dynamic.logLogFactor n_max ∧
      bktCapKick n_max < 2 ^ Dynamic.logLogFactor n_max ∧
      bktTableCells (bktCapKick n_max) ≤ 4000 * (Dynamic.logLogFactor n_max) ^ 3 := by
  have hell := sixtyFive_le_logLogFactor hth
  obtain ⟨_, hbfr_le, h64e, _, _⟩ := bfr_bounds_of_kickThreshold hth
  have hbkt : bktCapKick n_max = 4 * Dynamic.logLogFactor n_max + 4 := rfl
  have hdiv : bfr n_max ≤ 2 ^ Dynamic.logLogFactor n_max :=
    hbfr_le.trans (Nat.div_le_self _ _)
  refine ⟨by omega, by omega, ?_⟩
  have hT := (bktTableCells_bounds (m := bktCapKick n_max) (by omega)).2
  have hpow := Nat.mul_le_mul_left 32
    (Nat.pow_le_pow_left (show bktCapKick n_max ≤ 5 * Dynamic.logLogFactor n_max by omega) 3)
  rw [Nat.mul_pow, ← Nat.mul_assoc] at hpow
  exact hT.trans hpow

/-- Monotonicity of `bktTableCells` in the bucket cardinality. -/
theorem bktTableCells_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    bktTableCells m₁ ≤ bktTableCells m₂ :=
  Nat.pow_le_pow_right two_pos
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.clog_mono_right 2 (max_le_max h le_rfl))) 2)

/-- For any `A : MiniArray ℕ (bktTableCells m + 2)` (`m ≤ bktCapKick n_max`) with at most `m + 2`
non-zero entries each below `2 ^ (6 * ell + 1)`, `(T + 2) + 5 * nibblePref A (T + 2)` is at most
`4100 * ell ^ 3` and strictly below `bfr n_max / 2`. -/
theorem mode2Inner_fit {c n_max m : ℕ} (hth : kickThreshold c ≤ n_max)
    (hmCap : m ≤ bktCapKick n_max)
    (A : MiniArray ℕ (bktTableCells m + 2))
    (S_nz : Finset (Fin (bktTableCells m + 2)))
    (hcard : #S_nz ≤ m + 2)
    (hzero : ∀ j : Fin (bktTableCells m + 2), j ∉ S_nz → A.data j = 0)
    (hval : ∀ j ∈ S_nz, A.data j < 2 ^ (6 * Dynamic.logLogFactor n_max + 1)) :
    let ell := Dynamic.logLogFactor n_max
    let G_A := bktTableCells m + 2
    G_A + 5 * nibblePref A G_A ≤ 4100 * ell ^ 3 ∧
      G_A + 5 * nibblePref A G_A < bfr n_max / 2 := by
  dsimp only
  have hell := sixtyFive_le_logLogFactor hth
  obtain ⟨_, _, _, _, h46⟩ := bfr_bounds_of_kickThreshold hth
  obtain ⟨hlt8, _, hT_max⟩ := bktCapKick_lt_eight_ell hth
  set ell := Dynamic.logLogFactor n_max
  have hT_le : bktTableCells m ≤ 4000 * ell ^ 3 := (bktTableCells_mono hmCap).trans hT_max
  have hpref_le : nibblePref A (bktTableCells m + 2) ≤ (m + 2) * (2 * ell) := by
    rw [nibblePref_full_eq_sum, ← Finset.sum_subset (Finset.subset_univ S_nz)
      fun j _ hj => congrArg nibbleSize (hzero j hj)]
    refine (Finset.sum_le_sum (g := fun _ => 2 * ell) fun j hj => ?_).trans ?_
    · have hn := nibbleSize_le_of_lt_two_pow (hval j hj)
      omega
    · rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hcard
  have hpref_e2 : nibblePref A (bktTableCells m + 2) ≤ 18 * ell ^ 2 := by
    refine hpref_le.trans ((Nat.mul_le_mul_right (2 * ell) (show m + 2 ≤ 9 * ell by omega)).trans_eq
      ?_)
    rw [Nat.mul_mul_mul_comm, ← sq]
  have h23 : ell ^ 2 ≤ ell ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h36 : ell ^ 3 ≤ ell ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1_e3 : 1 ≤ ell ^ 3 := one_le_pow₀ (by omega)
  exact ⟨by omega, by omega⟩

/-- Deterministic Four-Russians fit bounds for any `SPrefMode2Array` whose preferred slot and
resident slots lie below `cubbySize n_max`, whose bucket size is at most `bktCapKick n_max`, and
whose salt lies below `sMaxKick c n_max`. -/
theorem SPrefMode2Array.fit {c U n_max sPref minS wEntry : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {items : Finset (ℕ × Fin U)}
    {A : MiniArray ℕ (bktTableCells #items + 2)}
    (hA : SPrefMode2Array c U n_max θ sPref items minS wEntry A)
    (hth : kickThreshold c ≤ n_max) (hsPref : sPref < cubbySize n_max)
    (hslot : ∀ p ∈ items, p.1 < cubbySize n_max) (hcard_le : #items ≤ bktCapKick n_max)
    (hminS_lt : minS < sMaxKick c n_max) :
    (bktTableCells #items + 2) + 5 * nibblePref A (bktTableCells #items + 2) ≤
        4100 * (Dynamic.logLogFactor n_max) ^ 3 ∧
      (bktTableCells #items + 2) + 5 * nibblePref A (bktTableCells #items + 2) <
        bfr n_max / 2 := by
  obtain ⟨_, hcap_pow, _⟩ := bktCapKick_lt_eight_ell hth
  let j0 : Fin (bktTableCells #items + 2) := ⟨0, Nat.succ_pos _⟩
  let j1 : Fin (bktTableCells #items + 2) := ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
  let hIdx (p : ℕ × Fin U) : Fin (bktTableCells #items + 2) :=
    ⟨evalSingleSeed c U n_max 25 θ minS p.2.val (bktTableExp #items) + 2,
      Nat.add_lt_add_right (Nat.and_two_pow_sub_one_lt _ _) 2⟩
  let S_nz := insert j0 (insert j1 (items.image hIdx))
  have hzero : ∀ j, j ∉ S_nz → A.data j = 0 := fun j hj => by
    have hj0 : j.val ≠ 0 := fun h => hj (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
    have hj1 : j.val ≠ 1 := fun h =>
      hj (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (Fin.ext h))))
    have hj_ge2 : 2 ≤ j.val := by omega
    have hlt_sub : j.val - 2 < bktTableCells #items := by
      have := j.isLt
      omega
    have hz := hA.cell_zero (j.val - 2) hlt_sub fun p hp heq =>
      hj (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨p, hp, Fin.ext (show _ + 2 = j.val by rw [heq, Nat.sub_add_cancel hj_ge2])⟩)))
    rwa [show (⟨j.val - 2 + 2, Nat.add_lt_add_right hlt_sub 2⟩ :
      Fin (bktTableCells #items + 2)) = j from Fin.ext (Nat.sub_add_cancel hj_ge2)] at hz
  have hval : ∀ j ∈ S_nz, A.data j < 2 ^ (6 * Dynamic.logLogFactor n_max + 1) := fun j hj => by
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · rw [show A.data j0 = #items from hA.card_eq]
      exact (hcard_le.trans_lt hcap_pow).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    · rcases Finset.mem_insert.mp hj' with rfl | hj''
      · rw [show A.data j1 = minS from hA.salt_eq]
        exact (hminS_lt.trans (sMaxKick_lt_two_pow_two_ell hth)).trans_le
          (Nat.pow_le_pow_right two_pos (by omega))
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj''
        rw [show A.data (hIdx p) = 1 + (sPref ^^^ p.1) from hA.cell_hit p hp, Nat.pow_succ]
        have hxor : sPref ^^^ p.1 < 2 ^ (6 * Dynamic.logLogFactor n_max) :=
          Nat.xor_lt_two_pow hsPref (hslot p hp)
        omega
  have hcard : #S_nz ≤ #items + 2 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)))
  exact mode2Inner_fit hth hcard_le A S_nz hcard hzero hval

/-- Extracts the Mode-2 `MiniArray`, `kickSaltCollisionFree`, and deterministic Four-Russians fit
bounds from `SPrefEntryRep` when `2 ≤ #items` (without dependent `MiniArray` casts). -/
theorem sPrefMode2_extract {c U n_max sPref wEntry : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {items : Finset (ℕ × Fin U)}
    (hth : kickThreshold c ≤ n_max)
    (hent : SPrefEntryRep c U n_max θ sPref items wEntry)
    (hm2 : 2 ≤ #items) :
    let m := #items
    let cLog := Nat.clog 2 m
    let T := bktTableCells m
    let B := items.image Prod.snd
    let minS := kickMinValidSalt c U n_max 25 θ B
    1 ≤ cLog ∧ cLog < bfr n_max ∧ T = 2 ^ (3 * cLog + 2) ∧
      minS < sMaxKick c n_max ∧ kickSaltCollisionFree c U n_max 25 θ B minS ∧
      ∃ A : MiniArray ℕ (T + 2),
        SPrefMode2Array c U n_max θ sPref items minS wEntry A ∧
        (T + 2) + 5 * nibblePref A (T + 2) ≤ 4100 * (Dynamic.logLogFactor n_max) ^ 3 ∧
        (T + 2) + 5 * nibblePref A (T + 2) < bfr n_max / 2 := by
  dsimp only
  obtain ⟨hminS_lt, A, hA⟩ := hent.mode2 hm2
  obtain ⟨_, hcap_pow, _⟩ := bktCapKick_lt_eight_ell hth
  obtain ⟨_, _, h64e, _, _⟩ := bfr_bounds_of_kickThreshold hth
  have hcl_ell : Nat.clog 2 #items ≤ Dynamic.logLogFactor n_max :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (hent.card_le.trans hcap_pow.le)
  have hT_eq : bktTableCells #items = 2 ^ (3 * Nat.clog 2 #items + 2) := by
    rw [bktTableCells, bktTableExp, max_eq_left hm2]
  obtain ⟨hfit1, hfit2⟩ := hA.fit hth hent.sPref_lt hent.slot_lt hent.card_le hminS_lt
  exact ⟨Nat.clog_pos Nat.one_lt_two hm2, by omega, hT_eq, hminS_lt,
    Probability.saltCollisionFree_minValidSalt _ _ hminS_lt, A, hA, hfit1, hfit2⟩

/-- Every `SPrefEntryRep`-valid router word uses at most `1030 * (logLogFactor n_max) ^ 3`
nibbles. -/
theorem sPrefEntry_nibbleSize_le {c U n_max sPref wEntry : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {items : Finset (ℕ × Fin U)}
    (hth : kickThreshold c ≤ n_max)
    (hrep : SPrefEntryRep c U n_max θ sPref items wEntry) :
    nibbleSize wEntry ≤ 1030 * (Dynamic.logLogFactor n_max) ^ 3 := by
  have hell := sixtyFive_le_logLogFactor hth
  set ell := Dynamic.logLogFactor n_max
  have he_e3 : ell ≤ ell ^ 3 := Nat.le_self_pow (by decide) ell
  by_cases h0 : #items = 0
  · rw [hrep.mode0 h0]
    exact Nat.zero_le _
  · by_cases h1 : #items = 1
    · obtain ⟨⟨r, u⟩, hsing⟩ := Finset.card_eq_one.mp h1
      have hxor : sPref ^^^ r < 2 ^ (6 * ell) :=
        Nat.xor_lt_two_pow hrep.sPref_lt (hrep.slot_lt (r, u) (hsing ▸ Finset.mem_singleton_self _))
      have hw_lt : 1 + 2 * (sPref ^^^ r) < 2 ^ (6 * ell + 1) := by
        rw [Nat.pow_succ]
        omega
      rw [hrep.mode1 r u hsing]
      have hnib := nibbleSize_le_of_lt_two_pow hw_lt
      omega
    · obtain ⟨_, _, _, _, _, A, hA, hfit1, _⟩ := sPrefMode2_extract hth hrep (by omega)
      obtain ⟨_, hcap_pow, _⟩ := bktCapKick_lt_eight_ell hth
      have hcl_le : Nat.clog 2 #items ≤ ell :=
        (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (hrep.card_le.trans hcap_pow.le)
      change _ ≤ 4100 * ell ^ 3 at hfit1
      have hpk_lt : packMode2Word (Nat.clog 2 #items) A < 2 ^ (4102 * ell ^ 3) :=
        (packMode2Word_lt _ A).trans_le (Nat.pow_le_pow_right two_pos (by omega))
      rw [hA.word_eq]
      have hnib := nibbleSize_le_of_lt_two_pow hpk_lt
      omega

/-- Whenever every entry of `A : MiniArray ℕ (baseSubChunk n_max)` uses at most `1030 * ell ^ 3`
nibbles, `baseSubChunk n_max + 5 * nibblePref A (baseSubChunk n_max)` lies strictly below
`bfr n_max / 2`. -/
theorem sPrefSubChunk_fit {c n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (A : MiniArray ℕ (baseSubChunk n_max))
    (hA : ∀ j : Fin (baseSubChunk n_max),
      nibbleSize (A.data j) ≤ 1030 * (Dynamic.logLogFactor n_max) ^ 3) :
    baseSubChunk n_max + 5 * nibblePref A (baseSubChunk n_max) < bfr n_max / 2 := by
  have hell := sixtyFive_le_logLogFactor hth
  obtain ⟨_, _, _, _, h46⟩ := bfr_bounds_of_kickThreshold hth
  obtain ⟨_, _, hG_le, _⟩ := baseSubChunk_bounds hell
  set ell := Dynamic.logLogFactor n_max
  have hpref_le : nibblePref A (baseSubChunk n_max) ≤ 1030 * ell ^ 6 := by
    rw [nibblePref_full_eq_sum]
    refine (Finset.sum_le_sum fun j _ => hA j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    refine (Nat.mul_le_mul_right _ hG_le).trans_eq ?_
    rw [Nat.mul_left_comm, ← Nat.pow_add]
  have h36 : ell ^ 3 ≤ ell ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1_6 : 1 ≤ ell ^ 6 := one_le_pow₀ (by omega)
  omega

/-- Single-entry write corollary of `sPrefSubChunk_fit` matching the `bfr n_max / 2` precondition of
`srWriteSPrefEntryProg_framedTriple`. -/
theorem sPrefSubChunk_write_fit {c n_max newVal : ℕ} (hth : kickThreshold c ≤ n_max)
    (A : MiniArray ℕ (baseSubChunk n_max)) (inSc : Fin (baseSubChunk n_max))
    (hsub : ∀ j : Fin (baseSubChunk n_max), j ≠ inSc →
      nibbleSize (A.data j) ≤ 1030 * (Dynamic.logLogFactor n_max) ^ 3)
    (hnew : nibbleSize newVal ≤ 1030 * (Dynamic.logLogFactor n_max) ^ 3) :
    baseSubChunk n_max + nibblePref (A.write inSc newVal) (baseSubChunk n_max) ≤
      bfr n_max / 2 := by
  have h5 := sPrefSubChunk_fit hth (A.write inSc newVal) fun j => by
    change nibbleSize ((A.write inSc newVal).read j) ≤ _
    by_cases hj : j = inSc
    · subst hj
      rwa [MiniArray.read_write_same]
    · rw [MiniArray.read_write_of_ne A hj]
      exact hsub j hj
  omega

/-- Global `VarBitArray` page-headroom bound: under
`5 * ∑ sc < vbaNumSc vp, nibblePref (arr sc) vp.G ≤ 7800 * n_max * metaBits p`, at least
`2 * Dynamic.logLogFactor n_max + 64` spare pages remain inside `vbaSlicePages p ell`. -/
theorem vbaActivePages_add_two_ell_le_slicePages {c U V w k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    {vp : VBAParams} {arr : ℕ → MiniArray ℕ vp.G} {mem : ℕ → ℕ}
    (henv : VBAEnv w vp) (hrep : VarBitArrayRep vp arr mem)
    (hell_eq : vp.ell = Dynamic.logLogFactor n_max)
    (hnc : vp.numCubbies ≤ totalCubbies n_max)
    (hG : 6 * vp.ell + 40 ≤ vp.G)
    (hnib_sum : 5 * (∑ sc ∈ Finset.range (vbaNumSc vp), nibblePref (arr sc) vp.G) ≤
      7800 * n_max * metaBits (largeParams c U V w k n_max)) :
    vbaActivePageCount vp mem + 2 * Dynamic.logLogFactor n_max + 64 ≤
      vbaSlicePages (largeParams c U V w k n_max) (Dynamic.logLogFactor n_max) := by
  have hglob := vbaActiveGlob_bound (henv.w_eq.symm ▸ henv) hrep
  have hell := sixtyFive_le_logLogFactor hth
  set ell := Dynamic.logLogFactor n_max
  set p := largeParams c U V w k n_max
  set M := metaBits p
  have hnM : n_max ≤ n_max * M := Nat.le_mul_of_pos_right _ (show 1 ≤ M from le_max_right _ _)
  have hz1 : vp.numCubbies * 2 ^ (6 * ell) ≤ n_max :=
    (Nat.mul_le_mul_right _ hnc).trans (numFac_mul_cubbies_mul_cubbySize_le n_max)
  have hnumSc : vbaNumSc vp * vp.G ≤ n_max := by
    rw [vbaNumSc, vbaScPerCubby, hell_eq, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans hz1
  have hovh1 : (5 * vp.G + 6 * vp.ell + 40) * vbaNumSc vp ≤ 6 * n_max :=
    (Nat.mul_le_mul_right _ (show _ ≤ 6 * vp.G by omega)).trans ((Nat.mul_assoc 6 vp.G _).trans_le
      ((Nat.mul_comm vp.G _ ▸ Nat.mul_le_mul_left 6 hnumSc)))
  have hcMax : vbaCMax vp.frp.b < 2 ^ ell :=
    hell_eq ▸ vbaCMax_lt_two_pow_ell henv.ell_ge henv.b_le_pow_div
  have hovh2 : vp.numCubbies * vbaCMax vp.frp.b * vbaPageBits vp.ell ≤ n_max := by
    rw [hell_eq, vbaPageBits, Nat.mul_assoc]
    refine (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hcMax.le).trans ?_)).trans hz1
    exact (Nat.pow_add 2 _ _).symm.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  rw [Nat.mul_assoc] at hnib_sum
  have hrhs : vbaActivePageCount vp mem * (2 ^ (3 * ell) - 2 ^ ell) ≤ 7807 * (n_max * M) := by
    rw [← hell_eq, ← vbaPageBits]
    omega
  set Q := (n_max * M) / 2 ^ (3 * ell)
  have hQ_ell : 2 * ell + 100 ≤ Q := by
    have h64b : 64 * vp.frp.b ≤ 2 ^ ell := hell_eq ▸ henv.sixtyFour_mul_b_le_two_pow_ell
    have h64e : 64 * ell < vp.frp.b := hell_eq ▸ henv.ell_mul_lt_b
    have h12 : 2 ^ (ell * 12) ≤ n_max := by
      simpa only [slabScale, ← Nat.pow_mul] using slabScale_pow12_le_nMax hth
    refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
      ((Nat.mul_le_mul_right _ (show _ ≤ 2 ^ ell by omega)).trans ?_)
    exact (Nat.pow_add 2 _ _).symm.trans_le
      ((Nat.pow_le_pow_right two_pos (by omega)).trans (h12.trans hnM))
  have hQ_mul : n_max * M ≤ (Q + 1) * 2 ^ (3 * ell) := by
    have hd : 2 ^ (3 * ell) * Q + (n_max * M) % 2 ^ (3 * ell) = n_max * M := Nat.div_add_mod _ _
    have hm := Nat.mod_lt (n_max * M) (Nat.two_pow_pos (3 * ell))
    rw [Nat.succ_mul, Nat.mul_comm Q]
    omega
  have h64e : 64 * 2 ^ ell ≤ 2 ^ (3 * ell) :=
    (Nat.pow_add 2 6 ell).symm.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hcomb : 63 * vbaActivePageCount vp mem * 2 ^ (3 * ell) ≤
      499648 * (Q + 1) * 2 ^ (3 * ell) :=
    calc 63 * vbaActivePageCount vp mem * 2 ^ (3 * ell)
        = vbaActivePageCount vp mem * (63 * 2 ^ (3 * ell)) := by rw [Nat.mul_comm 63, Nat.mul_assoc]
      _ ≤ vbaActivePageCount vp mem * (64 * (2 ^ (3 * ell) - 2 ^ ell)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 64 * (vbaActivePageCount vp mem * (2 ^ (3 * ell) - 2 ^ ell)) := Nat.mul_left_comm _ _ _
      _ ≤ 64 * (7807 * ((Q + 1) * 2 ^ (3 * ell))) :=
          Nat.mul_le_mul_left 64 (hrhs.trans (Nat.mul_le_mul_left 7807 hQ_mul))
      _ = 499648 * (Q + 1) * 2 ^ (3 * ell) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have hcancel := Nat.le_of_mul_le_mul_right hcomb (Nat.two_pow_pos (3 * ell))
  obtain ⟨_, _, hslice_Q⟩ :=
    vbaSlicePages_bounds (c := c) (U := U) (V := V) (w := w) (k := k) (n_max := n_max)
  change 8192 * Q ≤ vbaSlicePages p ell at hslice_Q
  omega

/-! ### 3. `sPrefVBAParams` layout bridges, reader, and writer -/

/-- The canonical `sPrefVBAParams` instance (`AuxRegions 20..22`, `instIdx = 1`) is disjoint from
the header and `SlotMeta`. -/
theorem vbaDisjoint_sPrefVBA {c U V w k n_max base : ℕ} :
    VBADisjoint w (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base)) := by
  dsimp only [VBADisjoint, sPrefVBAParams, mkSlotPayloadCtx, mkSlotRouterCtx, SlotRouterCtx.offReg]
  have hph : (largeParams c U V w k n_max).hSpace = offAuxRegion c w n_max 32 := rfl
  exact ⟨by wram_omega, by wram_omega, Or.inl (by wram_omega)⟩

/-- If `base + totalSpace (largeParams ...)` fits in `w` bits, then the header and first `32` hash
seeds also fit in `w` bits. -/
theorem fits_first32Seeds_of_totalSpace {c U V w k n_max base : ℕ}
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max))) :
    Fits w (base + headerWords + 32 * seedSpace c w n_max) :=
  hfit.of_le (first32Seeds_le_totalSpace c U V w k n_max base)

/-- Construct `VBAPre w (sPrefVBAParams (mkSlotPayloadCtx ...)) s` whenever
`base + totalSpace (largeParams ...)` fits in `w` bits and lies below `s.frontier`. -/
theorem sPrefVBAPre_mkSlotPayloadCtx {c U V w k n_max base : ℕ} {s : Memory.State}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
    (hfr : base + totalSpace (largeParams c U V w k n_max) ≤ s.frontier) :
    VBAPre w (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base)) s := by
  let p := largeParams c U V w k n_max
  have henv := sPrefVBAEnv_mkSlotPayloadCtx (U := U) (V := V) (k := k) hth hn hfit
  have h32 : base + offAuxRegion c w n_max 32 ≤ s.frontier :=
    (Nat.add_le_add_left (offAuxRegion_32_le_totalSpace c U V w k n_max) base).trans hfr
  obtain ⟨_, hmeta_fn, _⟩ :=
    vbaSlicePages_bounds (c := c) (U := U) (V := V) (w := w) (k := k) (n_max := n_max)
  have hmeta_le := hmeta_fn henv.w_pos 1 (by decide)
  have hmeta_end := meta_end_le_totalSpace p
  refine ⟨henv, frTablesValid_mkFRTablesParams hth hn h32, ?_, ?_⟩
  · dsimp only [sPrefVBAParams, mkSlotPayloadCtx, mkFRTablesParams, mkSlotRouterCtx,
      SlotRouterCtx.offReg]
    rw [offAuxRegion_add, Nat.add_assoc, offAuxRegion_add]
    exact (Nat.add_le_add_left (offAuxRegion_mono (by decide)) base).trans h32
  · dsimp only [sPrefVBAParams, mkSlotPayloadCtx, mkFRTablesParams, mkSlotRouterCtx]
    dsimp only [p] at hmeta_end
    wram_omega

/-- Shared word-width arithmetic and cubby-indexing bounds extracted from
`VBAEnv w (sPrefVBAParams pcx)` for Zone-1 preferred-slot router realization proofs. -/
theorem sPref_arith_of_env {w : ℕ} {pcx : SlotPayloadCtx}
    (henv : VBAEnv w (sPrefVBAParams pcx)) :
    pcx.frp.w = w ∧ 65 ≤ pcx.rc.ell ∧ 64 * pcx.rc.ell < pcx.frp.b ∧ 64 * pcx.frp.b < w ∧
      w < 2 ^ w ∧ 1 ≤ 2 ^ (6 * pcx.rc.ell) ∧ 4 * 2 ^ (6 * pcx.rc.ell) ≤ 2 ^ w ∧
      2 ^ (6 * pcx.rc.ell + 2) + (4 * pcx.rc.ell + 4) < 2 ^ w ∧
      (∀ fc, fc < pcx.rc.numCubbies →
        fc * 2 ^ (6 * pcx.rc.ell) + 2 ^ (6 * pcx.rc.ell) < 2 ^ w) := by
  have hell : 65 ≤ pcx.rc.ell := henv.ell_ge
  have hb : 64 * pcx.rc.ell < pcx.frp.b := henv.ell_mul_lt_b
  have hw : 64 * pcx.frp.b < w := henv.ptrBits_lt_w
  have hp3 : 2 ^ (6 * pcx.rc.ell + 2 + 1) ≤ 2 ^ w := Nat.pow_le_pow_right two_pos (by omega)
  rw [Nat.pow_succ] at hp3
  have hlt_p2 : 6 * pcx.rc.ell + 2 < 2 ^ (6 * pcx.rc.ell + 2) := Nat.lt_two_pow_self
  have hpow : 2 ^ (6 * pcx.rc.ell + 2) = 2 ^ (6 * pcx.rc.ell) * 2 * 2 := by
    rw [Nat.pow_succ, Nat.pow_succ]
  refine ⟨henv.w_eq, hell, hb, hw, Nat.lt_two_pow_self, Nat.one_le_two_pow, by omega, by omega,
    fun fc hfc => ?_⟩
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ hfc.le)).trans_lt henv.cubby_mul_lt_w

private theorem sPref_idx_lt_numSc_mul_G {c U V w k n_max base fc sPref : ℕ}
    (henv : VBAEnv w (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base)))
    (hfc : fc < totalCubbies n_max) (hsPref : sPref < cubbySize n_max) :
    fc * cubbySize n_max + sPref <
      vbaNumSc (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base)) *
        (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base)).G := by
  change _ < totalCubbies n_max * (cubbySize n_max / baseSubChunk n_max) * baseSubChunk n_max
  rw [Nat.mul_assoc,
    Nat.div_mul_cancel (show baseSubChunk n_max ∣ cubbySize n_max from henv.G_dvd),
    Nat.mul_comm fc]
  exact Nat.mul_add_lt_mul_of_lt_of_lt hfc hsPref

private theorem sPref_off20_fits {w : ℕ} {pcx : SlotPayloadCtx}
    (henv : VBAEnv w (sPrefVBAParams pcx)) :
    pcx.rc.offAux0 + 20 * pcx.rc.regWords < 2 ^ w ∧ 20 < 2 ^ w := by
  have haux : pcx.frp.base + (pcx.rc.offAux0 + 20 * pcx.rc.regWords) +
      3 * pcx.rc.regWords < 2 ^ w := henv.fits_aux
  have hell := henv.ell_ge
  have hb := henv.ell_mul_lt_b
  have hw := henv.ptrBits_lt_w
  have hwp := Nat.lt_two_pow_self (n := w)
  exact ⟨by omega, by omega⟩

/-- `O(1)` `sPrefVBAParams` entry reader taking `(pcx, idx)` directly. -/
def srReadSPrefEntryProg : SlotPayloadCtx × ℕ → Memory.Prog ℕ
  | (pcx, idx) => do
    let rc := pcx.rc
    let off20 ← pure (rc.offAux0 + 20 * rc.regWords)
    let c1 ← pure 1
    vbaReadGenProg (VBAParams.mk pcx.frp pcx.dims.baseG rc.ell rc.numCubbies
      off20 rc.regWords pcx.arrs.offMeta c1 pcx.dims.maxPages, idx)

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`srReadSPrefEntryProg`. -/
theorem realizesBounded_srReadSPrefEntry :
    RealizesBounded .exact srReadSPrefEntryProg
      (appendWords slotPayloadCtxWords wordWords) wordWords
      (fun w d s => VBAPre w (sPrefVBAParams d.1) s) (fun _ _ => 0) := by
  unfold srReadSPrefEntryProg
  realize [realizesBounded_vbaReadGen]
  all_goals
    rcases d with ⟨pcx, idx⟩
    dsimp only at *
    obtain ⟨hoff, h20⟩ := sPref_off20_fits h.1
    try unfold Fits
  all_goals first
    | exact h
    | omega

/-- Read-only `Memory.FramedTriple` specification (`cost ≤ 10`, frame `∅`) for
`srReadSPrefEntryProg` at Zone-1 index `fc * cubbySize n_max + sPref`. -/
theorem srReadSPrefEntryProg_framedTriple {c U V w k n_max base fc sPref : ℕ} {s : Memory.State}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
    (hfr_tot : base + totalSpace (largeParams c U V w k n_max) ≤ s.frontier)
    (hfr_rep : FRTablesRep (mkFRTablesParams c w n_max base) s.mem)
    {sPrefArr : ℕ → MiniArray ℕ (baseSubChunk n_max)}
    (hvba_rep : VarBitArrayRep (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base))
      sPrefArr s.mem)
    (hfc : fc < totalCubbies n_max) (hsPref : sPref < cubbySize n_max) :
    let idx := fc * cubbySize n_max + sPref
    Memory.FramedTriple w s
      (srReadSPrefEntryProg (mkSlotPayloadCtx c U V w k n_max base, idx)) 10 ∅ fun res t =>
        t = s ∧ res = (sPrefArr (idx / baseSubChunk n_max)).read
          ⟨idx % baseSubChunk n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
  have hpre := sPrefVBAPre_mkSlotPayloadCtx (U := U) (V := V) (k := k) hth hn hfit hfr_tot
  unfold srReadSPrefEntryProg
  simp only [pure_bind]
  exact framedTriple_vbaReadGen hpre hfr_rep hvba_rep
    (sPref_idx_lt_numSc_mul_G hpre.1 hfc hsPref)

attribute [irreducible] srReadSPrefEntryProg

/-- Flat input record `(pcx, idx, newVal)` for `srWriteSPrefEntryProg`. -/
structure SPrefWriteInput where
  /-- Runtime slot-payload context providing `sPrefVBAParams`. -/
  pcx : SlotPayloadCtx
  /-- Global Zone-1 entry index `fc * cubbySize n_max + sPref`. -/
  idx : ℕ
  /-- Replacement router word. -/
  newVal : ℕ
  deriving DecidableEq

/-- Explicit `28`-word register encoding of `SPrefWriteInput`. -/
word_enc_structure sPrefWriteInputWords : SPrefWriteInput where
  pcx : slotPayloadCtxWords,
  idx : wordWords,
  newVal : wordWords

instance : WordEncoding SPrefWriteInput := ⟨28, sPrefWriteInputWords⟩

/-- `O(1)` `sPrefVBAParams` entry writer taking `SPrefWriteInput` directly. -/
def srWriteSPrefEntryProg (d : SPrefWriteInput) : Memory.Prog Unit := do
  let rc := d.pcx.rc
  let off20 ← pure (rc.offAux0 + 20 * rc.regWords)
  let c1 ← pure 1
  vbaWriteGenProg ⟨VBAParams.mk d.pcx.frp d.pcx.dims.baseG rc.ell rc.numCubbies
    off20 rc.regWords d.pcx.arrs.offMeta c1 d.pcx.dims.maxPages, d.idx, d.newVal⟩

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`srWriteSPrefEntryProg`. -/
theorem realizesBounded_srWriteSPrefEntry :
    RealizesBounded .exact srWriteSPrefEntryProg
      sPrefWriteInputWords (WordEncoding.encode (α := Unit))
      (fun w d s => VBAPre w (sPrefVBAParams d.pcx) s ∧ d.pcx.frp.base + 32 ≤ s.frontier)
      (fun _ _ => 0) := by
  unfold srWriteSPrefEntryProg
  realize [realizesBounded_vbaWriteGen]
  all_goals
    rcases d with ⟨pcx, idx, newVal⟩
    dsimp only at *
    obtain ⟨hpre, hfr32⟩ := h
    obtain ⟨hoff, h20⟩ := sPref_off20_fits hpre.1
    try unfold Fits
  all_goals first
    | exact ⟨hpre, hfr32⟩
    | omega

/-- `Memory.FramedTriple` specification (`cost ≤ 94`, frame `vbaOwnedWords`) for
`srWriteSPrefEntryProg` at Zone-1 index `fc * cubbySize n_max + sPref`. -/
theorem srWriteSPrefEntryProg_framedTriple {c U V w k n_max base fc sPref newVal : ℕ}
    {s : Memory.State}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfr_tot : base + totalSpace (largeParams c U V w k n_max) ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hfr_rep : FRTablesRep (mkFRTablesParams c w n_max base) s.mem)
    {sPrefArr : ℕ → MiniArray ℕ (baseSubChunk n_max)}
    (hvba_rep : VarBitArrayRep (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base))
      sPrefArr s.mem)
    (hfc : fc < totalCubbies n_max) (hsPref : sPref < cubbySize n_max)
    (hbudget : vbaActivePageCount (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base)) s.mem +
      1 ≤ (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base)).maxPages)
    (hfit_new : baseSubChunk n_max + nibblePref
      ((sPrefArr ((fc * cubbySize n_max + sPref) / baseSubChunk n_max)).write
        ⟨(fc * cubbySize n_max + sPref) % baseSubChunk n_max,
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩ newVal)
      (baseSubChunk n_max) ≤ bfr n_max / 2) :
    let pcx := mkSlotPayloadCtx c U V w k n_max base
    let vp := sPrefVBAParams pcx
    let idx := fc * cubbySize n_max + sPref
    let G := baseSubChunk n_max
    let inSc : Fin G := ⟨idx % G, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    Memory.FramedTriple w s (srWriteSPrefEntryProg ⟨pcx, idx, newVal⟩) 94 (vbaOwnedWords vp)
      (VBAWritePost vp
        (Function.update sPrefArr (idx / G) ((sPrefArr (idx / G)).write inSc newVal)) s) := by
  have hpre := sPrefVBAPre_mkSlotPayloadCtx (U := U) (V := V) (k := k) hth hn
    (hwf.frontier_fits.of_le hfr_tot) hfr_tot
  unfold srWriteSPrefEntryProg
  simp only [pure_bind]
  exact vbaWriteGenProg_framedTriple
    (d := ⟨sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base),
      fc * cubbySize n_max + sPref, newVal⟩)
    hpre vbaDisjoint_sPrefVBA hwf hfr_rep hvba_rep
    (sPref_idx_lt_numSc_mul_G hpre.1 hfc hsPref) hbudget hfit_new

attribute [irreducible] srWriteSPrefEntryProg

/-! ### 4. Mode-2 unpack and repack subroutines -/

/-- Flat output record `(cLog, T, delim, data)` returned by `unpackMode2WordsProg`. -/
structure Mode2UnpackOut where
  /-- Decoded table size class `cLog`. -/
  cLog : ℕ
  /-- Decoded mini-table cell count `T = 2 ^ (3 * cLog + 2)`. -/
  T : ℕ
  /-- Packed unary delimiter word `packDelim4 A`. -/
  delim : ℕ
  /-- Packed nibble payload word `packData4 A`. -/
  data : ℕ
  deriving DecidableEq, Repr

/-- Explicit `4`-word register encoding of `Mode2UnpackOut`. -/
word_enc_structure mode2UnpackOutWords : Mode2UnpackOut where
  cLog : wordWords,
  T : wordWords,
  delim : wordWords,
  data : wordWords

instance : WordEncoding Mode2UnpackOut := ⟨4, mode2UnpackOutWords⟩

/-- `O(1)` Word-RAM subroutine unpacking `packMode2Word cLog A` (`A : MiniArray ℕ (T + 2)`) into
`⟨cLog, T, packDelim4 A, packData4 A⟩` (returning all zeros when a safety guard fails). -/
def unpackMode2WordsProg : FRTablesParams × ℕ → Memory.Prog Mode2UnpackOut
  | (frp, wEntry) => do
    let z0 ← pure 0
    let inner ← pure (wEntry >>> 1)
    let cLog ← lookupFirstZeroSliceProg (frp, (inner, frp.b))
    if 1 ≤ cLog ∧ cLog < frp.b then
      let tExp ← pure (3 * cLog + 2)
      if tExp + 2 < frp.w then
        let T ← pure (1 <<< tExp)
        let G_A ← pure (T + 2)
        if G_A ≤ frp.b then
          let sh ← pure (cLog + 1)
          let innerSh ← pure (inner >>> sh)
          if 1 ≤ innerSh then
            let pk ← pure (innerSh - 1)
            let maskB ← pure (frp.powB - 1)
            let pkLo ← pure (pk &&& maskB)
            let gSub1 ← pure (G_A - 1)
            let pLast ← lookupSelect1Prog (frp, (pkLo, gSub1))
            if pLast < frp.b then
              let L ← pure (pLast + 1)
              let maskL ← pure ((1 <<< L) - 1)
              let delim ← pure (pk &&& maskL)
              let data ← pure (pk >>> L)
              pure (Mode2UnpackOut.mk cLog T delim data)
            else pure (Mode2UnpackOut.mk z0 z0 z0 z0)
          else pure (Mode2UnpackOut.mk z0 z0 z0 z0)
        else pure (Mode2UnpackOut.mk z0 z0 z0 z0)
      else pure (Mode2UnpackOut.mk z0 z0 z0 z0)
    else pure (Mode2UnpackOut.mk z0 z0 z0 z0)

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`unpackMode2WordsProg`. -/
theorem realizesBounded_unpackMode2Words :
    RealizesBounded .exact unpackMode2WordsProg
      (appendWords frTablesParamsWords wordWords) mode2UnpackOutWords
      (fun w d s => d.1.w = w ∧ d.1.Valid s.frontier) (fun _ _ => 0) := by
  unfold unpackMode2WordsProg
  realize [realizesBounded_lookupFirstZeroSlice, realizesBounded_lookupSelect1]
  all_goals
    rcases d with ⟨frp, wEntry⟩
    dsimp only at *
    obtain ⟨hEq, hv⟩ := h
    subst hEq
    have hb2 := hv.two_le_b
    have h4b := hv.four_b_lt_w
    have hpB := hv.powB_eq
    have : 1 ≤ frp.powB := hpB ▸ Nat.one_le_two_pow
    have : frp.powB < 2 ^ frp.w := hpB ▸ hv.two_pow_b_lt_two_pow_w
    have : frp.w < 2 ^ frp.w := Nat.lt_two_pow_self
    have : s.frontier ≤ ((Memory.spec 0).clientState s
        (lookupFirstZeroSliceProg (frp, wEntry >>> 1, frp.b))).frontier :=
      Memory.frontier_le_clientState (w := 0) _ _
    set fz := (Memory.spec 0).clientResult s (lookupFirstZeroSliceProg (frp, wEntry >>> 1, frp.b))
    have : 1 ≤ 2 ^ (3 * fz + 2) := Nat.one_le_two_pow
    have : ((wEntry >>> 1) >>> (fz + 1) - 1) &&& (frp.powB - 1) < frp.powB := by
      rw [hpB]
      exact Nat.and_two_pow_sub_one_lt _ _
    have hpow2 : ∀ {e}, e + 2 ≤ frp.w → 2 ^ e + 2 < 2 ^ frp.w := fun {e} he => by
      have hp := Nat.pow_le_pow_right two_pos he
      have := Nat.two_pow_pos e
      rw [Nat.pow_succ, Nat.pow_succ] at hp
      omega
    try simp only [Nat.one_shiftLeft] at *
    try unfold Fits
  all_goals first
    | exact hv.mono (by omega)
    | exact Nat.one_le_two_pow
    | exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    | exact hpow2 (by omega)
    | omega

/-- Read-only `Memory.FramedTriple` specification (`cost ≤ 4`, frame `∅`) for
`unpackMode2WordsProg` on `packMode2Word cLog A`. -/
theorem unpackMode2WordsProg_framedTriple {frp : FRTablesParams} {s : Memory.State}
    {cLog T : ℕ} (hv : frp.Valid s.frontier) (hrep : FRTablesRep frp s.mem)
    (hcl1 : 1 ≤ cLog) (hT : T = 2 ^ (3 * cLog + 2))
    (A : MiniArray ℕ (T + 2)) (hfit : (T + 2) + nibblePref A (T + 2) ≤ frp.b) :
    Memory.FramedTriple frp.w s (unpackMode2WordsProg (frp, packMode2Word cLog A)) 4 ∅
      fun res t => t = s ∧ res = ⟨cLog, T, packDelim4 A, packData4 A⟩ := by
  subst hT
  have ⟨hb2, h4b⟩ := And.intro hv.two_le_b hv.four_b_lt_w
  have : 1 ≤ 2 ^ (3 * cLog + 2) := Nat.one_le_two_pow
  have hte_b : 3 * cLog + 2 < frp.b := (Nat.lt_two_pow_self (n := 3 * cLog + 2)).trans (by omega)
  have ⟨hcl_b, hte_w, hG_le⟩ :
      cLog < frp.b ∧ 3 * cLog + 2 + 2 < frp.w ∧ 2 ^ (3 * cLog + 2) + 2 ≤ frp.b := by omega
  have hsh_eq : (packMode2Word cLog A >>> 1) >>> (cLog + 1) = 1 + packCombined4 A := by
    rw [packMode2Word_shiftRight_one, Nat.shiftRight_eq_div_pow, Nat.mul_comm (2 ^ (cLog + 1)),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (two_pow_pred_lt_succ cLog), Nat.zero_add]
  have hfz := (framedTriple_lookupFirstZeroSlice (x := packMode2Word cLog A >>> 1)
    hv hrep le_rfl).mono (Q' := fun r t => r = cLog ∧ t = s) le_rfl
    fun _ _ h => ⟨h.2.trans (packMode2Inner_firstZero A hcl_b), h.1⟩
  set pkLo := packCombined4 A &&& (frp.powB - 1)
  have hpkLo_lt : pkLo < frp.powB := by
    simpa only [pkLo, hv.powB_eq] using Nat.and_two_pow_sub_one_lt (packCombined4 A) frp.b
  set L := 2 ^ (3 * cLog + 2) + 2 + nibblePref A (2 ^ (3 * cLog + 2) + 2) with hL_def
  have hsel_eq : select1Entry frp.b pkLo (2 ^ (3 * cLog + 2) + 1) = L - 1 := by
    have hmod : select1Entry frp.b pkLo (2 ^ (3 * cLog + 2) + 1) =
        select1Entry frp.b (packCombined4 A) (2 ^ (3 * cLog + 2) + 1) := by
      simp only [select1Entry, pkLo, hv.powB_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
    rw [hmod, select1Entry_packCombined4_eq A hfit ⟨2 ^ (3 * cLog + 2) + 1, Nat.lt_succ_self _⟩]
    change 2 ^ (3 * cLog + 2) + 1 + nibblePref A (2 ^ (3 * cLog + 2) + 2) = L - 1
    omega
  have hsel := (framedTriple_lookupSelect1 hv hrep hpkLo_lt (k := 2 ^ (3 * cLog + 2) + 1)
    (by omega)).mono (Q' := fun r t => r = L - 1 ∧ t = s) le_rfl
    fun _ _ h => ⟨h.2.trans hsel_eq, h.1⟩
  have ⟨hL_lt, hL_add⟩ : L - 1 < frp.b ∧ L - 1 + 1 = L := by omega
  obtain ⟨hsp1, hsp2⟩ := split_packCombined4_eq A
  unfold unpackMode2WordsProg
  simp only [pure_bind]
  refine FramedTriple.call_eq hfz subset_rfl (c₂ := 2) ?_
  simp only [hcl1, hcl_b, and_self, hte_w, Nat.one_shiftLeft, hG_le, hsh_eq,
    Nat.le_add_right, Nat.add_sub_cancel_left, ↓reduceIte]
  refine FramedTriple.call_eq hsel subset_rfl (c₂ := 0) ?_
  framed_walk [hL_lt, hL_add]
  exact ⟨rfl, by rw [hL_def, hsp1, hsp2]⟩

attribute [irreducible] unpackMode2WordsProg

/-- Flat input record `(frp, cLog, T, delim, data)` for `repackMode2WordProg`. -/
structure Mode2RepackInput where
  /-- Precomputed Four-Russians table parameters. -/
  frp : FRTablesParams
  /-- Table size class `cLog ≥ 1` (`T = 2 ^ (3 * cLog + 2)`). -/
  cLog : ℕ
  /-- Mini-table cell count `T`. -/
  T : ℕ
  /-- Packed unary delimiter word `packDelim4 A`. -/
  delim : ℕ
  /-- Packed nibble payload word `packData4 A`. -/
  data : ℕ
  deriving DecidableEq, Repr

/-- Explicit `12`-word register encoding of `Mode2RepackInput`. -/
word_enc_structure mode2RepackInputWords : Mode2RepackInput where
  frp : frTablesParamsWords,
  cLog : wordWords,
  T : wordWords,
  delim : wordWords,
  data : wordWords

instance : WordEncoding Mode2RepackInput := ⟨12, mode2RepackInputWords⟩

/-- `O(1)` Word-RAM subroutine assembling `packMode2Word cLog A` from
`⟨frp, cLog, T, packDelim4 A, packData4 A⟩` (returning `0` when a safety guard fails). -/
def repackMode2WordProg (d : Mode2RepackInput) : Memory.Prog ℕ := do
  if 1 ≤ d.cLog ∧ d.cLog < d.frp.b ∧ d.T ≤ d.frp.b - 2 then
    let G_A ← pure (d.T + 2)
    let maskB ← pure (d.frp.powB - 1)
    let delimLo ← pure (d.delim &&& maskB)
    let gSub1 ← pure (G_A - 1)
    let pLast ← lookupSelect1Prog (d.frp, (delimLo, gSub1))
    if pLast < d.frp.b then
      let L ← pure (pLast + 1)
      let b4 ← pure (4 * d.frp.b)
      let mask4B ← pure ((1 <<< b4) - 1)
      let dataLo ← pure (d.data &&& mask4B)
      if L + b4 + d.cLog + 3 ≤ d.frp.w then
        let pk ← pure (delimLo ||| (dataLo <<< L))
        let lowOnes ← pure ((1 <<< d.cLog) - 1)
        let sh ← pure (d.cLog + 1)
        let pkPlus1 ← pure (1 + pk)
        let inner ← pure (lowOnes + (pkPlus1 <<< sh))
        pure (inner <<< 1)
      else pure 0
    else pure 0
  else pure 0

private theorem repack_fits_aux {w b powB cLog L delim data : ℕ}
    (hpB : powB = 2 ^ b) (hsum : L + 4 * b + cLog + 3 ≤ w) :
    let pk := (delim &&& (powB - 1)) ||| ((data &&& (2 ^ (4 * b) - 1)) <<< L)
    let inner := (2 ^ cLog - 1) + ((1 + pk) <<< (cLog + 1))
    2 ^ cLog < 2 ^ w ∧ (data &&& (2 ^ (4 * b) - 1)) <<< L < 2 ^ w ∧ pk < 2 ^ w ∧ 1 + pk < 2 ^ w ∧
      (1 + pk) <<< (cLog + 1) < 2 ^ w ∧ inner < 2 ^ w ∧ inner <<< 1 < 2 ^ w := by
  subst hpB
  dsimp only
  have hdl : delim &&& (2 ^ b - 1) < 2 ^ (L + 4 * b) :=
    (Nat.and_two_pow_sub_one_lt delim b).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hda : (data &&& (2 ^ (4 * b) - 1)) <<< L < 2 ^ (L + 4 * b) :=
    shiftLeft_lt_two_pow_of_lt (Nat.and_two_pow_sub_one_lt data (4 * b)) (by omega)
  have hpk := Nat.or_lt_two_pow hdl hda
  have hsh : (1 + ((delim &&& (2 ^ b - 1)) ||| ((data &&& (2 ^ (4 * b) - 1)) <<< L))) <<<
      (cLog + 1) ≤ 2 ^ (L + 4 * b + (cLog + 1)) := by
    rw [Nat.shiftLeft_eq, Nat.pow_add 2 (L + 4 * b)]
    exact Nat.mul_le_mul_right _ (by omega)
  have hlo : 2 ^ cLog - 1 < 2 ^ (L + 4 * b + (cLog + 1)) :=
    (two_pow_pred_lt_succ cLog).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hsub : 2 ^ (L + 4 * b) ≤ 2 ^ (L + 4 * b + (cLog + 1)) :=
    Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have hw_ge : 2 ^ (L + 4 * b + (cLog + 1) + 1 + 1) ≤ 2 ^ w :=
    Nat.pow_le_pow_right two_pos (by omega)
  rw [Nat.pow_succ, Nat.pow_succ] at hw_ge
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  rw [Nat.shiftLeft_eq _ 1, pow_one]
  omega

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`repackMode2WordProg`. -/
theorem realizesBounded_repackMode2Word :
    RealizesBounded .exact repackMode2WordProg
      mode2RepackInputWords wordWords
      (fun w d s => d.frp.w = w ∧ d.frp.Valid s.frontier) (fun _ _ => 0) := by
  unfold repackMode2WordProg
  realize [realizesBounded_lookupSelect1]
  all_goals
    rcases d with ⟨frp, cLog, T, delim, data⟩
    dsimp only at *
    obtain ⟨hEq, hv⟩ := h
    subst hEq
    have hb2 := hv.two_le_b
    have h4b := hv.four_b_lt_w
    have hpB := hv.powB_eq
    have : 1 ≤ frp.powB := hpB ▸ Nat.one_le_two_pow
    have : delim &&& (frp.powB - 1) < frp.powB := by
      rw [hpB]
      exact Nat.and_two_pow_sub_one_lt delim frp.b
    have : 1 ≤ 2 ^ (4 * frp.b) := Nat.one_le_two_pow
    have : 2 ^ (4 * frp.b) < 2 ^ frp.w := Nat.pow_lt_pow_right Nat.one_lt_two h4b
    have : 1 ≤ 2 ^ cLog := Nat.one_le_two_pow
    have h2w : 2 * frp.w ≤ 2 ^ frp.w := by
      have hpred := Nat.lt_two_pow_self (n := frp.w - 1)
      have hpw : 2 ^ frp.w = 2 ^ (frp.w - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hv.w_pos, Nat.pow_succ]
      omega
    try simp only [Nat.one_shiftLeft] at *
    try unfold Fits
  all_goals first
    | exact hv
    | omega
    | (have hrf := repack_fits_aux (w := frp.w) (b := frp.b) (cLog := cLog)
         (L := (Memory.spec 0).clientResult s
           (lookupSelect1Prog (frp, delim &&& (frp.powB - 1), T + 2 - 1)) + 1)
         (delim := delim) (data := data) hpB (by omega)
       dsimp only at hrf
       omega)

/-- Read-only `Memory.FramedTriple` specification (`cost ≤ 2`, frame `∅`) for
`repackMode2WordProg` assembling `packMode2Word cLog A`. -/
theorem repackMode2WordProg_framedTriple {frp : FRTablesParams} {s : Memory.State}
    {cLog T : ℕ} (hv : frp.Valid s.frontier) (hrep : FRTablesRep frp s.mem)
    (hcl1 : 1 ≤ cLog) (hcl_b : cLog < frp.b)
    (A : MiniArray ℕ (T + 2)) (hfit : (T + 2) + nibblePref A (T + 2) ≤ frp.b)
    (hw_fit : (T + 2) + nibblePref A (T + 2) + 4 * frp.b + cLog + 3 ≤ frp.w) :
    Memory.FramedTriple frp.w s
      (repackMode2WordProg ⟨frp, cLog, T, packDelim4 A, packData4 A⟩) 2 ∅
      fun res t => t = s ∧ res = packMode2Word cLog A := by
  have hT_le : T ≤ frp.b - 2 := by omega
  have hd_lt : packDelim4 A < 2 ^ frp.b :=
    (packDelim4_lt A).trans_le (Nat.pow_le_pow_right two_pos hfit)
  have hd_mask : packDelim4 A &&& (frp.powB - 1) = packDelim4 A := by
    rw [hv.powB_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hd_lt]
  have hda_lt : packData4 A < 2 ^ (4 * frp.b) :=
    (packData4_lt A).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hda_mask : packData4 A &&& (2 ^ (4 * frp.b) - 1) = packData4 A := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hda_lt]
  set L := T + 2 + nibblePref A (T + 2) with hL_def
  have hsel_eq : select1Entry frp.b (packDelim4 A) (T + 1) = L - 1 := by
    rw [select1_packDelim4_eq A hfit ⟨T + 1, Nat.lt_succ_self _⟩]
    change T + 1 + nibblePref A (T + 2) = L - 1
    omega
  have hsel := (framedTriple_lookupSelect1 hv hrep (hv.powB_eq ▸ hd_lt)
    (k := T + 1) (by omega)).mono (Q' := fun r t => r = L - 1 ∧ t = s) le_rfl
    fun _ _ h => ⟨h.2.trans hsel_eq, h.1⟩
  have hL_lt : L - 1 < frp.b := by omega
  have hL_add : L - 1 + 1 = L := by omega
  have hsum_w : L + 4 * frp.b + cLog + 3 ≤ frp.w := hw_fit
  unfold repackMode2WordProg
  dsimp only
  simp only [pure_bind, hcl1, hcl_b, hT_le, and_self, hd_mask, ↓reduceIte]
  refine FramedTriple.call_eq hsel subset_rfl (c₂ := 0) ?_
  simp only [hL_lt, hL_add, Nat.one_shiftLeft, hda_mask, hsum_w, ↓reduceIte]
  refine FramedTriple.pure ⟨rfl, ?_⟩
  rw [packMode2Word, packCombined4, hL_def, Nat.shiftLeft_eq _ 1, pow_one,
    Nat.shiftLeft_eq (1 + _) (cLog + 1), Nat.mul_comm _ 2, Nat.mul_comm (1 + _)]

attribute [irreducible] repackMode2WordProg

/-! ### 5. Closed source-level non-vacuity witness -/

/-- Closed source-level non-vacuity witness on the all-zero `SaltBuildEnv.exists_init_witness`
arena: checks `fits_first32Seeds_of_totalSpace`, `sPrefVBAPre_mkSlotPayloadCtx` (plus the write
header-frontier bound), `SPrefRouterRep` on empty buckets,
`vbaActivePages_add_two_ell_le_slicePages`, `srReadSPrefEntryProg_framedTriple` at slot `0`, a
Mode-1 `SPrefEntryRep` and `srWriteSPrefEntryProg_framedTriple` writing `3` at slot `0`, and
`repackMode2WordProg_framedTriple` / `unpackMode2WordsProg_framedTriple` (via `mode2Inner_fit`) on
`buildMode2MiniArray 2 0 (fun _ => 0)`. Does not invoke native compiled execution or construct a
collision-free multi-key (`m ≥ 2`) `SPrefEntryRep` bucket under `Seed 25`. -/
private example :
    let n_max := kickThreshold 1
    let w := 2 * bMinKick 1 + 100
    let pcx := mkSlotPayloadCtx 1 n_max n_max w 1 n_max 0
    let vp := sPrefVBAParams pcx
    let θ := extractSeedPrefix 0 1 n_max w n_max 32 (fun _ => 0)
    let arr₀ : ℕ → MiniArray ℕ (baseSubChunk n_max) := fun _ => MiniArray.init 0
    let A : MiniArray ℕ (bktTableCells 2 + 2) := buildMode2MiniArray 2 0 (fun _ => 0)
    ∃ s : Memory.State,
      Fits w (0 + headerWords + 32 * seedSpace 1 w n_max) ∧
      VBAPre w vp s ∧ pcx.frp.base + 32 ≤ s.frontier ∧
      SPrefRouterRep 1 n_max n_max w 1 n_max 0 θ (fun _ _ => ∅) arr₀ s.mem ∧
      vbaActivePageCount vp s.mem + 2 * Dynamic.logLogFactor n_max + 64 ≤ vp.maxPages ∧
      Memory.FramedTriple w s (srReadSPrefEntryProg (pcx, 0)) 10 ∅
        (fun res t => t = s ∧ res = 0) ∧
      SPrefEntryRep 1 n_max n_max θ 0 {(1, ⟨0, Nat.two_pow_pos _⟩)} 3 ∧
      Memory.FramedTriple w s (srWriteSPrefEntryProg ⟨pcx, 0, 3⟩) 94 (vbaOwnedWords vp)
        (VBAWritePost vp (Function.update arr₀ 0
          ((arr₀ 0).write ⟨0, Nat.two_pow_pos _⟩ 3)) s) ∧
      Memory.FramedTriple w s
        (repackMode2WordProg ⟨pcx.frp, 1, bktTableCells 2, packDelim4 A, packData4 A⟩) 2 ∅
        (fun res t => t = s ∧ res = packMode2Word 1 A) ∧
      Memory.FramedTriple w s (unpackMode2WordsProg (pcx.frp, packMode2Word 1 A)) 4 ∅
        (fun res t => t = s ∧ res = ⟨1, bktTableCells 2, packDelim4 A, packData4 A⟩) := by
  intro n w pcx vp θ arr₀ A
  have hn : n < 2 ^ w :=
    Nat.pow_lt_pow_right Nat.one_lt_two (show bMinKick 1 < 2 * bMinKick 1 + 100 by omega)
  obtain ⟨s, hwf, hfr, hfr_r, _, _, _, hsp, _, _⟩ :=
    SaltBuildEnv.exists_init_witness (fun _ => 0) (fun _ => Nat.two_pow_pos _) (fun _ _ => rfl)
  have hfr0 : 0 + totalSpace (largeParams 1 n n w 1 n) ≤ s.frontier :=
    ((Nat.zero_add _).trans hfr.symm).le
  have hfit : Fits w (0 + totalSpace (largeParams 1 n n w 1 n)) := hwf.frontier_fits.of_le hfr0
  have hpre := sPrefVBAPre_mkSlotPayloadCtx (c := 1) (U := n) (V := n) (k := 1) (n_max := n)
    le_rfl hn hfit hfr0
  have ⟨henv, hv_frp, haA, _⟩ := hpre
  have h32_fr : pcx.frp.base + 32 ≤ s.frontier :=
    (Nat.add_le_add_left (vbaDisjoint_sPrefVBA (c := 1) (U := n) (V := n) (w := w) (k := 1)
      (n_max := n) (base := 0)).1 _).trans ((Nat.le_add_right _ _).trans haA)
  have hell : 65 ≤ Dynamic.logLogFactor n := sixtyFive_le_logLogFactor (c := 1) le_rfl
  obtain ⟨_, hG8, _, _⟩ := baseSubChunk_bounds hell
  have hquota : vbaActivePageCount vp s.mem + 2 * Dynamic.logLogFactor n + 64 ≤ vp.maxPages :=
    vbaActivePages_add_two_ell_le_slicePages (c := 1) (U := n) (V := n) (k := 1) le_rfl henv hsp
      rfl le_rfl (show 6 * Dynamic.logLogFactor n + 40 ≤ baseSubChunk n by omega)
      (by simp only [nibblePref_init_zero, Finset.sum_const_zero, Nat.mul_zero, Nat.zero_le])
  have hfc0 : 0 < totalCubbies n :=
    Nat.mul_pos (Nat.two_pow_pos _) (cubbiesPerFac_bounds (c := 1) le_rfl).bot_lt
  have h1_cub : 1 < cubbySize n :=
    Nat.one_lt_two_pow (show 6 * Dynamic.logLogFactor n ≠ 0 by omega)
  have hm1 : SPrefEntryRep 1 n n θ 0 {(1, ⟨0, Nat.two_pow_pos _⟩)} 3 := by
    rw [show (3 : ℕ) = 1 + 2 * (0 ^^^ 1) by decide]
    exact sPrefEntryRep_singleton θ ⟨0, Nat.two_pow_pos _⟩ (Nat.two_pow_pos _) h1_cub
  have hfit_w := sPrefSubChunk_write_fit (c := 1) (n_max := n) le_rfl (MiniArray.init 0)
    ⟨(0 * cubbySize n + 0) % baseSubChunk n, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    (fun _ _ => Nat.zero_le _) (sPrefEntry_nibbleSize_le (c := 1) le_rfl hm1)
  have hA_fit := (mode2Inner_fit (c := 1) (n_max := n) (m := 2) le_rfl
    (show 2 ≤ 4 * Dynamic.logLogFactor n + 4 by omega) A {⟨0, Nat.succ_pos _⟩} (by decide)
    (fun j hj => by
      have hne : j.val ≠ 0 := fun h => hj (Finset.mem_singleton.mpr (Fin.ext h))
      simp only [A, buildMode2MiniArray, hne, ↓reduceIte, ite_self])
    (fun j hj => by
      rw [Finset.mem_singleton.mp hj]
      exact (by decide : 2 < 2 ^ 2).trans_le (Nat.pow_le_pow_right two_pos (by omega)))).2
  have ⟨h64b, hb2⟩ : 64 * pcx.frp.b < w ∧ 2 ≤ pcx.frp.b := ⟨henv.ptrBits_lt_w, hv_frp.two_le_b⟩
  have hA_le : (bktTableCells 2 + 2) + nibblePref A (bktTableCells 2 + 2) ≤ pcx.frp.b :=
    show _ ≤ bfr n by omega
  refine ⟨s, fits_first32Seeds_of_totalSpace hfit, hpre, h32_fr,
    ⟨hsp, fun _ _ _ hs => sPrefEntryRep_empty θ hs⟩, hquota, ?_, hm1, ?_,
    repackMode2WordProg_framedTriple (frp := pcx.frp) hv_frp hfr_r le_rfl hb2 A hA_le
      (show _ ≤ w by omega),
    unpackMode2WordsProg_framedTriple hv_frp hfr_r le_rfl (by decide) A hA_le⟩
  · have hr := srReadSPrefEntryProg_framedTriple (c := 1) (n_max := n) le_rfl hn hfit hfr0 hfr_r
      hsp hfc0 (Nat.two_pow_pos _)
    simp only [Nat.zero_mul, Nat.zero_add] at hr
    exact hr
  · have hwr := srWriteSPrefEntryProg_framedTriple (c := 1) (n_max := n) (newVal := 3) le_rfl hn
      hfr0 hwf hfr_r hsp hfc0 (Nat.two_pow_pos _)
      (show vbaActivePageCount vp s.mem + 1 ≤ vp.maxPages by omega) hfit_w
    simp only [Nat.zero_mul, Nat.zero_add, Nat.zero_div, Nat.zero_mod] at hwr
    exact hwr

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
