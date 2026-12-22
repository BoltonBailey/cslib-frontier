/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCode
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith

/-!
# Register Layouts, Safety Witnesses, and Seed Evaluation for `QuotientCodeProg`

This module provides the shared runtime environment, register layouts, safety preconditions,
large-regime bit-packing geometry, and single-seed framed evaluation bridge used by the
intra-cubby Naor–Reingold loop (`QuotientCodeProg.IntraNR`) and the top-level Word-RAM
quotienting codecs (`QuotientCodeProg.Codec`), supporting Sections 5.1 and 5.3 of
[BenderFarachColtonKuszmaulKuszmaulLiu2022] (`arXiv:2111.00602v2`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.encEncodedKey`, `encAuxKeyHashes`: 5-word and
  4-word `word_enc_structure` register encodings for `EncodedKey` and `AuxKeyHashes`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.QuotientParams`, `encQuotientParams`,
  `mkQuotientParams`, `QEnv`, `encQEnv`, `mkQEnv`: 14-word quotienting parameter record, 30-word
  combined double-tabulation environment, and their faithful register encodings.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.QuotientWitness`, `QuotientEnv`,
  `EncodeKeyPre`, `DecodeKeyPre`: runtime parameter witnesses and preconditions for
  parameter-free `Realizes .exact` compilation.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.singleEvalCost`: exact single-seed
  `BitPackedDoubleTabulation.evalGenProg` memory charge.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.KickGeom`, `SeedSlotWitness`: structured
  large-regime geometry and per-seed memory/fit invariants shared across submodules.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.quotientWitness_of_seedPrefixRep`,
  `quotientEnv_of_seedPrefixRep`, `fits_encQEnv`: witness construction from `SeedPrefixRep` and
  30-word fit certificate for `encQEnv`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.evalGen_framedTriple`: read-only
  `Memory.FramedTriple` refinement of `BitPackedDoubleTabulation.evalGenProg` against
  `evalSingleSeed`.

## Implementation notes

Large-regime bit-width inequalities (`KickGeom`) and per-seed fit/hash-environment invariants
(`SeedSlotWitness`) are packaged as `Prop`-valued structures with dot-notation projections so
downstream realization and framed-triple proofs avoid positional conjunction chains and repeated
parameter unpacking.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Sections 5.1 and 5.3).
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation,
  and High Independence*][Thorup2013], FOCS 2013, pp. 90–99 (`arXiv:1311.3121`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.HashFamily.WordRAM

attribute [local wram_arith] cubbyExp bChunk

/-- Faithful 5-word register encoding of `EncodedKey`:
* word `0`: `fac` (facility index),
* word `1`: `cLocal` (intra-facility cubby index),
* word `2`: `bWrap` (1-bit wrap flag),
* word `3`: `sPref` (intra-cubby preferred primary slot),
* word `4`: `quot` (stored quotient). -/
word_enc_structure encEncodedKey : EncodedKey where
  fac : wordWords,
  cLocal : wordWords,
  bWrap : wordWords,
  sPref : wordWords,
  quot : wordWords

/-- Faithful 4-word register encoding of `AuxKeyHashes`:
* word `0`: `capHash` (kick-tree depth-cap hash),
* word `1`: `auxSub` (intra-cubby query-router sub-bucket index),
* word `2`: `bTag` (Four-Russians router mini-slab tag),
* word `3`: `z2Hash` (shared Zone-2 backyard directory hash). -/
word_enc_structure encAuxKeyHashes : AuxKeyHashes where
  capHash : wordWords,
  auxSub : wordWords,
  bTag : wordWords,
  z2Hash : wordWords

/-- Named 14-word quotienting parameter record for parameter-free `Realizes .exact` compilation of
`encodeKeyGenProg`, `decodeKeyGenProg`, and `evalAuxKeyGenProg`. -/
structure QuotientParams where
  /-- Base word address `base + headerWords` of `Seed 0`. -/
  sBase0 : ℕ
  /-- Word stride `seedSpace c w n_max` between consecutive seeds. -/
  sStride : ℕ
  /-- Facility bit-width `SuccinctWhp.bWhp n_max`. -/
  fBits : ℕ
  /-- Facility bitmask `2 ^ SuccinctWhp.bWhp n_max - 1`. -/
  maskFac : ℕ
  /-- Half-block Feistel bit-width `3 * Dynamic.logLogFactor n_max`. -/
  threeEll : ℕ
  /-- Half-block Feistel bitmask `2 ^ (3 * Dynamic.logLogFactor n_max) - 1`. -/
  maskHalf : ℕ
  /-- Intra-cubby bit-width `cubbyExp n_max = 6 * Dynamic.logLogFactor n_max`. -/
  sixEll : ℕ
  /-- Intra-cubby slot bitmask `cubbySize n_max - 1`. -/
  maskCub : ℕ
  /-- Positive cubbies-per-facility count `max 1 (cubbiesPerFac n_max)`. -/
  cPerFac : ℕ
  /-- Quotient shift `SuccinctWhp.bWhp n_max + cubbyExp n_max` for `Seed 1`. -/
  shCubQ : ℕ
  /-- High prefix shift `SuccinctWhp.bWhp n_max + cubbyExp n_max + 1`. -/
  shPfxHi : ℕ
  /-- Quotient shift `SuccinctWhp.bWhp n_max + cubbyExp n_max + 2` for `Seed 2`. -/
  shPreQ : ℕ
  /-- Capacity-hash bitmask `2 ^ cubbyCapBits k n_max - 1`. -/
  maskCap : ℕ
  /-- Router tag bitmask `2 ^ bChunk n_max - 1`. -/
  maskBChunk : ℕ

/-- Faithful 14-word register encoding of `QuotientParams`:
* word `0`: `sBase0` (base word address of `Seed 0`),
* word `1`: `sStride` (word stride between consecutive seeds),
* word `2`: `fBits` (facility bit-width),
* word `3`: `maskFac` (facility bitmask),
* word `4`: `threeEll` (half-block Feistel bit-width),
* word `5`: `maskHalf` (half-block Feistel bitmask),
* word `6`: `sixEll` (intra-cubby bit-width),
* word `7`: `maskCub` (intra-cubby slot bitmask),
* word `8`: `cPerFac` (positive cubbies-per-facility count),
* word `9`: `shCubQ` (quotient shift for `Seed 1`),
* word `10`: `shPfxHi` (high prefix shift),
* word `11`: `shPreQ` (quotient shift for `Seed 2`),
* word `12`: `maskCap` (capacity-hash bitmask),
* word `13`: `maskBChunk` (router tag bitmask). -/
@[expose] def encQuotientParams : QuotientParams ↪ (Fin 14 → ℕ) where
  toFun r i := match i.val with
    | 0 => r.sBase0 | 1 => r.sStride | 2 => r.fBits | 3 => r.maskFac
    | 4 => r.threeEll | 5 => r.maskHalf | 6 => r.sixEll | 7 => r.maskCub
    | 8 => r.cPerFac | 9 => r.shCubQ | 10 => r.shPfxHi | 11 => r.shPreQ
    | 12 => r.maskCap | _ => r.maskBChunk
  inj' a b h := by
    cases a
    cases b
    congr 1
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
    · exact congrFun h 3
    · exact congrFun h 4
    · exact congrFun h 5
    · exact congrFun h 6
    · exact congrFun h 7
    · exact congrFun h 8
    · exact congrFun h 9
    · exact congrFun h 10
    · exact congrFun h 11
    · exact congrFun h 12
    · exact congrFun h 13

/-- Word-fit composition lemma for `encQuotientParams`. -/
theorem encQuotientParams_fits {w : ℕ} {a : QuotientParams}
    (h0 : Fits w a.sBase0) (h1 : Fits w a.sStride) (h2 : Fits w a.fBits) (h3 : Fits w a.maskFac)
    (h4 : Fits w a.threeEll) (h5 : Fits w a.maskHalf) (h6 : Fits w a.sixEll)
    (h7 : Fits w a.maskCub) (h8 : Fits w a.cPerFac) (h9 : Fits w a.shCubQ)
    (h10 : Fits w a.shPfxHi) (h11 : Fits w a.shPreQ) (h12 : Fits w a.maskCap)
    (h13 : Fits w a.maskBChunk) :
    ∀ i, Fits w (encQuotientParams a i) := by
  rintro ⟨i, hi⟩
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
  | 12 => exact h12 | 13 => exact h13 | _ + 14 => omega

/-- Construct `QuotientParams` for `(c, w, k, n_max, base)`. -/
@[expose] def mkQuotientParams (c w k n_max base : ℕ) : QuotientParams where
  sBase0 := base + headerWords
  sStride := seedSpace c w n_max
  fBits := SuccinctWhp.bWhp n_max
  maskFac := 2 ^ SuccinctWhp.bWhp n_max - 1
  threeEll := 3 * Dynamic.logLogFactor n_max
  maskHalf := 2 ^ (3 * Dynamic.logLogFactor n_max) - 1
  sixEll := cubbyExp n_max
  maskCub := cubbySize n_max - 1
  cPerFac := max 1 (cubbiesPerFac n_max)
  shCubQ := SuccinctWhp.bWhp n_max + cubbyExp n_max
  shPfxHi := SuccinctWhp.bWhp n_max + cubbyExp n_max + 1
  shPreQ := SuccinctWhp.bWhp n_max + cubbyExp n_max + 2
  maskCap := 2 ^ cubbyCapBits k n_max - 1
  maskBChunk := 2 ^ bChunk n_max - 1

/-- Shared runtime quotienting environment combining double-tabulation `HashParams` and
`QuotientParams` (`30` encoded words). -/
structure QEnv where
  /-- Underlying `BitPackedDoubleTabulation` hash configuration. -/
  hp : BitPackedDoubleTabulation.HashParams
  /-- Key-quotienting offsets, bit-widths, and masks. -/
  qp : QuotientParams

/-- Faithful 30-word register encoding of `QEnv`:
* words `0..15`: `hp` (`BitPackedDoubleTabulation.HashParams`, see
  `BitPackedDoubleTabulation.mkHashParams` for its 16-word sublayout),
* words `16..29`: `qp` (`QuotientParams`, see `encQuotientParams` for its 14-word sublayout). -/
word_enc_structure encQEnv : QEnv where
  hp : (Function.Embedding.refl BitPackedDoubleTabulation.HashParams),
  qp : encQuotientParams

/-- Construct the concrete `QEnv` for `(c, U, w, k, n_max, base)`. -/
@[expose] def mkQEnv (c U w k n_max base : ℕ) : QEnv :=
  ⟨BitPackedDoubleTabulation.mkHashParams w (SuccinctWhp.w0Whp U) (redBitsKick c n_max)
     (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max),
   mkQuotientParams c w k n_max base⟩

/-- Hash-parameter projection of `mkQEnv`. -/
theorem mkQEnv_hp (c U w k n_max base : ℕ) :
    (mkQEnv c U w k n_max base).hp =
      BitPackedDoubleTabulation.mkHashParams w (SuccinctWhp.w0Whp U) (redBitsKick c n_max)
        (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max) :=
  rfl

/-- Quotient-parameter projection of `mkQEnv`. -/
theorem mkQEnv_qp (c U w k n_max base : ℕ) :
    (mkQEnv c U w k n_max base).qp = mkQuotientParams c w k n_max base := rfl

/-- Single-seed `BitPackedDoubleTabulation.evalGenProg` memory cost at failure exponent `c`. -/
@[expose] def singleEvalCost (c : ℕ) : ℕ :=
  1 + 2 * dTabKick c * (cTabKick c + 2)

/-- Concrete parameter witness certifying `qenv = mkQEnv c U w k n_max base` and seed-multiplier
bounds in memory state `s` at word width `w`. -/
structure QuotientWitness (w c U k n_max base : ℕ) (qenv : QEnv) (s : Memory.State) : Prop where
  /-- Capacity lies in the large quotiented regime. -/
  hth : kickThreshold c ≤ n_max
  /-- Capacity fits in a `w`-bit word. -/
  hn : n_max < 2 ^ w
  /-- Capacity does not exceed the key universe. -/
  hnU : n_max ≤ U
  /-- Key universe fits in `w`-bit keys. -/
  hU : U ≤ 2 ^ w
  /-- Active 32-seed window address range fits in a `w`-bit word. -/
  hfit : Fits w (base + headerWords + 32 * seedSpace c w n_max)
  /-- Stage-1 odd multipliers for `Seeds 0..31` fit in `SuccinctWhp.w0Whp U - 1` bits. -/
  halpha : ∀ idx < 32,
    s.mem (seedBase c w n_max base idx) ≤ 2 ^ (SuccinctWhp.w0Whp U - 1) - 1
  /-- Environment equals `mkQEnv c U w k n_max base`. -/
  hqenv : qenv = mkQEnv c U w k n_max base

/-- Existential well-formedness of `qenv : QEnv` in state `s` at word width `w`. -/
@[expose] def QuotientEnv (w : ℕ) (qenv : QEnv) (s : Memory.State) : Prop :=
  ∃ c U k n_max base, QuotientWitness w c U k n_max base qenv s

/-- Safety precondition for `encodeKeyGenProg` and `evalAuxKeyGenProg`. -/
structure EncodeKeyPre (w : ℕ) (d : QEnv × ℕ) (s : Memory.State) : Prop where
  /-- Well-formed runtime quotienting environment in `s`. -/
  env : QuotientEnv w d.1 s
  /-- Input key fits in `w₀` bits. -/
  keyLe : d.2 ≤ (BitPackedDoubleTabulation.hpMaskM d.1.hp <<< 1) + 1

/-- Safety precondition for `decodeKeyGenProg`. -/
@[expose] def DecodeKeyPre (w : ℕ) (d : QEnv × EncodedKey) (s : Memory.State) : Prop :=
  ∃ c U k n_max base, QuotientWitness w c U k n_max base d.1 s ∧ d.2.Valid U n_max

/-- Build a `QuotientWitness` from a `SeedPrefixRep` on the active 32-seed window. -/
theorem quotientWitness_of_seedPrefixRep {c U w k n_max base : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w)
    (hfit : Fits w (base + headerWords + 32 * seedSpace c w n_max))
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem) :
    QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s :=
  ⟨hth, hn, hnU, hU, hfit, fun idx hidx => by
    rw [(hrep ⟨idx, hidx⟩).1]
    exact Nat.le_sub_one_of_lt (θ ⟨idx, hidx⟩).alpha.isLt, rfl⟩

/-- Build a `QuotientEnv` from a `SeedPrefixRep` on the active 32-seed window. -/
theorem quotientEnv_of_seedPrefixRep {c U w k n_max base : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w)
    (hfit : Fits w (base + headerWords + 32 * seedSpace c w n_max))
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem) :
    QuotientEnv w (mkQEnv c U w k n_max base) s :=
  ⟨c, U, k, n_max, base, quotientWitness_of_seedPrefixRep hth hn hnU hU hfit hrep⟩

/-- Large-regime bit-width and cubby-count geometry derived from `kickThreshold c ≤ n_max`. -/
structure KickGeom (U w n_max : ℕ) : Prop where
  /-- Capacity bit-length meets the large-regime threshold floor `26224640`. -/
  hm_ge : 26224640 ≤ Nat.log 2 n_max
  /-- Capacity bit-length is strictly below the word width `w`. -/
  hm_lt_w : Nat.log 2 n_max < w
  /-- Capacity bit-length does not exceed the key bit-width `keyBits U`. -/
  hm_le_a : Nat.log 2 n_max ≤ keyBits U
  /-- Key bit-width fits in a `w`-bit word. -/
  ha_le_w : keyBits U ≤ w
  /-- Double-tabulation input width `w0Whp U` coincides with `keyBits U`. -/
  hmax_a : SuccinctWhp.w0Whp U = keyBits U
  /-- Iterated-log scale factor is positive. -/
  hell1 : 1 ≤ Dynamic.logLogFactor n_max
  /-- Character bit-width absorbs `640 * logLogFactor n_max`. -/
  h640 : 640 * Dynamic.logLogFactor n_max ≤ SuccinctWhp.bCharWhp n_max
  /-- Four characters fit inside `Nat.log 2 n_max`. -/
  h4b : 4 * SuccinctWhp.bCharWhp n_max ≤ Nat.log 2 n_max
  /-- Facility plus two cubby exponents partition `Nat.log 2 n_max`. -/
  hadd_m : SuccinctWhp.bWhp n_max + cubbyExp n_max + cubbyExp n_max = Nat.log 2 n_max
  /-- Each facility contains at least one Zone-1 cubby. -/
  hcf_pos : 0 < cubbiesPerFac n_max
  /-- Per-facility cubby count fits strictly below `2 ^ (cubbyExp n_max + 1)`. -/
  hcf_lt : cubbiesPerFac n_max < 2 ^ (cubbyExp n_max + 1)
  /-- Twice the per-facility cubby count covers a power-of-two cubby block. -/
  h2cf : 2 ^ cubbyExp n_max ≤ 2 * cubbiesPerFac n_max

section Geometry

variable {U w n_max : ℕ}

/-- Word width `w` is positive in the large regime. -/
private theorem KickGeom.w_pos (g : KickGeom U w n_max) : 0 < w :=
  lt_of_le_of_lt (Nat.zero_le _) g.hm_lt_w

/-- Word width `w` is at least `64` in the large regime. -/
private theorem KickGeom.sixtyFour_le_w (g : KickGeom U w n_max) : 64 ≤ w :=
  (by decide : 64 ≤ 26224640).trans (g.hm_ge.trans g.hm_lt_w.le)

/-- Character width `bCharWhp n_max` is at least `16`. -/
theorem KickGeom.bChar_ge_16 (g : KickGeom U w n_max) : 16 ≤ SuccinctWhp.bCharWhp n_max := by
  have := g.hm_ge
  wram_omega

/-- Half-block Feistel bit-width is strictly below `w`. -/
theorem KickGeom.threeEll_lt_w (g : KickGeom U w n_max) :
    3 * Dynamic.logLogFactor n_max < w := by
  have := g.hadd_m
  have := g.hm_lt_w
  wram_omega

/-- Intra-cubby bit-width `cubbyExp n_max` is strictly below `w`. -/
theorem KickGeom.sixEll_lt_w (g : KickGeom U w n_max) : cubbyExp n_max < w := by
  have := g.hadd_m
  have := g.hm_lt_w
  omega

/-- High prefix shift `bWhp + cubbyExp + 1` fits within `keyBits U`. -/
theorem KickGeom.shPfxHi_le_keyBits (g : KickGeom U w n_max) :
    SuccinctWhp.bWhp n_max + cubbyExp n_max + 1 ≤ keyBits U := by
  have := g.hadd_m
  have := g.hm_le_a
  have := g.hell1
  wram_omega

/-- Any value below `2 ^ Nat.log 2 n_max` fits in a `w`-bit word. -/
theorem KickGeom.fits_of_lt_log (g : KickGeom U w n_max) {x : ℕ}
    (hx : x < 2 ^ Nat.log 2 n_max) : Fits w x :=
  hx.trans (Nat.pow_lt_pow_right Nat.one_lt_two g.hm_lt_w)

/-- Derive `KickGeom U w n_max` from large-regime capacity and key-universe bounds. -/
private theorem kickGeom_of_params {c : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w) (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w) :
    KickGeom U w n_max := by
  -- Derive log-width inequalities from `kickThreshold c ≤ n_max < 2 ^ w`.
  have hm_ge : 26224640 ≤ Nat.log 2 n_max :=
    (le_bMinKick c).trans (Nat.le_log_of_pow_le Nat.one_lt_two hth)
  have hm_lt_w : Nat.log 2 n_max < w :=
    Nat.log_lt_of_lt_pow (lt_of_lt_of_le (Nat.two_pow_pos _) hth).ne' hn
  have hm_le_a : Nat.log 2 n_max ≤ keyBits U := bucketIndexBits_le_keyBits hnU
  have ha_le_w : keyBits U ≤ w := Nat.clog_le_of_le_pow hU
  have h640 : 640 * Dynamic.logLogFactor n_max ≤ SuccinctWhp.bCharWhp n_max :=
    bCharWhp_ge_mul_ell hth
  have h4b : 4 * SuccinctWhp.bCharWhp n_max ≤ Nat.log 2 n_max := Nat.mul_div_le _ 4
  -- Relate `2 ^ cubbyExp n_max = (slabScale n_max) ^ 6` to `cubbiesPerFac n_max`.
  have hcf_lo := cubbiesPerFac_bounds hth
  have hL2 : 2 ≤ slabScale n_max :=
    (by decide : 2 ≤ 2 ^ 1).trans
      (Nat.pow_le_pow_right two_pos (Dynamic.one_le_logLogFactor n_max))
  have hpow6 : 2 ^ cubbyExp n_max = (slabScale n_max) ^ 6 := by
    unfold cubbyExp slabScale
    rw [← Nat.pow_mul, Nat.mul_comm]
  have h2_6 : 64 ≤ (slabScale n_max) ^ 6 :=
    (by decide : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left hL2 6)
  refine ⟨hm_ge, hm_lt_w, hm_le_a, ha_le_w, max_eq_right (by omega), Dynamic.one_le_logLogFactor _,
    h640, h4b, ?_, by omega, cubbiesPerFac_lt n_max, ?_⟩
  · wram_omega
  · rw [hpow6]
    omega

end Geometry

private theorem maskM_shift_add_one_eq (w w₀ R c_tab d b_char M_out : ℕ) (hw₀ : 0 < w₀) :
    (BitPackedDoubleTabulation.hpMaskM
      (BitPackedDoubleTabulation.mkHashParams w w₀ R c_tab d b_char M_out) <<< 1) + 1 =
      2 ^ w₀ - 1 := by
  dsimp only [BitPackedDoubleTabulation.hpMaskM_mk]
  rw [Nat.shiftLeft_eq, pow_one]
  have h1 : 1 ≤ 2 ^ (w₀ - 1) := Nat.two_pow_pos _
  have h2 : 2 ^ w₀ = 2 ^ (w₀ - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hw₀, Nat.pow_succ]
  omega

private structure SeedSlotBounds (w c U k n_max base idx : ℕ) : Prop where
  offFits : Fits w (idx * (mkQEnv c U w k n_max base).qp.sStride)
  baseFits : Fits w ((mkQEnv c U w k n_max base).qp.sBase0 +
    idx * (mkQEnv c U w k n_max base).qp.sStride)
  hashEnv : BitPackedDoubleTabulation.HashEnv w (mkQEnv c U w k n_max base).hp
    ((mkQEnv c U w k n_max base).qp.sBase0 + idx * (mkQEnv c U w k n_max base).qp.sStride)

private theorem seedSlotBounds_of_params {w c U k n_max base idx : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w) (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w)
    (hfit : Fits w (base + headerWords + 32 * seedSpace c w n_max)) (hidx : idx < 32) :
    SeedSlotBounds w c U k n_max base idx := by
  -- Bound the seed `idx` address range inside the 32-seed window.
  have g := kickGeom_of_params hth hn hnU hU
  have hsp_end : base + headerWords + idx * seedSpace c w n_max + seedSpace c w n_max ≤
      base + headerWords + 32 * seedSpace c w n_max := by
    have hmul : (idx + 1) * seedSpace c w n_max ≤ 32 * seedSpace c w n_max :=
      Nat.mul_le_mul_right _ hidx
    linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [mkQEnv, mkQuotientParams]
    fits [hsp_end]
  · dsimp only [mkQEnv, mkQuotientParams]
    fits [hsp_end]
  -- Establish table-dimension fits for `BitPackedDoubleTabulation.HashEnv`.
  dsimp only [mkQEnv, mkQuotientParams]
  have hb_pos : 0 < SuccinctWhp.bCharWhp n_max := lt_of_lt_of_le (by decide) g.bChar_ge_16
  have hb_lt : SuccinctWhp.bCharWhp n_max < w := by
    have := g.h4b
    have := g.hm_lt_w
    omega
  have h1_le : 1 ≤ numHashSeeds c := (by decide : 1 ≤ 64).trans (sixtyFour_le_numHashSeeds c)
  have hone_bits :
      BitPackedDoubleTabulation.topEntries (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) *
        SuccinctWhp.bCharWhp n_max +
      BitPackedDoubleTabulation.botEntries (dTabKick c) (SuccinctWhp.bCharWhp n_max) *
        SuccinctWhp.bCharWhp n_max ≤ n_max :=
    (Nat.le_mul_of_pos_left _ h1_le).trans (hashTotalBits_le_nMax hth)
  have htop_lt : BitPackedDoubleTabulation.topEntries (cTabKick c) (dTabKick c)
      (SuccinctWhp.bCharWhp n_max) < 2 ^ w :=
    ((Nat.le_mul_of_pos_right _ hb_pos).trans ((Nat.le_add_right _ _).trans hone_bits)).trans_lt hn
  have hbot_lt : BitPackedDoubleTabulation.botEntries (dTabKick c)
      (SuccinctWhp.bCharWhp n_max) < 2 ^ w :=
    ((Nat.le_mul_of_pos_right _ hb_pos).trans ((Nat.le_add_left _ _).trans hone_bits)).trans_lt hn
  have hd_pos : 0 < dTabKick c := by
    unfold dTabKick qTabKick SuccinctWhp.qTabWhp
    positivity
  have hc1_lt : cTabKick c + 1 < 2 ^ w :=
    ((Nat.le_mul_of_pos_right _ hd_pos).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))).trans_lt htop_lt
  have hd_lt : dTabKick c < 2 ^ w :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans_lt hbot_lt
  exact ⟨SuccinctWhp.w0Whp U, redBitsKick c n_max, cTabKick c, dTabKick c,
    SuccinctWhp.bCharWhp n_max, SuccinctWhp.bCharWhp n_max, g.w_pos, SuccinctWhp.w0Whp_pos U,
    g.hmax_a.symm ▸ g.ha_le_w, hb_lt, hb_lt.le, htop_lt, hbot_lt, hc1_lt, hd_lt,
    hfit.of_le hsp_end, rfl⟩

/-- Per-seed address fit, multiplier bound, and double-tabulation `HashEnv` witness for seed slot
`idx < 32`. -/
structure SeedSlotWitness (w : ℕ) (qenv : QEnv) (s : Memory.State) (idx : ℕ) : Prop where
  /-- Byte/word offset `idx * sStride` fits in `w` bits. -/
  offFits : Fits w (idx * qenv.qp.sStride)
  /-- Seed base address `sBase0 + idx * sStride` fits in `w` bits. -/
  baseFits : Fits w (qenv.qp.sBase0 + idx * qenv.qp.sStride)
  /-- Stage-1 multiplier stored at the seed base fits in `hpMaskM`. -/
  alphaLe : s.mem (qenv.qp.sBase0 + idx * qenv.qp.sStride) ≤
    BitPackedDoubleTabulation.hpMaskM qenv.hp
  /-- Double-tabulation `HashEnv` holds at the seed base address. -/
  hashEnv : BitPackedDoubleTabulation.HashEnv w qenv.hp (qenv.qp.sBase0 + idx * qenv.qp.sStride)

/-- Every one of the `30` words of `encQEnv (mkQEnv c U w k n_max base)` fits in `w` bits. -/
theorem fits_encQEnv {w c U k n_max base : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w) (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w)
    (hfit : Fits w (base + headerWords + 32 * seedSpace c w n_max)) :
    ∀ j, Fits w (encQEnv (mkQEnv c U w k n_max base) j) := by
  -- Discharge the 16 `HashParams` words via `BitPackedDoubleTabulation.fits_mkHashParams`.
  obtain ⟨hm_ge, hm_lt_w, _, _, _, _, h640, h4b, hadd_m, hcf_pos, hcf_lt, _⟩ :=
    kickGeom_of_params hth hn hnU hU
  have hslot0 := seedSlotBounds_of_params (k := k) hth hn hnU hU hfit (idx := 0) (by decide)
  have hhpFits := BitPackedDoubleTabulation.fits_mkHashParams hslot0.hashEnv
  -- Discharge the 14 `QuotientParams` words from large-regime bit-width bounds.
  have hbase : Fits w (base + headerWords) := by fits
  have hstride : Fits w (seedSpace c w n_max) :=
    hfit.of_le ((Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans (Nat.le_add_left _ _))
  have hpow_lt {e : ℕ} (he : e < w) : Fits w (2 ^ e - 1) :=
    (Nat.sub_lt (Nat.two_pow_pos e) one_pos).trans (Nat.pow_lt_pow_right Nat.one_lt_two he)
  have hnat_lt {x : ℕ} (hx : x < w) : Fits w x := hx.trans Nat.lt_two_pow_self
  have hcap := cubbyCapBits_le_cubbyExp k n_max
  unfold SuccinctWhp.bWhp at hadd_m
  unfold cubbyExp at hadd_m hcap hcf_lt
  have hcf_fit : Fits w (max 1 (cubbiesPerFac n_max)) := by
    rw [max_eq_right hcf_pos]
    exact hcf_lt.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  refine encQEnv_fits hhpFits ?_
  rw [mkQEnv_qp]
  refine encQuotientParams_fits (a := mkQuotientParams c w k n_max base)
    hbase hstride ?_ ?_ ?_ ?_ ?_ ?_ hcf_fit ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [mkQuotientParams, SuccinctWhp.bWhp, cubbySize, cubbyExp, bChunk]
  · exact hnat_lt (by omega)
  · exact hpow_lt (by omega)
  · exact hnat_lt (by omega)
  · exact hpow_lt (by omega)
  · exact hnat_lt (by omega)
  · exact hpow_lt (by omega)
  · exact hnat_lt (by omega)
  · exact hnat_lt (by omega)
  · exact hnat_lt (by omega)
  · exact hpow_lt (by omega)
  · exact hpow_lt (by omega)

section WitnessHelpers

variable {w c U k n_max base : ℕ} {qenv : QEnv} {s : Memory.State}

/-- Large-regime geometry extracted from a `QuotientWitness`. -/
theorem QuotientWitness.geom (hw : QuotientWitness w c U k n_max base qenv s) :
    KickGeom U w n_max :=
  kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU

/-- Underlying `QuotientParams` equality from `QuotientWitness`. -/
theorem QuotientWitness.qp_eq (hw : QuotientWitness w c U k n_max base qenv s) :
    qenv.qp = mkQuotientParams c w k n_max base :=
  congrArg QEnv.qp hw.hqenv

/-- Facility bit-width projection from `QuotientWitness`. -/
theorem QuotientWitness.fBits_eq (hw : QuotientWitness w c U k n_max base qenv s) :
    qenv.qp.fBits = SuccinctWhp.bWhp n_max :=
  congrArg QuotientParams.fBits hw.qp_eq

/-- Half-block Feistel bit-width projection from `QuotientWitness`. -/
theorem QuotientWitness.threeEll_eq (hw : QuotientWitness w c U k n_max base qenv s) :
    qenv.qp.threeEll = 3 * Dynamic.logLogFactor n_max :=
  congrArg QuotientParams.threeEll hw.qp_eq

/-- Half-block Feistel bitmask equation from `QuotientWitness`. -/
theorem QuotientWitness.maskHalf_eq (hw : QuotientWitness w c U k n_max base qenv s) :
    qenv.qp.maskHalf = 2 ^ qenv.qp.threeEll - 1 := by
  rw [hw.qp_eq]
  rfl

/-- Intra-cubby bit-width projection from `QuotientWitness`. -/
theorem QuotientWitness.sixEll_eq (hw : QuotientWitness w c U k n_max base qenv s) :
    qenv.qp.sixEll = cubbyExp n_max :=
  congrArg QuotientParams.sixEll hw.qp_eq

/-- High prefix shift projection from `QuotientWitness`. -/
theorem QuotientWitness.shPfxHi_eq (hw : QuotientWitness w c U k n_max base qenv s) :
    qenv.qp.shPfxHi = SuccinctWhp.bWhp n_max + cubbyExp n_max + 1 :=
  congrArg QuotientParams.shPfxHi hw.qp_eq

/-- Positive cubbies-per-facility count simplifies to `cubbiesPerFac n_max`. -/
theorem QuotientWitness.cPerFac_eq (hw : QuotientWitness w c U k n_max base qenv s) :
    qenv.qp.cPerFac = cubbiesPerFac n_max := by
  rw [hw.qp_eq]
  exact max_eq_right hw.geom.hcf_pos

/-- Per-seed fit, multiplier bound, and `HashEnv` witness for any seed index `idx < 32`. -/
theorem QuotientWitness.seedSlot (hw : QuotientWitness w c U k n_max base qenv s)
    {idx : ℕ} (hidx : idx < 32) :
    SeedSlotWitness w qenv s idx := by
  have hslot := seedSlotBounds_of_params (k := k) hw.hth hw.hn hw.hnU hw.hU hw.hfit hidx
  rw [hw.hqenv]
  exact ⟨hslot.offFits, hslot.baseFits, by
    dsimp only [mkQEnv, BitPackedDoubleTabulation.hpMaskM_mk, mkQuotientParams]
    exact hw.halpha idx hidx, hslot.hashEnv⟩

/-- Any small constant `< 2 ^ 64` fits in a `w`-bit word under `QuotientWitness`. -/
theorem fits_of_lt_pow64 (hw : QuotientWitness w c U k n_max base qenv s) {x : ℕ}
    (hx : x < 2 ^ 64) : Fits w x :=
  hx.trans_le (Nat.pow_le_pow_right two_pos hw.geom.sixtyFour_le_w)

/-- Any value below `2 ^ e` with `e ≤ keyBits U` fits in `w` bits. -/
theorem fits_of_lt_keyBits (hw : QuotientWitness w c U k n_max base qenv s) {x e : ℕ}
    (hx : x < 2 ^ e) (he : e ≤ keyBits U) : Fits w x :=
  (hx.trans_le (Nat.pow_le_pow_right two_pos he)).trans_le
    (Nat.pow_le_pow_right two_pos hw.geom.ha_le_w)

/-- Any value below `2 ^ e` with `e ≤ keyBits U` satisfies the `hpMaskM` input bound. -/
theorem le_maskM_of_lt_keyBits (hw : QuotientWitness w c U k n_max base qenv s) {x e : ℕ}
    (hx : x < 2 ^ e) (he : e ≤ keyBits U) :
    x ≤ (BitPackedDoubleTabulation.hpMaskM qenv.hp <<< 1) + 1 := by
  have g := hw.geom
  have hx_a : x < 2 ^ keyBits U := hx.trans_le (Nat.pow_le_pow_right two_pos he)
  rw [hw.hqenv]
  dsimp only [mkQEnv]
  rw [maskM_shift_add_one_eq _ _ _ _ _ _ _ (SuccinctWhp.w0Whp_pos U), g.hmax_a]
  omega

/-- Recover `x < 2 ^ keyBits U` from the `hpMaskM` input bound. -/
theorem lt_keyBits_of_le_maskM (hw : QuotientWitness w c U k n_max base qenv s) {x : ℕ}
    (hx : x ≤ (BitPackedDoubleTabulation.hpMaskM qenv.hp <<< 1) + 1) :
    x < 2 ^ keyBits U := by
  have g := hw.geom
  rw [hw.hqenv] at hx
  dsimp only [mkQEnv] at hx
  rw [maskM_shift_add_one_eq _ _ _ _ _ _ _ (SuccinctWhp.w0Whp_pos U), g.hmax_a] at hx
  have := Nat.two_pow_pos (keyBits U)
  omega

/-- Discharge `BitPackedDoubleTabulation.EvalGenPre` for seed `idx < 32` and `salt < 5`. -/
theorem evalGenPre_of_witness (hw : QuotientWitness w c U k n_max base qenv s) {idx salt uVal : ℕ}
    (hidx : idx < 32) (hsalt : salt < 5)
    (hu : uVal ≤ (BitPackedDoubleTabulation.hpMaskM qenv.hp <<< 1) + 1) :
    BitPackedDoubleTabulation.EvalGenPre w
      (qenv.hp, ((qenv.qp.sBase0 + idx * qenv.qp.sStride, salt), uVal)) s := by
  have hslot := hw.seedSlot hidx
  refine ⟨hslot.hashEnv, hslot.alphaLe, ?_, hu⟩
  rw [hw.hqenv]
  dsimp only [mkQEnv, BitPackedDoubleTabulation.hpPowB_mk]
  have hb_ge := hw.geom.bChar_ge_16
  exact (by omega : salt < 2 ^ 3).trans_le (Nat.pow_le_pow_right two_pos (by omega))

end WitnessHelpers

section SeedEvaluation

/-- Memory charge of a single `BitPackedDoubleTabulation.evalGenProg` call under `mkQEnv`. -/
theorem memoryCost_evalGen_mkQEnv (c U w k n_max base : ℕ)
    (arg : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (BitPackedDoubleTabulation.evalGenProg ((mkQEnv c U w k n_max base).hp, arg)) s =
      singleEvalCost c :=
  BitPackedDoubleTabulation.memoryCost_evalGenProg _ s

/-- Any seed `idx < 32` lies within the memory frontier covering the active 32-seed window. -/
theorem seed_in_frontier {c w n_max base idx : ℕ} {s : Memory.State}
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier) (hidx : idx < 32) :
    seedBase c w n_max base idx + seedSpace c w n_max ≤ s.frontier := by
  unfold seedBase
  have hmul : (idx + 1) * seedSpace c w n_max ≤ 32 * seedSpace c w n_max :=
    Nat.mul_le_mul_right _ hidx
  linarith

/-- Bitwise masking a wider `evalSingleSeed` output to `k ≤ m` bits equals evaluating at `k`
bits. -/
theorem evalSingleSeed_and_mask {c U n_max : ℕ} {idx : Fin 32}
    {θ : KickSeedPrefix c U n_max 32} {salt xWord m k : ℕ} (hkm : k ≤ m) :
    evalSingleSeed c U n_max idx θ salt xWord m &&& (2 ^ k - 1) =
      evalSingleSeed c U n_max idx θ salt xWord k := by
  unfold evalSingleSeed
  rw [Nat.and_assoc, Nat.and_comm (2 ^ m - 1), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt ((Nat.sub_lt (Nat.two_pow_pos k) one_pos).trans_le
      (Nat.pow_le_pow_right two_pos hkm))]

private theorem evalGen_framedTriple_hp {w w₀ R c_tab d b_char M_out sBase salt xWord r cost : ℕ}
    {hp : BitPackedDoubleTabulation.HashParams} {s : Memory.State}
    (hhp : hp = BitPackedDoubleTabulation.mkHashParams w w₀ R c_tab d b_char M_out)
    (hw : 0 < w) (hs_lt : salt < 2 ^ b_char)
    (hfr : sBase + BitPackedDoubleTabulation.space w c_tab d b_char M_out ≤ s.frontier)
    (hres : (Memory.spec 0).clientResult s
      (BitPackedDoubleTabulation.evalGenProg (hp, ((sBase, salt), xWord))) = r)
    (hcost : 1 + 2 * d * (c_tab + 2) ≤ cost) :
    Memory.FramedTriple w s
      (BitPackedDoubleTabulation.evalGenProg (hp, ((sBase, salt), xWord)))
      cost ∅ fun r' t => r' = r ∧ t = s :=
  Memory.FramedTriple.of_readOnly
    (BitPackedDoubleTabulation.validHistory_evalGenProg hhp hw hs_lt hfr)
    (BitPackedDoubleTabulation.clientState_evalGenProg _ s)
    hres
    ((BitPackedDoubleTabulation.memoryCost_evalGenProg _ s).le.trans
      (by simpa only [hhp, BitPackedDoubleTabulation.hpD_mk,
        BitPackedDoubleTabulation.hpCTab_mk] using hcost))

/-- Read-only `Memory.FramedTriple` specification for a single seeded double-tabulation call
under `QuotientWitness` and `SeedPrefixRep`. -/
theorem evalGen_framedTriple {c U w k n_max base salt xWord : ℕ} {idx : Fin 32}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hsalt : salt < 2 ^ SuccinctWhp.bCharWhp n_max) (hx : xWord < 2 ^ keyBits U) :
    Memory.FramedTriple w s
      (BitPackedDoubleTabulation.evalGenProg
        (BitPackedDoubleTabulation.mkHashParams w (SuccinctWhp.w0Whp U) (redBitsKick c n_max)
          (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max),
          ((base + headerWords + idx.val * seedSpace c w n_max, salt), xWord)))
      (singleEvalCost c) ∅ fun r t =>
        r = evalSingleSeed c U n_max idx θ salt xWord (SuccinctWhp.bCharWhp n_max) ∧
        t = s := by
  -- Check key width and memory frontier for seed `idx`.
  have g := hw.geom
  have hx_w0 : xWord < 2 ^ SuccinctWhp.w0Whp U := by rwa [g.hmax_a]
  have hfr_idx : base + headerWords + idx.val * seedSpace c w n_max +
      BitPackedDoubleTabulation.space w (cTabKick c) (dTabKick c)
        (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max) ≤ s.frontier := by
    simpa only [seedBase, seedSpace] using seed_in_frontier hfr idx.isLt
  refine evalGen_framedTriple_hp rfl g.w_pos hsalt hfr_idx ?_ le_rfl
  -- Match the evaluated `BitPackedDoubleTabulation` output to `evalSingleSeed`.
  have hsp := (BitPackedDoubleTabulation.evalProg_spec (U := 2 ^ SuccinctWhp.w0Whp U)
    (R := redBitsKick c n_max) (SuccinctWhp.w0Whp_pos U) le_rfl (hrep idx)
    ⟨salt, hsalt⟩ ⟨xWord, hx_w0⟩).1
  dsimp only [BitPackedDoubleTabulation.evalProg, seedBase] at hsp
  rw [hsp]
  unfold evalSingleSeed
  have hsfin : (⟨salt % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
      Fin (2 ^ SuccinctWhp.bCharWhp n_max)) = ⟨salt, hsalt⟩ := Fin.ext (Nat.mod_eq_of_lt hsalt)
  have hxfin : (⟨xWord % 2 ^ SuccinctWhp.w0Whp U, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) = ⟨xWord, hx_w0⟩ := Fin.ext (Nat.mod_eq_of_lt hx_w0)
  rw [Nat.and_two_pow_sub_one_eq_mod, hsfin, hxfin]
  exact (Nat.mod_eq_of_lt (BitPackedDoubleTabulation.evalSalted _ _ _ _ _ _ _ _ _ _).isLt).symm

end SeedEvaluation

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
