/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.BallsToSlots.KickTree
public import CslibFrontier.DataStructure.Dictionary.KickTree.QuotientPerm
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SeedBundleProg
public import CslibFrontier.DataStructure.HashFamily.WordRAM.MultiLimbDoubleTabulation
public import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.WramOmega

/-!
# Pure Injective Key Quotienting for Large-Capacity `k`-Kick Trees

Intermediate building block toward the STOC 2022 `k`-kick tree dynamic dictionary tracked in
#5186 (not the full dictionary endpoint, and no Word-RAM `Memory.Prog` compilation is performed
here). This module defines deterministic injective, left-invertible
key quotienting (`encodeKey`, `decodeKey`) with modular cubby-index shifting and a 7-block
intra-cubby Naor–Reingold permutation over `KickSeedPrefix c U n_max 32`, supporting Sections 5.1
and 5.3 of [BenderFarachColtonKuszmaulKuszmaulLiu2022] (`arXiv:2111.00602v2`).

The hierarchical quotienting code (`Seed 0` 5-limb facility Feistel mask, `Seed 1` modular cubby
shift reducing a `SuccinctWhp.bCharWhp n_max`-bit hash modulo `C_f = max 1 (cubbiesPerFac n_max)`
alongside the 1-bit wrap flag `bWrap = uCub / C_f`, `Seed 2` pre-whitening mask, and `Seeds 3..23`
7-block 3-round Feistel intra-cubby Naor–Reingold permutation [NaorReingold1999] over Thorup double
tabulation [Thorup2013]) is an **original** formalization adaptation for seeded Word-RAM quotienting
across all key universes `U`. For every 32-seed prefix bundle `θ`, `encodeKey` is injective
(`encodeKey_injective`) and left-inverted by `decodeKey` (`decodeKey_encodeKey`);
`{ek | ek.Valid U n_max}` strictly contains its image because `cubbySize n_max < 2 *
cubbiesPerFac n_max` above `kickThreshold c`, while the intra-cubby stage `intraNREquiv` is a
permutation (`Equiv.Perm`) on `Fin (cubbySize n_max)`.

### Relation to `QuotientPerm` and `SmallUniversePerm`

`CslibFrontier/DataStructure/Dictionary/KickTree/QuotientPerm.lean` constructs the purely
mathematical universal key-quotienting bijection (`quotientPermEquiv`, `fullQuotientPermEquiv`,
`fullBucket`, `fullQuot`, `fullDecode`, `fullAux`) over `QuotientPermSeed` (combining Case A
2-round Feistel and Case B Arbitman–Naor–Segev sharded `nrRounds c` Naor–Reingold blocks built on
`DoubleTabTopSeed` and `ReducedLimbs`), returning a flat `(bucket, quotient)` pair. This module
reuses `bucketIndexBits` and `fullQuotBits` from
`CslibFrontier/DataStructure/Dictionary/KickTree/QuotientPerm.lean` and reuses the 3-round Feistel
Naor–Reingold block combinators (`NRBlockFuncs`, `nrHalfLow`, `nrHalfHigh`, `nrSplitEquiv`,
`nrPairBlock`, `nrComposedEquiv`) declared in
`CslibFrontier/DataStructure/Dictionary/KickTree/SmallUniversePerm.lean` (re-exported via
`RoundSeed` and `QuotientPerm`). Rather than using `QuotientPermSeed`'s two-case split and flat
`(bucket, quotient)` pair, it provides a unified hierarchical code (`encodeKey`, `decodeKey`) over
the bit-packed 32-seed bundle `KickSeedPrefix c U n_max 32` (`SeedBundleProg` /
`BitPackedDoubleTabulation` / `MultiLimbDoubleTabulation`) whose 5-field `EncodedKey` (`fac`,
`cLocal`, `bWrap`, `sPref`, `quot`) directly matches the large-regime facility/cubby/slot layout
ready for downstream Word-RAM compilation.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.cubbyExp`, `cubbySize`, `cubbiesPerFac`,
  `redBitsKick`, `bChunk`, `cubbyKickDepth`, `cubbyKickParams`, `cubbyCapBits`: large-regime cubby
  geometry, intra-cubby kick-tree parameters, and bit-widths.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.EncodedKey`, `EncodedKey.Valid`,
  `AuxKeyHashes`: 5-field quotiented key coordinates, range validity, and 4-field auxiliary hash
  bundle.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.evalSingleSeed`, `evalFacSeed`, `evalAuxKey`,
  `intraNRBlocks`, `intraNREquiv`, `encodeKey`, `decodeKey`, `cubbyKickHash`: pure injective,
  left-invertible key quotienting and auxiliary hash evaluation over `KickSeedPrefix c U n_max 32`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.numFac_mul_scale_pow12_eq`: facility-slot
  scale identity `numBucketsWhp n_max * (slabScale n_max) ^ 12 = 2 ^ Nat.log 2 n_max` above
  `kickThreshold c`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.valid_encodeKey`, `decodeKey_encodeKey`,
  `encodeKey_injective`: range validity, exact left-invertibility (`decodeKey (encodeKey u) = u`),
  and deterministic injectivity of `encodeKey` across every 32-seed prefix bundle `θ`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.max_iterLog_cubbySize_le_seven_mul`:
  large-regime iterated-log cubby bridge
  `max (Nat.iterLog (cubbyKickDepth k + 1) (cubbySize n_max)) 1 ≤`
  `7 * max (Nat.iterLog (k + 1) n_max) 1`.

## Interface lemmas

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.cubbySize_eq_slabScale_pow`,
  `log_ge_of_kickThreshold`, `log_ge_big_of_kickThreshold`, `numFac_mul_scale_pow12_le`,
  `slabScale_pow12_le_nMax`, `cubbiesPerFac_bounds`, `cubbiesPerFac_lt`, `quot_lt_fullQuotBits`,
  `evalFacSeed_lt`, `evalSingleSeed_eq_zero_of_bot`, `evalFacSeed_eq_zero_of_bot`,
  `intraNREquiv_eq_refl_of_bot`, `encodeKey_congr_seeds24`, `cubbyKickDepth_add_one_le`,
  `cubbyCapBits_le_cubbyExp`, `preferredSlot_cubbyKickHash`, `capHash_cubbyKickHash`:
  large-regime scale, threshold, cubby-count bounds, quotient bounds, `evalFacSeed` range bounds,
  zero-bottom-table evaluations, and intra-cubby kick-hash projections shared with downstream
  modules.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Sections 5.1 and 5.3).
* [M. Naor and O. Reingold, *On the Construction of Pseudorandom Permutations: Luby–Rackoff
  Revisited*][NaorReingold1999], *J. Cryptology* 12(1):29–66, 1999.
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation,
  and High Independence*][Thorup2013], FOCS 2013, pp. 90–99 (`arXiv:1311.3121`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelPerm
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.HashFamily.WordRAM

/-- Base-2 logarithm `6 * Dynamic.logLogFactor n_max` of the power-of-two cubby capacity. -/
@[expose] def cubbyExp (n_max : ℕ) : ℕ :=
  6 * Dynamic.logLogFactor n_max

attribute [local wram_arith] cubbyExp cTabKick qTabKick SuccinctWhp.cEff SuccinctWhp.qTabWhp

/-- Power-of-two primary slot count `2 ^ cubbyExp n_max = (slabScale n_max) ^ 6` per cubby. -/
@[expose] def cubbySize (n_max : ℕ) : ℕ :=
  2 ^ cubbyExp n_max

/-- Number of full `cubbySize n_max`-slot cubbies allocated per facility in Zone 1. -/
@[expose] def cubbiesPerFac (n_max : ℕ) : ℕ :=
  let F := SuccinctWhp.numBucketsWhp n_max
  let delta := n_max / (F * (8 * (slabScale n_max) ^ 2))
  (n_max / F - 4 * delta) / cubbySize n_max

/-- Stage-1 multiply-shift reduced bit-width `(8 * (max c 1 + 6) + 6) * ⌈log₂ (max n_max 4)⌉`. -/
@[expose] def redBitsKick (c n_max : ℕ) : ℕ :=
  (8 * (max c 1 + 6) + 6) * Nat.clog 2 (max n_max 4)

/-- Quotiented key coordinates `(fac, cLocal, bWrap, sPref, quot)` produced by
`encodeKey` for the large-capacity quotiented `k`-kick tree. -/
structure EncodedKey where
  /-- Facility index in `[0, SuccinctWhp.numBucketsWhp n_max)`. -/
  fac : ℕ
  /-- Intra-facility cubby index in `[0, cubbiesPerFac n_max)`. -/
  cLocal : ℕ
  /-- 1-bit wrap flag `uCub / cubbiesPerFac n_max ∈ {0, 1}`. -/
  bWrap : ℕ
  /-- Intra-cubby preferred primary slot in `[0, cubbySize n_max)`. -/
  sPref : ℕ
  /-- Stored quotient in `[0, 2 ^ fullQuotBits U n_max)`. -/
  quot : ℕ
  deriving DecidableEq

/-- Range validity of an `EncodedKey` at universe `U` and capacity `n_max`. -/
@[expose] def EncodedKey.Valid (U n_max : ℕ) (ek : EncodedKey) : Prop :=
  ek.fac < SuccinctWhp.numBucketsWhp n_max ∧
  ek.cLocal < cubbiesPerFac n_max ∧
  ek.bWrap < 2 ∧
  ek.sPref < cubbySize n_max ∧
  ek.quot < 2 ^ fullQuotBits U n_max

/-- Exponential identity `cubbySize n_max = (slabScale n_max) ^ 6`. -/
theorem cubbySize_eq_slabScale_pow (n_max : ℕ) :
    cubbySize n_max = (slabScale n_max) ^ 6 := by
  unfold cubbySize cubbyExp slabScale
  rw [← Nat.pow_mul, Nat.mul_comm]

/-- Above `kickThreshold c`, `⌊log₂ n_max⌋` is at least `26224640`. -/
theorem log_ge_of_kickThreshold {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    26224640 ≤ Nat.log 2 n_max :=
  (le_bMinKick c).trans (Nat.le_log_of_pow_le Nat.one_lt_two hth)

/-- Above `kickThreshold c`, `⌊log₂ n_max⌋` is at least `64000000000000000000`. -/
theorem log_ge_big_of_kickThreshold {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    64000000000000000000 ≤ Nat.log 2 n_max := by
  have hc : 496 ≤ cTabKick c := by wram_omega
  have hq : 250 ≤ qTabKick c := by wram_omega
  have := Nat.pow_le_pow_left
    (by nlinarith [Nat.pow_le_pow_left (by omega : 500 ≤ cTabKick c + 4) 2] :
      1000000000 ≤ 640 + 16 * (cTabKick c + 4) ^ 2 * qTabKick c) 2
  exact (show 64000000000000000000 ≤ bMinKick c by simp only [bMinKick_eq]; omega).trans
    (Nat.le_log_of_pow_le Nat.one_lt_two hth)

/-- Facility-slot scale identity
`numBucketsWhp n_max * (slabScale n_max) ^ 12 = 2 ^ Nat.log 2 n_max` in the large-capacity regime
`kickThreshold c ≤ n_max`. -/
theorem numFac_mul_scale_pow12_eq {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    SuccinctWhp.numBucketsWhp n_max * (slabScale n_max) ^ 12 = 2 ^ Nat.log 2 n_max := by
  have := bCharWhp_ge_mul_ell hth
  rw [SuccinctWhp.numBucketsWhp, slabScale, ← Nat.pow_mul, Nat.mul_comm _ 12, ← Nat.pow_add]
  congr 1
  wram_omega

/-- Above `kickThreshold c`, `SuccinctWhp.numBucketsWhp n_max * (slabScale n_max) ^ 12 ≤ n_max`. -/
theorem numFac_mul_scale_pow12_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    SuccinctWhp.numBucketsWhp n_max * (slabScale n_max) ^ 12 ≤ n_max :=
  (numFac_mul_scale_pow12_eq hth).le.trans
    (Nat.pow_log_le_self 2 (lt_of_lt_of_le (Nat.two_pow_pos _) hth).ne')

/-- Above `kickThreshold c`, `(slabScale n_max) ^ 12 ≤ n_max`. -/
theorem slabScale_pow12_le_nMax {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (slabScale n_max) ^ 12 ≤ n_max :=
  (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (numFac_mul_scale_pow12_le hth)

private theorem n_max_lt_two_mul_numFac_pow12 (n_max : ℕ) :
    n_max < 2 * SuccinctWhp.numBucketsWhp n_max * (slabScale n_max) ^ 12 := by
  refine (Nat.lt_pow_succ_log_self Nat.one_lt_two n_max).trans_le ?_
  rw [SuccinctWhp.numBucketsWhp, slabScale, ← Nat.pow_mul, Nat.mul_comm _ 12, mul_assoc,
    ← Nat.pow_add, ← Nat.pow_succ']
  exact Nat.pow_le_pow_right two_pos (Nat.add_le_add_right le_tsub_add 1)

/-- Above `kickThreshold c`, the per-facility Zone-1 cubby count `cubbiesPerFac n_max` satisfies
`(slabScale n_max) ^ 6 / 2 < cubbiesPerFac n_max`. -/
theorem cubbiesPerFac_bounds {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (slabScale n_max) ^ 6 / 2 < cubbiesPerFac n_max := by
  dsimp only [cubbiesPerFac]
  rw [cubbySize_eq_slabScale_pow]
  set F := SuccinctWhp.numBucketsWhp n_max
  set L := slabScale n_max
  have hL2 : 2 ≤ L := Nat.pow_le_pow_right two_pos (show 1 ≤ Dynamic.logLogFactor n_max by
    unfold Dynamic.logLogFactor
    nat_log)
  have hFL12 : L ^ 12 ≤ n_max / F :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
      (Nat.mul_comm _ _ ▸ numFac_mul_scale_pow12_le hth)
  have h4d : 4 * (n_max / (F * (8 * L ^ 2))) < L ^ 10 := by
    refine Nat.lt_of_mul_lt_mul_right (a := 2 * F * L ^ 2) ?_
    calc 4 * (n_max / (F * (8 * L ^ 2))) * (2 * F * L ^ 2)
        = F * (8 * L ^ 2) * (n_max / (F * (8 * L ^ 2))) := by ring
      _ ≤ n_max := Nat.mul_div_le _ _
      _ < 2 * F * L ^ 12 := n_max_lt_two_mul_numFac_pow12 n_max
      _ = L ^ 10 * (2 * F * L ^ 2) := by ring
  have hL4 : 4 * L ^ 4 ≤ L ^ 6 :=
    (Nat.mul_le_mul_right (L ^ 4) (by nlinarith : 4 ≤ L ^ 2)).trans_eq (by ring)
  have hstep : (L ^ 6 / 2 + 1) * L ^ 6 + L ^ 10 ≤ L ^ 12 := by
    have : 1 ≤ L ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith [pow_pos (by omega : 0 < L) 6, show L ^ 6 / 2 + 1 + L ^ 4 ≤ L ^ 6 by omega]
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by positivity)]
  omega

/-- The number of cubbies per facility is strictly less than `2 ^ (cubbyExp n_max + 1)`. -/
theorem cubbiesPerFac_lt (n_max : ℕ) : cubbiesPerFac n_max < 2 ^ (cubbyExp n_max + 1) := by
  rw [cubbiesPerFac]
  refine Nat.div_lt_of_lt_mul ((Nat.sub_le _ _).trans_lt
    ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr ?_))
  refine (n_max_lt_two_mul_numFac_pow12 n_max).trans_eq ?_
  rw [pow_succ' 2 (cubbyExp n_max), show 2 ^ cubbyExp n_max = slabScale n_max ^ 6 from
    cubbySize_eq_slabScale_pow n_max, cubbySize_eq_slabScale_pow, SuccinctWhp.numBucketsWhp]
  ring

/-- Pure evaluation of seed `idx : Fin 32` at `(salt, xWord)` masked to `sOut` bits. -/
@[expose] def evalSingleSeed (c U n_max : ℕ) (idx : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) (salt xWord sOut : ℕ) : ℕ :=
  let w₀ := SuccinctWhp.w0Whp U
  let b := SuccinctWhp.bCharWhp n_max
  let saltFin : Fin (2 ^ b) := ⟨salt % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩
  let xFin : Fin (2 ^ w₀) := ⟨xWord % 2 ^ w₀, Nat.mod_lt _ (Nat.two_pow_pos w₀)⟩
  (BitPackedDoubleTabulation.evalSalted (2 ^ w₀) w₀ (redBitsKick c n_max)
    (cTabKick c) (dTabKick c) b b (2 ^ b) (θ idx) (saltFin, xFin)).val &&& (2 ^ sOut - 1)

/-- Pure `5`-limb evaluation of `Seed 0` at `xWord` masked to `SuccinctWhp.bWhp n_max` bits. -/
@[expose] def evalFacSeed (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (xWord : ℕ) : ℕ :=
  let b := SuccinctWhp.bCharWhp n_max
  if hs : 5 ≤ 2 ^ b then
    let w₀ := SuccinctWhp.w0Whp U
    let xFin : Fin (2 ^ w₀) := ⟨xWord % 2 ^ w₀, Nat.mod_lt _ (Nat.two_pow_pos w₀)⟩
    (MultiLimbDoubleTabulation.evalMultiLimb (2 ^ w₀) w₀ (redBitsKick c n_max)
      (cTabKick c) (dTabKick c) b 0 5 (SuccinctWhp.bWhp n_max)
      (by simpa only [Nat.zero_add] using hs) (θ 0) xFin).val
  else 0

/-- Pure intra-cubby `NRBlockFuncs (cubbyExp n_max)` for block `r : Fin 7` at prefix `pfx`
(`fac ||| (cLocal <<< SuccinctWhp.bWhp n_max)`). -/
@[expose] def intraNRBlocks (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (pfx : ℕ) :
    Fin 7 → NRBlockFuncs (cubbyExp n_max) := fun r =>
  let h := 3 * Dynamic.logLogFactor n_max
  let sh := SuccinctWhp.bWhp n_max + cubbyExp n_max + 1
  have hlow : nrHalfLow (cubbyExp n_max) = 3 * Dynamic.logLogFactor n_max :=
    nrHalfLow_six_mul (Dynamic.logLogFactor n_max)
  have hhigh : nrHalfHigh (cubbyExp n_max) = 3 * Dynamic.logLogFactor n_max :=
    nrHalfHigh_six_mul (Dynamic.logLogFactor n_max)
  { f₀ := fun lo =>
      ⟨evalSingleSeed c U n_max ⟨3 + 3 * r.val, by omega⟩ θ 0 (pfx ||| (lo.val <<< sh)) h,
        by
          rw [hhigh]
          exact Nat.and_two_pow_sub_one_lt _ h⟩
    f₁ := fun hi =>
      ⟨evalSingleSeed c U n_max ⟨3 + 3 * r.val + 1, by omega⟩ θ 0 (pfx ||| (hi.val <<< sh)) h,
        by
          rw [hlow]
          exact Nat.and_two_pow_sub_one_lt _ h⟩
    f₂ := fun lo =>
      ⟨evalSingleSeed c U n_max ⟨3 + 3 * r.val + 2, by omega⟩ θ 0 (pfx ||| (lo.val <<< sh)) h,
        by
          rw [hhigh]
          exact Nat.and_two_pow_sub_one_lt _ h⟩ }

/-- Pure forward 7-block Naor–Reingold permutation on `Fin (cubbySize n_max)` at prefix `pfx`. -/
@[expose] def intraNREquiv (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (pfx : ℕ) :
    Equiv.Perm (Fin (cubbySize n_max)) :=
  nrComposedEquiv (cubbyExp n_max) 7 (intraNRBlocks c U n_max θ pfx)

/-- Pure forward injective key-quotienting encoder `u ↦ EncodedKey` for `u : Fin U`. -/
@[expose] def encodeKey (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    EncodedKey :=
  let fBits := SuccinctWhp.bWhp n_max
  let sixEll := cubbyExp n_max
  let K := cubbySize n_max
  let C_f := max 1 (cubbiesPerFac n_max)
  let uFac := u.val &&& (2 ^ fBits - 1)
  let uRest := u.val >>> fBits
  let uCub := uRest &&& (K - 1)
  let uRest2 := uRest >>> sixEll
  let uSlot := uRest2 &&& (K - 1)
  let quot := uRest2 >>> sixEll
  let fac := uFac ^^^ evalFacSeed c U n_max θ uRest
  let inCub := fac ||| (uSlot <<< fBits) ||| (quot <<< (fBits + sixEll))
  let rShift := (evalSingleSeed c U n_max 1 θ 0 inCub (SuccinctWhp.bCharWhp n_max)) % C_f
  let cLocal := (uCub + rShift) % C_f
  let bWrap := uCub / C_f
  let pfx := fac ||| (cLocal <<< fBits)
  let inPre := pfx ||| (bWrap <<< (fBits + sixEll + 1)) ||| (quot <<< (fBits + sixEll + 2))
  let maskPre := evalSingleSeed c U n_max 2 θ 0 inPre sixEll
  let s1 : Fin K := ⟨(uSlot ^^^ maskPre) % K, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let sPref := (intraNREquiv c U n_max θ pfx s1).val
  ⟨fac, cLocal, bWrap, sPref, quot⟩

/-- Pure left-inverse key-reconstruction map `EncodedKey ↦ ℕ` satisfying
`decodeKey c U n_max θ (encodeKey c U n_max θ u) = u.val`. -/
@[expose] def decodeKey (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (ek : EncodedKey) : ℕ :=
  let fBits := SuccinctWhp.bWhp n_max
  let sixEll := cubbyExp n_max
  let K := cubbySize n_max
  let C_f := max 1 (cubbiesPerFac n_max)
  let pfx := ek.fac ||| (ek.cLocal <<< fBits)
  let sPrefFin : Fin K := ⟨ek.sPref % K, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let s1 := ((intraNREquiv c U n_max θ pfx).symm sPrefFin).val
  let inPre := pfx ||| (ek.bWrap <<< (fBits + sixEll + 1)) ||| (ek.quot <<< (fBits + sixEll + 2))
  let maskPre := evalSingleSeed c U n_max 2 θ 0 inPre sixEll
  let uSlot := s1 ^^^ maskPre
  let inCub := ek.fac ||| (uSlot <<< fBits) ||| (ek.quot <<< (fBits + sixEll))
  let rShift := (evalSingleSeed c U n_max 1 θ 0 inCub (SuccinctWhp.bCharWhp n_max)) % C_f
  let uCub := (ek.bWrap * C_f + (ek.cLocal + C_f - rShift) % C_f) &&& (K - 1)
  let uRest := uCub ||| (uSlot <<< sixEll) ||| (ek.quot <<< (sixEll + sixEll))
  let uFac := ek.fac ^^^ evalFacSeed c U n_max θ uRest
  uFac ||| (uRest <<< fBits)

/-- The facility-stage hash `evalFacSeed` always produces a `SuccinctWhp.bWhp n_max`-bit value. -/
theorem evalFacSeed_lt (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (xWord : ℕ) :
    evalFacSeed c U n_max θ xWord < 2 ^ SuccinctWhp.bWhp n_max := by
  dsimp only [evalFacSeed]
  split_ifs
  · exact (MultiLimbDoubleTabulation.evalMultiLimb _ _ _ _ _ _ 0 5 _ _ _ _).isLt
  · exact Nat.two_pow_pos _

/-- `evalSingleSeed` vanishes whenever the selected seed's bottom table is identically zero. -/
theorem evalSingleSeed_eq_zero_of_bot {c U n_max : ℕ} {idx : Fin 32}
    {θ : KickSeedPrefix c U n_max 32} (hbot : (θ idx).bot = 0) (salt xWord sOut : ℕ) :
    evalSingleSeed c U n_max idx θ salt xWord sOut = 0 := by
  simp [evalSingleSeed, BitPackedDoubleTabulation.evalSalted, hbot,
    Cslib.Probability.simpleTabEval_zero]

/-- `evalFacSeed` vanishes whenever seed `0`'s bottom table is identically zero. -/
theorem evalFacSeed_eq_zero_of_bot {c U n_max : ℕ} {θ : KickSeedPrefix c U n_max 32}
    (hbot : (θ 0).bot = 0) (xWord : ℕ) :
    evalFacSeed c U n_max θ xWord = 0 := by
  dsimp only [evalFacSeed]
  split_ifs with hs
  · have hb : 0 < SuccinctWhp.bCharWhp n_max := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hs
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.zero_testBit]
    by_cases hk : k < SuccinctWhp.bWhp n_max
    · rw [MultiLimbDoubleTabulation.testBit_evalMultiLimb hb _ _ hk]
      split_ifs
      · simp [BitPackedDoubleTabulation.evalSalted, hbot, Cslib.Probability.simpleTabEval_zero]
      · rfl
    · exact Nat.testBit_lt_two_pow
        ((Fin.isLt _).trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp hk)))
  · rfl

/-- `intraNREquiv` equals `Equiv.refl` whenever the bottom tables of seeds `3 .. 23` are
identically zero. -/
theorem intraNREquiv_eq_refl_of_bot {c U n_max : ℕ} {θ : KickSeedPrefix c U n_max 32}
    (hbot : ∀ idx : Fin 32, 3 ≤ idx.val → idx.val < 24 → (θ idx).bot = 0) (pfx : ℕ) :
    intraNREquiv c U n_max θ pfx = Equiv.refl (Fin (cubbySize n_max)) :=
  nrComposedEquiv_zero_blocks (cubbyExp n_max) 7 (intraNRBlocks c U n_max θ pfx)
    (fun r _ => Fin.ext (evalSingleSeed_eq_zero_of_bot
      (hbot ⟨3 + 3 * r.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)) _ _ _))
    (fun r _ => Fin.ext (evalSingleSeed_eq_zero_of_bot
      (hbot ⟨3 + 3 * r.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)) _ _ _))
    (fun r _ => Fin.ext (evalSingleSeed_eq_zero_of_bot
      (hbot ⟨3 + 3 * r.val + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)) _ _ _))

/-- `encodeKey` depends only on seed coordinates `0 .. 23`. -/
theorem encodeKey_congr_seeds24 {c U n_max : ℕ}
    (θ₁ θ₂ : KickSeedPrefix c U n_max 32)
    (h24 : ∀ idx : Fin 32, idx.val < 24 → θ₁ idx = θ₂ idx) (u : Fin U) :
    encodeKey c U n_max θ₁ u = encodeKey c U n_max θ₂ u := by
  have hnr (pfx : ℕ) : intraNREquiv c U n_max θ₁ pfx = intraNREquiv c U n_max θ₂ pfx :=
    congrArg (nrComposedEquiv _ 7) <| funext fun r => by
      simp only [intraNRBlocks, evalSingleSeed,
        h24 ⟨3 + 3 * r.val, by omega⟩ (by dsimp; omega),
        h24 ⟨3 + 3 * r.val + 1, by omega⟩ (by dsimp; omega),
        h24 ⟨3 + 3 * r.val + 2, by omega⟩ (by dsimp; omega)]
  simp only [encodeKey, evalFacSeed, evalSingleSeed, h24 0 (by decide), h24 1 (by decide),
    h24 2 (by decide), hnr]

/-- Right-shifting a `keyBits U`-bounded word by `bWhp n_max + 2 * cubbyExp n_max` yields a
quotient strictly below `2 ^ fullQuotBits U n_max`. -/
theorem quot_lt_fullQuotBits {c U n_max uVal : ℕ} (hth : kickThreshold c ≤ n_max)
    (hu : uVal < 2 ^ keyBits U) :
    ((uVal >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max <
      2 ^ fullQuotBits U n_max := by
  have := bCharWhp_ge_mul_ell hth
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  exact Nat.div_lt_of_lt_mul <|
    (hu.trans_le (Nat.pow_le_pow_right two_pos (by wram_omega))).trans_eq (Nat.pow_add 2 _ _)

/-- Every `encodeKey c U n_max θ u` satisfies `EncodedKey.Valid U n_max` whenever
`kickThreshold c ≤ n_max`. -/
theorem valid_encodeKey {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    (encodeKey c U n_max θ u).Valid U n_max := by
  have hcf_lo := cubbiesPerFac_bounds hth
  have hmax : max 1 (cubbiesPerFac n_max) = cubbiesPerFac n_max := max_eq_right (by omega)
  refine ⟨Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _) (evalFacSeed_lt c U n_max θ _),
    by simpa only [encodeKey, hmax] using Nat.mod_lt _ (by omega),
    ?_, (intraNREquiv c U n_max θ _ _).isLt,
    quot_lt_fullQuotBits hth (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U))⟩
  simp only [encodeKey, hmax]
  refine Nat.div_lt_of_lt_mul ((Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max)).trans_le ?_)
  rw [← cubbySize, cubbySize_eq_slabScale_pow]
  omega

/-- Exact deterministic left-invertibility of `encodeKey` on every 32-seed prefix bundle `θ`:
`decodeKey c U n_max θ (encodeKey c U n_max θ u) = u.val` for all `u : Fin U`. -/
theorem decodeKey_encodeKey (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    decodeKey c U n_max θ (encodeKey c U n_max θ u) = u.val := by
  unfold encodeKey
  extract_lets fBits sixEll K C_f uFac uRest uCub uRest2 uSlot quot fac inCub rShift cLocal bWrap
    pfx inPre maskPre s1 sPref
  unfold decodeKey
  extract_lets _ sPrefFin _ _ _ uSlot' inCub' rShift' uCub' uRest' uFac'
  have huSlot : uSlot' = uSlot := by
    rw [show uSlot' = ((intraNREquiv c U n_max θ pfx).symm sPrefFin).val ^^^ maskPre from rfl,
      Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _)) (a := sPrefFin)
        (b := intraNREquiv c U n_max θ pfx s1),
      Equiv.symm_apply_apply, show s1.val = (uSlot ^^^ maskPre) % K from rfl,
      Nat.mod_eq_of_lt (show uSlot ^^^ maskPre < K from
        Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ sixEll)
          (Nat.and_two_pow_sub_one_lt _ sixEll)),
      Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have huCub : uCub' = uCub := by
    have hr : rShift' = rShift := by simp only [rShift', rShift, inCub', inCub, huSlot]
    have hlt : rShift < C_f := Nat.mod_lt _ (by omega)
    rw [show uCub' = (bWrap * C_f + (cLocal + C_f - rShift') % C_f) &&& (K - 1) from rfl, hr,
      show cLocal + C_f - rShift = (uCub + rShift) % C_f + (C_f - rShift) by omega,
      Nat.mod_add_mod, show uCub + rShift + (C_f - rShift) = uCub + C_f by omega,
      Nat.add_mod_right, show bWrap * C_f + uCub % C_f = uCub by rw [Nat.mul_comm, Nat.div_add_mod]]
    simp only [uCub, Nat.and_assoc, Nat.and_self]
  have huRest : uRest' = uRest := by
    simp only [uRest', huCub, huSlot, uCub, uSlot, quot, uRest2, K, cubbySize, sixEll, Nat.or_assoc,
      Nat.shiftLeft_add, ← Nat.shiftLeft_or_distrib,
      Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft]
  simp only [uFac', huRest, fac, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, uFac, uRest,
    Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft]

/-- `encodeKey c U n_max θ` is deterministically injective on `Fin U` for every seed `θ`. -/
theorem encodeKey_injective (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) :
    Function.Injective (encodeKey c U n_max θ) := fun u₁ u₂ heq =>
  Fin.ext (by rw [← decodeKey_encodeKey c U n_max θ u₁, ← decodeKey_encodeKey c U n_max θ u₂, heq])

/-- Four-Russians router mini-slab and tag bit-width `max 8 (⌊log₂ n_max⌋ / 64) / 4`. -/
@[expose] def bChunk (n_max : ℕ) : ℕ :=
  max 8 (Nat.log 2 n_max / 64) / 4

/-- Intra-cubby kick-tree depth parameter `k - 1`. -/
@[expose] def cubbyKickDepth (k : ℕ) : ℕ := k - 1

attribute [local wram_arith] cubbyKickDepth

/-- Depth-step bound `cubbyKickDepth k + 1 ≤ k + 1`. -/
theorem cubbyKickDepth_add_one_le (k : ℕ) : cubbyKickDepth k + 1 ≤ k + 1 := by wram_omega

/-- Intra-cubby `BallsToSlots.KickTree.standardParams` instance at capacity `n_max` and `k`. -/
@[expose] def cubbyKickParams (k n_max : ℕ) : BallsToSlots.KickTree.Params :=
  BallsToSlots.KickTree.standardParams (cubbyExp n_max) (cubbyKickDepth k)

/-- Bit-width `capBits` of the intra-cubby depth-cap hash at kick depth `k - 1`. -/
@[expose] def cubbyCapBits (k n_max : ℕ) : ℕ :=
  (BallsToSlots.KickTree.standardParams (cubbyExp n_max) (k - 1)).capBits

/-- Upper bound `cubbyCapBits k n_max ≤ 2 * cubbyExp n_max`. -/
theorem cubbyCapBits_le_cubbyExp (k n_max : ℕ) :
    cubbyCapBits k n_max ≤ 2 * cubbyExp n_max := by
  dsimp only [cubbyCapBits, BallsToSlots.KickTree.standardParams]
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.mul_le_mul_left 2 <| by
      simpa [Nat.log_pow Nat.one_lt_two] using
        Nat.iterLog_anti_left (2 ^ cubbyExp n_max) (by decide : 1 ≤ 2)

/-- Auxiliary per-key hash values `(capHash, auxSub, bTag, z2Hash)` evaluated from `Seed 24`
at salts `0 .. 3`. -/
structure AuxKeyHashes where
  /-- Kick-tree depth-cap hash in `[0, 2 ^ cubbyCapBits k n_max)`. -/
  capHash : ℕ
  /-- Intra-cubby query-router sub-bucket index in `[0, cubbySize n_max)`. -/
  auxSub : ℕ
  /-- Four-Russians router mini-slab tag in `[0, 2 ^ bChunk n_max)`. -/
  bTag : ℕ
  /-- Shared Zone-2 backyard directory hash in `[0, 2 ^ SuccinctWhp.bCharWhp n_max)`. -/
  z2Hash : ℕ
  deriving DecidableEq

/-- Pure auxiliary hash evaluation `u ↦ AuxKeyHashes` from `Seed 24` at salts `0 .. 3`. -/
@[expose] def evalAuxKey (c U k n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    AuxKeyHashes :=
  { capHash := evalSingleSeed c U n_max 24 θ 0 u.val (cubbyCapBits k n_max)
    auxSub := evalSingleSeed c U n_max 24 θ 1 u.val (cubbyExp n_max)
    bTag := evalSingleSeed c U n_max 24 θ 2 u.val (bChunk n_max)
    z2Hash := evalSingleSeed c U n_max 24 θ 3 u.val (SuccinctWhp.bCharWhp n_max) }

/-- Per-key intra-cubby `(sPref, capHash)` hash for `cubbyKickParams k n_max`. -/
@[expose] def cubbyKickHash (c U k n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    Fin (2 ^ (cubbyKickParams k n_max).hashBits) :=
  (cubbyKickParams k n_max).hashEquiv.symm
    (⟨(encodeKey c U n_max θ u).sPref % cubbySize n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
     ⟨(evalAuxKey c U k n_max θ u).capHash,
      Nat.and_two_pow_sub_one_lt _ (cubbyCapBits k n_max)⟩)

/-- Projection of `cubbyKickHash` onto `preferredSlot`. -/
@[simp] theorem preferredSlot_cubbyKickHash (c U k n_max : ℕ)
    (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    (cubbyKickParams k n_max).preferredSlot (cubbyKickHash c U k n_max θ u) =
      ⟨(encodeKey c U n_max θ u).sPref % cubbySize n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
  unfold cubbyKickHash BallsToSlots.KickTree.Params.preferredSlot
  simp only [Equiv.apply_symm_apply]

/-- Projection of `cubbyKickHash` onto `capHash`. -/
@[simp] theorem capHash_cubbyKickHash (c U k n_max : ℕ)
    (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    (cubbyKickParams k n_max).capHash (cubbyKickHash c U k n_max θ u) =
      ⟨(evalAuxKey c U k n_max θ u).capHash,
       Nat.and_two_pow_sub_one_lt _ (cubbyCapBits k n_max)⟩ := by
  unfold cubbyKickHash BallsToSlots.KickTree.Params.capHash
  simp only [Equiv.apply_symm_apply]

/-- Large-regime iterated-log cubby bridge:
`max (Nat.iterLog (cubbyKickDepth k + 1) (cubbySize n_max)) 1 ≤`
`7 * max (Nat.iterLog (k + 1) n_max) 1`. -/
theorem max_iterLog_cubbySize_le_seven_mul {c n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (k : ℕ) :
    max (Nat.iterLog (cubbyKickDepth k + 1) (cubbySize n_max)) 1 ≤
      7 * max (Nat.iterLog (k + 1) n_max) 1 := by
  have hexp : Nat.iterLog 1 (cubbySize n_max) = cubbyExp n_max := by
    simp [cubbySize, Nat.log_pow Nat.one_lt_two]
  have hm := log_ge_of_kickThreshold hth
  have h12 : 12 ≤ Nat.log 2 (Nat.log 2 n_max) := by nat_log
  have hce7 : cubbyExp n_max ≤ 7 * Nat.iterLog 2 n_max := by
    have : Dynamic.logLogFactor n_max ≤ Nat.log 2 (Nat.log 2 n_max) + 2 := by
      unfold Dynamic.logLogFactor
      rw [max_eq_left (by nat_log : 4 ≤ n_max)]
      nat_log
    change _ ≤ 7 * Nat.log 2 (Nat.log 2 n_max)
    wram_omega
  by_cases hk : k ≤ 1
  · have h1 : cubbyKickDepth k + 1 = 1 := by wram_omega
    have := Nat.iterLog_anti_left n_max (show k + 1 ≤ 2 by omega)
    rw [h1, hexp]
    omega
  · obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    have hr : Nat.iterLog (r + 2) (cubbySize n_max) ≤ Nat.iterLog (r + 3) n_max + 4 := by
      induction r with
      | zero =>
        rw [Nat.iterLog_succ, hexp, Nat.iterLog_succ]
        nat_log
      | succ r ih =>
        rw [Nat.iterLog_succ (r + 2), Nat.iterLog_succ (r + 3)]
        nat_log
    change max (Nat.iterLog (r + 2) (cubbySize n_max)) 1 ≤ 7 * max (Nat.iterLog (r + 3) n_max) 1
    omega

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
