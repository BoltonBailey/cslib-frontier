/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpParams
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SmallRegime
public import CslibFrontier.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Capacity Threshold, Hash-Budget Parameters, and Unified Space Accounting for `k`-Kick Trees

This module defines the capacity threshold `kickThreshold`, double-tabulation seed-budget
parameters (`cTabKick`, `qTabKick`, `dTabKick`, `numHashSeeds`), large-regime `KickTreeParams`
configuration (`largeParams`), two-regime dispatch (`activeParams`), Thorup's `k`-uniqueness
threshold bound (`two_mul_doubleTabCodeBound_kick_le`), and unified word-space accounting
(`mul_seedSpace_le`, `totalSpace_largeParams_le_kickTreeWords`,
`totalSpace_activeParams_le_kickTreeWords`) for the Word-RAM `k`-kick tree dynamic dictionary
toward Sections 2.4, 3.1, and 5.1 (printed pp. 7-12, 27-30 / PDF pp. 8-13, 28-31) of Bender,
Farach-Colton, J. Kuszmaul, W. Kuszmaul, and Liu ([BenderFarachColtonKuszmaulKuszmaulLiu2022],
`arXiv:2111.00602v2`) and [Thorup2013].

The two-regime `KickTreeParams` dispatch and explicit bit-packed multi-seed header budgeting in
this file are **original** formalization adaptations for seeded Word-RAM execution across all
word widths `w` and key universes `U`:

* Below `kickThreshold c = 2 ^ bMinKick c`, `activeParams` selects `smallParams`
  (`quotiented = false`).
* At or above `kickThreshold c ≤ n_max`, `activeParams` selects `largeParams c U V w k n_max`
  (`quotiented = true`, reserving `headerWords + hashTotalWords c w n_max + auxTotalWords w n_max`
  header words and `metaMult * n_max` sparse metadata entries).
* `totalSpace_largeParams_le_kickTreeWords` achieves the `c`-independent multiplicative
  iterated-log factor `metaMult + 8 + numAuxRegions` in the large regime, whereas the unified
  two-regime bound `totalSpace_activeParams_le_kickTreeWords` uses the small regime's
  `spaceFactor c = bMinKick c + 7` (`Θ(c⁶)`).

### Relation to `SuccinctWhpParams` and `KickTree/RoundSeed`, and provisional scope

* `CslibFrontier/DataStructure/Dictionary/SuccinctWhpParams.lean` defines threshold and space
  parameters for the SOSA 2024 partition hash table targeting `Dynamic.succinctWords`
  (`OPT + O(n_max * logLogFactor n_max)` bits, expressed in `w`-bit words) with two fixed
  asymmetric `BitPackedDoubleTabulation` seeds (`bWhp` and `fpBitsWhp`), 32 header words, SWAR
  B+-tree slices, and two `BufTrie`s.
  `CslibFrontier/DataStructure/Dictionary/WordRAM/KickTree/Params.lean` reuses
  `SuccinctWhp.cEff`, `SuccinctWhp.cTabWhp`, `SuccinctWhp.qTabWhp`, `SuccinctWhp.bCharWhp`, and
  `SuccinctWhp.mul_logLogFactor_le_bCharWhp` directly while configuring
  `CslibFrontier/DataStructure/Dictionary/WordRAM/KickTree/Layout.lean`'s `KickTreeParams` record
  (`totalSpace_le_kickTreeWords`, `kickTreeWords` with `Nat.iterLog (k + 1) n_max` overhead for
  arbitrary `k : ℕ`) and reusing `smallParams`.
  The hash parameters evaluate the `SuccinctWhp` tabulation family at the amplified internal
  exponent `8 * (SuccinctWhp.cEff c + 6)` (`≥ 56`) to serve the Stage A5 `k`-kick double-tabulation
  threshold (`two_mul_doubleTabCodeBound_kick_le`) and concentration union bounds:
  `cTabKick c = SuccinctWhp.cTabWhp (8 * (SuccinctWhp.cEff c + 6) + 1)` adds `+ 1` over
  `qTabKick c = SuccinctWhp.qTabWhp (8 * (SuccinctWhp.cEff c + 6))` for `8 * bCharWhp n_max` extra
  reduced-key bits against multi-seed Stage-1 collisions, while `bMinKick c` scales via
  `640 + 16 * (cTabKick c + 4) ^ 2 * qTabKick c` (vs `SuccinctWhp`'s
  `320 + 16 * (cTabWhp c + 1) ^ 2 * qTabWhp c`) to cover up to `cTabKick c + 4` routing/salt
  characters in `two_mul_doubleTabCodeBound_kick_le` and a 4× margin for `⌊log₂ n_max⌋ / 64`
  Four-Russians slabs. Above `kickThreshold c`, `mul_seedSpace_le` shows that the resulting
  `numHashSeeds c` tables still fit in `n_max / w + 7 * k` words for every `k ≤ numHashSeeds c`.
* `CslibFrontier/DataStructure/Dictionary/KickTree/RoundSeed.lean` (`quotientPermChars`,
  `quotientPermRep`, `quotientPermInter`, `nrRounds`, `quotientPermCharBits`,
  `quotientPermThreshold`) sizes an abstract single-table `QuotientPerm` bijection at exponent `c`
  with `quotientPermCharBits n = max 1 (Nat.log 2 n / 4)` and unsalted intermediate tuple length
  `2 * quotientPermRep c * quotientPermChars c`. Here we instead parameterize `numHashSeeds c`
  independent salted `BitPackedDoubleTabulation` instances (`cTabKick c + 1` top characters,
  output width `SuccinctWhp.bCharWhp n_max`) whose combined Stage-2 `T₁` and `T₂` lookup-table
  payload bits fit in `n_max` bits above `kickThreshold c`; each full instance additionally stores
  a `w`-bit Stage-1 multiplier `α` and up to `6` words of `BitPackedArray` alignment padding, so
  any `k ≤ numHashSeeds c` instances satisfy `k * seedSpace c w n_max ≤ n_max / w + 7 * k`
  (`mul_seedSpace_le`).
* **Provisional constants tracked under #5186**: while `two_mul_doubleTabCodeBound_kick_le` proves
  Thorup's `k`-uniqueness threshold for `(cTabKick c + 4, 2 * qTabKick c * (cTabKick c + 4),
  qTabKick c)` (covering `(cTabKick c + 1, dTabKick c, qTabKick c)` and up to `3` extra
  routing/salt characters by monotonicity) here, the full `k`-kick concentration union bound,
  seed-count sufficiency (`numHashSeeds`), and Stage A4 layout sufficiency of the fixed
  reservations (`headerWords = 64`, `numAuxRegions = 32`, `metaMult = 65536`) are not proved in
  this module and remain tracked under `#5186`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.cTabKick`, `qTabKick`, `dTabKick`,
  `numHashSeeds`, `bMinKick`, `kickThreshold`: `c`-only tabulation, seed-count, and
  capacity-threshold parameters.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.headerWords`, `seedSpace`, `hashTotalWords`,
  `numAuxRegions`, `auxTotalWords`, `metaMult`, `largeParams`, `activeParams`, `spaceFactor`,
  `spaceConst`: layout configurations and word-space constants.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.two_mul_doubleTabCodeBound_kick_le`: Thorup's
  `k`-uniqueness threshold `2 * doubleTabCodeBound (cTabKick c + 4)
  (2 * qTabKick c * (cTabKick c + 4)) (qTabKick c) ((FeistelQuotient.slabScale n_max) ^ 28) ≤
  2 ^ SuccinctWhp.bCharWhp n_max` above `kickThreshold c`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.mul_seedSpace_le`: word-space bound
  `k * seedSpace c w n_max ≤ n_max / w + 7 * k` for any `k ≤ numHashSeeds c` above
  `kickThreshold c`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.totalSpace_largeParams_le_kickTreeWords`,
  `Cslib.DataStructure.Dictionary.WordRAM.KickTree.totalSpace_activeParams_le_kickTreeWords`:
  large-regime (`c`-independent factor `metaMult + 8 + numAuxRegions`) and unified two-regime
  (`spaceFactor c = bMinKick c + 7`) `kickTreeWords` space bounds.

## Interface lemmas

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.sixtyFour_le_numHashSeeds`: lower bound
  `64 ≤ numHashSeeds c` ensuring both active and backup 32-seed windows fit in the seed array.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.bMinKick_eq`,
  `Cslib.DataStructure.Dictionary.WordRAM.KickTree.le_bMinKick`: characteristic unfolding equation
  and lower bound `26224640 ≤ bMinKick c` for the non-exposed threshold exponent `bMinKick`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.bCharWhp_ge_mul_ell`: large-regime margin
  `640 * Dynamic.logLogFactor n_max ≤ SuccinctWhp.bCharWhp n_max`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.hashTotalBits_le_nMax`: combined payload bit
  count of all `numHashSeeds c` double-tabulation seeds is at most `n_max` above `kickThreshold c`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`).
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation,
  and High Independence*][Thorup2013]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability

attribute [local wram_arith] SuccinctWhp.qTabWhp SuccinctWhp.cEff

/-- Number of base-`2 ^ SuccinctWhp.bCharWhp` reduced-key characters
`SuccinctWhp.cTabWhp (8 * (SuccinctWhp.cEff c + 6) + 1) = 8 * (8 * (max c 1 + 6) + 6)` (`≥ 496`).
The `+ 1` offset over `qTabKick`'s exponent `8 * (cEff c + 6)` supplies `8 * bCharWhp n_max` extra
Stage-1 reduced-key bits to absorb multi-seed collision union bounds in Stage A5 (`#5186`). -/
@[local wram_arith, expose] def cTabKick (c : ℕ) : ℕ :=
  SuccinctWhp.cTabWhp (8 * (SuccinctWhp.cEff c + 6) + 1)

/-- Double-tabulation expansion parameter
`SuccinctWhp.qTabWhp (8 * (SuccinctWhp.cEff c + 6)) = 4 * (8 * (max c 1 + 6) + 6) + 2` (`≥ 250`),
chosen for Thorup's `k`-uniqueness failure rate at the amplified exponent `8 * (cEff c + 6)` in
Stage A5 (`#5186`). -/
@[local wram_arith, expose] def qTabKick (c : ℕ) : ℕ :=
  SuccinctWhp.qTabWhp (8 * (SuccinctWhp.cEff c + 6))

/-- Double-tabulation intermediate tuple length `2 * qTabKick c * (cTabKick c + 1)`, matching the
`d = 2 * q * (c_tab + 1)` hypothesis of `BitPackedDoubleTabulation.toOuterMeasure_not_goodTop_le`.
-/
@[expose] def dTabKick (c : ℕ) : ℕ :=
  2 * qTabKick c * (cTabKick c + 1)

/-- Provisional total number `3 * (18 * (8 * (SuccinctWhp.cEff c + 6) + 4)) + 4` (`≥ 64`) of
independent `BitPackedDoubleTabulation` seed slots, sizing `18 * (8 * (cEff c + 6) + 4)` 3-round
Feistel Naor–Reingold blocks plus `4` base hashes (`Seeds 0..31` active window, `Seeds 32..63`
rehash backup window, and `Seeds 64..` ultra-wide fallback snapshot scratch); sufficiency for the
planned Stage A4–A5 dictionary is tracked under `#5186`. -/
@[local wram_arith, expose] def numHashSeeds (c : ℕ) : ℕ :=
  3 * (18 * (8 * (SuccinctWhp.cEff c + 6) + 4)) + 4

/-- Every parameter index `c` reserves at least `64` independent hash seed slots. -/
theorem sixtyFour_le_numHashSeeds (c : ℕ) : 64 ≤ numHashSeeds c := by wram_omega

@[local wram_arith] private def codeExpKick (c : ℕ) : ℕ :=
  640 + 16 * (cTabKick c + 4) ^ 2 * qTabKick c

/-- Minimum `⌊log₂ n_max⌋` capacity-threshold exponent `64 * A ^ 2 + 16 * A` (`Θ(c⁶)`), where
`A = 640 + 16 * (cTabKick c + 4) ^ 2 * qTabKick c`. Compared to `SuccinctWhp.codeExpWhp`
(`320 + 16 * (cTabWhp c + 1) ^ 2 * qTabWhp c`), `(cTabKick c + 4) ^ 2` covers up to `3` extra
routing/salt characters in `two_mul_doubleTabCodeBound_kick_le`, and `640` reserves a 4× margin
for `⌊log₂ n_max⌋ / 64` Four-Russians slabs in Stage A4 (`#5186`). Kept non-exposed so kernel
reduction never unrolls `2 ^ bMinKick c`. -/
@[local wram_arith] def bMinKick (c : ℕ) : ℕ :=
  64 * (codeExpKick c) ^ 2 + 16 * codeExpKick c

/-- Explicit unfolding equation for `bMinKick c` in terms of `cTabKick c` and `qTabKick c`. -/
theorem bMinKick_eq (c : ℕ) :
    bMinKick c =
      64 * (640 + 16 * (cTabKick c + 4) ^ 2 * qTabKick c) ^ 2 +
        16 * (640 + 16 * (cTabKick c + 4) ^ 2 * qTabKick c) := by
  rfl

/-- Minimum log-capacity threshold `bMinKick c` is at least `26224640`. -/
theorem le_bMinKick (c : ℕ) : 26224640 ≤ bMinKick c := by
  have hsq : 640 ^ 2 ≤ codeExpKick c ^ 2 := Nat.pow_le_pow_left (by wram_omega) 2
  wram_omega

/-- Capacity threshold `2 ^ bMinKick c` separating `smallParams` (`n_max < kickThreshold c`) from
`largeParams` (`kickThreshold c ≤ n_max`). -/
@[expose] def kickThreshold (c : ℕ) : ℕ :=
  2 ^ bMinKick c

/-- Provisional fixed scalar header word count `[base, base + 64)` in `largeParams`, reserved for
mode, epoch, rehash-state, and allocator control words in Stage A4 (`#5186`; sufficiency is not
proved in this module). -/
@[local wram_arith, expose] def headerWords : ℕ := 64

/-- Word footprint of a single `BitPackedDoubleTabulation` instance with uniform output width
`SuccinctWhp.bCharWhp n_max`. -/
@[expose] def seedSpace (c w n_max : ℕ) : ℕ :=
  BitPackedDoubleTabulation.space w (cTabKick c) (dTabKick c)
    (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)

/-- Total word footprint `numHashSeeds c * seedSpace c w n_max` of all independent hash seeds in
`[base + headerWords, base + headerWords + hashTotalWords c w n_max)`. -/
@[expose] def hashTotalWords (c w n_max : ℕ) : ℕ :=
  numHashSeeds c * seedSpace c w n_max

/-- Provisional count `32` of word-aligned `n_max`-bit auxiliary metadata regions reserved in
`largeParams` for Four-Russians lookup tables, per-slot 2-bit `g_delta` tags, cubby headers,
Zone-2 directory tables, and Elias–Fano fallback bitmaps in Stage A4 (`#5186`; sufficiency is not
proved in this module). -/
@[local wram_arith, expose] def numAuxRegions : ℕ := 32

/-- Total word footprint `numAuxRegions * (n_max / w + 4)` of auxiliary metadata regions in
`largeParams`. -/
@[expose] def auxTotalWords (w n_max : ℕ) : ℕ :=
  numAuxRegions * (n_max / w + 4)

/-- Provisional metadata-array multiplicity `65536` in `largeParams` (`65536 * n_max` entries of
width `metaBits`), reserved for three `VarBitArray` page slices plus word-aligned frozen rehash
snapshot scratch in Stage A4 (`#5186`; sufficiency is not proved in this module). -/
@[local wram_arith, expose] def metaMult : ℕ := 65536

/-- Quotiented `KickTreeParams` configuration for `kickThreshold c ≤ n_max`. -/
@[expose] def largeParams (c U V w k n_max : ℕ) : KickTreeParams :=
  mkKickTreeParams w n_max U V k
    (headerWords + hashTotalWords c w n_max + auxTotalWords w n_max) metaMult true

/-- Active `KickTreeParams` configuration dispatching between `smallParams`
(`n_max < kickThreshold c`) and `largeParams` (`kickThreshold c ≤ n_max`). -/
@[expose] def activeParams (c U V w k n_max : ℕ) : KickTreeParams :=
  if n_max < kickThreshold c then smallParams U V w k n_max
  else largeParams c U V w k n_max

/-- Unified multiplicative iterated-log space constant `bMinKick c + 7` (`Θ(c⁶)`, determined by the
small regime; `totalSpace_largeParams_le_kickTreeWords` achieves the `c`-independent factor
`metaMult + 8 + numAuxRegions` in the large regime). -/
@[local wram_arith, expose] def spaceFactor (c : ℕ) : ℕ :=
  bMinKick c + 7

/-- Additive word-space constant `headerWords + 7 * numHashSeeds c + 4 * numAuxRegions + 14`. -/
@[local wram_arith, expose] def spaceConst (c : ℕ) : ℕ :=
  headerWords + 7 * numHashSeeds c + 4 * numAuxRegions + 14

private theorem dTabKick_max_le_two_pow (c : ℕ) :
    2 * qTabKick c * (cTabKick c + 4) ≤ 2 ^ (2 * (cTabKick c + 4)) := by
  rw [show 2 * qTabKick c = cTabKick c + 4 by wram_omega, two_mul, Nat.pow_add]
  gcongr <;> exact (@Nat.lt_two_pow_self _).le

/-- **Thorup's `k`-uniqueness threshold for `(cTabKick c + 4, 2 * qTabKick c * (cTabKick c + 4),
qTabKick c)`**: whenever `kickThreshold c ≤ n_max`,
`2 * doubleTabCodeBound (cTabKick c + 4) (2 * qTabKick c * (cTabKick c + 4)) (qTabKick c)
((FeistelQuotient.slabScale n_max) ^ 28) ≤ 2 ^ SuccinctWhp.bCharWhp n_max`. By monotonicity of
`doubleTabCodeBound` in its first two arguments, this covers both `BitPackedDoubleTabulation` at
`(cTabKick c + 1, dTabKick c)` and up to `3` extra routing/salt characters with matching
intermediate tuple length `2 * qTabKick c * c'` at independence degree
`(FeistelQuotient.slabScale n_max) ^ 28`. -/
theorem two_mul_doubleTabCodeBound_kick_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    2 * doubleTabCodeBound (cTabKick c + 4) (2 * qTabKick c * (cTabKick c + 4)) (qTabKick c)
        ((FeistelQuotient.slabScale n_max) ^ 28) ≤
      2 ^ SuccinctWhp.bCharWhp n_max := by
  have hexp : codeExpKick c * Dynamic.logLogFactor n_max ≤ SuccinctWhp.bCharWhp n_max :=
    SuccinctWhp.mul_logLogFactor_le_bCharWhp hth
  have hell1 := Dynamic.one_le_logLogFactor n_max
  set C1 := cTabKick c + 4
  set Q := qTabKick c
  set ell := Dynamic.logLogFactor n_max
  set k := (FeistelQuotient.slabScale n_max) ^ 28
  have hC1_ge : 500 ≤ C1 := by wram_omega
  have hQ_ge : 250 ≤ Q := by wram_omega
  have hpow_ell (m : ℕ) : 2 ^ m ≤ 2 ^ (m * ell) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right m hell1)
  have hprod : C1 * k ≤ 2 ^ ((C1 + 28) * ell) :=
    calc C1 * k = C1 * 2 ^ (28 * ell) := by
            dsimp only [k, ell, FeistelQuotient.slabScale]
            rw [← Nat.pow_mul, Nat.mul_comm _ 28]
      _ ≤ 2 ^ (C1 * ell) * 2 ^ (28 * ell) :=
            Nat.mul_le_mul_right _ ((@Nat.lt_two_pow_self C1).le.trans (hpow_ell C1))
      _ = 2 ^ ((C1 + 28) * ell) := by rw [← Nat.pow_add, ← add_mul]
  have hbase : (C1 * k) ^ (2 * C1) * (2 * Q * C1) ≤
      2 ^ ((2 * C1 * (C1 + 28) + 2 * C1) * ell) :=
    calc (C1 * k) ^ (2 * C1) * (2 * Q * C1)
        ≤ (2 ^ ((C1 + 28) * ell)) ^ (2 * C1) * 2 ^ (2 * C1 * ell) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hprod _)
            ((dTabKick_max_le_two_pow c).trans (hpow_ell (2 * C1)))
      _ = 2 ^ ((2 * C1 * (C1 + 28) + 2 * C1) * ell) := by
          rw [← Nat.pow_mul, ← Nat.pow_add]
          congr 1
          ring
  have hexp_bound : 2 * C1 + (2 * C1 * (C1 + 28) + 2 * C1) * Q ≤ codeExpKick c := by
    have hq1 : 2 * C1 ≤ C1 ^ 2 * Q :=
      (by nlinarith : 2 * C1 ≤ C1 ^ 2).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hmul : (2 * C1 * (C1 + 28) + 2 * C1) * Q ≤ 3 * (C1 ^ 2 * Q) := by
      simpa only [mul_assoc] using Nat.mul_le_mul_right Q (by nlinarith : _ ≤ 3 * C1 ^ 2)
    change 2 * C1 + (2 * C1 * (C1 + 28) + 2 * C1) * Q ≤ 640 + 16 * C1 ^ 2 * Q
    rw [mul_assoc 16]
    omega
  calc 2 * doubleTabCodeBound C1 (2 * Q * C1) Q k
      = (2 * C1) * ((C1 * k) ^ (2 * C1) * (2 * Q * C1)) ^ Q := by
        unfold doubleTabCodeBound
        ring
    _ ≤ 2 ^ (2 * C1 * ell) * (2 ^ ((2 * C1 * (C1 + 28) + 2 * C1) * ell)) ^ Q :=
        Nat.mul_le_mul ((@Nat.lt_two_pow_self (2 * C1)).le.trans (hpow_ell (2 * C1)))
          (Nat.pow_le_pow_left hbase Q)
    _ = 2 ^ ((2 * C1 + (2 * C1 * (C1 + 28) + 2 * C1) * Q) * ell) := by
        rw [← Nat.pow_mul, ← Nat.pow_add]
        congr 1
        ring
    _ ≤ 2 ^ (codeExpKick c * ell) := by gcongr
    _ ≤ 2 ^ SuccinctWhp.bCharWhp n_max := by gcongr

private theorem seedFactor_le_codeExpKick_sq (c : ℕ) :
    numHashSeeds c * (cTabKick c + 2) * dTabKick c ≤ codeExpKick c ^ 2 := by
  set C1 := cTabKick c + 4
  set Q := qTabKick c
  have h1 : numHashSeeds c * (cTabKick c + 2) ≤ 8 * C1 ^ 2 := by
    have : numHashSeeds c ≤ 8 * cTabKick c := by wram_omega
    dsimp only [C1]
    nlinarith
  have hd_le : dTabKick c ≤ 2 * Q * C1 := by
    unfold dTabKick
    gcongr
    omega
  have h3 : 16 * C1 ^ 2 * Q ≤ codeExpKick c := by wram_omega
  have h4 : C1 ≤ codeExpKick c := by
    have : 1 ≤ Q := by wram_omega
    nlinarith
  calc numHashSeeds c * (cTabKick c + 2) * dTabKick c
      ≤ (8 * C1 ^ 2) * (2 * Q * C1) := by gcongr
    _ = (16 * C1 ^ 2 * Q) * C1 := by ring
    _ ≤ codeExpKick c * codeExpKick c := by gcongr
    _ = codeExpKick c ^ 2 := (sq _).symm

/-- Above `kickThreshold c`, `640 * Dynamic.logLogFactor n_max ≤ SuccinctWhp.bCharWhp n_max`. -/
theorem bCharWhp_ge_mul_ell {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    640 * Dynamic.logLogFactor n_max ≤ SuccinctWhp.bCharWhp n_max :=
  (Nat.mul_le_mul_right _ (Nat.le_add_right 640 _)).trans
    (SuccinctWhp.mul_logLogFactor_le_bCharWhp hth)

/-- Above `kickThreshold c`, the combined payload bit count of all `numHashSeeds c`
double-tabulation seeds is at most `n_max`. -/
theorem hashTotalBits_le_nMax {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    numHashSeeds c *
      (BitPackedDoubleTabulation.topEntries (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) *
        SuccinctWhp.bCharWhp n_max +
       BitPackedDoubleTabulation.botEntries (dTabKick c) (SuccinctWhp.bCharWhp n_max) *
        SuccinctWhp.bCharWhp n_max) ≤
      n_max := by
  have hm : bMinKick c ≤ Nat.log 2 n_max := Nat.le_log_of_pow_le Nat.one_lt_two hth
  have hn0 : n_max ≠ 0 := ((Nat.two_pow_pos _).trans_le hth).ne'
  set b := SuccinctWhp.bCharWhp n_max
  have hcode_b : codeExpKick c ≤ b := by
    have : 16 * codeExpKick c ≤ bMinKick c := by wram_omega
    wram_omega
  have h1 : numHashSeeds c * (cTabKick c + 2) * dTabKick c ≤ b ^ 2 :=
    (seedFactor_le_codeExpKick_sq c).trans (Nat.pow_le_pow_left hcode_b 2)
  have hfactor_pow : numHashSeeds c * (cTabKick c + 2) * dTabKick c * b ≤ 2 ^ (3 * b) :=
    calc numHashSeeds c * (cTabKick c + 2) * dTabKick c * b
        ≤ b ^ 2 * b := by gcongr
      _ = b ^ 3 := by ring
      _ ≤ (2 ^ b) ^ 3 := Nat.pow_le_pow_left (@Nat.lt_two_pow_self b).le 3
      _ = 2 ^ (3 * b) := by rw [← Nat.pow_mul, mul_comm]
  calc numHashSeeds c *
        (BitPackedDoubleTabulation.topEntries (cTabKick c) (dTabKick c) b * b +
         BitPackedDoubleTabulation.botEntries (dTabKick c) b * b)
      = (numHashSeeds c * (cTabKick c + 2) * dTabKick c * b) * 2 ^ b := by
        dsimp only [BitPackedDoubleTabulation.topEntries, BitPackedDoubleTabulation.botEntries]
        ring
    _ ≤ 2 ^ (3 * b) * 2 ^ b := by gcongr
    _ = 2 ^ (4 * b) := by
        rw [← Nat.pow_add]
        congr 1
        omega
    _ ≤ 2 ^ Nat.log 2 n_max := Nat.pow_le_pow_right (by decide) (by wram_omega)
    _ ≤ n_max := Nat.pow_log_le_self 2 hn0

/-- Above `kickThreshold c`, for any positive word width `0 < w`, any prefix of
`k ≤ numHashSeeds c` bit-packed double-tabulation seeds occupies at most `n_max / w + 7 * k`
`w`-bit words. -/
theorem mul_seedSpace_le {c w n_max k : ℕ} (hw : 0 < w) (hth : kickThreshold c ≤ n_max)
    (hk : k ≤ numHashSeeds c) :
    k * seedSpace c w n_max ≤ n_max / w + 7 * k := by
  set b := SuccinctWhp.bCharWhp n_max
  set B_one :=
    BitPackedDoubleTabulation.topEntries (cTabKick c) (dTabKick c) b * b +
    BitPackedDoubleTabulation.botEntries (dTabKick c) b * b
  have h1 : seedSpace c w n_max ≤ (B_one + w - 1) / w + 6 :=
    BitPackedDoubleTabulation.space_le w (cTabKick c) (dTabKick c) b b
  have h2 : (B_one + w - 1) / w ≤ B_one / w + 1 :=
    (Nat.div_le_div_right (by omega : B_one + w - 1 ≤ B_one + 1 * w)).trans_eq
      (Nat.add_mul_div_right B_one 1 hw)
  have h4 : k * (B_one / w) ≤ n_max / w :=
    (Nat.mul_div_le_mul_div_assoc k B_one w).trans
      (Nat.div_le_div_right ((Nat.mul_le_mul_right B_one hk).trans (hashTotalBits_le_nMax hth)))
  calc k * seedSpace c w n_max
      ≤ k * (B_one / w + 7) := Nat.mul_le_mul_left _ (by omega)
    _ = k * (B_one / w) + 7 * k := by ring
    _ ≤ n_max / w + 7 * k := by omega

/-- Above `kickThreshold c` and for `0 < w`, `largeParams` satisfies `kickTreeWords` with the
`c`-independent iterated-log factor `metaMult + 8 + numAuxRegions` and additive constant
`spaceConst c`. -/
theorem totalSpace_largeParams_le_kickTreeWords {c U V w k n_max : ℕ} (hw : 0 < w)
    (hth : kickThreshold c ≤ n_max) :
    totalSpace (largeParams c U V w k n_max) ≤
      kickTreeWords (metaMult + 8 + numAuxRegions) (spaceConst c) U V w k n_max := by
  have hbase : totalSpace (largeParams c U V w k n_max) ≤
      kickTreeWords (metaMult + 7)
        (headerWords + hashTotalWords c w n_max + auxTotalWords w n_max + 14) U V w k n_max :=
    totalSpace_le_kickTreeWords (largeParams c U V w k n_max) rfl
  have hhash : hashTotalWords c w n_max ≤ n_max / w + 7 * numHashSeeds c :=
    mul_seedSpace_le hw hth le_rfl
  unfold kickTreeWords at hbase ⊢
  unfold auxTotalWords at hbase
  unfold spaceConst
  set M := max (Nat.iterLog (k + 1) n_max) 1
  set R := 1 + numAuxRegions
  set A := Dynamic.optBits U V n_max + (metaMult + 7) * n_max * M
  have hle_div : (A + w - 1) / w + R * (n_max / w) ≤
      (Dynamic.optBits U V n_max + (metaMult + 8 + numAuxRegions) * n_max * M + w - 1) / w :=
    calc (A + w - 1) / w + R * (n_max / w)
        ≤ (A + w - 1) / w + (R * n_max) / w :=
          Nat.add_le_add_left (Nat.mul_div_le_mul_div_assoc R n_max w) _
      _ ≤ (A + w - 1 + R * n_max) / w := Nat.div_add_div_le_add_div
      _ ≤ (Dynamic.optBits U V n_max + (metaMult + 8 + numAuxRegions) * n_max * M + w - 1) / w := by
          have hRM : R * n_max ≤ R * n_max * M :=
            Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
          have hAeq : Dynamic.optBits U V n_max + (metaMult + 8 + numAuxRegions) * n_max * M =
              A + R * n_max * M := by
            dsimp only [A, R]
            ring
          exact Nat.div_le_div_right (by omega)
  have haux_exp : numAuxRegions * (n_max / w + 4) =
      numAuxRegions * (n_max / w) + 4 * numAuxRegions := by ring
  have hR_exp : R * (n_max / w) = n_max / w + numAuxRegions * (n_max / w) := by
    dsimp only [R]
    ring
  omega

/-- For all capacities `n_max`, key/value ranges `U, V`, positive word widths `0 < w`, and depth
levels `k`, `activeParams` satisfies
`totalSpace ≤ kickTreeWords (spaceFactor c) (spaceConst c) U V w k n_max`. -/
theorem totalSpace_activeParams_le_kickTreeWords (c U V w k n_max : ℕ) (hw : 0 < w) :
    totalSpace (activeParams c U V w k n_max) ≤
      kickTreeWords (spaceFactor c) (spaceConst c) U V w k n_max := by
  unfold activeParams
  split_ifs with hlt
  · refine (totalSpace_smallParams_le_kickTreeWords hlt).trans ?_
    unfold kickTreeWords
    gcongr <;> wram_omega
  · refine (totalSpace_largeParams_le_kickTreeWords hw (Nat.le_of_not_lt hlt)).trans ?_
    unfold kickTreeWords
    gcongr
    wram_omega [le_bMinKick c]

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
