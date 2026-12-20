/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.FeistelQuotient
public import CslibFrontier.DataStructure.Dictionary.SuccinctBucket
public import CslibFrontier.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation
import CslibFrontier.Foundations.Data.Nat.ChooseLog
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.WramOmega
public import CslibFrontier.Tactic.WramOmega.Init

/-!
# Parameters, Threshold Inequalities, and Succinct Space Accounting for the WHP Dictionary

This module defines the dimension, hashing, buffer, SWAR B+-tree, and memory-layout parameters for
the with-high-probability fixed-capacity succinct dynamic dictionary (`insert`, `delete`, `query`),
and proves the threshold and succinct word-space inequalities across all word widths `w` and all
`n_max ≤ U`, adapting the partition hash table architecture of [Bender, Farach-Colton, J. Kuszmaul,
and W. Kuszmaul, SOSA 2024, Sections 2.2 and 3–5, pp. 363–373; author copy
pp. 3–7][BenderFarachColtonKuszmaulKuszmaul2024].

## Parameter regimes, adaptations vs. SOSA 2024, and theoretical `O_c(1)` constants

Where SOSA 2024 assumes zero-space oracle access to fully random hash functions on `w`-bit keys
with `w = Θ(log n)` and no associated values, this formalization instantiates explicit seeded
hashing, arbitrary key universes `n_max ≤ U`, value payloads `Fin V`, and arbitrary word widths
`w`:
* Below the `c`-only capacity threshold `whpThreshold c = 2 ^ bMinWhp c` (`bMinWhp c = Θ(c^6)`),
  the dictionary uses a deterministic bit-packed array of `n_max` entries (`Present`, `Keys`,
  `Values`), and by `Nat.mul_clog_le_add_clog_choose`,
  `n_max * keyBits U ≤ optBits + (bMinWhp c + 2) * n_max * logLogFactor n_max`.
* At or above `whpThreshold c ≤ n_max` (`bMinWhp c ≤ ⌊log₂ n_max⌋`), `Nat.mul_log_le_add_sq` gives
  `codeExpWhp c * logLogFactor n_max ≤ bCharWhp n_max = ⌊log₂ n_max⌋ / 4`, simultaneously
  discharging Thorup's salted bit-packed double-tabulation threshold [Thorup2013]
  `2 * doubleTabCodeBound (cTabWhp c + 1) (dTabWhp c) (qTabWhp c) (kIndepWhp c n_max) ≤
  2 ^ bCharWhp n_max`, the polylogarithmic scale separation `(slabScale n_max) ^ 24 ≤
  2 ^ bCharWhp n_max`, front-yard/backyard quotient conservation (`sum_sub_capFront_le_poolSize`),
  sublinear `2 ^ bCharWhp n_max`-ary buffer-trie bit budgets (`qEpochWhp n_max =
  (slabScale n_max) ^ 18`), and the SWAR B+-tree branching bound `8 ≤ tMinWhp n_max`.
* Note that `whpThreshold c` and `whpSpaceFactor c` are explicit theoretical `O_c(1)` constants
  (large due to `bMinWhp c = Θ(c^6)`), and `whpSpace` defines the `w`-bit word budget
  (`whpSpace_le_succinctWords`) coupled to live Word-RAM execution in
  `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp` (`impl`, `implStandard`, `seq_whp`,
  `poly_seq_whp`, `reachable_step_whp`).

## Main definitions

* `Cslib.DataStructure.Dictionary.SuccinctWhp.cEff`, `cTabWhp`, `qTabWhp`, `dTabWhp`, `codeExpWhp`,
  `bMinWhp`, `whpThreshold`: `c`-only exponent, tabulation, and capacity-threshold parameters.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.bWhp`, `numBucketsWhp`, `quotBitsWhp`, `fpBitsWhp`,
  `bCharWhp`, `sMaxWhp`, `kIndepWhp`, `qEpochWhp`: bucket, quotient, fingerprint, salt,
  and epoch parameters for `whpThreshold c ≤ n_max`.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.deltaWhp`, `capFrontWhp`, `capBackWhp`, `capMaxWhp`,
  `poolSizeWhp`, `tMinWhp`, `nSliceWhp`: front-yard/backyard conservation and SWAR B+-tree slice
  parameters.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.whpSpace`, `whpSpaceFactor`, `whpSpaceConst`:
  total `w`-bit word footprint and `c`-only succinct space constants.

## Main results

* `Cslib.DataStructure.Dictionary.SuccinctWhp.codeExpWhp_mul_ell_le_bCharWhp`:
  `codeExpWhp c * Dynamic.logLogFactor n_max ≤ bCharWhp n_max` whenever `whpThreshold c ≤ n_max`.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.keysWordBitsWhp_lt_log`,
  `Cslib.DataStructure.Dictionary.SuccinctWhp.valsWordBitsWhp_lt_log`:
  packed SWAR B+-tree key and value/child words fit strictly below `⌊log₂ n_max⌋` bits whenever
  `whpThreshold c ≤ n_max`.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.slabScale_le_tMinWhp_cubed`:
  branching cube bound `slabScale n_max ≤ (tMinWhp n_max) ^ 3` whenever `whpThreshold c ≤ n_max`.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.two_mul_doubleTabCodeBound_le_pow_bCharWhp`:
  Thorup's `k`-uniqueness threshold holds for all `whpThreshold c ≤ n_max`.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.sum_sub_capFront_le_poolSize`:
  3-case front-yard/backyard conservation bound across all `0 ≤ n ≤ n_max`.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.quotient_val_whp_bits_le_optBits`,
  `Cslib.DataStructure.Dictionary.SuccinctWhp.key_val_bits_le_optBits_of_le_two_pow`:
  shared `(quotient, value)` and uncompressed `(key, value)` bit-accounting bounds against
  `Dynamic.optBits`.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.sixteen_mul_numBuckets_le_n_max`,
  `Cslib.DataStructure.Dictionary.SuccinctWhp.totalBTreeNodesWhp_le_n_max`,
  `Cslib.DataStructure.Dictionary.SuccinctWhp.totalBTreeNodesWhp_bits_le`,
  `Cslib.DataStructure.Dictionary.SuccinctWhp.hash_tables_space_le`:
  bucket-count, 3-role SWAR B+-tree node and bit budgets, and combined double-tabulation word
  bound for `whpThreshold c ≤ n_max`.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.whpSpace_le_succinctWords`:
  `whpSpace c U V w n_max ≤ Dynamic.succinctWords (whpSpaceFactor c) whpSpaceConst U V w n_max`
  for every `w` and every `n_max ≤ U`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul,
  *Modern Hashing Made Simple*, Sections 2.2 and 3–5][BenderFarachColtonKuszmaulKuszmaul2024]
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation,
  and High Independence*][Thorup2013]
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open Finset
open scoped BigOperators

/-! ## Section 1: `c`-only exponent, tabulation, and capacity-threshold parameters -/

/-- Normalized failure exponent `max c 1 ≥ 1`. -/
@[expose] def cEff (c : ℕ) : ℕ :=
  max c 1

/-- Normalized failure exponent `cEff c` is at least `1`. -/
theorem one_le_cEff (c : ℕ) : 1 ≤ cEff c :=
  le_max_right c 1

/-- Number of base-`2 ^ bCharWhp` key characters `8 * (cEff c + 5)` (`≥ 48`), serving as both the
Stage-1 reduced-key character count and the constant height of the `G`/`S` buffer tries. -/
@[expose, wram_arith] def cTabWhp (c : ℕ) : ℕ :=
  8 * (cEff c + 5)

/-- Character count `cTabWhp c` is at least `48`. -/
theorem le_cTabWhp (c : ℕ) : 48 ≤ cTabWhp c := by
  wram_omega [one_le_cEff c]

/-- Double-tabulation expansion parameter `q = 4 * (cEff c + 6) + 2` (`≥ 30`). -/
@[expose, local wram_arith] def qTabWhp (c : ℕ) : ℕ :=
  4 * (cEff c + 6) + 2

/-- Double-tabulation expansion parameter `qTabWhp c` is at least `30`. -/
theorem le_qTabWhp (c : ℕ) : 30 ≤ qTabWhp c := by
  wram_omega [one_le_cEff c]

/-- Double-tabulation intermediate tuple length `d = 2 * qTabWhp c * (cTabWhp c + 1)`. -/
@[expose] def dTabWhp (c : ℕ) : ℕ :=
  2 * qTabWhp c * (cTabWhp c + 1)

/-- Combined logarithmic exponent multiplier `320 + 16 * (cTabWhp c + 1) ^ 2 * qTabWhp c` (`Θ(c^3)`)
chosen so `codeExpWhp c * Dynamic.logLogFactor n_max ≤ bCharWhp n_max` discharges both Thorup's code
bound and all polylogarithmic scale inequalities. Kept non-exposed so `whnf` never unrolls
`whpThreshold c = 2 ^ bMinWhp c`. -/
@[wram_arith] def codeExpWhp (c : ℕ) : ℕ :=
  320 + 16 * (cTabWhp c + 1) ^ 2 * qTabWhp c

/-- Logarithmic exponent multiplier `codeExpWhp c` is at least `320`. -/
theorem le_codeExpWhp (c : ℕ) : 320 ≤ codeExpWhp c := by wram_omega

/-- Minimum `⌊log₂ n_max⌋` threshold `64 * (codeExpWhp c) ^ 2 + 16 * codeExpWhp c` (`Θ(c^6)`).
Kept non-exposed so `whnf` never unrolls `whpThreshold c = 2 ^ bMinWhp c`. -/
@[local wram_arith] def bMinWhp (c : ℕ) : ℕ :=
  64 * (codeExpWhp c) ^ 2 + 16 * codeExpWhp c

/-- Minimum log-capacity threshold `bMinWhp c` is at least `6553600`. -/
theorem le_bMinWhp (c : ℕ) : 6553600 ≤ bMinWhp c := by
  have := Nat.pow_le_pow_left (le_codeExpWhp c) 2
  wram_omega

private theorem cTabWhp_bounds_le_codeExpWhp (c : ℕ) :
    4 * (cTabWhp c + 1) ≤ codeExpWhp c ∧ cTabWhp c + 26 ≤ codeExpWhp c := by
  have := le_qTabWhp c
  have := le_cTabWhp c
  have hprod : 4 * (cTabWhp c + 1) ≤ 16 * (cTabWhp c + 1) ^ 2 * qTabWhp c := calc
    4 * (cTabWhp c + 1) ≤ 16 * (cTabWhp c + 1) ^ 2 * 1 := by nlinarith
    _ ≤ 16 * (cTabWhp c + 1) ^ 2 * qTabWhp c := by
      gcongr
      omega
  wram_omega

/-- Normalized failure exponent plus `4` is bounded by `bMinWhp c`. -/
theorem cEff_add_four_le_bMinWhp (c : ℕ) : cEff c + 4 ≤ bMinWhp c := by
  have := (cTabWhp_bounds_le_codeExpWhp c).2
  have : cEff c + 4 ≤ cTabWhp c + 1 := by wram_omega
  unfold bMinWhp
  nlinarith

private theorem dTabWhp_le_two_pow (c : ℕ) :
    dTabWhp c ≤ 2 ^ (3 * (cTabWhp c + 1)) := by
  have hq : 2 * qTabWhp c ≤ 2 * (cTabWhp c + 1) := by wram_omega [one_le_cEff c]
  unfold dTabWhp
  nat_log

/-- Capacity threshold `2 ^ bMinWhp c` separating the deterministic bit-packed regime
(`n_max < whpThreshold c`) from the succinct two-stage double-tabulation regime
(`whpThreshold c ≤ n_max`). Kept non-exposed so `whnf` never reduces `2 ^ bMinWhp c`. -/
def whpThreshold (c : ℕ) : ℕ :=
  2 ^ bMinWhp c

/-- Explicit unfolding equation `whpThreshold c = 2 ^ bMinWhp c`. -/
theorem whpThreshold_eq (c : ℕ) : whpThreshold c = 2 ^ bMinWhp c := by
  rfl

/-- Capacity threshold `whpThreshold c` is strictly positive. -/
theorem whpThreshold_pos (c : ℕ) : 0 < whpThreshold c :=
  Nat.two_pow_pos _

/-! ## Section 2: Bucket, quotient, fingerprint, salt, B+-tree, and buffer parameters -/

/-- Tabulation character width `⌊log₂ n_max⌋ / 4`. -/
@[expose, wram_arith] def bCharWhp (n_max : ℕ) : ℕ :=
  Nat.log 2 n_max / 4

/-- Feistel bucket index bit-width `⌊log₂ n_max⌋ - 12 * Dynamic.logLogFactor n_max`. -/
@[expose, wram_arith] def bWhp (n_max : ℕ) : ℕ :=
  Nat.log 2 n_max - 12 * Dynamic.logLogFactor n_max

/-- Number of Feistel buckets `M = 2 ^ bWhp n_max`. -/
@[expose, local wram_arith] def numBucketsWhp (n_max : ℕ) : ℕ :=
  2 ^ bWhp n_max

/-- For every positive capacity `0 < n_max`, `numBucketsWhp n_max ≤ n_max`. -/
theorem numBucketsWhp_le {n_max : ℕ} (hn : 0 < n_max) :
    numBucketsWhp n_max ≤ n_max :=
  (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans (Nat.pow_log_le_self 2 hn.ne')

/-- Stored quotient bit-width `keyBits U - bWhp n_max`. -/
@[expose] def quotBitsWhp (U n_max : ℕ) : ℕ :=
  keyBits U - bWhp n_max

/-- Salted fingerprint bit-width `36 * Dynamic.logLogFactor n_max`
(`2 ^ fpBitsWhp n_max = (slabScale n_max) ^ 36`). -/
@[expose, wram_arith] def fpBitsWhp (n_max : ℕ) : ℕ :=
  36 * Dynamic.logLogFactor n_max

/-- Per-bucket salt search bound `(cEff c + 4) * slabScale n_max`. -/
@[expose] def sMaxWhp (c n_max : ℕ) : ℕ :=
  (cEff c + 4) * slabScale n_max

/-- Required `k`-wise independence degree `2 * sMaxWhp c n_max`. -/
@[expose] def kIndepWhp (c n_max : ℕ) : ℕ :=
  2 * sMaxWhp c n_max

/-- Deamortization epoch length `Q = (slabScale n_max) ^ 18`. -/
@[expose] def qEpochWhp (n_max : ℕ) : ℕ :=
  (slabScale n_max) ^ 18

/-- Per-bucket load concentration margin
`δ = n_max / (numBucketsWhp n_max * (8 * slabScale n_max))`. -/
@[expose] def deltaWhp (n_max : ℕ) : ℕ :=
  n_max / (numBucketsWhp n_max * (8 * slabScale n_max))

/-- Dedicated front-yard slot capacity per bucket `⌊n_max / M⌋ - 4 * deltaWhp n_max`. -/
@[expose, wram_arith] def capFrontWhp (n_max : ℕ) : ℕ :=
  n_max / numBucketsWhp n_max - 4 * deltaWhp n_max

/-- Per-bucket backyard pointer directory capacity `2 * (slabScale n_max) ^ 11`. -/
@[expose, wram_arith] def capBackWhp (n_max : ℕ) : ℕ :=
  2 * (slabScale n_max) ^ 11

/-- Maximum good-event bucket occupancy `4 * (slabScale n_max) ^ 12`. -/
@[expose] def capMaxWhp (n_max : ℕ) : ℕ :=
  4 * (slabScale n_max) ^ 12

/-- Global shared backyard pool capacity `n_max - numBucketsWhp n_max * capFrontWhp n_max`. -/
@[expose, wram_arith] def poolSizeWhp (n_max : ℕ) : ℕ :=
  n_max - numBucketsWhp n_max * capFrontWhp n_max

/-- Minimum degree `t ≥ 2` of internal SWAR B+-tree nodes:
`max 2 (⌊log₂ n_max⌋ / (160 * Dynamic.logLogFactor n_max))`. -/
@[expose, wram_arith] def tMinWhp (n_max : ℕ) : ℕ :=
  max 2 (Nat.log 2 n_max / (160 * Dynamic.logLogFactor n_max))

/-- SWAR key lane bit-width `fpBitsWhp n_max + 2 = 36 * Dynamic.logLogFactor n_max + 2`. -/
@[expose, wram_arith] def keyLaneBitsWhp (n_max : ℕ) : ℕ :=
  fpBitsWhp n_max + 2

/-- SWAR child/local-coord lane bit-width `12 * Dynamic.logLogFactor n_max + 8`. -/
@[expose, wram_arith] def valLaneBitsWhp (n_max : ℕ) : ℕ :=
  12 * Dynamic.logLogFactor n_max + 8

/-- Packed SWAR keys-word bit-width `2 * tMinWhp n_max * keyLaneBitsWhp n_max`. -/
@[expose] def keysWordBitsWhp (n_max : ℕ) : ℕ :=
  2 * tMinWhp n_max * keyLaneBitsWhp n_max

/-- Packed SWAR values/children-word bit-width `2 * tMinWhp n_max * valLaneBitsWhp n_max`. -/
@[expose] def valsWordBitsWhp (n_max : ℕ) : ℕ :=
  2 * tMinWhp n_max * valLaneBitsWhp n_max

/-- Packed SWAR B+-tree node metadata bit-width `Dynamic.logLogFactor n_max + 4`
(`isLeaf` + `keyCount`). -/
@[expose, wram_arith] def nodeMetaBitsWhp (n_max : ℕ) : ℕ :=
  Dynamic.logLogFactor n_max + 4

/-- Nodes per SWAR B+-tree slice `32 * (slabScale n_max) ^ 12 / (tMinWhp n_max - 1) + 64`. -/
@[expose, local wram_arith] def nSliceWhp (n_max : ℕ) : ℕ :=
  32 * (slabScale n_max) ^ 12 / (tMinWhp n_max - 1) + 64

/-- Total SWAR B+-tree nodes across all `3 * M` slices (`3` independent roles per bucket). -/
@[expose] def totalBTreeNodesWhp (n_max : ℕ) : ℕ :=
  3 * numBucketsWhp n_max * nSliceWhp n_max

/-- Maximum `BufTrie` nodes per buffer (`(cTabWhp c + 1) * qEpochWhp n_max + 2`). -/
@[expose] def maxTrieNodesWhp (c n_max : ℕ) : ℕ :=
  (cTabWhp c + 1) * qEpochWhp n_max + 2

/-! ## Section 3: Threshold inequalities for `whpThreshold c ≤ n_max` -/

/-- When `whpThreshold c ≤ n_max`, `bMinWhp c ≤ ⌊log₂ n_max⌋`. -/
theorem bMinWhp_le_log {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    bMinWhp c ≤ Nat.log 2 n_max :=
  Nat.le_log_of_pow_le Nat.one_lt_two hth

/-- Every capacity `n_max ≥ whpThreshold c` is at least `4`. -/
theorem four_le_of_whpThreshold_le {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    4 ≤ n_max := by
  have := le_bMinWhp c
  unfold whpThreshold at hth
  nat_log

/-- For every `n_max`, `tMinWhp n_max ≤ slabScale n_max`. -/
theorem tMinWhp_le_slabScale (n_max : ℕ) : tMinWhp n_max ≤ slabScale n_max := by
  unfold tMinWhp
  refine max_le (two_le_slabScale n_max) ?_
  have h1 : Nat.log 2 n_max ≤ Nat.clog 2 (max n_max 4) :=
    (Nat.log_mono_right (le_max_left n_max 4)).trans (Nat.log_le_clog 2 _)
  exact (Nat.div_le_self _ _).trans (h1.trans (Nat.le_pow_clog Nat.one_lt_two _))

/-- Exact power-of-two expansion `2 ^ valLaneBitsWhp n_max = 256 * (slabScale n_max) ^ 12`. -/
theorem two_pow_valLaneBitsWhp (n_max : ℕ) :
    2 ^ valLaneBitsWhp n_max = 256 * (slabScale n_max) ^ 12 := by
  unfold valLaneBitsWhp slabScale
  rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm _ 12]
  ring

/-- Whenever `4 ≤ n`, `Dynamic.logLogFactor n ≤ Nat.log 2 (Nat.log 2 n) + 2`. -/
private theorem logLogFactor_le_log_log_add_two {n : ℕ} (hn4 : 4 ≤ n) :
    Dynamic.logLogFactor n ≤ Nat.log 2 (Nat.log 2 n) + 2 := by
  unfold Dynamic.logLogFactor
  rw [max_eq_left hn4]
  nat_log

/-- Whenever `2 ^ (64 * A ^ 2 + 16 * A) ≤ n_max`,
`A * Dynamic.logLogFactor n_max ≤ bCharWhp n_max`. -/
theorem mul_logLogFactor_le_bCharWhp {A n_max : ℕ}
    (hth : 2 ^ (64 * A ^ 2 + 16 * A) ≤ n_max) :
    A * Dynamic.logLogFactor n_max ≤ bCharWhp n_max := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · simp
  · have hm : 64 * A ^ 2 + 16 * A ≤ Nat.log 2 n_max := by nat_log
    have hsq1 : 1 ≤ A ^ 2 := Nat.one_le_pow 2 A hA
    have hell := logLogFactor_le_log_log_add_two (by nat_log : 4 ≤ n_max)
    have hmul_sq := Nat.mul_log_le_add_sq Nat.one_lt_two (8 * A) (Nat.log 2 n_max)
    have h1 : 8 * A * Dynamic.logLogFactor n_max ≤ 8 * A * (Nat.log 2 (Nat.log 2 n_max) + 2) := by
      gcongr
    have h8 : 8 * (A * Dynamic.logLogFactor n_max) ≤ 2 * Nat.log 2 n_max := by linarith
    wram_omega

/-- **Core threshold separation**: for all `whpThreshold c ≤ n_max`,
`codeExpWhp c * Dynamic.logLogFactor n_max ≤ bCharWhp n_max`. -/
theorem codeExpWhp_mul_ell_le_bCharWhp {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    codeExpWhp c * Dynamic.logLogFactor n_max ≤ bCharWhp n_max :=
  mul_logLogFactor_le_bCharWhp hth

/-- When `whpThreshold c ≤ n_max`, `320 * Dynamic.logLogFactor n_max ≤ bCharWhp n_max`. -/
theorem bCharWhp_ge_mul_ell {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    320 * Dynamic.logLogFactor n_max ≤ bCharWhp n_max :=
  (Nat.mul_le_mul_right _ (le_codeExpWhp c)).trans (codeExpWhp_mul_ell_le_bCharWhp hth)

/-- When `whpThreshold c ≤ n_max`, `1280 * Dynamic.logLogFactor n_max ≤ Nat.log 2 n_max`. -/
theorem log_ge_mul_ell {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    1280 * Dynamic.logLogFactor n_max ≤ Nat.log 2 n_max := by
  have h := bCharWhp_ge_mul_ell hth
  wram_omega [h]

/-- When `n_max ≤ U`, bucket bit-width `bWhp n_max` is at most `keyBits U`. -/
theorem bWhp_le_keyBits {U n_max : ℕ} (hnU : n_max ≤ U) :
    bWhp n_max ≤ keyBits U := by
  unfold bWhp keyBits
  nat_log

/-- Quotient bit-width plus bucket bit-width equals `keyBits U` whenever `n_max ≤ U`. -/
theorem quotBitsWhp_add_bWhp {U n_max : ℕ} (hnU : n_max ≤ U) :
    quotBitsWhp U n_max + bWhp n_max = keyBits U :=
  Nat.sub_add_cancel (bWhp_le_keyBits hnU)

/-- When `whpThreshold c ≤ n_max`, `numBucketsWhp n_max * (slabScale n_max) ^ 12 ≤ n_max`. -/
theorem numBucketsWhp_mul_scale_pow12_le {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    numBucketsWhp n_max * (slabScale n_max) ^ 12 ≤ n_max := by
  have h := log_ge_mul_ell hth
  have := whpThreshold_pos c
  unfold numBucketsWhp bWhp slabScale
  nat_log

/-- Capacity `n_max` is bounded by `2 * numBucketsWhp n_max * (slabScale n_max) ^ 12`. -/
theorem n_max_le_two_mul_numBuckets_scale_pow12 (n_max : ℕ) :
    n_max ≤ 2 * numBucketsWhp n_max * (slabScale n_max) ^ 12 := by
  unfold numBucketsWhp bWhp slabScale
  nat_log

/-- When `whpThreshold c ≤ n_max`, `(slabScale n_max) ^ 24 ≤ 2 ^ bCharWhp n_max`. -/
private theorem slabScale_pow24_le_pow_bChar {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    (slabScale n_max) ^ 24 ≤ 2 ^ bCharWhp n_max := by
  have := bCharWhp_ge_mul_ell hth
  unfold slabScale
  nat_log

/-- When `whpThreshold c ≤ n_max`, `sMaxWhp c n_max ≤ 2 ^ bCharWhp n_max`. -/
theorem sMaxWhp_le_pow_bChar {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    sMaxWhp c n_max ≤ 2 ^ bCharWhp n_max := by
  have := codeExpWhp_mul_ell_le_bCharWhp hth
  have := Dynamic.one_le_logLogFactor n_max
  have := (cTabWhp_bounds_le_codeExpWhp c).2
  have hlt : cEff c + 4 < 2 ^ cTabWhp c := by wram_omega [@Nat.lt_two_pow_self (cTabWhp c)]
  have hexp : cTabWhp c + Dynamic.logLogFactor n_max ≤ bCharWhp n_max := by nlinarith
  unfold sMaxWhp slabScale
  nat_log

/-- When `whpThreshold c ≤ n_max`, `8 ≤ tMinWhp n_max`. -/
theorem eight_le_tMinWhp {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    8 ≤ tMinWhp n_max := by
  have := log_ge_mul_ell hth
  have := Dynamic.one_le_logLogFactor n_max
  exact ((Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)).trans (le_max_right 2 _)

/-- When `whpThreshold c ≤ n_max`,
`keysWordBitsWhp n_max + keyLaneBitsWhp n_max < Nat.log 2 n_max`. -/
theorem keysWordBitsWhp_lt_log {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    keysWordBitsWhp n_max + keyLaneBitsWhp n_max < Nat.log 2 n_max := by
  have := log_ge_mul_ell hth
  have := Dynamic.one_le_logLogFactor n_max
  have := eight_le_tMinWhp hth
  have ht : tMinWhp n_max = Nat.log 2 n_max / (160 * Dynamic.logLogFactor n_max) := by wram_omega
  have hmul : tMinWhp n_max * (160 * Dynamic.logLogFactor n_max) ≤ Nat.log 2 n_max :=
    ht ▸ Nat.div_mul_le_self _ _
  have hkl : keyLaneBitsWhp n_max ≤ 38 * Dynamic.logLogFactor n_max := by wram_omega
  unfold keysWordBitsWhp
  nlinarith

/-- When `whpThreshold c ≤ n_max`,
`valsWordBitsWhp n_max + valLaneBitsWhp n_max < Nat.log 2 n_max`. -/
theorem valsWordBitsWhp_lt_log {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    valsWordBitsWhp n_max + valLaneBitsWhp n_max < Nat.log 2 n_max := by
  have h := keysWordBitsWhp_lt_log hth
  have hle : valLaneBitsWhp n_max ≤ keyLaneBitsWhp n_max := by
    wram_omega [Dynamic.one_le_logLogFactor n_max]
  unfold valsWordBitsWhp
  unfold keysWordBitsWhp at h
  nlinarith

/-- **Thorup's `k`-uniqueness threshold inequality** for `(cTabWhp c + 1, dTabWhp c, qTabWhp c)`:
whenever `whpThreshold c ≤ n_max`,
`2 * doubleTabCodeBound (cTabWhp c + 1) (dTabWhp c) (qTabWhp c) (kIndepWhp c n_max) ≤
2 ^ bCharWhp n_max`. -/
theorem two_mul_doubleTabCodeBound_le_pow_bCharWhp {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    2 * doubleTabCodeBound (cTabWhp c + 1) (dTabWhp c) (qTabWhp c) (kIndepWhp c n_max) ≤
      2 ^ bCharWhp n_max := by
  have hell := Dynamic.one_le_logLogFactor n_max
  set c' := cTabWhp c + 1
  set q := qTabWhp c
  set ell := Dynamic.logLogFactor n_max
  have hc' : 49 ≤ c' := by have := le_cTabWhp c; omega
  have hq : 30 ≤ q := le_qTabWhp c
  have hle : 2 * (cEff c + 4) ≤ c' := by wram_omega
  have hck : c' * kIndepWhp c n_max ≤ 2 ^ (2 * c' + ell) := by
    unfold kIndepWhp sMaxWhp slabScale
    nat_log
  have hterm :
      (c' * kIndepWhp c n_max) ^ (2 * c') * dTabWhp c ≤ 2 ^ (6 * c' ^ 2 * ell + 3 * c' * ell) := by
    have hd := dTabWhp_le_two_pow c
    have he1' : (2 * c' + ell) * (2 * c') + 3 * c' ≤ 6 * c' ^ 2 * ell + 3 * c' * ell := by
      nlinarith
    nat_log
  have h2c' : 2 * c' + (6 * c' ^ 2 * ell + 3 * c' * ell) * q ≤ bCharWhp n_max := by
    have hcb : (320 + 16 * c' ^ 2 * q) * ell ≤ bCharWhp n_max := codeExpWhp_mul_ell_le_bCharWhp hth
    have : 2 * c' ≤ c' ^ 2 * q * ell :=
      (by nlinarith : 2 * c' ≤ c' ^ 2 * 1 * 1).trans (by gcongr; omega)
    have : 3 * c' * ell * q ≤ 3 * c' ^ 2 * ell * q := by
      have : c' ≤ c' ^ 2 := by nlinarith
      gcongr
    linarith
  unfold doubleTabCodeBound
  rw [← mul_assoc]
  nat_log

/-! ## Section 4: Three-case Front-Yard / Backyard conservation bound -/

private theorem deltaWhp_le_pow11_div4 {n_max : ℕ} :
    deltaWhp n_max ≤ (slabScale n_max) ^ 11 / 4 := by
  have hmul : deltaWhp n_max * (numBucketsWhp n_max * (8 * slabScale n_max)) ≤
      2 * numBucketsWhp n_max * (slabScale n_max) ^ 12 :=
    (Nat.div_mul_le_self n_max _).trans (n_max_le_two_mul_numBuckets_scale_pow12 n_max)
  have h8 : 8 * deltaWhp n_max * (numBucketsWhp n_max * slabScale n_max) ≤
      2 * (slabScale n_max) ^ 11 * (numBucketsWhp n_max * slabScale n_max) := by
    rw [show (slabScale n_max) ^ 12 = slabScale n_max * (slabScale n_max) ^ 11 by ring] at hmul
    linarith
  have := Nat.le_of_mul_le_mul_right h8 (Nat.mul_pos (Nat.two_pow_pos _) (slabScale_pos n_max))
  omega

private theorem four_mul_deltaWhp_le_div (n_max : ℕ) :
    4 * deltaWhp n_max ≤ n_max / numBucketsWhp n_max := by
  rw [Nat.le_div_iff_mul_le (show 0 < numBucketsWhp n_max from Nat.two_pow_pos _)]
  have : deltaWhp n_max * (numBucketsWhp n_max * (8 * slabScale n_max)) ≤ n_max :=
    Nat.div_mul_le_self _ _
  have := slabScale_pos n_max
  nlinarith

private theorem poolSizeWhp_eq (n_max : ℕ) :
    poolSizeWhp n_max =
      (n_max - numBucketsWhp n_max * (n_max / numBucketsWhp n_max)) +
        4 * numBucketsWhp n_max * deltaWhp n_max := by
  have := Nat.mul_le_mul_left (numBucketsWhp n_max) (four_mul_deltaWhp_le_div n_max)
  have := Nat.mul_div_le n_max (numBucketsWhp n_max)
  have hm : numBucketsWhp n_max * (4 * deltaWhp n_max) =
      4 * numBucketsWhp n_max * deltaWhp n_max := by ring
  rw [poolSizeWhp, capFrontWhp, Nat.mul_sub]
  omega

/-- **Three-case Front-Yard / Backyard conservation theorem**:
Suppose `M = numBucketsWhp n_max` buckets hold counts `X : Fin M → ℕ` summing to `n ≤ n_max`, and
every bucket satisfies both `M * X b ≤ n + M * deltaWhp n_max` and
`n ≤ M * X b + M * deltaWhp n_max` (`|X b - n / M| ≤ deltaWhp n_max`). Then:
1. Every bucket uses fewer than `capBackWhp n_max` backyard slots (`X b - capFrontWhp n_max <
   capBackWhp n_max`),
2. Every bucket has total load at most `capMaxWhp n_max`, and
3. Total backyard usage across all `M` buckets satisfies
   `∑ b, (X b - capFrontWhp n_max) ≤ poolSizeWhp n_max`. -/
theorem sum_sub_capFront_le_poolSize {c n_max : ℕ} (hth : whpThreshold c ≤ n_max)
    (X : Fin (numBucketsWhp n_max) → ℕ)
    (hsum : ∑ b, X b ≤ n_max)
    (hupper : ∀ b,
      numBucketsWhp n_max * X b ≤ (∑ b', X b') + numBucketsWhp n_max * deltaWhp n_max)
    (hlower : ∀ b,
      (∑ b', X b') ≤ numBucketsWhp n_max * X b + numBucketsWhp n_max * deltaWhp n_max) :
    (∀ b, X b - capFrontWhp n_max < capBackWhp n_max) ∧
    (∀ b, X b ≤ capMaxWhp n_max) ∧
    (∑ b, (X b - capFrontWhp n_max) ≤ poolSizeWhp n_max) := by
  have hM_pos : 0 < numBucketsWhp n_max := Nat.two_pow_pos _
  have hle_2M := n_max_le_two_mul_numBuckets_scale_pow12 n_max
  have hδ_le : deltaWhp n_max ≤ (slabScale n_max) ^ 11 / 4 := deltaWhp_le_pow11_div4
  refine ⟨?_, ?_, ?_⟩
  · intro b
    have hxb : X b < n_max / numBucketsWhp n_max + 1 + deltaWhp n_max :=
      (Nat.mul_lt_mul_left hM_pos).mp (by linarith [hupper b, Nat.lt_mul_div_succ n_max hM_pos])
    have hL8 : 8 ≤ slabScale n_max := (eight_le_tMinWhp hth).trans (tMinWhp_le_slabScale n_max)
    have : 4 ≤ (slabScale n_max) ^ 11 :=
      (by decide : 4 ≤ 8 ^ 11).trans (Nat.pow_le_pow_left hL8 11)
    wram_omega
  · intro b
    have hδ_pow : deltaWhp n_max ≤ (slabScale n_max) ^ 12 :=
      (hδ_le.trans (Nat.div_le_self _ _)).trans <| by
        unfold slabScale
        nat_log
    exact Nat.le_of_mul_le_mul_left (by unfold capMaxWhp; nlinarith [hupper b]) hM_pos
  · by_cases hcase : (∑ b', X b') ≤
        numBucketsWhp n_max * capFrontWhp n_max + numBucketsWhp n_max * deltaWhp n_max
    · have hper (b : Fin (numBucketsWhp n_max)) : X b - capFrontWhp n_max ≤ 2 * deltaWhp n_max :=
        Nat.sub_le_of_le_add <| Nat.le_of_mul_le_mul_left (by linarith [hupper b]) hM_pos
      have hsum_le : ∑ b, (X b - capFrontWhp n_max) ≤ numBucketsWhp n_max * (2 * deltaWhp n_max) :=
        (sum_le_card_nsmul univ _ (2 * deltaWhp n_max) fun b _ => hper b).trans_eq (by simp)
      rw [poolSizeWhp_eq]
      nlinarith
    · have h1 : ∑ b : Fin (numBucketsWhp n_max),
          (X b - capFrontWhp n_max + capFrontWhp n_max) = ∑ b', X b' :=
        sum_congr rfl fun b _ => Nat.sub_add_cancel <|
          Nat.le_of_mul_le_mul_left (by linarith [hlower b]) hM_pos
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
      wram_omega

/-! ## Section 5: Memory layout and master succinct space theorem (`whpSpace_le_succinctWords`) -/

/-- Word footprint in the small-`n_max` deterministic regime (`n_max < whpThreshold c`):
32 header words plus bit-packed `Present` (`1` bit), `Keys` (`keyBits U` bits), and `Values`
(`valBits V` bits). -/
@[expose] def smallSpaceWhp (U V w n_max : ℕ) : ℕ :=
  32 +
    packedWords n_max 1 w +
    packedWords n_max (keyBits U) w +
    packedWords n_max (valBits V) w

/-- Word footprint in the large-`n_max` regime (`whpThreshold c ≤ n_max`), summing 32 header words,
Stage-2 salted bucket and fingerprint double-tabulation tables, bit-packed quotients and values,
per-slot and per-bucket metadata, shared backyard slab pools, SWAR B+-tree slices, and both epoch
`BufTrie` arrays. -/
@[expose, wram_arith] def largeSpaceWhp (c U V w n_max : ℕ) : ℕ :=
  let auxWords :=
    packedWords n_max (12 * Dynamic.logLogFactor n_max + 4) w +
    packedWords (numBucketsWhp n_max * (capFrontWhp n_max + capBackWhp n_max)) 2 w +
    packedWords (16 * numBucketsWhp n_max) (globalPtrBits n_max) w +
    packedWords (numBucketsWhp n_max + 1) (globalPtrBits n_max) w +
    packedWords (numBucketsWhp n_max * capBackWhp n_max) (globalPtrBits n_max) w +
    packedWords (numBucketsWhp n_max * capBackWhp n_max) (12 * Dynamic.logLogFactor n_max + 4) w +
    2 * packedWords (poolSizeWhp n_max) (globalPtrBits n_max) w +
    packedWords (totalBTreeNodesWhp n_max) (nodeMetaBitsWhp n_max) w +
    packedWords (totalBTreeNodesWhp n_max) (keysWordBitsWhp n_max) w +
    packedWords (totalBTreeNodesWhp n_max) (valsWordBitsWhp n_max) w +
    2 * packedWords (maxTrieNodesWhp c n_max * 2 ^ bCharWhp n_max) (globalPtrBits n_max) w +
    2 * packedWords (6 * maxTrieNodesWhp c n_max) (globalPtrBits n_max) w +
    2 * packedWords (6 * qEpochWhp n_max + 6) (globalPtrBits n_max) w
  32 +
  BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp n_max) (bWhp n_max) +
  BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp n_max) (fpBitsWhp n_max) +
  packedWords n_max (quotBitsWhp U n_max) w +
  packedWords n_max (valBits V) w +
  auxWords

/-- The large-regime layout reserves its first 32 words for the header. -/
theorem headerWords_le_largeSpaceWhp (c U V w n_max : ℕ) : 32 ≤ largeSpaceWhp c U V w n_max := by
  dsimp only [largeSpaceWhp]
  lia

/-- Total `w`-bit word footprint of the WHP succinct dictionary across all `n_max`. -/
@[expose] def whpSpace (c U V w n_max : ℕ) : ℕ :=
  if n_max < whpThreshold c then
    smallSpaceWhp U V w n_max
  else
    largeSpaceWhp c U V w n_max

/-- `c`-only redundancy multiplier on `n_max * logLogFactor n_max` (`Θ(c^6)` due to `bMinWhp c`). -/
@[expose, wram_arith] def whpSpaceFactor (c : ℕ) : ℕ :=
  bMinWhp c + 120000

/-- Universal additive `w`-bit word slack (`160` words, independent of `c, U, V, w, n_max`). -/
@[expose, wram_arith] def whpSpaceConst : ℕ := 160

/-- Universal bit accounting for `n` quotients of `quotBitsWhp U N` bits and `n` values of
`valBits V` bits whenever `n ≤ N ≤ U`. -/
theorem quotient_val_whp_bits_le_optBits {U V n N : ℕ} (hnN : n ≤ N) (hNU : N ≤ U) :
    n * quotBitsWhp U N + n * valBits V ≤
      Dynamic.optBits U V n + 12 * n * Dynamic.logLogFactor N + 2 * n := by
  have hpow_N : N ≤ 2 ^ (bWhp N + 12 * Dynamic.logLogFactor N + 1) := by
    unfold bWhp
    nat_log
  have hexp := Nat.mul_clog_le_add_clog_choose Nat.one_lt_two (hnN.trans hNU) (hnN.trans hpow_N)
  have hsplit : Nat.clog 2 U = quotBitsWhp U N + bWhp N := (quotBitsWhp_add_bWhp hNU).symm
  unfold Dynamic.optBits valBits
  nlinarith

/-- Universal bit accounting for `n` uncompressed `(key, value)` pairs whenever `n ≤ U` and
`n ≤ 2 ^ b`. -/
theorem key_val_bits_le_optBits_of_le_two_pow {U V n b : ℕ} (hnU : n ≤ U) (hn_pow : n ≤ 2 ^ b) :
    n * keyBits U + n * valBits V ≤
      Dynamic.optBits U V n + (b + 1) * n * Dynamic.logLogFactor n := by
  have := Nat.mul_clog_le_add_clog_choose Nat.one_lt_two hnU hn_pow
  have := Nat.le_mul_of_pos_right ((b + 1) * n) (Dynamic.one_le_logLogFactor n)
  unfold Dynamic.optBits keyBits valBits
  linarith

/-- For every `whpThreshold c ≤ n_max`, the Feistel bucket bit-width `bucketBits n_max` is
strictly positive. -/
theorem bucketBits_pos_of_whpThreshold {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    0 < bucketBits n_max := by
  have := log_ge_mul_ell hth
  have := Dynamic.one_le_logLogFactor n_max
  wram_omega

/-- Upper bound on `poolSizeWhp n_max` when `whpThreshold c ≤ n_max`:
`poolSizeWhp n_max ≤ n_max / slabScale n_max`. -/
private theorem poolSizeWhp_le_div_scale {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    poolSizeWhp n_max ≤ n_max / slabScale n_max := by
  have hS_pos : 0 < 2 * slabScale n_max := Nat.mul_pos two_pos (slabScale_pos n_max)
  have h4δ_le : 4 * numBucketsWhp n_max * deltaWhp n_max ≤ n_max / (2 * slabScale n_max) := by
    rw [Nat.le_div_iff_mul_le hS_pos]
    have : deltaWhp n_max * (numBucketsWhp n_max * (8 * slabScale n_max)) ≤ n_max :=
      Nat.div_mul_le_self _ _
    linarith
  have hmod_lt : n_max - numBucketsWhp n_max * (n_max / numBucketsWhp n_max) <
      numBucketsWhp n_max :=
    Nat.mod_eq_sub_mul_div.symm ▸
      Nat.mod_lt n_max (show 0 < numBucketsWhp n_max from Nat.two_pow_pos _)
  have hM_le : numBucketsWhp n_max ≤ n_max / (2 * slabScale n_max) := by
    rw [Nat.le_div_iff_mul_le hS_pos]
    have := Dynamic.one_le_logLogFactor n_max
    have hpow : 2 * slabScale n_max ≤ (slabScale n_max) ^ 12 := by
      unfold slabScale
      nat_log
    exact (Nat.mul_le_mul_left _ hpow).trans (numBucketsWhp_mul_scale_pow12_le hth)
  have h2div : 2 * (n_max / (2 * slabScale n_max)) ≤ n_max / slabScale n_max := by
    rw [Nat.le_div_iff_mul_le (slabScale_pos n_max)]
    linarith [Nat.div_mul_le_self n_max (2 * slabScale n_max)]
  rw [poolSizeWhp_eq]
  omega

/-- When `whpThreshold c ≤ n_max`, `2 ^ (3 * bCharWhp n_max) ≤ n_max`. -/
theorem two_pow_three_mul_bCharWhp_le {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    2 ^ (3 * bCharWhp n_max) ≤ n_max := by
  have := whpThreshold_pos c
  unfold bCharWhp
  nat_log

private theorem four_mul_succ_le_two_pow : ∀ {k : ℕ}, 5 ≤ k → 4 * (k + 1) ≤ 2 ^ k
  | 5, _ => by decide
  | k + 6, _ => by
    have ih := four_mul_succ_le_two_pow (k := k + 5) (by omega)
    rw [Nat.pow_succ]
    omega

/-- When `whpThreshold c ≤ n_max`, all `2 ^ bCharWhp n_max`-scaled hash and `BufTrie` bit counts
are individually bounded by `n_max`. -/
theorem sublinear_table_bits_le {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    let bc := bCharWhp n_max
    BitPackedDoubleTabulation.topEntries (cTabWhp c) (dTabWhp c) bc * bc ≤ n_max ∧
    BitPackedDoubleTabulation.botEntries (dTabWhp c) bc * bWhp n_max ≤ n_max ∧
    BitPackedDoubleTabulation.botEntries (dTabWhp c) bc * fpBitsWhp n_max ≤ n_max ∧
    (maxTrieNodesWhp c n_max * 2 ^ bc) * globalPtrBits n_max ≤ n_max ∧
    (6 * maxTrieNodesWhp c n_max) * globalPtrBits n_max ≤ n_max ∧
    (6 * qEpochWhp n_max + 6) * globalPtrBits n_max ≤ n_max := by
  intro bc
  have hmain := codeExpWhp_mul_ell_le_bCharWhp hth
  have hell := Dynamic.one_le_logLogFactor n_max
  have hpow3 := two_pow_three_mul_bCharWhp_le hth
  have := bCharWhp_ge_mul_ell hth
  have hc1_d_lt : (cTabWhp c + 1) * dTabWhp c ≤ 2 ^ bc := by
    have := (cTabWhp_bounds_le_codeExpWhp c).1
    have := dTabWhp_le_two_pow c
    have : 4 * (cTabWhp c + 1) ≤ bc := by nlinarith
    nat_log
  have hd_lt : dTabWhp c ≤ 2 ^ bc := (Nat.le_mul_of_pos_left _ (by omega)).trans hc1_d_lt
  have hlog_lt_pow : Nat.log 2 n_max ≤ 2 ^ bc :=
    (show Nat.log 2 n_max ≤ 4 * (bc + 1) by wram_omega).trans (four_mul_succ_le_two_pow (by omega))
  have hptr_lt_pow : globalPtrBits n_max ≤ 2 ^ bc :=
    ((globalPtrBits_le_two_mul_slabScale (bucketBits_pos_of_whpThreshold hth)).trans
      (by unfold slabScale; nat_log)).trans (slabScale_pow24_le_pow_bChar hth)
  have hmaxTrie_lt : 6 * maxTrieNodesWhp c n_max ≤ 2 ^ bc := by
    have := le_cTabWhp c
    have := (cTabWhp_bounds_le_codeExpWhp c).2
    have : cTabWhp c + 18 * Dynamic.logLogFactor n_max + 8 ≤ bc := by nlinarith
    have hle : 6 * maxTrieNodesWhp c n_max ≤ 12 * (cTabWhp c + 1) * (slabScale n_max) ^ 18 := by
      unfold maxTrieNodesWhp qEpochWhp
      nlinarith [Nat.one_le_pow 18 _ (slabScale_pos n_max)]
    unfold slabScale at hle
    exact hle.trans (by nat_log)
  have hq6_lt : 6 * qEpochWhp n_max + 6 ≤ 2 ^ bc :=
    (show 6 * qEpochWhp n_max + 6 ≤ 6 * maxTrieNodesWhp c n_max by
      unfold maxTrieNodesWhp
      nlinarith).trans hmaxTrie_lt
  have htri (u v z : ℕ) (hu : u ≤ 2 ^ bc) (hv : v ≤ 2 ^ bc) (hz : z ≤ 2 ^ bc) :
      (u * v) * z ≤ n_max := by nat_log
  have hpair (u v : ℕ) (hu : u ≤ 2 ^ bc) (hv : v ≤ 2 ^ bc) : u * v ≤ n_max :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bc)).trans (htri u v (2 ^ bc) hu hv le_rfl)
  exact ⟨htri _ _ _ hc1_d_lt le_rfl (@Nat.lt_two_pow_self bc).le,
    htri _ _ _ hd_lt le_rfl ((Nat.sub_le _ _).trans hlog_lt_pow),
    htri _ _ _ hd_lt le_rfl
      ((show fpBitsWhp n_max ≤ Nat.log 2 n_max by wram_omega [log_ge_mul_ell hth]).trans
        hlog_lt_pow),
    htri _ _ _ (by omega : maxTrieNodesWhp c n_max ≤ 2 ^ bc) le_rfl hptr_lt_pow,
    hpair _ _ hmaxTrie_lt hptr_lt_pow, hpair _ _ hq6_lt hptr_lt_pow⟩

private def auxPackedList (c n_max : ℕ) : List PackedBlock :=
  let ell := Dynamic.logLogFactor n_max
  let M := numBucketsWhp n_max
  [⟨1, n_max, 12 * ell + 4⟩,
   ⟨1, M * (capFrontWhp n_max + capBackWhp n_max), 2⟩,
   ⟨1, 16 * M, globalPtrBits n_max⟩,
   ⟨1, M + 1, globalPtrBits n_max⟩,
   ⟨1, M * capBackWhp n_max, globalPtrBits n_max⟩,
   ⟨1, M * capBackWhp n_max, 12 * ell + 4⟩,
   ⟨2, poolSizeWhp n_max, globalPtrBits n_max⟩,
   ⟨1, totalBTreeNodesWhp n_max, nodeMetaBitsWhp n_max⟩,
   ⟨1, totalBTreeNodesWhp n_max, keysWordBitsWhp n_max⟩,
   ⟨1, totalBTreeNodesWhp n_max, valsWordBitsWhp n_max⟩,
   ⟨2, maxTrieNodesWhp c n_max * 2 ^ bCharWhp n_max, globalPtrBits n_max⟩,
   ⟨2, 6 * maxTrieNodesWhp c n_max, globalPtrBits n_max⟩,
   ⟨2, 6 * qEpochWhp n_max + 6, globalPtrBits n_max⟩]

/-- Combined 3-role SWAR B+-tree node metadata, key, and value bit budget is at most
`44928 * (n_max * Dynamic.logLogFactor n_max)` when `whpThreshold c ≤ n_max`. -/
theorem totalBTreeNodesWhp_bits_le {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    totalBTreeNodesWhp n_max * nodeMetaBitsWhp n_max +
      totalBTreeNodesWhp n_max * keysWordBitsWhp n_max +
      totalBTreeNodesWhp n_max * valsWordBitsWhp n_max ≤
      44928 * (n_max * Dynamic.logLogFactor n_max) := by
  have hM_L12 := numBucketsWhp_mul_scale_pow12_le hth
  have hell := Dynamic.one_le_logLogFactor n_max
  have h8t := eight_le_tMinWhp hth
  set ell := Dynamic.logLogFactor n_max
  have htot_t : totalBTreeNodesWhp n_max * tMinWhp n_max ≤ 384 * n_max := by
    have hns : nSliceWhp n_max * tMinWhp n_max ≤ 128 * (slabScale n_max) ^ 12 := by
      have := Nat.div_mul_le_self (32 * (slabScale n_max) ^ 12) (tMinWhp n_max - 1)
      have : tMinWhp n_max ≤ 2 * (tMinWhp n_max - 1) := by omega
      have : tMinWhp n_max ≤ (slabScale n_max) ^ 12 :=
        (tMinWhp_le_slabScale n_max).trans <| by
          unfold slabScale
          nat_log
      unfold nSliceWhp
      nlinarith
    unfold totalBTreeNodesWhp
    nlinarith
  have hbits : nodeMetaBitsWhp n_max + keysWordBitsWhp n_max + valsWordBitsWhp n_max ≤
      117 * (tMinWhp n_max * ell) := by
    have : keyLaneBitsWhp n_max ≤ 38 * ell := by wram_omega [hell]
    have : valLaneBitsWhp n_max ≤ 20 * ell := by wram_omega [hell]
    unfold nodeMetaBitsWhp keysWordBitsWhp valsWordBitsWhp
    nlinarith
  calc _ = totalBTreeNodesWhp n_max *
        (nodeMetaBitsWhp n_max + keysWordBitsWhp n_max + valsWordBitsWhp n_max) := by ring
    _ ≤ totalBTreeNodesWhp n_max * (117 * (tMinWhp n_max * ell)) := by gcongr
    _ = 117 * (totalBTreeNodesWhp n_max * tMinWhp n_max) * ell := by ring
    _ ≤ 117 * (384 * n_max) * ell := by gcongr
    _ = 44928 * (n_max * ell) := by ring

private theorem largeSpaceWhp_auxBits_le {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    ((auxPackedList c n_max).map fun b => b.copies * b.count * b.bits).sum ≤
      45030 * (n_max * Dynamic.logLogFactor n_max) := by
  have ⟨_, _, _, htc, htm, htl⟩ := sublinear_table_bits_le hth
  have hM_L12 := numBucketsWhp_mul_scale_pow12_le hth
  have hptr := globalPtrBits_le_two_mul_slabScale (bucketBits_pos_of_whpThreshold hth)
  have hpool := poolSizeWhp_le_div_scale hth
  have hell := Dynamic.one_le_logLogFactor n_max
  have hL2 := two_le_slabScale n_max
  set ell := Dynamic.logLogFactor n_max
  set M := numBucketsWhp n_max
  set L := slabScale n_max
  have hne : n_max ≤ n_max * ell := Nat.le_mul_of_pos_right _ hell
  have hcb_le_n : M * capBackWhp n_max ≤ n_max := calc
    M * (2 * L ^ 11) ≤ M * (L * L ^ 11) := by gcongr
    _ = M * L ^ 12 := by ring
    _ ≤ n_max := hM_L12
  have hML_le : M * L ≤ n_max :=
    (Nat.mul_le_mul_left M (by unfold L slabScale; nat_log : L ≤ L ^ 12)).trans hM_L12
  have hcf : M * capFrontWhp n_max ≤ n_max :=
    (Nat.mul_le_mul_left M (Nat.sub_le _ _)).trans (Nat.mul_div_le n_max M)
  have hb_bt := totalBTreeNodesWhp_bits_le (c := c) hth
  have hb_bptr : M * capBackWhp n_max * globalPtrBits n_max ≤ 4 * (n_max * ell) := calc
    M * (2 * L ^ 11) * globalPtrBits n_max ≤ M * (2 * L ^ 11) * (2 * L) := by gcongr
    _ = 4 * (M * L ^ 12) := by ring
    _ ≤ 4 * (n_max * ell) := Nat.mul_le_mul_left 4 (hM_L12.trans hne)
  have : 1 ≤ M := Nat.two_pow_pos _
  have := Nat.div_mul_le_self n_max L
  simp only [auxPackedList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, one_mul]
  nlinarith

/-- When `whpThreshold c ≤ n_max`, `16 * numBucketsWhp n_max ≤ n_max`. -/
theorem sixteen_mul_numBuckets_le_n_max {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    16 * numBucketsWhp n_max ≤ n_max := by
  have hL12 : 16 ≤ (slabScale n_max) ^ 12 :=
    (by decide : 16 ≤ 2 ^ 12).trans (Nat.pow_le_pow_left (two_le_slabScale n_max) 12)
  have := numBucketsWhp_mul_scale_pow12_le hth
  nlinarith

/-- When `whpThreshold c ≤ n_max`, `totalBTreeNodesWhp n_max ≤ n_max`. -/
theorem totalBTreeNodesWhp_le_n_max {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    totalBTreeNodesWhp n_max ≤ n_max := by
  have hm_ge : 6553600 ≤ Nat.log 2 n_max := (le_bMinWhp c).trans (bMinWhp_le_log hth)
  set m := Nat.log 2 n_max
  set q := m / 1024
  have hq_ge : 6400 ≤ q := by omega
  have hlog_m : Nat.log 2 m ≤ Nat.log 2 q + 10 := by
    have : m < (q + 1) * 1024 := by omega
    nat_log
  have hell : Dynamic.logLogFactor n_max ≤ Nat.log 2 q + 12 :=
    (logLogFactor_le_log_log_add_two (four_le_of_whpThreshold_le hth)).trans
      (Nat.add_le_add_right hlog_m 2)
  have hsq := Nat.mul_log_le_add_sq Nat.one_lt_two 80 q
  have h25600 : 160 * (160 * Dynamic.logLogFactor n_max) ≤ m := by
    have : 1024 * q ≤ m := Nat.mul_div_le m 1024
    linarith
  have ht160 : 160 ≤ tMinWhp n_max :=
    ((Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (Dynamic.one_le_logLogFactor n_max))).mpr
      h25600).trans (le_max_right 2 _)
  have hns_div : 32 * (slabScale n_max) ^ 12 / (tMinWhp n_max - 1) ≤ (slabScale n_max) ^ 12 / 4 :=
    (Nat.div_le_div_left (by omega : 32 * 4 ≤ tMinWhp n_max - 1) (by decide)).trans_eq
      (Nat.mul_div_mul_left _ 4 (by decide))
  have h4096 : 4096 ≤ (slabScale n_max) ^ 12 :=
    (by decide : 4096 ≤ 2 ^ 12).trans (Nat.pow_le_pow_left (two_le_slabScale n_max) 12)
  have h3ns : 3 * nSliceWhp n_max ≤ (slabScale n_max) ^ 12 := by wram_omega
  have := numBucketsWhp_mul_scale_pow12_le hth
  unfold totalBTreeNodesWhp
  nlinarith

/-- Combined word space of the bucket and fingerprint double-tabulation tables is at most
`(4 * n_max + w - 1) / w + 13` when `whpThreshold c ≤ n_max`. -/
theorem hash_tables_space_le {c w n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp n_max) (bWhp n_max) +
    BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp n_max) (fpBitsWhp n_max) ≤
      (4 * n_max + w - 1) / w + 13 := by
  obtain ⟨htb1, htb2, htb3, _, _, _⟩ := sublinear_table_bits_le hth
  let topB := BitPackedDoubleTabulation.topEntries (cTabWhp c) (dTabWhp c) (bCharWhp n_max) *
    bCharWhp n_max
  let b₁ := topB + BitPackedDoubleTabulation.botEntries (dTabWhp c) (bCharWhp n_max) * bWhp n_max
  let b₂ := topB +
    BitPackedDoubleTabulation.botEntries (dTabWhp c) (bCharWhp n_max) * fpBitsWhp n_max
  have hsp_bkt := BitPackedDoubleTabulation.space_le w (cTabWhp c) (dTabWhp c)
    (bCharWhp n_max) (bWhp n_max)
  have hsp_fp := BitPackedDoubleTabulation.space_le w (cTabWhp c) (dTabWhp c)
    (bCharWhp n_max) (fpBitsWhp n_max)
  have hsum := ceil_div_add_le b₁ b₂ w
  have hdiv := Nat.div_le_div_right (c := w) (show b₁ + b₂ + w - 1 ≤ 4 * n_max + w - 1 by omega)
  wram_omega

/-- **Master succinct word-space bound** valid across all `c, U, V, w, n_max` with `n_max ≤ U`:
`whpSpace c U V w n_max ≤ Dynamic.succinctWords (whpSpaceFactor c) whpSpaceConst U V w n_max`. -/
theorem whpSpace_le_succinctWords {c U V w n_max : ℕ} (hnU : n_max ≤ U) :
    whpSpace c U V w n_max ≤
      Dynamic.succinctWords (whpSpaceFactor c) whpSpaceConst U V w n_max := by
  unfold whpSpace
  split_ifs with hsmall
  · unfold smallSpaceWhp
    have h12 := packedWords_add_le n_max 1 n_max (keyBits U) w
    have h123 := div_add_packedWords_le (n_max * 1 + n_max * keyBits U) 5 n_max (valBits V) w
    have hnum : n_max * 1 + n_max * keyBits U + n_max * valBits V ≤
        Dynamic.optBits U V n_max + whpSpaceFactor c * n_max * Dynamic.logLogFactor n_max := by
      have hkv := key_val_bits_le_optBits_of_le_two_pow (V := V) hnU (le_of_lt hsmall)
      have := Nat.le_mul_of_pos_right n_max (Dynamic.one_le_logLogFactor n_max)
      have hfac : bMinWhp c + 2 ≤ whpSpaceFactor c := by wram_omega
      have : (bMinWhp c + 2) * n_max * Dynamic.logLogFactor n_max ≤
          whpSpaceFactor c * n_max * Dynamic.logLogFactor n_max := by gcongr
      linarith
    have hdiv := Nat.div_le_div_right (c := w)
      (Nat.sub_le_sub_right (Nat.add_le_add_right hnum w) 1)
    wram_omega [h12, h123, hdiv]
  · have hth : whpThreshold c ≤ n_max := Nat.le_of_not_lt hsmall
    set B_qv := n_max * quotBitsWhp U n_max + n_max * valBits V
    let B_aux := ((auxPackedList c n_max).map fun b => b.copies * b.count * b.bits).sum
    have haux_words := sum_mul_packedWords_le w (auxPackedList c n_max)
    conv_lhs at haux_words =>
      simp only [auxPackedList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, one_mul]
    rw [show 3 * ((auxPackedList c n_max).map PackedBlock.copies).sum = 51 by
      simp [auxPackedList]] at haux_words
    have hqv_words := packedWords_add_le n_max (quotBitsWhp U n_max) n_max (valBits V) w
    have hhash := hash_tables_space_le (w := w) hth
    have hcomb2 := ceil_div_add_le (4 * n_max) B_qv w
    have hcomb3 := ceil_div_add_le (4 * n_max + B_qv) B_aux w
    have htot_bits : 4 * n_max + B_qv + B_aux ≤
        Dynamic.optBits U V n_max + whpSpaceFactor c * n_max * Dynamic.logLogFactor n_max := by
      have := Dynamic.one_le_logLogFactor n_max
      have : B_aux ≤ 45030 * (n_max * Dynamic.logLogFactor n_max) := largeSpaceWhp_auxBits_le hth
      have : B_qv ≤ Dynamic.optBits U V n_max + 12 * n_max * Dynamic.logLogFactor n_max +
          2 * n_max := quotient_val_whp_bits_le_optBits (V := V) le_rfl hnU
      have : 60000 ≤ whpSpaceFactor c := by wram_omega
      nlinarith
    have hdiv := Nat.div_le_div_right (c := w)
      (Nat.sub_le_sub_right (Nat.add_le_add_right htot_bits w) 1)
    wram_omega [hhash, hcomb2, hcomb3, hdiv, haux_words]

/-- Branching cube bound for SWAR B+-tree height: when `whpThreshold c ≤ n_max`,
`slabScale n_max ≤ (tMinWhp n_max) ^ 3`. -/
theorem slabScale_le_tMinWhp_cubed {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    slabScale n_max ≤ (tMinWhp n_max) ^ 3 := by
  have hell := Dynamic.one_le_logLogFactor n_max
  set m := Nat.log 2 n_max
  set ell := Dynamic.logLogFactor n_max
  have hm : 6553600 ≤ m := (le_bMinWhp c).trans (bMinWhp_le_log hth)
  by_cases hell26 : ell ≤ 26
  · calc slabScale n_max ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hell26
      _ ≤ 1575 ^ 3 := by decide
      _ ≤ (tMinWhp n_max) ^ 3 := Nat.pow_le_pow_left
          (((Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)).trans (le_max_right 2 _)) 3
  · have h2m : 2 ^ (ell - 1) ≤ m := by
      have := whpThreshold_pos c
      have hell_eq : ell = Nat.clog 2 (Nat.clog 2 n_max) := by
        unfold ell Dynamic.logLogFactor
        rw [max_eq_left (four_le_of_whpThreshold_le hth)]
      have hL_lt : 2 ^ (ell - 1) < Nat.clog 2 n_max :=
        hell_eq ▸ Nat.pow_pred_clog_lt_self 2 (by nat_log)
      have : Nat.clog 2 n_max ≤ m + 1 := by nat_log
      omega
    set d := ell - 27
    set k := d / 3 + 10
    set r := d - d / 3
    have hlin_pow : ∀ x : ℕ, 160 * (2 * x + 27) ≤ 2 ^ (x + 16) := by
      intro x
      induction x with
      | zero => decide
      | succ x ih =>
        rw [Nat.succ_add, Nat.pow_succ']
        omega
    have hden_le : 160 * ell ≤ 2 ^ (r + 16) :=
      (Nat.mul_le_mul_left 160 (by omega : ell ≤ 2 * r + 27)).trans (hlin_pow r)
    have ht_pow : 2 ^ k ≤ tMinWhp n_max :=
      (by nat_log : 2 ^ k ≤ m / (160 * ell)).trans (le_max_right 2 _)
    unfold slabScale
    nat_log

/-! ## Section 5: Stage-1 hash bit-widths and auxiliary large-regime logarithmic bounds -/

/-- Stage-1 universe-reduced key bit-width `cTabWhp c * bCharWhp n_max`. -/
@[expose] def rRedWhp (c n_max : ℕ) : ℕ :=
  cTabWhp c * bCharWhp n_max

/-- Stage-1 input bit-width `max 1 (keyBits U) ≥ 1`, satisfying `U ≤ 2 ^ w0Whp U` for all `U`. -/
@[expose] def w0Whp (U : ℕ) : ℕ :=
  max 1 (FeistelQuotient.keyBits U)

/-- `w0Whp U` is strictly positive for all `U`. -/
theorem w0Whp_pos (U : ℕ) : 0 < w0Whp U :=
  lt_max_of_lt_left one_pos

/-- Universe bound `U ≤ 2 ^ w0Whp U`. -/
theorem le_two_pow_w0Whp (U : ℕ) : U ≤ 2 ^ w0Whp U := by
  unfold w0Whp FeistelQuotient.keyBits
  nat_log

/-- Stage-1 input bit-width `w0Whp U` fits in `w` bits whenever `0 < w` and `U ≤ 2 ^ w`. -/
theorem w0Whp_le_w {U w : ℕ} (hw : 0 < w) (hU : U ≤ 2 ^ w) : w0Whp U ≤ w :=
  max_le hw (Nat.clog_le_of_le_pow hU)

/-- `dTabWhp c` is strictly positive. -/
theorem dTabWhp_pos (c : ℕ) : 0 < dTabWhp c :=
  Nat.mul_pos (Nat.mul_pos two_pos (lt_of_lt_of_le (by decide) (le_qTabWhp c))) (Nat.succ_pos _)

/-- `sMaxWhp c n_max` is strictly positive. -/
theorem sMaxWhp_pos (c n_max : ℕ) : 0 < sMaxWhp c n_max :=
  Nat.mul_pos (Nat.succ_pos _) (slabScale_pos n_max)

/-- When `whpThreshold c ≤ n_max`, `(slabScale n_max) ^ 96 ≤ n_max`. -/
theorem slabScale_pow96_le {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    (slabScale n_max) ^ 96 ≤ n_max := by
  have := whpThreshold_pos c
  have := log_ge_mul_ell hth
  unfold slabScale
  nat_log

end Cslib.DataStructure.Dictionary.SuccinctWhp

end
